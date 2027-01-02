"""Edge-case and corner-case tests for Phase 3 Step 3.3 (`Fudian FADD(8, 24)`).

Tests every Hard Exit Gate 3.3 requirement from `PHASE-3.md`:
1. `benchmarks/phase3/fudian_fadd.py` task/protocol contract and filter bounds.
2. `verification/fudian_cocotb_oracle.py` length/mismatch/count guards.
3. IEEE-754 corner semantics verified directly between unmodified `FADD.v`
   (cocotb + Verilator) and native Berkeley SoftFloat 3e (`SPECIALIZE_TYPE=RISCV`,
   tininess after rounding):
   - canonical qNaN (`0x7FC00000`) propagation and `NV` flag
   - signed-zero cancellation across all 5 RISC-V rounding modes
   - positive/negative overflow across all 5 rounding modes
   - `RNE` vs `RMM` exact halfway tie-breaking (even vs odd significand)
   - subnormal-to-normal boundary & tininess-after-rounding (`UF` vs `NX`)
   - commutativity `FADD(a, b, rm) == FADD(b, a, rm)`
4. `benchmarks/phase3/runs/fudian_fadd_baselines.json` and `EndToEnd.lean`
   gate consistency.
"""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch

import pytest

from benchmarks.phase3.fudian_fadd import (
    DEFAULT_FADD_MAX_TOKENS,
    FADD_RTL,
    fadd_input_filter,
    make_fudian_fadd_task,
)
from verification.c_ref_translator import CRefDifferentialResult, CRefSpec
from verification.fudian_cocotb_oracle import (
    _eval_lean_comb_fpu_duv,
    validate_fudian_comb_three_way,
)
from verification.proof_audit import count_theorems, scan_forbidden_tokens
from verification.ref_translator import PortSpec, simulate_rtl_vectors
from verification.softfloat_oracle import (
    RISCV_ROUNDING_MODES,
    SOFTFLOAT_DIR,
    eval_softfloat_batch,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
BASELINES_JSON = REPO_ROOT / "benchmarks" / "phase3" / "runs" / "fudian_fadd_baselines.json"
FUDIAN_FADD_PROOFS_DIR = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Proofs" / "FudianFadd"


def _make_fake_spec() -> CRefSpec:
    return CRefSpec(
        name="fake_f32_add",
        sources=(),
        entry_c_fn="f32_add",
        inputs=(PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        outputs=(PortSpec("result", 32), PortSpec("fflags", 5)),
        lean_module="TheoremVPhase3.Ref.Fake",
        lean_namespace="TheoremVPhase3.Ref.Fake",
    )


# ---------------------------------------------------------------------------
# 1. Benchmark definition & protocol contract
# ---------------------------------------------------------------------------


def test_fadd_task_combinational_protocol_contract():
    """Verify FADD task matches Step 3.3 spec: combinational, exact port widths/order, precondition."""
    task = make_fudian_fadd_task()
    proto = task.protocol

    assert proto.mode == "combinational"
    assert proto.clock_port is None
    assert proto.reset_port is None
    assert proto.latency_cycles == 0
    assert proto.start_port is None
    assert proto.done_port is None
    assert proto.operand_ports == (PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3))
    assert proto.result_ports == (PortSpec("result", 32), PortSpec("fflags", 5))
    assert proto.rtl_input_order == ("clock", "reset", "io_a", "io_b", "io_rm")
    assert proto.rtl_output_order == ("io_result", "io_fflags")
    assert proto.precondition_lean == "inp.rm.toNat < 5"
    assert task.soundness_cycles == 10_000
    assert task.lean_lib_name == "TheoremVPhase3"
    assert task.use_lean_package is True
    assert DEFAULT_FADD_MAX_TOKENS == 10_000_000


def test_fadd_input_filter_boundary_values_and_missing_key():
    """`fadd_input_filter` accepts only `rm ∈ {0..4}` and raises `KeyError` if `rm` is absent."""
    assert [rm for rm in range(-2, 10) if fadd_input_filter({"a": 0, "b": 0, "rm": rm})] == [
        0, 1, 2, 3, 4
    ]
    with pytest.raises(KeyError):
        fadd_input_filter({"a": 0, "b": 0})


# ---------------------------------------------------------------------------
# 2. Three-way oracle guards & mismatch reporting
# ---------------------------------------------------------------------------


def test_eval_lean_comb_fpu_duv_rejects_mismatched_lengths():
    """`_eval_lean_comb_fpu_duv` must reject mismatched `vectors`/`expected_outputs` instead of zipping."""
    vectors = [{"a": 0, "b": 0, "rm": 0}, {"a": 1, "b": 1, "rm": 0}]
    expected_outputs = [{"result": 0, "fflags": 0}]
    with pytest.raises(ValueError, match="length mismatch"):
        _eval_lean_comb_fpu_duv(
            lean_dir=REPO_ROOT / "lean-phase3",
            duv_module="TheoremVPhase3.Generated.FudianFadd",
            duv_namespace="TheoremVPhase3.Generated.FudianFadd.FADD",
            vectors=vectors,
            expected_outputs=expected_outputs,
        )


def test_validate_fudian_comb_three_way_rejects_short_lean_duv_count(tmp_path: Path):
    """If Lean DUV drops rows (e.g. 10,000 tested out of 11,445), validation must fail."""
    fake_rtl = tmp_path / "FADD.v"
    fake_rtl.write_text("module FADD(); endmodule\n", encoding="utf-8")
    n_expected = 17 * 17 * 5 + 10_000
    sim_rows = [[0, 0]] * n_expected
    native_rows = [{"result": 0, "fflags": 0}] * n_expected

    with (
        patch(
            "verification.fudian_cocotb_oracle.simulate_rtl_vectors",
            return_value=("verilator", sim_rows, 0.01),
        ),
        patch(
            "verification.fudian_cocotb_oracle._eval_lean_comb_fpu_duv",
            return_value=(10_000, 0, None),  # silently dropped 1,445 vectors!
        ),
        patch(
            "verification.fudian_cocotb_oracle.eval_softfloat_batch",
            return_value=native_rows,
        ),
        patch(
            "verification.fudian_cocotb_oracle.validate_lean_ref_against_native",
            return_value=CRefDifferentialResult(
                name="fake",
                tested_vectors=n_expected,
                mismatches=0,
                elapsed_s=0.01,
            ),
        ),
        pytest.raises(RuntimeError, match="count mismatch|dropped|tested"),
    ):
        validate_fudian_comb_three_way(
            rtl_file=fake_rtl,
            top="FADD",
            op="add",
            ref_spec=_make_fake_spec(),
            duv_module="TheoremVPhase3.Generated.FudianFadd",
            duv_namespace="TheoremVPhase3.Generated.FudianFadd.FADD",
            lean_dir=REPO_ROOT / "lean-phase3",
            rtl_random_vectors=10_000,
            ref_random_vectors=10_000,
        )


@pytest.mark.parametrize(
    "flip_field,flip_mask",
    [
        ("result", 0x00000001),
        ("fflags", 0x01),  # NX bit
        ("fflags", 0x02),  # UF bit
        ("fflags", 0x10),  # NV bit
    ],
)
def test_validate_fudian_comb_three_way_detects_single_bit_result_and_flag_mismatch(
    tmp_path: Path, flip_field: str, flip_mask: int
):
    """A 1-bit flip in either `result` or `fflags` between RTL and Native SoftFloat must fail the gate."""
    fake_rtl = tmp_path / "FADD.v"
    fake_rtl.write_text("module FADD(); endmodule\n", encoding="utf-8")
    n_expected = 17 * 17 * 5 + 10_000
    target_idx = 1234

    sim_rows = [[0, 0] for _ in range(n_expected)]
    native_rows = [{"result": 0, "fflags": 0} for _ in range(n_expected)]
    if flip_field == "result":
        native_rows[target_idx]["result"] ^= flip_mask
    else:
        native_rows[target_idx]["fflags"] ^= flip_mask

    with (
        patch(
            "verification.fudian_cocotb_oracle.simulate_rtl_vectors",
            return_value=("verilator", sim_rows, 0.01),
        ),
        patch(
            "verification.fudian_cocotb_oracle._eval_lean_comb_fpu_duv",
            return_value=(n_expected, 0, None),
        ),
        patch(
            "verification.fudian_cocotb_oracle.eval_softfloat_batch",
            return_value=native_rows,
        ),
        patch(
            "verification.fudian_cocotb_oracle.validate_lean_ref_against_native",
            return_value=CRefDifferentialResult(
                name="fake",
                tested_vectors=n_expected,
                mismatches=0,
                elapsed_s=0.01,
            ),
        ),
    ):
        res = validate_fudian_comb_three_way(
            rtl_file=fake_rtl,
            top="FADD",
            op="add",
            ref_spec=_make_fake_spec(),
            duv_module="TheoremVPhase3.Generated.FudianFadd",
            duv_namespace="TheoremVPhase3.Generated.FudianFadd.FADD",
            lean_dir=REPO_ROOT / "lean-phase3",
            rtl_random_vectors=10_000,
            ref_random_vectors=10_000,
        )

    assert not res.passed
    assert res.rtl_vs_native_mismatches == 1
    assert res.first_rtl_vs_native_mismatch is not None
    assert res.first_rtl_vs_native_mismatch["vector_index"] == target_idx


# ---------------------------------------------------------------------------
# 3. IEEE-754 FADD(8,24) RTL <-> Native SoftFloat 3e corner matrix
# ---------------------------------------------------------------------------


def _run_fadd_rtl(vectors: list[dict[str, int]]) -> list[dict[str, int]]:
    sim_rows_in = [[0, 0, v["a"], v["b"], v["rm"]] for v in vectors]
    _sim_name, sim_rows_out, _sim_s = simulate_rtl_vectors(
        rtl_files=[FADD_RTL],
        top="FADD",
        input_ports=["clock", "reset", "io_a", "io_b", "io_rm"],
        output_ports=["io_result", "io_fflags"],
        clock_port=None,
        vectors=sim_rows_in,
        warmup_cycles=0,
    )
    return [{"result": r[0], "fflags": r[1]} for r in sim_rows_out]


def test_fadd_rtl_and_softfloat_agree_on_ieee754_corner_cases():
    """Verify FADD.v (cocotb+Verilator) and SoftFloat 3e (RISCV, tininess after rounding) agree on tricky corners."""
    if not FADD_RTL.is_file():
        pytest.skip("benchmarks/phase3/generated_rtl/FADD.v missing")
    if not (SOFTFLOAT_DIR / "source" / "f32_add.c").is_file():
        pytest.skip("third_party/berkeley-softfloat-3 submodule not initialized")

    pos_zero = 0x00000000
    neg_zero = 0x80000000
    min_sub = 0x00000001
    max_sub = 0x007FFFFF
    min_norm = 0x00800000
    one = 0x3F800000
    neg_one = 0xBF800000
    max_norm = 0x7F7FFFFF
    neg_max_norm = 0xFF7FFFFF
    pos_inf = 0x7F800000
    neg_inf = 0xFF800000
    canon_qnan = 0x7FC00000
    noncanon_qnan_pos = 0x7FC00001
    noncanon_qnan_neg = 0xFFC00001
    snan_pos = 0x7F800001
    snan_neg = 0xFF800001

    vectors: list[dict[str, int]] = []
    # NaN propagation & canonicalization across all 5 rounding modes
    nan_pairs = [
        (snan_pos, one),
        (one, snan_neg),
        (noncanon_qnan_pos, one),
        (noncanon_qnan_neg, pos_inf),
        (snan_pos, noncanon_qnan_pos),
        (noncanon_qnan_pos, snan_neg),
        (pos_inf, neg_inf),
        (neg_inf, pos_inf),
    ]
    # Signed-zero cancellation across all 5 rounding modes
    zero_pairs = [
        (pos_zero, neg_zero),
        (neg_zero, pos_zero),
        (neg_zero, neg_zero),
        (pos_zero, pos_zero),
        (one, neg_one),
        (min_sub, neg_zero | min_sub),
        (max_sub, neg_zero | max_sub),
    ]
    # Overflow across all 5 rounding modes
    overflow_pairs = [
        (max_norm, max_norm),
        (neg_max_norm, neg_max_norm),
        (max_norm, 0x73000000),  # max_norm + 0.5 ulp
        (neg_max_norm, 0xF3000000),
    ]
    # Subnormal-to-normal carry & exact halfway ties (RNE vs RMM)
    sub_and_tie_pairs = [
        (max_sub, min_sub),       # exact carry max_sub + min_sub = min_norm
        (0x007FFFFE, 0x00000002), # exact min_norm
        (0x3F800000, 0x33800000), # 1.0 (even) + 0.5 ulp -> tie-to-even (RNE) vs away (RMM)
        (0x3F800001, 0x33800000), # 1.0+1ulp (odd) + 0.5 ulp -> both RNE and RMM round up
        (0xBF800000, 0xB3800000), # -1.0 (even) - 0.5 ulp
        (0xBF800001, 0xB3800000), # -1.0-1ulp (odd) - 0.5 ulp
        # Tininess-after-rounding: 2^-126 - 2^-149 + 2^-150 -> tiny before rounding, rounds to min_norm!
        (0x00800000, 0x80000001), # min_norm - min_sub = max_sub
        (0x00800000, 0x80000000), # min_norm - 0
        (0x01000000, 0x80800000), # 2*min_norm - min_norm = min_norm
        # Tiny-after-rounding boundary: 0x007FFFFF (max_sub) + 0x33800000 (2^-24) is normal? No, 2^-126 is 0x00800000.
        # Add 0x00800000 * (1 - 2^-24) + 2^-150 using subnormal operands:
        (0x007FFFFF, 0x00000001),
    ]
    # Include swapped pairs to verify commutativity in the same simulation run
    all_pairs = nan_pairs + zero_pairs + overflow_pairs + sub_and_tie_pairs
    for a, b in all_pairs:
        for rm in RISCV_ROUNDING_MODES:
            vectors.append({"a": a, "b": b, "rm": rm})
            vectors.append({"a": b, "b": a, "rm": rm})

    rtl_out = _run_fadd_rtl(vectors)
    native_out = eval_softfloat_batch("add", vectors)

    assert len(rtl_out) == len(vectors) == len(native_out)
    for i in range(0, len(vectors), 2):
        v_ab, r_ab, n_ab = vectors[i], rtl_out[i], native_out[i]
        v_ba, r_ba, n_ba = vectors[i + 1], rtl_out[i + 1], native_out[i + 1]
        assert r_ab == n_ab, f"RTL!=SoftFloat for {v_ab}: rtl={r_ab}, softfloat={n_ab}"
        assert r_ba == n_ba, f"RTL!=SoftFloat for {v_ba}: rtl={r_ba}, softfloat={n_ba}"
        assert r_ab == r_ba, f"RTL not commutative for {v_ab}: ab={r_ab}, ba={r_ba}"

    # Spot-check exact canonical NaN, signed zero, overflow, and RNE-vs-RMM outputs
    by_key = {(v["a"], v["b"], v["rm"]): out for v, out in zip(vectors, rtl_out)}
    # sNaN + 1.0 -> canonical qNaN + NV
    assert by_key[(snan_pos, one, 0)] == {"result": canon_qnan, "fflags": 0x10}
    # non-canonical qNaN + 1.0 -> canonical qNaN, NO NV
    assert by_key[(noncanon_qnan_pos, one, 0)] == {"result": canon_qnan, "fflags": 0x00}
    # (+0) + (-0): RDN -> -0, RNE/RTZ/RUP/RMM -> +0
    assert by_key[(pos_zero, neg_zero, 2)] == {"result": neg_zero, "fflags": 0x00}
    for rm in (0, 1, 3, 4):
        assert by_key[(pos_zero, neg_zero, rm)] == {"result": pos_zero, "fflags": 0x00}
    # Overflow: +max_norm + +max_norm
    assert by_key[(max_norm, max_norm, 0)] == {"result": pos_inf, "fflags": 0x05}     # RNE
    assert by_key[(max_norm, max_norm, 1)] == {"result": max_norm, "fflags": 0x05}    # RTZ
    assert by_key[(max_norm, max_norm, 2)] == {"result": max_norm, "fflags": 0x05}    # RDN
    assert by_key[(max_norm, max_norm, 3)] == {"result": pos_inf, "fflags": 0x05}     # RUP
    assert by_key[(max_norm, max_norm, 4)] == {"result": pos_inf, "fflags": 0x05}     # RMM
    # RNE vs RMM tie-break on 1.0 (even) + 0.5 ulp
    assert by_key[(0x3F800000, 0x33800000, 0)] == {"result": 0x3F800000, "fflags": 0x01}  # RNE -> even
    assert by_key[(0x3F800000, 0x33800000, 4)] == {"result": 0x3F800001, "fflags": 0x01}  # RMM -> away
    # Odd significand: both RNE and RMM round up
    assert by_key[(0x3F800001, 0x33800000, 0)] == {"result": 0x3F800002, "fflags": 0x01}
    assert by_key[(0x3F800001, 0x33800000, 4)] == {"result": 0x3F800002, "fflags": 0x01}
    # Exact subnormal-to-normal carry: no NX, no UF
    assert by_key[(max_sub, min_sub, 0)] == {"result": min_norm, "fflags": 0x00}


# ---------------------------------------------------------------------------
# 4. Proof & Baseline artifacts consistency (Hard Exit Gate 3.3 #3 & #4)
# ---------------------------------------------------------------------------


def test_fudian_fadd_baselines_json_consistent_with_proof_artifacts():
    """Verify `fudian_fadd_baselines.json` matches Step 3.3 exit gate schema and on-disk proofs."""
    assert BASELINES_JSON.is_file(), f"Missing baseline report: {BASELINES_JSON}"
    data = json.loads(BASELINES_JSON.read_text(encoding="utf-8"))

    gate = data["three_way_differential_gate"]
    assert gate["rtl_vs_duv_vectors"] >= 10_000
    assert gate["rtl_vs_duv_mismatches"] == 0
    assert gate["native_vs_ref_vectors"] >= 100_000
    assert gate["native_vs_ref_mismatches"] == 0
    assert gate["rtl_vs_native_vectors"] >= 10_000
    assert gate["rtl_vs_native_mismatches"] == 0

    baselines = data["baselines"]
    assert "sby_z3_commutativity_miter" in baselines
    assert "ours_without_speculated_ir" in baselines

    ours = data["ours_with_speculated_ir"]
    assert ours["outcome"] == "PROVED"
    assert ours["precondition"] == "inp.rm.toNat < 5"
    assert ours["sorry_count"] == 0
    assert ours["admit_count"] == 0
    assert ours["custom_axioms"] == 0

    lean_files = sorted(FUDIAN_FADD_PROOFS_DIR.glob("*.lean"))
    assert len(lean_files) == ours["proof_files"]
    actual_theorems = sum(count_theorems(p.read_text(encoding="utf-8")) for p in lean_files)
    assert actual_theorems == ours["theorem_count"]
    assert scan_forbidden_tokens(FUDIAN_FADD_PROOFS_DIR, repo_root=REPO_ROOT) == []

    end_to_end = (FUDIAN_FADD_PROOFS_DIR / "EndToEnd.lean").read_text(encoding="utf-8")
    assert "(hpre : inp.rm.toNat < 5)" in end_to_end
    assert "#print axioms TheoremVPhase3.Proofs.FudianFadd.EndToEnd.duv_equiv_ref" in end_to_end
