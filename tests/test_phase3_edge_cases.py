"""TDD edge-case and quirk tests for Phase 3 Steps 3.0–3.3.

Covers:
- Step 3.0: Yosys frontend quoting for paths with spaces, empty `-D` defines,
  and `max_deriving_fields` boundary behavior in `compiler/lean_emitter.py`.
- Step 3.1: `diff_filter` zero-sample / exhausted `input_filter` soundness,
  `generate_operand_samples(num_samples=0)`, and `proof_audit` prefix spoofing /
  `sorryAx` / whitespace-only precondition handling.
- Step 3.2: `c_ref_translator` parameter-mismatch error handling, non-flag
  functions with `fflags` output port, and `softfloat_oracle` edge vectors /
  invalid op rejection.
- Step 3.3: `ThreeWayValidationResult` gate boundaries, simulator output-length
  truncation guard, `fadd_input_filter` bounds, and `FADD.v` Yosys cell census.
"""

from __future__ import annotations

import tempfile
from pathlib import Path
from unittest.mock import patch

import pytest

from agent.diff_filter import generate_operand_samples, run_lean_diff_filter
from agent.models import IRNode
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import COMB_CELL_TYPES, DFF_CELL_TYPES, parse_yosys_json
from compiler.lean_emitter import DEFAULT_MAX_DERIVING_FIELDS, emit_design_lean
from verification.c_ref_translator import CRefSpec, translate_c_ref_to_lean
from verification.fudian_cocotb_oracle import (
    ThreeWayValidationResult,
    validate_fudian_comb_three_way,
)
from verification.proof_audit import format_theorem_binders, is_allowed_axiom
from verification.ref_translator import PortSpec
from verification.softfloat_oracle import (
    SOFTFLOAT_DIR,
    eval_softfloat_batch,
    generate_f32_binary_test_vectors,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# Step 3.0 — Compiler scalability & frontend hardening
# ---------------------------------------------------------------------------


def test_frontend_quotes_paths_with_spaces(tmp_path: Path):
    """Yosys frontend must handle spaces in RTL file paths, include dirs, and out_json."""
    rtl_dir = tmp_path / "my rtl dir"
    inc_dir = tmp_path / "my inc dir"
    out_dir = tmp_path / "my out dir"
    rtl_dir.mkdir()
    inc_dir.mkdir()
    out_dir.mkdir()

    (inc_dir / "cfg.vh").write_text("`define W 8\n", encoding="utf-8")
    rtl_file = rtl_dir / "spaced mod.v"
    rtl_file.write_text(
        '`include "cfg.vh"\n'
        "module spaced_mod(input [`W-1:0] a, output [`W-1:0] y);\n"
        "  assign y = ~a;\n"
        "endmodule\n",
        encoding="utf-8",
    )
    out_json = out_dir / "spaced out.json"

    raw, json_path = elaborate_to_yosys_json(
        [rtl_file],
        top="spaced_mod",
        out_json=out_json,
        include_dirs=[inc_dir],
    )
    assert json_path.is_file()
    design = parse_yosys_json(raw, top="spaced_mod")
    assert "spaced_mod" in design.modules


def test_frontend_ignores_empty_defines(tmp_path: Path):
    """Empty or whitespace-only entries in `defines` must not emit bare `-D` flags."""
    rtl_file = tmp_path / "simple.v"
    rtl_file.write_text(
        "module simple(input [7:0] a, output [7:0] y);\n"
        "  assign y = a;\n"
        "endmodule\n",
        encoding="utf-8",
    )
    raw, _ = elaborate_to_yosys_json(
        [rtl_file],
        top="simple",
        defines=["", "   ", "-D"],
    )
    design = parse_yosys_json(raw, top="simple")
    assert "simple" in design.modules


def test_lean_emitter_large_struct_deriving_boundary(tmp_path: Path):
    """Exactly `DEFAULT_MAX_DERIVING_FIELDS` derives Repr/DecidableEq; +1 derives Inhabited only."""
    def _build_reg_mod(n_regs: int, mod_name: str) -> str:
        decls = "\n".join(f"  reg [3:0] r{i};" for i in range(n_regs))
        upds = "\n".join(f"    r{i} <= d + 4'd{i % 16};" for i in range(n_regs))
        xors = " ^ ".join(f"r{i}" for i in range(n_regs))
        return (
            f"module {mod_name}(input clk, input [3:0] d, output [3:0] y);\n"
            f"{decls}\n"
            "  always @(posedge clk) begin\n"
            f"{upds}\n"
            "  end\n"
            f"  assign y = {xors};\n"
            "endmodule\n"
        )

    f_eq = tmp_path / "eq_limit.v"
    f_eq.write_text(_build_reg_mod(DEFAULT_MAX_DERIVING_FIELDS, "eq_limit"), encoding="utf-8")
    raw_eq, _ = elaborate_to_yosys_json([f_eq], top="eq_limit")
    lean_eq = emit_design_lean(parse_yosys_json(raw_eq, top="eq_limit"), "TheoremV.Test.EqLimit")
    assert lean_eq.count("  deriving Repr, DecidableEq, Inhabited\n") == 3
    assert lean_eq.count("  deriving Inhabited\n") == 0

    f_over = tmp_path / "over_limit.v"
    f_over.write_text(_build_reg_mod(DEFAULT_MAX_DERIVING_FIELDS + 1, "over_limit"), encoding="utf-8")
    raw_over, _ = elaborate_to_yosys_json([f_over], top="over_limit")
    lean_over = emit_design_lean(parse_yosys_json(raw_over, top="over_limit"), "TheoremV.Test.OverLimit")
    assert lean_over.count("  deriving Repr, DecidableEq, Inhabited\n") == 2
    assert lean_over.count("  deriving Inhabited\n") == 1


# ---------------------------------------------------------------------------
# Step 3.1 — Native diff_filter, preconditions & proof_audit
# ---------------------------------------------------------------------------


def test_generate_operand_samples_zero_num_samples():
    """Requesting 0 samples must return an empty list, not 1 corner sample."""
    specs = (PortSpec("a", 8), PortSpec("b", 8))
    assert generate_operand_samples(specs, num_samples=0, seed=1) == []


def test_diff_filter_rejects_zero_samples_and_exhausted_input_filter():
    """Differential filter must never report `passed=True` when 0 samples were tested."""
    lhs = IRNode("LHS", "duv", "TheoremV.FakeMod", "TheoremV.FakeMod", "lhs")
    rhs = IRNode("RHS", "ref", "TheoremV.FakeMod", "TheoremV.FakeMod", "rhs")
    in_specs = (PortSpec("a", 8),)
    out_specs = (PortSpec("y", 8),)

    res_empty = run_lean_diff_filter(
        lhs=lhs,
        rhs=rhs,
        input_type="TheoremV.FakeMod.Input",
        input_specs=in_specs,
        output_specs=out_specs,
        lean_dir=REPO_ROOT / "lean",
        samples=[],
    )
    assert not res_empty.passed
    assert res_empty.tested_samples == 0
    assert "no samples" in (res_empty.error or "").lower()

    res_filtered = run_lean_diff_filter(
        lhs=lhs,
        rhs=rhs,
        input_type="TheoremV.FakeMod.Input",
        input_specs=in_specs,
        output_specs=out_specs,
        lean_dir=REPO_ROOT / "lean",
        num_samples=16,
        input_filter=lambda _row: False,
    )
    assert not res_filtered.passed
    assert res_filtered.tested_samples == 0
    assert "no samples" in (res_filtered.error or "").lower()


def test_proof_audit_lrat_prefix_spoof_sorry_ax_and_blank_precondition():
    """LRAT axiom regex rejects spoofed prefixes and `sorryAx`; blank preconditions are omitted."""
    assert not is_allowed_axiom("TheoremVPhase3Evil.Foo._native.bv_decide.ax_1_0")
    assert not is_allowed_axiom("TheoremVEvil.Foo._native.bv_decide.ax_1_0")
    assert not is_allowed_axiom("sorryAx")
    assert not is_allowed_axiom("TheoremVPhase3.Foo.my_custom_axiom")
    assert is_allowed_axiom("TheoremVPhase3.Proofs.FudianFadd.Edge._native.bv_decide.ax_0_12")

    binders, args = format_theorem_binders("Ref.Input", "   \t  ")
    assert binders == "(inp : Ref.Input)"
    assert args == "inp"


# ---------------------------------------------------------------------------
# Step 3.2 — c_ref_translator & softfloat_oracle
# ---------------------------------------------------------------------------


def test_c_ref_translator_entry_param_count_mismatch_raises_value_error(tmp_path: Path):
    """Mismatched C entry parameter count vs `spec.inputs` raises `ValueError`, not `IndexError`."""
    c_file = tmp_path / "three_args.c"
    c_file.write_text(
        "#include <stdint.h>\n"
        "uint32_t add3(uint32_t x, uint32_t y, uint32_t z) { return x + y + z; }\n",
        encoding="utf-8",
    )
    spec = CRefSpec(
        name="add3",
        sources=(c_file,),
        entry_c_fn="add3",
        inputs=(PortSpec("a", 32), PortSpec("b", 32)),
        outputs=(PortSpec("result", 32),),
        lean_module="TheoremV.TestAdd3",
        lean_namespace="TheoremV.TestAdd3",
    )
    with pytest.raises(ValueError, match="parameter"):
        translate_c_ref_to_lean(spec)


def test_c_ref_translator_pure_fn_with_fflags_output_emits_explicit_fflags(tmp_path: Path):
    """Pure C function with declared `fflags` output port must explicitly emit `fflags := 0#5`."""
    c_file = tmp_path / "pure_add.c"
    c_file.write_text(
        "#include <stdint.h>\n"
        "uint32_t pure_add(uint32_t a, uint32_t b) { return a + b; }\n",
        encoding="utf-8",
    )
    spec = CRefSpec(
        name="pure_add",
        sources=(c_file,),
        entry_c_fn="pure_add",
        inputs=(PortSpec("a", 32), PortSpec("b", 32)),
        outputs=(PortSpec("result", 32), PortSpec("fflags", 5)),
        lean_module="TheoremV.TestPureAdd",
        lean_namespace="TheoremV.TestPureAdd",
    )
    lean_code = translate_c_ref_to_lean(spec)
    assert "result :=" in lean_code
    assert "fflags := 0#5" in lean_code


def test_softfloat_oracle_edge_vectors_and_invalid_op():
    """Verify RISCV IEEE-754 corner semantics, empty batches, corner count, and invalid op error."""
    if not (SOFTFLOAT_DIR / "source" / "f32_add.c").is_file():
        pytest.skip("third_party/berkeley-softfloat-3 submodule not initialized")

    assert eval_softfloat_batch("add", []) == []
    assert len(generate_f32_binary_test_vectors(num_random=0, seed=1)) == 17 * 17 * 5

    with pytest.raises(RuntimeError):
        eval_softfloat_batch("sub", [{"a": 0, "b": 0, "rm": 0}])  # type: ignore[arg-type]

    edge_vecs = [
        {"a": 0x7F800001, "b": 0x3F800000, "rm": 0},  # sNaN + 1.0 -> canonical qNaN, NV
        {"a": 0x7FC00001, "b": 0x3F800000, "rm": 0},  # non-canonical qNaN + 1.0 -> canonical qNaN, no flags
        {"a": 0x7F800000, "b": 0xFF800000, "rm": 0},  # +inf + -inf -> canonical qNaN, NV
        {"a": 0x00000000, "b": 0x80000000, "rm": 0},  # +0.0 + -0.0 (RNE) -> +0.0
        {"a": 0x00000000, "b": 0x80000000, "rm": 2},  # +0.0 + -0.0 (RDN) -> -0.0
    ]
    out = eval_softfloat_batch("add", edge_vecs)
    assert out == [
        {"result": 0x7FC00000, "fflags": 0x10},
        {"result": 0x7FC00000, "fflags": 0x00},
        {"result": 0x7FC00000, "fflags": 0x10},
        {"result": 0x00000000, "fflags": 0x00},
        {"result": 0x80000000, "fflags": 0x00},
    ]


# ---------------------------------------------------------------------------
# Step 3.3 — Fudian FADD & three-way validation
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "overrides",
    [
        {"rtl_vs_lean_duv_cycles": 9_999},
        {"rtl_vs_lean_duv_mismatches": 1},
        {"native_vs_lean_ref_vectors": 0},
        {"native_vs_lean_ref_mismatches": 1},
        {"rtl_vs_native_vectors": 0},
        {"rtl_vs_native_mismatches": 1},
    ],
)
def test_three_way_validation_result_rejects_boundary_failures(overrides: dict):
    """Any single failing dimension must fail `ThreeWayValidationResult.passed`."""
    base = dict(
        top="FADD",
        op="add",
        rtl_vs_lean_duv_cycles=10_000,
        rtl_vs_lean_duv_mismatches=0,
        native_vs_lean_ref_vectors=100_000,
        native_vs_lean_ref_mismatches=0,
        rtl_vs_native_vectors=10_000,
        rtl_vs_native_mismatches=0,
        elapsed_s=1.0,
    )
    assert ThreeWayValidationResult(**base).passed
    base.update(overrides)
    assert not ThreeWayValidationResult(**base).passed


def test_validate_fudian_comb_three_way_rejects_truncated_rtl_outputs(tmp_path: Path):
    """Truncated simulator output rows must raise `RuntimeError` instead of silently zipping."""
    fake_rtl = tmp_path / "FADD.v"
    fake_rtl.write_text("module FADD(); endmodule\n", encoding="utf-8")
    fake_spec = CRefSpec(
        name="fake",
        sources=(),
        entry_c_fn="fake",
        inputs=(PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        outputs=(PortSpec("result", 32), PortSpec("fflags", 5)),
        lean_module="TheoremVPhase3.Ref.Fake",
        lean_namespace="TheoremVPhase3.Ref.Fake",
    )

    with (
        patch(
            "verification.fudian_cocotb_oracle.simulate_rtl_vectors",
            return_value=("verilator", [[0, 0]], 0.01),
        ),
        pytest.raises(RuntimeError, match="output count mismatch"),
    ):
        validate_fudian_comb_three_way(
            rtl_file=fake_rtl,
            top="FADD",
            op="add",
            ref_spec=fake_spec,
            duv_module="TheoremVPhase3.Generated.FudianFadd",
            duv_namespace="TheoremVPhase3.Generated.FudianFadd.FADD",
            lean_dir=REPO_ROOT / "lean-phase3",
            rtl_random_vectors=10,
            ref_random_vectors=10,
        )


def test_fudian_fadd_input_filter_and_budget():
    """`fadd_input_filter` accepts exactly RISC-V `rm ∈ {0..4}` and enforces D2 token cap."""
    from benchmarks.phase3.fudian_fadd import DEFAULT_FADD_MAX_TOKENS, fadd_input_filter

    assert DEFAULT_FADD_MAX_TOKENS == 10_000_000
    for rm in range(5):
        assert fadd_input_filter({"a": 0, "b": 0, "rm": rm})
    for rm in (-1, 5, 6, 7):
        assert not fadd_input_filter({"a": 0, "b": 0, "rm": rm})


def test_fudian_fadd_rtl_cell_census_zero_unsupported():
    """Hard Exit Gate 3.3(1): `FADD.v` elaborates with 0 unsupported Yosys cells."""
    fadd_v = REPO_ROOT / "benchmarks" / "phase3" / "generated_rtl" / "FADD.v"
    if not fadd_v.is_file():
        pytest.skip("benchmarks/phase3/generated_rtl/FADD.v not generated")

    raw, _ = elaborate_to_yosys_json([fadd_v], top="FADD", flatten=False)
    design = parse_yosys_json(raw, top="FADD")
    supported = COMB_CELL_TYPES | DFF_CELL_TYPES
    unsupported = {}
    for mname, mod in design.modules.items():
        for cell in mod.cells.values():
            if not design.is_submodule_cell(cell) and cell.cell_type not in supported:
                unsupported.setdefault(mname, set()).add(cell.cell_type)
    assert unsupported == {}, f"Unsupported Yosys cells in FADD.v: {unsupported}"


def test_fudian_fadd_task_uses_lean_package_and_root_module_exists():
    """Interrogation #4/#5: `make_fudian_fadd_task()` keeps package mode and root module exists."""
    from benchmarks.phase3.fudian_fadd import make_fudian_fadd_task

    assert make_fudian_fadd_task().use_lean_package is True
    assert (REPO_ROOT / "lean-phase3" / "TheoremVPhase3.lean").is_file()


def test_strip_lean_comments_handles_char_literal_inside_interpolated_string():
    """Interrogation #7: `s!"{'"'}"` must not desynchronize `scan_forbidden_tokens`."""
    from verification.proof_audit import count_theorems, discover_proof_files, scan_forbidden_tokens

    src = (
        "namespace TheoremV.Bypass\n"
        "def trick : String := s!\"{'\"'}\"\n"
        "theorem bogus : False := by\n"
        "  sorry\n"
        "end TheoremV.Bypass\n"
    )
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "Bypass.lean"
        p.write_text(src, encoding="utf-8")
        hits = scan_forbidden_tokens(Path(td), repo_root=Path(td))
        assert len(hits) == 1
        assert "sorry" in hits[0]
        assert count_theorems(src) == 1
        assert discover_proof_files(Path(td)) == [p]


def test_validate_counterexample_and_confirm_bug_enforce_input_filter():
    """Interrogation #2: precondition-violating witnesses cannot pass validation or confirm bugs."""
    from agent.llm_backend import validate_counterexample
    from benchmarks.phase3.fudian_fadd import make_fudian_fadd_task
    from verification.bug_replay import confirm_bug_in_sim

    task = make_fudian_fadd_task()
    bad_cex = {"a": 0x3F800000, "b": 0x33000000, "rm": 6}
    reason = validate_counterexample(bad_cex, task.protocol.operand_ports, input_filter=task.input_filter)
    assert reason is not None
    assert "input_filter" in reason
    with pytest.raises(ValueError, match="input_filter"):
        confirm_bug_in_sim(task, bad_cex)


def test_run_lean_diff_filter_applies_input_filter_to_explicit_samples():
    """Interrogation #3: `input_filter` filters explicit `samples` and `sample_generator` inputs."""
    from agent.diff_filter import run_lean_diff_filter
    from agent.models import IRNode

    res = run_lean_diff_filter(
        IRNode("L", "duv", "M", "M", "lhs"),
        IRNode("R", "ref", "M", "M", "rhs"),
        "M.Input",
        [PortSpec("a", 8), PortSpec("rm", 3)],
        [PortSpec("y", 8)],
        REPO_ROOT / "lean",
        samples=[{"a": 1, "rm": 6}],
        input_filter=lambda row: row["rm"] < 5,
    )
    assert not res.passed
    assert res.tested_samples == 0
    assert res.error is not None

    res_gen = run_lean_diff_filter(
        IRNode("L", "duv", "M", "M", "lhs"),
        IRNode("R", "ref", "M", "M", "rhs"),
        "M.Input",
        [PortSpec("a", 8), PortSpec("rm", 3)],
        [PortSpec("y", 8)],
        REPO_ROOT / "lean",
        sample_generator=lambda: [{"a": 1, "rm": 6}],
        input_filter=lambda row: row["rm"] < 5,
    )
    assert not res_gen.passed
    assert res_gen.tested_samples == 0
    assert res_gen.error is not None


def test_c_ref_translator_interrogation_regressions():
    """Interrogation #8-#11: nested struct assign, `/=`/`%=`, negative `for` bound, `softfloat_exceptionFlags++`."""
    import subprocess

    from verification.c_ref_translator import CRefSpec, translate_c_ref_to_lean
    from verification.proof_audit import lean_env

    with tempfile.TemporaryDirectory() as td:
        t = Path(td)
        cases = [
            (
                "nested_struct",
                """
#include <stdint.h>
struct Inner { uint32_t x; };
struct Outer { struct Inner inner; uint32_t y; };
uint32_t f(uint32_t a) {
    struct Outer s;
    s.inner.x = a;
    s.y = 1;
    return s.inner.x + s.y;
}
""",
                (PortSpec("a", 32),),
                (PortSpec("res", 32),),
            ),
            (
                "compound_div_mod",
                """
#include <stdint.h>
uint32_t f(uint32_t x, uint32_t y) {
    x /= y;
    x %= y;
    return x;
}
""",
                (PortSpec("x", 32), PortSpec("y", 32)),
                (PortSpec("res", 32),),
            ),
            (
                "neg_for_bound",
                """
#include <stdint.h>
int32_t f(int32_t a) {
    int32_t acc = a;
    for (int i = -2; i < 3; i++) {
        acc += i;
    }
    return acc;
}
""",
                (PortSpec("a", 32),),
                (PortSpec("res", 32),),
            ),
            (
                "flags_inc",
                """
#include <stdint.h>
extern uint8_t softfloat_exceptionFlags;
uint32_t f(uint32_t a) {
    softfloat_exceptionFlags++;
    return a;
}
""",
                (PortSpec("a", 32),),
                (PortSpec("result", 32), PortSpec("fflags", 5)),
            ),
        ]
        for name, src, ins, outs in cases:
            c = t / f"{name}.c"
            c.write_text(src, encoding="utf-8")
            lean_code = translate_c_ref_to_lean(
                CRefSpec(
                    name=name,
                    sources=(c,),
                    entry_c_fn="f",
                    inputs=ins,
                    outputs=outs,
                    lean_module=f"T_{name}",
                    lean_namespace=f"T_{name}",
                )
            )
            lf = t / f"{name}.lean"
            lf.write_text(lean_code, encoding="utf-8")
            proc = subprocess.run(["lean", str(lf)], env=lean_env(), capture_output=True, text=True)
            assert proc.returncode == 0, f"{name} failed Lean typecheck:\n{proc.stdout}{proc.stderr}\n{lean_code}"
