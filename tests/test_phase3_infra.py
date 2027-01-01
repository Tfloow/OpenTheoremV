"""Unit & integration tests for Phase 3 Step 3.1 infrastructure.

Covers:
- Native Lake-managed `diff_filter` executable (`>= 10k` samples in < 2s + 1-in-50k mismatch detection)
- `< 10k` `lake env lean --run` path and `input_filter` / IEEE-754 f32 sample generation
- `TheoremVPhase3` LRAT axiom auditing and `audit_all_proofs(..., lib_name="TheoremVPhase3")`
- Preconditioned edge audit snippets, end-to-end composition, and prover prompts
- `RefSpec` Protocol dispatch (`PythonRefSpec` and custom C-style specs)
- `Option Ref.Output` handshake `DuvWrapper` generation for variable-latency `FDIV`
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import subprocess
from typing import Dict, Optional, Tuple

import pytest

from agent.diff_filter import (
    NATIVE_MODE_THRESHOLD,
    generate_ieee754_f32_samples,
    generate_operand_samples,
    run_lean_diff_filter,
)
from agent.llm_backend import build_prove_edge_prompt, build_propose_ir_prompt
from agent.models import IRNode, ProofEdge, TransactionProtocol, VerificationTask
from agent.orchestrator import emit_duv_wrapper_lean, emit_end_to_end_composition_lean
from verification.proof_audit import (
    build_edge_audit_snippet,
    format_theorem_binders,
    has_lake,
    is_allowed_axiom,
    lean_env,
)
from verification.ref_translator import PortSpec, PythonRefSpec, RefSpec

REPO_ROOT = Path(__file__).resolve().parent.parent


def _dummy_py_ref(a: int, b: int, rm: int) -> Dict[str, int]:
    return {"res": (a + b) & 0xFFFFFFFF}


def _make_sample_task(
    *,
    mode: Optional[str] = "fixed_latency",
    precondition_lean: Optional[str] = None,
    lean_lib_name: str = "TheoremVPhase3",
) -> VerificationTask:
    ref_spec = PythonRefSpec(
        name="fadd_ref",
        func=_dummy_py_ref,
        inputs=(PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        outputs=(PortSpec("res", 32),),
        lean_module="TheoremVPhase3.Ref.FaddRef",
        lean_namespace="TheoremVPhase3.Ref.FaddRef",
    )
    proto = TransactionProtocol(
        clock_port="clk" if mode != "combinational" else None,
        reset_port="rst" if mode != "combinational" else None,
        reset_active_high=True,
        start_port="in_valid" if mode == "handshake" else None,
        done_port="out_valid" if mode == "handshake" else None,
        latency_cycles=2,
        operand_ports=ref_spec.inputs,
        result_ports=ref_spec.outputs,
        rtl_input_order=("rst", "in_valid", "out_ready", "a", "b", "rm"),
        rtl_output_order=("out_valid", "res"),
        mode=mode,  # type: ignore[arg-type]
        valid_in_port="in_valid" if mode == "handshake" else None,
        ready_in_port="in_ready" if mode == "handshake" else None,
        valid_out_port="out_valid" if mode == "handshake" else None,
        ready_out_port="out_ready" if mode == "handshake" else None,
        max_cycles=25 if mode == "handshake" else 0,
        precondition_lean=precondition_lean,
    )
    return VerificationTask(
        task_id="fadd_test",
        rtl_files=(Path("dummy.v"),),
        top="FADD",
        protocol=proto,
        ref_spec=ref_spec,
        duv_wrapper_fn="duv_eval",
        duv_lean_module="TheoremVPhase3.Generated.Fadd",
        duv_lean_namespace="TheoremVPhase3.Generated.Fadd.FADD",
        proof_namespace="TheoremVPhase3.Proofs.Fadd",
        lean_lib_name=lean_lib_name,
    )


def test_ref_spec_protocol_and_custom_c_ref_dispatch():
    """Both `PythonRefSpec` and custom C-like specs satisfy `RefSpec` without `isinstance` branching."""
    py_spec = PythonRefSpec(
        name="add",
        func=lambda a, b: {"y": (a + b) & 0xFF},
        inputs=(PortSpec("a", 8), PortSpec("b", 8)),
        outputs=(PortSpec("y", 8),),
        lean_module="TheoremV.Ref.Add",
        lean_namespace="TheoremV.Ref.Add",
    )
    assert isinstance(py_spec, RefSpec)
    assert py_spec.eval_native({"a": 10, "b": 20}) == {"y": 30}

    @dataclass(frozen=True)
    class MockCRefSpec:
        name: str
        inputs: Tuple[PortSpec, ...]
        outputs: Tuple[PortSpec, ...]
        lean_module: str
        lean_namespace: str
        entry_fn: str = "eval"

        def translate_to_lean(self, out_lean: Optional[Path] = None) -> str:
            return "-- mock C ref\n"

        def eval_native(self, inputs: Dict[str, int]) -> Dict[str, int]:
            return {"res": inputs["a"] ^ inputs["b"]}

    c_spec = MockCRefSpec(
        name="c_xor",
        inputs=(PortSpec("a", 32), PortSpec("b", 32)),
        outputs=(PortSpec("res", 32),),
        lean_module="TheoremVPhase3.Ref.CXor",
        lean_namespace="TheoremVPhase3.Ref.CXor",
    )
    assert isinstance(c_spec, RefSpec)
    assert c_spec.translate_to_lean() == "-- mock C ref\n"
    assert c_spec.eval_native({"a": 0xF0, "b": 0x0F}) == {"res": 0xFF}


def test_theoremv_phase3_lrat_axiom_and_preconditioned_binders():
    """`proof_audit` allows `TheoremVPhase3` LRAT axioms and formats preconditioned theorems."""
    assert is_allowed_axiom("TheoremV.Proofs.Foo._native.bv_decide.ax_1_0")
    assert is_allowed_axiom("TheoremVPhase3.Proofs.FudianFadd._native.bv_decide.ax_42_3")
    assert not is_allowed_axiom("EvilLib.Fake._native.bv_decide.ax_1_0")

    binders, args = format_theorem_binders("Ref.Input", None)
    assert binders == "(inp : Ref.Input)"
    assert args == "inp"

    p_binders, p_args = format_theorem_binders("Ref.Input", "inp.rm.toNat < 5")
    assert p_binders == "(inp : Ref.Input) (hpre : inp.rm.toNat < 5)"
    assert p_args == "inp hpre"

    snippet = build_edge_audit_snippet(
        edge_module="TheoremVPhase3.Proofs.Fadd.Edge_DUV_to_REF",
        theorem_name="duv_eq_ref",
        ref_module="TheoremVPhase3.Ref.FaddRef",
        ref_input_type="TheoremVPhase3.Ref.FaddRef.Input",
        lhs_module="TheoremVPhase3.Proofs.Fadd.DuvWrapper",
        lhs_qualified_fn="TheoremVPhase3.Proofs.Fadd.DuvWrapper.duv_eval",
        rhs_module="TheoremVPhase3.Ref.FaddRef",
        rhs_qualified_fn="TheoremVPhase3.Ref.FaddRef.eval",
        precondition_lean="inp.rm.toNat < 5",
    )
    assert "example (inp : TheoremVPhase3.Ref.FaddRef.Input) (hpre : inp.rm.toNat < 5)" in snippet
    assert "TheoremVPhase3.Proofs.Fadd.Edge_DUV_to_REF.duv_eq_ref inp hpre" in snippet


def test_preconditioned_composition_and_prompts():
    """Preconditions propagate identically to `EndToEnd.lean` and prover prompts."""
    task = _make_sample_task(mode="fixed_latency", precondition_lean="inp.rm.toNat < 5")
    duv = IRNode("DUV", "duv", "TheoremVPhase3.Proofs.Fadd.DuvWrapper", "TheoremVPhase3.Proofs.Fadd.DuvWrapper", "duv_eval")
    ir1 = IRNode("IR1", "spec_ir", "TheoremVPhase3.Proofs.Fadd.IR1", "TheoremVPhase3.Proofs.Fadd.IR1", "eval")
    ref = IRNode("REF", "ref", "TheoremVPhase3.Ref.FaddRef", "TheoremVPhase3.Ref.FaddRef", "eval")
    e0 = ProofEdge("DUV", "IR1", "duv_eq_ir1", "TheoremVPhase3.Proofs.Fadd.Edge_DUV_to_IR1")
    e1 = ProofEdge("IR1", "REF", "ir1_eq_ref", "TheoremVPhase3.Proofs.Fadd.Edge_IR1_to_REF")

    _mod, _thm, comp_code = emit_end_to_end_composition_lean(task, [duv, ir1, ref], [e0, e1])
    assert "theorem duv_equiv_ref (inp : TheoremVPhase3.Ref.FaddRef.Input) (hpre : inp.rm.toNat < 5) :" in comp_code
    assert "have h0 := TheoremVPhase3.Proofs.Fadd.Edge_DUV_to_IR1.duv_eq_ir1 inp hpre" in comp_code
    assert "have h1 := TheoremVPhase3.Proofs.Fadd.Edge_IR1_to_REF.ir1_eq_ref inp hpre" in comp_code

    edge_prompt = build_prove_edge_prompt(
        duv,
        ir1,
        e0,
        precondition_lean=task.protocol.precondition_lean,
        ref_input_type=f"{task.ref_spec.lean_namespace}.Input",
        forbid_canonical_writes=True,
        proofs_dir_hint="lean-phase3/TheoremVPhase3/Proofs/",
    )
    assert "(hpre : inp.rm.toNat < 5)" in edge_prompt
    assert "lean-phase3/TheoremVPhase3/Proofs/" in edge_prompt

    ir_prompt = build_propose_ir_prompt(task, duv, ref, forbid_canonical_writes=True)
    assert "lean-phase3/TheoremVPhase3/Proofs/" in ir_prompt


def test_handshake_option_ref_output_duv_wrapper():
    """Handshake mode emits `Option Ref.Output` wrapper with `runUntilValid` and `ref_eval_opt` (Decision D7)."""
    task = _make_sample_task(mode="handshake", precondition_lean="inp.rm.toNat < 5")
    wrapper = emit_duv_wrapper_lean(task)
    assert "def runUntilValid (fuel : Nat)" in wrapper
    assert ": Option TheoremVPhase3.Ref.FaddRef.Output :=" in wrapper
    assert "if out.out_valid == 1#1 then" in wrapper
    assert "runUntilValid 25 st2" in wrapper
    assert "out_ready := 1#1" in wrapper
    assert "def ref_eval_opt (inp : TheoremVPhase3.Ref.FaddRef.Input) : Option TheoremVPhase3.Ref.FaddRef.Output :=" in wrapper
    assert "some (TheoremVPhase3.Ref.FaddRef.eval inp)" in wrapper


def test_input_filter_and_ieee754_f32_corpus_respect_preconditions():
    """Precondition `input_filter` and IEEE-754 f32 generator never emit invalid rounding modes."""
    specs = (PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3))
    filtered = generate_operand_samples(specs, num_samples=128, seed=7, input_filter=lambda r: r["rm"] < 5)
    assert len(filtered) == 128
    assert all(r["rm"] < 5 for r in filtered)

    f32 = generate_ieee754_f32_samples(specs, num_samples=2000, seed=7)
    assert len(f32) == 2000
    assert all(r["rm"] < 5 for r in f32)
    # Canonical qNaN (0x7FC00000) and -0.0 (0x80000000) are included in corner cross-product
    a_vals = {r["a"] for r in f32}
    assert 0x7FC00000 in a_vals
    assert 0x80000000 in a_vals


def test_native_diff_filter_100k_and_interpret_below_10k():
    """Native `diff_filter` runs 100k samples fast and catches a 1-in-50k mismatch; <10k uses `lean --run`."""
    if not has_lake():
        pytest.skip("lake not installed")

    lean_dir = REPO_ROOT / "lean"
    mod_name = "TheoremV.TestNativeFilterTmp"
    mod_path = lean_dir / "TheoremV" / "TestNativeFilterTmp.lean"
    mod_src = (
        "namespace TheoremV.TestNativeFilterTmp\n"
        "structure Input where\n"
        "  a : BitVec 32 := 0#32\n"
        "  deriving Repr, DecidableEq, BEq\n"
        "structure Output where\n"
        "  y : BitVec 32 := 0#32\n"
        "  deriving Repr, DecidableEq, BEq\n"
        "def lhs (inp : Input) : Output := { y := inp.a + 1#32 }\n"
        "def rhsOk (inp : Input) : Output := { y := inp.a + 1#32 }\n"
        "def rhsBug (inp : Input) : Output :=\n"
        "  if inp.a == 50000#32 then { y := inp.a + 2#32 } else { y := inp.a + 1#32 }\n"
        "end TheoremV.TestNativeFilterTmp\n"
    )
    in_specs = (PortSpec("a", 32),)
    out_specs = (PortSpec("y", 32),)
    lhs_node = IRNode("LHS", "duv", mod_name, mod_name, "lhs")
    rhs_ok = IRNode("RHS_OK", "ref", mod_name, mod_name, "rhsOk")
    rhs_bug = IRNode("RHS_BUG", "ref", mod_name, mod_name, "rhsBug")

    try:
        mod_path.write_text(mod_src, encoding="utf-8")
        build = subprocess.run(
            ["lake", "build", mod_name],
            cwd=lean_dir,
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert build.returncode == 0, f"lake build {mod_name} failed:\n{build.stdout}\n{build.stderr}"
        # 1. Small batch (< 10k) uses interpret (`lake env lean --run`)
        small_samples = [{"a": i} for i in range(64)]
        assert len(small_samples) < NATIVE_MODE_THRESHOLD
        res_small = run_lean_diff_filter(
            lhs=lhs_node,
            rhs=rhs_ok,
            input_type=f"{mod_name}.Input",
            input_specs=in_specs,
            output_specs=out_specs,
            lean_dir=lean_dir,
            samples=small_samples,
            mode="auto",
        )
        assert res_small.passed, f"Small interpret filter failed: {res_small.error}"
        assert res_small.tested_samples == 64

        # 2. Large batch (100,000 samples) triggers native `lean_exe diff_filter` and catches 1-in-50k bug
        big_samples = [{"a": i} for i in range(100_000)]
        res_bug = run_lean_diff_filter(
            lhs=lhs_node,
            rhs=rhs_bug,
            input_type=f"{mod_name}.Input",
            input_specs=in_specs,
            output_specs=out_specs,
            lean_dir=lean_dir,
            samples=big_samples,
            mode="auto",
            timeout_s=60.0,
        )
        assert not res_bug.passed
        assert res_bug.tested_samples == 100_000
        assert res_bug.mismatches == 1
        assert res_bug.first_counterexample is not None
        assert res_bug.first_counterexample["inputs"] == {"a": 50000}
    finally:
        mod_path.unlink(missing_ok=True)
