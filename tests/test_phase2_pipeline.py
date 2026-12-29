"""Unit & integration tests for Phase 2 Speculated IR prover, bug replay, and sby baseline."""

from __future__ import annotations

from pathlib import Path

from agent.diff_filter import generate_operand_samples
from agent.models import IRNode, ProofEdge, content_fingerprint
from agent.orchestrator import emit_duv_wrapper_lean, emit_end_to_end_composition_lean
from agent.subagent_prover import extract_counterexample_from_lean_output
from scripts.verify_phase2 import build_phase2_tasks
from verification.bug_replay import build_transaction_vectors, confirm_bug_in_sim
from verification.ref_translator import PortSpec
from verification.sby_baseline import run_sby_bmc

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_generate_operand_samples_includes_corners_and_respects_count():
    specs = (PortSpec("a", 8), PortSpec("b", 8))
    samples = generate_operand_samples(specs, num_samples=256, seed=42)
    assert len(samples) == 256
    assert {"a": 0, "b": 0} in samples
    assert {"a": 255, "b": 255} in samples
    # Injected rare bug (0xAD, 0xDE) should escape shallow 256-sample random filter
    assert {"a": 0xAD, "b": 0xDE} not in samples


def test_extract_counterexample_from_bv_decide_output():
    sample_err = (
        "The prover found a counterexample, consider the following assignment:\n"
        "a = 0xad#8\n"
        "b = 0xde#8\n"
    )
    cex = extract_counterexample_from_lean_output(sample_err, ["a", "b"])
    assert cex == {"a": 0xAD, "b": 0xDE}


def test_emit_duv_wrapper_and_end_to_end_composition():
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    wrapper = emit_duv_wrapper_lean(task)
    assert "def runSteps" in wrapper
    assert "def eval (inp : TheoremV.Ref.ShiftAddMul.Input)" in wrapper

    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    edges = [
        ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1"),
        ProofEdge("IR1", "REF", "ir1_eq_ref", f"{task.proof_namespace}.Edge_IR1_to_REF"),
    ]
    mod, thm, code = emit_end_to_end_composition_lean(task, [duv, ir1, ref], edges)
    assert mod == f"{task.proof_namespace}.EndToEnd"
    assert thm == f"{task.proof_namespace}.EndToEnd.duv_equiv_ref"
    assert "Eq.trans h0 h1" in code
    assert f"#print axioms {thm}" in code


def test_fingerprint_changes_only_for_modified_side():
    fp_ir_ref_before = content_fingerprint("ir_v1", "ref_v1")
    fp_ir_ref_after = content_fingerprint("ir_v1", "ref_v1")
    fp_duv_ir_before = content_fingerprint("duv_buggy", "ir_v1")
    fp_duv_ir_after = content_fingerprint("duv_fixed", "ir_v1")
    assert fp_ir_ref_before == fp_ir_ref_after
    assert fp_duv_ir_before != fp_duv_ir_after


def test_cocotb_bug_confirmation_reproduces_injected_bug_and_accepts_clean_rtl():
    tasks = build_phase2_tasks(soundness_cycles=10_000)
    clean_task = tasks[0]
    buggy_task = tasks[3]

    # Triggering input (0xAD, 0xDE) MUST be confirmed on unmodified buggy RTL via cocotb + Verilator
    bug_res = confirm_bug_in_sim(buggy_task, {"a": 0xAD, "b": 0xDE})
    assert bug_res.confirmed is True
    assert bug_res.simulator == "verilator"
    assert bug_res.ref_outputs == {"product": (0xAD * 0xDE) & 0xFFFF}
    assert bug_res.rtl_outputs == {"product": ((0xAD * 0xDE) & 0xFFFF) ^ 1}
    assert bug_res.repro_script is not None

    # Same input on clean RTL must NOT report a bug
    clean_res = confirm_bug_in_sim(clean_task, {"a": 0xAD, "b": 0xDE})
    assert clean_res.confirmed is False
    assert clean_res.rtl_outputs == clean_res.ref_outputs


def test_sby_baseline_non_vacuous_at_depth_13():
    miter = """
module miter_mul_unit (
    input logic clk,
    input logic [7:0] a_in,
    input logic [7:0] b_in
);
    logic rst, start, done;
    logic [15:0] product;
    logic [3:0] cyc = 0;
    logic [7:0] a_hold, b_hold;
    assign rst   = (cyc < 2);
    assign start = (cyc == 2);
    shift_add_mul dut (.clk(clk), .rst(rst), .start(start), .a(a_hold), .b(b_hold), .done(done), .product(product));
    always_ff @(posedge clk) begin
        if (cyc == 0) begin a_hold <= a_in; b_hold <= b_in; end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
        end
    end
endmodule
"""
    res = run_sby_bmc(
        name="unit_mul",
        rtl_files=[REPO_ROOT / "benchmarks/phase2/shift_add_mul.v"],
        miter_sv=miter,
        miter_top="miter_mul_unit",
        depth=13,
        timeout_s=30.0,
    )
    assert res.status == "PASS", res.detail

    # Sanity check: depth=13 must actually execute the assertion at cyc == 11 (step 12)
    fail_miter = miter.replace("assert(done == 1'b1);", "assert(1'b0);")
    fail_res = run_sby_bmc(
        name="unit_mul_non_vacuous",
        rtl_files=[REPO_ROOT / "benchmarks/phase2/shift_add_mul.v"],
        miter_sv=fail_miter,
        miter_top="miter_mul_unit",
        depth=13,
        timeout_s=30.0,
    )
    assert fail_res.status == "FAIL", fail_res.detail


def test_gemini_extract_code_block_strips_language_tag():
    from agent.llm_backend import GeminiAGYBackend

    raw = "Here is the fix:\n```verilog\nmodule m();\nendmodule\n```\n"
    assert GeminiAGYBackend._extract_code_block(raw, "") == "module m();\nendmodule\n"


def test_extract_counterexample_ignores_trailing_text_and_misclassification():
    err = (
        "The prover found a counterexample, consider the following assignment:\n"
        "a = 0xad#8\n"
        "b = 0xde#8\n"
        "Note: expected a = 0, b = 1\n"
    )
    assert extract_counterexample_from_lean_output(err, ["a", "b"]) == {"a": 0xAD, "b": 0xDE}


def test_proof_audit_hardening():
    import tempfile
    from verification.proof_audit import (
        count_theorems,
        discover_proof_files,
        is_allowed_axiom,
        scan_forbidden_tokens,
    )

    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "TheoremV" / "Proofs"
        p.mkdir(parents=True)
        (p / "Tricky.lean").write_text("def q : Char := '\"'\ntheorem bad : True := by sorry\n", encoding="utf-8")
        assert scan_forbidden_tokens(p, repo_root=Path(td)), "Char literal '\"' must not hide sorry"
        assert count_theorems("@[simp] theorem hidden : True := trivial\n") == 1
        gen_sub = p / "Generated"
        gen_sub.mkdir()
        (gen_sub / "Nested.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
        assert any(f.name == "Nested.lean" for f in discover_proof_files(Path(td) / "TheoremV"))

    assert is_allowed_axiom("evil._native.bv_decide.ax_0_0") is False
    assert is_allowed_axiom("TheoremV.Proofs.Foo._native.bv_decide.ax_0_0") is True


def test_repo_hygiene_detects_kwargs_fstrings_and_var_indirection():
    import ast
    from tests.test_repo_hygiene import find_proprietary_eda_hits

    for snippet in (
        'subprocess.run(cmd=["galaxfv"])',
        'subprocess.run([f"galaxfv"])',
        'TOOL = "galaxfv"\nsubprocess.run([TOOL])',
    ):
        assert find_proprietary_eda_hits(ast.parse(snippet)), snippet


def test_ref_translator_rejects_unsafe_nat_lowering():
    import pytest
    import importlib.util
    import sys
    import tempfile
    from verification.ref_translator import PythonRefSpec, translate_python_ref_to_lean

    src = (
        "def sub_f(a, b):\n    return {'y': a - b}\n"
        "def inv_f(a):\n    return {'y': ~a}\n"
        "def if_f(a, b):\n    if a == 0:\n        x = b\n    else:\n        x = a\n    return {'y': x}\n"
    )
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "bad_refs.py"
        p.write_text(src, encoding="utf-8")
        spec = importlib.util.spec_from_file_location("bad_refs", p)
        mod = importlib.util.module_from_spec(spec)
        sys.modules["bad_refs"] = mod
        spec.loader.exec_module(mod)
        for fn, ins in (
            (mod.sub_f, (PortSpec("a", 8), PortSpec("b", 8))),
            (mod.inv_f, (PortSpec("a", 8),)),
            (mod.if_f, (PortSpec("a", 8), PortSpec("b", 8))),
        ):
            rs = PythonRefSpec(name=fn.__name__, func=fn, inputs=ins, outputs=(PortSpec("y", 8),), lean_module="M", lean_namespace="M")
            with pytest.raises(ValueError):
                translate_python_ref_to_lean(rs)


def test_sby_baseline_accepts_explicit_vhdl_top():
    import shutil
    import tempfile

    miter = """
module miter_vhdl_renamed (input logic clk, input logic [7:0] a_in, input logic [7:0] b_in);
    logic rst, start, done;
    logic [15:0] product;
    logic [3:0] cyc = 0;
    logic [7:0] a_hold, b_hold;
    assign rst = (cyc < 2);
    assign start = (cyc == 2);
    shift_add_mul_vhdl dut (.clk(clk), .rst(rst), .start(start), .a(a_hold), .b(b_hold), .done(done), .product(product));
    always_ff @(posedge clk) begin
        if (cyc == 0) begin a_hold <= a_in; b_hold <= b_in; end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
        end
    end
endmodule
"""
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / "renamed_mul.vhd"
        shutil.copy(REPO_ROOT / "benchmarks/phase2/shift_add_mul_vhdl.vhd", dst)
        res = run_sby_bmc(
            name="renamed_vhdl",
            rtl_files=[dst],
            miter_sv=miter,
            miter_top="miter_vhdl_renamed",
            depth=13,
            timeout_s=30.0,
            vhdl_top="shift_add_mul_vhdl",
        )
        assert res.status == "PASS", res.detail
