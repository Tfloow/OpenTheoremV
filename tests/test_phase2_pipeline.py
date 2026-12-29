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


def test_sby_baseline_verifies_shift_add_mul():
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
            assert(product == ({8'd0, a_hold} * {8'd0, b_hold}));
        end
    end
endmodule
"""
    res = run_sby_bmc(
        name="unit_mul",
        rtl_files=[REPO_ROOT / "benchmarks/phase2/shift_add_mul.v"],
        miter_sv=miter,
        miter_top="miter_mul_unit",
        depth=12,
        timeout_s=30.0,
    )
    assert res.status == "PASS", res.detail
