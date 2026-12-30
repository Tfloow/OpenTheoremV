#!/usr/bin/env python3
"""Phase 2 exit-gate runner: Speculated-IR proving, baselines, and closed-loop repair.

Runs:
1. Controlled benchmarks in Verilog (`shift_add_mul`), SystemVerilog (`restoring_div`),
   and VHDL (`shift_add_mul_vhdl`) through Stage 1 (>=10,000-cycle soundness gate) and
   Stage 2 (propose -> Lean diff filter -> parallel subagent proving -> compose -> audit).
2. Injected-bug benchmark (`shift_add_mul_buggy`, 1-in-65,536 defect) through Stages 1-3:
   escapes shallow random filter -> caught by formal prover -> confirmed on unmodified RTL
   via cocotb + Verilator against Python REF -> patched -> recompiled & re-validated ->
   reuses intact `IR1 ≡ REF` proof -> re-proved equivalent.
3. Baselines: SymbiYosys (`sby` + Z3) and direct proving without Speculated IR.

Writes JSON + Markdown reports to `benchmarks/phase2/verification_report.{json,md}`.
"""

from __future__ import annotations

import argparse
import json
import logging
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import asdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from agent.agy_backend import (  # noqa: E402
    AGYConfig,
    AntigravitySDKBackend,
    DEFAULT_PLANNER_MODEL,
    DEFAULT_PROVER_MODEL,
)
from agent.agy_cli_backend import (  # noqa: E402
    AGYCLIConfig,
    AntigravityCLIBackend,
    DEFAULT_CLI_EFFORT,
)
from agent.llm_backend import AgentBackend, FallbackAgentBackend, ScriptedBackend  # noqa: E402
from agent.models import (  # noqa: E402
    BugConfirmationResult,
    IRNode,
    ProofEdge,
    TransactionProtocol,
    VerificationReport,
    VerificationTask,
)
from agent.orchestrator import TheoremVOrchestrator  # noqa: E402
from agent.run_artifacts import RunArtifactStore, get_git_metadata  # noqa: E402
from benchmarks.phase2.refs import RESTORING_DIV_REF_SPEC, SHIFT_ADD_MUL_REF_SPEC  # noqa: E402
from verification.diff_validator import MIN_SOUNDNESS_CYCLES  # noqa: E402
from verification.proof_audit import audit_all_proofs, lean_env  # noqa: E402
from verification.ref_translator import PortSpec  # noqa: E402
from verification.sby_baseline import SbyBaselineResult, run_sby_bmc  # noqa: E402

LEAN_DIR = REPO_ROOT / "lean"
BENCH_DIR = REPO_ROOT / "benchmarks" / "phase2"


def _make_shift_add_mul_ir1(proof_ns: str, ref_mod: str, ref_ns: str) -> IRNode:
    """Algorithmic/temporal Speculated IR abstracting the 8-cycle shift-and-add FSM."""
    mod = f"{proof_ns}.IR1"
    code = f"""import {ref_mod}

/-!
# Speculated IR1 (Algorithmic Recurrence): Shift-and-Add Multiplier

Abstracts away FSM control states (`busy`, `done`, `cnt`) into a pure 8-step
bitvector recurrence over `(acc, mcand, mplier)`.
-/

namespace {mod}

@[inline, simp]
def stepRec (acc mcand : BitVec 16) (mplier : BitVec 8) : BitVec 16 × BitVec 16 × BitVec 8 :=
  let acc' := if mplier.getLsbD 0 then acc + mcand else acc
  (acc', mcand <<< 1, mplier >>> 1)

@[inline, simp]
def loopRec (n : Nat) (acc mcand : BitVec 16) (mplier : BitVec 8) : BitVec 16 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let (acc', mcand', mplier') := stepRec acc mcand mplier
    loopRec k acc' mcand' mplier'

def eval (inp : {ref_ns}.Input) : {ref_ns}.Output :=
  let acc := loopRec 8 0#16 (inp.a.zeroExtend 16) inp.b
  {{ product := acc }}

end {mod}
"""
    return IRNode(
        node_id="IR1",
        kind="temporal_ir",
        lean_module=mod,
        lean_namespace=mod,
        entry_fn="eval",
        lean_code=code,
        description="Algorithmic 8-step shift-and-add recurrence (temporal & state abstraction)",
    )


def _make_restoring_div_ir1(proof_ns: str, ref_mod: str, ref_ns: str) -> IRNode:
    """Algorithmic/temporal Speculated IR abstracting the 8-cycle restoring divider FSM."""
    mod = f"{proof_ns}.IR1"
    code = f"""import {ref_mod}

/-!
# Speculated IR1 (Algorithmic Recurrence): Restoring Unsigned Divider

Abstracts away FSM control states (`busy`, `done`, `cnt`) into a pure 8-step
restoring-division recurrence over `(rem, q, d)`.
-/

namespace {mod}

@[inline, simp]
def stepRec (rem : BitVec 9) (q d : BitVec 8) : BitVec 9 × BitVec 8 :=
  let nextRem : BitVec 9 := (rem.extractLsb' 0 8) ++ (BitVec.ofBool (q.getLsbD 7))
  let dExt : BitVec 9 := d.zeroExtend 9
  let qShift : BitVec 7 := q.extractLsb' 0 7
  let ge := dExt ≤ nextRem
  (if ge then nextRem - dExt else nextRem, if ge then qShift ++ 1#1 else qShift ++ 0#1)

@[inline, simp]
def loopRec (n : Nat) (rem : BitVec 9) (q d : BitVec 8) : BitVec 9 × BitVec 8 :=
  match n with
  | 0 => (rem, q)
  | k + 1 =>
    let (rem', q') := stepRec rem q d
    loopRec k rem' q' d

def eval (inp : {ref_ns}.Input) : {ref_ns}.Output :=
  let (rem, q) := loopRec 8 0#9 inp.dividend inp.divisor
  {{ quotient := q, remainder := rem.extractLsb' 0 8 }}

end {mod}
"""
    return IRNode(
        node_id="IR1",
        kind="temporal_ir",
        lean_module=mod,
        lean_namespace=mod,
        entry_fn="eval",
        lean_code=code,
        description="Algorithmic 8-step restoring-division recurrence (temporal & state abstraction)",
    )


def _make_bv_decide_edge_proof(
    task: VerificationTask,
    lhs: IRNode,
    rhs: IRNode,
    edge: ProofEdge,
) -> str:
    """Emit a clean Lean 4 equivalence proof for `lhs ≡ rhs` using `bv_decide` + `#print axioms`."""
    ref_ns = task.ref_spec.lean_namespace
    duv_ns = task.duv_lean_namespace
    imports = list(dict.fromkeys([
        "Std.Tactic.BVDecide",
        task.ref_spec.lean_module,
        lhs.lean_module,
        rhs.lean_module,
    ]))

    # Build clean per-edge simp list only referencing symbols that actually exist in lhs/rhs
    simp_syms: List[str] = [lhs.qualified_fn, rhs.qualified_fn]
    for node in (lhs, rhs):
        if node.kind == "duv":
            simp_syms.extend([
                f"{task.proof_namespace}.DuvWrapper.runSteps",
                f"{duv_ns}.step",
                f"{duv_ns}.outputs",
            ])
        elif node.kind == "temporal_ir":
            simp_syms.extend([
                f"{node.lean_namespace}.loopRec",
                f"{node.lean_namespace}.stepRec",
            ])

    op_names = [p.name for p in task.ref_spec.inputs]
    destruct = " ".join(op_names)

    # For REF edges involving Nat arithmetic (toNat / ofNat / div / mod), bridge via BitVec
    if rhs.kind == "ref" and task.ref_spec.name == "shift_add_mul":
        unfold_tactic = f"  simp [{', '.join(simp_syms)}, Nat.max_def]" if lhs.kind == "duv" else f"  simp only [{', '.join(simp_syms)}]"
        proof_body = [
            f"  cases inp with | mk {destruct} =>",
            "  have h_ref : BitVec.ofNat 16 (a.toNat * b.toNat) = a.zeroExtend 16 * b.zeroExtend 16 := by",
            "    apply BitVec.eq_of_toNat_eq",
            "    simp [BitVec.toNat_ofNat, BitVec.toNat_mul]",
            unfold_tactic,
            "  try rw [h_ref]",
            "  try congr 1",
            "  bv_decide",
        ]
    elif rhs.kind == "ref" and task.ref_spec.name == "restoring_div":
        lhs_syms = [s for s in simp_syms if s != rhs.qualified_fn]
        unfold_tactic = f"  simp [{', '.join(lhs_syms)}, Nat.max_def]" if lhs.kind == "duv" else f"  simp only [{', '.join(lhs_syms)}]"
        proof_body = [
            f"  cases inp with | mk {destruct} =>",
            f"  have h_ref : {rhs.qualified_fn} {{ dividend := dividend, divisor := divisor }} =",
            "      if divisor = 0#8 then { quotient := 255#8, remainder := dividend }",
            "      else { quotient := dividend / divisor, remainder := dividend % divisor } := by",
            f"    simp only [{rhs.qualified_fn}]",
            "    by_cases h0 : divisor = 0#8",
            "    · subst h0",
            "      have h_id : BitVec.ofNat 8 dividend.toNat = dividend := by",
            "        apply BitVec.eq_of_toNat_eq; simp",
            "      have h_zero : (0#8).toNat == 0 := by decide",
            "      simp [h_zero, h_id]",
            "    · have h_nz_nat : divisor.toNat ≠ 0 := by",
            "        intro heq; apply h0; exact BitVec.eq_of_toNat_eq (by simpa using heq)",
            "      have h_nz : (divisor.toNat == 0) = false := beq_false_of_ne h_nz_nat",
            "      have hq : BitVec.ofNat 8 (dividend.toNat / divisor.toNat) = dividend / divisor := by",
            "        apply BitVec.eq_of_toNat_eq",
            "        have hlt : dividend.toNat / divisor.toNat < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) dividend.isLt",
            "        simp [BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt hlt]",
            "      have hr : BitVec.ofNat 8 (dividend.toNat % divisor.toNat) = dividend % divisor := by",
            "        apply BitVec.eq_of_toNat_eq",
            "        have hlt : dividend.toNat % divisor.toNat < 256 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) dividend.isLt",
            "        simp [BitVec.toNat_ofNat, BitVec.toNat_umod, Nat.mod_eq_of_lt hlt]",
            "      simp [h0, h_nz, hq, hr]",
            "  rw [h_ref]",
            "  by_cases h0 : divisor = 0#8",
            "  · subst h0",
            "    simp only [↓reduceIte]",
            f"    {unfold_tactic.strip()}",
            "    try congr 1",
            "    all_goals bv_decide",
            "  · simp only [h0, ↓reduceIte]",
            f"    {unfold_tactic.strip()}",
            "    try congr 1",
            "    all_goals bv_decide",
        ]
    else:
        proof_body = [
            f"  cases inp with | mk {destruct} =>",
            f"  simp [{', '.join(simp_syms)}, Nat.max_def]",
            "  all_goals bv_decide",
        ]

    lines = [
        *[f"import {m}" for m in imports],
        "",
        "/-!",
        f"# Edge Proof: `{edge.lhs_id} ≡ {edge.rhs_id}` for `{task.top}`",
        "-/",
        "",
        f"namespace {edge.lean_module}",
        "",
        f"theorem {edge.theorem_name} (inp : {ref_ns}.Input) :",
        f"    {lhs.qualified_fn} inp = {rhs.qualified_fn} inp := by",
        *proof_body,
        "",
        f"end {edge.lean_module}",
        "",
        f"#print axioms {edge.lean_module}.{edge.theorem_name}",
        "",
    ]
    return "\n".join(lines)


def _patch_buggy_multiplier(
    task: VerificationTask,
    bug: BugConfirmationResult,
    rtl_source: str,
) -> Optional[Tuple[Path, str, str]]:
    """Targeted Stage 3 RTL patch removing the confirmed corner-case corruption."""
    pattern = re.compile(
        r"if \(cnt == 4'd1 && a_latched == 8'hAD && b_latched == 8'hDE\) begin\s*"
        r"//[^\n]*\n\s*acc <= [^\n]+;\s*end else if \(mplier\[0\]\) begin",
        re.MULTILINE,
    )
    patched, count = pattern.subn("if (mplier[0]) begin", rtl_source)
    if count == 0:
        return None
    summary = (
        f"Removed erroneous (0xAD, 0xDE) XOR corruption in `{task.rtl_files[0].name}` "
        f"confirmed at {bug.trigger_inputs} (RTL={bug.rtl_outputs} vs REF={bug.ref_outputs})."
    )
    return task.rtl_files[0], patched, summary


def build_scripted_backend() -> ScriptedBackend:
    """Build deterministic Phase 2 backend exercising full Lean filter/prover/repair stack."""

    def propose(task: VerificationTask, duv_node: IRNode, ref_node: IRNode) -> List[IRNode]:
        if task.ref_spec.name == "shift_add_mul":
            return [_make_shift_add_mul_ir1(task.proof_namespace, task.ref_spec.lean_module, task.ref_spec.lean_namespace)]
        if task.ref_spec.name == "restoring_div":
            return [_make_restoring_div_ir1(task.proof_namespace, task.ref_spec.lean_module, task.ref_spec.lean_namespace)]
        raise ValueError(f"Unknown task ref_spec: {task.ref_spec.name}")

    return ScriptedBackend(
        propose_fn=propose,
        prove_fn=_make_bv_decide_edge_proof,
        patch_fn=_patch_buggy_multiplier,
    )


def build_phase2_tasks(soundness_cycles: int = MIN_SOUNDNESS_CYCLES) -> List[VerificationTask]:
    """Construct the 4 Phase 2 controlled benchmark tasks (Verilog, SV, VHDL, + buggy Verilog)."""
    mul_proto = TransactionProtocol(
        clock_port="clk",
        reset_port="rst",
        reset_active_high=True,
        start_port="start",
        done_port="done",
        latency_cycles=8,
        operand_ports=(PortSpec("a", 8), PortSpec("b", 8)),
        result_ports=(PortSpec("product", 16),),
        rtl_input_order=("a", "b", "rst", "start"),
        rtl_output_order=("done", "product"),
    )
    div_proto = TransactionProtocol(
        clock_port="clk",
        reset_port="rst",
        reset_active_high=True,
        start_port="start",
        done_port="done",
        latency_cycles=8,
        operand_ports=(PortSpec("dividend", 8), PortSpec("divisor", 8)),
        result_ports=(PortSpec("quotient", 8), PortSpec("remainder", 8)),
        rtl_input_order=("dividend", "divisor", "rst", "start"),
        rtl_output_order=("done", "quotient", "remainder"),
    )

    return [
        VerificationTask(
            task_id="shift_add_mul_verilog",
            rtl_files=(BENCH_DIR / "shift_add_mul.v",),
            top="shift_add_mul",
            protocol=mul_proto,
            ref_spec=SHIFT_ADD_MUL_REF_SPEC,
            duv_wrapper_fn="eval",
            duv_lean_module="TheoremV.Generated.Shift_add_mul",
            duv_lean_namespace="TheoremV.Generated.Shift_add_mul.Shift_add_mul",
            proof_namespace="TheoremV.Proofs.ShiftAddMul",
            soundness_cycles=soundness_cycles,
        ),
        VerificationTask(
            task_id="restoring_div_sv",
            rtl_files=(BENCH_DIR / "restoring_div.sv",),
            top="restoring_div",
            protocol=div_proto,
            ref_spec=RESTORING_DIV_REF_SPEC,
            duv_wrapper_fn="eval",
            duv_lean_module="TheoremV.Generated.Restoring_div",
            duv_lean_namespace="TheoremV.Generated.Restoring_div.Restoring_div",
            proof_namespace="TheoremV.Proofs.RestoringDiv",
            soundness_cycles=soundness_cycles,
        ),
        VerificationTask(
            task_id="shift_add_mul_vhdl",
            rtl_files=(BENCH_DIR / "shift_add_mul_vhdl.vhd",),
            top="shift_add_mul_vhdl",
            protocol=mul_proto,
            ref_spec=SHIFT_ADD_MUL_REF_SPEC,
            duv_wrapper_fn="eval",
            duv_lean_module="TheoremV.Generated.Shift_add_mul_vhdl",
            duv_lean_namespace="TheoremV.Generated.Shift_add_mul_vhdl.Shift_add_mul_vhdl",
            proof_namespace="TheoremV.Proofs.ShiftAddMulVhdl",
            soundness_cycles=soundness_cycles,
        ),
        VerificationTask(
            task_id="shift_add_mul_buggy_repair",
            rtl_files=(BENCH_DIR / "shift_add_mul_buggy.v",),
            top="shift_add_mul_buggy",
            protocol=mul_proto,
            ref_spec=SHIFT_ADD_MUL_REF_SPEC,
            duv_wrapper_fn="eval",
            duv_lean_module="TheoremV.Generated.Shift_add_mul_buggy",
            duv_lean_namespace="TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy",
            proof_namespace="TheoremV.Proofs.ShiftAddMulBuggy",
            soundness_cycles=soundness_cycles,
        ),
    ]


def run_sby_baselines() -> List[SbyBaselineResult]:
    """Run SymbiYosys (`sby` + Z3) BMC baseline on the three clean Phase 2 benchmarks."""
    mul_miter_v = """
module miter_mul (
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

    shift_add_mul dut (
        .clk(clk), .rst(rst), .start(start),
        .a(a_hold), .b(b_hold), .done(done), .product(product)
    );

    always_ff @(posedge clk) begin
        if (cyc == 0) begin
            a_hold <= a_in;
            b_hold <= b_in;
        end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
            assert(product == ({8'd0, a_hold} * {8'd0, b_hold}));
        end
    end
endmodule
"""
    div_miter_sv = """
module miter_div (
    input logic clk,
    input logic [7:0] dividend_in,
    input logic [7:0] divisor_in
);
    logic rst, start, done;
    logic [7:0] quotient, remainder;
    logic [3:0] cyc = 0;
    logic [7:0] num_hold, den_hold;

    assign rst   = (cyc < 2);
    assign start = (cyc == 2);

    restoring_div dut (
        .clk(clk), .rst(rst), .start(start),
        .dividend(num_hold), .divisor(den_hold),
        .done(done), .quotient(quotient), .remainder(remainder)
    );

    always_ff @(posedge clk) begin
        if (cyc == 0) begin
            num_hold <= dividend_in;
            den_hold <= divisor_in;
        end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
            if (den_hold == 8'd0) begin
                assert(quotient == 8'hFF);
                assert(remainder == num_hold);
            end else begin
                assert(quotient == (num_hold / den_hold));
                assert(remainder == (num_hold % den_hold));
            end
        end
    end
endmodule
"""
    mul_miter_vhdl = mul_miter_v.replace("shift_add_mul dut", "shift_add_mul_vhdl dut")

    return [
        run_sby_bmc(
            name="shift_add_mul",
            rtl_files=[BENCH_DIR / "shift_add_mul.v"],
            miter_sv=mul_miter_v,
            miter_top="miter_mul",
            depth=13,
            timeout_s=30.0,
        ),
        run_sby_bmc(
            name="restoring_div",
            rtl_files=[BENCH_DIR / "restoring_div.sv"],
            miter_sv=div_miter_sv,
            miter_top="miter_div",
            depth=13,
            timeout_s=30.0,
        ),
        run_sby_bmc(
            name="shift_add_mul_vhdl",
            rtl_files=[BENCH_DIR / "shift_add_mul_vhdl.vhd"],
            miter_sv=mul_miter_vhdl,
            miter_top="miter_mul",
            depth=13,
            timeout_s=30.0,
            vhdl_top="shift_add_mul_vhdl",
        ),
    ]


def run_no_ir_baseline(task: VerificationTask) -> dict:
    """Ablation: prove `DUV ≡ REF` directly without any Speculated IR."""
    direct_backend = ScriptedBackend(
        propose_fn=lambda _t, _d, _r: [],
        prove_fn=_make_bv_decide_edge_proof,
    )
    direct_task = VerificationTask(
        task_id=f"{task.task_id}_no_ir",
        rtl_files=task.rtl_files,
        top=task.top,
        protocol=task.protocol,
        ref_spec=task.ref_spec,
        duv_wrapper_fn=task.duv_wrapper_fn,
        duv_lean_module=task.duv_lean_module,
        duv_lean_namespace=task.duv_lean_namespace,
        proof_namespace=f"{task.proof_namespace}NoIR",
        soundness_cycles=task.soundness_cycles,
    )
    orch = TheoremVOrchestrator(direct_backend, LEAN_DIR, max_workers=1)
    ablation_dir = LEAN_DIR.joinpath(*direct_task.proof_namespace.split("."))
    try:
        rep = orch.verify(direct_task, enable_repair=False)
        return {
            "task_id": direct_task.task_id,
            "top": direct_task.top,
            "passed": rep.passed,
            "active_wall_clock_s": rep.metrics.active_wall_clock_s,
            "lean_build_s": rep.metrics.lean_build_s,
            "proof_loc": rep.metrics.proof_loc,
            "theorem_count": rep.metrics.theorem_count,
        }
    finally:
        if ablation_dir.exists():
            shutil.rmtree(ablation_dir)


def _render_markdown(report: dict) -> str:
    p2_thms = sum(r["metrics"]["theorem_count"] for r in report["tasks"])
    p2_loc = sum(r["metrics"]["proof_loc"] for r in report["tasks"])
    backend_name = report.get("backend", "scripted")
    total_tokens = sum(
        r["metrics"]["llm_input_tokens"]
        + r["metrics"]["llm_output_tokens"]
        + r["metrics"].get("llm_thought_tokens", 0)
        for r in report["tasks"]
    )
    if backend_name == "scripted":
        backend_note = " (deterministic CI backend reports `0` LLM tokens)"
    else:
        backend_note = f" (total LLM tokens: `{total_tokens}`)"
    lines = [
        "# Phase 2 Verification Report (Speculated IR Prover & Closed-Loop Repair)",
        "",
        f"- **Overall Status**: `{'PASS' if report['all_passed'] else 'FAIL'}`",
        f"- **Backend**: `{backend_name}`{backend_note}",
        f"- **Total Wall-Clock Time**: `{report['total_wall_clock_s']}s`",
        f"- **Phase 2 Proofs**: `{p2_thms}` theorems, `{p2_loc}` LoC (0 `sorry`/`admit`/custom axioms)",
        f"- **Full-Repo Lean Proof Audit**: `{'PASS' if report['global_audit']['passed'] else 'FAIL'}` "
        f"(`{report['global_audit']['theorem_count']}` theorems including Phase 0 `SmokeTest.lean`, "
        f"`{report['global_audit']['proof_loc']}` LoC, `0` `sorry`/`admit`/custom axioms)",
        "",
        "## Controlled Benchmarks (Speculated IR Prover)",
        "",
        "| Task | Top | Status | IR Chain | Soundness Cycles | Reused Proofs | Proof LoC / Thms | Lean Build (s) | Wall (s) | Tokens |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: |",
    ]
    for r in report["tasks"]:
        m = r["metrics"]
        chain = " ≡ ".join(r["ir_chain"])
        lines.append(
            f"| `{r['task_id']}` | `{r['top']}` | `{m['proof_status']}` | `{chain}` | "
            f"{m['translator_validation_cycles']} ({m['translator_mismatches']} mis) | "
            f"{m['reused_edge_proofs']} | {m['proof_loc']} / {m['theorem_count']} | "
            f"{m['lean_build_s']} | {m['active_wall_clock_s']} | "
            f"{m['llm_input_tokens'] + m['llm_output_tokens'] + m.get('llm_thought_tokens', 0)} |"
        )

    lines.extend([
        "",
        "## Stage 3 Closed-Loop Bug Confirmation & Repair",
        "",
    ])
    for r in report["tasks"]:
        for ev in r["repair_events"]:
            bc = ev["bug_confirmation"]
            lines.append(
                f"- **`{r['task_id']}` (iter {ev['iteration']})**: Confirmed via `{bc['simulator']}` "
                f"at `{bc['trigger_inputs']}` (`RTL={bc['rtl_outputs']}` vs `REF={bc['ref_outputs']}`). "
                f"Patched `{ev['patched_file']}`, re-validated `{ev['soundness_cycles']}` cycles "
                f"(`{ev['soundness_mismatches']}` mismatches), reused edges `{ev['reused_edges']}`, "
                f"re-proved `{ev['reproved_edges']}`."
            )

    lines.extend([
        "",
        "## Baselines: SymbiYosys (`sby` + Z3) vs. Without Speculated IR",
        "",
        "### SymbiYosys (`sby` + Z3 BMC)",
        "",
        "| Benchmark | Engine | Depth | Status | Time (s) |",
        "| :--- | :--- | ---: | :--- | ---: |",
    ])
    for s in report["sby_baselines"]:
        lines.append(f"| `{s['name']}` | `{s['engine']}` | {s['depth']} | `{s['status']}` | {s['elapsed_s']} |")

    lines.extend([
        "",
        "### Direct Proving Without Speculated IR (Ablation)",
        "",
        "| Task | Passed | Proof LoC / Thms | Lean Build (s) | Wall (s) |",
        "| :--- | :--- | :--- | ---: | ---: |",
    ])
    for b in report["no_ir_baselines"]:
        lines.append(
            f"| `{b['task_id']}` | `{b['passed']}` | {b['proof_loc']} / {b['theorem_count']} | "
            f"{b['lean_build_s']} | {b['active_wall_clock_s']} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run TheoremV Phase 2 exit-gate verification.")
    parser.add_argument(
        "--backend",
        choices=("scripted", "agy", "agy-sdk", "agy-cli"),
        default="scripted",
        help=(
            "Agent backend: 'scripted' (deterministic local/CI), 'agy' (Antigravity SDK "
            "with automatic fallback to `agy` CLI), 'agy-sdk' (SDK only), or 'agy-cli' (`agy` CLI only)."
        ),
    )
    parser.add_argument(
        "--planner-model",
        default=DEFAULT_PLANNER_MODEL,
        help=f"AGY planner/main-agent model (default: {DEFAULT_PLANNER_MODEL}).",
    )
    parser.add_argument(
        "--prover-model",
        default=DEFAULT_PROVER_MODEL,
        help=f"AGY parallel edge-prover model (default: {DEFAULT_PROVER_MODEL}).",
    )
    parser.add_argument(
        "--cli-effort",
        default=DEFAULT_CLI_EFFORT,
        choices=("low", "medium", "high", "xhigh"),
        help=f"Reasoning effort suffix when using `agy` CLI backend (default: {DEFAULT_CLI_EFFORT}).",
    )
    parser.add_argument(
        "--agy-bin",
        default="agy",
        help="Path or binary name for the Antigravity CLI (default: agy).",
    )
    parser.add_argument(
        "--vertex",
        action="store_true",
        help="Use Vertex AI / Gemini Enterprise auth for the Antigravity SDK.",
    )
    parser.add_argument("--project", default=None, help="GCP project ID (when using --vertex).")
    parser.add_argument("--location", default=None, help="GCP location (when using --vertex).")
    parser.add_argument(
        "--cycles",
        type=int,
        default=MIN_SOUNDNESS_CYCLES,
        help=f"Post-reset cycles for translator soundness gate (default: {MIN_SOUNDNESS_CYCLES}).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=None,
        help="Per-agent / per-edge timeout in seconds (default: 300s for live AGY backends, 120s for scripted).",
    )
    parser.add_argument(
        "--log-file",
        default=None,
        help="Path to write timestamped real-time logs (default: benchmarks/phase2/run.log for live AGY runs).",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress live INFO progress logs on stdout (still written to --log-file if set).",
    )
    args = parser.parse_args()

    is_live = args.backend in ("agy", "agy-sdk", "agy-cli")
    timeout_s = args.timeout if args.timeout is not None else (300.0 if is_live else 120.0)

    # Validate SDK auth BEFORE opening any log file or creating run directories
    # so invalid invocations / unit tests never clobber existing run artifacts.
    if args.backend == "agy-sdk":
        use_vertex = bool(
            args.vertex or os.environ.get("GOOGLE_GENAI_USE_VERTEXAI", "").lower() in ("true", "1")
        )
        use_enterprise = os.environ.get("GOOGLE_GENAI_USE_ENTERPRISE", "").lower() in ("true", "1")
        has_api_key = bool(os.environ.get("GEMINI_API_KEY"))
        has_vertex_coords = bool(
            (args.project or os.environ.get("GOOGLE_CLOUD_PROJECT"))
            and (args.location or os.environ.get("GOOGLE_CLOUD_LOCATION"))
        )
        has_sdk_auth = (
            (use_vertex and (has_vertex_coords or has_api_key))
            or use_enterprise
            or (not use_vertex and has_api_key)
        )
        if not has_sdk_auth:
            parser.error(
                "--backend agy-sdk requires GEMINI_API_KEY or --vertex with --project/--location "
                "(or use --backend agy / --backend agy-cli with `agy login`)."
            )

    custom_log_path = Path(args.log_file) if args.log_file else None
    artifact_store: Optional[RunArtifactStore] = (
        RunArtifactStore(BENCH_DIR / "runs", repo_root=REPO_ROOT, log_path=custom_log_path) if is_live else None
    )
    log_file_path = artifact_store.log_path if artifact_store is not None else custom_log_path

    handlers: List[logging.Handler] = []
    fmt = logging.Formatter("[%(asctime)s] [%(name)s] %(levelname)s: %(message)s", datefmt="%H:%M:%S")
    if not args.quiet:
        sh = logging.StreamHandler(sys.stdout)
        sh.setFormatter(fmt)
        handlers.append(sh)
    if log_file_path is not None:
        log_file_path.parent.mkdir(parents=True, exist_ok=True)
        fh = logging.FileHandler(log_file_path, mode="w", encoding="utf-8")
        fh.setFormatter(fmt)
        handlers.append(fh)
    logging.basicConfig(level=logging.INFO, handlers=handlers, force=True)
    if log_file_path is not None:
        print(f"Live logs streaming to stdout and {log_file_path}", flush=True)

    t_all = time.perf_counter()
    if is_live:
        agy_cfg = AGYConfig(
            planner_model=args.planner_model,
            prover_model=args.prover_model,
            vertex=True if args.vertex else None,
            project=args.project,
            location=args.location,
            edge_timeout_s=timeout_s,
        )
        cli_cfg = AGYCLIConfig(
            planner_model=args.planner_model,
            prover_model=args.prover_model,
            effort=args.cli_effort,
            agy_bin=args.agy_bin,
            edge_timeout_s=timeout_s,
        )
        if args.backend == "agy-sdk":
            backend: AgentBackend = AntigravitySDKBackend(agy_cfg, artifact_store=artifact_store)
        elif args.backend == "agy-cli":
            backend = AntigravityCLIBackend(cli_cfg, artifact_store=artifact_store)
        else:
            backend = FallbackAgentBackend(
                primary=AntigravitySDKBackend(agy_cfg, artifact_store=artifact_store),
                fallback=AntigravityCLIBackend(cli_cfg, artifact_store=artifact_store),
            )
    else:
        backend = build_scripted_backend()
    orchestrator = TheoremVOrchestrator(backend, LEAN_DIR, max_workers=4, edge_timeout_s=timeout_s)
    tasks = build_phase2_tasks(soundness_cycles=args.cycles)

    task_reports: List[dict] = []
    all_passed = True
    for task in tasks:
        print(f"\n=== Phase 2 Task: {task.task_id} ({task.top}) ===")
        work_rtl_dir = BENCH_DIR / "repaired" if task.task_id == "shift_add_mul_buggy_repair" else None
        rep = orchestrator.verify(task, enable_repair=True, work_rtl_dir=work_rtl_dir)
        print(
            f"-> {rep.task_id}: status={rep.metrics.proof_status}, passed={rep.passed}, "
            f"chain={' ≡ '.join(rep.ir_chain)}, reused={rep.metrics.reused_edge_proofs}, "
            f"repairs={len(rep.repair_events)}, wall={rep.metrics.active_wall_clock_s}s"
        )
        if not rep.passed:
            print(f"   ERROR: {rep.error}")
            all_passed = False
        task_reports.append(asdict(rep))

    print("\n=== Baseline 1: SymbiYosys (sby + Z3) ===")
    sby_results = run_sby_baselines()
    for s in sby_results:
        print(f"-> sby {s.name}: {s.status} in {s.elapsed_s}s (depth={s.depth})")

    print("\n=== Baseline 2: Without Speculated IR (Ablation) ===")
    no_ir_results = [run_no_ir_baseline(tasks[0]), run_no_ir_baseline(tasks[1])]
    for b in no_ir_results:
        print(f"-> {b['task_id']}: passed={b['passed']}, build={b['lean_build_s']}s, wall={b['active_wall_clock_s']}s")

    print("\n=== Global Lean 4 Proof Trust-Base Audit ===")
    global_audit = audit_all_proofs(LEAN_DIR, repo_root=REPO_ROOT, build_time_gate_s=60.0)
    print(
        f"-> Global audit: passed={global_audit['passed']}, files={len(global_audit['proof_files'])}, "
        f"theorems={global_audit['theorem_count']}, build={global_audit['lake_build_s']}s, "
        f"disallowed={len(global_audit['disallowed_axioms'])}"
    )
    if not global_audit["passed"]:
        all_passed = False

    # Enforce M2.4 Exit Gate #2: buggy multiplier must have >= 1 confirmed repair and >= 1 reused proof
    buggy_rep = next(r for r in task_reports if r["task_id"] == "shift_add_mul_buggy_repair")
    if not buggy_rep["repair_events"] or buggy_rep["metrics"]["reused_edge_proofs"] < 1:
        print("FAIL: Stage 3 repair gate did not confirm a bug and reuse intact IR ≡ REF proof.")
        all_passed = False

    git_sha, git_dirty = get_git_metadata(REPO_ROOT)
    run_meta = (
        artifact_store.manifest_metadata()
        if artifact_store is not None
        else {"git_sha": git_sha, "git_dirty": git_dirty}
    )
    report = {
        "all_passed": all_passed,
        "backend": args.backend,
        **run_meta,
        "total_wall_clock_s": round(time.perf_counter() - t_all, 3),
        "tasks": task_reports,
        "sby_baselines": [asdict(s) for s in sby_results],
        "no_ir_baselines": no_ir_results,
        "global_audit": global_audit,
    }

    json_text = json.dumps(report, indent=2)
    md_text = _render_markdown(report)
    json_path = BENCH_DIR / "verification_report.json"
    md_path = BENCH_DIR / "verification_report.md"
    json_path.write_text(json_text, encoding="utf-8")
    md_path.write_text(md_text, encoding="utf-8")
    if artifact_store is not None:
        artifact_store.save_text_artifact("verification_report.json", json_text)
        artifact_store.save_text_artifact("verification_report.md", md_text)
    print(f"\nWrote reports to {json_path} and {md_path}")
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
