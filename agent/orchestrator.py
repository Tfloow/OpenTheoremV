"""Main Speculated-IR orchestrator for TheoremV Phase 2 (M2.2 & M2.3).

Single owner of the propose -> filter -> parallel prove -> revise/subdivide ->
compose -> kernel audit state machine, plus Stage 3 closed-loop bug confirmation
and verification-guided RTL repair (`paper.pdf` Section III-B, Fig. 2).
"""

from __future__ import annotations

import asyncio
import logging
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

logger = logging.getLogger("theoremv.orchestrator")

from agent.diff_filter import run_lean_diff_filter
from agent.llm_backend import AgentBackend, AgentSession, TokenUsage
from agent.models import (
    BugConfirmationResult,
    EdgeProofResult,
    IRNode,
    ProofEdge,
    RepairEvent,
    RunMetrics,
    TransactionProtocol,
    VerificationReport,
    VerificationTask,
    content_fingerprint,
)
from agent.subagent_prover import module_to_lean_path, prove_edges_parallel
from compiler.lean_emitter import sanitize_ident, sanitize_mod_name
from verification.bug_replay import confirm_bug_in_sim
from verification.diff_validator import validate_rtl_against_lean
from verification.proof_audit import (
    count_theorems,
    format_theorem_binders,
    lean_env,
    parse_axiom_audit,
    scan_forbidden_tokens,
)


def emit_duv_wrapper_lean(task: VerificationTask) -> str:
    """Emit a Lean 4 transaction wrapper lifting the cycle-accurate DUV FSM to transaction level.

    - ``combinational`` / ``fixed_latency``: ``Ref.Input -> Ref.Output``
    - ``handshake`` (Decision D7): ``Ref.Input -> Option Ref.Output`` (``some out`` when ``out_valid``
      asserts within ``max_cycles``, else ``none``), alongside ``ref_eval_opt := some (REF.eval inp)``.
    """
    proto = task.protocol
    mode = proto.effective_mode
    ref_ns = task.ref_spec.lean_namespace
    duv_ns = task.duv_lean_namespace
    wrap_ns = f"{task.proof_namespace}.DuvWrapper"
    valid_in_port = proto.valid_in_port or proto.start_port
    valid_out_port = proto.valid_out_port or proto.done_port

    def _mk_duv_inp(*, rst_asserted: bool, start_val: int, use_operands: bool, ready_out_val: int = 1) -> str:
        fields: List[str] = []
        op_map = {p.name: p.width for p in proto.operand_ports}
        in_map = dict(proto.rtl_input_map)
        width_map = dict(proto.rtl_input_widths)
        default_map = dict(proto.rtl_input_defaults)
        for pname in proto.rtl_input_order:
            fname = sanitize_ident(pname, prefix="in_")
            # Resolve RTL input port -> REF operand name (explicit map, exact match, or Chisel `io_` prefix)
            ref_op = in_map.get(pname)
            if ref_op is None:
                if pname in op_map:
                    ref_op = pname
                elif pname.startswith("io_") and pname[3:] in op_map:
                    ref_op = pname[3:]
            if proto.reset_port is not None and pname == proto.reset_port:
                bit = (1 if rst_asserted else 0) if proto.reset_active_high else (0 if rst_asserted else 1)
                fields.append(f"{fname} := {bit}#1")
            elif valid_in_port is not None and pname == valid_in_port:
                fields.append(f"{fname} := {start_val}#1")
            elif proto.ready_out_port is not None and pname == proto.ready_out_port:
                fields.append(f"{fname} := {ready_out_val}#1")
            elif use_operands and ref_op is not None and ref_op in op_map:
                fields.append(f"{fname} := inp.{sanitize_ident(ref_op, prefix='in_')}")
            else:
                w = width_map.get(pname, op_map.get(ref_op, 1) if ref_op is not None else 1)
                val = default_map.get(pname, 0)
                fields.append(f"{fname} := {val}#{w}")
        return "{ " + ", ".join(fields) + " }" if fields else "{}"

    out_map = dict(proto.rtl_output_map)
    rtl_out_set = set(proto.rtl_output_order)
    out_fields = []
    for p in proto.result_ports:
        rtl_p = out_map.get(p.name)
        if rtl_p is None:
            if p.name in rtl_out_set:
                rtl_p = p.name
            elif f"io_{p.name}" in rtl_out_set:
                rtl_p = f"io_{p.name}"
            else:
                rtl_p = p.name
        out_fields.append(
            f"{sanitize_ident(p.name, prefix='out_')} := out.{sanitize_ident(rtl_p, prefix='out_')}"
        )
    out_lit = "{ " + ", ".join(out_fields) + " }"

    if mode == "handshake":
        if valid_out_port is None:
            raise ValueError(f"Handshake protocol for `{task.top}` requires `valid_out_port` or `done_port`.")
        valid_out_field = sanitize_ident(valid_out_port, prefix="out_")
        fuel = max(proto.max_cycles, proto.latency_cycles, 1)
        rst_inp = _mk_duv_inp(rst_asserted=True, start_val=0, use_operands=False, ready_out_val=0)
        launch_inp = _mk_duv_inp(rst_asserted=False, start_val=1, use_operands=True, ready_out_val=1)
        idle_inp = _mk_duv_inp(rst_asserted=False, start_val=0, use_operands=True, ready_out_val=1)

        lines: List[str] = [
            f"import {task.duv_lean_module}",
            f"import {task.ref_spec.lean_module}",
            "",
            "/-!",
            f"# DUV Handshake Transaction Wrapper for `{task.top}`",
            "",
            "Lifts the variable-latency compiled RTL FSM to `Ref.Input -> Option Ref.Output`",
            f"(Decision D7: returns `some out` when `{valid_out_port}` asserts within `{fuel}` cycles, else `none`).",
            "-/",
            "",
            f"namespace {wrap_ns}",
            "",
            f"def runUntilValid (fuel : Nat) (st : {duv_ns}.State) (inp : {duv_ns}.Input) : Option {ref_ns}.Output :=",
            "  match fuel with",
            "  | 0 => none",
            "  | k + 1 =>",
            f"    let out := {duv_ns}.outputs st inp",
            f"    if out.{valid_out_field} == 1#1 then",
            f"      some {out_lit}",
            "    else",
            f"      runUntilValid k ({duv_ns}.step st inp) inp",
            "",
            f"def {task.duv_wrapper_fn} (inp : {ref_ns}.Input) : Option {ref_ns}.Output :=",
            f"  let st0 := {duv_ns}.init",
        ]
        if proto.reset_port is not None:
            lines.append(f"  let st1 := {duv_ns}.step ({duv_ns}.step st0 {rst_inp}) {rst_inp}")
        else:
            lines.append("  let st1 := st0")
        lines.extend([
            f"  let st2 := {duv_ns}.step st1 {launch_inp}",
            f"  runUntilValid {fuel} st2 {idle_inp}",
            "",
            "@[inline, simp]",
            f"def ref_eval_opt (inp : {ref_ns}.Input) : Option {ref_ns}.Output :=",
            f"  some ({ref_ns}.{task.ref_spec.entry_fn} inp)",
            "",
            f"end {wrap_ns}",
            "",
        ])
        return "\n".join(lines)

    lines = [
        f"import {task.duv_lean_module}",
        f"import {task.ref_spec.lean_module}",
        "",
        "/-!",
        f"# DUV Transaction Wrapper for `{task.top}`",
        "",
        "Lifts the cycle-accurate compiled RTL FSM (`init`, `outputs`, `step`)",
        "to a transaction-level function `Ref.Input -> Ref.Output`.",
        "-/",
        "",
        f"namespace {wrap_ns}",
        "",
        f"@[inline, simp]",
        f"def runSteps (n : Nat) (st : {duv_ns}.State) (inp : {duv_ns}.Input) : {duv_ns}.State :=",
        "  match n with",
        "  | 0 => st",
        f"  | k + 1 => runSteps k ({duv_ns}.step st inp) inp",
        "",
        f"def {task.duv_wrapper_fn} (inp : {ref_ns}.Input) : {ref_ns}.Output :=",
    ]

    if mode == "combinational":
        comb_inp = _mk_duv_inp(rst_asserted=False, start_val=0, use_operands=True)
        lines.append(f"  let out := {duv_ns}.outputs {duv_ns}.init {comb_inp}")
    else:
        rst_inp = _mk_duv_inp(rst_asserted=True, start_val=0, use_operands=False)
        launch_inp = _mk_duv_inp(rst_asserted=False, start_val=1, use_operands=True)
        idle_inp = _mk_duv_inp(rst_asserted=False, start_val=0, use_operands=True)
        lines.append(f"  let st0 := {duv_ns}.init")
        if proto.reset_port is not None:
            lines.append(f"  let st1 := {duv_ns}.step ({duv_ns}.step st0 {rst_inp}) {rst_inp}")
        else:
            lines.append("  let st1 := st0")
        lines.append(f"  let st2 := {duv_ns}.step st1 {launch_inp}")
        lines.append(f"  let stDone := runSteps {proto.latency_cycles} st2 {idle_inp}")
        lines.append(f"  let out := {duv_ns}.outputs stDone {idle_inp}")

    lines.append(f"  {out_lit}")
    lines.extend([
        "",
        f"end {wrap_ns}",
        "",
    ])
    return "\n".join(lines)


def emit_end_to_end_composition_lean(
    task: VerificationTask,
    chain: Sequence[IRNode],
    edges: Sequence[ProofEdge],
) -> Tuple[str, str, str]:
    """Emit the final transitivity composition module `DUV ≡ REF` with `#print axioms`.

    Returns `(module_name, theorem_full_name, lean_code)`.
    """
    mod_name = f"{task.proof_namespace}.EndToEnd"
    thm_short = "duv_equiv_ref"
    thm_full = f"{mod_name}.{thm_short}"
    ref_ns = task.ref_spec.lean_namespace
    duv_node = chain[0]
    ref_node = chain[-1]

    imports = list(dict.fromkeys([
        task.ref_spec.lean_module,
        duv_node.lean_module,
        *[e.lean_module for e in edges],
    ]))

    binders, call_args = format_theorem_binders(f"{ref_ns}.Input", task.protocol.precondition_lean)
    lines: List[str] = [
        *[f"import {m}" for m in imports],
        "",
        "/-!",
        f"# End-to-End Composed Equivalence Proof: `{task.top}`",
        "",
        f"Composes chain `{' ≡ '.join(n.node_id for n in chain)}` by transitivity.",
        "-/",
        "",
        f"namespace {mod_name}",
        "",
        f"theorem {thm_short} {binders} :",
        f"    {duv_node.qualified_fn} inp = {ref_node.qualified_fn} inp := by",
    ]

    for idx, edge in enumerate(edges):
        lines.append(f"  have h{idx} := {edge.lean_module}.{edge.theorem_name} {call_args}")

    if len(edges) == 1:
        lines.append("  exact h0")
    else:
        chain_expr = "h0"
        for idx in range(1, len(edges)):
            chain_expr = f"Eq.trans ({chain_expr}) h{idx}" if idx > 1 else f"Eq.trans {chain_expr} h{idx}"
        lines.append(f"  exact {chain_expr}")

    lines.extend([
        "",
        f"end {mod_name}",
        "",
        f"#print axioms {thm_full}",
        "",
    ])
    return mod_name, thm_full, "\n".join(lines)


def _lake_build_module(lean_dir: Path, module_name: str, timeout_s: float = 120.0) -> float:
    t0 = time.perf_counter()
    res = subprocess.run(
        ["lake", "build", module_name],
        cwd=lean_dir,
        env=lean_env(),
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    elapsed = round(time.perf_counter() - t0, 3)
    if res.returncode != 0:
        raise RuntimeError(
            f"`lake build {module_name}` failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return elapsed


def _record_usage(metrics: RunMetrics, usage: TokenUsage) -> None:
    metrics.llm_input_tokens += usage.input_tokens
    metrics.llm_output_tokens += usage.output_tokens
    metrics.llm_thought_tokens += usage.thought_tokens
    metrics.llm_cached_tokens += usage.cached_tokens


def _summarize_edges(edges: Sequence[ProofEdge]) -> List[dict]:
    """Build structured per-edge summaries for both passing and failing verification reports."""
    return [
        {
            "edge": e.edge_key,
            "module": e.lean_module,
            "theorem": e.theorem_name,
            "status": e.status,
            "build_s": e.build_s,
            "reused": e.reused,
            "attempts": e.attempts,
            "error_message": (e.error_message[:1000] if e.error_message else ""),
        }
        for e in edges
    ]


class TheoremVOrchestrator:
    """Orchestrates Stage 1 (compile + soundness), Stage 2 (Speculated IR loop), and Stage 3 (repair)."""

    def __init__(
        self,
        backend: AgentBackend,
        lean_dir: Path,
        *,
        max_workers: int = 4,
        max_ir_iters: int = 6,
        max_repair_iters: int = 3,
        max_edge_retries: int = 2,
        filter_samples: int = 256,
        edge_timeout_s: float = 120.0,
    ) -> None:
        self.backend = backend
        self.lean_dir = lean_dir
        self.max_workers = max_workers
        self.max_ir_iters = max_ir_iters
        self.max_repair_iters = max_repair_iters
        self.max_edge_retries = max_edge_retries
        self.filter_samples = filter_samples
        self.edge_timeout_s = edge_timeout_s

    def _write_and_build_node(self, node: IRNode, metrics: RunMetrics) -> None:
        if not node.lean_code:
            return
        path = module_to_lean_path(self.lean_dir, node.lean_module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(node.lean_code, encoding="utf-8")
        metrics.lean_build_s = round(
            metrics.lean_build_s + _lake_build_module(self.lean_dir, node.lean_module, self.edge_timeout_s),
            3,
        )

    def _build_edges(self, task: VerificationTask, chain: Sequence[IRNode]) -> List[ProofEdge]:
        edges: List[ProofEdge] = []
        for lhs, rhs in zip(chain[:-1], chain[1:]):
            edge_mod = f"{task.proof_namespace}.Edge_{lhs.node_id}_to_{rhs.node_id}"
            thm_name = f"{lhs.node_id.lower()}_eq_{rhs.node_id.lower()}"
            fp = content_fingerprint(lhs.lean_code, rhs.lean_code)
            edges.append(
                ProofEdge(
                    lhs_id=lhs.node_id,
                    rhs_id=rhs.node_id,
                    theorem_name=thm_name,
                    lean_module=edge_mod,
                    fingerprint=fp,
                )
            )
        return edges

    def _compile_and_validate_duv(
        self,
        task: VerificationTask,
        rtl_files: Sequence[Path],
        metrics: RunMetrics,
    ) -> IRNode:
        val = validate_rtl_against_lean(
            rtl_files=rtl_files,
            top=task.top,
            num_cycles=task.soundness_cycles,
            reset_port=task.protocol.reset_port,
            reset_active_high=task.protocol.reset_active_high,
            lean_dir=self.lean_dir,
            lean_lib_name=task.lean_lib_name,
            lean_module=task.duv_lean_module,
            defines=task.defines,
            include_dirs=task.include_dirs,
            use_package=task.use_lean_package,
            flatten=task.flatten,
        )
        metrics.translator_validation_cycles = val.num_cycles
        metrics.translator_mismatches = val.mismatches
        metrics.lean_build_s = round(metrics.lean_build_s + val.lean_build_s, 3)
        if not val.passed_soundness_gate:
            raise RuntimeError(
                f"Translator soundness gate failed for {task.top}: "
                f"cycles={val.num_cycles}, mismatches={val.mismatches}"
            )

        duv_gen_path = module_to_lean_path(self.lean_dir, task.duv_lean_module)
        duv_gen_code = duv_gen_path.read_text(encoding="utf-8")
        wrapper_code = emit_duv_wrapper_lean(task)
        # Include generated RTL hash inside wrapper comment so fingerprint changes whenever RTL changes.
        # For package-mode outputs, hash the barrel file plus every submodule .lean file.
        if task.use_lean_package:
            pkg_dir = duv_gen_path.with_suffix("")
            fp_parts = [f"{duv_gen_path.name}\n{duv_gen_code}"]
            if pkg_dir.is_dir():
                for sub_path in sorted(pkg_dir.rglob("*.lean")):
                    rel = sub_path.relative_to(pkg_dir).as_posix()
                    fp_parts.append(f"{rel}\n{sub_path.read_text(encoding='utf-8')}")
            rtl_fp = content_fingerprint("\n---\n".join(fp_parts))
        else:
            rtl_fp = content_fingerprint(duv_gen_code)
        wrapper_with_fp = wrapper_code + f"-- duv_rtl_fingerprint: {rtl_fp}\n"

        duv_node = IRNode(
            node_id="DUV",
            kind="duv",
            lean_module=f"{task.proof_namespace}.DuvWrapper",
            lean_namespace=f"{task.proof_namespace}.DuvWrapper",
            entry_fn=task.duv_wrapper_fn,
            lean_code=wrapper_with_fp,
            description=f"Compiled RTL FSM wrapper for {task.top}",
        )
        self._write_and_build_node(duv_node, metrics)
        return duv_node

    def _triage_counterexample(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
        cex_inputs: Dict[str, int],
    ) -> bool:
        """Return True if `DUV(x) != REF(x)` (suspected real RTL bug), False if `DUV(x) == REF(x)` (IR error)."""
        if task.input_filter is not None and not task.input_filter(cex_inputs):
            logger.warning(
                "[%s] ignoring counterexample violating task.input_filter precondition: %s",
                task.task_id,
                cex_inputs,
            )
            return False
        ref_input_type = f"{task.ref_spec.lean_namespace}.Input"
        check = run_lean_diff_filter(
            lhs=duv_node,
            rhs=ref_node,
            input_type=ref_input_type,
            input_specs=task.ref_spec.inputs,
            output_specs=task.ref_spec.outputs,
            lean_dir=self.lean_dir,
            extra_imports=[task.ref_spec.lean_module],
            samples=[cex_inputs],
            timeout_s=self.edge_timeout_s,
            input_filter=task.input_filter,
            option_output=(task.protocol.effective_mode == "handshake"),
        )
        return bool(not check.passed and check.mismatches > 0)

    def _audit_composed_module(self, mod_name: str, proof_files: Sequence[Path]) -> dict:
        """Kernel-audit the composed proof and all edge proof files for zero sorry/custom axioms."""
        mod_path = module_to_lean_path(self.lean_dir, mod_name)
        rel_path = str(mod_path.relative_to(self.lean_dir))
        t0 = time.perf_counter()
        build_res = subprocess.run(
            ["lake", "build", mod_name],
            cwd=self.lean_dir,
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=self.edge_timeout_s,
        )
        build_s = round(time.perf_counter() - t0, 3)

        audit_res = subprocess.run(
            ["lake", "env", "lean", rel_path],
            cwd=self.lean_dir,
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=self.edge_timeout_s,
        )
        combined = f"{audit_res.stdout}\n{audit_res.stderr}"
        audited, disallowed = parse_axiom_audit(combined)

        forbidden: List[str] = []
        total_loc = 0
        total_thms = 0
        repo_root = self.lean_dir.parent
        for pf in proof_files:
            if pf.exists():
                txt = pf.read_text(encoding="utf-8")
                total_loc += sum(1 for ln in txt.splitlines() if ln.strip())
                total_thms += count_theorems(txt)
                pf_rel = pf.relative_to(repo_root) if pf.is_relative_to(repo_root) else pf
                forbidden.extend(
                    h for h in scan_forbidden_tokens(pf.parent, repo_root=repo_root) if h.startswith(f"{pf_rel}:")
                )

        passed = (
            build_res.returncode == 0
            and audit_res.returncode == 0
            and len(audited) >= 1
            and not disallowed
            and not forbidden
        )
        return {
            "passed": passed,
            "module": mod_name,
            "lake_build_s": build_s,
            "proof_loc": total_loc,
            "theorem_count": total_thms,
            "audited_theorems": audited,
            "disallowed_axioms": disallowed,
            "forbidden_source_hits": forbidden,
            "stdout": audit_res.stdout.strip(),
            "stderr": audit_res.stderr.strip(),
        }

    def verify(
        self,
        task: VerificationTask,
        *,
        enable_repair: bool = True,
        work_rtl_dir: Optional[Path] = None,
    ) -> VerificationReport:
        """Synchronous wrapper around `verify_async` for CLI runners and tests."""
        return asyncio.run(
            self.verify_async(task, enable_repair=enable_repair, work_rtl_dir=work_rtl_dir)
        )

    async def verify_async(
        self,
        task: VerificationTask,
        *,
        enable_repair: bool = True,
        work_rtl_dir: Optional[Path] = None,
    ) -> VerificationReport:
        """Run full Stages 1-3 verification for `task` and return a structured report."""
        t_start = time.perf_counter()
        metrics = RunMetrics(proof_status="RUNNING")
        repair_events: List[RepairEvent] = []
        proof_cache: Dict[str, EdgeProofResult] = {}

        # Stage 1a: Translate golden REF -> Lean 4 REF module and build it (via RefSpec Protocol)
        logger.info("[%s] Stage 1a: translating & building Lean REF (%s)", task.task_id, task.ref_spec.lean_module)
        ref_path = module_to_lean_path(self.lean_dir, task.ref_spec.lean_module)
        ref_code = task.ref_spec.translate_to_lean(out_lean=ref_path)
        ref_node = IRNode(
            node_id="REF",
            kind="ref",
            lean_module=task.ref_spec.lean_module,
            lean_namespace=task.ref_spec.lean_namespace,
            entry_fn=task.ref_spec.entry_fn,
            lean_code=ref_code,
            description=f"Translated golden reference for {task.top}",
        )
        metrics.lean_build_s = round(
            metrics.lean_build_s + _lake_build_module(self.lean_dir, ref_node.lean_module, self.edge_timeout_s),
            3,
        )

        # Keep a mutable list of RTL files (copied to temp/work dir only if patched in Stage 3)
        current_rtl_files: List[Path] = [Path(p).resolve() for p in task.rtl_files]
        temp_rtl_ctx: Optional[tempfile.TemporaryDirectory] = None

        try:
            # Stage 1b: Compile DUV + pass >= 10,000-cycle translator soundness gate
            logger.info("[%s] Stage 1b: compiling DUV & validating %d cycles via cocotb", task.task_id, task.soundness_cycles)
            duv_node = self._compile_and_validate_duv(task, current_rtl_files, metrics)
            logger.info("[%s] Stage 1b passed (%d cycles, 0 mismatches)", task.task_id, metrics.translator_validation_cycles)

            if task.protocol.effective_mode == "handshake":
                ref_node = IRNode(
                    node_id="REF",
                    kind="ref",
                    lean_module=duv_node.lean_module,
                    lean_namespace=duv_node.lean_namespace,
                    entry_fn="ref_eval_opt",
                    lean_code=ref_code,
                    description=f"Option-lifted golden reference for handshake module {task.top}",
                )

            chain: List[IRNode] = [duv_node, ref_node]
            last_edges: List[ProofEdge] = []
            async with self.backend.open_session(task, self.lean_dir) as session:
                # Stage 2: Propose initial Speculated IR chain
                logger.info("[%s] Stage 2: proposing initial Speculated IR chain", task.task_id)
                proposed_irs, usage = await session.propose_ir_chain(task, duv_node, ref_node)
                _record_usage(metrics, usage)
                chain = [duv_node, *proposed_irs, ref_node]
                logger.info(
                    "[%s] proposed chain: %s (tokens=%d)",
                    task.task_id,
                    " ≡ ".join(n.node_id for n in chain),
                    usage.total,
                )
                for ir in proposed_irs:
                    logger.info("[%s] building %s (%s)", task.task_id, ir.node_id, ir.lean_module)
                    self._write_and_build_node(ir, metrics)

                ref_input_type = f"{task.ref_spec.lean_namespace}.Input"
                repair_count = 0

                for ir_iter in range(1, self.max_ir_iters + 1):
                    metrics.ir_iterations = ir_iter
                    chain[0] = duv_node
                    edges = self._build_edges(task, chain)
                    last_edges = edges
                    nodes_by_id = {n.node_id: n for n in chain}
                    logger.info(
                        "[%s] IR iteration %d/%d: chain=%s",
                        task.task_id,
                        ir_iter,
                        self.max_ir_iters,
                        " ≡ ".join(n.node_id for n in chain),
                    )

                    # 2a. Fast native Lean differential filtering on every uncached edge
                    filter_failure: Optional[Tuple[ProofEdge, Dict[str, int], str]] = None
                    for edge in edges:
                        if edge.fingerprint in proof_cache:
                            edge.status = "proved"
                            continue
                        metrics.filter_runs += 1
                        logger.info("[%s] diff-filtering edge %s (%d samples)", task.task_id, edge.edge_key, self.filter_samples)
                        fres = run_lean_diff_filter(
                            lhs=nodes_by_id[edge.lhs_id],
                            rhs=nodes_by_id[edge.rhs_id],
                            input_type=ref_input_type,
                            input_specs=task.ref_spec.inputs,
                            output_specs=task.ref_spec.outputs,
                            lean_dir=self.lean_dir,
                            extra_imports=[task.ref_spec.lean_module],
                            num_samples=self.filter_samples,
                            timeout_s=self.edge_timeout_s,
                            input_filter=task.input_filter,
                            option_output=(task.protocol.effective_mode == "handshake"),
                        )
                        if not fres.passed:
                            logger.warning("[%s] diff-filter mismatch on %s: %s", task.task_id, edge.edge_key, fres.error or fres.first_counterexample)
                            cex = (
                                fres.first_counterexample["inputs"]
                                if fres.first_counterexample and "inputs" in fres.first_counterexample
                                else {}
                            )
                            fb = fres.error or f"Diff filter mismatch on {edge.edge_key}: {fres.first_counterexample}"
                            edge.status = "counterexample" if cex else "error"
                            edge.counterexample = cex or None
                            edge.error_message = fb
                            filter_failure = (edge, cex, fb)
                            break
                        edge.status = "filtered"
                        logger.info("[%s] diff-filter PASSED on %s (%.2fs)", task.task_id, edge.edge_key, fres.elapsed_s)

                    if filter_failure is not None:
                        bad_edge, cex_inputs, feedback = filter_failure
                        is_real_bug = bool(cex_inputs) and self._triage_counterexample(task, duv_node, ref_node, cex_inputs)
                        if is_real_bug:
                            repaired, duv_node, current_rtl_files, temp_rtl_ctx, bug_conf = await self._handle_stage3_repair(
                                session=session,
                                task=task,
                                cex_inputs=cex_inputs,
                                current_rtl_files=current_rtl_files,
                                temp_rtl_ctx=temp_rtl_ctx,
                                work_rtl_dir=work_rtl_dir,
                                enable_repair=enable_repair,
                                repair_count=repair_count,
                                edges=edges,
                                proof_cache=proof_cache,
                                repair_events=repair_events,
                                metrics=metrics,
                            )
                            if not repaired:
                                metrics.proof_status = "CONFIRMED_BUG" if bug_conf.confirmed else "FAIL"
                                metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
                                return VerificationReport(
                                    task_id=task.task_id,
                                    top=task.top,
                                    passed=False,
                                    end_to_end_theorem=None,
                                    ir_chain=[n.node_id for n in chain],
                                    edge_summaries=_summarize_edges(edges),
                                    repair_events=repair_events,
                                    audit_report=None,
                                    metrics=metrics,
                                    error=f"Confirmed RTL bug at {cex_inputs}; repair disabled or unavailable.",
                                )
                            repair_count += 1
                            continue

                        # Flawed Speculated IR: revise and re-filter
                        chain, usage = await session.revise_ir(task, chain, bad_edge, feedback)
                        _record_usage(metrics, usage)
                        for ir in chain[1:-1]:
                            self._write_and_build_node(ir, metrics)
                        continue

                    # 2b. Parallel subagent proving for all adjacent edges
                    metrics.subagent_runs += len(edges)
                    edge_results, usage = await prove_edges_parallel(
                        task=task,
                        nodes_by_id=nodes_by_id,
                        edges=edges,
                        session=session,
                        lean_dir=self.lean_dir,
                        proof_cache=proof_cache,
                        max_workers=self.max_workers,
                        timeout_s=self.edge_timeout_s,
                        max_edge_retries=self.max_edge_retries,
                    )
                    _record_usage(metrics, usage)
                    for e, res in zip(edges, edge_results):
                        e.status = res.status
                        e.proof_code = res.proof_code
                        e.lean_module = res.lean_module
                        e.theorem_name = res.theorem_name
                        e.build_s = res.build_s
                        e.error_message = res.error_message
                        e.counterexample = res.counterexample
                        e.reused = res.reused
                        e.attempts = res.attempts
                        metrics.lean_build_s = round(metrics.lean_build_s + res.build_s, 3)
                        if res.reused:
                            metrics.reused_edge_proofs += 1

                    if all(r.status == "proved" for r in edge_results):
                        # Stage 2c: Compose end-to-end proof by transitivity & kernel-audit
                        comp_mod, thm_full, comp_code = emit_end_to_end_composition_lean(task, chain, edges)
                        comp_path = module_to_lean_path(self.lean_dir, comp_mod)
                        comp_path.parent.mkdir(parents=True, exist_ok=True)
                        comp_path.write_text(comp_code, encoding="utf-8")

                        proof_files = [
                            *(module_to_lean_path(self.lean_dir, e.lean_module) for e in edges),
                            comp_path,
                        ]
                        audit = self._audit_composed_module(comp_mod, proof_files)
                        metrics.lean_build_s = round(metrics.lean_build_s + audit["lake_build_s"], 3)
                        metrics.proof_loc = audit["proof_loc"]
                        metrics.theorem_count = audit["theorem_count"]
                        metrics.proof_status = "PROVED" if audit["passed"] else "AUDIT_FAILED"
                        metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)

                        edge_summaries = _summarize_edges(edges)
                        return VerificationReport(
                            task_id=task.task_id,
                            top=task.top,
                            passed=audit["passed"],
                            end_to_end_theorem=thm_full if audit["passed"] else None,
                            ir_chain=[n.node_id for n in chain],
                            edge_summaries=edge_summaries,
                            repair_events=repair_events,
                            audit_report=audit,
                            metrics=metrics,
                            error=None if audit["passed"] else f"Kernel audit failed: {audit}",
                        )

                    # Handle timeouts -> subdivide edge
                    timed_out = next((e for e in edges if e.status == "timeout"), None)
                    if timed_out is not None:
                        logger.info("[%s] subdividing timed-out edge %s", task.task_id, timed_out.edge_key)
                        stale_edge_path = module_to_lean_path(self.lean_dir, timed_out.lean_module)
                        if stale_edge_path.exists():
                            stale_edge_path.unlink()
                        chain, usage = await session.subdivide_edge(task, chain, timed_out, timed_out.error_message)
                        _record_usage(metrics, usage)
                        for ir in chain[1:-1]:
                            self._write_and_build_node(ir, metrics)
                        continue

                    # Handle counterexample -> triage DUV vs REF
                    cex_edge = next((e for e in edges if e.status == "counterexample"), None)
                    if cex_edge is not None:
                        cex_inputs = cex_edge.counterexample or {}
                        is_real_bug = bool(cex_inputs) and self._triage_counterexample(task, duv_node, ref_node, cex_inputs)
                        if is_real_bug:
                            repaired, duv_node, current_rtl_files, temp_rtl_ctx, bug_conf = await self._handle_stage3_repair(
                                session=session,
                                task=task,
                                cex_inputs=cex_inputs,
                                current_rtl_files=current_rtl_files,
                                temp_rtl_ctx=temp_rtl_ctx,
                                work_rtl_dir=work_rtl_dir,
                                enable_repair=enable_repair,
                                repair_count=repair_count,
                                edges=edges,
                                proof_cache=proof_cache,
                                repair_events=repair_events,
                                metrics=metrics,
                            )
                            if not repaired:
                                metrics.proof_status = "CONFIRMED_BUG" if bug_conf.confirmed else "FAIL"
                                metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
                                return VerificationReport(
                                    task_id=task.task_id,
                                    top=task.top,
                                    passed=False,
                                    end_to_end_theorem=None,
                                    ir_chain=[n.node_id for n in chain],
                                    edge_summaries=_summarize_edges(edges),
                                    repair_events=repair_events,
                                    audit_report=None,
                                    metrics=metrics,
                                    error=f"Confirmed RTL bug at {cex_inputs}; repair disabled or unavailable.",
                                )
                            repair_count += 1
                            continue

                        chain, usage = await session.revise_ir(task, chain, cex_edge, cex_edge.error_message)
                        _record_usage(metrics, usage)
                        for ir in chain[1:-1]:
                            self._write_and_build_node(ir, metrics)
                        continue

                    # Unrecoverable edge error
                    err_edge = next((e for e in edges if e.status == "error"), edges[0])
                    metrics.proof_status = "ERROR"
                    metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
                    return VerificationReport(
                        task_id=task.task_id,
                        top=task.top,
                        passed=False,
                        end_to_end_theorem=None,
                        ir_chain=[n.node_id for n in chain],
                        edge_summaries=_summarize_edges(edges),
                        repair_events=repair_events,
                        audit_report=None,
                        metrics=metrics,
                        error=f"Edge {err_edge.edge_key} failed: {err_edge.error_message}",
                    )

                metrics.proof_status = "MAX_ITERS_EXCEEDED"
                metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
                return VerificationReport(
                    task_id=task.task_id,
                    top=task.top,
                    passed=False,
                    end_to_end_theorem=None,
                    ir_chain=[n.node_id for n in chain],
                    edge_summaries=_summarize_edges(last_edges),
                    repair_events=repair_events,
                    audit_report=None,
                    metrics=metrics,
                    error=f"Exceeded max_ir_iters={self.max_ir_iters}",
                )
        except (TimeoutError, asyncio.TimeoutError) as exc:
            logger.error("[%s] Verification timed out: %s", task.task_id, exc)
            metrics.proof_status = "TIMEOUT"
            metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
            return VerificationReport(
                task_id=task.task_id,
                top=task.top,
                passed=False,
                end_to_end_theorem=None,
                ir_chain=[n.node_id for n in chain] if "chain" in locals() else ["DUV", "REF"],
                edge_summaries=_summarize_edges(last_edges) if "last_edges" in locals() else [],
                repair_events=repair_events,
                audit_report=None,
                metrics=metrics,
                error=f"Timeout: {exc}",
            )
        except RuntimeError as exc:
            # Stage 1 soundness gate failures must propagate; Stage 2/3 planner or build
            # failures return a structured failing report so artifacts are always persisted.
            if "Translator soundness gate failed" in str(exc):
                raise
            logger.error("[%s] Verification failed: %s", task.task_id, exc)
            metrics.proof_status = "ERROR"
            metrics.active_wall_clock_s = round(time.perf_counter() - t_start, 3)
            return VerificationReport(
                task_id=task.task_id,
                top=task.top,
                passed=False,
                end_to_end_theorem=None,
                ir_chain=[n.node_id for n in chain] if "chain" in locals() else ["DUV", "REF"],
                edge_summaries=_summarize_edges(last_edges) if "last_edges" in locals() else [],
                repair_events=repair_events,
                audit_report=None,
                metrics=metrics,
                error=str(exc),
            )
        finally:
            if temp_rtl_ctx is not None:
                temp_rtl_ctx.cleanup()

    async def _handle_stage3_repair(
        self,
        *,
        session: AgentSession,
        task: VerificationTask,
        cex_inputs: Dict[str, int],
        current_rtl_files: List[Path],
        temp_rtl_ctx: Optional[tempfile.TemporaryDirectory],
        work_rtl_dir: Optional[Path],
        enable_repair: bool,
        repair_count: int,
        edges: Sequence[ProofEdge],
        proof_cache: Dict[str, EdgeProofResult],
        repair_events: List[RepairEvent],
        metrics: RunMetrics,
    ) -> Tuple[bool, IRNode, List[Path], Optional[tempfile.TemporaryDirectory], BugConfirmationResult]:
        """Confirm bug via cocotb on unmodified RTL, apply patch to working copy, recompile & validate."""
        bug_conf = confirm_bug_in_sim(task, cex_inputs, rtl_files_override=current_rtl_files)
        if not bug_conf.confirmed or not enable_repair or repair_count >= self.max_repair_iters:
            return False, IRNode("DUV", "duv", "", "", ""), current_rtl_files, temp_rtl_ctx, bug_conf

        rtl_source = current_rtl_files[0].read_text(encoding="utf-8")
        patch_res, usage = await session.diagnose_and_patch(task, bug_conf, rtl_source)
        _record_usage(metrics, usage)
        if patch_res is None:
            return False, IRNode("DUV", "duv", "", "", ""), current_rtl_files, temp_rtl_ctx, bug_conf

        target_file, patched_text, patch_summary = patch_res

        # Stage patched RTL in an isolated working copy so original benchmark RTL stays untouched
        if work_rtl_dir is not None:
            patch_dir = work_rtl_dir
            patch_dir.mkdir(parents=True, exist_ok=True)
        else:
            if temp_rtl_ctx is None:
                temp_rtl_ctx = tempfile.TemporaryDirectory(prefix=f"theoremv_repair_{task.top}_")
            patch_dir = Path(temp_rtl_ctx.name)

        new_rtl_files: List[Path] = []
        patched_name = Path(target_file).name
        for f in current_rtl_files:
            dst = patch_dir / f.name
            if f.name == patched_name:
                dst.write_text(patched_text, encoding="utf-8")
            else:
                shutil.copy2(f, dst)
            new_rtl_files.append(dst)

        # Recompile patched RTL and re-verify translator soundness gate (>= 10,000 cycles)
        new_duv = self._compile_and_validate_duv(task, new_rtl_files, metrics)

        reused = [e.edge_key for e in edges if e.lhs_id != "DUV" and e.fingerprint in proof_cache]
        reproved = [e.edge_key for e in edges if e.lhs_id == "DUV"]

        repair_events.append(
            RepairEvent(
                iteration=repair_count + 1,
                bug_confirmation=bug_conf,
                patched_file=patched_name,
                patch_summary=patch_summary,
                reused_edges=reused,
                reproved_edges=reproved,
                soundness_cycles=metrics.translator_validation_cycles,
                soundness_mismatches=metrics.translator_mismatches,
            )
        )
        return True, new_duv, new_rtl_files, temp_rtl_ctx, bug_conf
