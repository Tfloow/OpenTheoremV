"""Parallel subagent edge prover and per-edge Lean 4 kernel checker (Phase 2, M2.2).

Single owner of:
- Dispatching adjacent equivalence edges (`DUV ≡ IR1`, ..., `IRk ≡ REF`) to
  isolated parallel async provers via `asyncio.gather` + `asyncio.Semaphore`.
- Caching/reusing kernel-verified edge proofs by `ProofEdge.fingerprint` so
  Stage 3 RTL repairs never re-prove intact `IR ≡ REF` edges.
- Auditing every proved edge for zero `sorry`/`admit`/custom axioms.
"""

from __future__ import annotations

import asyncio
import inspect
import logging
import re
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from agent.llm_backend import AgentSession, TokenUsage, validate_counterexample
from agent.models import EdgeProofResult, IRNode, ProofEdge, ProverResponse, VerificationTask
from verification.proof_audit import (
    lean_env,
    scan_forbidden_tokens,
    verify_edge_theorem,
)

logger = logging.getLogger("theoremv.prover")

# Matches bv_decide counterexample lines like `a = 0xff#8` or `in_a := 255#8`
_CEX_LINE_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?::=|=)\s*(0x[0-9a-fA-F]+|\d+)(?:#\d+)?\s*$")


def module_to_lean_path(lean_dir: Path, module_name: str) -> Path:
    """Convert a dotted Lean module name like `TheoremV.Proofs.Foo.Bar` to a `.lean` path."""
    return lean_dir.joinpath(*module_name.split(".")).with_suffix(".lean")


def extract_counterexample_from_lean_output(
    output: str,
    operand_names: List[str],
) -> Optional[Dict[str, int]]:
    """Extract concrete counterexample assignments from Lean/bv_decide output.

    Scopes parsing to the counterexample assignment block (starting after
    `found a counterexample`) so unrelated `var = val` text later in compiler
    output cannot overwrite the real witness.
    """
    if not operand_names:
        return None
    name_lookup = {n: n for n in operand_names}
    for n in operand_names:
        name_lookup[f"in_{n}"] = n

    lines = output.splitlines()
    start_idx: Optional[int] = None
    for i, line in enumerate(lines):
        if "found a counterexample" in line.lower():
            start_idx = i + 1
            break
    if start_idx is None:
        # No bv_decide witness block: `var = val` lines elsewhere (goal displays, `#eval`
        # output) are never a counterexample and must not short-circuit tactic retries.
        return None

    found: Dict[str, int] = {}
    started_block = False
    for line in lines[start_idx:]:
        m = _CEX_LINE_RE.match(line)
        if m:
            started_block = True
            raw_name, raw_val = m.group(1), m.group(2)
            if raw_name in name_lookup and name_lookup[raw_name] not in found:
                found[name_lookup[raw_name]] = int(raw_val, 0)
        elif started_block:
            break

    if all(n in found for n in operand_names):
        return found
    return None


def _run_subprocess(
    cmd: List[str],
    cwd: Path,
    timeout_s: float,
    input_text: Optional[str] = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=lean_env(),
        input=input_text,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )


def _coerce_prover_response(raw: object) -> ProverResponse:
    """Normalize a backend's `prove_edge` return value (`ProverResponse` or legacy `str`)."""
    if isinstance(raw, ProverResponse):
        return raw
    return ProverResponse(status="proof", lean_code=str(raw))


def _prove_edge_supported_kwargs(session: AgentSession) -> Tuple[bool, bool, bool]:
    """Inspect `session.prove_edge` once to check support for `(feedback, conversation_id, attempt)`."""
    try:
        sig = inspect.signature(session.prove_edge)
    except (TypeError, ValueError):
        return False, False, False
    params = sig.parameters
    has_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())
    return (
        has_var_kw or "feedback" in params,
        has_var_kw or "conversation_id" in params,
        has_var_kw or "attempt" in params,
    )


async def _invoke_prove_edge(
    session: AgentSession,
    task: VerificationTask,
    lhs: IRNode,
    rhs: IRNode,
    edge: ProofEdge,
    *,
    feedback: Optional[str],
    conversation_id: Optional[str],
    attempt: int,
    timeout_s: float,
    supported_kwargs: Tuple[bool, bool, bool],
) -> Tuple[ProverResponse, TokenUsage]:
    supports_feedback, supports_conv, supports_attempt = supported_kwargs
    kwargs: Dict[str, object] = {}
    if supports_feedback and feedback is not None:
        kwargs["feedback"] = feedback
    if supports_conv and conversation_id is not None:
        kwargs["conversation_id"] = conversation_id
    if supports_attempt:
        kwargs["attempt"] = attempt
    raw, usage = await asyncio.wait_for(
        session.prove_edge(task, lhs, rhs, edge, **kwargs),
        timeout=timeout_s,
    )
    return _coerce_prover_response(raw), usage


async def _prove_single_edge(
    task: VerificationTask,
    lhs: IRNode,
    rhs: IRNode,
    edge: ProofEdge,
    session: AgentSession,
    lean_dir: Path,
    proof_cache: Dict[str, EdgeProofResult],
    timeout_s: float,
    sem: asyncio.Semaphore,
    max_edge_retries: int = 0,
) -> Tuple[EdgeProofResult, TokenUsage]:
    """Prove one adjacent edge, reusing a cached kernel-checked proof if fingerprint matches.

    Supports bounded tactic-error retries (`max_edge_retries`) by feeding Lean
    compiler diagnostics back to the prover (continuing the same prover
    conversation when supported). On terminal failure, removes drafts this call
    created and restores any pre-existing file at the edge module path, so failed
    drafts never poison global audits and previously committed proofs survive.
    """
    if edge.fingerprint and edge.fingerprint in proof_cache:
        cached = proof_cache[edge.fingerprint]
        if cached.status == "proved":
            logger.info("[edge %s] cache hit (reusing %s)", edge.edge_key, cached.lean_module)
            cached_path = module_to_lean_path(lean_dir, cached.lean_module)
            if not cached_path.exists() and cached.proof_code:
                cached_path.parent.mkdir(parents=True, exist_ok=True)
                cached_path.write_text(cached.proof_code, encoding="utf-8")
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="proved",
                    proof_code=cached.proof_code,
                    theorem_name=cached.theorem_name,
                    lean_module=cached.lean_module,
                    build_s=0.0,
                    elapsed_s=0.0,
                    tokens_used=0,
                    reused=True,
                    attempts=0,
                ),
                TokenUsage(),
            )

    async with sem:
        t0 = time.perf_counter()
        total_usage = TokenUsage()
        total_build_s = 0.0
        last_err: Optional[str] = None
        last_code = ""
        prover_conv_id: Optional[str] = None
        max_attempts = max(1, 1 + max_edge_retries)
        proof_path = module_to_lean_path(lean_dir, edge.lean_module)
        prior_proof: Optional[str] = proof_path.read_text(encoding="utf-8") if proof_path.is_file() else None
        supported_kwargs = _prove_edge_supported_kwargs(session)
        proved = False

        try:
            for attempt in range(1, max_attempts + 1):
                if attempt > 1 and not supported_kwargs[0]:
                    # Minimal test stub that does not accept retry feedback kwargs
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            proof_code=last_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=last_err or "Prover retry unsupported by backend",
                            attempts=attempt - 1,
                        ),
                        total_usage,
                    )

                logger.info(
                    "[edge %s] dispatching prover (%s ≡ %s, attempt %d/%d)",
                    edge.edge_key,
                    lhs.lean_module,
                    rhs.lean_module,
                    attempt,
                    max_attempts,
                )
                try:
                    resp, usage = await _invoke_prove_edge(
                        session,
                        task,
                        lhs,
                        rhs,
                        edge,
                        feedback=last_err,
                        conversation_id=prover_conv_id,
                        attempt=attempt,
                        timeout_s=timeout_s,
                        supported_kwargs=supported_kwargs,
                    )
                except (TimeoutError, asyncio.TimeoutError) as exc:
                    logger.warning("[edge %s] prover timed out after %.1fs", edge.edge_key, time.perf_counter() - t0)
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="timeout",
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=str(exc) or f"Prover timed out after {timeout_s}s",
                            attempts=attempt,
                        ),
                        total_usage,
                    )
                except Exception as exc:  # noqa: BLE001
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=f"{type(exc).__name__}: {exc}",
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                total_usage = total_usage + usage
                if resp.conversation_id:
                    prover_conv_id = resp.conversation_id

                # Structured counterexample reported directly by the prover -> triage via Lean + cocotb
                if resp.status == "counterexample" and resp.counterexample is not None:
                    op_specs = list(task.protocol.operand_ports)
                    cex_invalid = validate_counterexample(resp.counterexample, op_specs)
                    if cex_invalid is not None:
                        last_err = (
                            f"Prover reported invalid counterexample ({cex_invalid}); expected unsigned "
                            f"integers for operands {[p.name for p in op_specs]}."
                        )
                        logger.warning("[edge %s] attempt %d/%d: %s", edge.edge_key, attempt, max_attempts, last_err)
                        if attempt < max_attempts:
                            continue
                        return (
                            EdgeProofResult(
                                edge_key=edge.edge_key,
                                status="error",
                                theorem_name=edge.theorem_name,
                                lean_module=edge.lean_module,
                                build_s=round(total_build_s, 3),
                                elapsed_s=round(time.perf_counter() - t0, 3),
                                tokens_used=total_usage.total,
                                error_message=last_err,
                                attempts=attempt,
                            ),
                            total_usage,
                        )
                    logger.info(
                        "[edge %s] prover reported counterexample %s on attempt %d",
                        edge.edge_key,
                        resp.counterexample,
                        attempt,
                    )
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="counterexample",
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            counterexample=resp.counterexample,
                            error_message=resp.summary or f"Prover reported counterexample {resp.counterexample}",
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                if resp.status != "proof" or not resp.lean_code.strip():
                    last_err = resp.summary or "Prover returned empty Lean proof."
                    logger.warning(
                        "[edge %s] attempt %d/%d returned non-proof (%s)",
                        edge.edge_key,
                        attempt,
                        max_attempts,
                        last_err[:200],
                    )
                    if attempt < max_attempts:
                        continue
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=last_err,
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                proof_code = resp.lean_code
                last_code = proof_code

                # Static forbidden-token check before invoking Lean
                proof_path.parent.mkdir(parents=True, exist_ok=True)
                proof_path.write_text(proof_code, encoding="utf-8")

                repo_root = lean_dir.parent
                proof_rel = proof_path.relative_to(repo_root) if proof_path.is_relative_to(repo_root) else proof_path
                forbidden = scan_forbidden_tokens(proof_path.parent, repo_root=repo_root)
                file_forbidden = [h for h in forbidden if h.startswith(f"{proof_rel}:")]
                if file_forbidden:
                    proof_path.unlink(missing_ok=True)
                    last_err = "Forbidden Lean token in subagent proof: " + "; ".join(file_forbidden)
                    if attempt < max_attempts:
                        continue
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            proof_code=proof_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=last_err,
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                # Kernel check via `lake build <module>` + `lake env lean --stdin` (statement type + `#print axioms`)
                t_build = time.perf_counter()
                try:
                    build_res = await asyncio.to_thread(
                        _run_subprocess, ["lake", "build", edge.lean_module], lean_dir, timeout_s
                    )
                except subprocess.TimeoutExpired:
                    total_build_s += time.perf_counter() - t_build
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="timeout",
                            proof_code=proof_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=f"Lean kernel check timed out after {timeout_s}s",
                            attempts=attempt,
                        ),
                        total_usage,
                    )
                total_build_s += time.perf_counter() - t_build

                if build_res.returncode != 0:
                    proof_path.unlink(missing_ok=True)
                    combined = f"{build_res.stdout}\n{build_res.stderr}"
                    op_names = [p.name for p in task.protocol.operand_ports]
                    cex = extract_counterexample_from_lean_output(combined, op_names)
                    if cex is not None or "found a counterexample" in combined.lower():
                        return (
                            EdgeProofResult(
                                edge_key=edge.edge_key,
                                status="counterexample",
                                proof_code=proof_code,
                                theorem_name=edge.theorem_name,
                                lean_module=edge.lean_module,
                                build_s=round(total_build_s, 3),
                                elapsed_s=round(time.perf_counter() - t0, 3),
                                tokens_used=total_usage.total,
                                counterexample=cex,
                                error_message=combined.strip(),
                                attempts=attempt,
                            ),
                            total_usage,
                        )
                    last_err = combined.strip()
                    logger.warning(
                        "[edge %s] lake build failed on attempt %d/%d",
                        edge.edge_key,
                        attempt,
                        max_attempts,
                    )
                    if attempt < max_attempts:
                        continue
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            proof_code=proof_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=last_err,
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                try:
                    audit_res = await asyncio.to_thread(
                        verify_edge_theorem,
                        lean_dir,
                        edge_module=edge.lean_module,
                        theorem_name=edge.theorem_name,
                        ref_module=task.ref_spec.lean_module,
                        ref_input_type=f"{task.ref_spec.lean_namespace}.Input",
                        lhs_module=lhs.lean_module,
                        lhs_qualified_fn=lhs.qualified_fn,
                        rhs_module=rhs.lean_module,
                        rhs_qualified_fn=rhs.qualified_fn,
                        precondition_lean=task.protocol.precondition_lean,
                        timeout_s=timeout_s,
                        runner=_run_subprocess,
                    )
                except subprocess.TimeoutExpired:
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="timeout",
                            proof_code=proof_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=f"Lean kernel check timed out after {timeout_s}s",
                            attempts=attempt,
                        ),
                        total_usage,
                    )
                if not audit_res.passed:
                    proof_path.unlink(missing_ok=True)
                    last_err = audit_res.error_message
                    logger.warning(
                        "[edge %s] theorem/axiom audit failed on attempt %d/%d: %s",
                        edge.edge_key,
                        attempt,
                        max_attempts,
                        last_err,
                    )
                    if attempt < max_attempts:
                        continue
                    return (
                        EdgeProofResult(
                            edge_key=edge.edge_key,
                            status="error",
                            proof_code=proof_code,
                            theorem_name=edge.theorem_name,
                            lean_module=edge.lean_module,
                            build_s=round(total_build_s, 3),
                            elapsed_s=round(time.perf_counter() - t0, 3),
                            tokens_used=total_usage.total,
                            error_message=last_err,
                            attempts=attempt,
                        ),
                        total_usage,
                    )

                elapsed_s = round(time.perf_counter() - t0, 3)
                logger.info(
                    "[edge %s] PROVED in %.1fs (attempts=%d, lake_build=%.1fs, tokens=%d)",
                    edge.edge_key,
                    elapsed_s,
                    attempt,
                    total_build_s,
                    total_usage.total,
                )
                result = EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="proved",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=round(total_build_s, 3),
                    elapsed_s=elapsed_s,
                    tokens_used=total_usage.total,
                    reused=False,
                    attempts=attempt,
                )
                proved = True
                if edge.fingerprint:
                    proof_cache[edge.fingerprint] = result
                return result, total_usage

            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="error",
                    proof_code=last_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=round(total_build_s, 3),
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=total_usage.total,
                    error_message=last_err or "Exhausted prover attempts",
                    attempts=max_attempts,
                ),
                total_usage,
            )
        finally:
            if not proved:
                if prior_proof is not None:
                    proof_path.parent.mkdir(parents=True, exist_ok=True)
                    proof_path.write_text(prior_proof, encoding="utf-8")
                else:
                    proof_path.unlink(missing_ok=True)


async def prove_edges_parallel(
    task: VerificationTask,
    nodes_by_id: Dict[str, IRNode],
    edges: List[ProofEdge],
    session: AgentSession,
    lean_dir: Path,
    proof_cache: Dict[str, EdgeProofResult],
    max_workers: int = 4,
    timeout_s: float = 120.0,
    max_edge_retries: int = 0,
) -> Tuple[List[EdgeProofResult], TokenUsage]:
    """Dispatch all adjacent equivalence edges to isolated parallel async subagents."""
    if not edges:
        return [], TokenUsage()

    worker_count = max(1, min(max_workers, len(edges)))
    sem = asyncio.Semaphore(worker_count)

    outcomes = await asyncio.gather(
        *(
            _prove_single_edge(
                task,
                nodes_by_id[e.lhs_id],
                nodes_by_id[e.rhs_id],
                e,
                session,
                lean_dir,
                proof_cache,
                timeout_s,
                sem,
                max_edge_retries=max_edge_retries,
            )
            for e in edges
        )
    )

    ordered: List[EdgeProofResult] = []
    total_usage = TokenUsage()
    for res, usage in outcomes:
        ordered.append(res)
        total_usage = total_usage + usage
    return ordered, total_usage
