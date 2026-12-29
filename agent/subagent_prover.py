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
import logging
import re
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from agent.llm_backend import AgentSession, TokenUsage
from agent.models import EdgeProofResult, IRNode, ProofEdge, VerificationTask
from verification.proof_audit import (
    count_theorems,
    lean_env,
    parse_axiom_audit,
    scan_forbidden_tokens,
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
    start_idx = 0
    for i, line in enumerate(lines):
        if "found a counterexample" in line.lower():
            start_idx = i + 1
            break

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


def _run_subprocess(cmd: List[str], cwd: Path, timeout_s: float) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=lean_env(),
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )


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
) -> Tuple[EdgeProofResult, TokenUsage]:
    """Prove one adjacent edge, reusing a cached kernel-checked proof if fingerprint matches."""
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
                ),
                TokenUsage(),
            )

    async with sem:
        t0 = time.perf_counter()
        logger.info("[edge %s] dispatching prover (%s ≡ %s)", edge.edge_key, lhs.lean_module, rhs.lean_module)
        try:
            proof_code, usage = await asyncio.wait_for(
                session.prove_edge(task, lhs, rhs, edge),
                timeout=timeout_s,
            )
        except (TimeoutError, asyncio.TimeoutError) as exc:
            logger.warning("[edge %s] prover timed out after %.1fs", edge.edge_key, time.perf_counter() - t0)
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="timeout",
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    error_message=str(exc) or f"Prover timed out after {timeout_s}s",
                ),
                TokenUsage(),
            )
        except Exception as exc:  # noqa: BLE001
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="error",
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    error_message=f"{type(exc).__name__}: {exc}",
                ),
                TokenUsage(),
            )

        # Static forbidden-token check before writing into canonical lean/
        proof_path = module_to_lean_path(lean_dir, edge.lean_module)
        proof_path.parent.mkdir(parents=True, exist_ok=True)
        proof_path.write_text(proof_code, encoding="utf-8")

        repo_root = lean_dir.parent
        proof_rel = proof_path.relative_to(repo_root) if proof_path.is_relative_to(repo_root) else proof_path
        forbidden = scan_forbidden_tokens(proof_path.parent, repo_root=repo_root)
        file_forbidden = [h for h in forbidden if h.startswith(f"{proof_rel}:")]
        if file_forbidden:
            proof_path.unlink(missing_ok=True)
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="error",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=usage.total,
                    error_message="Forbidden Lean token in subagent proof: " + "; ".join(file_forbidden),
                ),
                usage,
            )

        # Kernel check via `lake build <module>` + `lake env lean <rel_path>` for `#print axioms`
        rel_path = str(proof_path.relative_to(lean_dir))
        t_build = time.perf_counter()
        try:
            build_res = await asyncio.to_thread(
                _run_subprocess, ["lake", "build", edge.lean_module], lean_dir, timeout_s
            )
        except subprocess.TimeoutExpired:
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="timeout",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=round(time.perf_counter() - t_build, 3),
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=usage.total,
                    error_message=f"Lean kernel check timed out after {timeout_s}s",
                ),
                usage,
            )
        build_s = round(time.perf_counter() - t_build, 3)

        if build_res.returncode != 0:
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
                        build_s=build_s,
                        elapsed_s=round(time.perf_counter() - t0, 3),
                        tokens_used=usage.total,
                        counterexample=cex,
                        error_message=combined.strip(),
                    ),
                    usage,
                )
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="error",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=build_s,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=usage.total,
                    error_message=combined.strip(),
                ),
                usage,
            )

        try:
            audit_res = await asyncio.to_thread(
                _run_subprocess, ["lake", "env", "lean", rel_path], lean_dir, timeout_s
            )
        except subprocess.TimeoutExpired:
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="timeout",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=build_s,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=usage.total,
                    error_message=f"Lean axiom audit timed out after {timeout_s}s",
                ),
                usage,
            )
        combined_audit = f"{audit_res.stdout}\n{audit_res.stderr}"
        audited, disallowed = parse_axiom_audit(combined_audit)
        full_thm = f"{edge.lean_module}.{edge.theorem_name}"
        target_audited = full_thm in audited or edge.theorem_name in audited
        if audit_res.returncode != 0 or disallowed or not target_audited:
            logger.warning(
                "[edge %s] axiom audit failed: target=%s audited=%s disallowed=%s",
                edge.edge_key,
                full_thm,
                sorted(audited.keys()),
                disallowed,
            )
            return (
                EdgeProofResult(
                    edge_key=edge.edge_key,
                    status="error",
                    proof_code=proof_code,
                    theorem_name=edge.theorem_name,
                    lean_module=edge.lean_module,
                    build_s=build_s,
                    elapsed_s=round(time.perf_counter() - t0, 3),
                    tokens_used=usage.total,
                    error_message=(
                        f"Axiom audit failed for {edge.lean_module}: "
                        f"target={full_thm}, audited={sorted(audited.keys())}, disallowed={disallowed}"
                    ),
                ),
                usage,
            )

        elapsed_s = round(time.perf_counter() - t0, 3)
        logger.info(
            "[edge %s] PROVED in %.1fs (lake_build=%.1fs, tokens=%d)",
            edge.edge_key,
            elapsed_s,
            build_s,
            usage.total,
        )
        result = EdgeProofResult(
            edge_key=edge.edge_key,
            status="proved",
            proof_code=proof_code,
            theorem_name=edge.theorem_name,
            lean_module=edge.lean_module,
            build_s=build_s,
            elapsed_s=elapsed_s,
            tokens_used=usage.total,
            reused=False,
        )
        if edge.fingerprint:
            proof_cache[edge.fingerprint] = result
        return result, usage


async def prove_edges_parallel(
    task: VerificationTask,
    nodes_by_id: Dict[str, IRNode],
    edges: List[ProofEdge],
    session: AgentSession,
    lean_dir: Path,
    proof_cache: Dict[str, EdgeProofResult],
    max_workers: int = 4,
    timeout_s: float = 120.0,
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
