"""Google Antigravity Python SDK (`google-antigravity`) backend for TheoremV Phase 2+.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- `paper.pdf` runs Claude Code `v2.1.319` with `DeepSeek-V4.1-Flash-1017` (and
  commercial LLMs for RIDECORE). For ToS compliance, this repository uses the
  official Google Antigravity Python SDK (`google-antigravity`) with a
  planner/prover model split (`gemini-4-neon` planner, `gemini-helium` parallel
  edge provers by default).

Architecture:
- One persistent Main Agent (`planner_model`) per verification task via
  `open_session`, retaining multi-turn context across `propose_ir_chain`,
  `revise_ir`, `subdivide_edge`, and `diagnose_and_patch`.
- One isolated Prover Agent (`prover_model`) per adjacent proof edge.
- Read-only workspace tools (`VIEW_FILE`, `FIND_FILE`, `SEARCH_DIR`, `LIST_DIR`)
  plus a concurrency-safe custom tool `check_lean_candidate` that validates
  candidate Lean 4 modules with `lake env lean <scratch.lean>` (no `.lake`
  mutation, no canonical `lean/` writes). Canonical file writes and final kernel
  audits remain owned by `agent/orchestrator.py` and `agent/subagent_prover.py`.
"""

from __future__ import annotations

import asyncio
import json
import logging
import subprocess
import tempfile
import time

logger = logging.getLogger("theoremv.agy_sdk")
from contextlib import asynccontextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, AsyncIterator, Callable, List, Optional, Tuple

from google.antigravity import (
    Agent,
    BuiltinTools,
    CapabilitiesConfig,
    LocalAgentConfig,
    UsageMetadata,
)
from google.antigravity.types import BudgetConfig, StopReason

from agent.llm_backend import (
    AgentSession,
    TokenUsage,
    build_diagnose_and_patch_prompt,
    build_propose_ir_prompt,
    build_prove_edge_prompt,
    build_revise_ir_prompt,
    build_subdivide_edge_prompt,
    find_revisable_ir,
    insert_subdivided_ir,
    make_proposed_ir1,
    parse_lean_module_response,
    parse_prover_response,
    parse_rtl_patch_response,
    replace_ir_in_chain,
)
from agent.models import AgentCallTrace, BugConfirmationResult, IRNode, ProofEdge, ProverResponse, VerificationTask
from agent.run_artifacts import RunArtifactStore
from verification.proof_audit import (
    count_theorems,
    lean_env,
    parse_axiom_audit,
    scan_forbidden_tokens,
)

DEFAULT_PLANNER_MODEL = "gemini-4-neon"
DEFAULT_PROVER_MODEL = "gemini-helium"

READONLY_BUILTIN_TOOLS = [
    BuiltinTools.VIEW_FILE,
    BuiltinTools.FIND_FILE,
    BuiltinTools.SEARCH_DIR,
    BuiltinTools.LIST_DIR,
]

_PLANNER_SYSTEM_INSTRUCTIONS = (
    "You are the TheoremV Main Verification Agent. You propose, revise, and "
    "subdivide executable Lean 4 Speculated IRs bridging a compiled RTL DUV and "
    "a golden reference REF, and diagnose confirmed RTL bugs. Use the "
    "`check_lean_candidate` tool to verify that any Lean 4 IR compiles cleanly "
    "before returning your final fenced ```lean``` module."
)

_PROVER_SYSTEM_INSTRUCTIONS = (
    "You are an isolated TheoremV Lean 4 Proving Subagent. Your sole job is to "
    "prove the equivalence theorem `lhs ≡ rhs` inside the requested module namespace "
    "in Lean 4 with zero `sorry`, zero `admit`, and zero custom axioms, ending with "
    "`#print axioms <namespace>.<thm>`. Use `check_lean_candidate` to test your Lean 4 "
    "proof and iterate on any compiler or tactic errors before returning the final "
    "fenced ```lean``` module."
)


@dataclass(frozen=True)
class AGYConfig:
    """Configuration for `AntigravitySDKBackend`."""

    planner_model: str = DEFAULT_PLANNER_MODEL
    prover_model: str = DEFAULT_PROVER_MODEL
    api_key: Optional[str] = None
    vertex: Optional[bool] = None
    project: Optional[str] = None
    location: Optional[str] = None
    edge_timeout_s: float = 120.0
    max_planner_model_calls: int = 24
    max_prover_model_calls: int = 8


def usage_from_metadata(meta: Optional[UsageMetadata]) -> TokenUsage:
    """Convert Antigravity SDK `UsageMetadata` to `TokenUsage`."""
    if meta is None:
        return TokenUsage()
    return TokenUsage(
        input_tokens=int(meta.prompt_token_count or 0),
        output_tokens=int(meta.candidates_token_count or 0),
        thought_tokens=int(meta.thoughts_token_count or 0),
        cached_tokens=int(meta.cached_content_token_count or 0),
    )


def make_check_lean_candidate_tool(
    lean_dir: Path,
    timeout_s: float = 60.0,
) -> Callable[[str], str]:
    """Create a concurrency-safe read-only Lean 4 candidate checker tool.

    Runs `lake env lean <scratch.lean>` against already-built `.olean` files
    without mutating `.lake` build state or any canonical file under `lean_dir`.
    """

    def check_lean_candidate(lean_code: str) -> str:
        """Type-check and axiom-audit a candidate Lean 4 module in isolation.

        Args:
            lean_code: Complete Lean 4 source file contents to check.

        Returns:
            JSON string with `ok`, `forbidden_hits`, `audited_theorems`,
            `disallowed_axioms`, `stdout`, and `stderr`.
        """
        with tempfile.TemporaryDirectory(prefix="theoremv_agy_check_") as tmpdir:
            tmp_root = Path(tmpdir)
            cand_path = tmp_root / "Candidate.lean"
            cand_path.write_text(lean_code, encoding="utf-8")

            forbidden = scan_forbidden_tokens(tmp_root, repo_root=tmp_root)
            if forbidden:
                return json.dumps({
                    "ok": False,
                    "forbidden_hits": forbidden,
                    "audited_theorems": {},
                    "disallowed_axioms": {},
                    "stdout": "",
                    "stderr": "Forbidden tokens detected (sorry/admit/axiom).",
                })

            try:
                proc = subprocess.run(
                    ["lake", "env", "lean", str(cand_path)],
                    cwd=lean_dir,
                    env=lean_env(),
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                )
            except subprocess.TimeoutExpired:
                return json.dumps({
                    "ok": False,
                    "forbidden_hits": [],
                    "audited_theorems": {},
                    "disallowed_axioms": {},
                    "stdout": "",
                    "stderr": f"Lean check timed out after {timeout_s}s.",
                })
            except FileNotFoundError:
                return json.dumps({
                    "ok": False,
                    "forbidden_hits": [],
                    "audited_theorems": {},
                    "disallowed_axioms": {},
                    "stdout": "",
                    "stderr": "Lean `lake` executable not found on PATH.",
                })

            combined = f"{proc.stdout}\n{proc.stderr}"
            audited, disallowed = parse_axiom_audit(combined)
            thm_count = count_theorems(lean_code)
            ok = proc.returncode == 0 and not disallowed and (thm_count == 0 or len(audited) >= 1)
            return json.dumps({
                "ok": ok,
                "returncode": proc.returncode,
                "theorem_count": thm_count,
                "audited_theorems": audited,
                "disallowed_axioms": disallowed,
                "forbidden_hits": [],
                "stdout": proc.stdout.strip()[-4000:],
                "stderr": proc.stderr.strip()[-4000:],
            })

    return check_lean_candidate


def build_local_agent_config(
    *,
    agy_config: AGYConfig,
    model: str,
    system_instructions: str,
    lean_dir: Path,
    max_model_calls: int,
    extra_tools: Optional[List[Callable[..., Any]]] = None,
    save_dir: Optional[str] = None,
) -> LocalAgentConfig:
    """Build a read-only `LocalAgentConfig` scoped to the repository workspace."""
    workspace_root = str(lean_dir.parent.resolve())
    kwargs: dict[str, Any] = {
        "model": model,
        "system_instructions": system_instructions,
        "workspaces": [workspace_root],
        "capabilities": CapabilitiesConfig(
            enable_subagents=False,
            enabled_tools=list(READONLY_BUILTIN_TOOLS),
        ),
        "tools": list(extra_tools or []),
        "budget_config": BudgetConfig(max_model_calls=max_model_calls),
    }
    if save_dir is not None:
        kwargs["save_dir"] = save_dir
    if agy_config.api_key is not None:
        kwargs["api_key"] = agy_config.api_key
    if agy_config.vertex is not None:
        kwargs["vertex"] = agy_config.vertex
    if agy_config.project is not None:
        kwargs["project"] = agy_config.project
    if agy_config.location is not None:
        kwargs["location"] = agy_config.location
    return LocalAgentConfig(**kwargs)


class _AGYSession:
    """Task-scoped Antigravity SDK session (persistent planner + isolated provers)."""

    def __init__(
        self,
        *,
        config: AGYConfig,
        lean_dir: Path,
        planner_agent: Any,
        agent_factory: Callable[[LocalAgentConfig], Any],
        check_tool: Callable[[str], str],
        task_id: str = "",
        artifact_store: Optional[RunArtifactStore] = None,
    ) -> None:
        self._config = config
        self._lean_dir = lean_dir
        self._planner = planner_agent
        self._agent_factory = agent_factory
        self._check_tool = check_tool
        self._task_id = task_id
        self._artifact_store = artifact_store

    def _record_trace(
        self,
        *,
        role: str,
        action: str,
        model: str,
        elapsed_s: float,
        status: str,
        usage: TokenUsage,
        attempt: int = 1,
        raw_response: str = "",
        extracted_code: str = "",
        error: Optional[str] = None,
    ) -> None:
        if self._artifact_store is None:
            return
        self._artifact_store.record_trace(
            AgentCallTrace(
                timestamp=datetime.now(timezone.utc).isoformat(),
                task_id=self._task_id,
                role=role,
                action=action,
                model=model,
                conversation_id=None,
                attempt=attempt,
                elapsed_s=round(elapsed_s, 3),
                status=status,
                input_tokens=usage.input_tokens,
                output_tokens=usage.output_tokens,
                thought_tokens=usage.thought_tokens,
                cached_tokens=usage.cached_tokens,
                raw_response=raw_response,
                extracted_code=extracted_code,
                error=error,
            )
        )

    async def _chat(
        self,
        agent: Any,
        prompt: str,
        timeout_s: Optional[float] = None,
        *,
        allow_empty: bool = False,
        label: str = "chat",
    ) -> Tuple[str, TokenUsage]:
        response: Any = None
        t0 = time.perf_counter()
        logger.info("[%s] SDK chat start (timeout=%ss)", label, timeout_s)

        async def _cancel_inflight() -> None:
            if response is not None and hasattr(response, "cancel"):
                try:
                    await asyncio.wait_for(response.cancel(), timeout=5.0)
                except Exception:  # noqa: BLE001
                    pass
            # In google-antigravity, cancelling response.text() sets response._is_done=True
            # before response.cancel() runs, making response.cancel() a no-op; cancel the
            # underlying Conversation directly if the connection is still busy.
            conv = getattr(agent, "conversation", None)
            if conv is not None and hasattr(conv, "cancel") and not getattr(conv, "is_idle", True):
                try:
                    await asyncio.wait_for(conv.cancel(), timeout=5.0)
                except Exception:  # noqa: BLE001
                    pass

        try:
            async with asyncio.timeout(timeout_s):
                response = await agent.chat(prompt)
                text = await response.text()
        except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError):
            logger.warning("[%s] SDK chat timed out/cancelled after %.1fs", label, time.perf_counter() - t0)
            await _cancel_inflight()
            raise

        usage = usage_from_metadata(getattr(response, "usage_metadata", None))
        logger.info(
            "[%s] SDK chat done in %.1fs (tokens=%din/%sout/%sthink/%scache)",
            label,
            time.perf_counter() - t0,
            usage.input_tokens,
            usage.output_tokens,
            usage.thought_tokens,
            usage.cached_tokens,
        )
        stop_reason = getattr(response, "stop_reason", None)
        abnormal_stop = stop_reason is not None and stop_reason != StopReason.UNSPECIFIED
        if abnormal_stop:
            raise RuntimeError(
                f"Antigravity agent stopped with {stop_reason.value}."
            )
        if not text.strip():
            if allow_empty:
                return "", usage
            raise RuntimeError("Antigravity agent returned an empty response.")
        return text, usage

    async def _chat_or_trace_error(
        self,
        agent: Any,
        prompt: str,
        *,
        role: str,
        action: str,
        model: str,
        attempt: int = 1,
        allow_empty: bool = False,
    ) -> Tuple[str, TokenUsage, float]:
        t0 = time.perf_counter()
        try:
            raw, usage = await self._chat(
                agent,
                prompt,
                timeout_s=self._config.edge_timeout_s,
                allow_empty=allow_empty,
                label=action,
            )
            return raw, usage, time.perf_counter() - t0
        except BaseException as exc:
            self._record_trace(
                role=role,
                action=action,
                model=model,
                attempt=attempt,
                elapsed_s=time.perf_counter() - t0,
                status="error",
                usage=TokenUsage(),
                error=f"{type(exc).__name__}: {exc}",
            )
            raise

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        prompt = build_propose_ir_prompt(task, duv_node, ref_node, mention_check_tool=True)
        action = f"propose_ir({task.top})"
        raw, usage, elapsed_s = await self._chat_or_trace_error(
            self._planner, prompt, role="planner", action=action, model=self._config.planner_model
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = "Antigravity SDK planner returned no valid Lean module for IR1."
            self._record_trace(
                role="planner",
                action=action,
                model=self._config.planner_model,
                elapsed_s=elapsed_s,
                status="error",
                usage=usage,
                raw_response=raw,
                error=err,
            )
            raise RuntimeError(err)
        self._record_trace(
            role="planner",
            action=action,
            model=self._config.planner_model,
            elapsed_s=elapsed_s,
            status="ok",
            usage=usage,
            raw_response=raw,
            extracted_code=code,
        )
        return [make_proposed_ir1(task, code, "AGY SDK-proposed Speculated IR")], usage

    async def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        target = find_revisable_ir(chain, failed_edge)
        if target is None:
            return chain, TokenUsage()
        proofs_dir_hint = (
            f"{'lean-phase3' if task.lean_lib_name == 'TheoremVPhase3' else 'lean'}/{task.lean_lib_name}/Proofs/"
        )
        prompt = build_revise_ir_prompt(
            target,
            feedback,
            mention_check_tool=True,
            proofs_dir_hint=proofs_dir_hint,
        )
        action = f"revise_ir({target.node_id})"
        raw, usage, elapsed_s = await self._chat_or_trace_error(
            self._planner, prompt, role="planner", action=action, model=self._config.planner_model
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = f"Antigravity SDK planner returned no valid Lean module revising {target.node_id}."
            self._record_trace(
                role="planner",
                action=action,
                model=self._config.planner_model,
                elapsed_s=elapsed_s,
                status="error",
                usage=usage,
                raw_response=raw,
                error=err,
            )
            raise RuntimeError(err)
        self._record_trace(
            role="planner",
            action=action,
            model=self._config.planner_model,
            elapsed_s=elapsed_s,
            status="ok",
            usage=usage,
            raw_response=raw,
            extracted_code=code,
        )
        return replace_ir_in_chain(chain, target, code), usage

    async def subdivide_edge(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        timed_out_edge: ProofEdge,
        timeout_report: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        lhs = next(n for n in chain if n.node_id == timed_out_edge.lhs_id)
        rhs = next(n for n in chain if n.node_id == timed_out_edge.rhs_id)
        new_id = f"IR_sub_{len(chain)}"
        prompt = build_subdivide_edge_prompt(task, lhs, rhs, new_id, timeout_report, mention_check_tool=True)
        action = f"subdivide({timed_out_edge.edge_key}->{new_id})"
        raw, usage, elapsed_s = await self._chat_or_trace_error(
            self._planner, prompt, role="planner", action=action, model=self._config.planner_model
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = f"Antigravity SDK planner returned no valid Lean module for {new_id}."
            self._record_trace(
                role="planner",
                action=action,
                model=self._config.planner_model,
                elapsed_s=elapsed_s,
                status="error",
                usage=usage,
                raw_response=raw,
                error=err,
            )
            raise RuntimeError(err)
        self._record_trace(
            role="planner",
            action=action,
            model=self._config.planner_model,
            elapsed_s=elapsed_s,
            status="ok",
            usage=usage,
            raw_response=raw,
            extracted_code=code,
        )
        return insert_subdivided_ir(task, chain, lhs, rhs, new_id, code), usage

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
        *,
        feedback: Optional[str] = None,
        conversation_id: Optional[str] = None,
        attempt: int = 1,
    ) -> Tuple[ProverResponse, TokenUsage]:
        operand_ports = task.protocol.operand_ports
        operand_names = [p.name for p in operand_ports]
        proofs_dir_hint = (
            f"{'lean-phase3' if task.lean_lib_name == 'TheoremVPhase3' else 'lean'}/{task.lean_lib_name}/Proofs/"
        )
        prompt = build_prove_edge_prompt(
            lhs,
            rhs,
            edge,
            mention_check_tool=True,
            operand_names=operand_names,
            feedback=feedback,
            precondition_lean=task.protocol.precondition_lean,
            ref_input_type=f"{task.ref_spec.lean_namespace}.Input",
            proofs_dir_hint=proofs_dir_hint,
        )
        action = f"prove({edge.edge_key})"
        with tempfile.TemporaryDirectory(prefix="theoremv_agy_prover_") as save_dir:
            prover_cfg = build_local_agent_config(
                agy_config=self._config,
                model=self._config.prover_model,
                system_instructions=_PROVER_SYSTEM_INSTRUCTIONS,
                lean_dir=self._lean_dir,
                max_model_calls=self._config.max_prover_model_calls,
                extra_tools=[self._check_tool],
                save_dir=save_dir,
            )
            async with self._agent_factory(prover_cfg) as prover:
                raw, usage, elapsed_s = await self._chat_or_trace_error(
                    prover,
                    prompt,
                    role="prover",
                    action=action,
                    model=self._config.prover_model,
                    attempt=attempt,
                )
        resp = parse_prover_response(raw, operand_ports)
        self._record_trace(
            role="prover",
            action=action,
            model=self._config.prover_model,
            attempt=attempt,
            elapsed_s=elapsed_s,
            status="error" if resp.status == "error" else "ok",
            usage=usage,
            raw_response=raw,
            extracted_code=resp.lean_code,
            error=resp.summary if resp.status == "error" else None,
        )
        return resp, usage

    async def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        prompt = build_diagnose_and_patch_prompt(task, bug, rtl_source)
        action = f"diagnose_and_patch({task.top})"
        raw, usage, elapsed_s = await self._chat_or_trace_error(
            self._planner,
            prompt,
            role="planner",
            action=action,
            model=self._config.planner_model,
            allow_empty=True,
        )
        patched = parse_rtl_patch_response(raw)
        self._record_trace(
            role="planner",
            action=action,
            model=self._config.planner_model,
            elapsed_s=elapsed_s,
            status="ok" if patched.strip() else "error",
            usage=usage,
            raw_response=raw,
            extracted_code=patched,
            error=None if patched.strip() else "Antigravity SDK planner returned no valid RTL patch.",
        )
        if not patched.strip():
            return None, usage
        return (task.rtl_files[0], patched, f"AGY SDK ({self._config.planner_model}) repair for {bug.trigger_inputs}"), usage


class AntigravitySDKBackend:
    """Live agentic backend powered by the Google Antigravity Python SDK (`google-antigravity`)."""

    def __init__(
        self,
        config: Optional[AGYConfig] = None,
        *,
        agent_factory: Callable[[LocalAgentConfig], Any] = Agent,
        artifact_store: Optional[RunArtifactStore] = None,
    ) -> None:
        self.config = config or AGYConfig()
        self._agent_factory = agent_factory
        self._artifact_store = artifact_store

    @asynccontextmanager
    async def open_session(
        self,
        task: VerificationTask,
        lean_dir: Path,
    ) -> AsyncIterator[AgentSession]:
        check_tool = make_check_lean_candidate_tool(
            lean_dir=lean_dir,
            timeout_s=min(60.0, self.config.edge_timeout_s),
        )
        with tempfile.TemporaryDirectory(prefix="theoremv_agy_planner_") as save_dir:
            planner_cfg = build_local_agent_config(
                agy_config=self.config,
                model=self.config.planner_model,
                system_instructions=_PLANNER_SYSTEM_INSTRUCTIONS,
                lean_dir=lean_dir,
                max_model_calls=self.config.max_planner_model_calls,
                extra_tools=[check_tool],
                save_dir=save_dir,
            )
            async with self._agent_factory(planner_cfg) as planner_agent:
                yield _AGYSession(
                    config=self.config,
                    lean_dir=lean_dir,
                    planner_agent=planner_agent,
                    agent_factory=self._agent_factory,
                    check_tool=check_tool,
                    task_id=task.task_id,
                    artifact_store=self._artifact_store,
                )
