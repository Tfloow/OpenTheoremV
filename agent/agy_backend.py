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
import subprocess
import tempfile
from contextlib import asynccontextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, AsyncIterator, Callable, List, Optional, Tuple

from google.antigravity import (
    Agent,
    BuiltinTools,
    CapabilitiesConfig,
    LocalAgentConfig,
    UsageMetadata,
)
from google.antigravity.types import BudgetConfig

from agent.llm_backend import AgentSession, TokenUsage, extract_code_block
from agent.models import BugConfirmationResult, IRNode, ProofEdge, VerificationTask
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
    "prove the equivalence theorem `lhs ≡ rhs` in Lean 4 with zero `sorry`, "
    "zero `admit`, and zero custom axioms, ending with `#print axioms <thm>`. "
    "Use `check_lean_candidate` to test your Lean 4 proof and iterate on any "
    "compiler or tactic errors before returning the final fenced ```lean``` module."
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
                    "audited_theorems": [],
                    "disallowed_axioms": [],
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
                    "audited_theorems": [],
                    "disallowed_axioms": [],
                    "stdout": "",
                    "stderr": f"Lean check timed out after {timeout_s}s.",
                })

            combined = f"{proc.stdout}\n{proc.stderr}"
            audited, disallowed = parse_axiom_audit(combined)
            thm_count = count_theorems(lean_code)
            ok = proc.returncode == 0 and not disallowed and (thm_count == 0 or len(audited) >= thm_count)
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
    ) -> None:
        self._config = config
        self._lean_dir = lean_dir
        self._planner = planner_agent
        self._agent_factory = agent_factory
        self._check_tool = check_tool

    async def _chat(self, agent: Any, prompt: str, timeout_s: Optional[float] = None) -> Tuple[str, TokenUsage]:
        async def _run() -> Tuple[str, TokenUsage]:
            response = await agent.chat(prompt)
            text = await response.text()
            return text, usage_from_metadata(response.usage_metadata)

        if timeout_s is not None:
            return await asyncio.wait_for(_run(), timeout=timeout_s)
        return await _run()

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        prompt = (
            f"Propose a single executable Lean 4 Speculated IR bridging DUV ({duv_node.qualified_fn}) "
            f"and REF ({ref_node.qualified_fn}) for module `{task.top}`.\n"
            f"Return a Lean 4 module in namespace `{task.proof_namespace}.IR1` defining `eval`.\n"
            f"Validate the Lean module with `check_lean_candidate` before answering.\n"
            f"DUV wrapper:\n```lean\n{duv_node.lean_code}\n```\n"
            f"REF:\n```lean\n{ref_node.lean_code}\n```\n"
        )
        raw, usage = await self._chat(self._planner, prompt, timeout_s=self._config.edge_timeout_s)
        code = extract_code_block(raw, "lean")
        ir1 = IRNode(
            node_id="IR1",
            kind="temporal_ir",
            lean_module=f"{task.proof_namespace}.IR1",
            lean_namespace=f"{task.proof_namespace}.IR1",
            entry_fn="eval",
            lean_code=code,
            description="AGY-proposed Speculated IR",
        )
        return [ir1], usage

    async def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        target = next(
            (n for n in chain if n.node_id in (failed_edge.lhs_id, failed_edge.rhs_id) and n.kind not in ("duv", "ref")),
            None,
        )
        if target is None:
            return chain, TokenUsage()
        prompt = (
            f"Revise Speculated IR `{target.node_id}` (`{target.lean_module}`) to fix this mismatch:\n"
            f"{feedback}\n\n"
            f"Validate the revised Lean module with `check_lean_candidate` before answering.\n"
            f"Current IR:\n```lean\n{target.lean_code}\n```\n"
        )
        raw, usage = await self._chat(self._planner, prompt, timeout_s=self._config.edge_timeout_s)
        code = extract_code_block(raw, "lean")
        new_chain = list(chain)
        idx = new_chain.index(target)
        new_chain[idx] = IRNode(
            node_id=target.node_id,
            kind=target.kind,
            lean_module=target.lean_module,
            lean_namespace=target.lean_namespace,
            entry_fn=target.entry_fn,
            lean_code=code,
            version=target.version + 1,
            description=target.description,
        )
        return new_chain, usage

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
        prompt = (
            f"Proof edge `{lhs.node_id} ≡ {rhs.node_id}` timed out ({timeout_report}).\n"
            f"Propose a finer-grained intermediate Lean 4 Speculated IR in namespace "
            f"`{task.proof_namespace}.{new_id}` defining `eval`, validated with `check_lean_candidate`.\n"
        )
        raw, usage = await self._chat(self._planner, prompt, timeout_s=self._config.edge_timeout_s)
        code = extract_code_block(raw, "lean")
        mid = IRNode(
            node_id=new_id,
            kind="spec_ir",
            lean_module=f"{task.proof_namespace}.{new_id}",
            lean_namespace=f"{task.proof_namespace}.{new_id}",
            entry_fn="eval",
            lean_code=code,
            description=f"Subdivision between {lhs.node_id} and {rhs.node_id}",
        )
        new_chain = list(chain)
        insert_pos = new_chain.index(rhs)
        new_chain.insert(insert_pos, mid)
        return new_chain, usage

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        prover_cfg = build_local_agent_config(
            agy_config=self._config,
            model=self._config.prover_model,
            system_instructions=_PROVER_SYSTEM_INSTRUCTIONS,
            lean_dir=self._lean_dir,
            max_model_calls=self._config.max_prover_model_calls,
            extra_tools=[self._check_tool],
        )
        prompt = (
            f"Write a complete Lean 4 proof module `{edge.lean_module}` proving theorem "
            f"`{edge.theorem_name} : ∀ inp, {lhs.qualified_fn} inp = {rhs.qualified_fn} inp` "
            f"with zero sorry/admit/custom axioms and ending with `#print axioms {edge.theorem_name}`.\n"
            f"Use `check_lean_candidate` to confirm it passes before returning the final ```lean``` block.\n"
            f"LHS ({lhs.lean_module}):\n```lean\n{lhs.lean_code}\n```\n"
            f"RHS ({rhs.lean_module}):\n```lean\n{rhs.lean_code}\n```\n"
        )
        async with self._agent_factory(prover_cfg) as prover:
            raw, usage = await self._chat(prover, prompt, timeout_s=self._config.edge_timeout_s)
        return extract_code_block(raw, "lean"), usage

    async def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        prompt = (
            f"Confirmed RTL bug in `{task.top}`:\n"
            f"Inputs: {bug.trigger_inputs}\nRTL: {bug.rtl_outputs}\nREF: {bug.ref_outputs}\n"
            f"Return the complete repaired RTL source inside a single fenced code block.\n"
            f"```\n{rtl_source}\n```\n"
        )
        raw, usage = await self._chat(self._planner, prompt, timeout_s=self._config.edge_timeout_s)
        patched = extract_code_block(raw, "")
        return (task.rtl_files[0], patched, f"AGY ({self._config.planner_model}) repair for {bug.trigger_inputs}"), usage


class AntigravitySDKBackend:
    """Live agentic backend powered by the Google Antigravity Python SDK (`google-antigravity`)."""

    def __init__(
        self,
        config: Optional[AGYConfig] = None,
        *,
        agent_factory: Callable[[LocalAgentConfig], Any] = Agent,
    ) -> None:
        self.config = config or AGYConfig()
        self._agent_factory = agent_factory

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
        planner_cfg = build_local_agent_config(
            agy_config=self.config,
            model=self.config.planner_model,
            system_instructions=_PLANNER_SYSTEM_INSTRUCTIONS,
            lean_dir=lean_dir,
            max_model_calls=self.config.max_planner_model_calls,
            extra_tools=[check_tool],
        )
        async with self._agent_factory(planner_cfg) as planner_agent:
            yield _AGYSession(
                config=self.config,
                lean_dir=lean_dir,
                planner_agent=planner_agent,
                agent_factory=self._agent_factory,
                check_tool=check_tool,
            )
