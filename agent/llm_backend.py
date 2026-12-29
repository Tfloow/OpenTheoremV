"""Pluggable LLM / Agent backend protocol and deterministic scripted backend (Phase 2).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- `paper.pdf` runs Claude Code `v2.1.319` with `DeepSeek-V4.1-Flash-1017` (and
  commercial LLMs for RIDECORE). For ToS compliance, this repository targets
  the Google Antigravity Python SDK (`google-antigravity`) via
  `agent/agy_backend.py` (`AntigravitySDKBackend`), alongside the deterministic
  `ScriptedBackend` here for offline tests and reproducible CI.
"""

from __future__ import annotations

import re
from contextlib import AbstractAsyncContextManager, asynccontextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import AsyncIterator, Callable, List, Optional, Protocol, Tuple

from agent.models import BugConfirmationResult, IRNode, ProofEdge, VerificationTask


@dataclass(frozen=True)
class TokenUsage:
    """Token accounting for one agentic invocation (aligned with AGY `UsageMetadata`)."""

    input_tokens: int = 0
    output_tokens: int = 0
    thought_tokens: int = 0
    cached_tokens: int = 0

    @property
    def total(self) -> int:
        return self.input_tokens + self.output_tokens + self.thought_tokens

    def __add__(self, other: "TokenUsage") -> "TokenUsage":
        return TokenUsage(
            input_tokens=self.input_tokens + other.input_tokens,
            output_tokens=self.output_tokens + other.output_tokens,
            thought_tokens=self.thought_tokens + other.thought_tokens,
            cached_tokens=self.cached_tokens + other.cached_tokens,
        )


def extract_code_block(text: str, lang: str = "lean") -> str:
    """Extract the first fenced code block (preferring `lang`), falling back to raw text."""
    if lang:
        m = re.search(rf"```{re.escape(lang)}[ \t]*\r?\n(.*?)```", text, re.DOTALL | re.IGNORECASE)
        if m:
            return m.group(1).strip() + "\n"
    m = re.search(r"```[a-zA-Z0-9_+-]*[ \t]*\r?\n(.*?)```", text, re.DOTALL)
    if m:
        return m.group(1).strip() + "\n"
    if "```" in text:
        body = text.split("```", 1)[1]
        return body.split("```", 1)[0].strip() + "\n"
    return text.strip() + "\n"


class AgentSession(Protocol):
    """Task-scoped agent session: persistent Main Agent + isolated parallel edge provers."""

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Propose intermediate Speculated IR nodes between `duv_node` and `ref_node`."""
        ...

    async def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Revise a flawed Speculated IR after differential filtering or proof counterexample."""
        ...

    async def subdivide_edge(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        timed_out_edge: ProofEdge,
        timeout_report: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Insert a finer-grained Speculated IR to split a timed-out proof edge."""
        ...

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        """Synthesize a complete Lean 4 proof module for `lhs ≡ rhs` in an isolated prover."""
        ...

    async def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        """Generate a targeted RTL patch `(target_file, patched_text, summary)` for a confirmed bug."""
        ...


class AgentBackend(Protocol):
    """Factory that opens a task-scoped `AgentSession` for a verification run."""

    def open_session(
        self,
        task: VerificationTask,
        lean_dir: Path,
    ) -> AbstractAsyncContextManager[AgentSession]:
        """Open a task-scoped session bound to `task` and `lean_dir`."""
        ...


class _ScriptedSession:
    """Async session adapter wrapping synchronous callbacks for `ScriptedBackend`."""

    def __init__(self, backend: "ScriptedBackend") -> None:
        self._b = backend

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        return self._b._propose_fn(task, duv_node, ref_node), TokenUsage()

    async def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        if self._b._revise_fn is None:
            raise RuntimeError(f"No revise_fn configured for edge {failed_edge.edge_key}: {feedback}")
        return self._b._revise_fn(task, chain, failed_edge, feedback), TokenUsage()

    async def subdivide_edge(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        timed_out_edge: ProofEdge,
        timeout_report: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        if self._b._subdivide_fn is None:
            raise RuntimeError(f"No subdivide_fn configured for edge {timed_out_edge.edge_key}: {timeout_report}")
        return self._b._subdivide_fn(task, chain, timed_out_edge, timeout_report), TokenUsage()

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        return self._b._prove_fn(task, lhs, rhs, edge), TokenUsage()

    async def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        if self._b._patch_fn is None:
            return None, TokenUsage()
        return self._b._patch_fn(task, bug, rtl_source), TokenUsage()


class ScriptedBackend:
    """Deterministic backend for offline unit tests, CI, and reproducible Phase 2 benchmarks.

    Exercises the exact same Lean compilation, differential filter, parallel
    subagent proving, transitivity composition, cocotb bug confirmation, RTL
    patching, incremental recompile, and Lean kernel audit as a live AGY run.
    """

    def __init__(
        self,
        *,
        propose_fn: Callable[[VerificationTask, IRNode, IRNode], List[IRNode]],
        prove_fn: Callable[[VerificationTask, IRNode, IRNode, ProofEdge], str],
        revise_fn: Optional[Callable[[VerificationTask, List[IRNode], ProofEdge, str], List[IRNode]]] = None,
        subdivide_fn: Optional[Callable[[VerificationTask, List[IRNode], ProofEdge, str], List[IRNode]]] = None,
        patch_fn: Optional[
            Callable[[VerificationTask, BugConfirmationResult, str], Optional[Tuple[Path, str, str]]]
        ] = None,
    ) -> None:
        self._propose_fn = propose_fn
        self._prove_fn = prove_fn
        self._revise_fn = revise_fn
        self._subdivide_fn = subdivide_fn
        self._patch_fn = patch_fn

    @asynccontextmanager
    async def open_session(
        self,
        task: VerificationTask,
        lean_dir: Path,
    ) -> AsyncIterator[AgentSession]:
        yield _ScriptedSession(self)
