"""Pluggable LLM / Agent backend interface for TheoremV Phase 2 (M2.2 & M2.3).

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- `paper.pdf` runs Claude Code `v2.1.319` with `DeepSeek-V4.1-Flash-1017` (and
  commercial LLMs for RIDECORE). For ToS compliance, this repository targets
  Gemini via Antigravity (AGY) through `GeminiAGYBackend`, alongside a
  deterministic `ScriptedBackend` for offline tests and reproducible CI.
"""

from __future__ import annotations

import json
import os
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Protocol, Tuple

from agent.models import BugConfirmationResult, IRNode, ProofEdge, VerificationTask


@dataclass(frozen=True)
class TokenUsage:
    """Input and output token accounting for one agentic LLM invocation."""

    input_tokens: int = 0
    output_tokens: int = 0

    @property
    def total(self) -> int:
        return self.input_tokens + self.output_tokens


class AgentBackend(Protocol):
    """Protocol implemented by both live Gemini/AGY and deterministic scripted backends."""

    def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Propose intermediate Speculated IR nodes between `duv_node` and `ref_node`."""
        ...

    def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Revise a flawed Speculated IR after differential filtering or proof counterexample."""
        ...

    def subdivide_edge(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        timed_out_edge: ProofEdge,
        timeout_report: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        """Insert a finer-grained Speculated IR to split a timed-out proof edge."""
        ...

    def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        """Synthesize a complete Lean 4 proof module for `lhs ≡ rhs`."""
        ...

    def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        """Generate a targeted RTL patch `(target_file, patched_text, summary)` for a confirmed bug."""
        ...


class ScriptedBackend:
    """Deterministic backend for offline unit tests, CI, and reproducible Phase 2 benchmarks.

    Exercises the exact same Lean compilation, differential filter, parallel
    subagent proving, transitivity composition, cocotb bug confirmation, RTL
    patching, incremental recompile, and Lean kernel audit as a live LLM run.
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

    def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        return self._propose_fn(task, duv_node, ref_node), TokenUsage(0, 0)

    def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        if self._revise_fn is None:
            raise RuntimeError(f"No revise_fn configured for edge {failed_edge.edge_key}: {feedback}")
        return self._revise_fn(task, chain, failed_edge, feedback), TokenUsage(0, 0)

    def subdivide_edge(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        timed_out_edge: ProofEdge,
        timeout_report: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        if self._subdivide_fn is None:
            raise RuntimeError(f"No subdivide_fn configured for edge {timed_out_edge.edge_key}: {timeout_report}")
        return self._subdivide_fn(task, chain, timed_out_edge, timeout_report), TokenUsage(0, 0)

    def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        return self._prove_fn(task, lhs, rhs, edge), TokenUsage(0, 0)

    def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        if self._patch_fn is None:
            return None, TokenUsage(0, 0)
        return self._patch_fn(task, bug, rtl_source), TokenUsage(0, 0)


class GeminiAGYBackend:
    """Live Gemini backend targeting Google Gemini API / Antigravity (AGY).

    Requires `GEMINI_API_KEY` in the environment. Uses the REST `generateContent`
    endpoint with standard library `urllib` so no extra SDK dependency is needed.
    """

    def __init__(
        self,
        model: str = "gemini-2.5-pro",
        api_key: Optional[str] = None,
        timeout_s: float = 120.0,
    ) -> None:
        self.model = model
        self.api_key = api_key or os.environ.get("GEMINI_API_KEY", "")
        self.timeout_s = timeout_s
        if not self.api_key:
            raise RuntimeError(
                "GeminiAGYBackend requires GEMINI_API_KEY to be set in the environment."
            )

    def _call_gemini(self, prompt: str) -> Tuple[str, TokenUsage]:
        url = (
            f"https://generativelanguage.googleapis.com/v1beta/models/"
            f"{self.model}:generateContent?key={self.api_key}"
        )
        payload = json.dumps({
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"temperature": 0.2},
        }).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
            body = json.loads(resp.read().decode("utf-8"))
        text = body["candidates"][0]["content"]["parts"][0]["text"]
        usage = body.get("usageMetadata", {})
        return text, TokenUsage(
            input_tokens=int(usage.get("promptTokenCount", 0)),
            output_tokens=int(usage.get("candidatesTokenCount", 0)),
        )

    @staticmethod
    def _extract_code_block(text: str, lang: str = "lean") -> str:
        import re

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

    def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        prompt = (
            f"Propose a single executable Lean 4 Speculated IR bridging DUV ({duv_node.qualified_fn}) "
            f"and REF ({ref_node.qualified_fn}) for module `{task.top}`.\n"
            f"Return a Lean 4 module in namespace `{task.proof_namespace}.IR1` defining `eval`.\n"
            f"DUV wrapper:\n```lean\n{duv_node.lean_code}\n```\n"
            f"REF:\n```lean\n{ref_node.lean_code}\n```\n"
        )
        raw, usage = self._call_gemini(prompt)
        code = self._extract_code_block(raw, "lean")
        ir1 = IRNode(
            node_id="IR1",
            kind="temporal_ir",
            lean_module=f"{task.proof_namespace}.IR1",
            lean_namespace=f"{task.proof_namespace}.IR1",
            entry_fn="eval",
            lean_code=code,
            description="LLM-proposed Speculated IR",
        )
        return [ir1], usage

    def revise_ir(
        self,
        task: VerificationTask,
        chain: List[IRNode],
        failed_edge: ProofEdge,
        feedback: str,
    ) -> Tuple[List[IRNode], TokenUsage]:
        target = next((n for n in chain if n.node_id in (failed_edge.lhs_id, failed_edge.rhs_id) and n.kind not in ("duv", "ref")), None)
        if target is None:
            return chain, TokenUsage(0, 0)
        prompt = (
            f"Revise Speculated IR `{target.node_id}` (`{target.lean_module}`) to fix this mismatch:\n"
            f"{feedback}\n\nCurrent IR:\n```lean\n{target.lean_code}\n```\n"
        )
        raw, usage = self._call_gemini(prompt)
        code = self._extract_code_block(raw, "lean")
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

    def subdivide_edge(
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
            f"`{task.proof_namespace}.{new_id}` defining `eval`.\n"
        )
        raw, usage = self._call_gemini(prompt)
        code = self._extract_code_block(raw, "lean")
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

    def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        prompt = (
            f"Write a complete Lean 4 proof module `{edge.lean_module}` proving theorem "
            f"`{edge.theorem_name} : ∀ inp, {lhs.qualified_fn} inp = {rhs.qualified_fn} inp` "
            f"with zero sorry/admit/custom axioms and ending with `#print axioms {edge.theorem_name}`.\n"
            f"LHS ({lhs.lean_module}):\n```lean\n{lhs.lean_code}\n```\n"
            f"RHS ({rhs.lean_module}):\n```lean\n{rhs.lean_code}\n```\n"
        )
        raw, usage = self._call_gemini(prompt)
        return self._extract_code_block(raw, "lean"), usage

    def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        prompt = (
            f"Confirmed RTL bug in `{task.top}`:\n"
            f"Inputs: {bug.trigger_inputs}\nRTL: {bug.rtl_outputs}\nREF: {bug.ref_outputs}\n"
            f"Return the complete repaired RTL source.\n```\n{rtl_source}\n```\n"
        )
        raw, usage = self._call_gemini(prompt)
        patched = self._extract_code_block(raw, "")
        return (task.rtl_files[0], patched, f"Gemini repair for {bug.trigger_inputs}"), usage
