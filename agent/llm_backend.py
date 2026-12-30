"""Pluggable LLM / Agent backend protocol, shared prompts, ScriptedBackend, and FallbackAgentBackend.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- `paper.pdf` runs Claude Code `v2.1.319` with `DeepSeek-V4.1-Flash-1017` (and
  commercial LLMs for RIDECORE). For ToS compliance, this repository provides
  two separate Antigravity backends:
  1. `AntigravitySDKBackend` (`agent/agy_backend.py`) using `google-antigravity`.
  2. `AntigravityCLIBackend` (`agent/agy_cli_backend.py`) using the `agy` CLI
     headless print mode (`agy -p --output-format json`), also usable as an
     automatic fallback via `FallbackAgentBackend` when SDK credentials are
     unavailable but the user is signed into `agy`.
  Alongside `ScriptedBackend` here for offline tests and reproducible CI.
"""

from __future__ import annotations

import asyncio
import json
import logging
import re
from contextlib import AbstractAsyncContextManager, asynccontextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, AsyncIterator, Callable, Dict, List, Optional, Protocol, Sequence, Tuple, Union

from agent.models import BugConfirmationResult, IRNode, ProofEdge, ProverResponse, VerificationTask

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class TokenUsage:
    """Token accounting for one agentic invocation (aligned with AGY SDK & CLI)."""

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


def extract_code_block(text: str, lang: str = "lean", *, strict_lang: bool = False) -> str:
    """Extract the final fenced code block (preferring `lang`), falling back to raw text.

    Using the last matching block ensures multi-step agent turns (which may draft
    broken code, run `check_lean_candidate`, and then emit a fixed block) return
    the final verified code instead of an earlier draft. When `strict_lang=True`
    and `lang` is set, only fences matching `lang` are accepted (preventing
    non-Lean snippets such as `#print axioms`, Verilog, or prose from overwriting
    `.lean` files). Returns `""` when nothing matches.
    """
    if not text or not text.strip():
        return ""
    if lang:
        lang_pat = f"(?:{re.escape(lang)}|lean4)" if lang.lower() == "lean" else re.escape(lang)
        matches = re.findall(rf"```{lang_pat}[ \t]*\r?\n(.*?)```", text, re.DOTALL | re.IGNORECASE)
        if matches:
            body = matches[-1].strip()
            return body + "\n" if body else ""
        if strict_lang:
            unclosed_lang = re.findall(
                rf"^```{lang_pat}[ \t]*\r?\n(.*)$", text, re.MULTILINE | re.DOTALL | re.IGNORECASE
            )
            if unclosed_lang:
                body = unclosed_lang[-1].strip()
                return body + "\n" if body else ""
            return ""
    matches = re.findall(r"```[a-zA-Z0-9_+-]*[ \t]*\r?\n(.*?)```", text, re.DOTALL)
    if matches:
        body = matches[-1].strip()
        return body + "\n" if body else ""
    # Unclosed line-leading fence: strip the language info string and return body.
    unclosed = re.findall(r"^```[a-zA-Z0-9_+-]*[ \t]*\r?\n(.*)$", text, re.MULTILINE | re.DOTALL)
    if unclosed:
        body = unclosed[-1].strip()
        return body + "\n" if body else ""
    return text.strip() + "\n"


# ---------------------------------------------------------------------------
# Structured JSON schemas & response parsers (shared across SDK & CLI)
# ---------------------------------------------------------------------------

LEAN_MODULE_JSON_SCHEMA: Dict[str, Any] = {
    "type": "object",
    "additionalProperties": False,
    "properties": {
        "lean_code": {"type": "string"},
        "summary": {"type": "string"},
    },
    "required": ["lean_code", "summary"],
}

RTL_PATCH_JSON_SCHEMA: Dict[str, Any] = {
    "type": "object",
    "additionalProperties": False,
    "properties": {
        "rtl_code": {"type": "string"},
        "summary": {"type": "string"},
    },
    "required": ["rtl_code", "summary"],
}


def build_prover_json_schema(operand_names: Sequence[str]) -> Dict[str, Any]:
    """JSON schema enforcing structured prover output (`proof` | `counterexample` | `error`)."""
    cex_props = {name: {"type": "integer"} for name in operand_names}
    cex_obj: Dict[str, Any] = {
        "type": "object",
        "properties": cex_props,
        "required": list(operand_names),
        "additionalProperties": False,
    }
    return {
        "type": "object",
        "additionalProperties": False,
        "properties": {
            "status": {"type": "string", "enum": ["proof", "counterexample", "error"]},
            "lean_code": {"type": "string"},
            "counterexample": {"anyOf": [{"type": "null"}, cex_obj]},
            "summary": {"type": "string"},
        },
        "required": ["status", "lean_code", "counterexample", "summary"],
    }


_BARE_LEAN_START_RE = re.compile(
    r"^\s*(?:/-|--|import\s+|namespace\s+|section\s+|set_option\s+|open\s+|def\s+|theorem\s+|lemma\s+|private\s+|@\[)",
)


def _looks_like_bare_lean(text: str) -> bool:
    return bool(_BARE_LEAN_START_RE.match(text))


def _try_parse_json_object(raw: str) -> Optional[Dict[str, Any]]:
    stripped = raw.strip()
    if not stripped:
        return None
    for candidate in (stripped, extract_code_block(stripped, "json", strict_lang=True).strip()):
        if not candidate or not candidate.startswith("{"):
            continue
        try:
            obj = json.loads(candidate)
            if isinstance(obj, dict):
                return obj
        except json.JSONDecodeError:
            continue
    return None


def _unwrap_lean_field(code: str) -> str:
    stripped = code.strip()
    if not stripped:
        return ""
    if "```" in stripped:
        fenced = extract_code_block(stripped, "lean", strict_lang=True)
        if fenced:
            return fenced
    return stripped + "\n"


def parse_prover_response(
    raw: str,
    operand_names: Sequence[str],
    *,
    conversation_id: Optional[str] = None,
) -> ProverResponse:
    """Parse structured JSON or strict ```lean``` prover output into `ProverResponse`.

    Rejects prose summaries, `#print axioms` snippets, and non-Lean code blocks
    instead of letting them overwrite `.lean` proof files.
    """
    obj = _try_parse_json_object(raw)
    if obj is not None and obj.get("status") in ("proof", "counterexample", "error"):
        status = str(obj["status"])
        summary = str(obj.get("summary") or "")
        if status == "counterexample":
            cex_raw = obj.get("counterexample")
            if isinstance(cex_raw, dict):
                cex: Dict[str, int] = {}
                valid = True
                for name in operand_names:
                    val = cex_raw.get(name)
                    if isinstance(val, bool) or not isinstance(val, int):
                        valid = False
                        break
                    cex[name] = val
                if valid and (not operand_names or len(cex) == len(operand_names)):
                    return ProverResponse(
                        status="counterexample",
                        counterexample=cex,
                        summary=summary,
                        conversation_id=conversation_id,
                    )
            return ProverResponse(
                status="error",
                summary=f"Prover reported counterexample without valid integer operands {list(operand_names)}: {summary}",
                conversation_id=conversation_id,
            )
        if status == "proof":
            lean_code = _unwrap_lean_field(str(obj.get("lean_code") or ""))
            if lean_code:
                return ProverResponse(
                    status="proof",
                    lean_code=lean_code,
                    summary=summary,
                    conversation_id=conversation_id,
                )
            return ProverResponse(
                status="error",
                summary=f"Prover reported status=proof with empty lean_code: {summary}",
                conversation_id=conversation_id,
            )
        return ProverResponse(
            status="error",
            summary=summary or "Prover reported status=error",
            conversation_id=conversation_id,
        )

    strict_lean = extract_code_block(raw, "lean", strict_lang=True)
    if strict_lean:
        return ProverResponse(status="proof", lean_code=strict_lean, conversation_id=conversation_id)

    if _looks_like_bare_lean(raw):
        return ProverResponse(status="proof", lean_code=raw.strip() + "\n", conversation_id=conversation_id)

    return ProverResponse(
        status="error",
        summary=f"Prover response did not contain valid JSON or a ```lean``` block: {raw.strip()[:240]}",
        conversation_id=conversation_id,
    )


def parse_lean_module_response(raw: str) -> str:
    """Parse structured JSON or strict ```lean``` IR module output (never raw prose)."""
    obj = _try_parse_json_object(raw)
    if obj is not None and isinstance(obj.get("lean_code"), str):
        return _unwrap_lean_field(obj["lean_code"])
    strict_lean = extract_code_block(raw, "lean", strict_lang=True)
    if strict_lean:
        return strict_lean
    if _looks_like_bare_lean(raw):
        return raw.strip() + "\n"
    return ""


def parse_rtl_patch_response(raw: str) -> str:
    """Parse structured JSON or fenced RTL patch output."""
    obj = _try_parse_json_object(raw)
    if obj is not None and isinstance(obj.get("rtl_code"), str):
        code = obj["rtl_code"].strip()
        return code + "\n" if code else ""
    return extract_code_block(raw, "")


# ---------------------------------------------------------------------------
# Shared prompt builders & IR helpers (single source of truth for SDK & CLI)
# ---------------------------------------------------------------------------


def build_propose_ir_prompt(
    task: VerificationTask,
    duv_node: IRNode,
    ref_node: IRNode,
    *,
    mention_check_tool: bool = False,
    forbid_canonical_writes: bool = False,
) -> str:
    tool_hint = "Validate the Lean module with `check_lean_candidate` before answering.\n" if mention_check_tool else ""
    write_hint = (
        "Do NOT create or modify files under `lean/TheoremV/Proofs/`. "
        "If testing with Lean, use a scratch file in `/tmp` via `lake env lean` and return the complete module in your response.\n"
        if forbid_canonical_writes
        else ""
    )
    return (
        f"Propose a single executable Lean 4 Speculated IR bridging DUV ({duv_node.qualified_fn}) "
        f"and REF ({ref_node.qualified_fn}) for module `{task.top}`.\n"
        f"Return a Lean 4 module in namespace `{task.proof_namespace}.IR1` defining `eval`.\n"
        f"{tool_hint}"
        f"{write_hint}"
        f"DUV wrapper:\n```lean\n{duv_node.lean_code}\n```\n"
        f"REF:\n```lean\n{ref_node.lean_code}\n```\n"
    )


def find_revisable_ir(chain: List[IRNode], failed_edge: ProofEdge) -> Optional[IRNode]:
    return next(
        (n for n in chain if n.node_id in (failed_edge.lhs_id, failed_edge.rhs_id) and n.kind not in ("duv", "ref")),
        None,
    )


def build_revise_ir_prompt(
    target: IRNode,
    feedback: str,
    *,
    mention_check_tool: bool = False,
    forbid_canonical_writes: bool = False,
) -> str:
    tool_hint = (
        "Validate the revised Lean module with `check_lean_candidate` before answering.\n"
        if mention_check_tool
        else ""
    )
    write_hint = (
        "Do NOT modify files under `lean/TheoremV/Proofs/`; return the complete revised module in your response.\n"
        if forbid_canonical_writes
        else ""
    )
    return (
        f"Revise Speculated IR `{target.node_id}` (`{target.lean_module}`) to fix this mismatch:\n"
        f"{feedback}\n\n"
        f"{tool_hint}"
        f"{write_hint}"
        f"Current IR:\n```lean\n{target.lean_code}\n```\n"
    )


def build_subdivide_edge_prompt(
    task: VerificationTask,
    lhs: IRNode,
    rhs: IRNode,
    new_id: str,
    timeout_report: str,
    *,
    mention_check_tool: bool = False,
    forbid_canonical_writes: bool = False,
) -> str:
    tool_hint = ", validated with `check_lean_candidate`" if mention_check_tool else ""
    write_hint = (
        "Do NOT create or modify files under `lean/TheoremV/Proofs/`; return the complete module in your response.\n"
        if forbid_canonical_writes
        else ""
    )
    return (
        f"Proof edge `{lhs.node_id} ≡ {rhs.node_id}` timed out ({timeout_report}).\n"
        f"Propose a finer-grained intermediate Lean 4 Speculated IR in namespace "
        f"`{task.proof_namespace}.{new_id}` defining `eval`{tool_hint}.\n"
        f"{write_hint}"
    )


def build_prove_edge_prompt(
    lhs: IRNode,
    rhs: IRNode,
    edge: ProofEdge,
    *,
    mention_check_tool: bool = False,
    operand_names: Sequence[str] = (),
    feedback: Optional[str] = None,
    structured_json: bool = False,
    forbid_canonical_writes: bool = False,
) -> str:
    tool_hint = (
        "Use `check_lean_candidate` to confirm it passes before returning the final ```lean``` block.\n"
        if mention_check_tool
        else ""
    )
    write_hint = (
        "Do NOT create or modify any files under `lean/TheoremV/Proofs/`. "
        "If you test with Lean, write to a temporary file under `/tmp` and run `lake env lean`.\n"
        if forbid_canonical_writes
        else ""
    )
    ops_str = ", ".join(operand_names)
    if structured_json:
        output_hint = (
            "Return ONLY a JSON object with keys `status`, `lean_code`, `counterexample`, and `summary`:\n"
            "- If proved: `status=\"proof\"`, `lean_code=<complete Lean 4 file>`, `counterexample=null`.\n"
            f"- If the equivalence is FALSE (e.g. an RTL bug or IR mismatch): `status=\"counterexample\"`, "
            f"`lean_code=\"\"`, `counterexample={{ {ops_str} }}` with concrete integer input values demonstrating "
            f"`{lhs.qualified_fn} inp ≠ {rhs.qualified_fn} inp`.\n"
        )
    else:
        output_hint = (
            f"If the equivalence is FALSE (e.g. an RTL bug), instead of a proof return a ```json``` block: "
            f"`{{\"status\": \"counterexample\", \"lean_code\": \"\", \"counterexample\": {{ {ops_str} }}, \"summary\": \"...\"}}` "
            f"with concrete integer values for ({ops_str}).\n"
            if operand_names
            else ""
        )
    feedback_block = (
        f"\nYour previous proof attempt failed Lean verification with:\n```\n{feedback[:3000]}\n```\n"
        f"Fix the error and return a complete corrected proof (or a verified counterexample).\n"
        if feedback
        else ""
    )
    return (
        f"Write a complete Lean 4 proof module `{edge.lean_module}`.\n"
        f"Wrap theorem `{edge.theorem_name} : ∀ inp, {lhs.qualified_fn} inp = {rhs.qualified_fn} inp` "
        f"inside `namespace {edge.lean_module}` ... `end {edge.lean_module}`, with zero sorry/admit/custom axioms, "
        f"and end the file (after `end {edge.lean_module}`) with `#print axioms {edge.lean_module}.{edge.theorem_name}`.\n"
        f"{tool_hint}"
        f"{write_hint}"
        f"{output_hint}"
        f"{feedback_block}"
        f"LHS ({lhs.lean_module}):\n```lean\n{lhs.lean_code}\n```\n"
        f"RHS ({rhs.lean_module}):\n```lean\n{rhs.lean_code}\n```\n"
    )


def build_diagnose_and_patch_prompt(
    task: VerificationTask,
    bug: BugConfirmationResult,
    rtl_source: str,
) -> str:
    return (
        f"Confirmed RTL bug in `{task.top}`:\n"
        f"Inputs: {bug.trigger_inputs}\nRTL: {bug.rtl_outputs}\nREF: {bug.ref_outputs}\n"
        f"Return the complete repaired RTL source inside a single fenced code block.\n"
        f"```\n{rtl_source}\n```\n"
    )


def make_proposed_ir1(task: VerificationTask, lean_code: str, description: str) -> IRNode:
    return IRNode(
        node_id="IR1",
        kind="temporal_ir",
        lean_module=f"{task.proof_namespace}.IR1",
        lean_namespace=f"{task.proof_namespace}.IR1",
        entry_fn="eval",
        lean_code=lean_code,
        description=description,
    )


def replace_ir_in_chain(chain: List[IRNode], target: IRNode, new_code: str) -> List[IRNode]:
    new_chain = list(chain)
    idx = new_chain.index(target)
    new_chain[idx] = IRNode(
        node_id=target.node_id,
        kind=target.kind,
        lean_module=target.lean_module,
        lean_namespace=target.lean_namespace,
        entry_fn=target.entry_fn,
        lean_code=new_code,
        version=target.version + 1,
        description=target.description,
    )
    return new_chain


def insert_subdivided_ir(
    task: VerificationTask,
    chain: List[IRNode],
    lhs: IRNode,
    rhs: IRNode,
    new_id: str,
    new_code: str,
) -> List[IRNode]:
    mid = IRNode(
        node_id=new_id,
        kind="spec_ir",
        lean_module=f"{task.proof_namespace}.{new_id}",
        lean_namespace=f"{task.proof_namespace}.{new_id}",
        entry_fn="eval",
        lean_code=new_code,
        description=f"Subdivision between {lhs.node_id} and {rhs.node_id}",
    )
    new_chain = list(chain)
    new_chain.insert(new_chain.index(rhs), mid)
    return new_chain


# ---------------------------------------------------------------------------
# Backend protocols & deterministic / fallback implementations
# ---------------------------------------------------------------------------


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
        *,
        feedback: Optional[str] = None,
        conversation_id: Optional[str] = None,
    ) -> Tuple[ProverResponse, TokenUsage]:
        """Synthesize a complete Lean 4 proof (or counterexample) for `lhs ≡ rhs` in an isolated prover."""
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


class _FallbackSession:
    """Session wrapper that tries `primary` first and transparently falls back to `fallback`."""

    def __init__(
        self,
        *,
        task: VerificationTask,
        lean_dir: Path,
        primary_session: Optional[AgentSession],
        fallback_backend: AgentBackend,
        fallback_reason: Optional[str] = None,
    ) -> None:
        self._task = task
        self._lean_dir = lean_dir
        self._primary = primary_session
        self._fallback_backend = fallback_backend
        self._fallback_cm: Optional[AbstractAsyncContextManager[AgentSession]] = None
        self._fallback_session: Optional[AgentSession] = None
        self._fallback_lock = asyncio.Lock()
        self.using_fallback: bool = primary_session is None
        self.fallback_reason: Optional[str] = fallback_reason

    async def _get_fallback(self) -> AgentSession:
        async with self._fallback_lock:
            if self._fallback_session is None:
                self._fallback_cm = self._fallback_backend.open_session(self._task, self._lean_dir)
                self._fallback_session = await self._fallback_cm.__aenter__()
            return self._fallback_session

    async def _call(self, method: str, *args, **kwargs):
        if not self.using_fallback and self._primary is not None:
            try:
                return await getattr(self._primary, method)(*args, **kwargs)
            except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError):
                raise
            except Exception as exc:  # noqa: BLE001
                self.using_fallback = True
                self.fallback_reason = f"{type(exc).__name__}: {exc}"
                logger.warning("Primary backend failed in %s (%s); falling back to CLI backend.", method, exc)
        fb = await self._get_fallback()
        return await getattr(fb, method)(*args, **kwargs)

    async def close_fallback(self) -> None:
        if self._fallback_cm is not None:
            await self._fallback_cm.__aexit__(None, None, None)
            self._fallback_cm = None
            self._fallback_session = None

    async def propose_ir_chain(
        self, task: VerificationTask, duv_node: IRNode, ref_node: IRNode
    ) -> Tuple[List[IRNode], TokenUsage]:
        return await self._call("propose_ir_chain", task, duv_node, ref_node)

    async def revise_ir(
        self, task: VerificationTask, chain: List[IRNode], failed_edge: ProofEdge, feedback: str
    ) -> Tuple[List[IRNode], TokenUsage]:
        return await self._call("revise_ir", task, chain, failed_edge, feedback)

    async def subdivide_edge(
        self, task: VerificationTask, chain: List[IRNode], timed_out_edge: ProofEdge, timeout_report: str
    ) -> Tuple[List[IRNode], TokenUsage]:
        return await self._call("subdivide_edge", task, chain, timed_out_edge, timeout_report)

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
        *,
        feedback: Optional[str] = None,
        conversation_id: Optional[str] = None,
    ) -> Tuple[ProverResponse, TokenUsage]:
        if feedback is None and conversation_id is None:
            return await self._call("prove_edge", task, lhs, rhs, edge)
        return await self._call(
            "prove_edge",
            task,
            lhs,
            rhs,
            edge,
            feedback=feedback,
            conversation_id=conversation_id,
        )

    async def diagnose_and_patch(
        self, task: VerificationTask, bug: BugConfirmationResult, rtl_source: str
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        return await self._call("diagnose_and_patch", task, bug, rtl_source)


class FallbackAgentBackend:
    """Tries `primary` (e.g. `AntigravitySDKBackend`) and falls back to `fallback` (e.g. `AntigravityCLIBackend`).

    Handles both session-open failures (e.g. missing SDK API key / Vertex auth)
    and runtime call failures by transparently switching to the fallback backend.
    """

    def __init__(self, primary: AgentBackend, fallback: AgentBackend) -> None:
        self.primary = primary
        self.fallback = fallback

    @asynccontextmanager
    async def open_session(
        self,
        task: VerificationTask,
        lean_dir: Path,
    ) -> AsyncIterator[_FallbackSession]:
        primary_cm: Optional[AbstractAsyncContextManager[AgentSession]] = None
        primary_session: Optional[AgentSession] = None
        fallback_reason: Optional[str] = None

        try:
            primary_cm = self.primary.open_session(task, lean_dir)
            primary_session = await primary_cm.__aenter__()
        except Exception as exc:  # noqa: BLE001
            fallback_reason = f"{type(exc).__name__}: {exc}"
            logger.warning("Primary backend open_session failed (%s); falling back to CLI backend.", exc)
            primary_cm = None
            primary_session = None

        session = _FallbackSession(
            task=task,
            lean_dir=lean_dir,
            primary_session=primary_session,
            fallback_backend=self.fallback,
            fallback_reason=fallback_reason,
        )
        try:
            yield session
        finally:
            try:
                await session.close_fallback()
            finally:
                if primary_cm is not None:
                    await primary_cm.__aexit__(None, None, None)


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
        *,
        feedback: Optional[str] = None,
        conversation_id: Optional[str] = None,
    ) -> Tuple[ProverResponse, TokenUsage]:
        res = self._b._prove_fn(task, lhs, rhs, edge)
        if isinstance(res, ProverResponse):
            return res, TokenUsage()
        return ProverResponse(status="proof", lean_code=str(res)), TokenUsage()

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
        prove_fn: Callable[[VerificationTask, IRNode, IRNode, ProofEdge], Union[str, ProverResponse]],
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
