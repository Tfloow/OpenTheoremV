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
import inspect
import json
import logging
import re
from contextlib import AbstractAsyncContextManager, asynccontextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, AsyncIterator, Callable, Dict, Iterator, List, Optional, Protocol, Sequence, Tuple, Union

from agent.models import BugConfirmationResult, IRNode, ProofEdge, ProverResponse, VerificationTask
from verification.proof_audit import format_theorem_binders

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


_FENCE_OPEN_RE = re.compile(r"(?m)^[ \t]*(`{3,})([a-zA-Z0-9_+-]*)[ \t]*$")
_FENCE_CLOSE_RE = re.compile(r"(?m)^[ \t]*(`{3,})[ \t]*$")


def _update_lean_comment_depth(line: str, depth: int) -> int:
    """Update Lean 4 nested `/- ... -/` block comment depth across a single line."""
    i = 0
    n = len(line)
    while i < n:
        if depth == 0 and line[i : i + 2] == "--":
            break
        if line[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if line[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
            continue
        i += 1
    return depth


def _strip_lean_comments(text: str) -> str:
    """Remove Lean 4 nested `/- ... -/` block comments and `--` line comments."""
    out: List[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if text[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _scan_fenced_spans(text: str) -> List[Tuple[str, str, bool, int, int]]:
    """Scan line-anchored markdown fenced code blocks as `(tag_lower, body, is_closed, start, end)`.

    Tracks nested fences (including untagged fences inside Lean `/- ... -/`
    docstrings and tagged fences of equal or greater length) so inner doc
    examples never truncate or mis-close the outer block.
    """
    blocks: List[Tuple[str, str, bool, int, int]] = []
    in_fence = False
    fence_len = 0
    fence_tag = ""
    fence_start = 0
    depth = 0
    lean_comment_depth = 0
    buf: List[str] = []
    offset = 0

    for raw_line in text.splitlines(keepends=True):
        line = raw_line.rstrip("\r\n")
        line_end = offset + len(raw_line)
        if not in_fence:
            m = _FENCE_OPEN_RE.match(line)
            if m:
                in_fence = True
                fence_len = len(m.group(1))
                fence_tag = m.group(2).lower()
                fence_start = offset
                depth = 1
                lean_comment_depth = 0
                buf = []
        else:
            is_lean_fence = fence_tag in ("lean", "lean4")
            m_close = _FENCE_CLOSE_RE.match(line)
            if m_close and len(m_close.group(1)) >= fence_len and not (is_lean_fence and lean_comment_depth > 0):
                depth -= 1
                if depth == 0:
                    blocks.append((fence_tag, "\n".join(buf), True, fence_start, line_end))
                    in_fence = False
                    lean_comment_depth = 0
                    buf = []
                else:
                    buf.append(line)
            else:
                if not (is_lean_fence and lean_comment_depth > 0):
                    m_open = _FENCE_OPEN_RE.match(line)
                    if m_open and m_open.group(2) and len(m_open.group(1)) >= fence_len:
                        depth += 1
                if is_lean_fence:
                    lean_comment_depth = _update_lean_comment_depth(line, lean_comment_depth)
                buf.append(line)
        offset = line_end

    if in_fence:
        blocks.append((fence_tag, "\n".join(buf), False, fence_start, len(text)))
    return blocks


def _scan_fenced_blocks(text: str) -> List[Tuple[str, str, bool]]:
    """Scan line-anchored markdown fenced code blocks as `(tag_lower, body, is_closed)`."""
    return [(tag, body, is_closed) for tag, body, is_closed, _, _ in _scan_fenced_spans(text)]


def _lang_matches(tag: str, lang: str) -> bool:
    if not lang:
        return True
    target = lang.lower()
    if target == "lean":
        return tag in ("lean", "lean4")
    return tag == target


def extract_code_block(text: str, lang: str = "lean", *, strict_lang: bool = False) -> str:
    """Extract the final fenced code block (preferring `lang`), falling back to raw text.

    Using the last matching block ensures multi-step agent turns (which may draft
    broken code, run `check_lean_candidate`, and then emit a fixed block) return
    the final verified code instead of an earlier draft. When `strict_lang=True`
    and `lang` is set, only closed fences matching `lang` are accepted (preventing
    non-Lean snippets, truncated/unclosed fences with trailing prose, or earlier
    drafts from overwriting `.lean` files). Returns `""` when nothing matches.
    """
    if not text or not text.strip():
        return ""
    blocks = _scan_fenced_blocks(text)
    if lang:
        matching = [b for b in blocks if _lang_matches(b[0], lang)]
        if strict_lang:
            if not matching:
                return ""
            _, body, is_closed = matching[-1]
            if not is_closed:
                return ""
            stripped = body.strip()
            return stripped + "\n" if stripped else ""
        if matching:
            _, body, _ = matching[-1]
            stripped = body.strip()
            return stripped + "\n" if stripped else ""
    if blocks:
        _, body, _ = blocks[-1]
        stripped = body.strip()
        return stripped + "\n" if stripped else ""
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


def _normalize_operand_bounds(operands: Sequence[Any]) -> Tuple[List[str], Dict[str, int]]:
    """Extract operand names and optional unsigned bitvector upper bounds (`2^width - 1`)."""
    names: List[str] = []
    max_vals: Dict[str, int] = {}
    for item in operands:
        if isinstance(item, str):
            names.append(item)
        else:
            name = str(getattr(item, "name"))
            names.append(name)
            width = getattr(item, "width", None)
            if isinstance(width, int) and width > 0:
                max_vals[name] = (1 << width) - 1
    return names, max_vals


def build_prover_json_schema(operand_specs: Sequence[Any]) -> Dict[str, Any]:
    """JSON schema enforcing structured prover output (`proof` | `counterexample` | `error`)."""
    operand_names, max_vals = _normalize_operand_bounds(operand_specs)
    cex_props: Dict[str, Any] = {}
    for name in operand_names:
        prop: Dict[str, Any] = {"type": "integer", "minimum": 0}
        if name in max_vals:
            prop["maximum"] = max_vals[name]
        cex_props[name] = prop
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


_NON_LEAN_LANG_RE = re.compile(
    r"(?m)^[ \t]*(?:"
    r"(?i:library[ \t]+ieee\b)|"
    r"(?i:entity[ \t]+\w+[ \t]+is\b)|"
    r"(?i:architecture[ \t]+\w+[ \t]+of\b)|"
    r"module[ \t]+[A-Za-z_]\w*[ \t]*(?:#[ \t]*\(|\(|;)|"
    r"endmodule\b|"
    r"always_ff\b|"
    r"always_comb\b|"
    r"def[ \t]+[A-Za-z_]\w*\([^:\n]*\)[ \t]*:(?!=)"
    r")"
)
_LEAN_TOPLEVEL_START_RE = re.compile(
    r"^(?:import|namespace|section|open|set_option|universe|variable|variables|"
    r"theorem|lemma|def|abbrev|structure|inductive|class|instance|example|"
    r"private|protected|noncomputable|partial|unsafe|attribute|@\[|"
    r"macro|syntax|notation|declare_syntax_cat|elab|mutual|end|opaque|axiom)\b"
    r"|^@\["
)
_LEAN_DECL_WITH_DEF_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example)\b"
)
_LEAN_STRUCT_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected)[ \t]+)*(?:structure|inductive|class)[ \t]+[A-Z][A-Za-z0-9_]*\b"
)
_LEAN_IMPORT_RE = re.compile(r"(?m)^[ \t]*import[ \t]+[A-Z][A-Za-z0-9_.]*[ \t]*$")
_LEAN_NS_RE = re.compile(r"(?m)^[ \t]*namespace[ \t]+[A-Z][A-Za-z0-9_.]*[ \t]*$")
_LEAN_SET_OPTION_RE = re.compile(r"(?m)^[ \t]*set_option[ \t]+[A-Za-z][A-Za-z0-9_.]*[ \t]+")


def _looks_like_lean_code(text: str) -> bool:
    """Return True only when `text` looks like real Lean 4 source, not prose/VHDL/Verilog/Python."""
    stripped = text.strip()
    if not stripped:
        return False
    first_line = stripped.splitlines()[0].strip()
    if re.match(r"^-{3,}$", first_line):
        return False
    code_only = _strip_lean_comments(stripped).strip()
    if not code_only:
        return False
    if _NON_LEAN_LANG_RE.search(code_only):
        return False
    first_code_line = code_only.splitlines()[0].strip()
    if not _LEAN_TOPLEVEL_START_RE.match(first_code_line):
        return False
    has_decl = bool(_LEAN_DECL_WITH_DEF_RE.search(code_only) and ":=" in code_only)
    return (
        has_decl
        or bool(_LEAN_STRUCT_RE.search(code_only))
        or bool(_LEAN_IMPORT_RE.search(code_only))
        or bool(_LEAN_NS_RE.search(code_only))
        or bool(_LEAN_SET_OPTION_RE.search(code_only))
    )


def _looks_like_bare_lean(text: str) -> bool:
    if _FENCE_OPEN_RE.search(_strip_lean_comments(text)):
        return False
    return _looks_like_lean_code(text)


def _iter_json_candidates(raw: str) -> Iterator[Dict[str, Any]]:
    """Yield JSON dict candidates in reverse document order.

    A whole-string JSON object is yielded directly. Otherwise, closed
    ` ```json``` ` / untagged fences and unfenced `raw_decode` objects outside
    every code fence (so non-JSON fences such as ` ```lean``` ` docstrings are
    never mined as JSON) are collected in document order and yielded last-first.
    """
    stripped = raw.strip()
    if not stripped:
        return

    if stripped.startswith("{"):
        try:
            obj = json.loads(stripped)
            if isinstance(obj, dict):
                yield obj
                return
        except json.JSONDecodeError:
            pass

    decoder = json.JSONDecoder()
    candidates: List[Dict[str, Any]] = []

    def _collect_unfenced(segment: str) -> None:
        idx = 0
        while True:
            pos = segment.find("{", idx)
            if pos == -1:
                break
            try:
                obj, end = decoder.raw_decode(segment, pos)
            except json.JSONDecodeError:
                idx = pos + 1
                continue
            if isinstance(obj, dict):
                candidates.append(obj)
            idx = end

    cursor = 0
    for tag, body, is_closed, start, end in _scan_fenced_spans(stripped):
        if start > cursor:
            _collect_unfenced(stripped[cursor:start])
        if is_closed and tag in ("json", ""):
            candidate = body.strip()
            if candidate.startswith("{"):
                try:
                    obj = json.loads(candidate)
                    if isinstance(obj, dict):
                        candidates.append(obj)
                except json.JSONDecodeError:
                    pass
        cursor = end
    if cursor < len(stripped):
        _collect_unfenced(stripped[cursor:])

    for obj in reversed(candidates):
        yield obj


def _select_json_object(
    raw: str,
    predicate: Callable[[Dict[str, Any]], bool],
) -> Optional[Dict[str, Any]]:
    """Return the latest JSON dict candidate in document order satisfying `predicate`."""
    for obj in _iter_json_candidates(raw):
        if predicate(obj):
            return obj
    return None


_PROVER_SCHEMA_KEYS = frozenset({"status", "lean_code", "counterexample", "summary"})
_LEAN_MODULE_SCHEMA_KEYS = frozenset({"lean_code", "summary"})
_RTL_PATCH_SCHEMA_KEYS = frozenset({"rtl_code", "summary"})


def _is_prover_payload(obj: Dict[str, Any]) -> bool:
    return (
        set(obj.keys()) == _PROVER_SCHEMA_KEYS
        and obj.get("status") in ("proof", "counterexample", "error")
    )


def _unwrap_lean_field(code: str) -> str:
    stripped = code.strip()
    if not stripped:
        return ""
    if _FENCE_OPEN_RE.search(_strip_lean_comments(stripped)):
        fenced = extract_code_block(stripped, "lean", strict_lang=True)
        return fenced if (fenced and _looks_like_lean_code(fenced)) else ""
    if _looks_like_lean_code(stripped):
        return stripped + "\n"
    return ""


def validate_counterexample(
    cex_raw: object,
    operand_specs: Sequence[Any],
    *,
    input_filter: Optional[Callable[[Dict[str, int]], bool]] = None,
) -> Optional[str]:
    """Return why `cex_raw` is not a valid `{operand: unsigned int}` witness, or `None` if valid.

    Single owner of counterexample validation for parsed JSON text and for
    backends that return `ProverResponse` objects directly, so neither path can
    route wrong-named, missing, extra, negative, bool, out-of-width, or
    precondition-violating operands into cocotb bug triage.
    """
    if not isinstance(cex_raw, dict):
        return f"counterexample is {type(cex_raw).__name__}, expected an object"
    operand_names, max_vals = _normalize_operand_bounds(operand_specs)
    extra_keys = sorted(str(k) for k in set(cex_raw.keys()) - set(operand_names))
    if extra_keys:
        return f"unexpected operand keys {extra_keys}"
    normalized: Dict[str, int] = {}
    for name in operand_names:
        if name not in cex_raw:
            return f"missing operand {name!r}"
        val = cex_raw[name]
        if isinstance(val, bool) or not isinstance(val, int):
            return f"non-integer operand {name!r}={val!r}"
        if val < 0:
            return f"negative operand {name}={val}"
        if name in max_vals and val > max_vals[name]:
            return f"operand {name}={val} exceeds max {max_vals[name]}"
        normalized[name] = int(val)
    if input_filter is not None and not input_filter(normalized):
        return f"counterexample {normalized!r} violates task input_filter precondition"
    return None


def parse_prover_response(
    raw: str,
    operand_specs: Sequence[Any],
    *,
    conversation_id: Optional[str] = None,
) -> ProverResponse:
    """Parse structured JSON or strict ```lean``` prover output into `ProverResponse`.

    Rejects prose summaries, `#print axioms` snippets, non-Lean code blocks,
    non-string `lean_code`, and out-of-range counterexample operands instead of
    letting them overwrite `.lean` proof files or trigger false bug reports.
    """
    operand_names, _ = _normalize_operand_bounds(operand_specs)
    obj = _select_json_object(raw, _is_prover_payload)
    if obj is not None:
        status = str(obj["status"])
        summary = str(obj.get("summary") or "")
        if status == "counterexample":
            cex_raw = obj.get("counterexample")
            if isinstance(cex_raw, dict):
                invalid_reason = validate_counterexample(cex_raw, operand_specs)
                if invalid_reason is None:
                    return ProverResponse(
                        status="counterexample",
                        counterexample={name: int(cex_raw[name]) for name in operand_names},
                        summary=summary,
                        conversation_id=conversation_id,
                    )
                return ProverResponse(
                    status="error",
                    summary=f"Prover reported invalid counterexample ({invalid_reason}): {summary}",
                    conversation_id=conversation_id,
                )
            return ProverResponse(
                status="error",
                summary=f"Prover reported counterexample without valid integer operands {list(operand_names)}: {summary}",
                conversation_id=conversation_id,
            )
        if status == "proof":
            raw_lc = obj.get("lean_code")
            if not isinstance(raw_lc, str):
                return ProverResponse(
                    status="error",
                    summary=f"Prover reported status=proof with non-string lean_code ({type(raw_lc).__name__}): {summary}",
                    conversation_id=conversation_id,
                )
            lean_code = _unwrap_lean_field(raw_lc)
            if lean_code:
                return ProverResponse(
                    status="proof",
                    lean_code=lean_code,
                    summary=summary,
                    conversation_id=conversation_id,
                )
            return ProverResponse(
                status="error",
                summary=f"Prover reported status=proof with empty or non-Lean lean_code: {summary}",
                conversation_id=conversation_id,
            )
        return ProverResponse(
            status="error",
            summary=summary or "Prover reported status=error",
            conversation_id=conversation_id,
        )

    strict_lean = extract_code_block(raw, "lean", strict_lang=True)
    if strict_lean and _looks_like_lean_code(strict_lean):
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
    obj = _select_json_object(
        raw,
        lambda o: (
            set(o.keys()) == _LEAN_MODULE_SCHEMA_KEYS
            and isinstance(o.get("lean_code"), str)
            and bool(_unwrap_lean_field(o["lean_code"]))
        ),
    )
    if obj is not None:
        return _unwrap_lean_field(obj["lean_code"])
    strict_lean = extract_code_block(raw, "lean", strict_lang=True)
    if strict_lean and _looks_like_lean_code(strict_lean):
        return strict_lean
    if _looks_like_bare_lean(raw):
        return raw.strip() + "\n"
    return ""


_VERILOG_MODULE_RE = re.compile(r"(?ms)^[ \t]*module[ \t]+[A-Za-z_]\w*.*\bendmodule\b")
_VHDL_ENTITY_RE = re.compile(r"(?im)^[ \t]*entity[ \t]+[A-Za-z]\w*[ \t]+is\b")


def _looks_like_rtl(text: str) -> bool:
    """True only for complete Verilog/SystemVerilog modules or VHDL entities (never JSON/prose)."""
    return bool(_VERILOG_MODULE_RE.search(text) or _VHDL_ENTITY_RE.search(text))


def _extract_rtl_field(val: str) -> str:
    code = val.strip()
    if not code:
        return ""
    if code.startswith("```"):
        blocks = _scan_fenced_blocks(code)
        if blocks and _looks_like_rtl(blocks[-1][1]):
            return blocks[-1][1].strip() + "\n"
        return ""
    return code + "\n" if _looks_like_rtl(code) else ""


def parse_rtl_patch_response(raw: str) -> str:
    """Parse structured JSON or fenced RTL patch output (never raw JSON or prose refusals)."""
    obj = _select_json_object(
        raw,
        lambda o: (
            set(o.keys()) == _RTL_PATCH_SCHEMA_KEYS
            and isinstance(o.get("rtl_code"), str)
            and bool(_extract_rtl_field(o["rtl_code"]))
        ),
    )
    if obj is not None:
        return _extract_rtl_field(obj["rtl_code"])
    blocks = _scan_fenced_blocks(raw)
    closed = [b for b in blocks if b[2] and b[0] != "json" and _looks_like_rtl(b[1])]
    if closed:
        return closed[-1][1].strip() + "\n"
    return ""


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
    proofs_dir_hint: Optional[str] = None,
) -> str:
    pdir = proofs_dir_hint or task.proofs_dir_hint
    tool_hint = "Validate the Lean module with `check_lean_candidate` before answering.\n" if mention_check_tool else ""
    write_hint = (
        f"Do NOT create or modify files under `{pdir}`. "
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
    proofs_dir_hint: str = "lean/TheoremV/Proofs/",
) -> str:
    tool_hint = (
        "Validate the revised Lean module with `check_lean_candidate` before answering.\n"
        if mention_check_tool
        else ""
    )
    write_hint = (
        f"Do NOT modify files under `{proofs_dir_hint}`; return the complete revised module in your response.\n"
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


def build_revise_ir_prompt_for_task(
    task: VerificationTask,
    target: IRNode,
    feedback: str,
    *,
    mention_check_tool: bool = False,
    forbid_canonical_writes: bool = False,
) -> str:
    """Single owner for forwarding `VerificationTask` fields into `build_revise_ir_prompt`."""
    return build_revise_ir_prompt(
        target,
        feedback,
        mention_check_tool=mention_check_tool,
        forbid_canonical_writes=forbid_canonical_writes,
        proofs_dir_hint=task.proofs_dir_hint,
    )


def build_prove_edge_prompt_for_task(
    task: VerificationTask,
    lhs: IRNode,
    rhs: IRNode,
    edge: ProofEdge,
    *,
    mention_check_tool: bool = False,
    feedback: Optional[str] = None,
    structured_json: bool = False,
    forbid_canonical_writes: bool = False,
    is_continuation: bool = False,
) -> str:
    """Single owner for forwarding `VerificationTask` fields into `build_prove_edge_prompt`."""
    return build_prove_edge_prompt(
        lhs,
        rhs,
        edge,
        mention_check_tool=mention_check_tool,
        operand_names=[p.name for p in task.protocol.operand_ports],
        feedback=feedback,
        structured_json=structured_json,
        forbid_canonical_writes=forbid_canonical_writes,
        is_continuation=is_continuation,
        precondition_lean=task.protocol.precondition_lean,
        ref_input_type=f"{task.ref_spec.lean_namespace}.Input",
        proofs_dir_hint=task.proofs_dir_hint,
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
    proofs_dir_hint: Optional[str] = None,
) -> str:
    pdir = proofs_dir_hint or task.proofs_dir_hint
    tool_hint = ", validated with `check_lean_candidate`" if mention_check_tool else ""
    write_hint = (
        f"Do NOT create or modify files under `{pdir}`; return the complete module in your response.\n"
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
    is_continuation: bool = False,
    precondition_lean: Optional[str] = None,
    ref_input_type: Optional[str] = None,
    proofs_dir_hint: str = "lean/TheoremV/Proofs/",
) -> str:
    tool_hint = (
        "Use `check_lean_candidate` to confirm it passes before returning the final ```lean``` block.\n"
        if mention_check_tool
        else ""
    )
    write_hint = (
        f"Do NOT create or modify any files under `{proofs_dir_hint}`. "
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
    sources_block = (
        "(LHS/RHS Lean sources were already provided earlier in this conversation; "
        "reuse them and fix the error above.)\n"
        if is_continuation
        else (
            f"LHS ({lhs.lean_module}):\n```lean\n{lhs.lean_code}\n```\n"
            f"RHS ({rhs.lean_module}):\n```lean\n{rhs.lean_code}\n```\n"
        )
    )
    if precondition_lean and precondition_lean.strip():
        binders, _ = format_theorem_binders(ref_input_type or "_", precondition_lean)
        thm_sig = f"theorem `{edge.theorem_name} {binders} : {lhs.qualified_fn} inp = {rhs.qualified_fn} inp`"
    else:
        thm_sig = f"theorem `{edge.theorem_name} : ∀ inp, {lhs.qualified_fn} inp = {rhs.qualified_fn} inp`"
    return (
        f"Write a complete Lean 4 proof module `{edge.lean_module}`.\n"
        f"Wrap {thm_sig} "
        f"inside `namespace {edge.lean_module}` ... `end {edge.lean_module}`, with zero sorry/admit/custom axioms, "
        f"and end the file (after `end {edge.lean_module}`) with `#print axioms {edge.lean_module}.{edge.theorem_name}`.\n"
        f"{tool_hint}"
        f"{write_hint}"
        f"{output_hint}"
        f"{feedback_block}"
        f"{sources_block}"
    )


def build_diagnose_and_patch_prompt(
    task: VerificationTask,
    bug: BugConfirmationResult,
    rtl_source: str,
    *,
    structured_json: bool = False,
) -> str:
    output_instruction = (
        "Return ONLY a JSON object with keys `rtl_code` (the complete repaired RTL source as plain code "
        "with NO markdown code fences) and `summary`."
        if structured_json
        else "Return the complete repaired RTL source inside a single fenced code block."
    )
    return (
        f"Confirmed RTL bug in `{task.top}`:\n"
        f"Inputs: {bug.trigger_inputs}\nRTL: {bug.rtl_outputs}\nREF: {bug.ref_outputs}\n"
        f"{output_instruction}\n"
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
        attempt: int = 1,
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


def _filter_prove_edge_kwargs(target: Any, kwargs: Dict[str, Any]) -> Dict[str, Any]:
    """Filter optional `prove_edge` keyword arguments to those accepted by `target.prove_edge`."""
    if not kwargs:
        return {}
    try:
        sig = inspect.signature(target.prove_edge)
    except (TypeError, ValueError, AttributeError):
        return {}
    params = sig.parameters
    if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()):
        return dict(kwargs)
    return {k: v for k, v in kwargs.items() if k in params}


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
        # Conversation IDs are backend-specific: never resume a primary ID in the fallback.
        self._primary_conversation_ids: set = set()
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
        attempt: int = 1,
    ) -> Tuple[ProverResponse, TokenUsage]:
        kwargs: Dict[str, Any] = {}
        if feedback is not None:
            kwargs["feedback"] = feedback
        if conversation_id is not None:
            kwargs["conversation_id"] = conversation_id
        if attempt != 1:
            kwargs["attempt"] = attempt
        if not self.using_fallback and self._primary is not None:
            try:
                p_kwargs = _filter_prove_edge_kwargs(self._primary, kwargs)
                result = await self._primary.prove_edge(task, lhs, rhs, edge, **p_kwargs)
                resp = result[0] if isinstance(result, tuple) and result else None
                primary_conv = getattr(resp, "conversation_id", None)
                if primary_conv:
                    self._primary_conversation_ids.add(primary_conv)
                return result
            except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError):
                raise
            except Exception as exc:  # noqa: BLE001
                self.using_fallback = True
                self.fallback_reason = f"{type(exc).__name__}: {exc}"
                logger.warning("Primary backend failed in prove_edge (%s); falling back to CLI backend.", exc)
        fb = await self._get_fallback()
        if conversation_id in self._primary_conversation_ids:
            kwargs.pop("conversation_id", None)
        fb_kwargs = _filter_prove_edge_kwargs(fb, kwargs)
        return await fb.prove_edge(task, lhs, rhs, edge, **fb_kwargs)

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
        attempt: int = 1,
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
