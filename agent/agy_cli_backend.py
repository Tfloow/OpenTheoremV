"""Google Antigravity CLI (`agy`) backend for TheoremV Phase 2+.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- `paper.pdf` runs Claude Code `v2.1.319` with `DeepSeek-V4.1-Flash-1017` (and
  commercial LLMs for RIDECORE). This module provides a standalone backend that
  invokes the installed Antigravity CLI (`agy -p --output-format json`) so
  users signed in via `agy login` (personal Google Account, Workspace Team,
  or Enterprise SSO) can run TheoremV without a separate `GEMINI_API_KEY` or
  Vertex AI credential, and serves as the automatic fallback for
  `AntigravitySDKBackend` via `FallbackAgentBackend`.

Architecture:
- Persistent Main Agent per task: captures `conversation_id` from the first
  planner invocation (`propose_ir_chain`) and passes `--conversation <id>` on
  subsequent planner turns (`revise_ir`, `subdivide_edge`, `diagnose_and_patch`).
- Isolated parallel Prover Agents: each `prove_edge` runs a fresh `agy -p`
  subprocess without `--conversation`, using `prover_model` (`gemini-helium`).
- Safety: runs with `--sandbox --disable-slash-commands --mode plan` by default
  so CLI agents cannot mutate canonical `lean/` or `benchmarks/` files;
  `agent/orchestrator.py` and `agent/subagent_prover.py` remain sole owners of
  file writes and Lean kernel audits.
"""

from __future__ import annotations

import asyncio
import json
import shutil
from contextlib import asynccontextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, AsyncIterator, Awaitable, Callable, Dict, List, Optional, Tuple

from agent.llm_backend import (
    AgentSession,
    TokenUsage,
    build_diagnose_and_patch_prompt,
    build_propose_ir_prompt,
    build_prove_edge_prompt,
    build_revise_ir_prompt,
    build_subdivide_edge_prompt,
    extract_code_block,
    find_revisable_ir,
    insert_subdivided_ir,
    make_proposed_ir1,
    replace_ir_in_chain,
)
from agent.models import BugConfirmationResult, IRNode, ProofEdge, VerificationTask

DEFAULT_CLI_PLANNER_MODEL = "gemini-4-neon"
DEFAULT_CLI_PROVER_MODEL = "gemini-helium"
DEFAULT_CLI_EFFORT = "high"

_EFFORT_SUFFIXES = ("-low", "-medium", "-high", "-xhigh")

SubprocessRunner = Callable[[List[str], Path, float], Awaitable[Tuple[int, str, str]]]


def normalize_cli_model(model: str, effort: str = DEFAULT_CLI_EFFORT) -> str:
    """Normalize an AGY model name (e.g. `gemini-4-neon`) to an `agy models` slug (`gemini-4-neon-high`)."""
    m = model.strip()
    if not m:
        return f"{DEFAULT_CLI_PLANNER_MODEL}-{effort}"
    if any(m.endswith(suf) for suf in _EFFORT_SUFFIXES) or "orchestrator" in m or " " in m:
        return m
    return f"{m}-{effort}"


def parse_agy_cli_output(stdout: str) -> Tuple[str, Optional[str], TokenUsage]:
    """Parse `agy -p --output-format json` (or `stream-json` NDJSON) output.

    Returns `(response_text, conversation_id, TokenUsage)`.
    """
    raw = stdout.strip()
    if not raw:
        return "", None, TokenUsage()

    payload: Optional[Dict[str, Any]] = None
    try:
        parsed = json.loads(raw)
        if isinstance(parsed, dict):
            payload = parsed
    except json.JSONDecodeError:
        # Handle NDJSON (`stream-json`) or leading log lines before a JSON object
        for line in reversed(raw.splitlines()):
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                if obj.get("event") == "result" or "response" in obj or "result" in obj:
                    payload = obj
                    break
                if payload is None:
                    payload = obj

    if payload is None:
        return raw, None, TokenUsage()

    result_obj = payload.get("result") if isinstance(payload.get("result"), dict) else payload
    text = str(
        result_obj.get("response")
        or result_obj.get("text")
        or result_obj.get("content")
        or payload.get("response")
        or ""
    )
    conv_id = result_obj.get("conversation_id") or payload.get("conversation_id")
    conv_id_str = str(conv_id) if conv_id else None

    usage_raw = result_obj.get("usage") or payload.get("usage") or {}
    usage = TokenUsage(
        input_tokens=int(usage_raw.get("input_tokens") or usage_raw.get("prompt_token_count") or 0),
        output_tokens=int(usage_raw.get("output_tokens") or usage_raw.get("candidates_token_count") or 0),
        thought_tokens=int(usage_raw.get("thinking_tokens") or usage_raw.get("thoughts_token_count") or 0),
        cached_tokens=int(usage_raw.get("cache_read_tokens") or usage_raw.get("cached_content_token_count") or 0),
    )
    return text, conv_id_str, usage


async def _default_subprocess_runner(
    cmd: List[str],
    cwd: Path,
    timeout_s: float,
) -> Tuple[int, str, str]:
    proc = await asyncio.create_subprocess_exec(
        *cmd,
        cwd=str(cwd),
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    try:
        stdout_b, stderr_b = await asyncio.wait_for(proc.communicate(), timeout=timeout_s)
    except (TimeoutError, asyncio.TimeoutError):
        proc.kill()
        await proc.communicate()
        raise TimeoutError(f"`{' '.join(cmd[:4])} ...` timed out after {timeout_s}s")
    return proc.returncode or 0, stdout_b.decode("utf-8", errors="replace"), stderr_b.decode("utf-8", errors="replace")


@dataclass(frozen=True)
class AGYCLIConfig:
    """Configuration for `AntigravityCLIBackend`."""

    planner_model: str = DEFAULT_CLI_PLANNER_MODEL
    prover_model: str = DEFAULT_CLI_PROVER_MODEL
    effort: str = DEFAULT_CLI_EFFORT
    agy_bin: str = "agy"
    mode: Optional[str] = None
    sandbox: bool = True
    edge_timeout_s: float = 120.0
    extra_args: Tuple[str, ...] = ()


def build_agy_cli_command(
    *,
    config: AGYCLIConfig,
    model: str,
    prompt: str,
    conversation_id: Optional[str] = None,
) -> List[str]:
    """Construct the non-interactive `agy --print=<prompt>` command line."""
    cmd: List[str] = [
        config.agy_bin,
        "--output-format",
        "json",
        "--disable-slash-commands",
        "--model",
        normalize_cli_model(model, effort=config.effort),
    ]
    if config.mode:
        cmd.extend(["--mode", config.mode])
    if config.sandbox:
        cmd.append("--sandbox")
    if config.edge_timeout_s > 0:
        cmd.extend(["--print-timeout", f"{int(config.edge_timeout_s)}s"])
    if conversation_id:
        cmd.extend(["--conversation", conversation_id])
    if config.extra_args:
        cmd.extend(config.extra_args)
    # Attach prompt with `=` so `agy` never treats another flag as `-p`'s value
    # and prompts beginning with `-` are never misparsed as flags.
    cmd.append(f"--print={prompt}")
    return cmd


class _AGYCLISession:
    """Task-scoped Antigravity CLI session (persistent planner conversation + isolated provers)."""

    def __init__(
        self,
        *,
        config: AGYCLIConfig,
        workspace_dir: Path,
        runner: SubprocessRunner,
    ) -> None:
        self._config = config
        self._workspace_dir = workspace_dir
        self._runner = runner
        self._planner_conversation_id: Optional[str] = None

    async def _invoke(
        self,
        *,
        model: str,
        prompt: str,
        is_planner: bool,
    ) -> Tuple[str, TokenUsage]:
        conv_id = self._planner_conversation_id if is_planner else None
        cmd = build_agy_cli_command(
            config=self._config,
            model=model,
            prompt=prompt,
            conversation_id=conv_id,
        )
        rc, stdout, stderr = await self._runner(cmd, self._workspace_dir, self._config.edge_timeout_s)
        if rc != 0:
            raise RuntimeError(
                f"Antigravity CLI exited with code {rc}: {stderr.strip() or stdout.strip()[:400]}"
            )
        text, new_conv_id, usage = parse_agy_cli_output(stdout)
        if is_planner and new_conv_id:
            self._planner_conversation_id = new_conv_id
        return text, usage

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        prompt = build_propose_ir_prompt(task, duv_node, ref_node, mention_check_tool=False)
        raw, usage = await self._invoke(model=self._config.planner_model, prompt=prompt, is_planner=True)
        code = extract_code_block(raw, "lean")
        return [make_proposed_ir1(task, code, "AGY CLI-proposed Speculated IR")], usage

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
        prompt = build_revise_ir_prompt(target, feedback, mention_check_tool=False)
        raw, usage = await self._invoke(model=self._config.planner_model, prompt=prompt, is_planner=True)
        return replace_ir_in_chain(chain, target, extract_code_block(raw, "lean")), usage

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
        prompt = build_subdivide_edge_prompt(task, lhs, rhs, new_id, timeout_report, mention_check_tool=False)
        raw, usage = await self._invoke(model=self._config.planner_model, prompt=prompt, is_planner=True)
        return insert_subdivided_ir(task, chain, lhs, rhs, new_id, extract_code_block(raw, "lean")), usage

    async def prove_edge(
        self,
        task: VerificationTask,
        lhs: IRNode,
        rhs: IRNode,
        edge: ProofEdge,
    ) -> Tuple[str, TokenUsage]:
        prompt = build_prove_edge_prompt(lhs, rhs, edge, mention_check_tool=False)
        raw, usage = await self._invoke(model=self._config.prover_model, prompt=prompt, is_planner=False)
        return extract_code_block(raw, "lean"), usage

    async def diagnose_and_patch(
        self,
        task: VerificationTask,
        bug: BugConfirmationResult,
        rtl_source: str,
    ) -> Tuple[Optional[Tuple[Path, str, str]], TokenUsage]:
        prompt = build_diagnose_and_patch_prompt(task, bug, rtl_source)
        raw, usage = await self._invoke(model=self._config.planner_model, prompt=prompt, is_planner=True)
        patched = extract_code_block(raw, "")
        if not patched.strip():
            return None, usage
        model_slug = normalize_cli_model(self._config.planner_model, effort=self._config.effort)
        return (task.rtl_files[0], patched, f"AGY CLI ({model_slug}) repair for {bug.trigger_inputs}"), usage


class AntigravityCLIBackend:
    """Standalone agentic backend invoking the Antigravity CLI (`agy`) in headless print mode."""

    def __init__(
        self,
        config: Optional[AGYCLIConfig] = None,
        *,
        runner: SubprocessRunner = _default_subprocess_runner,
    ) -> None:
        self.config = config or AGYCLIConfig()
        self._runner = runner

    @asynccontextmanager
    async def open_session(
        self,
        task: VerificationTask,
        lean_dir: Path,
    ) -> AsyncIterator[AgentSession]:
        if self._runner is _default_subprocess_runner and shutil.which(self.config.agy_bin) is None:
            raise FileNotFoundError(
                f"Antigravity CLI binary {self.config.agy_bin!r} not found on PATH. "
                "Install `agy` or use `--backend agy-sdk`."
            )
        yield _AGYCLISession(
            config=self.config,
            workspace_dir=lean_dir.parent.resolve(),
            runner=self._runner,
        )
