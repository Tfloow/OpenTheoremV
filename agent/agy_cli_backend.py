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
- Safety: runs with `--sandbox --disable-slash-commands` by default (and
  optional `--mode` when configured) so CLI agents run in a restricted sandbox;
  `agent/orchestrator.py` and `agent/subagent_prover.py` remain sole owners of
  file writes and Lean kernel audits.
"""

from __future__ import annotations

import asyncio
import json
import logging
import math
import shutil
import tempfile
import time
from contextlib import asynccontextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, AsyncIterator, Awaitable, Callable, Dict, List, Optional, Tuple

logger = logging.getLogger("theoremv.agy_cli")

from agent.llm_backend import (
    LEAN_MODULE_JSON_SCHEMA,
    RTL_PATCH_JSON_SCHEMA,
    AgentSession,
    TokenUsage,
    build_diagnose_and_patch_prompt,
    build_propose_ir_prompt,
    build_prove_edge_prompt,
    build_prover_json_schema,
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

DEFAULT_CLI_PLANNER_MODEL = "gemini-4-neon"
DEFAULT_CLI_PROVER_MODEL = "gemini-helium"
DEFAULT_CLI_EFFORT = "high"

_EFFORT_SUFFIXES = ("-none", "-low", "-medium", "-high", "-xhigh", "-max")
_MAX_ARGV_PROMPT_BYTES = 65_536

SubprocessRunner = Callable[[List[str], Path, float], Awaitable[Tuple[int, str, str]]]


def normalize_cli_model(model: str, effort: str = DEFAULT_CLI_EFFORT) -> str:
    """Normalize an AGY model name (e.g. `gemini-4-neon`) to an `agy models` slug (`gemini-4-neon-high`)."""
    m = model.strip()
    if not m:
        return f"{DEFAULT_CLI_PLANNER_MODEL}-{effort}"
    if any(m.endswith(suf) for suf in _EFFORT_SUFFIXES) or "orchestrator" in m or " " in m:
        return m
    return f"{m}-{effort}"


def _extract_json_payload(raw: str) -> Optional[Dict[str, Any]]:
    """Extract the final JSON object from single JSON, NDJSON, or prefixed pretty JSON."""
    try:
        parsed = json.loads(raw)
        if isinstance(parsed, dict):
            return parsed
    except json.JSONDecodeError:
        pass

    # Try NDJSON line-by-line from the end first (fast path for `stream-json`).
    fallback_payload: Optional[Dict[str, Any]] = None
    for line in reversed(raw.splitlines()):
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            if (
                obj.get("event") == "result"
                or "response" in obj
                or "result" in obj
                or "error" in obj
                or "status" in obj
            ):
                return obj
            if fallback_payload is None:
                fallback_payload = obj

    # Fallback: scan for pretty-printed multi-line JSON objects after leading log lines / init events.
    payload: Optional[Dict[str, Any]] = None
    decoder = json.JSONDecoder()
    idx = 0
    while True:
        pos = raw.find("{", idx)
        if pos < 0:
            break
        try:
            obj, end = decoder.raw_decode(raw, pos)
        except json.JSONDecodeError:
            idx = pos + 1
            continue
        if isinstance(obj, dict):
            payload = obj
        idx = end
    return payload if payload is not None else fallback_payload


def _extract_cli_error(payload: Dict[str, Any]) -> Optional[str]:
    result_obj = payload.get("result") if isinstance(payload.get("result"), dict) else payload
    for container in (result_obj, payload):
        err = container.get("error")
        if err:
            return str(err)
        if container.get("is_error") is True:
            msg = container.get("result") if isinstance(container.get("result"), str) else container.get("response")
            return str(msg or "Antigravity CLI returned is_error=true")
        status = str(container.get("status") or "").upper()
        if status in ("ERROR", "FAILED"):
            return f"Antigravity CLI returned status={status}"
        if str(container.get("finished_reason") or "").lower() == "error":
            return "Antigravity CLI finished_reason=error"
    return None


def parse_agy_cli_output(stdout: str) -> Tuple[str, Optional[str], TokenUsage]:
    """Parse `agy -p --output-format json` (or `stream-json` NDJSON) output.

    Returns `(response_text, conversation_id, TokenUsage)`.
    """
    raw = stdout.strip()
    if not raw:
        return "", None, TokenUsage()

    payload = _extract_json_payload(raw)
    if payload is None:
        return raw, None, TokenUsage()

    result_val = payload.get("result")
    if isinstance(result_val, dict):
        result_obj = result_val
        raw_text_val = (
            result_obj.get("response")
            if result_obj.get("response") is not None
            else result_obj.get("text")
            if result_obj.get("text") is not None
            else result_obj.get("content")
            if result_obj.get("content") is not None
            else payload.get("response")
        )
    else:
        result_obj = payload
        raw_text_val = (
            payload.get("response")
            if payload.get("response") is not None
            else payload.get("text")
            if payload.get("text") is not None
            else payload.get("content")
            if payload.get("content") is not None
            else (result_val if isinstance(result_val, str) else None)
        )
    if isinstance(raw_text_val, (dict, list)):
        text = json.dumps(raw_text_val, ensure_ascii=False)
    elif raw_text_val is None:
        text = ""
    else:
        text = str(raw_text_val)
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


def _log_stream_event(line: str, label: str) -> None:
    """Emit concise real-time progress logs for `agy --output-format stream-json` NDJSON lines."""
    stripped = line.strip()
    if not stripped.startswith("{"):
        return
    try:
        obj = json.loads(stripped)
    except json.JSONDecodeError:
        return
    if not isinstance(obj, dict):
        return
    ev = obj.get("event")
    if ev == "init":
        init_info = obj.get("init") or {}
        cid = str(obj.get("conversation_id") or "")[:8]
        logger.info("[%s] init model=%s conv=%s", label, init_info.get("model", "?"), cid)
    elif ev == "step_update":
        su = obj.get("step_update") or {}
        state = su.get("state", "")
        step_type = su.get("step_type", "")
        idx = su.get("step_index", "?")
        # Log completed steps and non-streaming tool/action starts so stdout stays readable
        if state == "DONE":
            dur = su.get("duration_seconds")
            usage = su.get("usage") or {}
            tot = usage.get("total_tokens")
            extra = []
            if dur is not None:
                extra.append(f"{float(dur):.1f}s")
            if tot:
                extra.append(f"tokens={tot}")
            suffix = f" ({', '.join(extra)})" if extra else ""
            logger.info("[%s] step #%s %s DONE%s", label, idx, step_type, suffix)
        elif state == "ACTIVE" and step_type not in ("agent_response", "user_input", ""):
            logger.info("[%s] step #%s %s ACTIVE", label, idx, step_type)
    elif ev == "result":
        res = obj.get("result") or {}
        usage = res.get("usage") or {}
        logger.info(
            "[%s] result status=%s turns=%s dur=%.1fs tokens=%sin/%sout/%sthink/%scache",
            label,
            res.get("status", "?"),
            res.get("num_turns", "?"),
            float(res.get("duration_seconds") or 0.0),
            int(usage.get("input_tokens") or 0),
            int(usage.get("output_tokens") or 0),
            int(usage.get("thinking_tokens") or 0),
            int(usage.get("cache_read_tokens") or 0),
        )


_MAX_STREAM_LINE_BYTES = 16 * 1024 * 1024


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
        limit=_MAX_STREAM_LINE_BYTES,
    )
    assert proc.stdout is not None and proc.stderr is not None
    # Give `agy --print-timeout` a 15s grace buffer to flush its final JSON cleanly
    hard_timeout = timeout_s + 15.0 if timeout_s > 0 else None
    deadline = (time.monotonic() + hard_timeout) if hard_timeout is not None else None
    model_arg = next((cmd[i + 1] for i in range(len(cmd) - 1) if cmd[i] == "--model"), "agy")
    label = f"agy-cli:{model_arg}"

    stdout_lines: List[str] = []
    stderr_task = asyncio.create_task(proc.stderr.read())
    try:
        while True:
            remaining = (deadline - time.monotonic()) if deadline is not None else None
            if remaining is not None and remaining <= 0:
                raise TimeoutError(f"`{' '.join(cmd[:4])} ...` timed out after {timeout_s}s")
            try:
                line_b = await asyncio.wait_for(proc.stdout.readline(), timeout=remaining)
            except (TimeoutError, asyncio.TimeoutError):
                raise TimeoutError(f"`{' '.join(cmd[:4])} ...` timed out after {timeout_s}s")
            if not line_b:
                break
            line = line_b.decode("utf-8", errors="replace")
            stdout_lines.append(line)
            _log_stream_event(line, label)

        remaining = (deadline - time.monotonic()) if deadline is not None else None
        await asyncio.wait_for(proc.wait(), timeout=max(1.0, remaining) if remaining is not None else None)
        stderr_b = await stderr_task
    except (TimeoutError, asyncio.TimeoutError):
        logger.warning("[%s] timed out after %.0fs; killing subprocess", label, timeout_s)
        if proc.returncode is None:
            proc.kill()
            await proc.wait()
        stderr_task.cancel()
        await asyncio.gather(stderr_task, return_exceptions=True)
        raise TimeoutError(f"`{' '.join(cmd[:4])} ...` timed out after {timeout_s}s")
    except BaseException:
        if proc.returncode is None:
            proc.kill()
            await proc.wait()
        stderr_task.cancel()
        await asyncio.gather(stderr_task, return_exceptions=True)
        raise
    return proc.returncode or 0, "".join(stdout_lines), stderr_b.decode("utf-8", errors="replace")


@dataclass(frozen=True)
class AGYCLIConfig:
    """Configuration for `AntigravityCLIBackend`."""

    planner_model: str = DEFAULT_CLI_PLANNER_MODEL
    prover_model: str = DEFAULT_CLI_PROVER_MODEL
    effort: str = DEFAULT_CLI_EFFORT
    agy_bin: str = "agy"
    mode: Optional[str] = None
    sandbox: bool = True
    edge_timeout_s: float = 300.0
    extra_args: Tuple[str, ...] = ()


def build_agy_cli_command(
    *,
    config: AGYCLIConfig,
    model: str,
    prompt: str,
    conversation_id: Optional[str] = None,
    json_schema: Optional[Dict[str, Any]] = None,
) -> List[str]:
    """Construct the non-interactive `agy --print=<prompt>` command line."""
    cmd: List[str] = [
        config.agy_bin,
        "--output-format",
        "stream-json",
        "--disable-slash-commands",
        "--model",
        normalize_cli_model(model, effort=config.effort),
    ]
    if config.mode:
        cmd.extend(["--mode", config.mode])
    if config.sandbox:
        cmd.append("--sandbox")
    if config.edge_timeout_s > 0:
        cmd.extend(["--print-timeout", f"{max(1, math.ceil(config.edge_timeout_s))}s"])
    if conversation_id:
        cmd.extend(["--conversation", conversation_id])
    if json_schema is not None:
        cmd.extend(["--json-schema", json.dumps(json_schema, separators=(",", ":"))])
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
        task_id: str = "",
        artifact_store: Optional[RunArtifactStore] = None,
    ) -> None:
        self._config = config
        self._workspace_dir = workspace_dir
        self._runner = runner
        self._task_id = task_id
        self._artifact_store = artifact_store
        self._planner_conversation_id: Optional[str] = None

    def _record_trace(
        self,
        *,
        role: str,
        action: str,
        model: str,
        conversation_id: Optional[str],
        attempt: int,
        elapsed_s: float,
        status: str,
        usage: TokenUsage,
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
                conversation_id=conversation_id,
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

    async def _invoke(
        self,
        *,
        model: str,
        prompt: str,
        is_planner: bool,
        action: str = "chat",
        allow_empty: bool = False,
        conversation_id_override: Optional[str] = None,
        json_schema: Optional[Dict[str, Any]] = None,
        attempt: int = 1,
    ) -> Tuple[str, Optional[str], TokenUsage, float]:
        conv_id = self._planner_conversation_id if is_planner else conversation_id_override
        role = "planner" if is_planner else "prover"
        model_slug = normalize_cli_model(model, effort=self._config.effort)
        t0 = time.perf_counter()
        logger.info(
            "[%s] %s start (model=%s, conv=%s, timeout=%.0fs)",
            role,
            action,
            model_slug,
            (conv_id[:8] if conv_id else "new"),
            self._config.edge_timeout_s,
        )
        prompt_file: Optional[Path] = None
        effective_prompt = prompt
        if len(prompt.encode("utf-8")) > _MAX_ARGV_PROMPT_BYTES:
            fd, tmp_name = tempfile.mkstemp(
                prefix=".theoremv_cli_prompt_",
                suffix=".md",
                dir=str(self._workspace_dir),
            )
            prompt_file = Path(tmp_name)
            with open(fd, "w", encoding="utf-8") as fh:
                fh.write(prompt)
            effective_prompt = (
                f"Read and follow the complete verification prompt in `{prompt_file.name}` "
                f"in the workspace root."
            )

        try:
            cmd = build_agy_cli_command(
                config=self._config,
                model=model,
                prompt=effective_prompt,
                conversation_id=conv_id,
                json_schema=json_schema,
            )
            rc, stdout, stderr = await self._runner(cmd, self._workspace_dir, self._config.edge_timeout_s)
        except BaseException as exc:
            self._record_trace(
                role=role,
                action=action,
                model=model_slug,
                conversation_id=conv_id,
                attempt=attempt,
                elapsed_s=time.perf_counter() - t0,
                status="error",
                usage=TokenUsage(),
                error=f"{type(exc).__name__}: {exc}",
            )
            raise
        finally:
            if prompt_file is not None:
                prompt_file.unlink(missing_ok=True)

        if rc != 0:
            err_msg = f"Antigravity CLI exited with code {rc}: {stderr.strip() or stdout.strip()[:400]}"
            self._record_trace(
                role=role,
                action=action,
                model=model_slug,
                conversation_id=conv_id,
                attempt=attempt,
                elapsed_s=time.perf_counter() - t0,
                status="error",
                usage=TokenUsage(),
                raw_response=stdout[:4000],
                error=err_msg,
            )
            raise RuntimeError(err_msg)
        payload = _extract_json_payload(stdout.strip()) if stdout.strip() else None
        if payload is not None:
            cli_err = _extract_cli_error(payload)
            if cli_err:
                result_obj = payload.get("result") if isinstance(payload.get("result"), dict) else payload
                err_conv_raw = result_obj.get("conversation_id") or payload.get("conversation_id") or conv_id
                err_conv_id = str(err_conv_raw) if err_conv_raw else None
                self._record_trace(
                    role=role,
                    action=action,
                    model=model_slug,
                    conversation_id=err_conv_id,
                    attempt=attempt,
                    elapsed_s=time.perf_counter() - t0,
                    status="error",
                    usage=TokenUsage(),
                    raw_response=stdout[:4000],
                    error=f"Antigravity CLI error: {cli_err}",
                )
                raise RuntimeError(f"Antigravity CLI error: {cli_err}")
        text, new_conv_id, usage = parse_agy_cli_output(stdout)
        effective_conv_id = new_conv_id or conv_id
        if is_planner and new_conv_id:
            self._planner_conversation_id = new_conv_id
        if not text.strip() and not allow_empty:
            self._record_trace(
                role=role,
                action=action,
                model=model_slug,
                conversation_id=effective_conv_id,
                attempt=attempt,
                elapsed_s=time.perf_counter() - t0,
                status="error",
                usage=usage,
                error="Antigravity CLI returned an empty response.",
            )
            raise RuntimeError("Antigravity CLI returned an empty response.")
        return text, effective_conv_id, usage, time.perf_counter() - t0

    async def propose_ir_chain(
        self,
        task: VerificationTask,
        duv_node: IRNode,
        ref_node: IRNode,
    ) -> Tuple[List[IRNode], TokenUsage]:
        prompt = build_propose_ir_prompt(
            task, duv_node, ref_node, mention_check_tool=False, forbid_canonical_writes=True
        )
        action = f"propose_ir({task.top})"
        model_slug = normalize_cli_model(self._config.planner_model, effort=self._config.effort)
        raw, conv_id, usage, elapsed_s = await self._invoke(
            model=self._config.planner_model,
            prompt=prompt,
            is_planner=True,
            action=action,
            json_schema=LEAN_MODULE_JSON_SCHEMA,
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = "Antigravity CLI planner returned no valid Lean module for IR1."
            self._record_trace(
                role="planner",
                action=action,
                model=model_slug,
                conversation_id=conv_id,
                attempt=1,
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
            model=model_slug,
            conversation_id=conv_id,
            attempt=1,
            elapsed_s=elapsed_s,
            status="ok",
            usage=usage,
            raw_response=raw,
            extracted_code=code,
        )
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
        proofs_dir_hint = (
            f"{'lean-phase3' if task.lean_lib_name == 'TheoremVPhase3' else 'lean'}/{task.lean_lib_name}/Proofs/"
        )
        prompt = build_revise_ir_prompt(
            target,
            feedback,
            mention_check_tool=False,
            forbid_canonical_writes=True,
            proofs_dir_hint=proofs_dir_hint,
        )
        action = f"revise_ir({target.node_id})"
        model_slug = normalize_cli_model(self._config.planner_model, effort=self._config.effort)
        raw, conv_id, usage, elapsed_s = await self._invoke(
            model=self._config.planner_model,
            prompt=prompt,
            is_planner=True,
            action=action,
            json_schema=LEAN_MODULE_JSON_SCHEMA,
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = f"Antigravity CLI planner returned no valid Lean module revising {target.node_id}."
            self._record_trace(
                role="planner",
                action=action,
                model=model_slug,
                conversation_id=conv_id,
                attempt=1,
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
            model=model_slug,
            conversation_id=conv_id,
            attempt=1,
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
        prompt = build_subdivide_edge_prompt(
            task, lhs, rhs, new_id, timeout_report, mention_check_tool=False, forbid_canonical_writes=True
        )
        action = f"subdivide({timed_out_edge.edge_key}->{new_id})"
        model_slug = normalize_cli_model(self._config.planner_model, effort=self._config.effort)
        raw, conv_id, usage, elapsed_s = await self._invoke(
            model=self._config.planner_model,
            prompt=prompt,
            is_planner=True,
            action=action,
            json_schema=LEAN_MODULE_JSON_SCHEMA,
        )
        code = parse_lean_module_response(raw)
        if not code:
            err = f"Antigravity CLI planner returned no valid Lean module for {new_id}."
            self._record_trace(
                role="planner",
                action=action,
                model=model_slug,
                conversation_id=conv_id,
                attempt=1,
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
            model=model_slug,
            conversation_id=conv_id,
            attempt=1,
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
            mention_check_tool=False,
            operand_names=operand_names,
            feedback=feedback,
            structured_json=True,
            forbid_canonical_writes=True,
            is_continuation=bool(conversation_id),
            precondition_lean=task.protocol.precondition_lean,
            ref_input_type=f"{task.ref_spec.lean_namespace}.Input",
            proofs_dir_hint=proofs_dir_hint,
        )
        action = f"prove({edge.edge_key})"
        model_slug = normalize_cli_model(self._config.prover_model, effort=self._config.effort)
        raw, conv_id, usage, elapsed_s = await self._invoke(
            model=self._config.prover_model,
            prompt=prompt,
            is_planner=False,
            action=action,
            conversation_id_override=conversation_id,
            json_schema=build_prover_json_schema(operand_ports),
            attempt=attempt,
        )
        resp = parse_prover_response(raw, operand_ports, conversation_id=conv_id)
        self._record_trace(
            role="prover",
            action=action,
            model=model_slug,
            conversation_id=conv_id,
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
        prompt = build_diagnose_and_patch_prompt(task, bug, rtl_source, structured_json=True)
        action = f"diagnose_and_patch({task.top})"
        model_slug = normalize_cli_model(self._config.planner_model, effort=self._config.effort)
        raw, conv_id, usage, elapsed_s = await self._invoke(
            model=self._config.planner_model,
            prompt=prompt,
            is_planner=True,
            action=action,
            allow_empty=True,
            json_schema=RTL_PATCH_JSON_SCHEMA,
        )
        patched = parse_rtl_patch_response(raw)
        self._record_trace(
            role="planner",
            action=action,
            model=model_slug,
            conversation_id=conv_id,
            attempt=1,
            elapsed_s=elapsed_s,
            status="ok" if patched.strip() else "error",
            usage=usage,
            raw_response=raw,
            extracted_code=patched,
            error=None if patched.strip() else "Antigravity CLI planner returned no valid RTL patch.",
        )
        if not patched.strip():
            return None, usage
        return (task.rtl_files[0], patched, f"AGY CLI ({model_slug}) repair for {bug.trigger_inputs}"), usage


class AntigravityCLIBackend:
    """Standalone agentic backend invoking the Antigravity CLI (`agy`) in headless print mode."""

    def __init__(
        self,
        config: Optional[AGYCLIConfig] = None,
        *,
        runner: SubprocessRunner = _default_subprocess_runner,
        artifact_store: Optional[RunArtifactStore] = None,
    ) -> None:
        self.config = config or AGYCLIConfig()
        self._runner = runner
        self._artifact_store = artifact_store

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
            task_id=task.task_id,
            artifact_store=self._artifact_store,
        )
