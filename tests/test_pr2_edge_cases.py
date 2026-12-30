"""Regression and corner-case tests for PR #2 (structured ProverResponse, retries, CLI runner, artifacts).

Designed to exercise real blind spots not covered by `tests/test_phase2_pipeline.py`:
- Nested 4-backtick / 3-backtick markdown fence parsing in `extract_code_block`.
- Rejecting standalone `#print axioms` command snippets and extra counterexample keys.
- `agy` CLI subprocess `stream-json` lines exceeding asyncio's default 64 KiB readline limit.
- `_extract_json_payload` with NDJSON preamble followed by pretty-printed multi-line JSON.
- `subagent_prover` retry matrix (forbidden token -> retry, axiom audit failure -> retry,
  lake build failure -> counterexample, 0-operand counterexample `{}`, cache restore).
- `extract_counterexample_from_lean_output` noise/blank/hex/incomplete cases.
- `RunArtifactStore` thread-safe concurrent JSONL trace writes and non-git fallback.
- `emit_end_to_end_composition_lean` syntax verified directly by the Lean 4 kernel when available.
"""

from __future__ import annotations

import asyncio
import json
import subprocess
import tempfile
import threading
from pathlib import Path
from typing import Dict, List, Optional, Tuple
from unittest.mock import patch

import pytest

from agent.agy_cli_backend import (
    AGYCLIConfig,
    AntigravityCLIBackend,
    _default_subprocess_runner,
    _extract_cli_error,
    _extract_json_payload,
    build_agy_cli_command,
    parse_agy_cli_output,
)
from agent.llm_backend import (
    FallbackAgentBackend,
    TokenUsage,
    build_prove_edge_prompt,
    extract_code_block,
    parse_lean_module_response,
    parse_prover_response,
    parse_rtl_patch_response,
)
from agent.models import EdgeProofResult, IRNode, ProofEdge, ProverResponse
from agent.orchestrator import emit_end_to_end_composition_lean
from agent.run_artifacts import RunArtifactStore, get_git_metadata
from agent.subagent_prover import extract_counterexample_from_lean_output, prove_edges_parallel
from scripts.verify_phase2 import build_phase2_tasks
from verification.proof_audit import has_lake, lean_env

REPO_ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# 1. Markdown fence scanner & parser hardening bugs
# ---------------------------------------------------------------------------


def test_extract_code_block_handles_4_backtick_outer_fence_around_3_backtick_inner_fence():
    """A 4-backtick outer ```lean fence wrapping a docstring ```lean example must stay closed."""
    inner_lean = (
        "import TheoremV.Ref.ShiftAddMul\n"
        "/-!\n"
        "Example:\n"
        "```lean\n"
        "#eval 1\n"
        "```\n"
        "-/\n"
        "theorem ok : True := trivial\n"
    )
    wrapped = f"````lean\n{inner_lean}````\n"
    assert extract_code_block(wrapped, "lean", strict_lang=True) == inner_lean


def test_extract_code_block_handles_nested_untagged_inner_fence_in_4_backtick_block():
    """An untagged 3-backtick inner block inside a 4-backtick outer fence must not truncate it."""
    inner_lean = (
        "import TheoremV.Ref.ShiftAddMul\n"
        "/-!\n"
        "```\n"
        "raw notes\n"
        "```\n"
        "-/\n"
        "theorem ok : True := trivial\n"
    )
    wrapped = f"````lean\n{inner_lean}````\n"
    assert extract_code_block(wrapped, "lean", strict_lang=True) == inner_lean


def test_parse_prover_response_rejects_standalone_print_axioms_snippet():
    """Standalone `#print axioms Foo.bar` (with no theorem/def/namespace/import) must not overwrite a proof."""
    snippet = "#print axioms TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1"
    raw_json = json.dumps({
        "status": "proof",
        "lean_code": snippet,
        "counterexample": None,
        "summary": "axioms check",
    })
    assert parse_prover_response(raw_json, ["a", "b"]).status == "error"
    assert parse_prover_response(snippet, ["a", "b"]).status == "error"
    assert parse_lean_module_response(raw_json) == ""
    assert parse_lean_module_response(snippet) == ""


def test_parse_prover_response_rejects_extra_unexpected_counterexample_keys():
    """Schema sets `additionalProperties: false`; parser must reject hallucinated operand keys."""
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    raw = json.dumps({
        "status": "counterexample",
        "lean_code": "",
        "counterexample": {"a": 1, "b": 2, "bogus": 99},
        "summary": "extra key",
    })
    resp = parse_prover_response(raw, task.protocol.operand_ports)
    assert resp.status == "error"


# ---------------------------------------------------------------------------
# 2. AGY CLI subprocess runner & JSON payload extraction bugs
# ---------------------------------------------------------------------------


def test_agy_cli_default_subprocess_runner_handles_stream_json_line_over_64kib():
    """asyncio's default StreamReader limit (64 KiB) must not crash on large stream-json lines."""
    big_text = "x" * 120_000
    payload = json.dumps({"event": "result", "conversation_id": "c-big", "result": {"response": big_text}})
    cmd = ["python3", "-c", f"import sys; sys.stdout.write({payload!r} + '\\n'); sys.stdout.flush()"]
    rc, stdout, stderr = asyncio.run(_default_subprocess_runner(cmd, REPO_ROOT, 10.0))
    assert rc == 0, stderr
    text, cid, _ = parse_agy_cli_output(stdout)
    assert cid == "c-big"
    assert len(text) == len(big_text)


def test_extract_json_payload_prefers_multiline_result_over_ndjson_init_line():
    """An NDJSON `init` event followed by a pretty-printed result JSON must return the result object."""
    raw = (
        '{"event":"init","conversation_id":"c-1"}\n'
        + json.dumps({"status": "ERROR", "error": "rate_limit", "response": ""}, indent=2)
    )
    payload = _extract_json_payload(raw)
    assert payload is not None
    assert _extract_cli_error(payload) == "rate_limit"


def test_extract_cli_error_and_parse_output_edge_cases():
    assert _extract_cli_error({"is_error": True, "result": "boom"}) == "boom"
    assert _extract_cli_error({"status": "FAILED"}) == "Antigravity CLI returned status=FAILED"
    assert _extract_cli_error({"finished_reason": "error"}) == "Antigravity CLI finished_reason=error"
    assert _extract_cli_error({"result": {"error": "nested_err"}}) == "nested_err"
    assert _extract_cli_error({"status": "SUCCESS", "response": "ok"}) is None

    assert parse_agy_cli_output("") == ("", None, TokenUsage())
    assert parse_agy_cli_output("plain non-json text") == ("plain non-json text", None, TokenUsage())
    text, cid, usage = parse_agy_cli_output(json.dumps({"conversation_id": "c", "result": {"response": "", "text": "fallback"}}))
    assert text == "" and cid == "c" and usage.total == 0

    cmd = build_agy_cli_command(config=AGYCLIConfig(edge_timeout_s=12.3), model="gemini-4-neon", prompt="-leading-dash")
    assert cmd[-1] == "--print=-leading-dash"
    assert cmd[cmd.index("--print-timeout") + 1] == "13s"


# ---------------------------------------------------------------------------
# 3. Subagent prover retry matrix & 0-operand counterexample bug
# ---------------------------------------------------------------------------


def test_subagent_prover_routes_empty_counterexample_dict_instead_of_retrying():
    """A structured counterexample with `{}` (valid for a 0-operand circuit) must route as counterexample."""
    import dataclasses

    base = build_phase2_tasks(soundness_cycles=10_000)[0]
    task = dataclasses.replace(base, protocol=dataclasses.replace(base.protocol, operand_ports=()))
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_EmptyCex")

    class EmptyCexSession:
        def __init__(self) -> None:
            self.calls = 0

        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            self.calls += 1
            return ProverResponse(status="counterexample", counterexample={}, summary="0-op mismatch"), TokenUsage(input_tokens=5)

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            sess = EmptyCexSession()
            results, usage = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], sess, ld, {}, timeout_s=5.0, max_edge_retries=2
            )
            assert results[0].status == "counterexample"
            assert results[0].counterexample == {}
            assert results[0].attempts == 1
            assert sess.calls == 1
            assert usage.input_tokens == 5

    asyncio.run(_run())


def test_subagent_prover_retry_matrix_sorry_axiom_cex_and_cache_restore():
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()

            # (a) sorry on attempt 1 -> unlinked -> retried with forbidden-token feedback -> proved on attempt 2
            edge_a = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_SorryRetry")
            seen_a: List[Optional[str]] = []

            class SorryThenOk:
                async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
                    seen_a.append(feedback)
                    if attempt == 1:
                        return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := by sorry\n"), TokenUsage(input_tokens=3)
                    return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := trivial\n"), TokenUsage(input_tokens=4)

            def ok_build_and_audit(cmd, cwd, timeout_s):
                if cmd[1] == "build":
                    return subprocess.CompletedProcess(cmd, 0, "", "")
                return subprocess.CompletedProcess(cmd, 0, f"'{edge_a.lean_module}.{edge_a.theorem_name}' depends on axioms: [propext]\n", "")

            with patch("agent.subagent_prover._run_subprocess", side_effect=ok_build_and_audit):
                res_a, u_a = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge_a], SorryThenOk(), ld, {}, timeout_s=5.0, max_edge_retries=2
                )
            assert res_a[0].status == "proved" and res_a[0].attempts == 2 and u_a.input_tokens == 7
            assert seen_a[0] is None and seen_a[1] and "Forbidden Lean token" in seen_a[1]

            # (b) axiom audit failure on attempt 1 -> retried with audit feedback -> proved on attempt 2
            edge_b = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_AxiomRetry")
            audit_n = {"n": 0}
            seen_b: List[Optional[str]] = []

            class AxiomRetry:
                async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
                    seen_b.append(feedback)
                    return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := trivial\n"), TokenUsage(input_tokens=2)

            def bad_then_good_audit(cmd, cwd, timeout_s):
                if cmd[1] == "build":
                    return subprocess.CompletedProcess(cmd, 0, "", "")
                audit_n["n"] += 1
                if audit_n["n"] == 1:
                    return subprocess.CompletedProcess(cmd, 0, f"'{edge_b.lean_module}.{edge_b.theorem_name}' depends on axioms: [Lean.ofReduceBool]\n", "")
                return subprocess.CompletedProcess(cmd, 0, f"'{edge_b.lean_module}.{edge_b.theorem_name}' depends on axioms: [propext]\n", "")

            with patch("agent.subagent_prover._run_subprocess", side_effect=bad_then_good_audit):
                res_b, u_b = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge_b], AxiomRetry(), ld, {}, timeout_s=5.0, max_edge_retries=2
                )
            assert res_b[0].status == "proved" and res_b[0].attempts == 2 and u_b.input_tokens == 4
            assert seen_b[1] and "Axiom audit failed" in seen_b[1]

            # (c) lake build fails attempt 1 -> attempt 2 reports counterexample -> file cleaned up
            edge_c = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_BuildThenCex")

            class BuildFailThenCex:
                async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
                    if attempt == 1:
                        return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := by omega\n"), TokenUsage(input_tokens=5)
                    return ProverResponse(status="counterexample", counterexample={"a": 0xAD, "b": 0xDE}, summary="real bug"), TokenUsage(input_tokens=6)

            with patch("agent.subagent_prover._run_subprocess", return_value=subprocess.CompletedProcess([], 1, "", "error: unsolved goals")):
                res_c, u_c = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge_c], BuildFailThenCex(), ld, {}, timeout_s=5.0, max_edge_retries=2
                )
            assert res_c[0].status == "counterexample" and res_c[0].attempts == 2 and u_c.input_tokens == 11
            assert not ld.joinpath(*edge_c.lean_module.split(".")).with_suffix(".lean").exists()

            # (d) cache hit restores missing .lean file without invoking prover
            edge_d = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_Cached", fingerprint="fp-restore")
            cache_d: Dict[str, EdgeProofResult] = {
                "fp-restore": EdgeProofResult(
                    edge_key=edge_d.edge_key,
                    status="proved",
                    proof_code="theorem duv_eq_ir1 : True := trivial\n",
                    theorem_name=edge_d.theorem_name,
                    lean_module=edge_d.lean_module,
                )
            }

            class NeverCalled:
                async def prove_edge(self, *args, **kwargs):
                    raise AssertionError("Cache hit must not invoke prove_edge")

            res_d, u_d = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge_d], NeverCalled(), ld, cache_d, timeout_s=5.0
            )
            restored_path = ld.joinpath(*edge_d.lean_module.split(".")).with_suffix(".lean")
            assert res_d[0].status == "proved" and res_d[0].reused is True and u_d.total == 0
            assert restored_path.exists() and "theorem duv_eq_ir1" in restored_path.read_text(encoding="utf-8")

    asyncio.run(_run())


# ---------------------------------------------------------------------------
# 4. Counterexample extraction corner cases
# ---------------------------------------------------------------------------


def test_extract_counterexample_from_lean_output_corner_cases():
    noisy = (
        "note: previous value a = 999\n"
        "The prover found a counterexample, consider the following assignment:\n"
        "\n"
        "  in_a := 0xAD#8\n"
        "  acc = 12#16\n"
        "  in_b = 222#8\n"
        "trailing prose\n"
        "  a = 0\n"
        "  b = 0\n"
    )
    assert extract_counterexample_from_lean_output(noisy, ["a", "b"]) == {"a": 0xAD, "b": 222}

    incomplete = (
        "The prover found a counterexample:\n"
        "  a = 10#8\n"
    )
    assert extract_counterexample_from_lean_output(incomplete, ["a", "b"]) is None
    assert extract_counterexample_from_lean_output("a = 1\nb = 2\n", []) is None


# ---------------------------------------------------------------------------
# 5. RunArtifactStore concurrency & non-git metadata
# ---------------------------------------------------------------------------


def test_run_artifact_store_concurrent_traces_and_non_git_metadata():
    from agent.models import AgentCallTrace

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        sha, dirty = get_git_metadata(root)
        assert sha == "unknown" and dirty is False

        store = RunArtifactStore(root / "runs", repo_root=root, run_id="conc_test")
        saved = store.save_text_artifact("drafts/failed/edge.lean", "-- draft\n")
        assert saved.exists() and saved.read_text(encoding="utf-8") == "-- draft\n"

        def _worker(tid: int) -> None:
            for i in range(10):
                store.record_trace(
                    AgentCallTrace(
                        timestamp="2026-01-01T00:00:00+00:00",
                        task_id="t",
                        role="prover",
                        action=f"prove_{tid}_{i}",
                        model="gemini-helium",
                        conversation_id=f"c-{tid}",
                        attempt=i + 1,
                        elapsed_s=0.1,
                        status="ok",
                    )
                )

        threads = [threading.Thread(target=_worker, args=(k,)) for k in range(5)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()

        lines = store.traces_path.read_text(encoding="utf-8").splitlines()
        assert len(lines) == 50
        parsed = [json.loads(ln) for ln in lines]
        assert len({p["action"] for p in parsed}) == 50


# ---------------------------------------------------------------------------
# 6. FallbackAgentBackend does not swallow CancelledError
# ---------------------------------------------------------------------------


def test_fallback_backend_does_not_swallow_cancelled_error():
    class CancelSession:
        async def prove_edge(self, *args, **kwargs):
            raise asyncio.CancelledError()

    class CancelBackend:
        def open_session(self, task, lean_dir):
            class CM:
                async def __aenter__(self):
                    return CancelSession()

                async def __aexit__(self, *a):
                    return None

            return CM()

    class ShouldNotOpen:
        def open_session(self, task, lean_dir):
            raise AssertionError("Fallback must not open on CancelledError")

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", "D", "D", "eval")
    ref = IRNode("REF", "ref", "R", "R", "eval")
    edge = ProofEdge("DUV", "REF", "duv_eq_ref", "E")

    async def _run():
        fb = FallbackAgentBackend(CancelBackend(), ShouldNotOpen())
        async with fb.open_session(task, REPO_ROOT / "lean") as sess:
            with pytest.raises(asyncio.CancelledError):
                await sess.prove_edge(task, duv, ref, edge)
            assert sess.using_fallback is False

    asyncio.run(_run())


# ---------------------------------------------------------------------------
# 7. Lean 4 kernel typecheck of emitted Eq.trans composition (1..4 edges)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not has_lake(), reason="Lean 4 (`lake`) not installed")
def test_emit_end_to_end_composition_typechecks_in_lean_for_1_to_4_edges():
    """Verify the exact `Eq.trans` expression emitted for 1-, 2-, 3-, and 4-edge chains typechecks."""
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    node_pool = [
        IRNode("DUV", "duv", "M.DUV", "M.DUV", "eval"),
        IRNode("IR_sub_4", "spec_ir", "M.IR_sub_4", "M.IR_sub_4", "eval"),
        IRNode("IR_sub_3", "spec_ir", "M.IR_sub_3", "M.IR_sub_3", "eval"),
        IRNode("IR1", "temporal_ir", "M.IR1", "M.IR1", "eval"),
        IRNode("REF", "ref", "M.REF", "M.REF", "eval"),
    ]

    exact_lines: List[str] = []
    for k in (1, 2, 3, 4):
        chain = [node_pool[0], *node_pool[1:k], node_pool[-1]]
        edges = [
            ProofEdge(a.node_id, b.node_id, f"{a.node_id.lower()}_eq_{b.node_id.lower()}", f"M.E_{a.node_id}_{b.node_id}")
            for a, b in zip(chain[:-1], chain[1:])
        ]
        _, _, code = emit_end_to_end_composition_lean(task, chain, edges)
        exact_line = next(ln.strip() for ln in code.splitlines() if ln.strip().startswith("exact "))
        exact_lines.append(exact_line)

    lean_src_lines = [
        "theorem t1 (a b : Nat) (h0 : a = b) : a = b := by",
        f"  {exact_lines[0]}",
        "theorem t2 (a b c : Nat) (h0 : a = b) (h1 : b = c) : a = c := by",
        f"  {exact_lines[1]}",
        "theorem t3 (a b c d : Nat) (h0 : a = b) (h1 : b = c) (h2 : c = d) : a = d := by",
        f"  {exact_lines[2]}",
        "theorem t4 (a b c d e : Nat) (h0 : a = b) (h1 : b = c) (h2 : c = d) (h3 : d = e) : a = e := by",
        f"  {exact_lines[3]}",
        "",
    ]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write("\n".join(lean_src_lines))
        tmp_path = Path(tf.name)
    try:
        res = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=REPO_ROOT / "lean",
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=60.0,
        )
        assert res.returncode == 0, f"Lean rejected emitted Eq.trans:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    finally:
        tmp_path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# 6. Structured response candidate validation & compact continuation retries
# ---------------------------------------------------------------------------


def test_parse_prover_response_ignores_trailing_unrelated_status_dict():
    """An unrelated trailing dict like `{"status": "ok"}` must not shadow a valid ProverResponse."""
    valid_lean = "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n"
    proof_json = json.dumps({
        "status": "proof",
        "lean_code": valid_lean,
        "counterexample": None,
        "summary": "proved cleanly",
    })
    raw = (
        "Testing in /tmp/Edge.lean...\n"
        + proof_json
        + '\nTool exit summary: {"status": "ok", "exit_code": 0}\n'
    )
    resp = parse_prover_response(raw, ["a", "b"], conversation_id="conv-1")
    assert resp.status == "proof"
    assert resp.lean_code == valid_lean
    assert resp.conversation_id == "conv-1"


def test_parse_prover_response_guardrail_later_schema_verdict_overrides_earlier_draft():
    """Guardrail: a later schema-matching error/invalid-cex verdict must NOT resurrect an earlier draft."""
    draft_lean = "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n"
    earlier_draft = json.dumps({
        "status": "proof",
        "lean_code": draft_lean,
        "counterexample": None,
        "summary": "draft 1",
    })
    later_error = json.dumps({
        "status": "error",
        "lean_code": "",
        "counterexample": None,
        "summary": "tactic failed on final check",
    })
    resp_err = parse_prover_response(earlier_draft + "\n" + later_error, ["a", "b"])
    assert resp_err.status == "error"
    assert "tactic failed" in resp_err.summary

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    later_bad_cex = json.dumps({
        "status": "counterexample",
        "lean_code": "",
        "counterexample": {"a": 999, "b": 0},
        "summary": "out of range witness",
    })
    resp_cex = parse_prover_response(earlier_draft + "\n" + later_bad_cex, task.protocol.operand_ports)
    assert resp_cex.status == "error"
    assert "invalid counterexample" in resp_cex.summary.lower()


def test_parse_lean_and_rtl_responses_ignore_unrelated_trailing_dicts():
    """Unrelated trailing dicts with null/non-string `lean_code` or `rtl_code` must not shadow valid payloads."""
    ir_json = json.dumps({"lean_code": "namespace IR1\ndef eval := 0\nend IR1", "summary": "ok"})
    raw_ir = ir_json + '\n{"lean_code": null, "tool": "check"}\n'
    assert parse_lean_module_response(raw_ir) == "namespace IR1\ndef eval := 0\nend IR1\n"

    rtl_json = json.dumps({"rtl_code": "module fixed; endmodule", "summary": "patched"})
    raw_rtl = rtl_json + '\n{"rtl_code": null, "tool": "verilator"}\n'
    assert parse_rtl_patch_response(raw_rtl) == "module fixed; endmodule\n"


def test_build_prove_edge_prompt_continuation_omits_full_sources_but_keeps_contract():
    """Continuation retries on an existing conversation must stay compact while keeping feedback & schema."""
    lhs_body = "namespace LHS\n-- " + ("X" * 2000) + "\ndef eval := 0\nend LHS\n"
    rhs_body = "namespace RHS\n-- " + ("Y" * 2000) + "\ndef eval := 0\nend RHS\n"
    lhs = IRNode("DUV", "duv", "M.DUV", "M.DUV", "eval", lean_code=lhs_body)
    rhs = IRNode("IR1", "temporal_ir", "M.IR1", "M.IR1", "eval", lean_code=rhs_body)
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", "M.Edge_DUV_to_IR1")

    full_prompt = build_prove_edge_prompt(
        lhs, rhs, edge, operand_names=["a", "b"], structured_json=True, is_continuation=False
    )
    assert lhs_body in full_prompt and rhs_body in full_prompt

    cont_prompt = build_prove_edge_prompt(
        lhs,
        rhs,
        edge,
        operand_names=["a", "b"],
        feedback="type mismatch at line 42",
        structured_json=True,
        is_continuation=True,
    )
    assert lhs_body not in cont_prompt
    assert rhs_body not in cont_prompt
    assert "type mismatch at line 42" in cont_prompt
    assert edge.lean_module in cont_prompt
    assert edge.theorem_name in cont_prompt
    assert "Return ONLY a JSON object" in cont_prompt


def test_agy_cli_backend_uses_compact_continuation_prompt_on_retry():
    """`AntigravityCLIBackend.prove_edge` sends full sources on attempt 1 and a compact prompt when resuming `conversation_id`."""
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    lhs_body = "namespace DUV\n-- " + ("A" * 1500) + "\ndef eval := 0\nend DUV\n"
    rhs_body = "namespace IR1\n-- " + ("B" * 1500) + "\ndef eval := 0\nend IR1\n"
    lhs = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval", lean_code=lhs_body)
    rhs = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval", lean_code=rhs_body)
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    captured_prompts: List[str] = []

    async def fake_runner(cmd: List[str], cwd: Path, timeout_s: float) -> Tuple[int, str, str]:
        print_arg = next(arg for arg in cmd if arg.startswith("--print="))
        captured_prompts.append(print_arg[len("--print="):])
        payload = json.dumps({
            "event": "result",
            "conversation_id": "conv-prover-1",
            "result": {
                "response": json.dumps({
                    "status": "proof",
                    "lean_code": "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n",
                    "counterexample": None,
                    "summary": "ok",
                }),
                "usage": {"input_tokens": 10, "output_tokens": 5},
            },
        })
        return 0, payload + "\n", ""

    async def _run():
        backend = AntigravityCLIBackend(config=AGYCLIConfig(), runner=fake_runner)
        async with backend.open_session(task, REPO_ROOT / "lean") as session:
            await session.prove_edge(task, lhs, rhs, edge, attempt=1)
            await session.prove_edge(
                task, lhs, rhs, edge, feedback="lake build failed: unknown tactic", conversation_id="conv-prover-1", attempt=2
            )

    asyncio.run(_run())
    assert len(captured_prompts) == 2
    assert lhs_body in captured_prompts[0] and rhs_body in captured_prompts[0]
    assert lhs_body not in captured_prompts[1] and rhs_body not in captured_prompts[1]
    assert "unknown tactic" in captured_prompts[1]


def test_parse_responses_respect_document_order_between_fenced_and_unfenced_json():
    """Later unfenced schema-matching verdicts/payloads must override earlier fenced JSON drafts."""
    draft_lean = "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n"
    fenced_proof = "```json\n" + json.dumps({
        "status": "proof",
        "lean_code": draft_lean,
        "counterexample": None,
        "summary": "draft 1",
    }) + "\n```"

    later_error = json.dumps({
        "status": "error",
        "lean_code": "",
        "counterexample": None,
        "summary": "tactic failed on final check",
    })
    resp_err = parse_prover_response(fenced_proof + "\n" + later_error, ["a", "b"])
    assert resp_err.status == "error"
    assert "tactic failed" in resp_err.summary

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    later_bad_cex = json.dumps({
        "status": "counterexample",
        "lean_code": "",
        "counterexample": {"a": 999, "b": 0},
        "summary": "out of range witness",
    })
    resp_cex = parse_prover_response(fenced_proof + "\n" + later_bad_cex, task.protocol.operand_ports)
    assert resp_cex.status == "error"
    assert "invalid counterexample" in resp_cex.summary.lower()

    later_proof = json.dumps({
        "status": "proof",
        "lean_code": draft_lean,
        "counterexample": None,
        "summary": "fixed final proof",
    })
    resp_ok = parse_prover_response(fenced_proof + "\n" + later_proof, ["a", "b"])
    assert resp_ok.status == "proof"
    assert resp_ok.summary == "fixed final proof"

    fenced_ir = "```json\n" + json.dumps({"lean_code": "namespace IR1\ndef eval := 1\nend IR1", "summary": "v1"}) + "\n```"
    unfenced_ir = json.dumps({"lean_code": "namespace IR1\ndef eval := 0\nend IR1", "summary": "v2"})
    assert parse_lean_module_response(fenced_ir + "\n" + unfenced_ir) == "namespace IR1\ndef eval := 0\nend IR1\n"

    fenced_rtl = "```json\n" + json.dumps({"rtl_code": "module buggy; endmodule", "summary": "v1"}) + "\n```"
    unfenced_rtl = json.dumps({"rtl_code": "module fixed; endmodule", "summary": "v2"})
    assert parse_rtl_patch_response(fenced_rtl + "\n" + unfenced_rtl) == "module fixed; endmodule\n"


def test_parse_responses_reject_trailing_non_schema_empty_and_non_code_dicts():
    """Trailing non-schema dicts and empty/non-code payload strings must not shadow valid outputs."""
    valid_lean = "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n"
    proof_json = json.dumps({
        "status": "proof",
        "lean_code": valid_lean,
        "counterexample": None,
        "summary": "proved cleanly",
    })
    for trailing in (
        '{"status": "error", "exit_code": 1, "tool": "rm"}',
        '{"status": "proof", "exit_code": 0}',
    ):
        resp = parse_prover_response(proof_json + "\n" + trailing, ["a", "b"])
        assert resp.status == "proof"
        assert resp.summary == "proved cleanly"

    ir_json = json.dumps({"lean_code": "namespace IR1\ndef eval := 0\nend IR1", "summary": "ok"})
    for trailing in (
        '{"lean_code": "", "tool": "check"}',
        '{"lean_code": "error: syntax error at line 1", "tool": "check"}',
        '{"lean_code": "", "summary": "failed"}',
    ):
        assert parse_lean_module_response(ir_json + "\n" + trailing) == "namespace IR1\ndef eval := 0\nend IR1\n"

    rtl_json = json.dumps({"rtl_code": "module fixed; endmodule", "summary": "patched"})
    for trailing in (
        '{"rtl_code": "", "tool": "verilator"}',
        '{"rtl_code": "none", "tool": "verilator"}',
        '{"rtl_code": "", "summary": "failed"}',
    ):
        assert parse_rtl_patch_response(rtl_json + "\n" + trailing) == "module fixed; endmodule\n"


def test_parse_prover_response_ignores_json_inside_lean_code_fence():
    """Docstring JSON examples inside a ```lean``` block must not be parsed as prover verdicts."""
    lean_with_doc_json = (
        "import TheoremV.Ref.ShiftAddMul\n"
        '/-! Example witness: {"status": "counterexample", "lean_code": "", "counterexample": {"a": 1, "b": 2}, "summary": "doc"} -/\n'
        "theorem duv_eq_ir1 : True := trivial\n"
    )
    raw = "```lean\n" + lean_with_doc_json + "```\n"
    resp = parse_prover_response(raw, ["a", "b"])
    assert resp.status == "proof"
    assert resp.lean_code == lean_with_doc_json


def test_agy_cli_backend_empty_conversation_id_keeps_full_sources():
    """Empty `conversation_id=''` omits `--conversation`, so it must send full LHS/RHS sources."""
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    lhs_body = "namespace DUV\ndef eval := 0\nend DUV\n"
    rhs_body = "namespace IR1\ndef eval := 0\nend IR1\n"
    lhs = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval", lean_code=lhs_body)
    rhs = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval", lean_code=rhs_body)
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    captured_cmds: List[List[str]] = []

    async def fake_runner(cmd: List[str], cwd: Path, timeout_s: float) -> Tuple[int, str, str]:
        captured_cmds.append(cmd)
        payload = json.dumps({
            "event": "result",
            "conversation_id": "conv-new",
            "result": {
                "response": json.dumps({
                    "status": "proof",
                    "lean_code": "import TheoremV.Ref.ShiftAddMul\ntheorem duv_eq_ir1 : True := trivial\n",
                    "counterexample": None,
                    "summary": "ok",
                }),
                "usage": {"input_tokens": 1, "output_tokens": 1},
            },
        })
        return 0, payload + "\n", ""

    async def _run():
        backend = AntigravityCLIBackend(config=AGYCLIConfig(), runner=fake_runner)
        async with backend.open_session(task, REPO_ROOT / "lean") as session:
            await session.prove_edge(task, lhs, rhs, edge, feedback="err", conversation_id="", attempt=2)

    asyncio.run(_run())
    cmd = captured_cmds[0]
    assert "--conversation" not in cmd
    prompt = next(arg for arg in cmd if arg.startswith("--print="))[len("--print="):]
    assert lhs_body in prompt and rhs_body in prompt
    assert "already provided earlier in this conversation" not in prompt

