"""Design-intent challenges for PR #2 (structured prover, retries, fallback, artifacts).

Each test encodes a requirement stated in a PR #2 docstring or in `AGENTS.md`
that the PR #2 implementation did not meet, written test-first:

- `subagent_prover` "cleans up broken `.lean` files so failed drafts never poison
  global audits" must not delete or clobber a pre-existing proof the run did not
  write (observed in practice as `D lean/TheoremV/Proofs/*/Edge_DUV_to_IR1.lean`).
- Counterexamples must never "trigger false bug reports" (`parse_prover_response`
  docstring); that guarantee must hold for backends returning `ProverResponse`
  objects directly, not only for parsed JSON text.
- `extract_counterexample_from_lean_output` "scopes parsing to the counterexample
  block starting after `found a counterexample`"; without the marker there is no
  block.
- `FallbackAgentBackend` conversation IDs are backend-specific; a primary (SDK)
  conversation ID must never be resumed via `agy --conversation` in the fallback.
- `parse_rtl_patch_response` must "never [return] raw JSON or prose refusals".
- `RunArtifactStore.save_text_artifact` saves artifacts "inside `run_dir`".
"""

from __future__ import annotations

import asyncio
import dataclasses
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional
from unittest.mock import patch

import pytest

from agent.llm_backend import FallbackAgentBackend, TokenUsage, parse_rtl_patch_response
from agent.models import IRNode, ProofEdge, ProverResponse
from agent.run_artifacts import RunArtifactStore
from agent.subagent_prover import extract_counterexample_from_lean_output, prove_edges_parallel
from scripts.verify_phase2 import build_phase2_tasks

REPO_ROOT = Path(__file__).resolve().parent.parent


def _task_and_nodes():
    task = build_phase2_tasks(soundness_cycles=10_000)[0]  # operands a, b : 8-bit
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    return task, duv, ir1


def _module_path(lean_dir: Path, module: str) -> Path:
    return lean_dir.joinpath(*module.split(".")).with_suffix(".lean")


# ---------------------------------------------------------------------------
# 1. A failed prover run must not destroy a proof file it did not create
# ---------------------------------------------------------------------------

_COMMITTED_PROOF = "-- previously kernel-verified, committed edge proof\ntheorem duv_eq_ir1 : True := trivial\n"


class _RaisingSession:
    async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
        raise RuntimeError("HTTP 503 backend unavailable")


class _SorrySession:
    async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
        return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := by sorry\n"), TokenUsage()


class _BuildBrokenSession:
    async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
        return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := by omega\n"), TokenUsage()


@pytest.mark.parametrize(
    "session_cls, expected_status",
    [(_RaisingSession, "error"), (_SorrySession, "error"), (_BuildBrokenSession, "error")],
    ids=["backend-exception-before-write", "forbidden-token-draft", "lake-build-failure-draft"],
)
def test_failed_prover_preserves_preexisting_proof_file(session_cls, expected_status):
    task, duv, ir1 = _task_and_nodes()
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_Preexisting")

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            proof_path = _module_path(ld, edge.lean_module)
            proof_path.parent.mkdir(parents=True)
            proof_path.write_text(_COMMITTED_PROOF, encoding="utf-8")

            failing_build = subprocess.CompletedProcess([], 1, "", "error: unsolved goals")
            with patch("agent.subagent_prover._run_subprocess", return_value=failing_build):
                res, _ = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge], session_cls(), ld, {}, timeout_s=5.0, max_edge_retries=1
                )
            assert res[0].status == expected_status
            assert proof_path.exists(), "failed prover run deleted a proof file it did not create"
            assert proof_path.read_text(encoding="utf-8") == _COMMITTED_PROOF

    asyncio.run(_run())


def test_failed_prover_still_removes_its_own_draft_when_no_prior_file():
    """Sibling contract: drafts the run itself created are still cleaned up."""
    task, duv, ir1 = _task_and_nodes()
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_FreshDraft")

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            res, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], _SorrySession(), ld, {}, timeout_s=5.0
            )
            assert res[0].status == "error"
            assert not _module_path(ld, edge.lean_module).exists()

    asyncio.run(_run())


# ---------------------------------------------------------------------------
# 2. Structured counterexamples from direct `ProverResponse` backends are validated
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "bogus_cex",
    [
        {"bogus": 1},  # wrong operand names
        {"a": 1},  # missing operand
        {"a": 256, "b": 0},  # exceeds 8-bit width
        {"a": -1, "b": 0},  # negative
        {"a": True, "b": 0},  # bool masquerading as int
        {"a": 1, "b": 2, "extra": 3},  # unexpected key
    ],
    ids=["wrong-name", "missing", "overflow", "negative", "bool", "extra-key"],
)
def test_direct_prover_response_with_invalid_counterexample_is_not_a_counterexample(bogus_cex):
    task, duv, ir1 = _task_and_nodes()
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_BogusCex")
    calls: List[Optional[str]] = []

    class BogusCexSession:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            calls.append(feedback)
            return ProverResponse(status="counterexample", counterexample=dict(bogus_cex), summary="bug!"), TokenUsage()

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            res, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], BogusCexSession(), ld, {}, timeout_s=5.0, max_edge_retries=1
            )
            assert res[0].status == "error", f"invalid counterexample {bogus_cex} routed to bug triage"
            assert res[0].counterexample is None
            # The prover gets a retry with feedback explaining the rejection.
            assert len(calls) == 2 and calls[1] and "counterexample" in calls[1].lower()

    asyncio.run(_run())


# ---------------------------------------------------------------------------
# 3. Counterexample extraction requires the bv_decide marker
# ---------------------------------------------------------------------------


def test_extract_counterexample_requires_found_a_counterexample_marker():
    unmarked = (
        "TheoremV/Proofs/Foo/Edge.lean:12:2: error: unsolved goals\n"
        "  a = 3\n"
        "  b = 4\n"
    )
    assert extract_counterexample_from_lean_output(unmarked, ["a", "b"]) is None


def test_unmarked_assignments_in_build_failure_trigger_retry_not_bug_triage():
    task, duv, ir1 = _task_and_nodes()
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_Unmarked")
    attempts: List[int] = []

    class AlwaysDraft:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            attempts.append(attempt)
            return ProverResponse(status="proof", lean_code="theorem duv_eq_ir1 : True := by omega\n"), TokenUsage()

    build_err = subprocess.CompletedProcess([], 1, "", "error: unsolved goals\n  a = 3\n  b = 4\n")

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            with patch("agent.subagent_prover._run_subprocess", return_value=build_err):
                res, _ = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge], AlwaysDraft(), ld, {}, timeout_s=5.0, max_edge_retries=1
                )
            assert res[0].status == "error" and res[0].counterexample is None
            assert attempts == [1, 2]

    asyncio.run(_run())


# ---------------------------------------------------------------------------
# 4. Fallback must not resume a primary-backend conversation ID
# ---------------------------------------------------------------------------


def _fallback_fixture(primary_session: Any, fallback_calls: List[Dict[str, Any]]):
    class RecordingFallbackSession:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            fallback_calls.append({"feedback": feedback, "conversation_id": conversation_id, "attempt": attempt})
            return ProverResponse(status="error", summary="fb", conversation_id="cli-conv-1"), TokenUsage()

    class _CM:
        def __init__(self, sess):
            self._sess = sess

        async def __aenter__(self):
            return self._sess

        async def __aexit__(self, *a):
            return None

    class Primary:
        def open_session(self, task, lean_dir):
            return _CM(primary_session)

    class Fallback:
        def open_session(self, task, lean_dir):
            return _CM(RecordingFallbackSession())

    return FallbackAgentBackend(Primary(), Fallback())


def test_fallback_switch_mid_retry_drops_primary_conversation_id():
    task, duv, ir1 = _task_and_nodes()
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", "E")
    fallback_calls: List[Dict[str, Any]] = []

    class FlakyPrimary:
        def __init__(self):
            self.n = 0

        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            self.n += 1
            if self.n == 1:
                return ProverResponse(status="error", summary="tactic failed", conversation_id="sdk-conv-1"), TokenUsage()
            raise RuntimeError("SDK quota exhausted")

    async def _run():
        fb = _fallback_fixture(FlakyPrimary(), fallback_calls)
        async with fb.open_session(task, REPO_ROOT / "lean") as sess:
            r1, _ = await sess.prove_edge(task, duv, ir1, edge)
            assert r1.conversation_id == "sdk-conv-1"
            await sess.prove_edge(task, duv, ir1, edge, feedback="tactic failed", conversation_id="sdk-conv-1", attempt=2)
            assert sess.using_fallback is True
            # Already in fallback mode: a retry for another edge still carrying the SDK ID.
            await sess.prove_edge(task, duv, ir1, edge, feedback="again", conversation_id="sdk-conv-1", attempt=3)
            # A fallback-issued ID must still be resumable.
            await sess.prove_edge(task, duv, ir1, edge, feedback="again", conversation_id="cli-conv-1", attempt=4)

    asyncio.run(_run())
    assert [c["conversation_id"] for c in fallback_calls] == [None, None, "cli-conv-1"]
    assert [c["feedback"] for c in fallback_calls] == ["tactic failed", "again", "again"]


# ---------------------------------------------------------------------------
# 5. RTL patch parser never returns JSON or prose as RTL
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "raw",
    [
        # Verilog block followed by an unrelated JSON summary block (no `rtl_code` key)
        '```verilog\nmodule m; endmodule\n```\n```json\n{"summary": "fixed the adder"}\n```\n',
        # Structured JSON whose `rtl_code` field is a prose refusal
        json.dumps({"rtl_code": "I'm sorry, I cannot repair this RTL safely.", "summary": "refused"}),
        # Only a JSON block in the whole response
        '```json\n{"a": 173, "b": 222}\n```\n',
    ],
    ids=["trailing-json-block", "prose-in-rtl-code", "json-only"],
)
def test_parse_rtl_patch_response_rejects_json_and_prose(raw):
    out = parse_rtl_patch_response(raw)
    assert out in ("", "module m; endmodule\n"), f"non-RTL returned as patch: {out!r}"
    assert "{" not in out and "sorry" not in out.lower()


def test_parse_rtl_patch_response_keeps_vhdl_and_verilog_patches():
    vhdl = "library ieee;\nuse ieee.std_logic_1164.all;\nentity m is\nend entity;\narchitecture rtl of m is\nbegin\nend architecture;"
    assert parse_rtl_patch_response(json.dumps({"rtl_code": vhdl, "summary": "ok"})) == vhdl + "\n"
    assert parse_rtl_patch_response("```vhdl\n" + vhdl + "\n```\n") == vhdl + "\n"
    assert parse_rtl_patch_response('```verilog\nmodule m; endmodule\n```\n```json\n{"summary": "x"}\n```\n') == (
        "module m; endmodule\n"
    )


# ---------------------------------------------------------------------------
# 6. Run artifacts stay inside the run directory
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("rel_name", ["../escaped.txt", "drafts/../../escaped.txt", "{root}/escaped.txt"])
def test_save_text_artifact_rejects_paths_outside_run_dir(rel_name):
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        store = RunArtifactStore(root / "runs", repo_root=root, run_id="r1")
        with pytest.raises(ValueError):
            store.save_text_artifact(rel_name.format(root=root), "x")
        assert not (root / "runs" / "escaped.txt").exists()
        assert not (root / "escaped.txt").exists()


@pytest.mark.parametrize("run_id", ["../evil", "a/../../evil", "{root}/evil"])
def test_explicit_run_id_cannot_escape_runs_root(run_id):
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        with pytest.raises(ValueError):
            RunArtifactStore(root / "runs", repo_root=root, run_id=run_id.format(root=root))
        assert not (root / "evil").exists()


def test_zero_operand_task_counterexample_dict_is_still_accepted():
    """Validation must not regress the legitimate 0-operand `{}` counterexample."""
    task, duv, ir1 = _task_and_nodes()
    task0 = dataclasses.replace(task, protocol=dataclasses.replace(task.protocol, operand_ports=()))
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_ZeroOp")

    class EmptyCex:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            return ProverResponse(status="counterexample", counterexample={}, summary="0-op"), TokenUsage()

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            res, _ = await prove_edges_parallel(task0, {"DUV": duv, "IR1": ir1}, [edge], EmptyCex(), ld, {}, timeout_s=5.0)
            assert res[0].status == "counterexample" and res[0].counterexample == {}

    asyncio.run(_run())
