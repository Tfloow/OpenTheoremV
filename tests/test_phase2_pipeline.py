"""Unit & integration tests for Phase 2 Speculated IR prover, bug replay, and sby baseline."""

from __future__ import annotations

from pathlib import Path

from agent.diff_filter import generate_operand_samples
from agent.models import IRNode, ProofEdge, content_fingerprint
from agent.orchestrator import emit_duv_wrapper_lean, emit_end_to_end_composition_lean
from agent.subagent_prover import extract_counterexample_from_lean_output
from scripts.verify_phase2 import build_phase2_tasks
from verification.bug_replay import build_transaction_vectors, confirm_bug_in_sim
from verification.ref_translator import PortSpec
from verification.sby_baseline import run_sby_bmc

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_generate_operand_samples_includes_corners_and_respects_count():
    specs = (PortSpec("a", 8), PortSpec("b", 8))
    samples = generate_operand_samples(specs, num_samples=256, seed=42)
    assert len(samples) == 256
    assert {"a": 0, "b": 0} in samples
    assert {"a": 255, "b": 255} in samples
    # Injected rare bug (0xAD, 0xDE) should escape shallow 256-sample random filter
    assert {"a": 0xAD, "b": 0xDE} not in samples


def test_extract_counterexample_from_bv_decide_output():
    sample_err = (
        "The prover found a counterexample, consider the following assignment:\n"
        "a = 0xad#8\n"
        "b = 0xde#8\n"
    )
    cex = extract_counterexample_from_lean_output(sample_err, ["a", "b"])
    assert cex == {"a": 0xAD, "b": 0xDE}


def test_emit_duv_wrapper_and_end_to_end_composition():
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    wrapper = emit_duv_wrapper_lean(task)
    assert "def runSteps" in wrapper
    assert "def eval (inp : TheoremV.Ref.ShiftAddMul.Input)" in wrapper

    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    edges = [
        ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1"),
        ProofEdge("IR1", "REF", "ir1_eq_ref", f"{task.proof_namespace}.Edge_IR1_to_REF"),
    ]
    mod, thm, code = emit_end_to_end_composition_lean(task, [duv, ir1, ref], edges)
    assert mod == f"{task.proof_namespace}.EndToEnd"
    assert thm == f"{task.proof_namespace}.EndToEnd.duv_equiv_ref"
    assert "Eq.trans h0 h1" in code
    assert f"#print axioms {thm}" in code


def test_fingerprint_changes_only_for_modified_side():
    fp_ir_ref_before = content_fingerprint("ir_v1", "ref_v1")
    fp_ir_ref_after = content_fingerprint("ir_v1", "ref_v1")
    fp_duv_ir_before = content_fingerprint("duv_buggy", "ir_v1")
    fp_duv_ir_after = content_fingerprint("duv_fixed", "ir_v1")
    assert fp_ir_ref_before == fp_ir_ref_after
    assert fp_duv_ir_before != fp_duv_ir_after


def test_cocotb_bug_confirmation_reproduces_injected_bug_and_accepts_clean_rtl():
    tasks = build_phase2_tasks(soundness_cycles=10_000)
    clean_task = tasks[0]
    buggy_task = tasks[3]

    # Triggering input (0xAD, 0xDE) MUST be confirmed on unmodified buggy RTL via cocotb + Verilator
    bug_res = confirm_bug_in_sim(buggy_task, {"a": 0xAD, "b": 0xDE})
    assert bug_res.confirmed is True
    assert bug_res.simulator == "verilator"
    assert bug_res.ref_outputs == {"product": (0xAD * 0xDE) & 0xFFFF}
    assert bug_res.rtl_outputs == {"product": ((0xAD * 0xDE) & 0xFFFF) ^ 1}
    assert bug_res.repro_script is not None

    # Same input on clean RTL must NOT report a bug
    clean_res = confirm_bug_in_sim(clean_task, {"a": 0xAD, "b": 0xDE})
    assert clean_res.confirmed is False
    assert clean_res.rtl_outputs == clean_res.ref_outputs


def test_sby_baseline_non_vacuous_at_depth_13():
    miter = """
module miter_mul_unit (
    input logic clk,
    input logic [7:0] a_in,
    input logic [7:0] b_in
);
    logic rst, start, done;
    logic [15:0] product;
    logic [3:0] cyc = 0;
    logic [7:0] a_hold, b_hold;
    assign rst   = (cyc < 2);
    assign start = (cyc == 2);
    shift_add_mul dut (.clk(clk), .rst(rst), .start(start), .a(a_hold), .b(b_hold), .done(done), .product(product));
    always_ff @(posedge clk) begin
        if (cyc == 0) begin a_hold <= a_in; b_hold <= b_in; end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
        end
    end
endmodule
"""
    res = run_sby_bmc(
        name="unit_mul",
        rtl_files=[REPO_ROOT / "benchmarks/phase2/shift_add_mul.v"],
        miter_sv=miter,
        miter_top="miter_mul_unit",
        depth=13,
        timeout_s=30.0,
    )
    assert res.status == "PASS", res.detail

    # Sanity check: depth=13 must actually execute the assertion at cyc == 11 (step 12)
    fail_miter = miter.replace("assert(done == 1'b1);", "assert(1'b0);")
    fail_res = run_sby_bmc(
        name="unit_mul_non_vacuous",
        rtl_files=[REPO_ROOT / "benchmarks/phase2/shift_add_mul.v"],
        miter_sv=fail_miter,
        miter_top="miter_mul_unit",
        depth=13,
        timeout_s=30.0,
    )
    assert fail_res.status == "FAIL", fail_res.detail


def test_extract_code_block_strips_language_tag():
    from agent.llm_backend import extract_code_block

    raw = "Here is the fix:\n```verilog\nmodule m();\nendmodule\n```\n"
    assert extract_code_block(raw, "") == "module m();\nendmodule\n"


def test_agy_config_and_local_agent_config_defaults():
    from google.antigravity import BuiltinTools
    from agent.agy_backend import (
        AGYConfig,
        DEFAULT_PLANNER_MODEL,
        DEFAULT_PROVER_MODEL,
        build_local_agent_config,
    )

    cfg = AGYConfig()
    assert cfg.planner_model == "gemini-4-neon" == DEFAULT_PLANNER_MODEL
    assert cfg.prover_model == "gemini-helium" == DEFAULT_PROVER_MODEL

    local_cfg = build_local_agent_config(
        agy_config=cfg,
        model=cfg.planner_model,
        system_instructions="test",
        lean_dir=REPO_ROOT / "lean",
        max_model_calls=12,
    )
    assert local_cfg.model == "gemini-4-neon"
    assert local_cfg.budget_config is not None
    assert local_cfg.budget_config.max_model_calls == 12
    assert local_cfg.capabilities.enable_subagents is False
    enabled = set(local_cfg.capabilities.enabled_tools or [])
    assert BuiltinTools.VIEW_FILE in enabled
    assert BuiltinTools.EDIT_FILE not in enabled
    assert BuiltinTools.CREATE_FILE not in enabled
    assert BuiltinTools.RUN_COMMAND not in enabled


def test_agy_backend_persistent_planner_and_isolated_prover_sessions():
    import asyncio
    from google.antigravity import LocalAgentConfig, UsageMetadata
    from agent.agy_backend import AGYConfig, AntigravitySDKBackend

    created_configs: list[LocalAgentConfig] = []
    chat_counts: dict[int, int] = {}

    class FakeResponse:
        def __init__(self, body: str, usage: UsageMetadata) -> None:
            self._body = body
            self.usage_metadata = usage

        async def text(self) -> str:
            return self._body

    class FakeAgent:
        def __init__(self, cfg: LocalAgentConfig) -> None:
            self.idx = len(created_configs)
            created_configs.append(cfg)
            chat_counts[self.idx] = 0

        async def __aenter__(self) -> "FakeAgent":
            return self

        async def __aexit__(self, exc_type, exc, tb) -> None:
            return None

        async def chat(self, prompt: str) -> FakeResponse:
            chat_counts[self.idx] += 1
            return FakeResponse(
                "```lean\ntheorem t : True := trivial\n```",
                UsageMetadata(
                    prompt_token_count=100,
                    candidates_token_count=40,
                    thoughts_token_count=25,
                    cached_content_token_count=10,
                ),
            )

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    backend = AntigravitySDKBackend(AGYConfig(), agent_factory=FakeAgent)

    async def _exercise():
        async with backend.open_session(task, REPO_ROOT / "lean") as session:
            irs, u1 = await session.propose_ir_chain(task, duv, ref)
            chain = [duv, *irs, ref]
            edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")
            _, u2 = await session.revise_ir(task, chain, edge, "mismatch")
            code, u3 = await session.prove_edge(task, duv, irs[0], edge)
            return u1, u2, u3, code

    u1, u2, u3, code = asyncio.run(_exercise())
    assert len(created_configs) == 2
    assert created_configs[0].model == "gemini-4-neon"
    assert created_configs[1].model == "gemini-helium"
    # Planner session (idx 0) was reused across propose + revise; prover (idx 1) was isolated
    assert chat_counts[0] == 2
    assert chat_counts[1] == 1
    assert u1.input_tokens == 100 and u1.output_tokens == 40 and u1.thought_tokens == 25 and u1.cached_tokens == 10
    assert u1.total == 165
    assert u2.total == 165 and u3.total == 165
    assert code.status == "proof"
    assert code.lean_code == "theorem t : True := trivial\n"


def test_agy_check_lean_candidate_tool_rejects_sorry_and_accepts_valid_lean():
    import json
    from unittest.mock import patch
    from agent.agy_backend import make_check_lean_candidate_tool
    from verification.proof_audit import has_lake

    tool = make_check_lean_candidate_tool(REPO_ROOT / "lean", timeout_s=30.0)
    bad = json.loads(tool("theorem bad : True := by sorry\n"))
    assert bad["ok"] is False
    assert bad["forbidden_hits"]

    with patch("agent.agy_backend.subprocess.run", side_effect=FileNotFoundError("lake")):
        missing = json.loads(tool("theorem ok : True := trivial\n#print axioms ok\n"))
        assert missing["ok"] is False
        assert "lake" in missing["stderr"].lower()

    if has_lake():
        good = json.loads(tool("theorem ok : True := trivial\n#print axioms ok\n"))
        assert good["ok"] is True, good
        assert good["audited_theorems"] == {"ok": []}
        assert good["disallowed_axioms"] == {}

        # Regression test: helper theorems + #print axioms on main theorem must pass
        with_helper = json.loads(
            tool("private theorem helper : True := trivial\ntheorem main_thm : True := helper\n#print axioms main_thm\n")
        )
        assert with_helper["ok"] is True, with_helper
        assert with_helper["audited_theorems"] == {"main_thm": []}
        assert with_helper["disallowed_axioms"] == {}


def test_extract_code_block_picks_final_block_and_handles_empty():
    from agent.llm_backend import extract_code_block

    multi = (
        "Draft:\n```lean\ntheorem draft : True := by sorry\n```\n"
        "Final:\n```lean\ntheorem final_ok : True := trivial\n#print axioms final_ok\n```\n"
    )
    assert extract_code_block(multi, "lean") == "theorem final_ok : True := trivial\n#print axioms final_ok\n"
    assert extract_code_block("", "lean") == ""
    assert extract_code_block("   \n\t ", "") == ""


def test_build_prove_edge_prompt_requires_namespace_and_qualified_axioms():
    from agent.llm_backend import build_prove_edge_prompt

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval", "def eval := 1")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval", "def eval := 1")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    prompt = build_prove_edge_prompt(duv, ir1, edge, mention_check_tool=True)
    assert f"namespace {edge.lean_module}" in prompt
    assert f"end {edge.lean_module}" in prompt
    assert f"#print axioms {edge.lean_module}.{edge.theorem_name}" in prompt


def test_agy_session_cancels_on_timeout_handles_budget_stop_and_cleans_save_dir():
    import asyncio
    import pytest
    from google.antigravity import LocalAgentConfig
    from google.antigravity.types import StopReason
    from agent.agy_backend import AGYConfig, AntigravitySDKBackend
    from agent.models import BugConfirmationResult

    cancel_called = [False]
    seen_save_dirs: list[Path] = []
    mode = ["slow"]

    class FakeResp:
        def __init__(self, body: str = "", stop_reason=None, delay: float = 0.0) -> None:
            self._body = body
            self.stop_reason = stop_reason
            self._delay = delay
            self.usage_metadata = None

        async def text(self) -> str:
            if self._delay:
                await asyncio.sleep(self._delay)
            return self._body

        async def cancel(self) -> None:
            cancel_called[0] = True

    class FakeAgent:
        def __init__(self, cfg: LocalAgentConfig) -> None:
            assert cfg.save_dir is not None
            seen_save_dirs.append(Path(cfg.save_dir))

        async def __aenter__(self):
            return self

        async def __aexit__(self, *a):
            return None

        async def chat(self, prompt: str):
            if mode[0] == "slow":
                return FakeResp(delay=2.0)
            if mode[0] == "empty":
                return FakeResp(body="", stop_reason=None)
            return FakeResp(body="```lean\ndraft\n```", stop_reason=StopReason.MAX_MODEL_CALLS_EXCEEDED)

    task = build_phase2_tasks(soundness_cycles=10_000)[3]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    bug = BugConfirmationResult(True, task.top, "verilator", {"a": 1, "b": 2}, {"product": 1}, {"product": 0}, 0.1)

    async def _run():
        backend = AntigravitySDKBackend(AGYConfig(edge_timeout_s=0.05), agent_factory=FakeAgent)
        async with backend.open_session(task, REPO_ROOT / "lean") as session:
            with pytest.raises((TimeoutError, asyncio.TimeoutError)):
                await session.propose_ir_chain(task, duv, ref)
            assert cancel_called[0] is True

            mode[0] = "budget"
            with pytest.raises(RuntimeError, match="MAX_MODEL_CALLS_EXCEEDED"):
                await session.propose_ir_chain(task, duv, ref)
            with pytest.raises(RuntimeError, match="MAX_MODEL_CALLS_EXCEEDED"):
                await session.diagnose_and_patch(task, bug, "module m; endmodule")

            mode[0] = "empty"
            patch_res, _ = await session.diagnose_and_patch(task, bug, "module m; endmodule")
            assert patch_res is None

    asyncio.run(_run())
    assert seen_save_dirs
    assert all(not p.exists() for p in seen_save_dirs)


def test_prove_edges_parallel_enforces_timeout_handles_errors_and_rejects_empty_proof():
    import asyncio
    import subprocess
    import tempfile
    from unittest.mock import patch
    from agent.llm_backend import TokenUsage
    from agent.subagent_prover import prove_edges_parallel

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1", fingerprint="fp_empty")

    class SlowSession:
        async def prove_edge(self, *a):
            await asyncio.sleep(1.5)
            return "theorem t : True := trivial\n", TokenUsage()

    class ErrorSession:
        async def prove_edge(self, *a):
            raise RuntimeError("HTTP 404 Model not found")

    class EmptySession:
        async def prove_edge(self, *a):
            return "\n", TokenUsage()

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            r_to, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], SlowSession(), ld, {}, timeout_s=0.05
            )
            assert r_to[0].status == "timeout"

            r_err, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], ErrorSession(), ld, {}, timeout_s=5.0
            )
            assert r_err[0].status == "error"
            assert "404" in r_err[0].error_message

            cache = {}
            ok_proc = subprocess.CompletedProcess(args=["lake"], returncode=0, stdout="", stderr="")
            with patch("agent.subagent_prover._run_subprocess", return_value=ok_proc):
                r_empty, _ = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge], EmptySession(), ld, cache, timeout_s=5.0
                )
            assert r_empty[0].status == "error"
            assert not cache

    asyncio.run(_run())


def test_agy_hardening_regressions():
    """Regression suite for real Conversation.cancel, single deadline, fallback lock/timeout, CLI parsing, and prover audit."""
    import asyncio
    import json
    import os
    import signal
    import stat
    import subprocess
    import sys
    import tempfile
    import time
    from unittest.mock import patch
    import pytest
    from google.antigravity import types
    from google.antigravity.connections import connection as conn_lib
    from google.antigravity.conversation.conversation import Conversation
    from agent.agy_backend import AGYConfig, _AGYSession, make_check_lean_candidate_tool
    from agent.agy_cli_backend import (
        AGYCLIConfig,
        AntigravityCLIBackend,
        build_agy_cli_command,
        normalize_cli_model,
        parse_agy_cli_output,
    )
    from agent.llm_backend import FallbackAgentBackend, TokenUsage, extract_code_block
    from agent.subagent_prover import prove_edges_parallel
    from scripts import verify_phase2

    # 1. extract_code_block: lean4, unclosed fence, empty fence, inline backticks
    assert extract_code_block("```lean\ndraft\n```\n```lean4\nfinal\n```\n", "lean") == "final\n"
    assert extract_code_block("```lean\ntheorem x : True := trivial\n", "lean") == "theorem x : True := trivial\n"
    assert extract_code_block("```lean\n   \n```\n", "lean") == ""
    assert extract_code_block("Return ```lean``` block:\nimport Std\n", "lean") != "lean\n"

    # 2. CLI command/parsing: sub-second timeout, -max/-none, pretty JSON with prefix, string result
    cmd_sub = build_agy_cli_command(config=AGYCLIConfig(edge_timeout_s=0.5), model="gemini-4-neon", prompt="hi")
    assert cmd_sub[cmd_sub.index("--print-timeout") + 1] == "1s"
    assert normalize_cli_model("gemini-4-neon-max") == "gemini-4-neon-max"
    assert normalize_cli_model("gemini-4-neon-none") == "gemini-4-neon-none"

    pretty = json.dumps(
        {"conversation_id": "c1", "status": "SUCCESS", "response": "ok", "usage": {"input_tokens": 5}},
        indent=2,
    )
    t_p, cid_p, u_p = parse_agy_cli_output("Warn\n" + pretty)
    assert t_p == "ok" and cid_p == "c1" and u_p.input_tokens == 5
    t_s, cid_s, _ = parse_agy_cli_output('{"result": "hello", "conversation_id": "c2"}')
    assert t_s == "hello" and cid_s == "c2"

    # 3. Async checks: real Conversation.cancel, single deadline, CLI child kill on cancel,
    #    CLI error/empty/oversized prompt, Fallback lock/timeout/teardown, prover audit timeout & sorry unlink
    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1", fingerprint="fp_h")

    async def _run_async():
        # 3a. Real Conversation.cancel() called even when response._is_done became True
        class FakeSlowConn(conn_lib.Connection):
            def __init__(self):
                self.cancel_called = False
                self._idle = True
                self._usage = types.UsageMetadata()
            @property
            def is_idle(self): return self._idle
            @property
            def conversation_id(self): return "c1"
            @property
            def cumulative_usage(self): return self._usage
            @property
            def trajectory_usages(self): return {}
            @property
            def _last_turn_stop_reason(self): return types.StopReason.UNSPECIFIED
            async def send(self, prompt, **kw): self._idle = False
            async def send_trigger_notification(self, c): pass
            async def receive_steps(self):
                await asyncio.sleep(10.0)
                yield types.Step()
            async def cancel(self):
                self.cancel_called = True
                self._idle = True
            async def wait_for_idle(self):
                while not self._idle:
                    await asyncio.sleep(0.01)
            async def disconnect(self): pass

        class RealConvAgent:
            def __init__(self, conv): self.conversation = conv
            async def chat(self, prompt): return await self.conversation.chat(prompt)

        conn = FakeSlowConn()
        conv = Conversation(conn)
        ag = RealConvAgent(conv)
        sess = _AGYSession(
            config=AGYConfig(edge_timeout_s=0.05),
            lean_dir=REPO_ROOT / "lean",
            planner_agent=ag,
            agent_factory=lambda c: ag,
            check_tool=make_check_lean_candidate_tool(REPO_ROOT / "lean"),
        )
        with pytest.raises((TimeoutError, asyncio.TimeoutError)):
            await sess._chat(ag, "turn 1", timeout_s=0.05)
        assert conn.cancel_called is True and conn.is_idle is True

        # 3b. Single shared timeout deadline across chat() + text()
        class TwoSlowResp:
            usage_metadata = None
            stop_reason = None
            async def text(self):
                await asyncio.sleep(0.15)
                return "ok"
        class TwoSlowAgent:
            async def chat(self, p):
                await asyncio.sleep(0.15)
                return TwoSlowResp()
        t0 = time.perf_counter()
        with pytest.raises((TimeoutError, asyncio.TimeoutError)):
            await sess._chat(TwoSlowAgent(), "hi", timeout_s=0.2)
        assert time.perf_counter() - t0 < 0.28

        # 3c. CLI subprocess killed on outer CancelledError + error JSON raises + oversized prompt uses temp file
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            pid_file = td_p / "child.pid"
            fake_agy = td_p / "fake_agy"
            fake_agy.write_text(f"#!/usr/bin/env bash\necho $$ > {pid_file}\nsleep 30\n")
            fake_agy.chmod(fake_agy.stat().st_mode | stat.S_IEXEC)
            ld = td_p / "lean"
            ld.mkdir()
            b_cli = AntigravityCLIBackend(AGYCLIConfig(agy_bin=str(fake_agy), edge_timeout_s=0.25))
            async with b_cli.open_session(task, ld) as s:
                r, _ = await prove_edges_parallel(task, {"DUV": duv, "IR1": ir1}, [edge], s, ld, {}, timeout_s=0.25)
                assert r[0].status == "timeout"
            await asyncio.sleep(0.05)
            pid = int(pid_file.read_text().strip())
            try:
                os.kill(pid, 0)
                os.kill(pid, signal.SIGKILL)
                pytest.fail("CLI subprocess leaked after timeout cancellation")
            except ProcessLookupError:
                pass

            # Error JSON raises
            async def err_runner(cmd, cwd, timeout_s):
                return 0, json.dumps({"status": "ERROR", "error": "quota", "response": ""}), ""
            b_err = AntigravityCLIBackend(AGYCLIConfig(), runner=err_runner)
            async with b_err.open_session(task, ld) as s:
                with pytest.raises(RuntimeError, match="quota"):
                    await s.propose_ir_chain(task, duv, ref)

            # Oversized prompt does not exceed argv limit and cleans up temp file
            seen_big_cmd = []
            async def big_runner(cmd, cwd, timeout_s):
                seen_big_cmd.append(cmd)
                return 0, json.dumps({"conversation_id": "c1", "response": "```lean\ndef eval := 1\n```"}), ""
            big_duv = IRNode("DUV", "duv", "D", "D", "eval", "x" * 70_000)
            b_big = AntigravityCLIBackend(AGYCLIConfig(), runner=big_runner)
            async with b_big.open_session(task, ld) as s:
                await s.propose_ir_chain(task, big_duv, ref)
            assert len(seen_big_cmd[0][-1]) < 1000
            assert not list(td_p.glob(".theoremv_cli_prompt_*.md"))

        # 3d. FallbackAgentBackend: lock prevents duplicate open, TimeoutError not swallowed, primary exits on fb exit err
        opened, closed = [], []
        class FailP:
            async def __aenter__(self): raise RuntimeError("no key")
            async def __aexit__(self, *a): pass
        class TrackFB:
            def __init__(self): self.i = 0
            def open_session(self, t, l):
                idx = self.i
                self.i += 1
                class CM:
                    async def __aenter__(self):
                        opened.append(idx)
                        await asyncio.sleep(0.03)
                        class S:
                            async def prove_edge(self, *a): return "ok\n", TokenUsage()
                        return S()
                    async def __aexit__(self, *a): closed.append(idx)
                return CM()
        fb = FallbackAgentBackend(type("P", (), {"open_session": lambda self, t, l: FailP()})(), TrackFB())
        async with fb.open_session(task, REPO_ROOT / "lean") as s:
            await asyncio.gather(s.prove_edge(task, duv, ir1, edge), s.prove_edge(task, ir1, ref, edge))
        assert opened == [0] and closed == [0]

        p_exited = [False]
        class TimeoutP:
            async def __aenter__(self):
                class S:
                    async def prove_edge(self, *a): raise TimeoutError("edge timeout")
                return S()
            async def __aexit__(self, *a): p_exited[0] = True
        fb2 = FallbackAgentBackend(type("P", (), {"open_session": lambda self, t, l: TimeoutP()})(), TrackFB())
        async with fb2.open_session(task, REPO_ROOT / "lean") as s:
            with pytest.raises(TimeoutError):
                await s.prove_edge(task, duv, ir1, edge)
            assert s.using_fallback is False
        assert p_exited[0] is True

        # 3e. subagent_prover: audit timeout returns timeout + sorry file is unlinked
        class SimpleS:
            def __init__(self, code): self.code = code
            async def prove_edge(self, *a): return self.code, TokenUsage()
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            def run_to(cmd, cwd, timeout_s):
                if cmd[1] == "build":
                    return subprocess.CompletedProcess(cmd, 0, "", "")
                raise subprocess.TimeoutExpired(cmd, timeout_s)
            with patch("agent.subagent_prover._run_subprocess", side_effect=run_to):
                r_to, _ = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge], SimpleS("theorem t : True := trivial\n"), ld, {}, timeout_s=1.0
                )
                assert r_to[0].status == "timeout"

            r_sorry, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], SimpleS("theorem bad : True := by sorry\n"), ld, {}, timeout_s=1.0
            )
            assert r_sorry[0].status == "error"
            assert not ld.joinpath(*edge.lean_module.split(".")).with_suffix(".lean").exists()

    asyncio.run(_run_async())

    # 4. verify_phase2 --backend agy-sdk rejects GOOGLE_GENAI_USE_VERTEXAI=false
    with patch.dict(os.environ, {"GOOGLE_GENAI_USE_VERTEXAI": "false"}, clear=False):
        os.environ.pop("GEMINI_API_KEY", None)
        os.environ.pop("GOOGLE_GENAI_USE_ENTERPRISE", None)
        with patch.object(sys, "argv", ["verify_phase2.py", "--backend", "agy-sdk", "--cycles", "1"]):
            with pytest.raises(SystemExit) as exc_info:
                verify_phase2.main()
            assert exc_info.value.code == 2


def test_render_markdown_labels_scripted_vs_live_backend():
    from scripts.verify_phase2 import _render_markdown

    base = {
        "all_passed": True,
        "total_wall_clock_s": 1.0,
        "tasks": [],
        "sby_baselines": [],
        "no_ir_baselines": [],
        "global_audit": {"passed": True, "theorem_count": 0, "proof_loc": 0},
    }
    md_scripted = _render_markdown({**base, "backend": "scripted"})
    md_agy = _render_markdown({**base, "backend": "agy"})
    assert "deterministic CI backend" in md_scripted
    assert "deterministic CI backend" not in md_agy
    assert "total LLM tokens" in md_agy


def test_agy_cli_model_normalization_and_output_parsing():
    import json
    from agent.agy_cli_backend import normalize_cli_model, parse_agy_cli_output

    assert normalize_cli_model("gemini-4-neon") == "gemini-4-neon-high"
    assert normalize_cli_model("gemini-helium", effort="medium") == "gemini-helium-medium"
    assert normalize_cli_model("gemini-4-neon-xhigh") == "gemini-4-neon-xhigh"
    assert normalize_cli_model("gemini-pro-orchestrator-neon") == "gemini-pro-orchestrator-neon"

    json_payload = json.dumps({
        "conversation_id": "conv-abc",
        "response": "```lean\ntheorem ok : True := trivial\n```",
        "usage": {
            "input_tokens": 50,
            "output_tokens": 20,
            "thinking_tokens": 15,
            "cache_read_tokens": 10,
        },
    })
    text, cid, usage = parse_agy_cli_output(json_payload)
    assert cid == "conv-abc"
    assert "theorem ok" in text
    assert usage.input_tokens == 50 and usage.output_tokens == 20
    assert usage.thought_tokens == 15 and usage.cached_tokens == 10
    assert usage.total == 85

    ndjson_payload = (
        '{"event":"init","conversation_id":"conv-nd"}\n'
        '{"event":"result","result":{"conversation_id":"conv-nd","response":"hello","usage":{"input_tokens":7,"output_tokens":3,"thinking_tokens":2,"cache_read_tokens":1}}}\n'
    )
    text2, cid2, usage2 = parse_agy_cli_output(ndjson_payload)
    assert text2 == "hello" and cid2 == "conv-nd" and usage2.total == 12


def test_agy_cli_backend_persistent_planner_and_isolated_prover():
    import asyncio
    import json
    from agent.agy_cli_backend import AGYCLIConfig, AntigravityCLIBackend

    seen_cmds: list[list[str]] = []

    async def fake_runner(cmd: list[str], cwd: Path, timeout_s: float):
        seen_cmds.append(cmd)
        is_prover = "gemini-helium-high" in cmd
        return (
            0,
            json.dumps({
                "conversation_id": "prover-conv" if is_prover else "planner-conv-1",
                "response": "```lean\ntheorem ok : True := trivial\n```",
                "usage": {"input_tokens": 10, "output_tokens": 5, "thinking_tokens": 3, "cache_read_tokens": 2},
            }),
            "",
        )

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    backend = AntigravityCLIBackend(AGYCLIConfig(), runner=fake_runner)

    async def _run():
        async with backend.open_session(task, REPO_ROOT / "lean") as session:
            irs, u1 = await session.propose_ir_chain(task, duv, ref)
            chain = [duv, *irs, ref]
            edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")
            _, u2 = await session.revise_ir(task, chain, edge, "mismatch")
            code, u3 = await session.prove_edge(task, duv, irs[0], edge)
            return u1, u2, u3, code

    u1, u2, u3, code = asyncio.run(_run())
    assert len(seen_cmds) == 3
    # 1st call: planner propose (no --conversation yet, sandbox, prompt attached via --print=...)
    assert "gemini-4-neon-high" in seen_cmds[0]
    assert "--sandbox" in seen_cmds[0]
    assert "-p" not in seen_cmds[0]
    assert seen_cmds[0][-1].startswith("--print=")
    assert "--conversation" not in seen_cmds[0]
    # 2nd call: planner revise reuses planner-conv-1
    assert "gemini-4-neon-high" in seen_cmds[1]
    assert "--conversation" in seen_cmds[1] and "planner-conv-1" in seen_cmds[1]
    assert seen_cmds[1][-1].startswith("--print=")
    # 3rd call: isolated prover uses gemini-helium-high and NO --conversation
    assert "gemini-helium-high" in seen_cmds[2]
    assert "--conversation" not in seen_cmds[2]
    assert seen_cmds[2][-1].startswith("--print=")
    assert u1.total == 18 and u2.total == 18 and u3.total == 18
    assert code.status == "proof"
    assert code.lean_code == "theorem ok : True := trivial\n"
    assert code.conversation_id == "prover-conv"


def test_fallback_backend_switches_from_sdk_to_cli_on_open_and_call_errors():
    import asyncio
    import json
    from contextlib import asynccontextmanager
    from agent.agy_cli_backend import AGYCLIConfig, AntigravityCLIBackend
    from agent.llm_backend import FallbackAgentBackend

    cli_calls: list[list[str]] = []

    async def fake_cli_runner(cmd: list[str], cwd: Path, timeout_s: float):
        cli_calls.append(cmd)
        return (
            0,
            json.dumps({
                "conversation_id": "cli-fb-1",
                "response": "```lean\ntheorem ok : True := trivial\n```",
                "usage": {"input_tokens": 4, "output_tokens": 2, "thinking_tokens": 1, "cache_read_tokens": 0},
            }),
            "",
        )

    class FailingOpenBackend:
        @asynccontextmanager
        async def open_session(self, task, lean_dir):
            raise RuntimeError("Missing GEMINI_API_KEY")
            yield  # pragma: no cover

    class FailingCallSession:
        async def propose_ir_chain(self, task, duv_node, ref_node):
            raise RuntimeError("SDK auth error")

    class FailingCallBackend:
        @asynccontextmanager
        async def open_session(self, task, lean_dir):
            yield FailingCallSession()

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    cli_backend = AntigravityCLIBackend(AGYCLIConfig(), runner=fake_cli_runner)

    async def _exercise(primary):
        fb = FallbackAgentBackend(primary=primary, fallback=cli_backend)
        async with fb.open_session(task, REPO_ROOT / "lean") as session:
            irs, usage = await session.propose_ir_chain(task, duv, ref)
            return session.using_fallback, irs, usage

    used_fb1, irs1, u1 = asyncio.run(_exercise(FailingOpenBackend()))
    assert used_fb1 is True and len(irs1) == 1 and u1.total == 7

    used_fb2, irs2, u2 = asyncio.run(_exercise(FailingCallBackend()))
    assert used_fb2 is True and len(irs2) == 1 and u2.total == 7
    assert len(cli_calls) == 2


def test_extract_counterexample_ignores_trailing_text_and_misclassification():
    err = (
        "The prover found a counterexample, consider the following assignment:\n"
        "a = 0xad#8\n"
        "b = 0xde#8\n"
        "Note: expected a = 0, b = 1\n"
    )
    assert extract_counterexample_from_lean_output(err, ["a", "b"]) == {"a": 0xAD, "b": 0xDE}


def test_proof_audit_hardening():
    import tempfile
    from verification.proof_audit import (
        count_theorems,
        discover_proof_files,
        is_allowed_axiom,
        scan_forbidden_tokens,
    )

    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "TheoremV" / "Proofs"
        p.mkdir(parents=True)
        (p / "Tricky.lean").write_text("def q : Char := '\"'\ntheorem bad : True := by sorry\n", encoding="utf-8")
        assert scan_forbidden_tokens(p, repo_root=Path(td)), "Char literal '\"' must not hide sorry"
        assert count_theorems("@[simp] theorem hidden : True := trivial\n") == 1
        gen_sub = p / "Generated"
        gen_sub.mkdir()
        (gen_sub / "Nested.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
        assert any(f.name == "Nested.lean" for f in discover_proof_files(Path(td) / "TheoremV"))

    assert is_allowed_axiom("evil._native.bv_decide.ax_0_0") is False
    assert is_allowed_axiom("TheoremV.Proofs.Foo._native.bv_decide.ax_0_0") is True


def test_repo_hygiene_detects_kwargs_fstrings_and_var_indirection():
    import ast
    from tests.test_repo_hygiene import find_proprietary_eda_hits

    for snippet in (
        'subprocess.run(cmd=["galaxfv"])',
        'subprocess.run([f"galaxfv"])',
        'TOOL = "galaxfv"\nsubprocess.run([TOOL])',
    ):
        assert find_proprietary_eda_hits(ast.parse(snippet)), snippet


def test_ref_translator_rejects_unsafe_nat_lowering():
    import pytest
    import importlib.util
    import sys
    import tempfile
    from verification.ref_translator import PythonRefSpec, translate_python_ref_to_lean

    src = (
        "def sub_f(a, b):\n    return {'y': a - b}\n"
        "def inv_f(a):\n    return {'y': ~a}\n"
        "def if_f(a, b):\n    if a == 0:\n        x = b\n    else:\n        x = a\n    return {'y': x}\n"
    )
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "bad_refs.py"
        p.write_text(src, encoding="utf-8")
        spec = importlib.util.spec_from_file_location("bad_refs", p)
        mod = importlib.util.module_from_spec(spec)
        sys.modules["bad_refs"] = mod
        spec.loader.exec_module(mod)
        for fn, ins in (
            (mod.sub_f, (PortSpec("a", 8), PortSpec("b", 8))),
            (mod.inv_f, (PortSpec("a", 8),)),
            (mod.if_f, (PortSpec("a", 8), PortSpec("b", 8))),
        ):
            rs = PythonRefSpec(name=fn.__name__, func=fn, inputs=ins, outputs=(PortSpec("y", 8),), lean_module="M", lean_namespace="M")
            with pytest.raises(ValueError):
                translate_python_ref_to_lean(rs)


def test_sby_baseline_accepts_explicit_vhdl_top():
    import shutil
    import tempfile

    miter = """
module miter_vhdl_renamed (input logic clk, input logic [7:0] a_in, input logic [7:0] b_in);
    logic rst, start, done;
    logic [15:0] product;
    logic [3:0] cyc = 0;
    logic [7:0] a_hold, b_hold;
    assign rst = (cyc < 2);
    assign start = (cyc == 2);
    shift_add_mul_vhdl dut (.clk(clk), .rst(rst), .start(start), .a(a_hold), .b(b_hold), .done(done), .product(product));
    always_ff @(posedge clk) begin
        if (cyc == 0) begin a_hold <= a_in; b_hold <= b_in; end
        if (cyc < 15) cyc <= cyc + 1;
        if (cyc == 11) begin
            assert(done == 1'b1);
        end
    end
endmodule
"""
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / "renamed_mul.vhd"
        shutil.copy(REPO_ROOT / "benchmarks/phase2/shift_add_mul_vhdl.vhd", dst)
        res = run_sby_bmc(
            name="renamed_vhdl",
            rtl_files=[dst],
            miter_sv=miter,
            miter_top="miter_vhdl_renamed",
            depth=13,
            timeout_s=30.0,
            vhdl_top="shift_add_mul_vhdl",
        )
        assert res.status == "PASS", res.detail


def test_strict_extract_and_parse_prover_response_rejects_axioms_verilog_and_prose():
    import json
    from agent.llm_backend import extract_code_block, parse_lean_module_response, parse_prover_response

    # 1. #print axioms output in generic fence must NEVER be accepted as Lean code
    axioms_reply = (
        "Verified cleanly.\n```\n'TheoremV.Proofs.Foo.Edge_DUV_to_IR1.duv_eq_ir1' "
        "depends on axioms: [propext, Classical.choice, Quot.sound]\n```"
    )
    assert extract_code_block(axioms_reply, "lean", strict_lang=True) == ""
    resp_ax = parse_prover_response(axioms_reply, ["a", "b"])
    assert resp_ax.status == "error"

    # 2. Verilog snippet in generic/verilog fence must NEVER be accepted as Lean code
    verilog_reply = (
        "Found an RTL bug:\n```verilog\nif (cnt == 4'd1 && a_latched == 8'hAD && b_latched == 8'hDE) begin\n"
        "  acc <= acc ^ 16'h0001;\nend\n```"
    )
    assert extract_code_block(verilog_reply, "lean", strict_lang=True) == ""
    resp_v = parse_prover_response(verilog_reply, ["a", "b"])
    assert resp_v.status == "error"

    # 3. Raw markdown summary prose must NEVER be accepted as Lean code
    prose_reply = "Created and verified Edge_IR_sub_3_to_IR1.lean.\n- Zero `sorry`, `admit`, or custom axioms."
    assert parse_prover_response(prose_reply, ["a", "b"]).status == "error"
    assert parse_lean_module_response(prose_reply) == ""

    # 4. Structured JSON proof & counterexample are parsed cleanly
    proof_json = json.dumps({
        "status": "proof",
        "lean_code": "theorem t : True := trivial",
        "counterexample": None,
        "summary": "proved",
    })
    resp_ok = parse_prover_response(proof_json, ["a", "b"], conversation_id="conv-1")
    assert resp_ok.status == "proof"
    assert resp_ok.lean_code == "theorem t : True := trivial\n"
    assert resp_ok.conversation_id == "conv-1"

    cex_json = json.dumps({
        "status": "counterexample",
        "lean_code": "",
        "counterexample": {"a": 0xAD, "b": 0xDE},
        "summary": "XOR bug at (0xAD, 0xDE)",
    })
    resp_cex = parse_prover_response(cex_json, ["a", "b"])
    assert resp_cex.status == "counterexample"
    assert resp_cex.counterexample == {"a": 0xAD, "b": 0xDE}


def test_agy_cli_backend_passes_json_schema_retries_with_conv_and_records_traces():
    import asyncio
    import json
    import tempfile
    from agent.agy_cli_backend import AGYCLIConfig, AntigravityCLIBackend
    from agent.run_artifacts import RunArtifactStore

    seen_cmds: list[list[str]] = []

    async def fake_runner(cmd: list[str], cwd: Path, timeout_s: float):
        seen_cmds.append(cmd)
        if "gemini-4-neon-high" in cmd:
            body = json.dumps({"lean_code": "namespace IR1\ndef eval := 0\nend IR1", "summary": "proposed"})
            cid = "planner-cid-1"
        elif "--conversation" in cmd:
            body = json.dumps({
                "status": "proof",
                "lean_code": "theorem duv_eq_ir1 : True := trivial",
                "counterexample": None,
                "summary": "fixed on retry",
            })
            cid = "prover-cid-1"
        else:
            body = json.dumps({
                "status": "counterexample",
                "lean_code": "",
                "counterexample": {"a": 173, "b": 222},
                "summary": "found bug",
            })
            cid = "prover-cid-1"
        return 0, json.dumps({"conversation_id": cid, "response": body, "usage": {"input_tokens": 5}}), ""

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    with tempfile.TemporaryDirectory() as td:
        store = RunArtifactStore(Path(td) / "runs", repo_root=REPO_ROOT, run_id="test_run")
        backend = AntigravityCLIBackend(AGYCLIConfig(), runner=fake_runner, artifact_store=store)

        async def _run():
            async with backend.open_session(task, REPO_ROOT / "lean") as session:
                irs, _ = await session.propose_ir_chain(task, duv, ref)
                r1, _ = await session.prove_edge(task, duv, irs[0], edge)
                r2, _ = await session.prove_edge(
                    task, duv, irs[0], edge, feedback="unsolved goals", conversation_id=r1.conversation_id
                )
                return r1, r2

        r1, r2 = asyncio.run(_run())
        assert r1.status == "counterexample" and r1.counterexample == {"a": 173, "b": 222}
        assert r2.status == "proof" and "theorem duv_eq_ir1" in r2.lean_code
        assert all("--json-schema" in c for c in seen_cmds)
        assert "--conversation" in seen_cmds[2] and "prover-cid-1" in seen_cmds[2]
        assert "Do NOT create or modify" in seen_cmds[1][-1]
        lines = store.traces_path.read_text(encoding="utf-8").strip().splitlines()
        assert len(lines) == 3
        first_trace = json.loads(lines[0])
        assert first_trace["task_id"] == task.task_id and first_trace["conversation_id"] == "planner-cid-1"


def test_subagent_prover_retries_tactic_error_routes_cex_and_cleans_up():
    import asyncio
    import subprocess
    import tempfile
    from unittest.mock import patch
    from agent.llm_backend import TokenUsage
    from agent.models import ProverResponse
    from agent.subagent_prover import prove_edges_parallel

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    class RetrySession:
        def __init__(self) -> None:
            self.calls: list[tuple[Optional[str], Optional[str]]] = []

        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None):
            self.calls.append((feedback, conversation_id))
            if len(self.calls) == 1:
                return ProverResponse(status="proof", lean_code="theorem bad : True := trivial\n", conversation_id="p-conv"), TokenUsage(input_tokens=10)
            return ProverResponse(status="proof", lean_code="theorem ok : True := trivial\n", conversation_id="p-conv"), TokenUsage(input_tokens=20)

    class CexSession:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None):
            return ProverResponse(status="counterexample", counterexample={"a": 0xAD, "b": 0xDE}, summary="bug"), TokenUsage(input_tokens=7)

    async def _run():
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            build_calls = {"n": 0}

            def fake_subproc(cmd, cwd, timeout_s):
                if cmd[1] == "build":
                    build_calls["n"] += 1
                    if build_calls["n"] == 1:
                        return subprocess.CompletedProcess(cmd, 1, "", "error: unsolved goals")
                    return subprocess.CompletedProcess(cmd, 0, "", "")
                return subprocess.CompletedProcess(
                    cmd,
                    0,
                    f"'{edge.lean_module}.{edge.theorem_name}' depends on axioms: [propext]\n",
                    "",
                )

            rs = RetrySession()
            with patch("agent.subagent_prover._run_subprocess", side_effect=fake_subproc):
                results, usage = await prove_edges_parallel(
                    task, {"DUV": duv, "IR1": ir1}, [edge], rs, ld, {}, timeout_s=5.0, max_edge_retries=2
                )
            assert results[0].status == "proved"
            assert results[0].attempts == 2
            assert usage.input_tokens == 30
            assert rs.calls[0] == (None, None)
            assert rs.calls[1][0] and "unsolved goals" in rs.calls[1][0]
            assert rs.calls[1][1] == "p-conv"

            # Structured counterexample bypasses Lean build and does not leave a file behind
            edge2 = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_Cex")
            cex_res, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge2], CexSession(), ld, {}, timeout_s=5.0, max_edge_retries=2
            )
            assert cex_res[0].status == "counterexample"
            assert cex_res[0].counterexample == {"a": 0xAD, "b": 0xDE}
            assert not ld.joinpath(*edge2.lean_module.split(".")).with_suffix(".lean").exists()

    asyncio.run(_run())


def test_verify_phase2_auth_error_does_not_touch_log_file():
    import os
    import sys
    import tempfile
    from unittest.mock import patch
    import pytest
    from scripts import verify_phase2

    with tempfile.TemporaryDirectory() as td:
        log_path = Path(td) / "should_not_exist.log"
        with patch.dict(os.environ, {"GOOGLE_GENAI_USE_VERTEXAI": "false"}, clear=False):
            os.environ.pop("GEMINI_API_KEY", None)
            os.environ.pop("GOOGLE_GENAI_USE_ENTERPRISE", None)
            with patch.object(
                sys,
                "argv",
                ["verify_phase2.py", "--backend", "agy-sdk", "--log-file", str(log_path)],
            ):
                with pytest.raises(SystemExit) as exc_info:
                    verify_phase2.main()
                assert exc_info.value.code == 2
        assert not log_path.exists()


def test_orchestrator_summarize_edges_reports_failed_edges():
    from agent.orchestrator import _summarize_edges

    e_ok = ProofEdge("IR1", "REF", "ir1_eq_ref", "Mod.Edge_IR1_to_REF", status="proved", build_s=0.4, reused=True, attempts=0)
    e_err = ProofEdge("DUV", "IR1", "duv_eq_ir1", "Mod.Edge_DUV_to_IR1", status="error", build_s=1.2, error_message="unsolved goals", attempts=3)
    summaries = _summarize_edges([e_err, e_ok])
    assert len(summaries) == 2
    assert summaries[0]["edge"] == "DUV_eq_IR1" and summaries[0]["status"] == "error" and summaries[0]["attempts"] == 3
    assert "unsolved goals" in summaries[0]["error_message"]
    assert summaries[1]["edge"] == "IR1_eq_REF" and summaries[1]["status"] == "proved" and summaries[1]["reused"] is True


def test_prover_schema_and_parser_hardening_regressions():
    import json
    from agent.agy_cli_backend import parse_agy_cli_output
    from agent.llm_backend import (
        build_diagnose_and_patch_prompt,
        build_prover_json_schema,
        extract_code_block,
        parse_lean_module_response,
        parse_prover_response,
        parse_rtl_patch_response,
    )
    from agent.models import BugConfirmationResult

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    op_ports = task.protocol.operand_ports

    # 1. Counterexample schema & parser enforce bitvector bounds [0, 2^width - 1]
    schema = build_prover_json_schema(op_ports)
    cex_props = schema["properties"]["counterexample"]["anyOf"][1]["properties"]
    assert cex_props["a"] == {"type": "integer", "minimum": 0, "maximum": 255}
    assert cex_props["b"] == {"type": "integer", "minimum": 0, "maximum": 255}
    for bad_cex in ({"a": -1, "b": 1}, {"a": 256, "b": 1}):
        raw = json.dumps({"status": "counterexample", "lean_code": "", "counterexample": bad_cex, "summary": "oob"})
        assert parse_prover_response(raw, op_ports).status == "error"
    ok_cex = json.dumps({"status": "counterexample", "lean_code": "", "counterexample": {"a": 255, "b": 0}, "summary": "ok"})
    assert parse_prover_response(ok_cex, op_ports).counterexample == {"a": 255, "b": 0}

    # 2. Stage 3 RTL patch prompt/schema alignment & parser hygiene
    rtl_src = task.rtl_files[0].read_text(encoding="utf-8")
    bug = BugConfirmationResult(True, task.top, "verilator", {"a": 1, "b": 2}, {"product": 3}, {"product": 2}, 0.1)
    assert "NO markdown code fences" in build_diagnose_and_patch_prompt(task, bug, rtl_src, structured_json=True)
    fenced_rtl_json = json.dumps({"rtl_code": "```verilog\nmodule m; endmodule\n```", "summary": "fixed"})
    assert parse_rtl_patch_response(fenced_rtl_json) == "module m; endmodule\n"
    assert parse_rtl_patch_response(json.dumps({"rtl_code": None, "summary": "nope"})) == ""
    assert parse_rtl_patch_response("I cannot safely patch this RTL.") == ""

    # 3. Docstring ```lean``` fences preserved; non-Lean/empty/prose JSON lean_code rejected
    doc_lean = "import TheoremV.Ref.ShiftAddMul\n/-!\n```lean\n#eval 1\n```\n-/\ntheorem t : True := trivial\n"
    doc_json = json.dumps({"status": "proof", "lean_code": doc_lean, "counterexample": None, "summary": "ok"})
    assert parse_prover_response(doc_json, op_ports).lean_code == doc_lean
    assert parse_prover_response("```lean\n" + doc_lean + "```", op_ports).lean_code == doc_lean
    for bad_lc in (
        "```verilog\nmodule m; endmodule\n```",
        "Here is the code:\n```verilog\nmodule m; endmodule\n```",
        "```\n'Foo.thm' depends on axioms: [propext]\n```",
        "```lean\n   \n```",
        "Verified cleanly with zero sorry.",
        12345,
        True,
        ["x"],
        {"a": 1},
    ):
        raw = json.dumps({"status": "proof", "lean_code": bad_lc, "counterexample": None, "summary": "bad"})
        assert parse_prover_response(raw, op_ports).status == "error"

    # Unclosed trailing fence & earlier draft rejected in strict_lang mode
    two_fences = "```lean\ntheorem draft : True := sorry\n```\n```lean\ntheorem final : True := trivial\n"
    assert extract_code_block(two_fences, "lean", strict_lang=True) == ""
    assert extract_code_block("```lean\ntheorem t : True := trivial\n\nI verified it.\n", "lean", strict_lang=True) == ""

    # Fenced JSON with inline triple backticks & untagged JSON fence
    cex_ticks = '```json\n{"status":"counterexample","lean_code":"","counterexample":{"a":173,"b":222},"summary":"using ```bv_decide```"}\n```'
    assert parse_prover_response(cex_ticks, op_ports).counterexample == {"a": 173, "b": 222}
    untagged_cex = '```\n{"status":"counterexample","lean_code":"","counterexample":{"a":173,"b":222},"summary":"bug"}\n```'
    assert parse_prover_response(untagged_cex, op_ports).counterexample == {"a": 173, "b": 222}

    # 4. Bare Lean detector rejects VHDL, Markdown ---, Python, and English prose
    vhdl_src = Path("benchmarks/phase2/shift_add_mul_vhdl.vhd").read_text(encoding="utf-8")
    for non_lean in (
        vhdl_src,
        "---\nVerified cleanly! Zero sorry.",
        "import json\ndef eval(a, b): return a * b",
        "open question: the RTL seems wrong",
        "theorem duv_eq_ir1 could not be proved because of an RTL bug.",
    ):
        assert parse_prover_response(non_lean, op_ports).status == "error"
        assert parse_lean_module_response(non_lean) == ""

    # 5. CLI dict response serialized as valid JSON
    cli_dict_out = json.dumps(
        {
            "event": "result",
            "conversation_id": "c1",
            "result": {"response": {"status": "proof", "lean_code": "theorem t : True := trivial", "counterexample": None, "summary": "ok"}},
        }
    )
    txt, cid, _ = parse_agy_cli_output(cli_dict_out)
    assert cid == "c1"
    assert parse_prover_response(txt, op_ports).status == "proof"


def test_prover_typeerror_and_cancel_cleanup_and_traces_and_artifacts():
    import asyncio
    import json
    import subprocess
    import tempfile
    from unittest.mock import patch
    from google.antigravity.types import StopReason
    from agent.agy_backend import AGYConfig, AntigravitySDKBackend
    from agent.agy_cli_backend import AGYCLIConfig, AntigravityCLIBackend
    from agent.llm_backend import ScriptedBackend, TokenUsage
    from agent.models import BugConfirmationResult, FilterResult, IRNode, ProverResponse
    from agent.orchestrator import TheoremVOrchestrator
    from agent.run_artifacts import RunArtifactStore
    from agent.subagent_prover import prove_edges_parallel

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval", "def eval := 0")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval", "def eval := 1")
    edge = ProofEdge("DUV", "IR1", "duv_eq_ir1", f"{task.proof_namespace}.Edge_DUV_to_IR1")

    # RunArtifactStore: same-second isolation + custom log_path in manifest
    with tempfile.TemporaryDirectory() as td:
        runs_root = Path(td) / "runs"
        custom_log = Path(td) / "custom.log"
        s1 = RunArtifactStore(runs_root, repo_root=Path(td), log_path=custom_log)
        s2 = RunArtifactStore(runs_root, repo_root=Path(td))
        assert s1.run_dir != s2.run_dir
        assert s1.manifest_metadata()["log_file"] == str(custom_log)

    async def _run():
        # 1. Real TypeError inside prove_edge is preserved (not swallowed as retry-unsupported)
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()

            class BuggySession:
                async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None):
                    raise TypeError("real bug inside prove_edge")

            res, _ = await prove_edges_parallel(
                task, {"DUV": duv, "IR1": ir1}, [edge], BuggySession(), ld, {}, timeout_s=5.0, max_edge_retries=2
            )
            assert res[0].status == "error"
            assert res[0].attempts == 1
            assert "real bug inside prove_edge" in res[0].error_message

        # 2. CancelledError between retries removes broken .lean draft
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            started = asyncio.Event()

            class SlowRetrySession:
                def __init__(self):
                    self.n = 0

                async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
                    self.n += 1
                    if self.n == 1:
                        return ProverResponse(status="proof", lean_code="theorem broken : False := by rfl\n"), TokenUsage()
                    started.set()
                    await asyncio.sleep(10)
                    return ProverResponse(status="proof", lean_code="theorem ok : True := trivial\n"), TokenUsage()

            with patch("agent.subagent_prover._run_subprocess", return_value=subprocess.CompletedProcess([], 1, "", "error: unsolved goals")):
                t = asyncio.create_task(
                    prove_edges_parallel(task, {"DUV": duv, "IR1": ir1}, [edge], SlowRetrySession(), ld, {}, timeout_s=5.0, max_edge_retries=2)
                )
                await started.wait()
                t.cancel()
                try:
                    await t
                except asyncio.CancelledError:
                    pass
            assert not ld.joinpath(*edge.lean_module.split(".")).with_suffix(".lean").exists()

        # 3. SDK & CLI traces record exceptions, parse errors, retry attempt numbers, and extracted_code
        with tempfile.TemporaryDirectory() as td:
            store = RunArtifactStore(Path(td) / "runs", repo_root=Path(td), run_id="sdk_trace")
            mode = ["budget"]

            class FakeResp:
                def __init__(self, body, sr=None):
                    self._body = body
                    self.stop_reason = sr
                    self.usage_metadata = None

                async def text(self):
                    return self._body

            class FakeAgent:
                def __init__(self, cfg):
                    pass

                async def __aenter__(self):
                    return self

                async def __aexit__(self, *a):
                    return None

                async def chat(self, prompt):
                    if mode[0] == "budget":
                        return FakeResp("partial", StopReason.MAX_MODEL_CALLS_EXCEEDED)
                    return FakeResp("Sorry, no Lean.")

            sdk = AntigravitySDKBackend(AGYConfig(), agent_factory=FakeAgent, artifact_store=store)
            async with sdk.open_session(task, Path(td) / "lean") as sess:
                try:
                    await sess.propose_ir_chain(task, duv, ref)
                except RuntimeError:
                    pass
                mode[0] = "prose"
                try:
                    await sess.propose_ir_chain(task, duv, ref)
                except RuntimeError:
                    pass
            traces = [json.loads(ln) for ln in store.traces_path.read_text(encoding="utf-8").splitlines()]
            assert len(traces) == 2
            assert traces[0]["status"] == "error" and "MAX_MODEL_CALLS_EXCEEDED" in traces[0]["error"]
            assert traces[1]["status"] == "error" and "no valid Lean module" in traces[1]["error"]

        with tempfile.TemporaryDirectory() as td:
            store = RunArtifactStore(Path(td) / "runs", repo_root=Path(td), run_id="cli_trace")
            n = [0]

            async def fake_runner(cmd, cwd, timeout_s):
                n[0] += 1
                body = "Just prose" if n[0] == 1 else json.dumps({"status": "proof", "lean_code": "theorem t : True := trivial", "counterexample": None, "summary": "ok"})
                return 0, json.dumps({"conversation_id": "cid-1", "response": body, "usage": {"input_tokens": 5}}), ""

            cli = AntigravityCLIBackend(AGYCLIConfig(), runner=fake_runner, artifact_store=store)
            async with cli.open_session(task, Path(td) / "lean") as sess:
                try:
                    await sess.propose_ir_chain(task, duv, ref)
                except RuntimeError:
                    pass
                await sess.prove_edge(task, duv, ref, edge, attempt=1)
                await sess.prove_edge(task, duv, ref, edge, feedback="err", conversation_id="cid-1", attempt=2)
            traces = [json.loads(ln) for ln in store.traces_path.read_text(encoding="utf-8").splitlines()]
            assert traces[0]["status"] == "error" and traces[0]["error"]
            assert traces[1]["attempt"] == 1 and "theorem t" in traces[1]["extracted_code"]
            assert traces[2]["attempt"] == 2 and "theorem t" in traces[2]["extracted_code"]

        # 4. Orchestrator: diff-filter edge_summaries, triage filter crash != bug, planner RuntimeError -> report
        with tempfile.TemporaryDirectory() as td:
            ld = Path(td) / "lean"
            ld.mkdir()
            orch = TheoremVOrchestrator(ScriptedBackend(propose_fn=lambda t, d, r: [ir1], prove_fn=lambda t, l, r, e: "theorem t : True := trivial\n"), ld, max_ir_iters=2)
            crash_filter = FilterResult("DUV_eq_REF", False, 0, 0, 0.01, None, "filter crashed")
            with patch("agent.orchestrator.run_lean_diff_filter", return_value=crash_filter):
                assert orch._triage_counterexample(task, duv, ref, {"a": 1, "b": 2}) is False

            bug_filter = FilterResult("DUV_eq_IR1", False, 256, 1, 0.1, {"inputs": {"a": 1, "b": 2}}, "Diff filter mismatch")
            with patch("agent.orchestrator._lake_build_module", return_value=0.01), \
                 patch.object(orch, "_compile_and_validate_duv", return_value=duv), \
                 patch("agent.orchestrator.run_lean_diff_filter", return_value=bug_filter), \
                 patch("agent.orchestrator.confirm_bug_in_sim", return_value=BugConfirmationResult(True, task.top, "verilator", {"a": 1, "b": 2}, {"product": 9}, {"product": 2}, 0.1)):
                rep = await orch.verify_async(task, enable_repair=False)
                assert rep.edge_summaries[0]["status"] == "counterexample"
                assert rep.edge_summaries[0]["attempts"] == 0
                assert "Diff filter mismatch" in rep.edge_summaries[0]["error_message"]
                assert rep.edge_summaries[1]["attempts"] == 0

            async def bad_planner(cmd, cwd, timeout_s):
                return 0, json.dumps({"conversation_id": "c1", "response": "Verified cleanly!"}), ""

            orch_cli = TheoremVOrchestrator(AntigravityCLIBackend(AGYCLIConfig(), runner=bad_planner), ld, max_ir_iters=2)
            with patch("agent.orchestrator._lake_build_module", return_value=0.01), \
                 patch.object(orch_cli, "_compile_and_validate_duv", return_value=duv):
                rep2 = await orch_cli.verify_async(task, enable_repair=False)
                assert not rep2.passed
                assert rep2.metrics.proof_status == "ERROR"
                assert "no valid Lean module" in (rep2.error or "")

    asyncio.run(_run())


def test_emit_end_to_end_composition_parenthesizes_three_and_four_edge_chains():
    from agent.orchestrator import emit_end_to_end_composition_lean

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir_s4 = IRNode("IR_sub_4", "spec_ir", f"{task.proof_namespace}.IR_sub_4", f"{task.proof_namespace}.IR_sub_4", "eval")
    ir_s3 = IRNode("IR_sub_3", "spec_ir", f"{task.proof_namespace}.IR_sub_3", f"{task.proof_namespace}.IR_sub_3", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")

    def _edges_for(chain: list[IRNode]) -> list[ProofEdge]:
        return [
            ProofEdge(
                lhs.node_id,
                rhs.node_id,
                f"{lhs.node_id.lower()}_eq_{rhs.node_id.lower()}",
                f"{task.proof_namespace}.Edge_{lhs.node_id}_to_{rhs.node_id}",
            )
            for lhs, rhs in zip(chain[:-1], chain[1:])
        ]

    # 3-edge chain (e.g. after 1 subdivision: DUV ≡ IR_sub_3 ≡ IR1 ≡ REF)
    chain3 = [duv, ir_s3, ir1, ref]
    _, _, code3 = emit_end_to_end_composition_lean(task, chain3, _edges_for(chain3))
    assert "Eq.trans Eq.trans" not in code3
    assert "  exact Eq.trans (Eq.trans h0 h1) h2" in code3

    # 4-edge chain (e.g. after 2 subdivisions: DUV ≡ IR_sub_4 ≡ IR_sub_3 ≡ IR1 ≡ REF)
    chain4 = [duv, ir_s4, ir_s3, ir1, ref]
    _, _, code4 = emit_end_to_end_composition_lean(task, chain4, _edges_for(chain4))
    assert "Eq.trans Eq.trans" not in code4
    assert "  exact Eq.trans (Eq.trans (Eq.trans h0 h1) h2) h3" in code4


def test_interrogate_pr2_regressions():
    """Regression suite covering all PR #2 interrogation findings (parsers, fallback, prover, CLI traces)."""
    import asyncio
    import json
    import tempfile
    from contextlib import asynccontextmanager
    from agent.agy_cli_backend import AGYCLIConfig, _AGYCLISession
    from agent.llm_backend import (
        FallbackAgentBackend,
        TokenUsage,
        extract_code_block,
        parse_lean_module_response,
        parse_prover_response,
        parse_rtl_patch_response,
    )
    from agent.models import IRNode, ProofEdge, ProverResponse, TransactionProtocol, VerificationTask
    from agent.run_artifacts import RunArtifactStore
    from agent.subagent_prover import _prove_single_edge
    from scripts.verify_phase2 import _make_restoring_div_ir1, _make_shift_add_mul_ir1
    from verification.ref_translator import PortSpec, PythonRefSpec

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    op_ports = task.protocol.operand_ports

    # 1. Lean 4 single-binder defs (including real IR1 generators) and `Module` inside docstrings are accepted
    ir_mul = _make_shift_add_mul_ir1(task.proof_namespace, task.ref_spec.lean_module, task.ref_spec.lean_namespace)
    ir_div = _make_restoring_div_ir1("TheoremV.Proofs.RestoringDiv", "TheoremV.Ref.RestoringDiv", "TheoremV.Ref.RestoringDiv")
    assert parse_lean_module_response(json.dumps({"lean_code": ir_mul.lean_code, "summary": "ok"}))
    assert parse_lean_module_response(json.dumps({"lean_code": ir_div.lean_code, "summary": "ok"}))
    for lean_src in (
        "import Std\ndef helper (x : BitVec 8) : BitVec 8 := x\ntheorem t : True := trivial\n",
        "import Std\ndef helper (x : BitVec 8) := x\ntheorem t : True := trivial\n",
        "/-!\nModule shift_add_mul proof\n-/\ntheorem t : True := trivial\n",
    ):
        resp = parse_prover_response(
            json.dumps({"status": "proof", "lean_code": lean_src, "counterexample": None, "summary": "ok"}),
            op_ports,
        )
        assert resp.status == "proof", lean_src

    # 2. Multi-line stream-json responses (prose + JSON line, duplicate JSON lines, diagnostic fence + RTL JSON)
    valid_proof = json.dumps(
        {"status": "proof", "lean_code": "theorem duv_eq_ir1 : True := trivial", "counterexample": None, "summary": "ok"}
    )
    assert parse_prover_response("Testing in /tmp/Edge.lean.\n" + valid_proof + "\n", op_ports).status == "proof"
    assert parse_prover_response(valid_proof + "\n" + valid_proof + "\n", op_ports).status == "proof"
    ir_json = json.dumps({"lean_code": "namespace IR1\ndef eval := 0\nend IR1", "summary": "ok"})
    assert "namespace IR1" in parse_lean_module_response("Testing IR1...\n" + ir_json + "\n")
    rtl_mixed = (
        "Found bug:\n```verilog\nacc <= acc ^ 1;\n```\n"
        + json.dumps({"rtl_code": "module fixed; endmodule", "summary": "ok"})
    )
    assert parse_rtl_patch_response(rtl_mixed) == "module fixed; endmodule\n"

    # 3. `#print axioms` snippets and prose with `example ... :=` or `import` are rejected
    for bad in (
        "```lean\n#print axioms TheoremV.Proofs.Foo.bar\n```\n",
        json.dumps({"status": "proof", "lean_code": "#print axioms TheoremV.Proofs.Foo.bar", "counterexample": None, "summary": "ok"}),
        "Verified!\n#print axioms TheoremV.Proofs.Foo.bar\nDone.",
        "Found an RTL bug!\nexample input: a := 173, b := 222",
        "Summary of findings:\nimport TheoremV.Ref.ShiftAddMul\nThe DUV has a bug.",
    ):
        assert parse_prover_response(bad, op_ports).status == "error", bad
        assert parse_lean_module_response(bad) == "", bad

    # 4. Fenced markdown rejected by strict_lang=True never falls through to bare-Lean acceptance
    for fenced_bad in (
        "```lean\ntheorem draft : True := sorry\n```\n```lean\ntheorem final : True := trivial\n",
        "```lean\ntheorem t : True := trivial\n\nI verified it.\n",
        "Here is the diff:\n```diff\nimport TheoremV.Ref.ShiftAddMul\n```\n",
    ):
        assert parse_prover_response(fenced_bad, op_ports).status == "error", fenced_bad
        assert parse_lean_module_response(fenced_bad) == "", fenced_bad

    # 5. JSON `lean_code` with leading prose before a fenced Lean block is unwrapped cleanly
    prose_fence_json = json.dumps(
        {
            "status": "proof",
            "lean_code": "Here is the proof:\n```lean\nimport Std\ntheorem t : True := trivial\n```",
            "counterexample": None,
            "summary": "ok",
        }
    )
    r5 = parse_prover_response(prose_fence_json, op_ports)
    assert r5.status == "proof"
    assert r5.lean_code == "import Std\ntheorem t : True := trivial\n"

    # 6. Nested fences inside Lean docstrings (untagged 3-tick and 3-tick inside 4-tick)
    nested_untagged = "```lean\n/-!\nExample:\n```\nhello\n```\n-/\ntheorem t : True := by trivial\n```\n"
    assert "theorem t : True := by trivial" in extract_code_block(nested_untagged, "lean", strict_lang=True)
    four_tick = "````lean\nimport Std\n/-!\nExample:\n```lean\n#eval 1\n```\n-/\ntheorem t : True := trivial\n````\n"
    assert extract_code_block(four_tick, "lean", strict_lang=True).startswith("import Std\n")
    assert parse_prover_response(four_tick, op_ports).lean_code.startswith("import Std\n")

    # 7. Unrelated JSON blocks do not discard valid fenced Lean/Verilog blocks
    sdk_ir = 'Tool output:\n```json\n{"ok": true}\n```\n```lean\nnamespace IR1\ndef eval := 0\nend IR1\n```\n'
    sdk_rtl = 'Bug inputs:\n```json\n{"a": 173, "b": 222}\n```\n```verilog\nmodule m; endmodule\n```\n'
    assert parse_lean_module_response(sdk_ir) == "namespace IR1\ndef eval := 0\nend IR1\n"
    assert parse_rtl_patch_response(sdk_rtl) == "module m; endmodule\n"

    # 8, 9, 10. Async regressions: FallbackAgentBackend+legacy 4-arg prove_edge, 0-operand cex={}, CLI error conv_id
    async def _run_async():
        duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
        ref = IRNode("REF", "ref", task.ref_spec.lean_module, task.ref_spec.lean_namespace, "eval")
        edge = ProofEdge("DUV", "REF", "duv_eq_ref", f"{task.proof_namespace}.Edge_DUV_to_REF")

        class FailingPrimary:
            @asynccontextmanager
            async def open_session(self, task, lean_dir, artifact_store=None):
                raise RuntimeError("no sdk auth")
                yield

        class LegacySession:
            async def prove_edge(self, task, lhs, rhs, edge):
                return "", TokenUsage()

        class LegacyBackend:
            @asynccontextmanager
            async def open_session(self, task, lean_dir, artifact_store=None):
                yield LegacySession()

        fb = FallbackAgentBackend(primary=FailingPrimary(), fallback=LegacyBackend())
        with tempfile.TemporaryDirectory() as td:
            async with fb.open_session(task, Path(td)) as sess:
                res, _ = await _prove_single_edge(
                    task, duv, ref, edge, sess, Path(td), {}, 5.0, asyncio.Semaphore(1), max_edge_retries=2
                )
                assert res.status == "error"
                assert "TypeError" not in (res.error_message or "")

        zero_task = VerificationTask(
            task_id="zero_op",
            rtl_files=(),
            top="zero_op",
            protocol=TransactionProtocol("clk", "rst", True, "start", "done", 1, (), (PortSpec("y", 8),), ("clk", "rst", "start"), ("y", "done")),
            ref_spec=PythonRefSpec("TheoremV.Ref.Zero", "TheoremV.Ref.Zero", "zero_ref", Path("."), (), (PortSpec("y", 8),)),
            duv_wrapper_fn="duv",
            duv_lean_module="D",
            duv_lean_namespace="D",
            proof_namespace="TheoremV.Proofs.Zero",
        )

        class CexZeroSession:
            async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
                return ProverResponse(status="counterexample", counterexample={}, summary="always false"), TokenUsage()

        with tempfile.TemporaryDirectory() as td:
            res_z, _ = await _prove_single_edge(
                zero_task,
                IRNode("DUV", "duv", "D", "D", "eval"),
                IRNode("REF", "ref", "R", "R", "eval"),
                ProofEdge("DUV", "REF", "duv_eq_ref", "TheoremV.Proofs.Zero.Edge_DUV_to_REF"),
                CexZeroSession(),
                Path(td),
                {},
                5.0,
                asyncio.Semaphore(1),
                max_edge_retries=2,
            )
            assert res_z.status == "counterexample"
            assert res_z.counterexample == {}
            assert res_z.attempts == 1

        with tempfile.TemporaryDirectory() as td:
            store = RunArtifactStore(Path(td) / "runs", repo_root=Path(td))

            async def err_runner(cmd, cwd, timeout_s):
                return 0, json.dumps({"event": "result", "result": {"status": "ERROR", "error": "timeout", "conversation_id": "conv-new-123"}}) + "\n", ""

            sess = _AGYCLISession(config=AGYCLIConfig(), workspace_dir=Path(td), runner=err_runner, task_id="t", artifact_store=store)
            try:
                await sess._invoke(model="gemini-helium-high", prompt="p", is_planner=False, action="prove(e)")
                assert False, "expected RuntimeError"
            except RuntimeError:
                pass
            tr = json.loads(store.traces_path.read_text(encoding="utf-8").strip())
            assert tr["conversation_id"] == "conv-new-123"
            assert tr["status"] == "error"

    asyncio.run(_run_async())
