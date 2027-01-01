"""Tests for Lean 4 proof trust-base auditor (verification/proof_audit.py)."""

from __future__ import annotations

import asyncio
import subprocess
from pathlib import Path
from unittest.mock import patch

from verification.proof_audit import (
    build_edge_audit_snippet,
    count_theorems,
    discover_proof_files,
    is_allowed_axiom,
    parse_axiom_audit,
    scan_forbidden_tokens,
    strip_lean_comments,
    verify_edge_theorem,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_strip_lean_comments_handles_nested_blocks_and_strings():
    src = (
        "/-- Doc comment mentioning sorry and axiom -/\n"
        "/- outer /- nested admit -/ still comment sorry -/\n"
        'def msg := "do not use sorry or axiom"\n'
        "theorem ok : True := trivial -- inline sorry comment\n"
    )
    cleaned = strip_lean_comments(src)
    assert "sorry" not in cleaned
    assert "admit" not in cleaned
    assert "axiom" not in cleaned
    assert count_theorems(src) == 1


def test_forbidden_token_scanner_catches_real_past_mistakes(tmp_path: Path):
    """Prove scanner fails on sorry, admit, and custom axiom declarations."""
    bad_sorry = tmp_path / "BadSorry.lean"
    bad_sorry.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")

    bad_admit = tmp_path / "BadAdmit.lean"
    bad_admit.write_text("theorem t2 : True := by\n  admit\n", encoding="utf-8")

    bad_axiom = tmp_path / "BadAxiom.lean"
    bad_axiom.write_text("axiom fake_hw_sound : False\n", encoding="utf-8")

    hits = scan_forbidden_tokens(tmp_path, repo_root=tmp_path)
    assert len(hits) == 3
    assert any("BadSorry.lean:2" in h and "sorry" in h for h in hits)
    assert any("BadAdmit.lean:2" in h and "admit" in h for h in hits)
    assert any("BadAxiom.lean:1" in h and "axiom" in h for h in hits)


def test_axiom_audit_allowlist_and_rejection():
    """Allow standard + bv_decide LRAT axioms; reject sorryAx and custom axioms."""
    assert is_allowed_axiom("propext")
    assert is_allowed_axiom("Classical.choice")
    assert is_allowed_axiom("Quot.sound")
    assert is_allowed_axiom("TheoremV.SmokeTest.add32_comm._native.bv_decide.ax_1_1")
    assert not is_allowed_axiom("sorryAx")
    assert not is_allowed_axiom("TheoremV.fake_custom_axiom")

    sample_out = (
        "'TheoremV.SmokeTest.add32_comm' depends on axioms: [propext, Classical.choice, Quot.sound, "
        "TheoremV.SmokeTest.add32_comm._native.bv_decide.ax_1_1]\n"
        "'TheoremV.Bad.fake' depends on axioms: [propext, sorryAx, TheoremV.customAx]\n"
    )
    audited, disallowed = parse_axiom_audit(sample_out)
    assert "TheoremV.SmokeTest.add32_comm" in audited
    assert "TheoremV.SmokeTest.add32_comm" not in disallowed
    assert disallowed["TheoremV.Bad.fake"] == ["sorryAx", "TheoremV.customAx"]


def test_empty_cached_build_output_detects_missing_audits():
    """Real past mistake (34cb170): cached lake build emits empty stdout, so 0 theorems audited."""
    audited, disallowed = parse_axiom_audit("")
    assert audited == {}
    assert disallowed == {}


def test_repo_lean_sources_have_zero_forbidden_tokens_and_discover_proofs():
    """Live repo check: all lean/TheoremV sources are clean and SmokeTest is discovered."""
    src_dir = REPO_ROOT / "lean" / "TheoremV"
    assert scan_forbidden_tokens(src_dir, repo_root=REPO_ROOT) == []
    discovered = discover_proof_files(src_dir)
    assert (src_dir / "SmokeTest.lean") in discovered


def test_build_edge_audit_snippet_deduplicates_imports_and_checks_statement():
    snippet = build_edge_audit_snippet(
        edge_module="TheoremV.Proofs.Foo.Edge_IR1_to_REF",
        theorem_name="ir1_eq_ref",
        ref_module="TheoremV.Ref.Foo",
        ref_input_type="TheoremV.Ref.Foo.Input",
        lhs_module="TheoremV.Proofs.Foo.IR1",
        lhs_qualified_fn="TheoremV.Proofs.Foo.IR1.eval",
        rhs_module="TheoremV.Ref.Foo",
        rhs_qualified_fn="TheoremV.Ref.Foo.eval",
    )
    assert snippet.count("import TheoremV.Ref.Foo") == 1
    assert "example (inp : TheoremV.Ref.Foo.Input) : TheoremV.Proofs.Foo.IR1.eval inp = TheoremV.Ref.Foo.eval inp :=" in snippet
    assert "TheoremV.Proofs.Foo.Edge_IR1_to_REF.ir1_eq_ref inp" in snippet
    assert "#print axioms TheoremV.Proofs.Foo.Edge_IR1_to_REF.ir1_eq_ref" in snippet


def test_verify_edge_theorem_rejects_type_mismatch_and_accepts_valid_statement(tmp_path: Path):
    seen_inputs: list[str | None] = []

    def bad_type_runner(cmd, cwd, timeout_s, input_text=None):
        seen_inputs.append(input_text)
        return subprocess.CompletedProcess(
            cmd,
            1,
            "",
            "error: application type mismatch\n  duv_eq_ir1 inp\nargument has type Input, expected function",
        )

    bad = verify_edge_theorem(
        tmp_path,
        edge_module="TheoremV.Proofs.Foo.Edge",
        theorem_name="duv_eq_ir1",
        ref_module="TheoremV.Ref.Foo",
        ref_input_type="TheoremV.Ref.Foo.Input",
        lhs_module="TheoremV.Proofs.Foo.DuvWrapper",
        lhs_qualified_fn="TheoremV.Proofs.Foo.DuvWrapper.eval",
        rhs_module="TheoremV.Proofs.Foo.IR1",
        rhs_qualified_fn="TheoremV.Proofs.Foo.IR1.eval",
        runner=bad_type_runner,
    )
    assert not bad.passed
    assert not bad.type_check_passed
    assert "Theorem type check failed" in bad.error_message
    assert seen_inputs[0] and "duv_eq_ir1 inp" in seen_inputs[0]

    def ok_runner(cmd, cwd, timeout_s, input_text=None):
        return subprocess.CompletedProcess(
            cmd,
            0,
            "'TheoremV.Proofs.Foo.Edge.duv_eq_ir1' depends on axioms: [propext]\n",
            "",
        )

    good = verify_edge_theorem(
        tmp_path,
        edge_module="TheoremV.Proofs.Foo.Edge",
        theorem_name="duv_eq_ir1",
        ref_module="TheoremV.Ref.Foo",
        ref_input_type="TheoremV.Ref.Foo.Input",
        lhs_module="TheoremV.Proofs.Foo.DuvWrapper",
        lhs_qualified_fn="TheoremV.Proofs.Foo.DuvWrapper.eval",
        rhs_module="TheoremV.Proofs.Foo.IR1",
        rhs_qualified_fn="TheoremV.Proofs.Foo.IR1.eval",
        runner=ok_runner,
    )
    assert good.passed
    assert good.type_check_passed
    assert good.disallowed_axioms == {}


def test_prove_edges_parallel_rejects_trivial_true_theorem_and_skips_cache(tmp_path: Path):
    from agent.llm_backend import TokenUsage
    from agent.models import IRNode, ProofEdge, ProverResponse
    from agent.subagent_prover import prove_edges_parallel
    from scripts.verify_phase2 import build_phase2_tasks

    task = build_phase2_tasks(soundness_cycles=10_000)[0]
    duv = IRNode("DUV", "duv", f"{task.proof_namespace}.DuvWrapper", f"{task.proof_namespace}.DuvWrapper", "eval")
    ir1 = IRNode("IR1", "temporal_ir", f"{task.proof_namespace}.IR1", f"{task.proof_namespace}.IR1", "eval")
    edge = ProofEdge(
        "DUV",
        "IR1",
        "duv_eq_ir1",
        f"{task.proof_namespace}.Edge_TypeCheck",
        fingerprint="fp_type_check",
    )

    seen_feedback: list[str | None] = []

    class TrivialProver:
        async def prove_edge(self, task, lhs, rhs, edge, *, feedback=None, conversation_id=None, attempt=1):
            seen_feedback.append(feedback)
            return ProverResponse(
                status="proof",
                lean_code="theorem duv_eq_ir1 : True := trivial\n",
            ), TokenUsage(input_tokens=5)

    def fake_subproc(cmd, cwd, timeout_s, input_text=None):
        if cmd[1] == "build":
            return subprocess.CompletedProcess(cmd, 0, "", "")
        assert cmd == ["lake", "env", "lean", "--stdin"]
        assert input_text is not None and "duv_eq_ir1 inp" in input_text
        return subprocess.CompletedProcess(cmd, 1, "", "error: type mismatch: True vs eq")

    proof_cache = {}
    with patch("agent.subagent_prover._run_subprocess", side_effect=fake_subproc):
        results, _ = asyncio.run(
            prove_edges_parallel(
                task,
                {"DUV": duv, "IR1": ir1},
                [edge],
                TrivialProver(),
                tmp_path,
                proof_cache,
                timeout_s=5.0,
                max_edge_retries=1,
            )
        )

    assert results[0].status == "error"
    assert results[0].attempts == 2
    assert "Theorem type check failed" in results[0].error_message
    assert seen_feedback[0] is None
    assert seen_feedback[1] is not None and "Theorem type check failed" in seen_feedback[1]
    assert "fp_type_check" not in proof_cache


def test_is_allowed_axiom_accepts_private_bv_decide_dagger():
    """Lean 4 appends `✝` (U+271D) when `#print axioms` prints transitive private `bv_decide` axioms."""
    from verification.proof_audit import is_allowed_axiom

    assert is_allowed_axiom(
        "TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1.s2_far_result._native.bv_decide.ax_1_8\u271d"
    )
    assert is_allowed_axiom(
        "TheoremV.Proofs.Foo.bar._native.bv_decide.ax_1_7\u271d"
    )
    assert not is_allowed_axiom("sorryAx")
    assert not is_allowed_axiom("TheoremVPhase3.Fake.customAx\u271d")


def test_lean_workspaces_single_source_and_phase3_forbidden_token_scan(tmp_path: Path):
    """Real past drift: scripts/check.py only scanned lean/TheoremV, skipping lean-phase3/."""
    import pytest

    from verification.proof_audit import lean_dir_for_lib, scan_all_workspaces_forbidden_tokens

    assert lean_dir_for_lib("TheoremV") == "lean"
    assert lean_dir_for_lib("TheoremVPhase3") == "lean-phase3"
    with pytest.raises(ValueError, match="Unknown Lean library"):
        lean_dir_for_lib("TheoremVUnknown")

    bad_phase3 = tmp_path / "lean-phase3" / "TheoremVPhase3" / "Proofs" / "Bad.lean"
    bad_phase3.parent.mkdir(parents=True)
    bad_phase3.write_text("theorem cheat : True := by sorry\n", encoding="utf-8")

    hits = scan_all_workspaces_forbidden_tokens(tmp_path)
    assert len(hits) == 1
    assert "lean-phase3/TheoremVPhase3/Proofs/Bad.lean:1" in hits[0]
    assert "sorry" in hits[0]

    assert scan_all_workspaces_forbidden_tokens(REPO_ROOT) == []
