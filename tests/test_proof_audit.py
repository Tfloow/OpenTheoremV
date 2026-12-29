"""Tests for Lean 4 proof trust-base auditor (verification/proof_audit.py)."""

from __future__ import annotations

from pathlib import Path

from verification.proof_audit import (
    count_theorems,
    discover_proof_files,
    is_allowed_axiom,
    parse_axiom_audit,
    scan_forbidden_tokens,
    strip_lean_comments,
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
