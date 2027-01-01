"""Tests for Phase 3 Step 3.3: XiangShan Fudian FADD(8, 24) benchmark & proof artifacts."""

from __future__ import annotations

from pathlib import Path

from benchmarks.phase3.fudian_fadd import (
    DEFAULT_FADD_MAX_TOKENS,
    FADD_RTL,
    make_fudian_fadd_task,
)
from compiler.cell_registry import COMB_CELL_TYPES, DFF_CELL_TYPES
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import parse_yosys_json
from verification.proof_audit import scan_forbidden_tokens

REPO_ROOT = Path(__file__).resolve().parents[1]
FUDIAN_FADD_PROOFS_DIR = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Proofs" / "FudianFadd"
FUDIAN_FADD_GEN_DIR = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Generated" / "FudianFadd"


def test_make_fudian_fadd_task_config():
    task = make_fudian_fadd_task()
    assert task.task_id == "fudian_fadd_f32"
    assert task.top == "FADD"
    assert task.lean_lib_name == "TheoremVPhase3"
    assert task.protocol.precondition_lean == "inp.rm.toNat < 5"
    assert DEFAULT_FADD_MAX_TOKENS == 10_000_000
    assert task.rtl_files == (FADD_RTL,)


def test_fudian_fadd_rtl_parses_with_zero_unsupported_cells():
    assert FADD_RTL.exists(), f"Missing generated RTL: {FADD_RTL}"
    raw, _ = elaborate_to_yosys_json([FADD_RTL], top="FADD")
    design = parse_yosys_json(raw, top="FADD")
    assert design.top == "FADD"
    unsupported = [
        c.cell_type
        for m in design.modules.values()
        for c in m.cells.values()
        if c.cell_type not in COMB_CELL_TYPES
        and c.cell_type not in DFF_CELL_TYPES
        and c.cell_type not in design.modules
    ]
    assert unsupported == []
    assert len(design.modules) == 11


def test_fudian_fadd_proof_files_present_and_free_of_forbidden_tokens():
    expected_files = [
        "DuvWrapper.lean",
        "SubmoduleSpecs.lean",
        "NearPathSpecs.lean",
        "IR1.lean",
        "SoftFloatBridge.lean",
        "Edge_DUV_to_IR1.lean",
        "Edge_IR1_to_REF.lean",
        "EndToEnd.lean",
    ]
    assert (FUDIAN_FADD_GEN_DIR.parent / "FudianFadd.lean").exists()
    for fname in expected_files:
        p = FUDIAN_FADD_PROOFS_DIR / fname
        assert p.exists(), f"Missing FudianFadd proof file: {p}"
    findings = scan_forbidden_tokens(FUDIAN_FADD_PROOFS_DIR, repo_root=REPO_ROOT)
    assert findings == [], f"Forbidden tokens in FudianFadd proofs: {findings}"
