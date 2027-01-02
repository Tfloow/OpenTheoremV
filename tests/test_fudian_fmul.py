"""Failing-first TDD tests for Phase 3 Step 3.4: XiangShan Fudian FMUL(8, 24).

Encodes the intended Step 3.4 contract from `PHASE-3.md`:
- `benchmarks/phase3/fudian_fmul.py` task definition, `10M` token cap (Decision D2),
  and three-way differential gate entrypoint.
- `FMUL.v` elaboration in both hierarchical (`flatten=False`) and flattened
  (`flatten=True`) modes with zero unsupported Yosys cells.
- Translated `TheoremVPhase3.Ref.SoftFloatF32Mul` reference module.
- Generated `FudianFmul` package and `Proofs/FudianFmul` proof files free of
  forbidden tokens (`sorry`, `admit`, custom axioms).
- Recorded baselines and hierarchical-vs-flattened ablation in
  `benchmarks/phase3/runs/fudian_fmul_baselines.json`.
"""

from __future__ import annotations

import json
from pathlib import Path

from compiler.cell_registry import COMB_CELL_TYPES, DFF_CELL_TYPES
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import parse_yosys_json
from verification.proof_audit import scan_forbidden_tokens

REPO_ROOT = Path(__file__).resolve().parents[1]
FMUL_RTL = REPO_ROOT / "benchmarks" / "phase3" / "generated_rtl" / "FMUL.v"
FUDIAN_FMUL_REF = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Ref" / "SoftFloatF32Mul.lean"
FUDIAN_FMUL_GEN_DIR = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Generated" / "FudianFmul"
FUDIAN_FMUL_PROOFS_DIR = REPO_ROOT / "lean-phase3" / "TheoremVPhase3" / "Proofs" / "FudianFmul"
FUDIAN_FMUL_BASELINES = REPO_ROOT / "benchmarks" / "phase3" / "runs" / "fudian_fmul_baselines.json"


def _unsupported_cells(design) -> list[str]:
    return [
        c.cell_type
        for m in design.modules.values()
        for c in m.cells.values()
        if c.cell_type not in COMB_CELL_TYPES
        and c.cell_type not in DFF_CELL_TYPES
        and c.cell_type not in design.modules
    ]


def test_make_fudian_fmul_task_config():
    from benchmarks.phase3.fudian_fmul import (
        DEFAULT_FMUL_MAX_TOKENS,
        FMUL_RTL as BENCH_FMUL_RTL,
        make_fudian_fmul_task,
        run_fudian_fmul_three_way_gate,
    )

    task = make_fudian_fmul_task()
    assert task.task_id == "fudian_fmul_f32"
    assert task.top == "FMUL"
    assert task.lean_lib_name == "TheoremVPhase3"
    assert task.protocol.mode == "combinational"
    assert task.protocol.precondition_lean == "inp.rm.toNat < 5"
    assert DEFAULT_FMUL_MAX_TOKENS == 10_000_000
    assert task.rtl_files == (BENCH_FMUL_RTL,)
    assert task.use_lean_package is True
    assert task.duv_lean_module == "TheoremVPhase3.Generated.FudianFmul"
    assert task.duv_lean_namespace == "TheoremVPhase3.Generated.FudianFmul.FMUL"
    assert task.proof_namespace == "TheoremVPhase3.Proofs.FudianFmul"
    assert callable(run_fudian_fmul_three_way_gate)


def test_fudian_fmul_rtl_parses_hierarchical_and_flattened_with_zero_unsupported_cells():
    assert FMUL_RTL.exists(), f"Missing generated RTL: {FMUL_RTL}"

    raw_hier, _ = elaborate_to_yosys_json([FMUL_RTL], top="FMUL", flatten=False)
    design_hier = parse_yosys_json(raw_hier, top="FMUL")
    assert design_hier.top == "FMUL"
    assert _unsupported_cells(design_hier) == []
    assert len(design_hier.modules) == 11

    raw_flat, _ = elaborate_to_yosys_json([FMUL_RTL], top="FMUL", flatten=True)
    design_flat = parse_yosys_json(raw_flat, top="FMUL")
    assert design_flat.top == "FMUL"
    assert _unsupported_cells(design_flat) == []
    assert list(design_flat.modules.keys()) == ["FMUL"]


def test_fudian_fmul_ref_file_present_and_free_of_forbidden_tokens():
    assert FUDIAN_FMUL_REF.exists(), f"Missing translated SoftFloat f32_mul REF: {FUDIAN_FMUL_REF}"
    findings = scan_forbidden_tokens(FUDIAN_FMUL_REF, repo_root=REPO_ROOT)
    assert findings == [], f"Forbidden tokens in SoftFloatF32Mul.lean: {findings}"


def test_fudian_fmul_generated_and_proof_files_present_and_free_of_forbidden_tokens():
    assert (FUDIAN_FMUL_GEN_DIR.parent / "FudianFmul.lean").exists(), (
        f"Missing FudianFmul barrel file: {FUDIAN_FMUL_GEN_DIR.parent / 'FudianFmul.lean'}"
    )
    for fname in ("DuvWrapper.lean", "EndToEnd.lean"):
        p = FUDIAN_FMUL_PROOFS_DIR / fname
        assert p.exists(), f"Missing FudianFmul proof file: {p}"
    findings = scan_forbidden_tokens(FUDIAN_FMUL_PROOFS_DIR, repo_root=REPO_ROOT)
    assert findings == [], f"Forbidden tokens in FudianFmul proofs: {findings}"


def test_fudian_fmul_baselines_and_hierarchy_ablation_recorded():
    assert FUDIAN_FMUL_BASELINES.exists(), f"Missing Step 3.4 baselines report: {FUDIAN_FMUL_BASELINES}"
    data = json.loads(FUDIAN_FMUL_BASELINES.read_text(encoding="utf-8"))

    gate = data["three_way_differential_gate"]
    assert gate["rtl_vs_duv_vectors"] >= 10_000
    assert gate["rtl_vs_duv_mismatches"] == 0
    assert gate["native_vs_ref_vectors"] >= 100_000
    assert gate["native_vs_ref_mismatches"] == 0
    assert gate["rtl_vs_native_mismatches"] == 0

    baselines = data["baselines"]
    assert "sby_z3_commutativity_miter" in baselines
    assert "ours_without_speculated_ir" in baselines
    assert "hierarchy_ablation" in baselines
    ablation = baselines["hierarchy_ablation"]
    assert "hierarchical" in ablation
    assert "flattened" in ablation
    for variant in ("hierarchical", "flattened"):
        for metric in ("wall_time_s", "proof_loc", "theorem_count", "lean_build_time_s", "peak_rss_mib", "tokens"):
            assert metric in ablation[variant], f"Missing {metric} in hierarchy_ablation.{variant}"

    proved = data["ours_with_speculated_ir"]
    assert proved["outcome"] == "PROVED"
    assert proved["sorry_count"] == 0
    assert proved["admit_count"] == 0
    assert proved["custom_axioms"] == 0
