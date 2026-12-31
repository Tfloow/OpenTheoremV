"""Automated verification that Sphinx documentation stays synchronized with live source code."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

from compiler.cell_registry import COMB_CELL_TYPES, DFF_CELL_TYPES

REPO_ROOT = Path(__file__).resolve().parent.parent
SOURCE_INDEX_PATH = REPO_ROOT / "docs" / "_ext" / "source_index.py"


def _load_source_index():
    spec = importlib.util.spec_from_file_location("theoremv_docs_source_index", SOURCE_INDEX_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_every_python_module_in_packages_is_indexed_and_tests_excluded(tmp_path: Path):
    """Every `.py` module in agent/, compiler/, verification/ must be indexed; tests/ excluded."""
    si = _load_source_index()
    outputs = si.generate_docs_fragments(REPO_ROOT, tmp_path)

    expected_modules: set[str] = set()
    for pkg in ("agent", "compiler", "verification"):
        for py_file in (REPO_ROOT / pkg).rglob("*.py"):
            if "__pycache__" in py_file.parts:
                continue
            parts = list(py_file.relative_to(REPO_ROOT).with_suffix("").parts)
            mod_name = ".".join(parts[:-1] if parts[-1] == "__init__" else parts)
            expected_modules.add(mod_name)

    collected = si.collect_python_modules(REPO_ROOT)
    collected_names = {m.module for m in collected}
    assert collected_names == expected_modules
    assert not any(m.startswith("tests") for m in collected_names)

    inv_text = outputs["python_inventory"].read_text(encoding="utf-8")
    for mod_name in expected_modules:
        assert f":py:mod:`{mod_name}`" in inv_text, f"Missing {mod_name} in python_inventory.rst"

    for pkg in ("agent", "compiler", "verification"):
        pkg_text = outputs[f"api_{pkg}"].read_text(encoding="utf-8")
        pkg_expected = {m for m in expected_modules if m == pkg or m.startswith(f"{pkg}.")}
        for mod_name in pkg_expected:
            assert f"   {mod_name}\n" in pkg_text, f"Missing {mod_name} in api_{pkg}.rst"


def test_every_lean_module_is_indexed_with_default_target_distinction(tmp_path: Path):
    """Every `.lean` module under lean/TheoremV/ must be indexed with accurate Lake target classification."""
    si = _load_source_index()
    outputs = si.generate_docs_fragments(REPO_ROOT, tmp_path)

    lean_dir = REPO_ROOT / "lean"
    expected_lean_mods = {
        ".".join(p.relative_to(lean_dir).with_suffix("").parts)
        for p in (lean_dir / "TheoremV").rglob("*.lean")
    }
    assert expected_lean_mods, "Expected Lean modules under lean/TheoremV/"

    lake_cfg, lean_mods = si.collect_lean_modules(REPO_ROOT)
    indexed_names = {m.module for m in lean_mods}
    assert indexed_names == expected_lean_mods

    # Default Lake target (lean/TheoremV.lean) must only include Runtime and SmokeTest
    default_mods = {m.module for m in lean_mods if m.in_default_lake_target}
    assert default_mods == set(lake_cfg.root_imports)
    assert {"TheoremV.Runtime", "TheoremV.SmokeTest"} <= default_mods

    # Ref/, Generated/, Proofs/ must not be marked as default Lake target
    for m in lean_mods:
        if m.category in ("ref", "generated", "proofs"):
            assert not m.in_default_lake_target, f"{m.module} should not be in default Lake target"

    lean_rst = outputs["lean_index"].read_text(encoding="utf-8")
    for mod_name in expected_lean_mods:
        assert f"``{mod_name}``" in lean_rst, f"Missing Lean module {mod_name} in lean_index.rst"
    assert f"**{len(expected_lean_mods)}**" in lean_rst


def test_cell_registry_table_matches_live_counts_and_cells(tmp_path: Path):
    """Generated Yosys cell table must match live COMB_CELL_TYPES and DFF_CELL_TYPES exactly."""
    si = _load_source_index()
    outputs = si.generate_docs_fragments(REPO_ROOT, tmp_path)

    comb_entries, dff_entries = si.collect_cell_registry()
    assert {e.cell_type for e in comb_entries} == set(COMB_CELL_TYPES)
    assert {e.cell_type for e in dff_entries} == set(DFF_CELL_TYPES)

    cell_rst = outputs["cell_registry"].read_text(encoding="utf-8")
    assert f"**{len(COMB_CELL_TYPES)} combinational cells**" in cell_rst
    assert f"**{len(DFF_CELL_TYPES)} sequential DFF cells**" in cell_rst
    assert f"**{len(COMB_CELL_TYPES) + len(DFF_CELL_TYPES)} total supported Yosys RTLIL cells**" in cell_rst

    for ctype in sorted(COMB_CELL_TYPES | DFF_CELL_TYPES):
        assert f"``{ctype}``" in cell_rst, f"Missing Yosys cell {ctype} in cell_registry.rst"
