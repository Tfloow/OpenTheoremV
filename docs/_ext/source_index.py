"""Source-derived documentation indexer for TheoremV.

Reads live Python ASTs (`agent/`, `compiler/`, `verification/`), the Yosys cell
registry (`compiler/cell_registry.py`), and the Lean 4 tree (`lean/lakefile.toml`,
`lean/TheoremV.lean`, `lean/TheoremV/**/*.lean`) to generate reStructuredText
reference tables and autosummary manifests at Sphinx build time.

This module is also imported by `tests/test_docs_index.py` so automated checks
verify that every Python module, Lean module, and Yosys cell count in the
generated docs matches the live source tree.
"""

from __future__ import annotations

import ast
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from compiler.cell_registry import (
    COMB_CELL_EMITTERS,
    COMB_CELL_TYPES,
    DFF_CELL_EMITTERS,
    DFF_CELL_TYPES,
)
from verification.proof_audit import strip_lean_comments

DOCUMENTED_PYTHON_PACKAGES: Tuple[str, ...] = ("agent", "compiler", "verification")

_LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_LEAN_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:@\[[^\]]*\]\s*)*(structure|inductive|abbrev|def|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
_LEAN_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", re.MULTILINE)


@dataclass(frozen=True)
class PythonModuleInfo:
    """AST-derived metadata for one Python module."""

    module: str
    package: str
    rel_path: str
    loc: int
    classes: Tuple[str, ...]
    functions: Tuple[str, ...]
    summary: str


@dataclass(frozen=True)
class LeanModuleInfo:
    """Source-derived metadata for one Lean 4 module under `lean/TheoremV/`."""

    module: str
    rel_path: str
    category: str  # "default_target", "ref", "generated", "proofs", "other"
    in_default_lake_target: bool
    loc: int
    imports: Tuple[str, ...]
    namespaces: Tuple[str, ...]
    structures: Tuple[str, ...]
    defs: Tuple[str, ...]
    theorems: Tuple[str, ...]
    printed_axioms: Tuple[str, ...]


@dataclass(frozen=True)
class LakeConfigInfo:
    """Parsed metadata from `lean/lean-toolchain`, `lean/lakefile.toml`, and `lean/TheoremV.lean`."""

    toolchain: str
    package_name: str
    default_targets: Tuple[str, ...]
    lean_libs: Tuple[str, ...]
    root_imports: Tuple[str, ...]


@dataclass(frozen=True)
class CellRegistryEntry:
    """Metadata for one supported Yosys RTLIL cell."""

    cell_type: str
    kind: str  # "comb" or "dff"
    category: str
    emitter_name: str


def _first_docstring_line(doc: str | None) -> str:
    if not doc:
        return ""
    for line in doc.splitlines():
        s = line.strip()
        if s:
            return s
    return ""


def collect_python_modules(
    repo_root: Path,
    packages: Sequence[str] = DOCUMENTED_PYTHON_PACKAGES,
) -> List[PythonModuleInfo]:
    """Scan `packages` using Python `ast` and return sorted module descriptors."""
    infos: List[PythonModuleInfo] = []
    for pkg in packages:
        pkg_dir = repo_root / pkg
        if not pkg_dir.is_dir():
            continue
        for py_file in sorted(pkg_dir.rglob("*.py")):
            if "__pycache__" in py_file.parts:
                continue
            rel = py_file.relative_to(repo_root)
            parts = list(rel.with_suffix("").parts)
            if parts[-1] == "__init__":
                mod_name = ".".join(parts[:-1])
            else:
                mod_name = ".".join(parts)

            text = py_file.read_text(encoding="utf-8")
            tree = ast.parse(text, filename=str(py_file))
            classes = tuple(
                node.name
                for node in tree.body
                if isinstance(node, ast.ClassDef) and not node.name.startswith("_")
            )
            functions = tuple(
                node.name
                for node in tree.body
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and not node.name.startswith("_")
            )
            loc = sum(1 for ln in text.splitlines() if ln.strip())
            summary = _first_docstring_line(ast.get_docstring(tree))
            infos.append(
                PythonModuleInfo(
                    module=mod_name,
                    package=pkg,
                    rel_path=str(rel.as_posix()),
                    loc=loc,
                    classes=classes,
                    functions=functions,
                    summary=summary,
                )
            )
    return infos


def _classify_comb_cell(cell_type: str) -> str:
    if cell_type.startswith("$_"):
        return "Gate-level (1-bit)"
    if cell_type in {"$pos", "$not", "$neg", "$reduce_and", "$reduce_or", "$reduce_bool", "$reduce_xor", "$reduce_xnor", "$logic_not"}:
        return "Word-level unary"
    if cell_type in {"$shl", "$sshl", "$shr", "$sshr", "$shift", "$shiftx"}:
        return "Word-level shift"
    if cell_type in {"$mux", "$pmux"}:
        return "Word-level mux"
    return "Word-level binary"


def _classify_dff_cell(cell_type: str) -> str:
    if cell_type.startswith("$_"):
        if "ADFF" in cell_type:
            return "Gate-level async-reset DFF (modeled at step boundary)"
        if "SDFF" in cell_type:
            return "Gate-level sync-reset DFF"
        return "Gate-level DFF / DFFE"
    if cell_type in {"$adff", "$adffe", "$aldff"}:
        return "Word-level async-reset/load DFF (modeled at step boundary)"
    return "Word-level sync DFF"


def collect_cell_registry() -> Tuple[List[CellRegistryEntry], List[CellRegistryEntry]]:
    """Inspect live `COMB_CELL_EMITTERS` and `DFF_CELL_EMITTERS` from `compiler.cell_registry`."""
    comb_entries = [
        CellRegistryEntry(
            cell_type=ctype,
            kind="comb",
            category=_classify_comb_cell(ctype),
            emitter_name=COMB_CELL_EMITTERS[ctype].__name__,
        )
        for ctype in sorted(COMB_CELL_TYPES)
    ]
    dff_entries = [
        CellRegistryEntry(
            cell_type=ctype,
            kind="dff",
            category=_classify_dff_cell(ctype),
            emitter_name=DFF_CELL_EMITTERS[ctype].__name__,
        )
        for ctype in sorted(DFF_CELL_TYPES)
    ]
    return comb_entries, dff_entries


def collect_lake_config(repo_root: Path) -> LakeConfigInfo:
    """Parse `lean/lean-toolchain`, `lean/lakefile.toml`, and `lean/TheoremV.lean`."""
    lean_dir = repo_root / "lean"
    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    lake_data = tomllib.loads((lean_dir / "lakefile.toml").read_text(encoding="utf-8"))
    default_targets = tuple(lake_data.get("defaultTargets", []))
    lean_libs = tuple(lib.get("name", "") for lib in lake_data.get("lean_lib", []) if lib.get("name"))

    root_file = lean_dir / "TheoremV.lean"
    root_cleaned = strip_lean_comments(root_file.read_text(encoding="utf-8"))
    root_imports = tuple(_LEAN_IMPORT_RE.findall(root_cleaned))
    return LakeConfigInfo(
        toolchain=toolchain,
        package_name=str(lake_data.get("name", "")),
        default_targets=default_targets,
        lean_libs=lean_libs,
        root_imports=root_imports,
    )


def collect_lean_modules(repo_root: Path) -> Tuple[LakeConfigInfo, List[LeanModuleInfo]]:
    """Index every `.lean` module under `lean/TheoremV/` using comment-stripped structural parsing."""
    lake_cfg = collect_lake_config(repo_root)
    default_set = set(lake_cfg.root_imports)
    lean_dir = repo_root / "lean"
    src_dir = lean_dir / "TheoremV"

    modules: List[LeanModuleInfo] = []
    for lean_file in sorted(src_dir.rglob("*.lean")):
        rel_to_lean = lean_file.relative_to(lean_dir)
        mod_name = ".".join(rel_to_lean.with_suffix("").parts)
        rel_to_src = lean_file.relative_to(src_dir).parts

        in_default = mod_name in default_set
        if in_default:
            category = "default_target"
        elif rel_to_src and rel_to_src[0] == "Ref":
            category = "ref"
        elif rel_to_src and rel_to_src[0] == "Generated":
            category = "generated"
        elif rel_to_src and rel_to_src[0] == "Proofs":
            category = "proofs"
        else:
            category = "other"

        raw = lean_file.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        loc = sum(1 for ln in raw.splitlines() if ln.strip())
        imports = tuple(dict.fromkeys(_LEAN_IMPORT_RE.findall(cleaned)))
        namespaces = tuple(dict.fromkeys(_LEAN_NS_RE.findall(cleaned)))

        structures: List[str] = []
        defs: List[str] = []
        theorems: List[str] = []
        for kind, name in _LEAN_DECL_RE.findall(cleaned):
            if kind in ("structure", "inductive"):
                if name not in structures:
                    structures.append(name)
            elif kind in ("def", "abbrev"):
                if name not in defs:
                    defs.append(name)
            elif kind in ("theorem", "lemma"):
                if name not in theorems:
                    theorems.append(name)

        printed_axioms = tuple(dict.fromkeys(_LEAN_PRINT_AXIOMS_RE.findall(cleaned)))
        modules.append(
            LeanModuleInfo(
                module=mod_name,
                rel_path=str(lean_file.relative_to(repo_root).as_posix()),
                category=category,
                in_default_lake_target=in_default,
                loc=loc,
                imports=imports,
                namespaces=namespaces,
                structures=tuple(structures),
                defs=tuple(defs),
                theorems=tuple(theorems),
                printed_axioms=printed_axioms,
            )
        )
    return lake_cfg, modules


def _rst_code(text: str) -> str:
    return f"``{text}``" if text else "none"


def _rst_list_table(
    title: str,
    headers: Sequence[str],
    rows: Sequence[Sequence[str]],
    widths: Sequence[int] | None = None,
) -> List[str]:
    lines = [f".. list-table:: {title}", "   :header-rows: 1"]
    if widths:
        lines.append(f"   :widths: {' '.join(str(w) for w in widths)}")
    lines.append("")
    lines.append(f"   * - {headers[0]}")
    for h in headers[1:]:
        lines.append(f"     - {h}")
    for row in rows:
        lines.append(f"   * - {row[0]}")
        for cell in row[1:]:
            lines.append(f"     - {cell}")
    lines.append("")
    return lines


def _render_cell_registry_rst() -> str:
    comb_entries, dff_entries = collect_cell_registry()
    total = len(comb_entries) + len(dff_entries)
    lines: List[str] = [
        ".. Auto-generated from compiler/cell_registry.py at Sphinx build time.",
        "",
        f"Live counts derived from ``compiler/cell_registry.py``: "
        f"**{len(comb_entries)} combinational cells** (``COMB_CELL_TYPES``) + "
        f"**{len(dff_entries)} sequential DFF cells** (``DFF_CELL_TYPES``) = "
        f"**{total} total supported Yosys RTLIL cells**.",
        "",
    ]

    comb_rows = [
        [_rst_code(e.cell_type), e.category, _rst_code(e.emitter_name)]
        for e in comb_entries
    ]
    lines.extend(
        _rst_list_table(
            f"Combinational Yosys Cells ({len(comb_entries)})",
            ["Cell Type", "Category", "Emitter Function"],
            comb_rows,
            widths=[25, 45, 30],
        )
    )

    dff_rows = [
        [_rst_code(e.cell_type), e.category, _rst_code(e.emitter_name)]
        for e in dff_entries
    ]
    lines.extend(
        _rst_list_table(
            f"Sequential DFF Yosys Cells ({len(dff_entries)})",
            ["Cell Type", "Category", "Emitter Function"],
            dff_rows,
            widths=[25, 50, 25],
        )
    )
    return "\n".join(lines)


def _render_python_inventory_rst(py_modules: Sequence[PythonModuleInfo]) -> str:
    lines: List[str] = [
        ".. Auto-generated from Python ASTs in agent/, compiler/, verification/.",
        "",
        f"Total indexed Python modules: **{len(py_modules)}** "
        f"(``tests/`` intentionally excluded).",
        "",
    ]
    rows = []
    for m in py_modules:
        cls_str = ", ".join(_rst_code(c) for c in m.classes[:5])
        if len(m.classes) > 5:
            cls_str += f" (+{len(m.classes) - 5})"
        fn_str = ", ".join(_rst_code(f) for f in m.functions[:5])
        if len(m.functions) > 5:
            fn_str += f" (+{len(m.functions) - 5})"
        rows.append([
            f":py:mod:`{m.module}`",
            _rst_code(m.rel_path),
            str(m.loc),
            cls_str or "none",
            fn_str or "none",
        ])

    lines.extend(
        _rst_list_table(
            f"Python module inventory ({len(py_modules)} modules)",
            ["Module", "Source file", "LOC", "Public classes", "Public functions"],
            rows,
            widths=[20, 22, 6, 26, 26],
        )
    )
    return "\n".join(lines)


def _render_package_api_rst(package: str, py_modules: Sequence[PythonModuleInfo]) -> str:
    pkg_mods = [m for m in py_modules if m.package == package]
    title = f"``{package}`` package API"
    lines = [
        ".. Auto-generated from Python ASTs at Sphinx build time.",
        "",
        title,
        "=" * len(title),
        "",
        f"Indexed **{len(pkg_mods)}** modules from ``{package}/``.",
        "",
        ".. autosummary::",
        "   :toctree: _autosummary",
        "   :template: autosummary/module.rst",
        "",
    ]
    for m in pkg_mods:
        lines.append(f"   {m.module}")
    lines.append("")
    return "\n".join(lines)


def _render_lean_index_rst(lake_cfg: LakeConfigInfo, lean_modules: Sequence[LeanModuleInfo]) -> str:
    by_cat: Dict[str, List[LeanModuleInfo]] = {
        "default_target": [],
        "ref": [],
        "generated": [],
        "proofs": [],
        "other": [],
    }
    for m in lean_modules:
        by_cat.setdefault(m.category, []).append(m)

    total_theorems = sum(len(m.theorems) for m in lean_modules)
    lines: List[str] = [
        ".. Auto-generated from lean/lakefile.toml, lean/TheoremV.lean, and lean/TheoremV/**/*.lean.",
        "",
        f"- **Lean toolchain.** ``{lake_cfg.toolchain}`` (from ``lean/lean-toolchain``).",
        f"- **Lake package.** ``{lake_cfg.package_name}`` (from ``lean/lakefile.toml``).",
        f"- **Default Lake targets.** {', '.join(_rst_code(t) for t in lake_cfg.default_targets)}.",
        f"- **Root imports in ``lean/TheoremV.lean``.** {', '.join(_rst_code(i) for i in lake_cfg.root_imports)}.",
        f"- **Indexed Lean modules.** **{len(lean_modules)}** total "
        f"(default target: **{len(by_cat['default_target'])}**, "
        f"Ref: **{len(by_cat['ref'])}**, "
        f"Generated: **{len(by_cat['generated'])}**, "
        f"Proofs: **{len(by_cat['proofs'])}**), "
        f"with **{total_theorems}** ``theorem`` and ``lemma`` declarations.",
        "",
    ]

    sections = [
        (
            "default_target",
            "Default Lake target modules (``lake build TheoremV``)",
            "Imported directly by ``lean/TheoremV.lean`` and compiled by default.",
        ),
        (
            "ref",
            "Golden reference modules (``lean/TheoremV/Ref/``)",
            "Translated from Python golden references by ``verification/ref_translator.py``. "
            "Not in ``lean/TheoremV.lean``. Built on demand via ``lake build TheoremV.Ref.<Name>``.",
        ),
        (
            "generated",
            "Generated RTL FSM modules (``lean/TheoremV/Generated/``)",
            "Emitted by ``compiler/lean_emitter.py``. Not in ``lean/TheoremV.lean``. "
            "New files are gitignored and built on demand via ``lake build TheoremV.Generated.<Mod>``.",
        ),
        (
            "proofs",
            "Proof artifact modules (``lean/TheoremV/Proofs/``)",
            "Per-benchmark wrappers, Speculated IRs, edge proofs, and ``EndToEnd`` compositions. "
            "Not in ``lean/TheoremV.lean``. Audited by ``verification/proof_audit.py``.",
        ),
    ]

    for cat_key, heading, desc in sections:
        mods = by_cat.get(cat_key, [])
        if not mods:
            continue
        lines.extend([heading, "-" * len(heading), "", desc, ""])
        rows = []
        for m in mods:
            decls_parts = []
            if m.structures:
                decls_parts.append(f"{len(m.structures)} struct")
            if m.defs:
                decls_parts.append(f"{len(m.defs)} def/abbrev")
            if m.theorems:
                decls_parts.append(f"{len(m.theorems)} thm")
            decls_str = ", ".join(decls_parts) or "none"
            axioms_str = ", ".join(_rst_code(a) for a in m.printed_axioms) if m.printed_axioms else "none"
            rows.append([
                _rst_code(m.module),
                _rst_code(m.rel_path),
                str(m.loc),
                decls_str,
                axioms_str,
            ])
        lines.extend(
            _rst_list_table(
                f"{heading} ({len(mods)} modules)",
                ["Lean module", "Source file", "LOC", "Declarations", "``#print axioms`` targets"],
                rows,
                widths=[28, 28, 6, 16, 22],
            )
        )

    return "\n".join(lines)


def generate_docs_fragments(repo_root: Path, out_dir: Path) -> Dict[str, Path]:
    """Generate all source-derived `.rst` fragments into `out_dir`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    py_modules = collect_python_modules(repo_root)
    lake_cfg, lean_modules = collect_lean_modules(repo_root)

    outputs: Dict[str, Path] = {}

    cell_path = out_dir / "cell_registry.rst"
    cell_path.write_text(_render_cell_registry_rst(), encoding="utf-8")
    outputs["cell_registry"] = cell_path

    inv_path = out_dir / "python_inventory.rst"
    inv_path.write_text(_render_python_inventory_rst(py_modules), encoding="utf-8")
    outputs["python_inventory"] = inv_path

    for pkg in DOCUMENTED_PYTHON_PACKAGES:
        pkg_path = out_dir / f"api_{pkg}.rst"
        pkg_path.write_text(_render_package_api_rst(pkg, py_modules), encoding="utf-8")
        outputs[f"api_{pkg}"] = pkg_path

    lean_path = out_dir / "lean_index.rst"
    lean_path.write_text(_render_lean_index_rst(lake_cfg, lean_modules), encoding="utf-8")
    outputs["lean_index"] = lean_path

    return outputs
