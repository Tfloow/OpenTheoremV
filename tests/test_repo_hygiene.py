"""Repository-wide structural & contract hygiene checks."""

from __future__ import annotations

import ast
import re
import tomllib
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

PROPRIETARY_EDA_TOKENS = (
    "galaxfv",
    "jaspergold",
    "vc_formal",
    "xcelium",
    "questa",
    "vivado",
    "vcs",
)
PROPRIETARY_CMD_RE = re.compile(
    r"\b(" + "|".join(re.escape(t) for t in PROPRIETARY_EDA_TOKENS) + r")\b",
    re.IGNORECASE,
)


def _extract_divergence_table_paths(agents_md: str) -> list[str]:
    """Extract backticked `.py` / `.lean` file paths from AGENTS.md Known Divergences table."""
    in_table = False
    paths: list[str] = []
    for line in agents_md.splitlines():
        if line.lower().startswith("## known divergences"):
            in_table = True
            continue
        if in_table and line.startswith("## "):
            break
        if in_table and line.startswith("|"):
            for token in re.findall(r"`([^`]+)`", line):
                if token.endswith((".py", ".lean")) and "/" in token:
                    paths.append(token)
    return list(dict.fromkeys(paths))


def test_agents_divergence_table_files_exist_and_carry_docstring_note():
    """Every .py/.lean file listed in AGENTS.md Known Divergences must exist and note the divergence."""
    agents_md = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
    paths = _extract_divergence_table_paths(agents_md)
    assert paths, "Expected at least one file path in AGENTS.md Known Divergences table"

    missing_files = []
    missing_notes = []
    for rel in paths:
        p = REPO_ROOT / rel
        if not p.exists():
            missing_files.append(rel)
            continue
        text = p.read_text(encoding="utf-8")
        if "Divergence" not in text or "paper.pdf" not in text:
            missing_notes.append(rel)

    assert not missing_files, f"AGENTS.md Known Divergences references non-existent files: {missing_files}"
    assert not missing_notes, (
        f"Files listed in AGENTS.md Known Divergences are missing a `Divergence from paper.pdf` "
        f"docstring/header note: {missing_notes}"
    )


def test_pyproject_declares_core_dependencies_and_uv_lock_exists():
    """Real past mistake (34cb170 -> 356a7c1): cocotb and pytest must be declared in pyproject.toml."""
    data = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    deps = data.get("project", {}).get("dependencies", [])
    dep_names = {re.split(r"[<>=!~\s\[]", d, maxsplit=1)[0].lower() for d in deps}
    assert "cocotb" in dep_names, "Add `cocotb` to [project].dependencies in pyproject.toml"
    assert "pytest" in dep_names, "Add `pytest` to [project].dependencies in pyproject.toml"
    assert (REPO_ROOT / "uv.lock").exists(), "Run `uv lock` so uv.lock stays checked in"


def test_no_proprietary_eda_invocations_in_python_sources():
    """Enforce AGENTS.md Contract #1 (Zero Proprietary EDA) across compiler/, verification/, agent/, scripts/."""
    hits: list[str] = []
    for folder in ("compiler", "verification", "agent", "scripts"):
        for py_file in sorted((REPO_ROOT / folder).rglob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    # Inspect string literal arguments to subprocess/command calls
                    for arg in node.args:
                        if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                            if PROPRIETARY_CMD_RE.search(arg.value):
                                hits.append(
                                    f"{py_file.relative_to(REPO_ROOT)}:{node.lineno}: "
                                    f"proprietary EDA token in call arg {arg.value!r}"
                                )
                        elif isinstance(arg, (ast.List, ast.Tuple)):
                            for elt in arg.elts:
                                if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                    if PROPRIETARY_CMD_RE.search(elt.value):
                                        hits.append(
                                            f"{py_file.relative_to(REPO_ROOT)}:{node.lineno}: "
                                            f"proprietary EDA token in command list {elt.value!r}"
                                        )
    assert not hits, f"Proprietary EDA invocations are forbidden (AGENTS.md Contract #1): {hits}"
