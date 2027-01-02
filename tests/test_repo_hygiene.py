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
    assert "google-antigravity" in dep_names, "Add `google-antigravity` to [project].dependencies in pyproject.toml"
    assert "pytest" in dep_names, "Add `pytest` to [project].dependencies in pyproject.toml"
    assert (REPO_ROOT / "uv.lock").exists(), "Run `uv lock` so uv.lock stays checked in"


def _extract_string_values(node: ast.AST, str_env: dict[str, str]) -> list[str]:
    """Collect string values from constants, f-strings, lists/tuples, and tracked variables."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return [node.value]
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for v in node.values:
            parts.extend(_extract_string_values(v, str_env))
        return ["".join(parts)] if parts else []
    if isinstance(node, ast.FormattedValue):
        return _extract_string_values(node.value, str_env)
    if isinstance(node, ast.Name) and node.id in str_env:
        return [str_env[node.id]]
    if isinstance(node, (ast.List, ast.Tuple)):
        out: list[str] = []
        for elt in node.elts:
            out.extend(_extract_string_values(elt, str_env))
        return out
    return []


def find_proprietary_eda_hits(tree: ast.AST, rel_path: str = "<string>") -> list[str]:
    """Scan a Python AST for proprietary EDA invocations across args, kwargs, f-strings, and vars."""
    str_env: dict[str, str] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                str_env[node.targets[0].id] = node.value.value

    hits: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            for arg in [*node.args, *(kw.value for kw in node.keywords)]:
                for val in _extract_string_values(arg, str_env):
                    if PROPRIETARY_CMD_RE.search(val):
                        hits.append(f"{rel_path}:{node.lineno}: proprietary EDA token in call arg {val!r}")
    return hits


def test_no_proprietary_eda_invocations_in_python_sources():
    """Enforce AGENTS.md Contract #1 (Zero Proprietary EDA) across compiler/, verification/, agent/, scripts/."""
    hits: list[str] = []
    for folder in ("compiler", "verification", "agent", "scripts"):
        for py_file in sorted((REPO_ROOT / folder).rglob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            hits.extend(find_proprietary_eda_hits(tree, str(py_file.relative_to(REPO_ROOT))))
    assert not hits, f"Proprietary EDA invocations are forbidden (AGENTS.md Contract #1): {hits}"


HARDCODED_WORKSPACE_TERNARY_RE = re.compile(r"==\s*['\"]TheoremVPhase3['\"]")


def test_no_hardcoded_lean_workspace_ternary_outside_proof_audit():
    """Real past drift (7ec9139): workspace dir mapping was copy-pasted in 6 places across agent/.

    Use `verification.proof_audit.lean_dir_for_lib` or `VerificationTask.proofs_dir_hint` instead.
    """
    hits: list[str] = []
    for folder in ("compiler", "verification", "agent", "scripts"):
        for py_file in sorted((REPO_ROOT / folder).rglob("*.py")):
            rel = py_file.relative_to(REPO_ROOT)
            if rel.as_posix() == "verification/proof_audit.py":
                continue
            for lineno, line in enumerate(py_file.read_text(encoding="utf-8").splitlines(), start=1):
                if HARDCODED_WORKSPACE_TERNARY_RE.search(line):
                    hits.append(f"{rel}:{lineno}: {line.strip()}")
    assert not hits, (
        "Hardcoded `TheoremVPhase3` workspace check found. Use "
        "`verification.proof_audit.lean_dir_for_lib` or `VerificationTask.proofs_dir_hint`: "
        f"{hits}"
    )
