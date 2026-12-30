"""Sphinx configuration for TheoremV source-derived documentation."""

from __future__ import annotations

import re
import sys
from pathlib import Path

DOCS_DIR = Path(__file__).resolve().parent
REPO_ROOT = DOCS_DIR.parent

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(DOCS_DIR / "_ext"))

from source_index import generate_docs_fragments  # noqa: E402

# -- Project information -----------------------------------------------------

project = "TheoremV"
copyright = "2026, TheoremV Contributors"
author = "TheoremV Contributors"
release = "0.1.0"

# -- General configuration ---------------------------------------------------

extensions = [
    "sphinx.ext.autodoc",
    "sphinx.ext.autosummary",
    "sphinx.ext.napoleon",
    "sphinx.ext.graphviz",
    "sphinx.ext.viewcode",
]

templates_path = ["_templates"]
exclude_patterns = ["_build", "Thumbs.db", ".DS_Store", "_generated/cell_registry.rst", "_generated/lean_index.rst", "_generated/python_inventory.rst"]

# Keep builds 100% offline-reproducible with local Graphviz SVG rendering
graphviz_output_format = "svg"
graphviz_dot_args = [
    "-Gfontname=IBM Plex Sans,Helvetica Neue,Helvetica,Arial,sans-serif",
    "-Gbgcolor=transparent",
    "-Nfontname=IBM Plex Sans,Helvetica Neue,Helvetica,Arial,sans-serif",
    "-Efontname=IBM Plex Sans,Helvetica Neue,Helvetica,Arial,sans-serif",
]

# Autodoc / Autosummary configuration
autosummary_generate = True
autodoc_member_order = "bysource"
autodoc_typehints = "description"
autodoc_default_options = {
    "members": True,
    "undoc-members": True,
    "show-inheritance": True,
    "ignore-module-all": True,
}
napoleon_google_docstring = True
napoleon_numpy_docstring = False
napoleon_use_param = True
napoleon_use_rtype = True

# -- HTML theme (Shibuya + Braun override) -----------------------------------

html_theme = "shibuya"
html_title = "TheoremV documentation"
html_static_path = ["_static"]
html_css_files = ["braun.css"]
html_theme_options = {
    "accent_color": "tomato",
    "toctree_collapse": False,
    "nav_links": [
        {"title": "Architecture", "url": "architecture/index"},
        {"title": "Lean 4 layer", "url": "lean/index"},
        {"title": "Python API", "url": "api/index"},
    ],
}

# -- Docstring normalization (Markdown-style lists -> clean rST) -------------

_LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+")
_SINGLE_BACKTICK_RE = re.compile(r"(?<!`)(?<!:)`([^`\n]+)`(?!`_?)(?!:)")


def _normalize_markdown_docstring(app, what, name, obj, options, lines) -> None:
    """Ensure Markdown-style bullet/numbered lists in source docstrings render cleanly in rST.

    Inserts blank lines around list blocks and nested list indentation changes
    (avoiding docutils 'Unexpected indentation' warnings without editing source
    docstrings) and converts standalone single-backtick code spans into rST
    double-backtick inline literals.
    """
    out: list[str] = []
    list_indent: int | None = None
    for line in lines:
        m_item = _LIST_ITEM_RE.match(line)
        is_blank = not line.strip()
        cur_indent = len(line) - len(line.lstrip(" "))

        if m_item:
            if out and out[-1].strip() and (list_indent is None or cur_indent != list_indent):
                out.append("")
            list_indent = cur_indent
        elif is_blank:
            list_indent = None
        elif list_indent is not None:
            # Non-blank, non-list line: only a continuation if indented past the list marker
            if cur_indent <= list_indent:
                if out and out[-1].strip():
                    out.append("")
                list_indent = None

        normalized = _SINGLE_BACKTICK_RE.sub(r"``\1``", line)
        out.append(normalized)

    lines[:] = out


def _on_config_inited(app, config) -> None:
    """Regenerate all source-derived `.rst` tables and API manifests before autosummary runs."""
    generate_docs_fragments(REPO_ROOT, DOCS_DIR / "_generated")


def setup(app) -> dict[str, object]:
    app.connect("config-inited", _on_config_inited)
    app.connect("autodoc-process-docstring", _normalize_markdown_docstring)
    return {"version": "0.1", "parallel_read_safe": True, "parallel_write_safe": True}
