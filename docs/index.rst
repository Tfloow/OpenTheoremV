TheoremV Documentation
======================

Clean-room, open-source reproduction of *QiMeng-TheoremV* (Cao et al., ``arXiv:2611.36857``):
agentic Lean 4 theorem proving with Speculated IRs for large-scale RTL formal verification.

All module APIs, Yosys cell-support tables, and Lean 4 module indices on this site are
**derived directly from source code** (``agent/``, ``compiler/``, ``verification/``, and
``lean/``) at Sphinx build time via ``docs/_ext/source_index.py``. The ``tests/`` directory
is intentionally excluded from this documentation site.

Building Locally (Offline)
--------------------------

.. code-block:: bash

   uv sync --frozen --group docs
   uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html

The HTML output is written locally to ``docs/_build/html/index.html``. All diagrams are
rendered to SVG locally via Graphviz (``dot``) with zero external CDN requests.

Documentation Map
-----------------

.. toctree::
   :maxdepth: 2

   architecture/index
   lean/index
   api/index
