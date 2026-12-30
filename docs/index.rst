TheoremV documentation
======================

TheoremV is a clean-room, open-source reproduction of *QiMeng-TheoremV* (Cao et al., ``arXiv:2611.36857``). It proves cycle-accurate RTL designs equivalent to golden reference models in Lean 4 using Speculated IRs.

Sphinx builds every API page, Yosys cell table, and Lean 4 module index directly from the source files in ``agent/``, ``compiler/``, ``verification/``, and ``lean/`` via ``docs/_ext/source_index.py``. This site excludes ``tests/``.

Build locally offline
---------------------

.. code-block:: bash

   uv sync --frozen --group docs
   uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html

Sphinx writes the HTML output to ``docs/_build/html/index.html``. Graphviz (``dot``) renders all diagrams to SVG locally with no network requests.

Contents
--------

.. toctree::
   :maxdepth: 2

   architecture/index
   lean/index
   api/index
