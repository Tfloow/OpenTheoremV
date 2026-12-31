System architecture
===================

TheoremV combines three Python packages (``compiler/``, ``verification/``, and ``agent/``) with a Lean 4 layer in ``lean/TheoremV/``. Together they compile RTL designs to Lean 4 state machines, validate translation against open-source simulators, and prove equivalence to golden reference models.

End-to-end dataflow
-------------------

.. graphviz::
   :caption: End-to-end TheoremV architecture across compiler/, verification/, agent/, and lean/.

   digraph TheoremVSystem {
     rankdir=LR;
     node [shape=box, style="filled", fillcolor="#F9F7F2", color="#1C1B19", fontcolor="#1C1B19", fontsize=10, penwidth=1];
     edge [color="#58554E", fontcolor="#58554E", fontsize=9, penwidth=1];

     subgraph cluster_inputs {
       label="Inputs";
       style="dashed";
       color="#D2CDC2";
       fontcolor="#58554E";
       rtl [label="RTL sources\n(.v / .sv / .vhd)", fillcolor="#EAE6DC"];
       pyref [label="Python golden REF\n(PythonRefSpec)", fillcolor="#EAE6DC"];
     }

     subgraph cluster_compiler {
       label="compiler/";
       style="solid";
       color="#1C1B19";
       fontcolor="#1C1B19";
       fe [label="frontend.py\nGHDL and Yosys"];
       ir [label="ir.py and dep_analysis.py\nDesign IR and cone split"];
       emit [label="lean_emitter.py\nand cell_registry.py"];
       fe -> ir -> emit;
     }

     subgraph cluster_verif {
       label="verification/";
       style="solid";
       color="#2E6B4E";
       fontcolor="#2E6B4E";
       sound [label="diff_validator.py\nand cocotb_runner.py\n(>= 10,000 cycles)"];
       reftr [label="ref_translator.py\nPython AST to Lean REF"];
       audit [label="proof_audit.py\nKernel and axiom audit"];
       replay [label="bug_replay.py\ncocotb bug replay"];
       sby [label="sby_baseline.py\nSymbiYosys and Z3"];
     }

     subgraph cluster_agent {
       label="agent/";
       style="solid";
       color="#D94E1F";
       fontcolor="#D94E1F";
       orch [label="orchestrator.py\nStages 1a, 1b, 2, 3"];
       filt [label="diff_filter.py\nLean native filter"];
       prover [label="subagent_prover.py\nParallel prover and cache"];
       backends [label="agy_backend.py / agy_cli_backend.py\nFallbackAgentBackend / ScriptedBackend"];
       artifacts [label="run_artifacts.py\nrun.log and traces.jsonl", fillcolor="#EAE6DC"];
       orch -> filt;
       orch -> prover;
       prover -> backends;
       orch -> backends;
       backends -> artifacts;
     }

     subgraph cluster_lean {
       label="lean/TheoremV/";
       style="solid";
       color="#58554E";
       fontcolor="#1C1B19";
       rt [label="Default target\nRuntime.lean and SmokeTest.lean", fillcolor="#EAE6DC"];
       gen [label="Generated/*.lean\nCompiled RTL FSMs"];
       ref [label="Ref/*.lean\nTranslated golden REFs"];
       proofs [label="Proofs/<Task>/*.lean\nDuvWrapper, IRs, Edges, EndToEnd"];
     }

     rtl -> fe;
     rtl -> sound;
     rtl -> replay;
     rtl -> sby;
     pyref -> reftr;
     emit -> gen;
     gen -> sound;
     reftr -> ref;
     sound -> orch [label="soundness gate", color="#2E6B4E", fontcolor="#2E6B4E"];
     ref -> orch;
     orch -> proofs;
     prover -> audit;
     orch -> replay [label="Stage 3 triage", color="#B82E24", fontcolor="#B82E24"];
     rt -> gen [style=dashed];
     rt -> proofs [style=dashed];
   }

Subsystems
----------

.. toctree::
   :maxdepth: 2

   compiler
   verification
   agent

Known divergences from ``paper.pdf``
------------------------------------

``AGENTS.md`` tracks every divergence from ``paper.pdf``, and ``tests/test_repo_hygiene.py`` checks that every listed file carries a divergence note.

.. list-table:: Tracked divergences from ``paper.pdf``
   :header-rows: 1
   :widths: 20 25 30 25

   * - Area
     - ``paper.pdf``
     - Repository implementation
     - Reason or status
   * - VHDL support
     - Verilog and SystemVerilog via Yosys
     - Adds VHDL-2008 via ``ghdl --synth --out=verilog`` into Yosys (``compiler/frontend.py``)
     - User requirement for VHDL RTL
   * - Golden references and testbenches
     - Native Verilog simulation, C/C++ (SoftFloat, NVDLA), Sail ISA
     - Adds Python and cocotb (Verilator and GHDL), Python-AST-to-Lean REF translation, and cocotb bug replay (``verification/diff_validator.py``, ``verification/ref_translator.py``, ``verification/bug_replay.py``)
     - User requirement. C/C++ and Sail paths are planned for Phases 3 to 4.
   * - LLM and agent runtime
     - Claude Code ``v2.1.319``, ``DeepSeek-V4.1-Flash-1017``, commercial LLMs
     - Antigravity SDK (``agent/agy_backend.py``) and CLI (``agent/agy_cli_backend.py``) with ``FallbackAgentBackend`` and ``ScriptedBackend`` (``agent/llm_backend.py``)
     - Terms of service compliance for Phase 2+
   * - Mathlib dependency
     - Lean ``v4.29.0`` with Mathlib
     - Lean ``v4.29.0`` core (``BitVec``, ``bv_decide``) in Phases 0 to 2
     - Keeps incremental builds fast until Phase 3
   * - Formal baseline
     - X-EPIC GalaxFV HEC
     - SymbiYosys (``sby``) and Z3 (``verification/sby_baseline.py``)
     - Zero proprietary EDA tools
   * - Per-output function shape
     - ``add.outputs { a := x_out, b := b }.y``
     - Dedicated ``out_<port>`` functions alongside ``outputs`` (``compiler/lean_emitter.py``)
     - Avoids evaluating sibling output cones while keeping Fig. 4(c) zeroed-input semantics
   * - Memory cell lowering (``$mem_v2``)
     - Register files and memories in PicoRV32 and RIDECORE
     - ``MemArray`` helpers in ``lean/TheoremV/Runtime.lean``. ``$mem_v2`` lowering is deferred.
     - Deferred to Phases 3 to 4
   * - Two-phase clocking and async reset
     - Two-phase rising-edge and falling-edge stepping
     - Single-phase ``step``. Async reset and load evaluate at the ``step`` boundary.
     - Sufficient for single-clock Phase 1 to 3 circuits

Documentation toolchain choices
-------------------------------

Prototype builds on this repository settled three Sphinx design choices.

- **Python API extraction.** All 22 modules in ``agent/``, ``compiler/``, and ``verification/`` import under ``uv`` with no mocks because ``pyproject.toml`` declares ``cocotb`` and ``google-antigravity``. Both ``autodoc`` with ``autosummary`` (10.35s, 24 warnings) and ``sphinx-autoapi`` (11.02s, 23 warnings) hit the same docutils warnings on Markdown bullet lists inside existing docstrings. We chose ``sphinx.ext.autodoc`` with ``sphinx.ext.autosummary`` and an ``autodoc-process-docstring`` normalizer in ``docs/conf.py``. It needs no extra packages beyond ``sphinx``, reads exact runtime signatures, and builds with 0 warnings under ``-W --keep-going``.
- **Diagram rendering.** ``sphinx.ext.graphviz`` invokes ``/usr/bin/dot`` at build time to produce local SVG files. Unlike default Mermaid setups, it makes no external CDN requests and builds offline.
- **Lean 4 indexing.** ``lean/lake-manifest.json`` has zero external packages under ``leanprover/lean4:v4.29.0``. A Python indexer in ``docs/_ext/source_index.py`` reuses ``verification.proof_audit.strip_lean_comments``. It runs in under 50ms offline, leaves ``lean/lakefile.toml`` untouched, and indexes all 32 ``.lean`` files across the default Lake target, ``Ref/``, ``Generated/``, and ``Proofs/``.
