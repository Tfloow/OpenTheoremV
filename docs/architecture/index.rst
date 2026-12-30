System Architecture
===================

TheoremV combines three Python packages (``compiler/``, ``verification/``, ``agent/``) with
a Lean 4 formal verification layer (``lean/TheoremV/``) to prove cycle-accurate RTL
implementations equivalent to executable golden reference specifications.

End-to-End Dataflow
-------------------

.. graphviz::
   :caption: End-to-end TheoremV architecture across compiler/, verification/, agent/, and lean/.

   digraph TheoremVSystem {
     rankdir=LR;
     node [shape=box, style="rounded,filled", fillcolor="#f8fafc", color="#475569", fontsize=10];
     edge [color="#64748b", fontsize=9];

     subgraph cluster_inputs {
       label="Inputs";
       style="rounded,dashed";
       color="#94a3b8";
       rtl [label="RTL Sources\n(.v / .sv / .vhd)"];
       pyref [label="Python Golden REF\n(PythonRefSpec)"];
     }

     subgraph cluster_compiler {
       label="compiler/";
       style="rounded";
       color="#3b82f6";
       fe [label="frontend.py\nGHDL + Yosys"];
       ir [label="ir.py + dep_analysis.py\nDesign IR & Cone Split"];
       emit [label="lean_emitter.py\n+ cell_registry.py"];
       fe -> ir -> emit;
     }

     subgraph cluster_verif {
       label="verification/";
       style="rounded";
       color="#10b981";
       sound [label="diff_validator.py\n+ cocotb_runner.py\n(>= 10,000 cycles)"];
       reftr [label="ref_translator.py\nPy AST -> Lean REF"];
       audit [label="proof_audit.py\nKernel & Axiom Audit"];
       replay [label="bug_replay.py\ncocotb Bug Replay"];
       sby [label="sby_baseline.py\nSymbiYosys + Z3"];
     }

     subgraph cluster_agent {
       label="agent/";
       style="rounded";
       color="#8b5cf6";
       orch [label="orchestrator.py\nStages 1a, 1b, 2, 3"];
       filt [label="diff_filter.py\nLean Native Filter"];
       prover [label="subagent_prover.py\nParallel Prover + Cache"];
       backends [label="agy_backend.py / agy_cli_backend.py\nFallbackAgentBackend / ScriptedBackend"];
       artifacts [label="run_artifacts.py\nrun.log + traces.jsonl"];
       orch -> filt;
       orch -> prover;
       prover -> backends;
       orch -> backends;
       backends -> artifacts;
     }

     subgraph cluster_lean {
       label="lean/TheoremV/";
       style="rounded";
       color="#f59e0b";
       rt [label="Default Target\nRuntime.lean + SmokeTest.lean"];
       gen [label="Generated/*.lean\nCompiled RTL FSMs"];
       ref [label="Ref/*.lean\nTranslated Golden REFs"];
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
     sound -> orch [label="soundness gate"];
     ref -> orch;
     orch -> proofs;
     prover -> audit;
     orch -> replay [label="Stage 3 triage"];
     rt -> gen [style=dashed];
     rt -> proofs [style=dashed];
   }

Subsystem Deep Dives
--------------------

.. toctree::
   :maxdepth: 2

   compiler
   verification
   agent

Known Divergences from ``paper.pdf``
------------------------------------

Every intentional divergence from *QiMeng-TheoremV* (``paper.pdf``) is tracked in
``AGENTS.md`` and verified by ``tests/test_repo_hygiene.py``:

.. list-table:: Tracked Divergences from ``paper.pdf``
   :header-rows: 1
   :widths: 20 25 30 25

   * - Area
     - ``paper.pdf``
     - Repository Implementation
     - Rationale
   * - VHDL support
     - Verilog and SystemVerilog via Yosys
     - Adds VHDL-2008 via ``ghdl --synth --out=verilog`` into Yosys (``compiler/frontend.py``)
     - User requirement for VHDL RTL
   * - Golden references & testbenches
     - Native Verilog simulation, C/C++ (SoftFloat, NVDLA), Sail ISA
     - Adds Python + cocotb (Verilator/GHDL), Python-AST-to-Lean REF translation, and cocotb bug replay (``verification/diff_validator.py``, ``verification/ref_translator.py``, ``verification/bug_replay.py``)
     - User requirement; C/C++ and Sail planned for Phases 3–4
   * - LLM & agent runtime
     - Claude Code ``v2.1.319``, ``DeepSeek-V4.1-Flash-1017``, commercial LLMs
     - Antigravity SDK (``agent/agy_backend.py``) + CLI (``agent/agy_cli_backend.py``) with ``FallbackAgentBackend`` and ``ScriptedBackend`` (``agent/llm_backend.py``)
     - Terms of service compliance for Phase 2+
   * - Mathlib dependency
     - Lean ``v4.29.0`` with Mathlib
     - Lean ``v4.29.0`` core (``BitVec``, ``bv_decide``) in Phases 0–2
     - Keeps incremental builds fast until Phase 3
   * - Formal baseline
     - X-EPIC GalaxFV HEC
     - SymbiYosys (``sby``) + Z3 (``verification/sby_baseline.py``)
     - Zero proprietary EDA tools
   * - Per-output function shape
     - ``add.outputs { a := x_out, b := b }.y``
     - Dedicated ``out_<port>`` functions alongside ``outputs`` (``compiler/lean_emitter.py``)
     - Avoids evaluating sibling output cones while preserving Fig. 4(c) semantics
   * - Memory cell lowering (``$mem_v2``)
     - Register files and memories in PicoRV32 / RIDECORE
     - ``MemArray`` helpers in ``lean/TheoremV/Runtime.lean``; ``$mem_v2`` lowering deferred
     - Deferred to Phases 3–4
   * - Two-phase clocking & async reset
     - Two-phase rising/falling-edge stepping
     - Single-phase ``step``; async reset/load evaluated at ``step`` boundary
     - Sufficient for single-clock Phase 1–3 circuits

Documentation Tooling Choices
-----------------------------

Prototype experiments conducted on this repository settled the Sphinx toolchain:

- **Python API extraction (``autodoc`` + ``autosummary`` vs. ``sphinx-autoapi``)**:
  All 22 modules in ``agent/``, ``compiler/``, and ``verification/`` import cleanly without
  mocking under ``uv`` because ``cocotb`` and ``google-antigravity`` are declared in
  ``[project].dependencies``. Both tools produced identical docutils warnings (~23–24) on
  raw Markdown-style bullet lists in existing docstrings. ``autodoc`` + ``autosummary`` with
  a lightweight ``autodoc-process-docstring`` normalizer in ``docs/conf.py`` yields exact
  runtime signatures, zero extra dependencies beyond ``sphinx``, and **0 warnings**.
- **Diagrams (Graphviz vs. Mermaid)**:
  ``sphinx.ext.graphviz`` renders SVG locally via ``/usr/bin/dot`` at build time with zero
  network or CDN requests, guaranteeing offline reproducibility.
- **Lean 4 indexing (lightweight Python indexer vs. ``doc-gen4``)**:
  ``lean/lake-manifest.json`` has zero external dependencies (``"packages": []``) under
  ``leanprover/lean4:v4.29.0``. A Python indexer reusing ``verification.proof_audit.strip_lean_comments``
  runs in milliseconds offline, requires no ``lakefile.toml`` modifications, and indexes all
  modules across the default Lake target, ``Ref/``, ``Generated/``, and ``Proofs/``.
