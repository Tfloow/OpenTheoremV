Lean 4 layer (``lean/``)
========================

The ``lean/`` directory holds the Lean 4 bit-vector runtime, smoke tests, translated golden references, compiler-emitted RTL state machines, and kernel-checked equivalence proofs.

Default Lake target and on-demand modules
-----------------------------------------

``lean/lakefile.toml`` sets ``defaultTargets = ["TheoremV"]``, and ``lean/TheoremV.lean`` imports only ``TheoremV.Runtime`` and ``TheoremV.SmokeTest``. Running ``lake build`` compiles those two modules only. Other directories under ``lean/TheoremV/`` build on demand.

- **Default target.** ``TheoremV.Runtime`` and ``TheoremV.SmokeTest`` compile under ``lake build``. ``TheoremV.RTL`` defines ``BitVec`` operations matching Yosys RTLIL cells plus ``MemArray`` helpers, and ``SmokeTest`` checks ``bv_decide`` with ``#print axioms``.
- **``TheoremV/Ref/``.** ``verification/ref_translator.py`` generates these modules from Python golden references. Stage 1a builds them on demand via ``lake build TheoremV.Ref.<Name>``.
- **``TheoremV/Generated/``.** ``compiler/lean_emitter.py`` generates these RTL state machines. Stage 1b builds them on demand via ``lake build TheoremV.Generated.<Mod>``. ``.gitignore`` excludes newly generated files.
- **``TheoremV/Proofs/``.** ``agent/orchestrator.py`` and ``agent/subagent_prover.py`` write per-task wrappers, Speculated IRs, edge proofs, and ``EndToEnd`` compositions here. ``verification/proof_audit.py`` audits every proof file. ``.gitignore`` excludes newly generated files.

Live Lean 4 module index
------------------------

The tables below come directly from ``lean/lean-toolchain``, ``lean/lakefile.toml``, ``lean/TheoremV.lean``, and every ``.lean`` file under ``lean/TheoremV/``.

.. include:: ../_generated/lean_index.rst
