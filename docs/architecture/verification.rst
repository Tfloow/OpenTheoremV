Verification and trust base (``verification/``)
===============================================

The ``verification/`` package enforces three contracts: bit-exact translator validation over at least 10,000 post-reset cycles, Lean 4 proof trust-base auditing with zero ``sorry``, ``admit``, or custom axioms, and confirmed-bug replay on unmodified RTL. It also translates Python golden references to Lean 4 and runs the open-source SymbiYosys and Z3 baseline.

Verification flows
------------------

.. graphviz::
   :caption: Verification components: soundness gate, proof audit, REF translator, bug replay, and SBY baseline.

   digraph VerificationLayer {
     rankdir=TB;
     node [shape=box, style="filled", fillcolor="#F9F7F2", color="#1C1B19", fontcolor="#1C1B19", fontsize=10, penwidth=1];
     edge [color="#58554E", fontcolor="#58554E", fontsize=9, penwidth=1];

     subgraph cluster_soundness {
       label="Translator soundness gate (diff_validator.py and cocotb_runner.py)";
       style="solid";
       color="#2E6B4E";
       fontcolor="#2E6B4E";
       vecs [label="generate_vectors\n64 corner cycles and random vectors\n2-cycle reset warmup", fillcolor="#EAE6DC"];
       lean_run [label="lake env lean --run\nCompiled Lean FSM"];
       sim_run [label="cocotb_runner.py\nVerilator (.v/.sv) or GHDL (.vhd)\nRejects post-reset X, Z, U"];
       cmp [label="Bit-exact comparison\nValidationResult.passed_soundness_gate\n(mismatches == 0 and cycles >= 10,000)", color="#2E6B4E", penwidth=1.5];
       vecs -> lean_run -> cmp;
       vecs -> sim_run -> cmp;
     }

     subgraph cluster_audit {
       label="Proof trust-base audit (proof_audit.py)";
       style="solid";
       color="#D94E1F";
       fontcolor="#D94E1F";
       scan [label="scan_forbidden_tokens\nstrip_lean_comments then check\nzero sorry, admit, axiom"];
       build [label="lake build <module>\nand lake env lean"];
       ax [label="parse_axiom_audit / verify_edge_theorem\nAllows propext, Classical.choice,\nQuot.sound, bv_decide LRAT axioms", color="#D94E1F", penwidth=1.5];
       scan -> build -> ax;
     }

     subgraph cluster_other {
       label="REF translation, bug replay, and formal baseline";
       style="solid";
       color="#58554E";
       fontcolor="#1C1B19";
       reftr [label="ref_translator.py\ntranslate_python_ref_to_lean\nPure Python AST to Lean Nat/BitVec"];
       replay [label="bug_replay.py\nconfirm_bug_in_sim\nUnmodified RTL vs Python REF", color="#B82E24", penwidth=1.5];
       sby [label="sby_baseline.py\nrun_sby_bmc\nSymbiYosys smtbmc z3"];
     }
   }

Code behavior, edge cases, and missing guards
---------------------------------------------

The current ``verification/`` implementation has six notable behaviors and missing guards.

- **Working-tree writes and single-clock assumption.** In ``verification/diff_validator.py``, ``validate_rtl_against_lean`` writes generated Lean files directly into ``lean/TheoremV/Generated/<Top>.lean``, even for ad-hoc calls. It drives only ``sorted(top_ana.clock_ports)[0]`` in cocotb. Multi-clock designs are not rejected, and extra clock ports remain undriven. Neither ``lake build`` nor ``lake env lean --run`` sets a timeout.
- **Sequential designs without ``reset_port``.** When ``reset_port`` is ``None`` in ``verification/diff_validator.py``, ``warmup_cycles`` is ``0``. Any uninitialized register that emits ``X``, ``Z``, or ``U`` on cycle 0 causes ``_read_signal_int`` in ``verification/cocotb_runner.py`` to raise ``AssertionError``.
- **Proof discovery and transitive axiom checks.** In ``verification/proof_audit.py``, ``discover_proof_files`` skips ``TheoremV/Generated/`` and selects only files with at least one ``theorem`` or ``lemma`` declaration. ``scan_forbidden_tokens`` still scans every ``.lean`` file under ``lean/TheoremV/``. ``audit_all_proofs`` requires at least one ``#print axioms`` output per proof file (relying on transitive checking) and defaults ``build_time_gate_s`` to ``15.0``, which ``scripts/check.py`` overrides to ``180.0``.
- **Restricted Python REF AST subset.** In ``verification/ref_translator.py``, ``_PyToLeanExprEmitter`` lowers intermediate expressions to unbounded Lean ``Nat``. It rejects binary ``Sub`` (``-``), unary ``-`` and ``~``, chained comparisons, loops, and ``if`` blocks without an ``else`` or trailing ``return``. Bit-width wrapping happens only at explicit ``mask(x, w)`` calls and final ``BitVec.ofNat`` return fields.
- **Bug replay observation window.** When ``protocol.done_port`` is set in ``verification/bug_replay.py``, ``confirm_bug_in_sim`` scans ``sim_rows[warmup_cycles + 1:]`` for the first cycle with ``done == 1``. A design that asserts ``done`` on the launch cycle itself is not matched on that cycle.
- **Missing ``sby`` binary.** In ``verification/sby_baseline.py``, ``run_sby_bmc`` removes ``VIRTUAL_ENV`` from ``PATH`` so ``sby`` uses system Python with ``click``. If ``sby`` is not installed, ``subprocess.run`` raises ``FileNotFoundError`` instead of returning ``SbyBaselineResult(status="ERROR")``.
