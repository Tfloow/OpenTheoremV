Verification & Trust Base (``verification/``)
=============================================

The ``verification/`` package enforces TheoremV's three core soundness contracts:
bit-exact translator validation (``>= 10,000`` post-reset cycles), Lean 4 proof trust-base
auditing (zero ``sorry``/``admit``/custom axioms), and confirmed-bug replay on unmodified
RTL—plus Python-AST-to-Lean REF translation and the open-source SymbiYosys + Z3 baseline.

Verification Flows
------------------

.. graphviz::
   :caption: Verification components: soundness gate, proof audit, REF translator, bug replay, and SBY baseline.

   digraph VerificationLayer {
     rankdir=TB;
     node [shape=box, style="rounded,filled", fillcolor="#ecfdf5", color="#059669", fontsize=10];
     edge [color="#475569", fontsize=9];

     subgraph cluster_soundness {
       label="Translator Soundness Gate (diff_validator.py + cocotb_runner.py)";
       style="rounded";
       color="#10b981";
       vecs [label="generate_vectors\n(64 corner cycles + random;\n2-cycle reset warmup)"];
       lean_run [label="lake env lean --run\nCompiled Lean FSM"];
       sim_run [label="cocotb_runner.py\nVerilator (.v/.sv) or GHDL (.vhd)\nRejects post-reset X/Z/U"];
       cmp [label="Bit-exact comparison\nValidationResult.passed_soundness_gate\n(mismatches == 0 && cycles >= 10,000)"];
       vecs -> lean_run -> cmp;
       vecs -> sim_run -> cmp;
     }

     subgraph cluster_audit {
       label="Proof Trust-Base Audit (proof_audit.py)";
       style="rounded";
       color="#f59e0b";
       scan [label="scan_forbidden_tokens\n(strip_lean_comments ->\nzero sorry / admit / axiom)"];
       build [label="lake build <module>\n+ lake env lean"];
       ax [label="parse_axiom_audit / verify_edge_theorem\nAllow only propext, Classical.choice,\nQuot.sound, bv_decide LRAT axioms"];
       scan -> build -> ax;
     }

     subgraph cluster_other {
       label="REF Translation, Bug Replay & Formal Baseline";
       style="rounded";
       color="#6366f1";
       reftr [label="ref_translator.py\ntranslate_python_ref_to_lean\n(pure Python AST -> Lean Nat/BitVec)"];
       replay [label="bug_replay.py\nconfirm_bug_in_sim\n(unmodified RTL vs Python REF)"];
       sby [label="sby_baseline.py\nrun_sby_bmc\n(SymbiYosys smtbmc z3)"];
     }
   }

Code Behavior, Edge Cases & Missing Guards
------------------------------------------

- **Working-tree mutation & single-clock assumption** (``verification/diff_validator.py``):
  ``validate_rtl_against_lean`` writes directly to ``lean/TheoremV/Generated/<Top>.lean``
  even for ad-hoc calls. Only ``sorted(top_ana.clock_ports)[0]`` is driven in cocotb;
  multi-clock designs are not rejected and extra clock ports remain undriven. Neither
  ``lake build`` nor ``lake env lean --run`` passes a ``timeout`` guard.
- **Sequential circuits without ``reset_port``** (``verification/diff_validator.py``, ``verification/cocotb_runner.py``):
  When ``reset_port=None``, ``warmup_cycles`` is ``0``, so any uninitialized sequential
  register outputting ``X``/``Z``/``U`` on cycle 0 triggers an ``AssertionError`` in
  ``_read_signal_int``.
- **Proof discovery & transitive axiom checks** (``verification/proof_audit.py``):
  ``discover_proof_files`` skips ``TheoremV/Generated/`` and only selects files where
  ``count_theorems(...) > 0`` (though ``scan_forbidden_tokens`` still scans every ``.lean``
  file under ``lean/TheoremV/``). ``audit_all_proofs`` requires ``len(file_audited) >= 1``
  per proof file (relying on transitive ``#print axioms``) and defaults
  ``build_time_gate_s=15.0`` (overridden to ``180.0`` in ``scripts/check.py``).
- **Restricted Python REF AST subset** (``verification/ref_translator.py``):
  ``_PyToLeanExprEmitter`` lowers intermediate expressions to unbounded Lean ``Nat`` and
  explicitly rejects binary ``Sub`` (``-``), unary ``-``/``~``, chained comparisons, loops,
  and ``if`` statements without an ``else`` or trailing ``return``. Bit-width truncation only
  occurs at ``mask(x, w)`` calls and final ``BitVec.ofNat`` return fields.
- **Observation window in bug replay** (``verification/bug_replay.py``):
  When ``protocol.done_port`` is set, ``confirm_bug_in_sim`` searches
  ``sim_rows[warmup_cycles + 1:]`` for the first ``done == 1`` cycle, so a design asserting
  ``done`` on the launch cycle itself would not be matched until a later cycle.
- **Missing ``sby`` binary handling** (``verification/sby_baseline.py``):
  ``run_sby_bmc`` strips ``VIRTUAL_ENV`` from ``PATH`` so ``sby`` uses system Python with
  ``click``; if ``sby`` is not installed, ``subprocess.run`` raises ``FileNotFoundError``
  rather than returning ``SbyBaselineResult(status="ERROR")``.
