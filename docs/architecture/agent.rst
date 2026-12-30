Agentic Prover & Orchestrator (``agent/``)
==========================================

The ``agent/`` package implements TheoremV's Speculated-IR verification state machine:
Stage 1 (REF translation + DUV soundness gate), Stage 2 (propose, native Lean differential
filtering, parallel edge proving with fingerprint caching, revision/subdivision, and
transitivity composition), and Stage 3 (closed-loop cocotb bug confirmation and RTL repair).

Orchestrator State Machine
--------------------------

.. graphviz::
   :caption: TheoremVOrchestrator state machine across Stages 1a, 1b, 2, and 3.

   digraph AgentOrchestrator {
     rankdir=TB;
     node [shape=box, style="rounded,filled", fillcolor="#f5f3ff", color="#7c3aed", fontsize=10];
     edge [color="#475569", fontsize=9];

     s1a [label="Stage 1a: Translate & Build REF\ntranslate_python_ref_to_lean -> lake build"];
     s1b [label="Stage 1b: Compile DUV & Soundness Gate\nvalidate_rtl_against_lean (>= 10,000 cycles)\nemit_duv_wrapper_lean"];
     propose [label="Stage 2: Propose Initial Speculated IRs\nsession.propose_ir_chain -> lake build"];
     filter [label="Stage 2a: Native Lean Diff Filter\nrun_lean_diff_filter (uncached edges)"];
     prove [label="Stage 2b: Parallel Subagent Proving\nprove_edges_parallel (Semaphore + proof_cache\n+ bounded tactic retries + verify_edge_theorem)"];
     compose [label="Stage 2c: Compose & Kernel Audit\nemit_end_to_end_composition_lean\n_audit_composed_module -> PROVED", fillcolor="#ecfdf5", color="#059669"];

     triage [shape=diamond, label="DUV(cex) != REF(cex)?\n(_triage_counterexample)", fillcolor="#fef3c7", color="#d97706"];
     revise [label="Flawed IR: session.revise_ir\nRebuild revised IR"];
     subdiv [label="Timeout: session.subdivide_edge\nInsert finer IR node"];
     stage3 [label="Stage 3: Closed-Loop Repair\nconfirm_bug_in_sim (cocotb)\nsession.diagnose_and_patch\nRecompile & re-validate (>= 10,000 cyc)\nReuse intact IR==REF proofs", fillcolor="#fef2f2", color="#dc2626"];

     s1a -> s1b -> propose -> filter;
     filter -> prove [label="all edges pass"];
     filter -> triage [label="mismatch / cex"];
     prove -> compose [label="all edges proved"];
     prove -> subdiv [label="timeout"];
     prove -> triage [label="counterexample"];
     subdiv -> filter;
     triage -> stage3 [label="Yes (RTL bug)"];
     triage -> revise [label="No (IR mismatch)"];
     revise -> filter;
     stage3 -> filter [label="patched & re-validated"];
   }

Backend Architecture & Telemetry
--------------------------------

.. graphviz::
   :caption: Agent backend protocol, SDK-to-CLI fallback, and RunArtifactStore telemetry.

   digraph AgentBackends {
     rankdir=LR;
     node [shape=box, style="rounded,filled", fillcolor="#f8fafc", color="#475569", fontsize=10];
     edge [color="#64748b", fontsize=9];

     proto [label="AgentBackend / AgentSession\n(llm_backend.py)", fillcolor="#f5f3ff", color="#7c3aed"];
     fb [label="FallbackAgentBackend\n(llm_backend.py)"];
     sdk [label="AntigravitySDKBackend\n(agy_backend.py)\nRead-only tools +\ncheck_lean_candidate"];
     cli [label="AntigravityCLIBackend\n(agy_cli_backend.py)\nagy --output-format stream-json\n--sandbox --json-schema"];
     script [label="ScriptedBackend\n(llm_backend.py)\nDeterministic CI / tests"];
     store [label="RunArtifactStore\n(run_artifacts.py)\nrun.log + traces.jsonl", fillcolor="#fef3c7", color="#d97706"];

     proto -> fb;
     proto -> script;
     fb -> sdk [label="primary"];
     fb -> cli [label="fallback on non-timeout error"];
     sdk -> store [label="AgentCallTrace"];
     cli -> store [label="AgentCallTrace"];
   }

Code Behavior, Edge Cases & Missing Guards
------------------------------------------

- **Single-file RTL repair assumption** (``agent/orchestrator.py``):
  ``_handle_stage3_repair`` reads only ``current_rtl_files[0]`` to pass into
  ``session.diagnose_and_patch``; multi-file RTL defects in secondary files are not
  automatically fed to the planner.
- **Asymmetric exception handling in ``verify_async``** (``agent/orchestrator.py``):
  ``RuntimeError`` messages containing ``"Translator soundness gate failed"`` are re-raised,
  whereas all other ``RuntimeError`` exceptions (e.g., planner or Lean build errors in Stage 2/3) are
  caught and converted into a failing ``VerificationReport(proof_status="ERROR")``.
- **In-memory proof cache scope** (``agent/subagent_prover.py``):
  ``proof_cache`` is scoped to a single ``verify_async`` call (preserving ``IR ≡ REF`` proofs
  across Stage 3 repair iterations) and is not persisted across separate process invocations.
  On terminal edge failure, ``_prove_single_edge`` restores any pre-existing proof file or
  deletes drafts created by the failed attempt.
- **One-way fallback & timeout semantics** (``agent/llm_backend.py``):
  ``FallbackAgentBackend`` switches permanently to the fallback backend for the rest of the
  session on the first non-timeout exception, intentionally re-raising ``TimeoutError`` and
  ``CancelledError`` without falling back. Primary ``conversation_id`` values are tracked so they
  are never sent to the fallback backend.
- **Large CLI prompts & subprocess timeout buffer** (``agent/agy_cli_backend.py``):
  Prompts over ``_MAX_ARGV_PROMPT_BYTES`` (65,536 bytes) are written to a temporary
  ``.theoremv_cli_prompt_*.md`` file in the workspace root (cleaned up in ``finally``).
  ``_default_subprocess_runner`` adds a 15-second grace buffer beyond ``edge_timeout_s`` so
  ``agy --print-timeout`` can flush its final JSON line.
- **Path traversal containment** (``agent/run_artifacts.py``):
  ``_contained_path`` explicitly rejects absolute paths and ``..`` escapes for both
  ``run_id`` and ``save_text_artifact``.
