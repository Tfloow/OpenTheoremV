Agent orchestrator (``agent/``)
===============================

The ``agent/`` package runs TheoremV's Speculated-IR verification loop. Stage 1 translates the golden reference and passes the 10,000-cycle DUV soundness gate. Stage 2 proposes intermediate Lean models, filters them on sample inputs, proves adjacent edges in parallel, revises or subdivides failing edges, and composes the final proof by transitivity. Stage 3 replays confirmed bugs in cocotb, patches RTL, and reuses intact edge proofs.

Orchestrator state machine
--------------------------

.. graphviz::
   :caption: TheoremVOrchestrator state machine across Stages 1a, 1b, 2, and 3.

   digraph AgentOrchestrator {
     rankdir=TB;
     node [shape=box, style="filled", fillcolor="#F9F7F2", color="#1C1B19", fontcolor="#1C1B19", fontsize=10, penwidth=1];
     edge [color="#58554E", fontcolor="#58554E", fontsize=9, penwidth=1];

     s1a [label="Stage 1a: Translate and build REF\ntranslate_python_ref_to_lean, lake build"];
     s1b [label="Stage 1b: Compile DUV and soundness gate\nvalidate_rtl_against_lean (>= 10,000 cycles)\nemit_duv_wrapper_lean"];
     propose [label="Stage 2: Propose Speculated IRs\nsession.propose_ir_chain, lake build"];
     filter [label="Stage 2a: Native Lean diff filter\nrun_lean_diff_filter (uncached edges)"];
     prove [label="Stage 2b: Parallel edge proving\nprove_edges_parallel (Semaphore, proof_cache,\nbounded tactic retries, verify_edge_theorem)"];
     compose [label="Stage 2c: Compose and kernel audit\nemit_end_to_end_composition_lean\n_audit_composed_module -> PROVED", fillcolor="#EAE6DC", color="#2E6B4E", penwidth=1.5];

     triage [shape=diamond, label="DUV(cex) != REF(cex)?\n(_triage_counterexample)", fillcolor="#EAE6DC", color="#D94E1F", penwidth=1.5];
     revise [label="Flawed IR: session.revise_ir\nRebuild revised IR"];
     subdiv [label="Timeout: session.subdivide_edge\nInsert finer IR node"];
     stage3 [label="Stage 3: Closed-loop repair\nconfirm_bug_in_sim (cocotb)\nsession.diagnose_and_patch\nRecompile and re-validate (>= 10,000 cyc)\nReuse intact IR == REF proofs", fillcolor="#F9F7F2", color="#B82E24", penwidth=1.5];

     s1a -> s1b -> propose -> filter;
     filter -> prove [label="all edges pass", color="#2E6B4E", fontcolor="#2E6B4E"];
     filter -> triage [label="mismatch or cex", color="#D94E1F", fontcolor="#D94E1F"];
     prove -> compose [label="all edges proved", color="#2E6B4E", fontcolor="#2E6B4E"];
     prove -> subdiv [label="timeout"];
     prove -> triage [label="counterexample", color="#D94E1F", fontcolor="#D94E1F"];
     subdiv -> filter;
     triage -> stage3 [label="Yes (RTL bug)", color="#B82E24", fontcolor="#B82E24"];
     triage -> revise [label="No (IR mismatch)"];
     revise -> filter;
     stage3 -> filter [label="patched and re-validated"];
   }

Backend architecture and telemetry
----------------------------------

.. graphviz::
   :caption: Agent backend protocol, SDK-to-CLI fallback, and RunArtifactStore telemetry.

   digraph AgentBackends {
     rankdir=LR;
     node [shape=box, style="filled", fillcolor="#F9F7F2", color="#1C1B19", fontcolor="#1C1B19", fontsize=10, penwidth=1];
     edge [color="#58554E", fontcolor="#58554E", fontsize=9, penwidth=1];

     proto [label="AgentBackend / AgentSession\n(llm_backend.py)", fillcolor="#EAE6DC", penwidth=1.5];
     fb [label="FallbackAgentBackend\n(llm_backend.py)"];
     sdk [label="AntigravitySDKBackend\n(agy_backend.py)\nRead-only tools and\ncheck_lean_candidate"];
     cli [label="AntigravityCLIBackend\n(agy_cli_backend.py)\nagy --output-format stream-json\n--sandbox --json-schema"];
     script [label="ScriptedBackend\n(llm_backend.py)\nDeterministic CI and tests"];
     store [label="RunArtifactStore\n(run_artifacts.py)\nrun.log and traces.jsonl", fillcolor="#EAE6DC", color="#D94E1F", penwidth=1.5];

     proto -> fb;
     proto -> script;
     fb -> sdk [label="primary"];
     fb -> cli [label="fallback on non-timeout error", color="#D94E1F", fontcolor="#D94E1F"];
     sdk -> store [label="AgentCallTrace"];
     cli -> store [label="AgentCallTrace"];
   }

Code behavior, edge cases, and missing guards
---------------------------------------------

The current ``agent/`` implementation has six notable behaviors and missing guards.

- **Single-file RTL repair assumption.** In ``agent/orchestrator.py``, ``_handle_stage3_repair`` reads only ``current_rtl_files[0]`` and passes it to ``session.diagnose_and_patch``. Defects located in secondary files of a multi-file RTL design are not sent to the planner automatically.
- **Asymmetric exception handling in ``verify_async``.** In ``agent/orchestrator.py``, a ``RuntimeError`` containing ``"Translator soundness gate failed"`` propagates to the caller. All other ``RuntimeError`` exceptions (such as Stage 2 planner or Lean build errors) are caught and returned inside a failing ``VerificationReport`` with ``proof_status="ERROR"``.
- **In-memory proof cache scope.** In ``agent/subagent_prover.py``, ``proof_cache`` lives in memory for one ``verify_async`` call and is not saved across separate runs. On terminal edge failure, ``_prove_single_edge`` restores any pre-existing proof file or deletes drafts created by the failed attempt.
- **One-way fallback and timeout rules.** In ``agent/llm_backend.py``, ``FallbackAgentBackend`` switches to the fallback backend for the rest of the session after the first non-timeout exception. It re-raises ``TimeoutError`` and ``CancelledError`` without falling back, and it tracks primary ``conversation_id`` values so they are never sent to the fallback backend.
- **Large CLI prompts and subprocess grace period.** In ``agent/agy_cli_backend.py``, prompts larger than ``_MAX_ARGV_PROMPT_BYTES`` (65,536 bytes) are written to a temporary ``.theoremv_cli_prompt_*.md`` file in the workspace root and deleted in ``finally``. ``_default_subprocess_runner`` adds a 15-second grace buffer on top of ``edge_timeout_s`` so ``agy --print-timeout`` can flush its final JSON line.
- **Path traversal containment.** In ``agent/run_artifacts.py``, ``_contained_path`` rejects absolute paths and ``..`` escapes for both ``run_id`` and ``save_text_artifact``.
