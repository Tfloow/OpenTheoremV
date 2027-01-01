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

The current ``agent/`` implementation has the following notable behaviors and missing guards.

- **Single-file RTL repair and patch-copy hazards.** In ``agent/orchestrator.py``, ``_handle_stage3_repair`` reads only ``current_rtl_files[0]`` and passes it to ``session.diagnose_and_patch`` (both ``agy_backend.py`` and ``agy_cli_backend.py`` also index ``task.rtl_files[0]`` without checking non-emptiness). Patches are matched by basename only: an unmatched ``target_file`` silently copies every original file unchanged and still triggers recompile/re-validation, duplicate basenames collide in ``patch_dir``, and reusing ``work_rtl_dir`` on a second repair iteration raises ``SameFileError`` when copying unchanged files onto themselves.
- **Asymmetric exception and timeout handling in ``verify_async``.** In ``agent/orchestrator.py``, a ``RuntimeError`` containing ``"Translator soundness gate failed"`` propagates to the caller, while other ``RuntimeError`` exceptions return a failing ``VerificationReport`` with ``proof_status="ERROR"``. ``_lake_build_module`` and ``_audit_composed_module`` do not catch ``subprocess.TimeoutExpired`` (which inherits from ``SubprocessError``, not ``TimeoutError``), so Lean subprocess timeouts escape ``verify_async`` instead of returning ``proof_status="TIMEOUT"``.
- **Filter errors and partial counterexamples fall through to ``revise_ir``.** In ``agent/orchestrator.py``, when ``run_lean_diff_filter`` fails to compile or times out, ``cex`` is ``{}``, so ``is_real_bug`` evaluates ``False`` and calls ``session.revise_ir`` instead of aborting. Likewise, in ``agent/subagent_prover.py``, ``extract_counterexample_from_lean_output`` returns ``None`` if any operand is missing, yet ``_prove_single_edge`` still returns ``status="counterexample"`` when ``"found a counterexample"`` appears in output; the orchestrator then skips ``_triage_counterexample`` and revises the IR.
- **Composed audit, wrapper defaults, metrics, and stale edge files.** In ``agent/orchestrator.py``, ``_audit_composed_module`` checks ``len(audited) >= 1`` without asserting that ``f"{mod_name}.duv_equiv_ref"`` is among the audited theorems, and re-runs ``scan_forbidden_tokens`` on the entire directory once per file. In ``emit_duv_wrapper_lean``, non-operand inputs default to ``0#1`` (breaking multi-bit control ports), reset is hardcoded to 2 steps, and ``idle_inp`` keeps driving operand values across ``latency_cycles``. ``metrics.subagent_runs`` increments by ``len(edges)`` including ``proof_cache`` hits, and stale ``Edge_*.lean`` files are unlinked only on ``timeout`` (not after ``revise_ir`` or Stage 3 repairs).
- **Corner-case sweep saturation and 0-input failure.** In ``agent/diff_filter.py``, ``itertools.product(*corner_lists)`` sliced to ``max_corners = max(1, min(num_samples // 2, 128))`` enumerates lexicographically, so with 3 or more multi-bit inputs (7 corners each) the leading input stays ``0`` across the corner sweep. For empty ``input_specs``, the Lean runner skips all blank lines (``tested=0``) and returns ``passed=False`` with ``error=None``.
- **In-memory proof cache scope.** In ``agent/subagent_prover.py``, ``proof_cache`` lives in memory for one ``verify_async`` call and is not saved across separate runs. On terminal edge failure, ``_prove_single_edge`` restores any pre-existing proof file or deletes drafts created by the failed attempt.
- **One-way fallback, timeout rules, and parser gaps.** In ``agent/llm_backend.py``, ``FallbackAgentBackend`` switches to the fallback backend for the rest of the session after the first non-timeout exception. ``_call`` and ``prove_edge`` re-raise ``TimeoutError``, ``asyncio.TimeoutError``, and ``asyncio.CancelledError``, whereas ``open_session`` catches ``Exception`` (including ``TimeoutError``) and falls back. Primary ``conversation_id`` values are tracked so they are never sent to the fallback backend. In ``parse_rtl_patch_response`` helpers, ``_VHDL_ENTITY_RE`` matches ``entity <name> is`` without requiring ``end`` or an ``architecture``, and ``_extract_rtl_field`` does not check ``is_closed`` or exclude ``tag == "json"`` on fenced code inside JSON fields.
- **SDK backend retries, partial axiom check, and dropped failure telemetry.** In ``agent/agy_backend.py``, ``_AGYSession.prove_edge`` ignores ``conversation_id`` and spawns a fresh agent per retry (losing prior prover context and resending full LHS/RHS sources). ``check_lean_candidate`` returns ``ok=True`` when a multi-theorem file prints axioms for at least one theorem (``len(audited) >= 1``). Both ``agent/agy_backend.py`` and ``agent/agy_cli_backend.py`` log ``usage=TokenUsage()`` on failed/aborted calls, and the CLI backend logs only ``stdout[:4000]`` on errors (potentially truncating trailing ``result`` events). Note: in ``agent/agy_backend.py``, ``_cancel_inflight`` falls back to ``conv.cancel()`` because cancelling ``response.text()`` sets ``response._is_done=True`` before ``response.cancel()`` runs.
- **CLI prompt temp files, stderr wait, and JSON envelope fallback.** In ``agent/agy_cli_backend.py``, prompts larger than ``_MAX_ARGV_PROMPT_BYTES`` (65,536 bytes) are written to ``.theoremv_cli_prompt_*.md`` in the workspace root and deleted in ``finally``, though ``mkstemp``/write runs before the ``try:`` block (so a write error leaks the file). ``_default_subprocess_runner`` adds a 15-second grace buffer on top of ``edge_timeout_s`` so ``agy --print-timeout`` can flush its final JSON line, but awaits ``stderr_task`` without a timeout after ``proc.wait()``. When structured NDJSON parsing misses, ``_extract_json_payload`` falls back to returning the last ``{...}`` object anywhere in stdout.
- **Path traversal containment and git metadata.** In ``agent/run_artifacts.py``, ``_contained_path`` rejects absolute paths and ``..`` escapes for both ``run_id`` and ``save_text_artifact``. ``get_git_metadata`` runs git in ``runs_root`` when ``repo_root`` is omitted and silently collapses probe errors (``OSError``, ``SubprocessError``, non-zero exit) to ``("unknown", False)``.
