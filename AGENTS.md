# Agent instructions

Clean-room, open-source reproduction of [`paper.pdf`](paper.pdf) (*QiMeng-TheoremV*, Cao et al., arXiv:2611.36857). Ground architectural decisions, compiler semantics, speculated IR workflows, benchmarks, and metrics in `paper.pdf` and [`reproduction-plan.md`](reproduction-plan.md).

## Highlight every divergence from `paper.pdf`

Flag every divergence from `paper.pdf` in:
1. The known divergences table below. Update it when adding or resolving a divergence.
2. Relevant code comments and docstrings.
3. Commit messages and experiment reports.
4. Direct replies to the user.

Never silently substitute an algorithm, tool, benchmark simplification, axiom, or model choice.

## Known divergences from `paper.pdf`

| Area | `paper.pdf` | Repository | Reason or status |
| :--- | :--- | :--- | :--- |
| VHDL support | Verilog and SystemVerilog via Yosys ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Adds VHDL-2008 via `ghdl --synth --out=verilog` into Yosys (`compiler/frontend.py`) | User requirement for VHDL RTL. |
| Testbench and golden references | Native Verilog simulation, C/C++ (SoftFloat, NVDLA), Sail ISA ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Adds Python and cocotb with Verilator or GHDL, plus Python-AST-to-Lean REF translation and cocotb bug replay (`verification/diff_validator.py`, `verification/ref_translator.py`, `verification/bug_replay.py`) | User requirement for Python/cocotb. C/C++ SoftFloat path implemented in Phase 3; Sail ISA planned for Phase 4. |
| LLM and agent runtime | Claude Code `v2.1.319`, `DeepSeek-V4.1-Flash-1017`, commercial LLMs for RIDECORE ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | Two Antigravity backends (`gemini-4-neon` planner, `gemini-helium` parallel provers): Google Antigravity Python SDK (`agent/agy_backend.py`) and headless `agy` CLI (`agent/agy_cli_backend.py`), with automatic SDK-to-CLI fallback (`FallbackAgentBackend`) plus deterministic `ScriptedBackend` for CI (`agent/llm_backend.py`) | Terms of service compliance for Phase 2+. |
| Mathlib dependency | Lean `v4.29.0` with Mathlib ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Enabled in isolated `lean-phase3/` (`lean-phase3/lakefile.toml`, `mathlib @ v4.29.0`) for Phase 3+; `lean/` stays Lean `v4.29.0` core (`BitVec`, `bv_decide`) for Phases 0 to 2 | Keeps Phase 0–2 CI builds fast while enabling full Mathlib proofs in Phase 3+. |
| Commercial HEC baseline | X-EPIC GalaxFV HEC ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | SymbiYosys (`sby`) and Z3 (`verification/sby_baseline.py`) | Zero proprietary EDA tools. |
| Per-output function shape | `add.outputs { a := x_out, b := b }.y` ([p. 6, Fig. 4](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Dedicated `out_<port>` functions alongside `outputs` (`compiler/lean_emitter.py`) | Avoids evaluating sibling output cones while matching Fig. 4(c) zeroed-unused-input semantics. |
| Memory cell lowering (`$mem_v2`) | Register files and memories in PicoRV32 and RIDECORE ([p. 6 to 8](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | `MemArray` helpers in `lean/TheoremV/Runtime.lean`; `$mem_v2` lowering deferred to Phases 3 to 4 (`compiler/cell_registry.py`) | Needed only for PicoRV32 and RIDECORE. |
| Two-phase clocking and async reset | Two-phase rising/falling-edge stepping ([p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)) | Single-phase `step`; async reset/load evaluated at `step` boundary (`compiler/cell_registry.py`, `compiler/lean_emitter.py`, `verification/cocotb_runner.py`); two-phase deferred to Phase 4 | Sufficient for single-clock Phase 1 to 3 circuits. |

## Verification contract

1. **Zero proprietary EDA.** Use only open-source tools (Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, Lean 4).
2. **Proof trust base.** Enforced by `verification/proof_audit.py` and `tests/test_proof_audit.py`.
3. **Translator soundness gate.** Every compiled Lean 4 RTL model must pass bit-exact cocotb differential validation over at least 10,000 cycles with 0 mismatches before proof search begins.
4. **Confirmed bug standard.** Reproduce any reported RTL defect on the original unmodified RTL using cocotb against the native reference model.
5. **Sequential commits.** Commit changes sequentially in atomic commits after each milestone or change set. Keep main clean, use dedicated branch for fixes, new features, phases implementations, ... Once a milestone/fix/... is ready, push the branch, open a PR, explain what you did using `/teach` skill. For smaller code fix, use main, for proof of concept and scratch code use a working tree.
6. **CHANGELOG** Keep a clear and comprehensible CHANGELOG.md that goes with each commit. Structure: `<DD-MM-YYYY HH:MM>: change-description`. If the changes modifies the end-user API entrypoint, update the `README.md` to keep it up to date and the docs. Make sure to keep `docs/architecture/*.rst` up-to-date and report any newly found limitations or discrepancies in it.
7. **Phase implmentation**. When implementing a phase, you should always report to the user with a summary of what was done, blockers, solutions applied, Summary and hard exit gates. You should return the summary to the user and push it to the associated PR on github. Currently: Phase 3, PR #5.

## Rules and enforcement

Run `uv run python scripts/check.py --require-lean` locally (same command as `.github/workflows/ci.yml`).

| Rule | Enforced by | Level |
| :--- | :--- | :--- |
| Single Yosys cell registry (IR sets cannot drift from emitters) | `compiler/cell_registry.py` (`COMB_CELL_TYPES`/`DFF_CELL_TYPES` derived from emitter maps) + `tests/test_compiler.py` | Architecture (1) |
| Single Lean workspace registry & no hardcoded `TheoremVPhase3` ternaries | `verification/proof_audit.py` (`LEAN_WORKSPACES`, `lean_dir_for_lib`) + `agent/models.py` (`VerificationTask.proofs_dir_hint`) + `tests/test_repo_hygiene.py::test_no_hardcoded_lean_workspace_ternary_outside_proof_audit` | Architecture (1) + Lint / CI (2) |
| Single owner for forwarding task fields into live planner/prover prompts | `agent/llm_backend.py` (`build_revise_ir_prompt_for_task`, `build_prove_edge_prompt_for_task`) + `tests/test_phase3_infra.py::test_live_cli_backend_forwards_precondition_and_proofs_dir_hint` | Architecture (1) + Test (3) |
| Zero `sorry`, `admit`, or custom axioms across all proof files (static scan covers `lean/` and `lean-phase3/`; kernel audit runs on `lean/` in CI and `lean-phase3/` locally) | `verification/proof_audit.py` (`scan_all_workspaces_forbidden_tokens`, `audit_all_proofs`) + `scripts/check.py --require-lean` + `.github/workflows/ci.yml` + `tests/test_proof_audit.py` | Lint / CI (2) |
| Translator soundness gate ($\ge 10{,}000$ post-reset cycles, 0 mismatches, X/Z/U rejected) | `MIN_SOUNDNESS_CYCLES` & `ValidationResult.passed_soundness_gate` (`verification/diff_validator.py`), `verification/cocotb_runner.py`, `tests/test_verification_soundness.py`, `scripts/verify_phase0_1.py` | Check + Test (2–3) |
| Zero proprietary EDA tools | `tests/test_repo_hygiene.py::test_no_proprietary_eda_invocations_in_python_sources` | Lint / CI (2) |
| Managed Python dependencies (`uv`) | `tests/test_repo_hygiene.py::test_pyproject_declares_core_dependencies_and_uv_lock_exists` + `uv sync --frozen` in CI | Lint / CI (2) |
| Highlight every divergence from `paper.pdf` | `tests/test_repo_hygiene.py::test_agents_divergence_table_files_exist_and_carry_docstring_note` + agent judgment for new divergences | Check (2) + Judgment (4) |
| Confirmed bug standard and sequential commits / sync | Operator/agent review (bug replay harness in Phase 2+) | Judgment (4) |

## Known environment issues

If any sandboxed or regular agents face some quirks or issues, report them here:

- If the sandbox doesn't expose `lake`, you can find it at `$HOME/.elan/bin`.