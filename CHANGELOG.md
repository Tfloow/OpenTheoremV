# Changelog

- `849b548`: docs: unslop prose and apply Braun palette to Graphviz diagrams
- `adef001`: docs(theme): add Braun-inspired CSS override for Shibuya
- `740305f`: docs(changelog): record README documentation update
- `597acd1`: docs(readme): document local Sphinx build and source-sync workflow
- `c8ceb3b`: docs(changelog): add CHANGELOG.md for docs branch commits
- `a055088`: ci(docs): add docs indexing verification test and docs CI workflow
- `b0afea5`: docs: add source-derived Sphinx site with Shibuya theme and Graphviz diagrams
- `2aec6d6`: chore(deps): add uv docs dependency group for Sphinx and Shibuya
- `dff4dfb`: update(agents): synchronize change using a changelog
- 30-12-2026 23:12: Hardened structured JSON response parsing (`_iter_json_candidates` / `_select_json_object`) in `agent/llm_backend.py` so trailing unrelated JSON dicts cannot shadow valid prover, IR, or RTL patch payloads while preserving latest schema-matching verdicts; added compact continuation retry prompts (`is_continuation=True`) in `build_prove_edge_prompt` and `agent/agy_cli_backend.py` to avoid re-inlining full LHS/RHS Lean sources when resuming a prover conversation; added TDD regression and guardrail tests in `tests/test_pr2_edge_cases.py`.
- 31-12-2026 00:28: Documented newly audited code behaviors, edge cases, and missing guards across `docs/architecture/compiler.rst`, `docs/architecture/verification.rst`, and `docs/architecture/agent.rst` (verified Sphinx build with `-W --keep-going`, 0 warnings).
- 31-12-2026 00:34: Fixed left-overflowing Python API signature boxes in `docs/_static/braun.css` by preserving Shibuya's `-2.4rem` hanging `text-indent` with `padding-left: calc(var(--space-3) + 2.4rem)` on `html.light dl.py > dt`.
- 31-12-2026 18:10: Expanded `.github/workflows/docs.yml` `push` and `pull_request` `paths` filters to include `agent/**`, `compiler/**`, `verification/**`, `lean/**`, `pyproject.toml`, `uv.lock`, and `.github/workflows/docs.yml` alongside `docs/**` so source or dependency changes trigger `sphinx-build -W`.
- 31-12-2026 18:23: Updated `README.md` on `main` to remove stale `sby` depth `13` re-run wording, note that `benchmarks/phase2/repaired/` is gitignored, clarify committed Phase 0-2 report snapshots and live Antigravity backend status, and sync the `.github/workflows/docs.yml` trigger description.
- 31-12-2026 18:43: Reconciled doc and comment drift on `main`: updated `README.md` Phase 2 report caveat to reflect refresh at `8c97fd80`, aligned `reproduction-plan.md` Python version (`>=3.13`, `3.13.12` via `uv`), available RAM (`about 11 GiB`), and Mathlib deferral (`Phase 3`), aligned `lean/TheoremV/Runtime.lean` header comment (`Phases 0 to 2` / `Phase 3`), and removed the hardcoded `32` `.lean` file count in `docs/architecture/index.rst`.
- 01-01-2027 10:07: Updated `PHASE-3.md` with locked policy and Step 3.1/3.2 architecture decisions (D1–D9): moved `third_party/` git submodules to Step 3.2, added `TheoremVPhase3` proof-audit and prompt generalization, unified `RefSpec` Protocol and `precondition_lean` handling, locked `lean --run` (`< 10k`) + Lake `lean_exe` (`>= 10k`) for `diff_filter`, `Option Ref.Output` handshake wrapper for `FDIV`, and pure explicit `(val, flags)` + forward-DAG `let` continuation + multi-file call-graph lowering for `verification/c_ref_translator.py`.
