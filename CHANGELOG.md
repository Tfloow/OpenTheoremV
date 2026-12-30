# Changelog

- 30-12-2026 23:12: Hardened structured JSON response parsing (`_iter_json_candidates` / `_select_json_object`) in `agent/llm_backend.py` so trailing unrelated JSON dicts cannot shadow valid prover, IR, or RTL patch payloads while preserving latest schema-matching verdicts; added compact continuation retry prompts (`is_continuation=True`) in `build_prove_edge_prompt` and `agent/agy_cli_backend.py` to avoid re-inlining full LHS/RHS Lean sources when resuming a prover conversation; added TDD regression and guardrail tests in `tests/test_pr2_edge_cases.py`.
