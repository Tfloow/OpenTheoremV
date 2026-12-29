# QiMeng-TheoremV (open-source reproduction)

Open-source reproduction of *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* ([arXiv:2611.36857](https://www.alphaxiv.org/pdf/2611.36857?page=1), [`paper.pdf`](paper.pdf)) in Lean 4.

## Quickstart

External tools: `yosys`, `verilator`, `ghdl`, `sby`, `z3`, `elan` (Lean `v4.29.0`). Python dependencies are in [`pyproject.toml`](pyproject.toml).

```bash
uv run python scripts/check.py --require-lean
uv run python scripts/verify_phase0_1.py
```

## Key files

- [AGENTS.md](AGENTS.md) lists policy rules and divergences from `paper.pdf`.
- [reproduction-plan.md](reproduction-plan.md) covers architecture, milestones, and the execution contract.
- [validation_report.md](benchmarks/phase1/validation_report.md) records the latest Phase 0 and Phase 1 exit-gate results.
