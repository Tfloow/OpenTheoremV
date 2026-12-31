# QiMeng-TheoremV (open-source reproduction)

This repository is a clean-room, open-source Lean 4 reproduction of *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* ([arXiv:2611.36857](https://www.alphaxiv.org/pdf/2611.36857?page=1), [`paper.pdf`](paper.pdf)).

## What it handles (Phases 0 to 2)

- **RTL-to-Lean 4 compiler.** `compiler/` elaborates Verilog and SystemVerilog with Yosys, and synthesizable VHDL-2008 with `ghdl --synth --out=verilog` into Yosys. It emits word-level hierarchical Lean 4 `BitVec` state machines (`Input`, `State`, `Output`, `outputs`, and `step`), splitting output cones per port to break false combinational loops.
- **Translator soundness gate.** `verification/diff_validator.py` and `verification/cocotb_runner.py` validate each compiled Lean 4 state machine against Verilator or GHDL with cocotb over at least 10,000 post-reset cycles, with zero mismatches and X, Z, and U rejection.
- **Python golden references and Lean differential filter.** `verification/ref_translator.py` translates pure unsigned integer Python reference functions into Lean 4 `BitVec` models, and rejects unsafe `Sub`, `Invert`, `USub`, and non-returning `if`/`else` branches. `agent/diff_filter.py` runs fast differential checks on candidate Speculated IRs in Lean.
- **Speculated IR orchestrator and closed-loop repair.** `agent/` and `verification/bug_replay.py` run the full loop. The orchestrator proposes Speculated IRs, filters them in Lean, dispatches parallel proving subagents, revises or subdivides failing edges, composes the final proof by transitivity, and checks `#print axioms`. Edge proofs are reused by fingerprint across Stage 3 repairs. The async `AgentBackend` interface supports `ScriptedBackend` for deterministic CI runs, `AntigravitySDKBackend` through `google-antigravity`, and `AntigravityCLIBackend` through headless `agy` CLI. The default live configuration falls back from SDK to CLI and uses `gemini-4-neon` as planner with `gemini-helium` for parallel provers.
- **Open-source baselines and trust-base audit.** `verification/sby_baseline.py` runs SymbiYosys with Z3 bounded model checking (with explicit `vhdl_top` support) and a direct no-IR ablation. `verification/proof_audit.py` scans proof files for `sorry`, `admit`, and custom `axiom` declarations, then verifies `#print axioms` allows only standard Lean axioms and `TheoremV.*._native.bv_decide.ax_*`.
- **Controlled benchmarks.** `benchmarks/phase1/` contains `alu32.v`, `acc_fsm.sv`, `false_loop_hier.v`, and `mac_vhdl.vhd`. `benchmarks/phase2/` contains `shift_add_mul.v`, `restoring_div.sv`, `shift_add_mul_vhdl.vhd`, and `shift_add_mul_buggy.v`, which injects a 1-in-65,536 bug at `(0xAD, 0xDE)`.

### Not yet implemented (Phases 3 to 4)

- `$mem_v2` memory cell lowering and two-phase rising-edge and falling-edge clocking. The compiler currently uses a single-phase `step`.
- Mathlib dependency. Phases 0 to 2 use Lean `v4.29.0` core `BitVec` and `bv_decide` only.
- C/C++ translators (SoftFloat, NVDLA) and Sail ISA reference translators.
- Paper benchmarks for XiangShan Fudian FPU, NVDLA int8 CMAC, PicoRV32, and RIDECORE.
- A committed passing live Antigravity run (`--backend agy`, `--backend agy-sdk`, or `--backend agy-cli`) on the Phase 2 benchmarks. The committed Phase 2 report ran with `ScriptedBackend`, so its LLM token counts are `0`.

See [AGENTS.md](AGENTS.md) for the full list of known divergences from `paper.pdf`.

## Quickstart

Install these open-source tools first: `yosys`, `verilator`, `ghdl`, `sby`, `z3`, and `elan` with Lean `v4.29.0`. `uv` manages Python dependencies from [`pyproject.toml`](pyproject.toml).

```bash
# Sync Python environment
uv sync --frozen

# Run unit, soundness, and repo-hygiene tests plus Lean proof trust-base audit
uv run python scripts/check.py --require-lean

# Run Phases 0 and 1 compiler and 10,000-cycle differential validation
uv run python scripts/verify_phase0_1.py

# Run Phase 2 Speculated IR prover, bug confirmation, repair, and baselines
uv run python scripts/verify_phase2.py --backend scripted

# Optional: run Phase 2 with live Antigravity (SDK with automatic `agy` CLI fallback)
uv run python scripts/verify_phase2.py --backend agy

# Or select a specific Antigravity backend explicitly:
#   agy-sdk requires GEMINI_API_KEY (or --vertex / GOOGLE_GENAI_USE_VERTEXAI)
#   agy-cli uses your existing `agy login` session (no API key required)
GEMINI_API_KEY=<key> uv run python scripts/verify_phase2.py --backend agy-sdk
uv run python scripts/verify_phase2.py --backend agy-cli
```

## Documentation

The Sphinx documentation site lives in [`docs/`](docs/index.rst) and uses the Shibuya theme with a Braun-inspired stylesheet ([`docs/_static/braun.css`](docs/_static/braun.css)).

### Build and view locally

Install `graphviz` (`dot`) for local SVG diagram rendering, then sync the `docs` dependency group and build the HTML site:

```bash
# Sync Python environment with Sphinx and Shibuya
uv sync --frozen --group docs

# Build HTML locally (warnings fail the build)
uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html

# Serve locally in a browser
python3 -m http.server -d docs/_build/html 8000
```

Open `http://localhost:8000` or open `docs/_build/html/index.html` directly.

### Keep documentation in sync with the code

- **Auto-derived on every build.** [`docs/_ext/source_index.py`](docs/_ext/source_index.py) regenerates `docs/_generated/*.rst` at Sphinx startup from Python ASTs and signatures in `agent/`, `compiler/`, and `verification/` (`tests/` is excluded), from `COMB_CELL_TYPES` and `DFF_CELL_TYPES` in `compiler/cell_registry.py`, and from `lean/lakefile.toml`, `lean/TheoremV.lean`, and `lean/TheoremV/**/*.lean`. Adding or renaming modules, cells, or Lean proofs updates the tables and API pages on the next build.
- **Manual updates for architecture changes.** Update the Graphviz diagrams and notes in [`docs/architecture/`](docs/architecture/index.rst) or [`docs/lean/index.rst`](docs/lean/index.rst) when pipeline stages, dataflow, known divergences from `paper.pdf`, or code guards change.
- **Automated verification.** Run the sync test and strict build locally. [`.github/workflows/docs.yml`](.github/workflows/docs.yml) runs the same checks on changes to `docs/`, `agent/`, `compiler/`, `verification/`, `lean/`, `pyproject.toml`, `uv.lock`, or `.github/workflows/docs.yml`:

```bash
uv run --group docs pytest -v tests/test_docs_index.py
uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html
```

## Key files

- [AGENTS.md](AGENTS.md) lists policy rules, the verification contract, and divergences from `paper.pdf`.
- [docs/index.rst](docs/index.rst) is the Sphinx documentation entrypoint (API reference, Lean index, and architecture diagrams).
- [reproduction-plan.md](reproduction-plan.md) describes architecture, milestones, and the execution contract.
- [validation_report.md](benchmarks/phase1/validation_report.md) records the committed Phase 0 and Phase 1 exit-gate snapshot (predating later `compiler/`, `SmokeTest.lean`, and `verify_phase0_1.py` commits until refreshed).
- [verification_report.md](benchmarks/phase2/verification_report.md) records the committed Phase 2 `scripted` verification and baseline snapshot, including non-vacuous `sby` BMC timings at depth `13` (predating later `agent/` and `scripts/verify_phase2.py` hardening commits until refreshed; `benchmarks/phase2/repaired/` is gitignored local output).
