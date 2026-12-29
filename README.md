# QiMeng-TheoremV (open-source reproduction)

Clean-room, open-source reproduction of *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* ([arXiv:2611.36857](https://www.alphaxiv.org/pdf/2611.36857?page=1), [`paper.pdf`](paper.pdf)) in Lean 4.

## What it currently handles (Phases 0–2)

- **Multi-HDL RTL-to-Lean 4 compiler (`compiler/`):** Elaborates Verilog, SystemVerilog (via Yosys), and synthesizable VHDL-2008 (via `ghdl --synth --out=verilog` into Yosys) into word-level hierarchical Lean 4 `BitVec` state machines (`Input`, `State`, `Output`, `outputs`, `step`), with per-output port-level dependency splitting to break false combinational loops.
- **Translator soundness gate (`verification/diff_validator.py`, `verification/cocotb_runner.py`):** Differential validation of compiled Lean 4 FSMs against Verilator or GHDL via cocotb over `>= 10,000` post-reset cycles with `0` mismatches and X/Z/U rejection.
- **Python golden references & Lean differential filter (`verification/ref_translator.py`, `agent/diff_filter.py`):** Translates pure unsigned integer Python reference functions to Lean 4 `BitVec` models (rejecting unsafe `Sub`, `Invert`, `USub`, and non-returning `if`/`else` branches) and filters candidate Speculated IRs in Lean.
- **Speculated IR orchestrator & closed-loop repair (`agent/`, `verification/bug_replay.py`):** Propose → Lean diff filter → parallel subagent prove → revise/subdivide → transitivity composition → kernel `#print axioms` audit, with fingerprint-based edge proof reuse across Stage 3 repairs. Uses a pluggable async `AgentBackend` (`ScriptedBackend` for deterministic CI runs; `AntigravitySDKBackend` via `google-antigravity` and `AntigravityCLIBackend` via headless `agy` CLI with automatic SDK-to-CLI fallback, defaulting to `gemini-4-neon` planner and `gemini-helium` parallel provers).
- **Open-source baselines & trust-base audit (`verification/sby_baseline.py`, `verification/proof_audit.py`):** SymbiYosys (`sby` + Z3 BMC, supporting explicit `vhdl_top`) and direct no-IR ablation, plus static forbidden-token scanning (`sorry`/`admit`/`axiom`) and `#print axioms` verification allowing only standard Lean axioms and `TheoremV.*._native.bv_decide.ax_*`.
- **Controlled benchmarks (`benchmarks/phase1/`, `benchmarks/phase2/`):**
  - Phase 1: `alu32.v`, `acc_fsm.sv`, `false_loop_hier.v`, `mac_vhdl.vhd`.
  - Phase 2: `shift_add_mul.v`, `restoring_div.sv`, `shift_add_mul_vhdl.vhd`, and rare-bug `shift_add_mul_buggy.v` (1-in-65,536 defect on `(0xAD, 0xDE)`).

### Not yet implemented (Phases 3–4)

- `$mem_v2` memory cell lowering and two-phase rising/falling-edge clocking (currently single-phase `step`).
- Mathlib dependency (deferred to Phase 3; Lean `v4.29.0` core `BitVec` + `bv_decide` only).
- C/C++ (SoftFloat, NVDLA) and Sail ISA reference translators.
- Paper benchmarks: XiangShan Fudian FPU, NVDLA int8 CMAC, PicoRV32, RIDECORE.
- Live `AntigravitySDKBackend` (`--backend agy`) run on Phase 2 benchmarks (the committed Phase 2 report used `ScriptedBackend`, so LLM token counts are `0`).

See [AGENTS.md](AGENTS.md) for the full list of known divergences from `paper.pdf`.

## Quickstart

External open-source tools: `yosys`, `verilator`, `ghdl`, `sby`, `z3`, `elan` (Lean `v4.29.0`). Python dependencies are managed with `uv` in [`pyproject.toml`](pyproject.toml).

```bash
# Sync Python environment
uv sync --frozen

# Run unit, soundness, and repo-hygiene tests + Lean proof trust-base audit
uv run python scripts/check.py --require-lean

# Run Phase 0–1 compiler & 10k-cycle differential validation
uv run python scripts/verify_phase0_1.py

# Run Phase 2 Speculated IR prover, bug confirmation/repair, and baselines
uv run python scripts/verify_phase2.py --backend scripted

# Optional: run Phase 2 with live Antigravity (SDK with automatic `agy` CLI fallback)
uv run python scripts/verify_phase2.py --backend agy

# Or select a specific Antigravity backend explicitly:
#   agy-sdk requires GEMINI_API_KEY (or --vertex / GOOGLE_GENAI_USE_VERTEXAI)
#   agy-cli uses your existing `agy login` session (no API key required)
GEMINI_API_KEY=... uv run python scripts/verify_phase2.py --backend agy-sdk
uv run python scripts/verify_phase2.py --backend agy-cli
```

## Key files

- [AGENTS.md](AGENTS.md) lists policy rules, verification contract, and divergences from `paper.pdf`.
- [reproduction-plan.md](reproduction-plan.md) covers architecture, milestones, and the execution contract.
- [validation_report.md](benchmarks/phase1/validation_report.md) records Phase 0 and Phase 1 exit-gate results.
- [verification_report.md](benchmarks/phase2/verification_report.md) records Phase 2 verification and baseline results (re-run `scripts/verify_phase2.py` with `lake` on `PATH` after updating `sby` depth to `13` to refresh non-vacuous BMC timings and persist `benchmarks/phase2/repaired/shift_add_mul_buggy.v`).
