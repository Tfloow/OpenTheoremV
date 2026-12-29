# QiMeng-TheoremV (Open-Source Reproduction)

An open-source, clean-room reproduction of **QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification** ([arXiv:2611.36857](https://www.alphaxiv.org/pdf/2611.36857?page=1), included in this repository as [`paper.pdf`](paper.pdf)).

This repository implements an end-to-end formal verification flow for Register-Transfer Level (RTL) hardware designs in **Lean 4** without proprietary EDA tools or exhaustive simulation.

## What This Repo Does

1. **Multi-HDL Hierarchy-Preserving RTL-to-Lean 4 Compiler (`compiler/`)**:
   - Elaborates **Verilog / SystemVerilog** via **Yosys** (word-level RTLIL/JSON, preserving module hierarchy without flattening or bit-blasting).
   - Supports **VHDL-2008** via **GHDL** (`ghdl --synth --out=verilog`) into the same Yosys → Lean 4 pipeline *(extension beyond `paper.pdf`)*.
   - Performs bottom-up **port-level dependency analysis and per-output splitting** (Paper Section III-C, Fig. 4) to eliminate false combinational loops at module interfaces while preserving reusable per-module Lean definitions.
2. **cocotb + Verilator / GHDL Differential Validation (`verification/`)**:
   - Enforces a mandatory translator soundness gate: every compiled Lean 4 state machine is differentially validated bit-for-bit against **cocotb + Verilator** (Verilog/SV) or **cocotb + GHDL** (VHDL) over $\ge 10{,}000$ randomized and corner-case cycles before any formal proof is attempted.
3. **Agentic Speculated-IR Theorem Proving & Verified Repair (`agent/`, Phase 2+)**:
   - Proposes executable **Speculated IRs** (State, Temporal, and Specification abstractions), rapidly filters candidates via native Lean differential execution, dispatches adjacent equivalence edges to parallel proving subagents (targeting **Gemini via Antigravity / AGY**), composes kernel-checked `sorry`-free proofs, and confirms/repairs real RTL bugs via cocotb replay.

## Repository Structure

```text
├── paper.pdf              # Reference paper (QiMeng-TheoremV, arXiv:2611.36857)
├── reproduction-plan.md   # Full reproduction plan, execution contract, and milestones
├── AGENTS.md              # Agent instructions & living log of divergences from paper.pdf
├── compiler/              # Yosys/GHDL frontend, RTLIL IR, port-dependency splitter, Lean 4 emitter
├── lean/                  # Lean 4 (v4.29.0) lake workspace, BitVec RTL runtime, generated models & proofs
├── verification/          # cocotb + Verilator/GHDL differential validation & counterexample replay
├── benchmarks/            # Phase 1 multi-HDL validation suite & Phase 2–4 verification benchmarks
├── scripts/               # Single-command verification & benchmark runners
└── tests/                 # Compiler unit tests
```

## Current Status

| Phase | Scope | Status |
| :--- | :--- | :--- |
| **Phase 0** | Lean `v4.29.0` toolchain, `BitVec` RTL runtime, `bv_decide` (LRAT) smoke test | **Complete** (`0` `sorry`, clean axioms) |
| **Phase 1** | Multi-HDL Yosys/GHDL compiler, per-output splitting, 10k-cycle cocotb validation | **Complete** (`4/4` circuits, `40,000/40,000` cycles, `0` mismatches) |
| **Phase 2** | Python/cocotb golden refs, Speculated-IR agentic loop (Gemini AGY), verified repair | **Next** |
| **Phase 3–4** | Paper benchmarks (XiangShan Fudian FPU, NVDLA CMAC, PicoRV32, RIDECORE) & custom RTL | Planned |

## Quickstart

### Prerequisites
- `yosys`, `verilator`, `ghdl`, `sby`, `z3`
- `python3` ($\ge 3.11$) with `cocotb` and `pytest`
- `elan` / Lean `v4.29.0`

### Run Unit Tests & Phase 0–1 Exit Gate
```bash
# Compiler unit tests (false-loop per-output splitting + VHDL frontend + $aldff)
uv run pytest -v tests/test_compiler.py

# Full Phase 0 (Lean bv_decide + axiom allowlist) + Phase 1 (40,000 post-reset cycles cocotb differential validation)
uv run python scripts/verify_phase0_1.py
```

## Documentation
- **[reproduction-plan.md](reproduction-plan.md)**: Architecture, execution contract, milestones, and evaluation plan.
- **[AGENTS.md](AGENTS.md)**: Rules for AI agents and contributors—including mandatory tracking of every divergence from [`paper.pdf`](paper.pdf).
