# QiMeng-TheoremV (open-source reproduction)

An open-source, clean-room reproduction of *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* ([arXiv:2611.36857](https://www.alphaxiv.org/pdf/2611.36857?page=1), included as [`paper.pdf`](paper.pdf)).

This repository runs formal verification on Register-Transfer Level (RTL) hardware designs in Lean 4 without proprietary EDA tools or exhaustive simulation.

## What this repository does

1. **Multi-HDL RTL-to-Lean 4 compiler (`compiler/`).**
   - Yosys elaborates Verilog and SystemVerilog into word-level RTLIL/JSON. It preserves module hierarchy without flattening or bit-blasting.
   - GHDL (`ghdl --synth --out=verilog`) lowers VHDL-2008 into the same Yosys and Lean 4 pipeline. This is an extension beyond `paper.pdf`.
   - Bottom-up port-level dependency analysis and per-output splitting (Paper Section III-C, Fig. 4) remove false combinational loops at module interfaces. Each module keeps one reusable Lean definition.
2. **Differential validation with cocotb, Verilator, and GHDL (`verification/`).**
   - Every compiled Lean 4 state machine must pass bit-exact validation against cocotb with Verilator (Verilog and SystemVerilog) or cocotb with GHDL (VHDL). The validator runs at least 10,000 randomized and corner-case cycles before proof search starts.
3. **Agentic speculated-IR theorem proving and repair (`agent/`, Phase 2 and later).**
   - The agent proposes executable speculated IRs (state, temporal, and specification abstractions) and filters candidates with native Lean differential execution.
   - Parallel proving subagents (targeting Gemini via Antigravity / AGY) prove adjacent equivalence edges, compose kernel-checked proofs with zero `sorry`, and replay RTL bugs with cocotb.

## Repository structure

```text
├── paper.pdf              # Reference paper (QiMeng-TheoremV, arXiv:2611.36857)
├── reproduction-plan.md   # Reproduction plan, execution contract, and milestones
├── AGENTS.md              # Agent instructions and log of divergences from paper.pdf
├── compiler/              # Yosys/GHDL frontend, RTLIL IR, port-dependency splitter, Lean 4 emitter
├── lean/                  # Lean 4 (v4.29.0) lake workspace, BitVec RTL runtime, generated models and proofs
├── verification/          # cocotb with Verilator/GHDL differential validation and counterexample replay
├── benchmarks/            # Phase 1 multi-HDL validation suite and Phase 2 to 4 verification benchmarks
├── scripts/               # Single-command verification and benchmark runners
└── tests/                 # Compiler unit tests
```

## Current status

| Phase | Scope | Status |
| :--- | :--- | :--- |
| Phase 0 | Lean `v4.29.0` toolchain, `BitVec` RTL runtime, `bv_decide` (LRAT) smoke test | Complete (`0` `sorry`, clean axioms) |
| Phase 1 | Multi-HDL Yosys and GHDL compiler, per-output splitting, 10,000-cycle cocotb validation | Complete (`4/4` circuits, `40,000/40,000` cycles, `0` mismatches) |
| Phase 2 | Python/cocotb golden references, speculated-IR agent loop (Gemini AGY), verified repair | Next |
| Phases 3 to 4 | Paper benchmarks (XiangShan Fudian FPU, NVDLA CMAC, PicoRV32, RIDECORE) and custom RTL | Planned |

## Quickstart

### Prerequisites
- `yosys`, `verilator`, `ghdl`, `sby`, `z3`
- `python3` (version 3.11 or newer) with `cocotb` and `pytest`
- `elan` and Lean `v4.29.0`

### Run unit tests and the Phase 0 to 1 exit gate
```bash
# Compiler unit tests (false-loop per-output splitting, VHDL frontend, and $aldff)
uv run pytest -v tests/test_compiler.py

# Phase 0 (Lean bv_decide and axiom allowlist) and Phase 1 (40,000 post-reset cycles of cocotb differential validation)
uv run python scripts/verify_phase0_1.py
```

## Documentation
- [reproduction-plan.md](reproduction-plan.md) covers the architecture, execution contract, milestones, and evaluation plan.
- [AGENTS.md](AGENTS.md) lists rules for AI agents and contributors, including the table of divergences from [`paper.pdf`](paper.pdf).
