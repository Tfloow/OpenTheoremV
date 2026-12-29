# Reproduction Plan & Execution Contract: QiMeng-TheoremV

This document defines the architecture, execution contract, and milestones for a **100% open-source** clean-room reproduction of [QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification](https://www.alphaxiv.org/pdf/2611.36857?page=1).

**Strategic Priority**: First reproduce the paper's core pipeline and benchmark results (XiangShan Fudian FPU, NVDLA int8 CMAC, PicoRV32, and later RIDECORE) to establish a verified baseline, then generalize the same toolchain to custom user RTL.
**Current Execution Scope**: **Phases 0 through 2** on the local machine, with clean interfaces ready for Phases 3–4.

---

## 1. Open-Source Toolchain & Local Environment

| Pipeline Role | Paper Reference | Open-Source Tooling | Local Machine Status |
| :--- | :--- | :--- | :--- |
| Verilog / SV Frontend | Yosys / RTLIL ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | **Yosys** (`read_verilog -sv` → word-level RTLIL / JSON) | Installed (`0.63+129`) |
| VHDL Frontend | Extension for user RTL | **GHDL** (`ghdl --synth --out=verilog`) → Yosys RTLIL | Installed (`GHDL 4.1.0`) |
| Theorem Prover & Kernel | Lean `v4.29.0` + Mathlib + LRAT ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | **Lean 4** (`elan` / `lake`) + `bv_decide` (cached Mathlib deferred to Phases 2–3, see `AGENTS.md`) | Installed (`Lean 4.29.0`) |
| Simulation & Testbench | Verilog simulator ([p. 4](https://www.alphaxiv.org/pdf/2611.36857?page=4), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | **cocotb** + **Verilator** (Python golden refs & bug replay) | Installed (`cocotb 2.1.0`, `Verilator 5.045`) |
| Model-Checking Baseline | SymbiYosys / HEC ([p. 2](https://www.alphaxiv.org/pdf/2611.36857?page=2), [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | **SymbiYosys (`sby`)** + **Z3** | Installed (`sby v0.72`, `Z3 4.8.12`) |
| Reference Translation | C/C++-to-Lean & Sail-to-Lean ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Python/AST ref translator (Python + C/C++) & Sail Lean 4 backend | Built in Phase 2 / Phase 3–4 |
| Agentic Orchestration | Main agent + parallel subagents ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Python harness (`uv` / Python 3.12) targeting **Gemini via Antigravity (AGY)** | Installed (`Python 3.12.3`, `uv 0.10.10`) |

**Compute Profile**: 16 CPU cores, 14 GiB usable RAM (~12 GiB available) + 8 GiB swap. This is sufficient for Phases 0–2 and Tier-1 paper benchmarks (`fadd`, `fmul`, `fdiv`, `CMAC`), with an optional future 32 GiB machine for heavier runs (`fma`, `PicoRV32`, `RIDECORE`).

---

## 2. System Architecture

```mermaid
flowchart TD
    VHDL["VHDL (.vhd)"] --> GHDL["GHDL (--synth --out=verilog)"] --> Yosys
    SV["Verilog / SystemVerilog (.v/.sv)"] --> Yosys["Yosys Word-Level Elaboration (RTLIL/JSON)"]
    Yosys --> DepSplit["Port-Level Dependency Analysis & Per-Output Splitting"]
    DepSplit --> DUVLean["Executable Hierarchical Lean 4 FSM (outputs + step)"]

    REF["Golden Reference (Python/cocotb, C/C++, or Sail)"] --> RefTrans["REF-to-Lean Translator"]
    RefTrans --> REFLean["Executable REF in Lean 4"]

    DUVLean --> CocoVal["cocotb + Verilator Differential Validation"]
    REF --> CocoVal

    DUVLean --> MainAgent["Main Agent: Propose Speculated IR Chain"]
    REFLean --> MainAgent
    MainAgent --> DiffFilter["Fast Executable Differential Filtering in Lean"]
    DiffFilter -->|IR Mismatch| MainAgent
    DiffFilter -->|Pass| Subagents["Parallel Subagents: Prove Adjacent Edges (DUV ≡ IR1, ..., IRk ≡ REF)"]

    Subagents -->|Timeout| Subdivide["Insert Finer-Grained Speculated IR"] --> MainAgent
    Subagents -->|IR Counterexample| MainAgent
    Subagents -->|All Edges Proved| Compose["Compose End-to-End Proof & Lean Kernel Check"]
    Subagents -->|Suspected RTL Bug| Confirm["Confirm Trace via cocotb + Verilator vs. Native REF"]
    Confirm -->|Confirmed Bug| Repair["Verification-Guided RTL Patch & Recompile"] --> Yosys
```

### Core Technical Pillars
1. **Hierarchy-Preserving RTL-to-Lean Compiler ([p. 5–6](https://www.alphaxiv.org/pdf/2611.36857?page=5))**:
   - Yosys elaborates Verilog/SV (and GHDL-synthesized VHDL) to word-level RTLIL/JSON *without* flattening or bit-blasting.
   - Maps ~40 word-level cell types (`$add`, `$sub`, `$mul`, `$mux`, `$pmux`, `$and`, `$or`, `$xor`, `$shl`, `$shr`, `$sshr`, `$eq`, `$lt`, `$dff`, `$sdff`, `$adff`, `$aldff`, `$dffe`, etc.) directly to Lean 4 `BitVec` operations (`$mem_v2` lowering and two-phase rising/falling-edge clocking deferred to Phases 3–4; functional `MemArray` primitives are in `Runtime.lean`).
   - Emits per-module `Input`, `State`, `Output` structs, topologically ordered `outputs : State → Input → Output`, and cycle-accurate `step : State → Input → State`.
   - Applies **port-level dependency splitting** (Fig. 4, [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) so parent modules evaluate each submodule output independently with only its dependent inputs, eliminating false combinational loops while preserving module hierarchy.
2. **cocotb + Python Verification Integration**:
   - Provides a single cocotb + Verilator harness that drives the original RTL with randomized + corner-case stimuli, compares against both the compiled Lean 4 FSM (translator soundness check) and Python/C++ golden references, and replays Lean counterexamples to confirm real hardware bugs.
3. **Speculated IR Propose–Filter–Revise Loop ([p. 4–5](https://www.alphaxiv.org/pdf/2611.36857?page=4))**:
   - Main agent proposes executable Speculated IRs (State, Temporal, and Specification abstractions), filters them rapidly via native Lean differential execution, dispatches adjacent equivalence edges to parallel subagents, revises faulty IRs or subdivides timeouts, and composes the final proof by transitivity.
   - When a genuine `DUV(x) ≠ REF(x)` discrepancy is found, replays `x` in cocotb+Verilator, optionally patches the RTL, recompiles, and re-proves while reusing intact IRs and `IR ≡ REF` lemmas.

---

## 3. Execution Contract (Phases 0–2)

### Non-Negotiable Soundness & Engineering Guarantees
1. **Zero Proprietary EDA**: Every step runs exclusively on open-source tools (Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, Lean 4).
2. **Strict Proof Trust Base**: Every completed proof must compile cleanly via `lake build` with **zero `sorry`**, **zero `admit`**, and **zero custom axioms**—automatically audited via `#print axioms` (only Lean's standard axioms and kernel-verified LRAT / `bv_decide` certificates).
3. **Mandatory Translator Fidelity Gate**: No RTL module enters proof search until its compiled Lean 4 FSM passes bit-exact differential validation against cocotb + Verilator over **$\ge 10{,}000$ randomized + corner-case cycles** (0 mismatches).
4. **Confirmed Bug Standard**: Any reported RTL bug must be accompanied by a minimal, reproducible cocotb + Verilator test case that fails on the unmodified RTL against the native reference model.
5. **Reproducible Single-Command Metrics**: Every verification run emits a structured report (JSON + Markdown) recording proof status, active wall-clock time, Lean build time, translator validation cycles, proof LoC, theorem count, IR iterations, and LLM token usage.

### Planned Repository Layout
```text
├── compiler/            # Yosys/GHDL frontend, RTLIL->Lean4 emitter, port-dependency splitter
├── lean/                # Lean 4 lake project (BitVec RTL runtime, generated models, proofs)
├── verification/        # cocotb + Verilator differential validator & counterexample replay
├── agent/               # Speculated IR orchestrator, Lean diff-filter, parallel proving subagents, repair loop
├── benchmarks/          # Controlled Phase 1–2 suites (Verilog, SV, VHDL) + Phase 3–4 paper benchmarks
└── scripts/             # Single-command CLI runners & metric collectors
```

---

## 4. Milestones & Exit Criteria (Phases 0–2)

### Phase 0: Environment & Lean 4 Runtime Bootstrap
- **M0.1 — Toolchain Setup**: Install `elan` and Lean `v4.29.0` (cached Mathlib `lake exe cache get` deferred to Phases 2–3 per `AGENTS.md`); initialize `lean/` lake workspace and Python `uv` environment linked with `cocotb 2.1.0`.
- **M0.2 — Lean RTL Runtime & `bv_decide` Smoke Test**: Implement core Lean 4 `BitVec` helper primitives (signed/unsigned ops, shifts, muxes, slice/concat, memory arrays) and verify a 32-bit arithmetic identity with `bv_decide` and `#print axioms`.
  - *Exit Gate*: `lake build` succeeds in $< 15\text{s}$ with zero `sorry` and clean axioms; `yosys`, `ghdl`, `verilator`, and `cocotb` pass a combined smoke script.

### Phase 1: Multi-HDL Hierarchy-Preserving RTL-to-Lean Compiler
- **M1.1 — Word-Level Yosys/RTLIL → Lean 4 Emitter**: Compile combinational and sequential Verilog/SystemVerilog modules into executable `Input`/`State`/`Output`/`outputs`/`step` Lean 4 state machines covering standard Yosys word-level cells.
- **M1.2 — Hierarchy Preservation & Port-Level Dependency Splitting**: Implement intra-module dependency analysis and per-output submodule evaluation (Fig. 4, [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) to break false combinational loops without flattening.
- **M1.3 — VHDL Support via GHDL**: Integrate `ghdl --synth --out=verilog` into the frontend pipeline so synthesizable `.vhd` designs compile through the exact same RTLIL → Lean 4 flow.
- **M1.4 — cocotb + Verilator Differential Validation Harness**: Build automated differential testing comparing Lean 4 executable FSMs against Verilator + cocotb across a suite of test circuits:
  1. Combinational ALU (Verilog),
  2. Multi-cycle sequential FSM / counter-accumulator (SystemVerilog),
  3. Hierarchical multi-module design with a **false combinational loop** (Fig. 4 stress test),
  4. Synthesizable **VHDL** arithmetic/FSM module.
  - *Exit Gate*: 100% bit-exact agreement (0 mismatches across $\ge 10{,}000$ cycles per circuit) between Lean 4 execution and cocotb + Verilator; hierarchy preserved in generated Lean files (verified by submodule definition reuse).

### Phase 2: Agentic Speculated-IR Prover, Python Golden Refs & Repair Loop
- **M2.1 — Python Golden Reference & Fast Lean Differential Filter**: Support Python golden reference models (validated via cocotb against RTL, and translated/mirrored into executable Lean 4 REF) plus a native Lean differential runner that tests candidate Speculated IRs against adjacent models in seconds.
- **M2.2 — Propose–Filter–Revise Orchestrator & Parallel Subagents**: Implement the main agent + parallel proving subagent loop (propose IR chain → Lean diff-filter → parallel subagent edge proofs → timeout subdivision / counterexample revision → transitivity composition + kernel audit).
- **M2.3 — Closed-Loop Bug Confirmation & Verified Repair**: Implement counterexample extraction → cocotb + Verilator replay on original RTL → targeted RTL patch → incremental recompilation + proof reuse.
- **M2.4 — Controlled End-to-End Benchmarks (Verilog, SV, VHDL)**: Validate the full pipeline end-to-end on 2–3 non-trivial controlled designs that require genuine Speculated IRs (e.g., a multi-cycle shift-add / Booth multiplier and a multi-cycle restoring/SRT-style integer divider with Python golden references, plus a VHDL variant):
  - *Exit Gate*:
    1. Automated, kernel-checked end-to-end equivalence proofs (`sorry`-free) on all controlled designs, including a comparison against `sby` (SymbiYosys) and `w/o Speculated IR`.
    2. An intentionally injected subtle RTL bug (escaping shallow random testing) is automatically caught by the prover, confirmed by a minimal cocotb + Verilator failing test, patched by the repair loop, and re-proved equivalent end-to-end.

---

## 5. Handoff to Phases 3–4 (Paper Reproduction & Generalization)

Once Phase 2 passes all exit gates, the exact same infrastructure scales directly to:
- **Phase 3 (Paper Tier-1 Datapaths)**: Add C/C++-to-Lean translation for Berkeley SoftFloat 3e and NVDLA C++, then reproduce XiangShan Fudian (`fadd` → `fmul` → `fdiv` → `fma`) and NVDLA int8 `CMAC` with Table II/III ablations.
- **Phase 4 (Paper Tier-2 Processors)**: Add Sail-to-Lean RV32I export, reproduce `PicoRV32` (including the `FENCE` `rd` bug discovery, [p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)), and optionally scale to `RIDECORE` on the 32 GiB machine.
- **Phase 5 (Generalization)**: Plug in your own Verilog/SV/VHDL RTL designs and Python/cocotb golden references.
