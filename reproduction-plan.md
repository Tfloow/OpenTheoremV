# Reproduction plan and execution contract for QiMeng-TheoremV

This document defines the architecture, execution contract, and milestones for an open-source, clean-room reproduction of [QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification](https://www.alphaxiv.org/pdf/2611.36857?page=1).

First, reproduce the paper's pipeline and benchmark results (XiangShan Fudian FPU, NVDLA int8 CMAC, PicoRV32, and later RIDECORE). Then run the same toolchain on custom user RTL. The current execution scope covers Phases 0 to 2 on the local machine, with interfaces prepared for Phases 3 to 4.

---

## 1. Open-source toolchain and local environment

| Pipeline role | Paper reference | Open-source tooling | Local machine status |
| :--- | :--- | :--- | :--- |
| Verilog and SystemVerilog frontend | Yosys and RTLIL ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Yosys (`read_verilog -sv` to word-level RTLIL/JSON) | Installed (`0.63+129`) |
| VHDL frontend | Extension for user RTL | GHDL (`ghdl --synth --out=verilog`) into Yosys RTLIL | Installed (`GHDL 4.1.0`) |
| Theorem prover and kernel | Lean `v4.29.0`, Mathlib, and LRAT ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | Lean 4 (`elan` and `lake`) with `bv_decide` (cached Mathlib deferred to Phases 2 to 3, see `AGENTS.md`) | Installed (`Lean 4.29.0`) |
| Simulation and testbench | Verilog simulator ([p. 4](https://www.alphaxiv.org/pdf/2611.36857?page=4), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | cocotb and Verilator for Python golden references and bug replay | Installed (`cocotb 2.1.0`, `Verilator 5.045`) |
| Model-checking baseline | SymbiYosys and HEC ([p. 2](https://www.alphaxiv.org/pdf/2611.36857?page=2), [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | SymbiYosys (`sby`) and Z3 | Installed (`sby v0.72`, `Z3 4.8.12`) |
| Reference translation | C/C++ to Lean and Sail to Lean ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Python AST reference translator (Python and C/C++) and Sail Lean 4 backend | Built in Phase 2 and Phases 3 to 4 |
| Agentic orchestration | Main agent and parallel subagents ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Python runner (`uv` and Python 3.12) with two Antigravity backends: `google-antigravity` SDK and `agy` CLI fallback (`gemini-4-neon` planner, `gemini-helium` parallel provers) | Installed (`Python 3.12.3`, `uv 0.10.10`, `google-antigravity`, `agy`) |

The local machine has 16 CPU cores, 14 GiB usable RAM (about 12 GiB available), and 8 GiB swap. That covers Phases 0 to 2 and Tier-1 paper benchmarks (`fadd`, `fmul`, `fdiv`, `CMAC`). Heavier runs (`fma`, `PicoRV32`, `RIDECORE`) can move to a 32 GiB machine later.

---

## 2. System architecture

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

### Core components
1. **Hierarchy-preserving RTL-to-Lean compiler ([p. 5 to 6](https://www.alphaxiv.org/pdf/2611.36857?page=5)).**
   - Yosys elaborates Verilog, SystemVerilog, and GHDL-synthesized VHDL to word-level RTLIL/JSON without flattening or bit-blasting.
   - The compiler maps about 40 word-level cell types (`$add`, `$sub`, `$mul`, `$mux`, `$pmux`, `$and`, `$or`, `$xor`, `$shl`, `$shr`, `$sshr`, `$eq`, `$lt`, `$dff`, `$sdff`, `$adff`, `$aldff`, `$dffe`, and similar cells) directly to Lean 4 `BitVec` operations. Lowering for `$mem_v2` and two-phase rising and falling edge clocking are deferred to Phases 3 to 4. Functional `MemArray` helper functions are already in `Runtime.lean`.
   - For each module, the compiler emits `Input`, `State`, and `Output` structs, a topologically ordered `outputs : State → Input → Output`, and a cycle-accurate `step : State → Input → State`.
   - Port-level dependency splitting (Fig. 4, [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) evaluates each submodule output independently using only the inputs it depends on. This removes false combinational loops while preserving module hierarchy.
2. **cocotb and Python verification integration.**
   - A single cocotb and Verilator test runner drives the original RTL with randomized and corner-case inputs. It compares RTL outputs against the compiled Lean 4 FSM (translator soundness check) and Python or C++ golden references. It also replays Lean counterexamples to confirm hardware bugs.
3. **Speculated IR propose, filter, and revise loop ([p. 4 to 5](https://www.alphaxiv.org/pdf/2611.36857?page=4)).**
   - The main agent proposes executable speculated IRs (state, temporal, and specification abstractions) and filters them via native Lean differential execution.
   - Parallel subagents prove adjacent equivalence edges. When an edge times out or produces a counterexample, the main agent subdivides or revises the IR. Once all edges pass, the orchestrator composes the final proof by transitivity.
   - When the prover finds a real `DUV(x) ≠ REF(x)` discrepancy, it replays `x` in cocotb with Verilator. It can then patch the RTL, recompile, and re-prove while reusing intact IRs and `IR ≡ REF` lemmas.

---

## 3. Execution contract for Phases 0 to 2

### Soundness and engineering guarantees
1. **Zero proprietary EDA.** Every step uses only open-source tools: Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, and Lean 4.
2. **Strict proof trust base.** Every completed proof must compile via `lake build` with zero `sorry`, zero `admit`, and zero custom axioms. An automatic `#print axioms` audit allows only Lean's standard axioms and kernel-verified LRAT or `bv_decide` certificates.
3. **Mandatory translator fidelity gate.** No RTL module enters proof search until its compiled Lean 4 FSM passes bit-exact differential validation against cocotb and Verilator over at least 10,000 randomized and corner-case cycles with 0 mismatches.
4. **Confirmed bug standard.** Every reported RTL bug must include a minimal cocotb and Verilator test case that fails on the unmodified RTL against the native reference model.
5. **Reproducible single-command metrics.** Every verification run writes a JSON and Markdown report with proof status, active wall-clock time, Lean build time, translator validation cycles, proof lines of code, theorem count, IR iterations, and LLM token usage.

### Planned repository layout
```text
├── compiler/            # Yosys/GHDL frontend, RTLIL-to-Lean4 emitter, port-dependency splitter
├── lean/                # Lean 4 lake project (BitVec RTL runtime, generated models, proofs)
├── verification/        # cocotb and Verilator differential validator and counterexample replay
├── agent/               # Speculated IR orchestrator, Lean differential filter, parallel proving subagents, repair loop
├── benchmarks/          # Phase 1 to 2 suites (Verilog, SystemVerilog, VHDL) and Phase 3 to 4 paper benchmarks
└── scripts/             # Single-command CLI runners and metric collectors
```

---

## 4. Milestones and exit criteria for Phases 0 to 2

### Phase 0. Environment and Lean 4 runtime bootstrap
- **M0.1, Toolchain setup.** Install `elan` and Lean `v4.29.0` (cached Mathlib via `lake exe cache get` is deferred to Phases 2 to 3 per `AGENTS.md`). Initialize the `lean/` lake workspace and the Python `uv` environment with `cocotb 2.1.0`.
- **M0.2, Lean RTL runtime and `bv_decide` smoke test.** Write the core Lean 4 `BitVec` helper functions (signed and unsigned arithmetic, shifts, muxes, slice and concat, and memory arrays). Verify a 32-bit arithmetic identity with `bv_decide` and `#print axioms`.
  - Exit gate. `lake build` finishes in under 15 seconds with zero `sorry` and clean axioms. `yosys`, `ghdl`, `verilator`, and `cocotb` pass a combined smoke script.

### Phase 1. Multi-HDL hierarchy-preserving RTL-to-Lean compiler
- **M1.1, Word-level Yosys RTLIL to Lean 4 emitter.** Compile combinational and sequential Verilog and SystemVerilog modules into executable `Input`, `State`, `Output`, `outputs`, and `step` Lean 4 state machines covering standard Yosys word-level cells.
- **M1.2, Hierarchy preservation and port-level dependency splitting.** Add intra-module dependency analysis and per-output submodule evaluation (Fig. 4, [p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) to break false combinational loops without flattening.
- **M1.3, VHDL support via GHDL.** Add `ghdl --synth --out=verilog` to the frontend pipeline so synthesizable `.vhd` designs compile through the same RTLIL to Lean 4 flow.
- **M1.4, cocotb and Verilator differential validation.** Build automated differential testing that compares Lean 4 executable FSMs against Verilator and cocotb on four test circuits:
  1. A combinational ALU in Verilog.
  2. A multi-cycle sequential FSM and counter-accumulator in SystemVerilog.
  3. A hierarchical multi-module design with a false combinational loop (Fig. 4 stress test).
  4. A synthesizable VHDL arithmetic and FSM module.
  - Exit gate. Zero mismatches across at least 10,000 cycles per circuit between Lean 4 execution and cocotb with Verilator or GHDL. Generated Lean files keep module hierarchy by reusing submodule definitions.

### Phase 2. Agentic speculated-IR prover, Python golden references, and repair loop
- **M2.1, Python golden references and Lean differential filter.** Support Python golden reference models (validated via cocotb against RTL, then translated or mirrored into executable Lean 4 REF). Add a native Lean differential runner that tests candidate speculated IRs against adjacent models in seconds.
- **M2.2, Propose, filter, and revise orchestrator with parallel subagents.** Build the main agent and parallel proving subagent loop: propose an IR chain, run the Lean differential filter, prove edges in parallel, subdivide timeouts or revise counterexamples, compose by transitivity, and run the kernel audit.
- **M2.3, Closed-loop bug confirmation and repair.** Extract counterexamples, replay them with cocotb and Verilator on the original RTL, apply targeted RTL patches, recompile incrementally, and reuse intact proofs.
- **M2.4, Controlled benchmarks in Verilog, SystemVerilog, and VHDL.** Run the pipeline on 2 to 3 controlled designs that require speculated IRs (for example, a multi-cycle shift-add or Booth multiplier and a multi-cycle restoring or SRT integer divider with Python golden references, plus a VHDL variant).
  - Exit gate.
    1. Kernel-checked equivalence proofs with zero `sorry` on all controlled designs, compared against `sby` (SymbiYosys) and runs without speculated IR.
    2. An injected RTL bug that escapes shallow random testing is caught by the prover, confirmed by a minimal failing cocotb and Verilator test, patched by the repair loop, and re-proved equivalent.

---

## 5. Handoff to Phases 3 to 4

After Phase 2 passes all exit gates, the same infrastructure covers:
- **Phase 3, Paper Tier-1 datapaths.** Add C/C++ to Lean translation for Berkeley SoftFloat 3e and NVDLA C++. Reproduce XiangShan Fudian (`fadd`, `fmul`, `fdiv`, `fma`) and NVDLA int8 `CMAC` with Table II and III ablations.
- **Phase 4, Paper Tier-2 processors.** Add Sail to Lean RV32I export. Reproduce `PicoRV32`, including the `FENCE` `rd` bug discovery ([p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)). Optionally run `RIDECORE` on a 32 GiB machine.
- **Phase 5, Generalization.** Connect custom Verilog, SystemVerilog, and VHDL RTL designs with Python and cocotb golden references.
