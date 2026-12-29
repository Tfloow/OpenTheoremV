# Agent instructions (`AGENTS.md`)

## Grounding in `paper.pdf`

This repository is a clean-room, open-source reproduction of [`paper.pdf`](paper.pdf), *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* (Cao et al., arXiv:2611.36857).

Ground all architectural decisions, compiler semantics, speculated IR workflows, benchmark setups, and evaluation metrics in `paper.pdf` and [`reproduction-plan.md`](reproduction-plan.md).

## Highlight every divergence from `paper.pdf`

Flag every divergence from `paper.pdf` in these four places:
1. The known divergences table below. Update it whenever a divergence is added or resolved.
2. Relevant code comments and docstrings.
3. Commit messages and experiment reports.
4. Direct replies to the user.

Do not silently substitute an algorithm, tool, benchmark simplification, axiom, or model choice. State that it diverges from `paper.pdf` and give the reason.

## Known divergences from `paper.pdf`

| Area | `paper.pdf` specification | Repository implementation | Reason or status |
| :--- | :--- | :--- | :--- |
| VHDL support | Verilog and SystemVerilog only via Yosys ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Adds VHDL-2008 via `ghdl --synth --out=verilog` into Yosys RTLIL (`compiler/frontend.py`) | User requirement to support VHDL RTL alongside Verilog and SystemVerilog. |
| Testbench and golden references | Native Verilog simulation, C/C++ (SoftFloat, NVDLA), and Sail ISA specifications ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Adds Python and cocotb (Verilator for `.v` and `.sv`, GHDL for `.vhd`) for translator validation, bug replay, and Python golden references (`verification/`) | User requirement for a Python and cocotb workflow. C/C++ and Sail paths are planned for Phases 3 to 4 to match the paper's benchmarks. |
| LLM and agent runtime | Claude Code `v2.1.319` and `DeepSeek-V4.1-Flash-1017`, plus commercial LLMs for RIDECORE ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | Targets Gemini via Antigravity (AGY) to comply with terms of service | User requirement for Phase 2 and later. |
| Mathlib dependency | Lean `v4.29.0` with Mathlib ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Lean `v4.29.0` core (`BitVec` and `bv_decide`) in Phases 0 to 1. Cached Mathlib (`lake exe cache get`) is deferred to Phases 2 to 3 | Keeps Phase 0 to 1 incremental builds at 2 to 3 seconds. Mathlib will be added before FPU and algebraic proofs. |
| Commercial HEC baseline | Compares against X-EPIC GalaxFV HEC ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Uses open-source SymbiYosys (`sby`) and Z3 as the model-checking baseline | Requirement for zero proprietary EDA tools. |
| Per-output function shape | `add.outputs { a := x_out, b := b }.y` ([p. 6, Fig. 4](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Emits dedicated `out_<port>` functions per output port alongside `outputs` (`compiler/lean_emitter.py`) | Avoids evaluating sibling output cones while keeping the exact Fig. 4(c) zeroed-unused-input semantics. |
| Memory cell lowering (`$mem_v2`) | Full processor register files and memories in PicoRV32 and RIDECORE ([p. 6 to 8](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | `MemArray`, `memInit`, `memRead`, and `memWrite` helper functions exist in `lean/TheoremV/Runtime.lean`. Yosys `$mem_v2` compiler cell lowering is deferred to Phases 3 to 4 | Not needed for Phase 1 to 2 arithmetic and FSM benchmarks. Will be implemented before PicoRV32 and RIDECORE. |
| Two-phase clocking and async reset | Two-phase rising and falling edge stepping for RIDECORE's falling-edge branch predictor ([p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)) | Single-phase synchronous `step` in Phases 0 to 1. `$adff`, `$adffe`, `$aldff`, and `$_ADFF_*` async reset and load are evaluated on the `step` boundary (`compiler/lean_emitter.py`, `verification/cocotb_runner.py`). Two-phase clocking is deferred to Phase 4 | Sufficient for synchronous single-clock Phase 1 to 3 circuits. Will be added for RIDECORE. |

## Engineering and verification contract

1. **Zero proprietary EDA.** Use only open-source tools: Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, and Lean 4.
2. **Strict proof trust base.** Every completed proof must pass `lake build` with zero `sorry`, zero `admit`, and zero custom axioms. Audit every proof with `#print axioms` and allow only Lean standard axioms and kernel-checked `bv_decide` or LRAT certificates.
3. **Mandatory translator soundness gate.** Every compiled Lean 4 RTL model must pass bit-exact differential validation against cocotb with Verilator or GHDL over at least 10,000 cycles with 0 mismatches before proof search begins.
4. **Confirmed bug standard.** Reproduce any reported RTL defect on the original unmodified RTL using cocotb against the native reference model.
5. **Sequential git commits and GitHub sync.** Commit file changes, new artifacts, reports, and milestones sequentially in atomic commits. Keep the local checkout (`/home/thomas/OpenResearch/qimeng-theoremv-agentic-theorem-proving-with-speculated-irs-for-large-scale-rtl-formal-verification`) up to date and push to `github` after each milestone or change set.
