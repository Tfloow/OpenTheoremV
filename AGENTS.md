# Agent instructions

Clean-room, open-source reproduction of [`paper.pdf`](paper.pdf) (*QiMeng-TheoremV*, Cao et al., arXiv:2611.36857). Ground architectural decisions, compiler semantics, speculated IR workflows, benchmarks, and metrics in `paper.pdf` and [`reproduction-plan.md`](reproduction-plan.md).

## Highlight every divergence from `paper.pdf`

Flag every divergence from `paper.pdf` in:
1. The known divergences table below. Update it when adding or resolving a divergence.
2. Relevant code comments and docstrings.
3. Commit messages and experiment reports.
4. Direct replies to the user.

Never silently substitute an algorithm, tool, benchmark simplification, axiom, or model choice.

## Known divergences from `paper.pdf`

| Area | `paper.pdf` | Repository | Reason or status |
| :--- | :--- | :--- | :--- |
| VHDL support | Verilog and SystemVerilog via Yosys ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Adds VHDL-2008 via `ghdl --synth --out=verilog` into Yosys (`compiler/frontend.py`) | User requirement for VHDL RTL. |
| Testbench and golden references | Native Verilog simulation, C/C++ (SoftFloat, NVDLA), Sail ISA ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Adds Python and cocotb with Verilator or GHDL (`verification/`) | User requirement. C/C++ and Sail paths planned for Phases 3 to 4. |
| LLM and agent runtime | Claude Code `v2.1.319`, `DeepSeek-V4.1-Flash-1017`, commercial LLMs for RIDECORE ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | Targets Gemini via Antigravity (AGY) | Terms of service compliance for Phase 2+. |
| Mathlib dependency | Lean `v4.29.0` with Mathlib ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Lean `v4.29.0` core (`BitVec`, `bv_decide`) in Phases 0 to 1; Mathlib deferred to Phases 2 to 3 | Keeps builds at 2 to 3 seconds until FPU and algebraic proofs. |
| Commercial HEC baseline | X-EPIC GalaxFV HEC ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | SymbiYosys (`sby`) and Z3 | Zero proprietary EDA tools. |
| Per-output function shape | `add.outputs { a := x_out, b := b }.y` ([p. 6, Fig. 4](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Dedicated `out_<port>` functions alongside `outputs` (`compiler/lean_emitter.py`) | Avoids evaluating sibling output cones while matching Fig. 4(c) zeroed-unused-input semantics. |
| Memory cell lowering (`$mem_v2`) | Register files and memories in PicoRV32 and RIDECORE ([p. 6 to 8](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | `MemArray` helpers in `lean/TheoremV/Runtime.lean`; `$mem_v2` lowering deferred to Phases 3 to 4 | Needed only for PicoRV32 and RIDECORE. |
| Two-phase clocking and async reset | Two-phase rising/falling-edge stepping ([p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)) | Single-phase `step`; async reset/load evaluated at `step` boundary; two-phase deferred to Phase 4 | Sufficient for single-clock Phase 1 to 3 circuits. |

## Verification contract

1. **Zero proprietary EDA.** Use only open-source tools (Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, Lean 4).
2. **Proof trust base.** Enforced by `verification/proof_audit.py` and `tests/test_proof_audit.py`.
3. **Translator soundness gate.** Every compiled Lean 4 RTL model must pass bit-exact cocotb differential validation over at least 10,000 cycles with 0 mismatches before proof search begins.
4. **Confirmed bug standard.** Reproduce any reported RTL defect on the original unmodified RTL using cocotb against the native reference model.
5. **Sequential commits and sync.** Commit changes sequentially in atomic commits and push to `github` after each milestone or change set.
