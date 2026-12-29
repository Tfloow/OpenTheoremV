# Agent Instructions (`AGENTS.md`)

## Grounding in `paper.pdf`

This repository is a clean-room, open-source reproduction of **[`paper.pdf`](paper.pdf)**:
> *QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification* (Cao et al., arXiv:2611.36857).

All architectural decisions, compiler semantics, Speculated IR workflows, benchmark setups, and evaluation metrics MUST be grounded in `paper.pdf` and [`reproduction-plan.md`](reproduction-plan.md).

## Mandatory Rule: Always Highlight Divergences from `paper.pdf`

**Every divergence from `paper.pdf` MUST ALWAYS be explicitly highlighted**—in:
1. The **Known Divergences** table below (keep it updated whenever a new divergence is introduced or resolved),
2. Relevant code comments / docstrings,
3. Commit messages and experiment reports, and
4. Direct replies to the user.

Never silently substitute an algorithm, tool, benchmark simplification, axiom, or model choice without explicitly flagging it as a divergence from `paper.pdf` and stating why.

## Known Divergences from `paper.pdf`

| Area | `paper.pdf` Specification | This Repository's Implementation | Reason / Status |
| :--- | :--- | :--- | :--- |
| **VHDL Support** | Verilog / SystemVerilog only via Yosys ([p. 5](https://www.alphaxiv.org/pdf/2611.36857?page=5)) | Adds **VHDL-2008** via `ghdl --synth --out=verilog` → Yosys RTLIL (`compiler/frontend.py`) | User requirement for seamless integration of VHDL RTL alongside Verilog/SV. |
| **Testbench & Golden Refs** | Native Verilog simulation + C/C++ (SoftFloat, NVDLA) and Sail ISA specs ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Adds **Python + cocotb** (Verilator for `.v`/`.sv`, GHDL for `.vhd`) for translator validation, bug replay, and Python golden references (`verification/`) | User requirement for Python/cocotb workflow; C/C++ and Sail paths will still be built in Phases 3–4 to match the paper's benchmarks. |
| **LLM & Agent Runtime** | Claude Code `v2.1.319` + `DeepSeek-V4.1-Flash-1017` (and commercial LLMs for RIDECORE) ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6), [p. 8](https://www.alphaxiv.org/pdf/2611.36857?page=8)) | Targets **Gemini via Antigravity (AGY)** to stay compliant with Terms of Service | User requirement for Phase 2+. |
| **Mathlib Dependency** | Lean `v4.29.0` + Mathlib ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Lean `v4.29.0` core (`BitVec` + `bv_decide`) in Phases 0–1; cached Mathlib (`lake exe cache get`) deferred to Phase 2–3 | Keeps Phase 0–1 incremental builds at ~2–3s; will be added before FPU/algebraic proofs. |
| **Commercial HEC Baseline** | Compares against X-EPIC GalaxFV HEC ([p. 6](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Uses open-source **SymbiYosys (`sby`) + Z3** as the model-checking baseline | Zero proprietary EDA tools requirement. |
| **Per-Output Function Shape** | `add.outputs { a := x_out, b := b }.y` ([p. 6, Fig. 4](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | Emits dedicated `out_<port>` functions per output port alongside `outputs` (`compiler/lean_emitter.py`) | Prevents unnecessary evaluation of sibling output cones while preserving the exact Fig. 4(c) zeroed-unused-input semantics. |
| **Memory Cell Lowering (`$mem_v2`)** | Full processor register files / memories (PicoRV32, RIDECORE, [p. 6–8](https://www.alphaxiv.org/pdf/2611.36857?page=6)) | `MemArray` / `memInit` / `memRead` / `memWrite` primitives are in `lean/TheoremV/Runtime.lean`; Yosys `$mem_v2` compiler cell lowering is **deferred to Phases 3–4** | Not required for Phase 1–2 arithmetic/FSM benchmarks; will be implemented before PicoRV32 / RIDECORE. |
| **Two-Phase Clocking & Async Reset** | Two-phase rising/falling-edge stepping for RIDECORE's falling-edge branch predictor ([p. 7](https://www.alphaxiv.org/pdf/2611.36857?page=7)) | Single-phase synchronous `step` in Phases 0–1; `$adff`/`$adffe`/`$aldff`/`$_ADFF_*` async reset/load evaluated on `step` boundary (`compiler/lean_emitter.py`, `verification/cocotb_runner.py`). Two-phase clocking **deferred to Phase 4** | Sufficient for synchronous single-clock Phase 1–3 circuits; will be added for RIDECORE. |

## Non-Negotiable Engineering & Verification Contract

1. **Zero Proprietary EDA**: Only open-source tools (Yosys, GHDL, Verilator, cocotb, SymbiYosys, Z3, Lean 4).
2. **Strict Proof Trust Base**: Every completed proof must pass `lake build` with **zero `sorry`**, **zero `admit`**, and **zero custom axioms** (audited via `#print axioms`; only Lean standard axioms and kernel-checked `bv_decide`/LRAT certificates).
3. **Mandatory Translator Soundness Gate**: Every compiled Lean 4 RTL model must pass bit-exact differential validation against cocotb + Verilator/GHDL over $\ge 10{,}000$ cycles with `0` mismatches before entering proof search.
4. **Confirmed Bug Standard**: Any reported RTL defect must be reproduced on the original unmodified RTL via cocotb against the native reference model.
5. **Sequential Git Commits & GitHub Sync**: Commit file changes, new artifacts, reports, and milestones **sequentially** in logical, atomic commits to maintain a clear, readable git history. Always keep the local checkout (`/home/thomas/OpenResearch/qimeng-theoremv-agentic-theorem-proving-with-speculated-irs-for-large-scale-rtl-formal-verification`) up to date and push to `github` after each milestone or change set.
