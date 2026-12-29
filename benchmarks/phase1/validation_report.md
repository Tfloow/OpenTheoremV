# Phase 0 and Phase 1 verification report

- Overall status is `PASS`.
- Active wall-clock time is `66.096s`.
- Phase 0 `lake build` time is `0.31s` (gate `< 15.0s`).
- Phase 0 proof has `23` lines of code and `3` theorems with `0` `sorry`, `0` `admit`, and `0` custom axioms.
- Speculated IR iterations are `0` and LLM tokens are `0` for Phases 0 to 1.

## Phase 0 axiom audit (`#print axioms` allowlist)

| Theorem | Axioms | Status |
| :--- | :--- | :--- |
| `TheoremV.SmokeTest.add32_comm` | `propext` | PASS |
| `TheoremV.SmokeTest.and_or_add_identity` | `propext, Classical.choice, Quot.sound, and_or_add_identity._native.bv_decide.ax_1_5` | PASS |
| `TheoremV.SmokeTest.mux_xor_cancel` | `propext, Quot.sound` | PASS |

## Phase 1 differential validation (at least 10,000 post-reset cycles, X/Z/U rejected)

| Circuit | HDL and simulator | Compared cycles | Warmup | Mismatches | Modules preserved | Compile, build, Lean, and simulation time (s) |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| `alu32` | Verilog / verilator | 10000 | 0 | 0 | `alu32` | 0.079 / 2.674 / 1.42 / 15.791 |
| `acc_fsm` | SystemVerilog / verilator | 10000 | 2 | 0 | `acc_fsm` | 0.043 / 2.061 / 1.109 / 15.747 |
| `false_loop_hier` | Verilog / verilator | 10000 | 2 | 0 | `const_adder`, `false_loop_hier` | 0.029 / 1.74 / 0.929 / 14.18 |
| `mac_vhdl` | VHDL / ghdl | 10000 | 2 | 0 | `mac_vhdl` | 0.094 / 1.441 / 0.922 / 3.514 |
