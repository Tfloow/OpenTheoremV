# Phase 0 & Phase 1 Verification Report

- **Overall Status**: `PASS`
- **Active Wall-Clock Time**: `66.096s`
- **Phase 0 `lake build` Time**: `0.31s` (gate `< 15.0s`)
- **Phase 0 Proof LoC / Theorems**: `23` LoC / `3` theorems (`0` `sorry`/`admit`/custom axioms)
- **Speculated IR Iterations / LLM Tokens**: `0` / `0` (Phase 0–1)

## Phase 0 Axiom Audit (`#print axioms` Allowlist)

| Theorem | Axioms | Status |
| :--- | :--- | :--- |
| `TheoremV.SmokeTest.add32_comm` | `propext` | PASS |
| `TheoremV.SmokeTest.and_or_add_identity` | `propext, Classical.choice, Quot.sound, and_or_add_identity._native.bv_decide.ax_1_5` | PASS |
| `TheoremV.SmokeTest.mux_xor_cancel` | `propext, Quot.sound` | PASS |

## Phase 1 Differential Validation (Post-Reset Cycles >= 10,000, X/Z/U Rejected)

| Circuit | HDL / Sim | Compared Cycles | Warmup | Mismatches | Modules Preserved | Compile / Build / Lean / Sim (s) |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| `alu32` | Verilog / verilator | 10000 | 0 | 0 | `alu32` | 0.079 / 2.674 / 1.42 / 15.791 |
| `acc_fsm` | SystemVerilog / verilator | 10000 | 2 | 0 | `acc_fsm` | 0.043 / 2.061 / 1.109 / 15.747 |
| `false_loop_hier` | Verilog / verilator | 10000 | 2 | 0 | `const_adder`, `false_loop_hier` | 0.029 / 1.74 / 0.929 / 14.18 |
| `mac_vhdl` | VHDL / ghdl | 10000 | 2 | 0 | `mac_vhdl` | 0.094 / 1.441 / 0.922 / 3.514 |
