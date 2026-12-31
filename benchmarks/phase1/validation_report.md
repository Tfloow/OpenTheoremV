# Phase 0 & Phase 1 Verification Report

- **Overall Status**: `PASS`
- **Active Wall-Clock Time**: `105.287s`
- **Phase 0 `lake build` Time**: `2.08s` (gate `< 15.0s`)
- **Phase 0 Proof LoC / Theorems**: `249` LoC / `15` theorems (`0` `sorry`/`admit`/custom axioms)
- **Speculated IR Iterations / LLM Tokens**: `0` / `0` (Phase 0–1)

## Phase 0 Axiom Audit (`#print axioms` Allowlist)

| Theorem | Axioms | Status |
| :--- | :--- | :--- |
| `TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9` | PASS |
| `TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_11, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_16, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_21, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.RestoringDiv.EndToEnd.duv_equiv_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_11, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_16, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_21, TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9` | PASS |
| `TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMul.EndToEnd.duv_equiv_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9, TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9` | PASS |
| `TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF.ir1_eq_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMulBuggy.EndToEnd.duv_equiv_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9, TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1.duv_eq_ir1` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9` | PASS |
| `TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.Proofs.ShiftAddMulVhdl.EndToEnd.duv_equiv_ref` | `propext, Classical.choice, Quot.sound, TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1.duv_eq_ir1._native.bv_decide.ax_1_9, TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref._native.bv_decide.ax_1_6` | PASS |
| `TheoremV.SmokeTest.add32_comm` | `propext` | PASS |
| `TheoremV.SmokeTest.and_or_add_identity` | `propext, Classical.choice, Quot.sound, TheoremV.SmokeTest.and_or_add_identity._native.bv_decide.ax_1_5` | PASS |
| `TheoremV.SmokeTest.mux_xor_cancel` | `propext, Quot.sound` | PASS |

## Phase 1 Differential Validation (Post-Reset Cycles >= 10,000, X/Z/U Rejected)

| Circuit | HDL / Sim | Compared Cycles | Warmup | Mismatches | Modules Preserved | Compile / Build / Lean / Sim (s) |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| `alu32` | Verilog / verilator | 10000 | 0 | 0 | `alu32` | 0.078 / 0.961 / 0.555 / 7.401 |
| `acc_fsm` | SystemVerilog / verilator | 10000 | 2 | 0 | `acc_fsm` | 0.021 / 0.771 / 0.531 / 6.073 |
| `false_loop_hier` | Verilog / verilator | 10000 | 2 | 0 | `const_adder`, `false_loop_hier` | 0.02 / 0.881 / 0.465 / 6.65 |
| `mac_vhdl` | VHDL / ghdl | 10000 | 2 | 0 | `mac_vhdl` | 0.066 / 0.677 / 0.456 / 1.212 |
