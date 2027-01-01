import Std.Tactic.BVDecide
import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper
import TheoremV.Proofs.ShiftAddMulVhdl.IR1

/-!
# Edge Proof: `DUV ≡ IR1` for `shift_add_mul_vhdl`
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1

theorem duv_eq_ir1 (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval inp = TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp := by
  cases inp with | mk a b =>
  simp [TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval, TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval, TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.runSteps, TheoremV.Generated.Shift_add_mul_vhdl.Shift_add_mul_vhdl.step, TheoremV.Generated.Shift_add_mul_vhdl.Shift_add_mul_vhdl.outputs, TheoremV.Proofs.ShiftAddMulVhdl.IR1.loopRec, TheoremV.Proofs.ShiftAddMulVhdl.IR1.stepRec, Nat.max_def]
  all_goals bv_decide (config := { timeout := 30 })

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1.duv_eq_ir1
