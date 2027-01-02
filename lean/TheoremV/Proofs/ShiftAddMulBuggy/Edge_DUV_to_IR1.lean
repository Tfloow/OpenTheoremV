import Std.Tactic.BVDecide
import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper
import TheoremV.Proofs.ShiftAddMulBuggy.IR1

/-!
# Edge Proof: `DUV ≡ IR1` for `shift_add_mul_buggy`
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

theorem duv_eq_ir1 (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval inp = TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval inp := by
  cases inp with | mk a b =>
  simp [TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval, TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval, TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.runSteps, TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.step, TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.outputs, TheoremV.Proofs.ShiftAddMulBuggy.IR1.loopRec, TheoremV.Proofs.ShiftAddMulBuggy.IR1.stepRec, Nat.max_def]
  all_goals bv_decide (config := { timeout := 30 })

end TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1
