import Std.Tactic.BVDecide
import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMul.DuvWrapper
import TheoremV.Proofs.ShiftAddMul.IR1

/-!
# Edge Proof: `DUV ≡ IR1` for `shift_add_mul`
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1

theorem duv_eq_ir1 (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval inp = TheoremV.Proofs.ShiftAddMul.IR1.eval inp := by
  cases inp with | mk a b =>
  simp [TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval, TheoremV.Proofs.ShiftAddMul.IR1.eval, TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps, TheoremV.Generated.Shift_add_mul.Shift_add_mul.step, TheoremV.Generated.Shift_add_mul.Shift_add_mul.outputs, TheoremV.Proofs.ShiftAddMul.IR1.loopRec, TheoremV.Proofs.ShiftAddMul.IR1.stepRec, Nat.max_def]
  all_goals bv_decide (config := { timeout := 30 })

end TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1
