import Std.Tactic.BVDecide
import TheoremV.Ref.RestoringDiv
import TheoremV.Proofs.RestoringDiv.DuvWrapper
import TheoremV.Proofs.RestoringDiv.IR1

/-!
# Edge Proof: `DUV ≡ IR1` for `restoring_div`
-/

namespace TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

theorem duv_eq_ir1 (inp : TheoremV.Ref.RestoringDiv.Input) :
    TheoremV.Proofs.RestoringDiv.DuvWrapper.eval inp = TheoremV.Proofs.RestoringDiv.IR1.eval inp := by
  cases inp with | mk dividend divisor =>
  simp [TheoremV.Proofs.RestoringDiv.DuvWrapper.eval, TheoremV.Proofs.RestoringDiv.IR1.eval, TheoremV.Proofs.RestoringDiv.DuvWrapper.runSteps, TheoremV.Generated.Restoring_div.Restoring_div.step, TheoremV.Generated.Restoring_div.Restoring_div.outputs, TheoremV.Proofs.RestoringDiv.IR1.loopRec, TheoremV.Proofs.RestoringDiv.IR1.stepRec, Nat.max_def]
  all_goals bv_decide

end TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1
