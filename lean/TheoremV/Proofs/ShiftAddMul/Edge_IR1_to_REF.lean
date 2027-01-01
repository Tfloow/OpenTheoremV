import TheoremV.Proofs.ShiftAddMul.IR1
import TheoremV.Ref.ShiftAddMul

namespace TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

theorem ir1_eq_ref :
    ∀ inp, TheoremV.Proofs.ShiftAddMul.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  intro inp
  rfl

end TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref
