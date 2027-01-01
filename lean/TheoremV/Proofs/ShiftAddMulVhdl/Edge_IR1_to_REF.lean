import TheoremV.Proofs.ShiftAddMulVhdl.IR1
import TheoremV.Ref.ShiftAddMul

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF

theorem ir1_eq_ref :
    ∀ inp, TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  intro inp
  cases inp with
  | mk a b =>
    simp only [TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval, TheoremV.Ref.ShiftAddMul.eval]
    congr 1

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref
