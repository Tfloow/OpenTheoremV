import TheoremV.Proofs.ShiftAddMulBuggy.IR1
import TheoremV.Ref.ShiftAddMul

namespace TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF

theorem ir1_eq_ref : ∀ inp,
    TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval, TheoremV.Ref.ShiftAddMul.eval]
  apply congrArg TheoremV.Ref.ShiftAddMul.Output.mk
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

end TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF.ir1_eq_ref
