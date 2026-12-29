import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper
import TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1
import TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF

/-!
# End-to-End Composed Equivalence Proof: `shift_add_mul_buggy`

Composes chain `DUV ≡ IR1 ≡ REF` by transitivity.
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.EndToEnd

theorem duv_equiv_ref (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  have h0 := TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1 inp
  have h1 := TheoremV.Proofs.ShiftAddMulBuggy.Edge_IR1_to_REF.ir1_eq_ref inp
  exact Eq.trans h0 h1

end TheoremV.Proofs.ShiftAddMulBuggy.EndToEnd

#print axioms TheoremV.Proofs.ShiftAddMulBuggy.EndToEnd.duv_equiv_ref
