import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMul.DuvWrapper
import TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR_sub_4
import TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_4_to_IR_sub_3
import TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_3_to_IR1
import TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

/-!
# End-to-End Composed Equivalence Proof: `shift_add_mul`

Composes chain `DUV ≡ IR_sub_4 ≡ IR_sub_3 ≡ IR1 ≡ REF` by transitivity.
-/

namespace TheoremV.Proofs.ShiftAddMul.EndToEnd

theorem duv_equiv_ref (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  have h0 := TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR_sub_4.duv_eq_ir_sub_4 inp
  have h1 := TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_4_to_IR_sub_3.ir_sub_4_eq_ir_sub_3 inp
  have h2 := TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_3_to_IR1.ir_sub_3_eq_ir1 inp
  have h3 := TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref inp
  exact Eq.trans (Eq.trans (Eq.trans h0 h1) h2) h3

end TheoremV.Proofs.ShiftAddMul.EndToEnd

#print axioms TheoremV.Proofs.ShiftAddMul.EndToEnd.duv_equiv_ref
