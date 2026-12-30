import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper
import TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR_sub_3
import TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR_sub_3_to_IR1
import TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF

/-!
# End-to-End Composed Equivalence Proof: `shift_add_mul_vhdl`

Composes chain `DUV ≡ IR_sub_3 ≡ IR1 ≡ REF` by transitivity.
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.EndToEnd

theorem duv_equiv_ref (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  have h0 := TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR_sub_3.duv_eq_ir_sub_3 inp
  have h1 := TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR_sub_3_to_IR1.ir_sub_3_eq_ir1 inp
  have h2 := TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref inp
  exact Eq.trans (Eq.trans h0 h1) h2

end TheoremV.Proofs.ShiftAddMulVhdl.EndToEnd

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.EndToEnd.duv_equiv_ref
