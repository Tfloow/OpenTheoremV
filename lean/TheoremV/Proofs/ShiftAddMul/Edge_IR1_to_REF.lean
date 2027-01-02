import Std.Tactic.BVDecide
import TheoremV.Ref.ShiftAddMul
import TheoremV.Proofs.ShiftAddMul.IR1

/-!
# Edge Proof: `IR1 ≡ REF` for `shift_add_mul`
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

theorem ir1_eq_ref (inp : TheoremV.Ref.ShiftAddMul.Input) :
    TheoremV.Proofs.ShiftAddMul.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  cases inp with | mk a b =>
  have h_ref : BitVec.ofNat 16 (a.toNat * b.toNat) = a.zeroExtend 16 * b.zeroExtend 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_mul]
  simp only [TheoremV.Proofs.ShiftAddMul.IR1.eval, TheoremV.Ref.ShiftAddMul.eval, TheoremV.Proofs.ShiftAddMul.IR1.loopRec, TheoremV.Proofs.ShiftAddMul.IR1.stepRec]
  try rw [h_ref]
  try congr 1
  bv_decide (config := { timeout := 30 })

end TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref
