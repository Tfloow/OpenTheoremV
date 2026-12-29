import Std.Tactic.BVDecide
import TheoremV.Ref.RestoringDiv
import TheoremV.Proofs.RestoringDiv.IR1

/-!
# Edge Proof: `IR1 ≡ REF` for `restoring_div`
-/

namespace TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

theorem ir1_eq_ref (inp : TheoremV.Ref.RestoringDiv.Input) :
    TheoremV.Proofs.RestoringDiv.IR1.eval inp = TheoremV.Ref.RestoringDiv.eval inp := by
  cases inp with | mk dividend divisor =>
  have h_ref : TheoremV.Ref.RestoringDiv.eval { dividend := dividend, divisor := divisor } =
      if divisor = 0#8 then { quotient := 255#8, remainder := dividend }
      else { quotient := dividend / divisor, remainder := dividend % divisor } := by
    simp only [TheoremV.Ref.RestoringDiv.eval]
    by_cases h0 : divisor = 0#8
    · subst h0
      have h_id : BitVec.ofNat 8 dividend.toNat = dividend := by
        apply BitVec.eq_of_toNat_eq; simp
      have h_zero : (0#8).toNat == 0 := by decide
      simp [h_zero, h_id]
    · have h_nz_nat : divisor.toNat ≠ 0 := by
        intro heq; apply h0; exact BitVec.eq_of_toNat_eq (by simpa using heq)
      have h_nz : (divisor.toNat == 0) = false := beq_false_of_ne h_nz_nat
      have hq : BitVec.ofNat 8 (dividend.toNat / divisor.toNat) = dividend / divisor := by
        apply BitVec.eq_of_toNat_eq
        have hlt : dividend.toNat / divisor.toNat < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) dividend.isLt
        simp [BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt hlt]
      have hr : BitVec.ofNat 8 (dividend.toNat % divisor.toNat) = dividend % divisor := by
        apply BitVec.eq_of_toNat_eq
        have hlt : dividend.toNat % divisor.toNat < 256 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) dividend.isLt
        simp [BitVec.toNat_ofNat, BitVec.toNat_umod, Nat.mod_eq_of_lt hlt]
      simp [h0, h_nz, hq, hr]
  rw [h_ref]
  by_cases h0 : divisor = 0#8
  · subst h0
    simp only [↓reduceIte]
    simp only [TheoremV.Proofs.RestoringDiv.IR1.eval, TheoremV.Proofs.RestoringDiv.IR1.loopRec, TheoremV.Proofs.RestoringDiv.IR1.stepRec]
    try congr 1
    all_goals bv_decide
  · simp only [h0, ↓reduceIte]
    simp only [TheoremV.Proofs.RestoringDiv.IR1.eval, TheoremV.Proofs.RestoringDiv.IR1.loopRec, TheoremV.Proofs.RestoringDiv.IR1.stepRec]
    try congr 1
    all_goals bv_decide

end TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref
