import TheoremV.Proofs.RestoringDiv.IR1
import TheoremV.Ref.RestoringDiv

namespace TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

/-- BitVec 8 unsigned division and remainder in `IR1` match `Nat` division and remainder in `REF`,
including the divide-by-zero sentinel (`quotient = 255`, `remainder = dividend`). -/
theorem ir1_eq_ref :
    ∀ inp, TheoremV.Proofs.RestoringDiv.IR1.eval inp = TheoremV.Ref.RestoringDiv.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.RestoringDiv.IR1.eval, TheoremV.Ref.RestoringDiv.eval]
  by_cases h : inp.divisor = 0#8
  · simp [h]
  · have hnat : inp.divisor.toNat ≠ 0 := by
      intro hz
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using hz
    have hbv : (inp.divisor == 0#8) = false := by
      simp [h]
    have hnat_beq : (inp.divisor.toNat == 0) = false := by
      simp [hnat]
    simp only [hbv, hnat_beq, Bool.false_eq_true, ↓reduceIte]
    have hq_lt : inp.dividend.toNat / inp.divisor.toNat < 256 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) inp.dividend.isLt
    have hr_lt : inp.dividend.toNat % inp.divisor.toNat < 256 :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) inp.dividend.isLt
    congr 1
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt]

end TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref
