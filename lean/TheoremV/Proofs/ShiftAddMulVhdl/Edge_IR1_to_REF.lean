import TheoremV.Proofs.ShiftAddMulVhdl.IR1
import TheoremV.Ref.ShiftAddMul

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF

open TheoremV.Proofs.ShiftAddMulVhdl.IR1

private theorem loopRec_eq (n : Nat) (acc mcand : BitVec 16) (mplier : BitVec 8) :
    loopRec n acc mcand mplier =
      acc + mcand * BitVec.ofNat 16 (mplier.toNat % 2 ^ n) := by
  induction n generalizing acc mcand mplier with
  | zero =>
    simp [loopRec, Nat.mod_one]
  | succ k ih =>
    simp only [loopRec, stepRec]
    rw [ih]
    have hlsb : (if mplier.getLsbD 0 then acc + mcand else acc) =
        acc + mcand * BitVec.ofNat 16 (mplier.toNat % 2) := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one mplier.toNat with h | h <;> simp [h]
    have hmod : mplier.toNat % 2 ^ (k + 1) =
        mplier.toNat % 2 + 2 * ((mplier.toNat / 2) % 2 ^ k) := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mod_mul]
    rw [hlsb, hmod]
    have hshr : (mplier >>> 1).toNat = mplier.toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hshl : mcand <<< 1 = mcand * 2#16 := by
      bv_omega
    rw [hshr, hshl]
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    rw [BitVec.add_assoc, BitVec.mul_assoc, ← BitVec.mul_add]

theorem ir1_eq_ref :
    ∀ inp, TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval, TheoremV.Ref.ShiftAddMul.eval]
  congr 1
  rw [loopRec_eq]
  have hmod : inp.b.toNat % 2 ^ 8 = inp.b.toNat := Nat.mod_eq_of_lt inp.b.isLt
  rw [hmod, BitVec.zero_add]
  have hzx : inp.a.zeroExtend 16 = BitVec.ofNat 16 inp.a.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans inp.a.isLt (by decide : 2 ^ 8 < 2 ^ 16))]
  rw [hzx, ← BitVec.ofNat_mul]

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR1_to_REF.ir1_eq_ref
