import TheoremV.Proofs.ShiftAddMul.IR_sub_3
import TheoremV.Proofs.ShiftAddMul.IR1

/-!
# Equivalence Proof: `ShiftAddMul` IR_sub_3 → IR1

Proves that the 3-register 8-iteration shift-and-add datapath recurrence
(`IR_sub_3.eval`) equals word-level 16-bit `BitVec` multiplication (`IR1.eval`)
for all 8-bit inputs `(a, b)`.
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_3_to_IR1

private theorem mod_two_pow_succ (x n : Nat) :
    x % 2 ^ (n + 1) = x % 2 + 2 * (x / 2 % 2 ^ n) := by
  have h1 : x / 2 % 2 ^ n = x % (2 * 2 ^ n) / 2 := Nat.mod_mul_right_div_self x 2 (2 ^ n) |>.symm
  have h2 : x % (2 * 2 ^ n) % 2 = x % 2 := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right 2 (2 ^ n))
  rw [Nat.pow_succ', h1, ← h2]
  exact (Nat.mod_add_div (x % (2 * 2 ^ n)) 2).symm

private theorem shiftLeft_one_eq_mul_two (a : BitVec 16) :
    a <<< (1 : Nat) = a * 2#16 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

private theorem loop_eq (n : Nat) (acc aReg : BitVec 16) (bReg : BitVec 8) :
    TheoremV.Proofs.ShiftAddMul.IR_sub_3.loop n acc aReg bReg =
      acc + aReg * BitVec.ofNat 16 (bReg.toNat % 2 ^ n) := by
  induction n generalizing acc aReg bReg with
  | zero =>
    simp [TheoremV.Proofs.ShiftAddMul.IR_sub_3.loop, Nat.mod_one]
  | succ n ih =>
    simp only [TheoremV.Proofs.ShiftAddMul.IR_sub_3.loop]
    rw [ih, mod_two_pow_succ, shiftLeft_one_eq_mul_two]
    have hsr : (bReg >>> (1 : Nat)).toNat = bReg.toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlsb : bReg.getLsbD 0 = decide (bReg.toNat % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_zero]
    rw [hsr, hlsb, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_add]
    have hassoc : aReg * (BitVec.ofNat 16 2 * BitVec.ofNat 16 (bReg.toNat / 2 % 2 ^ n)) =
        aReg * 2#16 * BitVec.ofNat 16 (bReg.toNat / 2 % 2 ^ n) := by
      rw [← BitVec.mul_assoc]
    rw [hassoc, BitVec.add_assoc acc]
    congr 1
    by_cases h : bReg.toNat % 2 = 1
    · simp [h]
    · have h0 : bReg.toNat % 2 = 0 := by omega
      simp [h0]

theorem ir_sub_3_eq_ir1 :
    ∀ inp, TheoremV.Proofs.ShiftAddMul.IR_sub_3.eval inp = TheoremV.Proofs.ShiftAddMul.IR1.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMul.IR_sub_3.eval, TheoremV.Proofs.ShiftAddMul.IR1.eval]
  rw [loop_eq]
  congr 1
  rw [BitVec.zero_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt inp.b.isLt]

end TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_3_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_3_to_IR1.ir_sub_3_eq_ir1
