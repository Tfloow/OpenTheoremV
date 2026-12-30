import TheoremV.Proofs.ShiftAddMul.IR_sub_4
import TheoremV.Proofs.ShiftAddMul.IR_sub_3

/-!
# Equivalence Proof: `ShiftAddMul` IR_sub_4 → IR_sub_3

Proves that the RTL-primitive shift-add recurrence (`IR_sub_4.eval`) equals the
normalized `BitVec` shift-and-add recurrence (`IR_sub_3.eval`) for all 8-bit
inputs `(a, b)` via 1-step induction on the iteration count `n`.
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_4_to_IR_sub_3

open TheoremV.RTL

private theorem acc_step_eq (acc aReg : BitVec 16) (bReg : BitVec 8) :
    yosysMux acc (yosysAdd false false 16 acc aReg) (slice bReg 0 1) =
      acc + (if bReg.getLsbD 0 then aReg else 0#16) := by
  have hcond : (slice bReg 0 1 == 1#1) = bReg.getLsbD 0 := by
    apply Bool.eq_iff_iff.mpr
    simp only [slice, beq_iff_eq, BitVec.getLsbD, Nat.testBit_zero]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.extractLsb'_toNat] using this
    · intro h
      apply BitVec.eq_of_toNat_eq
      have : bReg.toNat % 2 = 1 := by simpa using h
      simp [BitVec.extractLsb'_toNat, this]
  simp only [yosysMux, yosysAdd, ext, Bool.false_eq_true, ↓reduceIte, hcond]
  cases bReg.getLsbD 0 <;> simp

private theorem shift_a_eq (aReg : BitVec 16) :
    (slice aReg 0 15) ++ BitVec.ofNat 1 0 = aReg <<< (1 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp [slice, BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem shift_b_eq (bReg : BitVec 8) :
    BitVec.ofNat 1 0 ++ (slice bReg 1 7) = bReg >>> (1 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp [slice, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem init_a_eq (a : BitVec 8) :
    BitVec.ofNat 8 0 ++ a = a.zeroExtend 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp [BitVec.toNat_setWidth]
  omega

private theorem rtlLoop_eq_loop (n : Nat) (acc aReg : BitVec 16) (bReg : BitVec 8) :
    TheoremV.Proofs.ShiftAddMul.IR_sub_4.rtlLoop n acc aReg bReg =
      TheoremV.Proofs.ShiftAddMul.IR_sub_3.loop n acc aReg bReg := by
  induction n generalizing acc aReg bReg with
  | zero =>
    rfl
  | succ n ih =>
    simp only [TheoremV.Proofs.ShiftAddMul.IR_sub_4.rtlLoop,
      TheoremV.Proofs.ShiftAddMul.IR_sub_3.loop]
    rw [acc_step_eq, shift_a_eq, shift_b_eq]
    exact ih _ _ _

theorem ir_sub_4_eq_ir_sub_3 :
    ∀ inp, TheoremV.Proofs.ShiftAddMul.IR_sub_4.eval inp =
      TheoremV.Proofs.ShiftAddMul.IR_sub_3.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMul.IR_sub_4.eval,
    TheoremV.Proofs.ShiftAddMul.IR_sub_3.eval]
  rw [init_a_eq, rtlLoop_eq_loop]

end TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_4_to_IR_sub_3

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_IR_sub_4_to_IR_sub_3.ir_sub_4_eq_ir_sub_3
