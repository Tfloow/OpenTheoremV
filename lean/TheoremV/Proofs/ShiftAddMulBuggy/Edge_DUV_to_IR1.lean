import TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper
import TheoremV.Proofs.ShiftAddMulBuggy.IR1

/-!
# Proof Edge: `DUV -> IR1` for `shift_add_mul_buggy`

Proves bit-exact functional equivalence between the unrolled 8-cycle
shift-and-add RTL FSM (`TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval`)
and word-level 16-bit `BitVec` multiplication
(`TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval`).
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

open TheoremV.Generated.Shift_add_mul_buggy
open TheoremV.RTL

private theorem yosysMux_ofBool {w : Nat} (a b : BitVec w) (c : Bool) :
    yosysMux a b (ofBool 1 c) = if c then b else a := by
  cases c <;> simp [yosysMux, ofBool]

private theorem step_active (done : BitVec 1) (count : BitVec 4)
    (acc mcand : BitVec 16) (mplier a b : BitVec 8) :
    Shift_add_mul_buggy.step
      { procdff_71 := done, procdff_72 := 1#1, procdff_73 := count,
        procdff_74 := acc, procdff_75 := mcand, procdff_76 := mplier }
      { a := a, b := b, rst := 0#1, start := 0#1 } =
    { procdff_71 := if count == 1#4 then 1#1 else done,
      procdff_72 := if count == 1#4 then 0#1 else 1#1,
      procdff_73 := if count == 1#4 then 0#4 else count - 1#4,
      procdff_74 := if mplier.extractLsb' 0 1 == 1#1 then acc + mcand else acc,
      procdff_75 := mcand.extractLsb' 0 15 ++ 0#1,
      procdff_76 := 0#1 ++ mplier.extractLsb' 1 7 } := by
  unfold Shift_add_mul_buggy.step
  simp only [yosysEq, yosysAdd, yosysSub, ext, slice, Bool.false_eq_true, ↓reduceIte,
    Bool.and_self, yosysMux_ofBool]
  have h4 : max 4 4 = 4 := rfl
  rw [h4]
  simp only [BitVec.setWidth_eq]
  cases heq : (count == 1#4) <;>
    cases hm : (mplier.extractLsb' 0 1 == 1#1) <;>
    simp [yosysMux, hm]

private theorem lsb_eq_one_toNat (x : BitVec 8) :
    (if x.extractLsb' 0 1 == 1#1 then 1 else 0) = x.toNat % 2 := by
  have h : (x.extractLsb' 0 1).toNat = x.toNat % 2 := by
    simp [BitVec.extractLsb']
  have hlt : x.toNat % 2 < 2 := by omega
  by_cases h1 : x.extractLsb' 0 1 == 1#1
  · have hx : (x.extractLsb' 0 1).toNat = 1 := by
      rw [eq_of_beq h1]; decide
    simp [h1, ← h, hx]
  · have hx : (x.extractLsb' 0 1).toNat ≠ 1 := by
      intro he; apply h1; apply beq_iff_eq.mpr
      exact BitVec.eq_of_toNat_eq (by simpa using he)
    simp [h1]; omega

private theorem shr1_toNat (x : BitVec 8) :
    (0#1 ++ x.extractLsb' 1 7).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_append]
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have : x.toNat < 256 := x.isLt
  omega

private theorem shl1_toNat (x : BitVec 16) :
    (x.extractLsb' 0 15 ++ 0#1).toNat = (x.toNat * 2) % 65536 := by
  rw [BitVec.toNat_append]
  simp [BitVec.extractLsb', Nat.shiftLeft_eq]
  omega

private theorem add_cond_toNat (acc mcand : BitVec 16) (mplier : BitVec 8) :
    (if mplier.extractLsb' 0 1 == 1#1 then acc + mcand else acc).toNat =
      (acc.toNat + mcand.toNat * (mplier.toNat % 2)) % 65536 := by
  have hbit := lsb_eq_one_toNat mplier
  have hacc : acc.toNat < 65536 := acc.isLt
  by_cases h1 : mplier.extractLsb' 0 1 == 1#1
  · simp only [h1, ↓reduceIte] at hbit ⊢
    rw [← hbit, Nat.mul_one, BitVec.toNat_add]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
    rw [← hbit, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hacc]

private theorem mul_bits_8 (x y : Nat) (hy : y < 256) :
    x * (y % 2) +
    x * 2 * (y / 2 % 2) +
    x * 4 * (y / 4 % 2) +
    x * 8 * (y / 8 % 2) +
    x * 16 * (y / 16 % 2) +
    x * 32 * (y / 32 % 2) +
    x * 64 * (y / 64 % 2) +
    x * 128 * (y / 128 % 2) = x * y := by
  have hdecomp :
      y =
        y % 2 +
        2 * (y / 2 % 2) +
        4 * (y / 4 % 2) +
        8 * (y / 8 % 2) +
        16 * (y / 16 % 2) +
        32 * (y / 32 % 2) +
        64 * (y / 64 % 2) +
        128 * (y / 128 % 2) := by omega
  calc
    x * (y % 2) +
        x * 2 * (y / 2 % 2) +
        x * 4 * (y / 4 % 2) +
        x * 8 * (y / 8 % 2) +
        x * 16 * (y / 16 % 2) +
        x * 32 * (y / 32 % 2) +
        x * 64 * (y / 64 % 2) +
        x * 128 * (y / 128 % 2)
      = x * (y % 2 +
          2 * (y / 2 % 2) +
          4 * (y / 4 % 2) +
          8 * (y / 8 % 2) +
          16 * (y / 16 % 2) +
          32 * (y / 32 % 2) +
          64 * (y / 64 % 2) +
          128 * (y / 128 % 2)) := by
            simp only [Nat.mul_add, Nat.mul_assoc]
    _ = x * y := by rw [← hdecomp]

theorem duv_eq_ir1 :
    ∀ inp,
      TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval inp =
        TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval inp := by
  intro inp
  cases inp with
  | mk a b =>
    unfold DuvWrapper.eval IR1.eval
    simp only [DuvWrapper.runSteps, Shift_add_mul_buggy.init, Shift_add_mul_buggy.outputs]
    have h1 : Shift_add_mul_buggy.step {} { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 } = {} := by
      decide
    rw [h1, h1]
    have h2 :
        Shift_add_mul_buggy.step {} { a := a, b := b, rst := 0#1, start := 1#1 } =
        { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := 8#4,
          procdff_74 := 0#16, procdff_75 := 0#8 ++ a, procdff_76 := b } := by
      unfold Shift_add_mul_buggy.step
      simp [yosysMux]
    rw [h2]
    simp only [step_active,
      show (8#4 == 1#4) = false by decide, show (8#4 : BitVec 4) - 1#4 = 7#4 by decide,
      show (7#4 == 1#4) = false by decide, show (7#4 : BitVec 4) - 1#4 = 6#4 by decide,
      show (6#4 == 1#4) = false by decide, show (6#4 : BitVec 4) - 1#4 = 5#4 by decide,
      show (5#4 == 1#4) = false by decide, show (5#4 : BitVec 4) - 1#4 = 4#4 by decide,
      show (4#4 == 1#4) = false by decide, show (4#4 : BitVec 4) - 1#4 = 3#4 by decide,
      show (3#4 == 1#4) = false by decide, show (3#4 : BitVec 4) - 1#4 = 2#4 by decide,
      show (2#4 == 1#4) = false by decide, show (2#4 : BitVec 4) - 1#4 = 1#4 by decide,
      show (1#4 == 1#4) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have ha_init : (0#8 ++ a).toNat = a.toNat := by
      rw [BitVec.toNat_append]; simp
    have hmul :
        ((a.zeroExtend 16) * (b.zeroExtend 16)).toNat = (a.toNat * b.toNat) % 65536 := by
      simp [BitVec.toNat_mul]
    rw [hmul]
    simp only [add_cond_toNat, shl1_toNat, shr1_toNat, ha_init]
    have ha_lt : a.toNat < 256 := a.isLt
    have hb_lt : b.toNat < 256 := b.isLt
    have h0 : (0#16 : BitVec 16).toNat = 0 := rfl
    rw [h0]
    simp only [Nat.mod_add_mod, Nat.mod_mul_mod, Nat.zero_add, Nat.div_div_eq_div_mul]
    have hm1 : a.toNat * 2 % 65536 = a.toNat * 2 := Nat.mod_eq_of_lt (by omega)
    have hm2 : a.toNat * 2 * 2 % 65536 = a.toNat * 4 := by
      rw [Nat.mul_assoc]; exact Nat.mod_eq_of_lt (by omega)
    have hm3 : a.toNat * 2 * 2 * 2 % 65536 = a.toNat * 8 := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mod_eq_of_lt (by omega)
    have hm4 : a.toNat * 2 * 2 * 2 * 2 % 65536 = a.toNat * 16 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mod_eq_of_lt (by omega)
    have hm5 : a.toNat * 2 * 2 * 2 * 2 * 2 % 65536 = a.toNat * 32 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mod_eq_of_lt (by omega)
    have hm6 : a.toNat * 2 * 2 * 2 * 2 * 2 * 2 % 65536 = a.toNat * 64 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mod_eq_of_lt (by omega)
    have hm7 : a.toNat * 2 * 2 * 2 * 2 * 2 * 2 * 2 % 65536 = a.toNat * 128 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_assoc]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    exact congrArg (· % 65536) (mul_bits_8 a.toNat b.toNat hb_lt)

end TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1
