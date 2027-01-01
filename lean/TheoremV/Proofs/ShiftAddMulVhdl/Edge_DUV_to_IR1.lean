import TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper
import TheoremV.Proofs.ShiftAddMulVhdl.IR1

/-!
# Equivalence Proof: `DUV = IR1` for `shift_add_mul_vhdl`

Proves `TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval inp = TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp`
via the shift-and-add loop invariant:
`acc + mcand * mplier.zeroExtend 16 = target` and `mplier.toNat < 2 ^ k`.
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1

open TheoremV.Generated.Shift_add_mul_vhdl.Shift_add_mul_vhdl
open TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper

private theorem cat_zero_extract_eq_ushiftRight (x : BitVec 8) :
    (0#1 ++ x.extractLsb' 1 7) = x >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · simp [h7]
  · have hi7 : i = 7 := by omega
    subst hi7
    simp

private theorem extract_cat_zero_eq_shiftLeft (x : BitVec 16) :
    (x.extractLsb' 0 15 ++ 0#1) = x <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  by_cases h0 : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    simp
  · simp [h0, show i - 1 < 15 by omega, show i < 16 by omega]

private theorem step_invariant (acc mcand : BitVec 16) (mplier : BitVec 8) :
    (if mplier.extractLsb' 0 1 == 1#1 then acc + mcand else acc) +
      (mcand.extractLsb' 0 15 ++ 0#1) * (0#1 ++ mplier.extractLsb' 1 7).zeroExtend 16 =
    acc + mcand * mplier.zeroExtend 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [cat_zero_extract_eq_ushiftRight, extract_cat_zero_eq_shiftLeft]
  have hbit : (mplier.extractLsb' 0 1 == 1#1) = true ↔ mplier.toNat % 2 = 1 := by
    simp only [beq_iff_eq]
    constructor
    · intro h
      have h' : (mplier.extractLsb' 0 1).toNat = (1#1).toNat := congrArg BitVec.toNat h
      simpa [BitVec.extractLsb'_toNat] using h'
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.extractLsb'_toNat] using h
  have hlt_m : mplier.toNat < 256 := mplier.isLt
  have hmod_m : mplier.toNat % 65536 = mplier.toNat := Nat.mod_eq_of_lt (by omega)
  have hmod_d : (mplier.toNat / 2) % 65536 = mplier.toNat / 2 := Nat.mod_eq_of_lt (by omega)
  have hmul_mod :
      ((mcand.toNat * 2 % 65536) * (mplier.toNat / 2)) % 65536 =
      (mcand.toNat * 2 * (mplier.toNat / 2)) % 65536 := by
    rw [Nat.mul_mod (mcand.toNat * 2 % 65536), Nat.mod_mod, ← Nat.mul_mod]
  by_cases hb : (mplier.extractLsb' 0 1 == 1#1) = true
  · have hmod : mplier.toNat % 2 = 1 := hbit.mp hb
    have hsplit : 2 * (mplier.toNat / 2) + 1 = mplier.toNat := by omega
    simp only [hb, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    change ((acc.toNat + mcand.toNat) % 65536 +
        ((mcand.toNat * 2 % 65536) * ((mplier.toNat / 2) % 65536)) % 65536) % 65536 =
      (acc.toNat + (mcand.toNat * (mplier.toNat % 65536)) % 65536) % 65536
    rw [hmod_m, hmod_d, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, hmul_mod, ← Nat.add_mod]
    rw [Nat.add_mod acc.toNat ((mcand.toNat * mplier.toNat) % 65536), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc, Nat.mul_assoc, Nat.add_comm mcand.toNat, ← Nat.mul_add_one, hsplit]
  · have hmod : mplier.toNat % 2 = 0 := by
      have hne : mplier.toNat % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      omega
    have hsplit : 2 * (mplier.toNat / 2) = mplier.toNat := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    change (acc.toNat +
        ((mcand.toNat * 2 % 65536) * ((mplier.toNat / 2) % 65536)) % 65536) % 65536 =
      (acc.toNat + (mcand.toNat * (mplier.toNat % 65536)) % 65536) % 65536
    rw [hmod_m, hmod_d, Nat.add_mod, Nat.mod_mod, hmul_mod, ← Nat.add_mod]
    rw [Nat.add_mod acc.toNat ((mcand.toNat * mplier.toNat) % 65536), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_assoc, hsplit]

private theorem step_busy_eq (st : State) (a b : BitVec 8) (hbusy : st.procdff_56 = 1#1) :
    step st { a := a, b := b, rst := 0#1, start := 0#1 } =
      { procdff_51 := 0#1 ++ st.procdff_51.extractLsb' 1 7
        procdff_52 := st.procdff_52.extractLsb' 0 15 ++ 0#1
        procdff_53 :=
          if st.procdff_51.extractLsb' 0 1 == 1#1 then st.procdff_53 + st.procdff_52
          else st.procdff_53
        procdff_54 := if st.procdff_54 == 1#4 then 0#4 else st.procdff_54 - 1#4
        procdff_55 := if st.procdff_54 == 1#4 then 1#1 else st.procdff_55
        procdff_56 := if st.procdff_54 == 1#4 then 0#1 else 1#1 } := by
  simp only [step, hbusy, TheoremV.RTL.yosysMux, TheoremV.RTL.yosysEq, TheoremV.RTL.yosysAdd,
    TheoremV.RTL.yosysSub, TheoremV.RTL.slice, TheoremV.RTL.ofBool, TheoremV.RTL.ext,
    Bool.false_eq_true, ↓reduceIte, Bool.and_self, beq_self_eq_true]
  have h01 : (0#1 == 1#1) = false := by decide
  simp only [h01, Bool.false_eq_true, ↓reduceIte]
  have hmax : max 4 4 = 4 := rfl
  rw [hmax]
  have hset16 : ∀ x : BitVec 16, x.zeroExtend 16 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  have hset4 : ∀ x : BitVec 4, x.zeroExtend 4 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  simp only [hset16, hset4]
  by_cases h : st.procdff_54 = 1#4 <;> simp [h]

private theorem runSteps_invariant (k : Nat) (st : State) (a b : BitVec 8) (target : BitVec 16)
    (hk : 1 ≤ k) (hk_le : k ≤ 8)
    (hbusy : st.procdff_56 = 1#1)
    (hcnt : st.procdff_54 = BitVec.ofNat 4 k)
    (hinv : st.procdff_53 + st.procdff_52 * st.procdff_51.zeroExtend 16 = target)
    (hmplier : st.procdff_51.toNat < 2 ^ k) :
    (runSteps k st { a := a, b := b, rst := 0#1, start := 0#1 }).procdff_53 = target := by
  induction k generalizing st with
  | zero => omega
  | succ n ih =>
    have hstep := step_busy_eq st a b hbusy
    simp only [runSteps, hstep]
    by_cases hn : n = 0
    · subst hn
      simp only [runSteps]
      have hinv' := step_invariant st.procdff_53 st.procdff_52 st.procdff_51
      rw [hinv] at hinv'
      have hzero : (0#1 ++ st.procdff_51.extractLsb' 1 7) = 0#8 := by
        rw [cat_zero_extract_eq_ushiftRight]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        omega
      rw [hzero] at hinv'
      simpa using hinv'
    · have hne1 : st.procdff_54 ≠ 1#4 := by
        rw [hcnt]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at this
        omega
      apply ih
      · omega
      · omega
      · simp [hne1]
      · simp only [hcnt]
        have hne1' : (BitVec.ofNat 4 (n + 1) == 1#4) = false :=
          beq_false_of_ne (by rw [← hcnt]; exact hne1)
        simp only [hne1', Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · simp only []
        rw [step_invariant, hinv]
      · simp only [cat_zero_extract_eq_ushiftRight, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow, Nat.pow_one]
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega

theorem duv_eq_ir1 : ∀ inp,
    TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval inp =
    TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp := by
  intro inp
  have hprod :
      (runSteps 8
        (step (step (step init { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
          { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
          { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 })
        { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }).procdff_53 =
      inp.a.zeroExtend 16 * inp.b.zeroExtend 16 := by
    apply runSteps_invariant 8
    · omega
    · omega
    · simp [step]
    · simp [step]
    · simp only [step, TheoremV.RTL.yosysMux, beq_self_eq_true, ↓reduceIte]
      have h0 : (0#1 == 1#1) = false := by decide
      simp only [h0, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
      have ha : (BitVec.ofNat 8 0 ++ inp.a) = inp.a.zeroExtend 16 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
          decide_true, Bool.true_and]
        by_cases h8 : i < 8
        · simp [h8]
        · simp [h8, BitVec.getLsbD_of_ge inp.a i (by omega)]
      rw [ha]
    · simp only [step, TheoremV.RTL.yosysMux, beq_self_eq_true, ↓reduceIte]
      have h0 : (0#1 == 1#1) = false := by decide
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact inp.b.isLt
  show ({ product :=
      (outputs
        (runSteps 8
          (step (step (step init { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
            { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
            { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 })
          { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 })
        { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }).product } :
      TheoremV.Ref.ShiftAddMul.Output) =
    { product := inp.a.zeroExtend 16 * inp.b.zeroExtend 16 }
  simp only [outputs, hprod]

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR1.duv_eq_ir1
