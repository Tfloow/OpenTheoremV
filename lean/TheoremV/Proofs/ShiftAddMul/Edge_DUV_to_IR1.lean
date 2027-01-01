import TheoremV.Proofs.ShiftAddMul.DuvWrapper
import TheoremV.Proofs.ShiftAddMul.IR1

/-!
# Edge Proof: `DUV = IR1` for `shift_add_mul`

Proves that the 8-cycle shift-and-add multiplier RTL (`DuvWrapper.eval`)
equals the word-level `BitVec 16` multiplication model (`IR1.eval`).
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1

open TheoremV.Generated.Shift_add_mul.Shift_add_mul
open TheoremV.RTL

/-- Single-step algebraic invariant for the shift-and-add loop while `busy = 1#1`. -/
private theorem step_mul_invariant (acc mc : BitVec 16) (mp : BitVec 8) :
    let acc' := yosysMux acc (yosysAdd false false 16 acc mc) (slice mp 0 1)
    let mc'  := (slice mc 0 15) ++ BitVec.ofNat 1 0
    let mp'  := BitVec.ofNat 1 0 ++ (slice mp 1 7)
    acc' + mc' * mp'.zeroExtend 16 = acc + mc * mp.zeroExtend 16 := by
  have hmc : ((slice mc 0 15) ++ BitVec.ofNat 1 0) = mc * 2#16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [slice, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
    have hlt : mc.toNat < 65536 := mc.isLt
    omega
  have hmp : mp.zeroExtend 16 =
      2#16 * (BitVec.ofNat 1 0 ++ slice mp 1 7).zeroExtend 16 + (slice mp 0 1).zeroExtend 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [slice, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
    have hlt : mp.toNat < 256 := mp.isLt
    omega
  dsimp only
  rw [hmc, hmp]
  simp only [yosysMux, yosysAdd, ext, Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_eq]
  rw [BitVec.mul_add]
  have hterm : mc * 2#16 * (BitVec.ofNat 1 0 ++ slice mp 1 7).setWidth 16 =
      mc * (2#16 * (BitVec.ofNat 1 0 ++ slice mp 1 7).setWidth 16) :=
    BitVec.mul_assoc _ _ _
  rw [hterm]
  by_cases h : (slice mp 0 1) = 1#1
  · have h1 : (slice mp 0 1).setWidth 16 = 1#16 := by rw [h]; rfl
    have hcond : (slice mp 0 1 == 1#1) = true := by simpa using h
    rw [hcond, if_pos rfl, h1, BitVec.mul_one, BitVec.add_assoc, BitVec.add_comm mc]
  · have h0 : (slice mp 0 1) = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (slice mp 0 1).toNat < 2 := (slice mp 0 1).isLt
      have hne : (slice mp 0 1).toNat ≠ 1 := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp only [BitVec.toNat_ofNat]
      omega
    have h0' : (slice mp 0 1).setWidth 16 = 0#16 := by rw [h0]; rfl
    have hcond : (slice mp 0 1 == 1#1) = false := by simpa using h
    rw [hcond, if_neg (by decide), h0', BitVec.mul_zero, BitVec.add_zero]

/-- After `n` active steps (with `1 ≤ n ≤ 8` and `cnt = n#4`), `runSteps` preserves
    `product + mcand * mplier.zeroExtend 16` and shifts `mplier` right by `n` bits. -/
private theorem runSteps_active_spec (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (acc mc : BitVec 16) (mp : BitVec 8) (inp : Input)
    (hrst : inp.rst = 0#1) (hstart : inp.start = 0#1) :
    let st := { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 n,
                procdff_74 := acc, procdff_75 := mc, procdff_76 := mp }
    let st' := TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps n st inp
    st'.procdff_74 + st'.procdff_75 * st'.procdff_76.zeroExtend 16 = acc + mc * mp.zeroExtend 16 ∧
    st'.procdff_76.toNat = mp.toNat / (2 ^ n) := by
  induction n generalizing acc mc mp with
  | zero => omega
  | succ k ih =>
    have hinv := step_mul_invariant acc mc mp
    have hmp_shift : (BitVec.ofNat 1 0 ++ slice mp 1 7).toNat = mp.toNat / 2 := by
      simp only [slice, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
      have hlt : mp.toNat < 256 := mp.isLt
      omega
    cases k with
    | zero =>
      simp only [TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps, step, hrst, hstart,
        yosysMux, yosysEq, yosysAdd, yosysSub, ext, ofBool, Bool.false_eq_true, ↓reduceIte]
      constructor
      · simpa [yosysMux, yosysAdd, ext] using hinv
      · simpa [Nat.pow_one] using hmp_shift
    | succ m =>
      have hne1 : ¬(BitVec.ofNat 4 (m + 2) = BitVec.ofNat 4 1) := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hsub : BitVec.ofNat 4 (m + 2) - BitVec.ofNat 4 1 = BitVec.ofNat 4 (m + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]
        omega
      have hstep :
          step { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (m + 2),
                 procdff_74 := acc, procdff_75 := mc, procdff_76 := mp } inp =
          { procdff_71 := 0#1,
            procdff_72 := 1#1,
            procdff_73 := BitVec.ofNat 4 (m + 1),
            procdff_74 := yosysMux acc (yosysAdd false false 16 acc mc) (slice mp 0 1),
            procdff_75 := (slice mc 0 15) ++ BitVec.ofNat 1 0,
            procdff_76 := BitVec.ofNat 1 0 ++ slice mp 1 7 } := by
        simp only [step, hrst, hstart, yosysMux, yosysEq, yosysSub, ext, ofBool,
          Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
        simp [hsub]
        have hne : ¬(BitVec.ofNat (max 4 4) (m + 2) = 1#(max 4 4)) := hne1
        exact ⟨hne, fun h => absurd h hne⟩
      change (TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps (m + 1)
          (step { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (m + 2),
                  procdff_74 := acc, procdff_75 := mc, procdff_76 := mp } inp) inp).procdff_74 +
        (TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps (m + 1)
          (step { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (m + 2),
                  procdff_74 := acc, procdff_75 := mc, procdff_76 := mp } inp) inp).procdff_75 *
        (TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps (m + 1)
          (step { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (m + 2),
                  procdff_74 := acc, procdff_75 := mc, procdff_76 := mp } inp) inp).procdff_76.zeroExtend 16 =
        acc + mc * mp.zeroExtend 16 ∧
        (TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps (m + 1)
          (step { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (m + 2),
                  procdff_74 := acc, procdff_75 := mc, procdff_76 := mp } inp) inp).procdff_76.toNat =
        mp.toNat / 2 ^ (m + 2)
      rw [hstep]
      have ⟨hacc, hmp⟩ := ih (by omega) (by omega)
        (yosysMux acc (yosysAdd false false 16 acc mc) (slice mp 0 1))
        ((slice mc 0 15) ++ BitVec.ofNat 1 0)
        (BitVec.ofNat 1 0 ++ slice mp 1 7)
      constructor
      · rw [hacc]
        exact hinv
      · rw [hmp, hmp_shift, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- `DuvWrapper.eval` matches `IR1.eval` for all 8-bit inputs `(a, b)`. -/
theorem duv_eq_ir1 : ∀ inp,
    TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval inp =
    TheoremV.Proofs.ShiftAddMul.IR1.eval inp := by
  intro inp
  unfold TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval TheoremV.Proofs.ShiftAddMul.IR1.eval
  dsimp only
  have hst2 :
      step (step (step init { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
          { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
        { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 } =
      { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 8,
        procdff_74 := 0#16, procdff_75 := BitVec.ofNat 8 0 ++ inp.a, procdff_76 := inp.b } := by
    simp [step, yosysMux]
  rw [hst2]
  have ⟨hprod, hmp0⟩ := runSteps_active_spec 8 (by omega) (by omega)
    0#16 (BitVec.ofNat 8 0 ++ inp.a) inp.b
    { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 } rfl rfl
  have hmp_zero : (TheoremV.Proofs.ShiftAddMul.DuvWrapper.runSteps 8
      { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 8,
        procdff_74 := 0#16, procdff_75 := BitVec.ofNat 8 0 ++ inp.a, procdff_76 := inp.b }
      { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }).procdff_76 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : inp.b.toNat < 256 := inp.b.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hmp_zero] at hprod
  have hzero_ext : (0#8 : BitVec 8).zeroExtend 16 = 0#16 := rfl
  rw [hzero_ext, BitVec.mul_zero, BitVec.add_zero, BitVec.zero_add] at hprod
  have ha_ext : BitVec.ofNat 8 0 ++ inp.a = inp.a.zeroExtend 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
    have hlt : inp.a.toNat < 256 := inp.a.isLt
    omega
  rw [ha_ext] at hprod
  dsimp only [outputs]
  rw [ha_ext, hprod]

end TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR1.duv_eq_ir1
