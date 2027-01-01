import TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper
import TheoremV.Proofs.ShiftAddMulBuggy.IR1

/-!
# Edge Proof: `DUV = IR1` for `shift_add_mul_buggy`

Proves functional equivalence between the cycle-accurate compiled RTL FSM
(`TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval`) and the word-level
`BitVec 16` multiplication model (`TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval`).
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

open TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy
open TheoremV.RTL

private def runInput (a b : BitVec 8) : Input :=
  { a := a, b := b, rst := 0#1, start := 0#1 }

private theorem step_busy (done : BitVec 1) (cnt : BitVec 4)
    (prod mcand : BitVec 16) (mplier : BitVec 8) (a b : BitVec 8) :
    step { procdff_71 := done, procdff_72 := 1#1, procdff_73 := cnt,
           procdff_74 := prod, procdff_75 := mcand, procdff_76 := mplier }
         (runInput a b) =
    { procdff_71 := if cnt == 1#4 then 1#1 else done,
      procdff_72 := if cnt == 1#4 then 0#1 else 1#1,
      procdff_73 := if cnt == 1#4 then 0#4 else cnt - 1#4,
      procdff_74 := if mplier.extractLsb' 0 1 == 1#1 then prod + mcand else prod,
      procdff_75 := mcand.extractLsb' 0 15 ++ 0#1,
      procdff_76 := 0#1 ++ mplier.extractLsb' 1 7 } := by
  simp only [step, runInput, yosysMux, yosysAdd, yosysSub, yosysEq, ext, ofBool, slice]
  have hmax : ∀ x : BitVec 4, (BitVec.setWidth (max 4 4) x == 1#(max 4 4)) = (x == 1#4) := by
    intro x
    rfl
  by_cases h : cnt == 1#4
  · have h' : (BitVec.setWidth (max 4 4) cnt == 1#(max 4 4)) = true := by rw [hmax]; exact h
    simp [h, h']
  · have hfalse : (cnt == 1#4) = false := Bool.eq_false_iff.mpr h
    have h' : (BitVec.setWidth (max 4 4) cnt == 1#(max 4 4)) = false := by rw [hmax]; exact hfalse
    have hne : ¬(BitVec.setWidth (max 4 4) cnt = 1#(max 4 4)) := by
      intro heq
      have := congrArg (· == 1#(max 4 4)) heq
      simp [h'] at this
    simp [hfalse, hne]

private theorem shift_left_step (x : BitVec 16) :
    (x.extractLsb' 0 15 ++ 0#1) = x <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hlt : i - 1 < 15 := by omega
    simp [h0, hlt, hi]

private theorem shift_right_step (x : BitVec 8) :
    (0#1 ++ x.extractLsb' 1 7) = x >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · simp [h7]
  · have hi7 : i = 7 := by omega
    subst hi7
    simp

private theorem bit0_eq_one_iff (x : BitVec 8) :
    (x.extractLsb' 0 1 == 1#1) = x.getLsbD 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro h
    have hb := congrArg (fun v => v.getLsbD 0) h
    simpa [BitVec.getLsbD_extractLsb'] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [BitVec.getLsbD_extractLsb'] using h

private def partialProd (a : BitVec 16) (b : BitVec 8) (k : Nat) : BitVec 16 :=
  match k with
  | 0 => 0#16
  | n + 1 =>
    partialProd a b n + (if b.getLsbD n then a <<< n else 0#16)

private theorem nat_testBit_eq_div_mod (m n : Nat) :
    m.testBit n = (m / 2 ^ n % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases h : m / 2 ^ n % 2 with
  | zero => decide
  | succ k =>
    have : k = 0 := by omega
    subst this
    decide

private theorem partialProd_toNat_eq (a : BitVec 16) (b : BitVec 8) (k : Nat) :
    (partialProd a b k).toNat = (a.toNat * (b.toNat % 2 ^ k)) % 2 ^ 16 := by
  induction k with
  | zero =>
    simp [partialProd, Nat.mod_one]
  | succ n ih =>
    rw [partialProd, BitVec.toNat_add, ih]
    have hbit : b.getLsbD n = (b.toNat / 2 ^ n % 2 == 1) := by
      change b.toNat.testBit n = _
      exact nat_testBit_eq_div_mod b.toNat n
    have hmod : b.toNat % 2 ^ (n + 1) = b.toNat % 2 ^ n + 2 ^ n * (b.toNat / 2 ^ n % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    have hshl : (a <<< n).toNat = (a.toNat * 2 ^ n) % 2 ^ 16 := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    cases hb : b.getLsbD n with
    | false =>
      have hdiv0 : b.toNat / 2 ^ n % 2 = 0 := by
        rw [hb] at hbit
        have hlt : b.toNat / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
        cases h : b.toNat / 2 ^ n % 2 with
        | zero => rfl
        | succ m =>
          have : m = 0 := by omega
          subst this
          simp [h] at hbit
      simp [hmod, hdiv0]
    | true =>
      have hdiv1 : b.toNat / 2 ^ n % 2 = 1 := by
        rw [hb] at hbit
        simpa using hbit.symm
      simp only [↓reduceIte, hshl, hmod, hdiv1, Nat.mul_one, Nat.mul_add]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]

theorem duv_eq_ir1 : ∀ inp,
    TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval inp =
    TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval inp := by
  intro inp
  cases inp with
  | mk a b =>
    have hst1 :
        step (step init { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 })
             { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 } =
        { procdff_71 := 0#1, procdff_72 := 0#1, procdff_73 := 0#4,
          procdff_74 := 0#16, procdff_75 := 0#16, procdff_76 := 0#8 } := by
      simp [step]
    have hst2 :
        step { procdff_71 := 0#1, procdff_72 := 0#1, procdff_73 := 0#4,
               procdff_74 := 0#16, procdff_75 := 0#16, procdff_76 := 0#8 }
             { a := a, b := b, rst := 0#1, start := 1#1 } =
        { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := 8#4,
          procdff_74 := 0#16, procdff_75 := a.zeroExtend 16, procdff_76 := b } := by
      simp [step]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append, BitVec.toNat_setWidth]
      have ha := a.isLt
      simp
      omega
    have hrun : ∀ n i, i + n ≤ 8 →
        (TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.runSteps n
          { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 (8 - i),
            procdff_74 := partialProd (a.zeroExtend 16) b i,
            procdff_75 := (a.zeroExtend 16) <<< i,
            procdff_76 := b >>> i }
          (runInput a b)).procdff_74 = partialProd (a.zeroExtend 16) b (i + n) := by
      intro n
      induction n with
      | zero =>
        intro i _
        simp [TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.runSteps]
      | succ m ih =>
        intro i hi
        simp only [TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.runSteps]
        rw [step_busy, shift_left_step, shift_right_step, bit0_eq_one_iff]
        have hbit : (b >>> i).getLsbD 0 = b.getLsbD i := by
          simp
        have hprod :
            (if (b >>> i).getLsbD 0 then partialProd (a.zeroExtend 16) b i + (a.zeroExtend 16) <<< i
             else partialProd (a.zeroExtend 16) b i) =
            partialProd (a.zeroExtend 16) b (i + 1) := by
          rw [hbit, partialProd]
          cases b.getLsbD i <;> simp
        have hmcand : (a.zeroExtend 16) <<< i <<< 1 = (a.zeroExtend 16) <<< (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
        have hmplier : b >>> i >>> 1 = b >>> (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [hprod, hmcand, hmplier]
        by_cases hlast : BitVec.ofNat 4 (8 - i) == 1#4
        · have hi7 : i = 7 := by
            have h := eq_of_beq hlast
            have hval := congrArg BitVec.toNat h
            simp at hval
            omega
          have hm0 : m = 0 := by omega
          subst hi7
          subst hm0
          simp [TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.runSteps]
        · have hne7 : i ≠ 7 := by
            intro heq
            subst heq
            exact hlast rfl
          have hcnt : BitVec.ofNat 4 (8 - i) - 1#4 = BitVec.ofNat 4 (8 - (i + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_sub]
            omega
          simp only [hlast, Bool.false_eq_true, ↓reduceIte, hcnt]
          have := ih (i + 1) (by omega)
          have heq : i + 1 + m = i + (m + 1) := by omega
          rwa [heq] at this
    simp only [TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval,
               TheoremV.Proofs.ShiftAddMulBuggy.IR1.eval, outputs]
    rw [hst1, hst2]
    have hfin := hrun 8 0 (by omega)
    simp only [Nat.sub_zero, partialProd, BitVec.shiftLeft_zero, BitVec.ushiftRight_zero] at hfin
    rw [show (8#4 : BitVec 4) = BitVec.ofNat 4 8 from rfl]
    rw [show ({ a := a, b := b, rst := 0#1, start := 0#1 } : Input) = runInput a b from rfl]
    have hprod_eq : partialProd (a.zeroExtend 16) b 8 = a.zeroExtend 16 * b.zeroExtend 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [partialProd_toNat_eq (a.zeroExtend 16) b 8]
      have hb : b.toNat % 2 ^ 8 = b.toNat := Nat.mod_eq_of_lt b.isLt
      rw [hb, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have ha := a.isLt
      have hb' := b.isLt
      simp only [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 16 by omega),
                 Nat.mod_eq_of_lt (show b.toNat < 2 ^ 16 by omega)]
    rw [hfin]
    simp only [partialProd, BitVec.shiftLeft_zero] at hprod_eq
    exact congrArg (fun p => ({ product := p } : TheoremV.Ref.ShiftAddMul.Output)) hprod_eq

end TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1
