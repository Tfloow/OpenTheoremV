import TheoremV.Proofs.RestoringDiv.DuvWrapper
import TheoremV.Proofs.RestoringDiv.IR1

/-!
# Proof Edge: `DUV -> IR1` for `restoring_div`

Proves bit-exact functional equivalence between the unrolled 8-cycle
restoring-division RTL FSM (`TheoremV.Proofs.RestoringDiv.DuvWrapper.eval`)
and the word-level 8-bit `BitVec` division/remainder specification
(`TheoremV.Proofs.RestoringDiv.IR1.eval`), including divide-by-zero handling.
-/

namespace TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

open TheoremV.Generated.Restoring_div
open TheoremV.RTL

private def activeStep (rem : BitVec 9) (quot div : BitVec 8) : BitVec 9 × BitVec 8 :=
  let trial : BitVec 9 := rem.extractLsb' 0 8 ++ quot.extractLsb' 7 1
  let div9 : BitVec 9 := 0#1 ++ div
  let ge : Bool := BitVec.ule div9 trial
  let rem' : BitVec 9 := if ge then trial - div9 else trial
  let quot' : BitVec 8 := quot.extractLsb' 0 7 ++ if ge then 1#1 else 0#1
  (rem', quot')

private def iterN (n : Nat) (div : BitVec 8) (st : BitVec 9 × BitVec 8) : BitVec 9 × BitVec 8 :=
  match n with
  | 0 => st
  | k + 1 => iterN k div (activeStep st.1 st.2 div)

private theorem yosysMux_ofBool {w : Nat} (a b : BitVec w) (c : Bool) :
    yosysMux a b (ofBool 1 c) = if c then b else a := by
  cases c <;> simp [yosysMux, ofBool]

private theorem step_active (done : BitVec 1) (count : BitVec 4)
    (rem : BitVec 9) (quot div d1 d2 : BitVec 8) :
    Restoring_div.step
      { procdff_74 := done, procdff_75 := 1#1, procdff_76 := count,
        procdff_77 := rem, procdff_78 := quot, procdff_79 := div }
      { dividend := d1, divisor := d2, rst := 0#1, start := 0#1 } =
    { procdff_74 := if count == 1#4 then 1#1 else done,
      procdff_75 := if count == 1#4 then 0#1 else 1#1,
      procdff_76 := if count == 1#4 then 0#4 else count - 1#4,
      procdff_77 := (activeStep rem quot div).1,
      procdff_78 := (activeStep rem quot div).2,
      procdff_79 := div } := by
  unfold Restoring_div.step activeStep
  simp only [yosysEq, yosysGe, yosysSub, ext, slice, Bool.false_eq_true, ↓reduceIte,
    Bool.and_self, yosysMux_ofBool]
  have h4 : max 4 4 = 4 := rfl
  have h9 : max 9 9 = 9 := rfl
  rw [h4, h9]
  simp only [BitVec.setWidth_eq]
  change _ = _
  cases hge : BitVec.ule (0#1 ++ div) (rem.extractLsb' 0 8 ++ quot.extractLsb' 7 1) <;>
    cases heq : (count == 1#4) <;>
    simp [yosysMux]

private theorem duv_eq_iterN (inp : TheoremV.Ref.RestoringDiv.Input) :
    TheoremV.Proofs.RestoringDiv.DuvWrapper.eval inp =
      let st := iterN 8 inp.divisor (0#9, inp.dividend)
      { quotient := st.2, remainder := st.1.extractLsb' 0 8 } := by
  unfold TheoremV.Proofs.RestoringDiv.DuvWrapper.eval
  simp only [TheoremV.Proofs.RestoringDiv.DuvWrapper.runSteps,
    Restoring_div.init, Restoring_div.outputs, slice]
  have h1 : Restoring_div.step {} { dividend := 0#8, divisor := 0#8, rst := 1#1, start := 0#1 } = {} := by
    decide
  rw [h1, h1]
  have h2 :
      Restoring_div.step {} { dividend := inp.dividend, divisor := inp.divisor, rst := 0#1, start := 1#1 } =
      { procdff_74 := 0#1, procdff_75 := 1#1, procdff_76 := 8#4,
        procdff_77 := 0#9, procdff_78 := inp.dividend, procdff_79 := inp.divisor } := by
    unfold Restoring_div.step
    simp [yosysMux]
  rw [h2]
  simp only [step_active, iterN,
    show (8#4 == 1#4) = false by decide, show (8#4 : BitVec 4) - 1#4 = 7#4 by decide,
    show (7#4 == 1#4) = false by decide, show (7#4 : BitVec 4) - 1#4 = 6#4 by decide,
    show (6#4 == 1#4) = false by decide, show (6#4 : BitVec 4) - 1#4 = 5#4 by decide,
    show (5#4 == 1#4) = false by decide, show (5#4 : BitVec 4) - 1#4 = 4#4 by decide,
    show (4#4 == 1#4) = false by decide, show (4#4 : BitVec 4) - 1#4 = 3#4 by decide,
    show (3#4 == 1#4) = false by decide, show (3#4 : BitVec 4) - 1#4 = 2#4 by decide,
    show (2#4 == 1#4) = false by decide, show (2#4 : BitVec 4) - 1#4 = 1#4 by decide,
    show (1#4 == 1#4) = true by decide,
    Bool.false_eq_true, ↓reduceIte]

private theorem append_toNat_1 {w : Nat} (hi : BitVec w) (lo : BitVec 1) :
    (hi ++ lo).toNat = hi.toNat * 2 + lo.toNat := by
  rw [BitVec.toNat_append]
  simp only [Nat.shiftLeft_eq, Nat.pow_one]
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : lo.toNat = 0 ∨ lo.toNat = 1 := by have := lo.isLt; omega
  rcases hlo with h | h
  · simp [h]
  · rw [h]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have : (hi.toNat * 2 + 1) % 2 = 1 := by omega
      simp [this]
    | succ i =>
      have h1 : (1 : Nat).testBit (i + 1) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ^ (i + 1) ≥ 2 := by
          rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
        rw [Nat.div_eq_of_lt (by omega)]
      rw [Nat.testBit_or, h1, Bool.or_false]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hd : (hi.toNat * 2 + 1) / 2 ^ (i + 1) = hi.toNat * 2 / 2 ^ (i + 1) := by
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have hdm : 2 ^ i * (hi.toNat / 2 ^ i) + hi.toNat % 2 ^ i = hi.toNat :=
          Nat.div_add_mod hi.toNat (2 ^ i)
        have h2 : hi.toNat * 2 =
            (2 ^ i * 2) * (hi.toNat / 2 ^ i) + (hi.toNat % 2 ^ i) * 2 := by
          calc hi.toNat * 2
              = (2 ^ i * (hi.toNat / 2 ^ i) + hi.toNat % 2 ^ i) * 2 := by rw [hdm]
            _ = 2 ^ i * (hi.toNat / 2 ^ i) * 2 + (hi.toNat % 2 ^ i) * 2 := by rw [Nat.add_mul]
            _ = (2 ^ i * 2) * (hi.toNat / 2 ^ i) + (hi.toNat % 2 ^ i) * 2 := by
                  rw [Nat.mul_right_comm (2 ^ i)]
        have h1' : hi.toNat * 2 + 1 =
            (2 ^ i * 2) * (hi.toNat / 2 ^ i) + ((hi.toNat % 2 ^ i) * 2 + 1) := by
          rw [h2, Nat.add_assoc]
        have hmlt : hi.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt hi.toNat hpos
        have hmul_pos : 0 < 2 ^ i * 2 := Nat.mul_pos hpos (by decide)
        rw [h1', h2, Nat.mul_add_div hmul_pos, Nat.mul_add_div hmul_pos,
            Nat.div_eq_of_lt (show hi.toNat % 2 ^ i * 2 + 1 < 2 ^ i * 2 by omega),
            Nat.div_eq_of_lt (show hi.toNat % 2 ^ i * 2 < 2 ^ i * 2 by omega)]
      rw [hd]

private theorem extract_0_8_toNat (r : BitVec 9) :
    (r.extractLsb' 0 8).toNat = r.toNat % 256 := by
  simp [BitVec.extractLsb']

private theorem extract_7_1_toNat (q : BitVec 8) :
    (q.extractLsb' 7 1).toNat = q.toNat / 128 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hq : q.toNat < 256 := q.isLt
  have : q.toNat / 128 < 2 := by omega
  exact Nat.mod_eq_of_lt this

private theorem extract_0_7_toNat (q : BitVec 8) :
    (q.extractLsb' 0 7).toNat = q.toNat % 128 := by
  simp [BitVec.extractLsb']

private theorem zero_div9_toNat (d : BitVec 8) :
    (0#1 ++ d).toNat = d.toNat := by
  rw [BitVec.toNat_append]
  simp

private theorem mod_pow_succ_decomp (a m : Nat) :
    a % 2 ^ (m + 1) = 2 ^ m * ((a % 2 ^ (m + 1)) / 2 ^ m) + a % 2 ^ m := by
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdm : 2 ^ m * ((a % 2 ^ (m + 1)) / 2 ^ m) + (a % 2 ^ (m + 1)) % 2 ^ m = a % 2 ^ (m + 1) :=
    Nat.div_add_mod (a % 2 ^ (m + 1)) (2 ^ m)
  have hmod : (a % 2 ^ (m + 1)) % 2 ^ m = a % 2 ^ m := by
    rw [hpow2]; exact Nat.mod_mul_left_mod a 2 (2 ^ m)
  rw [hmod] at hdm
  exact hdm.symm

private theorem div_pow_step (a m : Nat) :
    a / 2 ^ m = 2 * (a / 2 ^ (m + 1)) + (a % 2 ^ (m + 1)) / 2 ^ m := by
  have hpm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdm : 2 ^ (m + 1) * (a / 2 ^ (m + 1)) + a % 2 ^ (m + 1) = a :=
    Nat.div_add_mod a (2 ^ (m + 1))
  have hrew : 2 ^ (m + 1) * (a / 2 ^ (m + 1)) = 2 ^ m * (2 * (a / 2 ^ (m + 1))) := by
    rw [hpow2, Nat.mul_comm 2 (2 ^ m), Nat.mul_assoc]
  calc a / 2 ^ m
      = (2 ^ (m + 1) * (a / 2 ^ (m + 1)) + a % 2 ^ (m + 1)) / 2 ^ m := by rw [hdm]
    _ = (2 ^ m * (2 * (a / 2 ^ (m + 1))) + a % 2 ^ (m + 1)) / 2 ^ m := by rw [hrew]
    _ = 2 * (a / 2 ^ (m + 1)) + (a % 2 ^ (m + 1)) / 2 ^ m := Nat.mul_add_div hpm_pos _ _

private theorem activeStep_zero_toNat (r : BitVec 9) (q : BitVec 8) :
    let st := activeStep r q 0#8
    st.1.toNat = (r.toNat % 256) * 2 + q.toNat / 128 ∧
    st.2.toNat = (q.toNat % 128) * 2 + 1 := by
  unfold activeStep
  have hge : BitVec.ule (0#1 ++ 0#8) (r.extractLsb' 0 8 ++ q.extractLsb' 7 1) = true := by
    simp [BitVec.ule]
  simp only [hge, ↓reduceIte]
  have hdiv0 : (0#1 ++ 0#8 : BitVec 9) = 0#9 := by decide
  rw [hdiv0, BitVec.sub_zero]
  exact ⟨by rw [append_toNat_1, extract_0_8_toNat, extract_7_1_toNat],
         by rw [append_toNat_1, extract_0_7_toNat]; simp⟩

private theorem iterN_zero_inv (a k n : Nat) (r : BitVec 9) (q : BitVec 8)
    (ha : a < 256) (hkn : k + n = 8)
    (hr : (r.extractLsb' 0 8).toNat = a / 2 ^ (8 - k))
    (hq : q.toNat = (a % 2 ^ (8 - k)) * 2 ^ k + (2 ^ k - 1)) :
    let st := iterN n 0#8 (r, q)
    (st.1.extractLsb' 0 8).toNat = a ∧ st.2.toNat = 255 := by
  induction n generalizing k r q with
  | zero =>
    have hk : k = 8 := by omega
    subst hk
    simp only [iterN, Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul,
      Nat.zero_add] at hr hq ⊢
    exact ⟨hr, hq⟩
  | succ n ih =>
    have hk8 : k < 8 := by omega
    let st' := activeStep r q 0#8
    have hstep := activeStep_zero_toNat r q
    have hr' : st'.1.toNat = (r.toNat % 256) * 2 + q.toNat / 128 := hstep.1
    have hq' : st'.2.toNat = (q.toNat % 128) * 2 + 1 := hstep.2
    rw [extract_0_8_toNat] at hr
    let m := 7 - k
    have hm1 : 8 - k = m + 1 := by omega
    have hm0 : 8 - (k + 1) = m := by omega
    have hpow : 2 ^ m * 2 ^ k = 128 := by
      have : m + k = 7 := by omega
      calc 2 ^ m * 2 ^ k = 2 ^ (m + k) := (Nat.pow_add 2 m k).symm
        _ = 2 ^ 7 := by rw [this]
        _ = 128 := by decide
    have hpowk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hq_decomp : q.toNat =
        128 * ((a % 2 ^ (m + 1)) / 2 ^ m) + (a % 2 ^ m * 2 ^ k + (2 ^ k - 1)) := by
      have hmid : 2 ^ m * ((a % 2 ^ (m + 1)) / 2 ^ m) * 2 ^ k = 128 * ((a % 2 ^ (m + 1)) / 2 ^ m) := by
        rw [Nat.mul_comm (2 ^ m), Nat.mul_assoc, hpow, Nat.mul_comm]
      have hms := mod_pow_succ_decomp a m
      have hstep1 : q.toNat = (a % 2 ^ (m + 1)) * 2 ^ k + (2 ^ k - 1) := by rw [hq, hm1]
      rw [hstep1, hms, Nat.add_mul, hmid, Nat.add_assoc,
          Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt (Nat.mod_lt a hpm_pos)]
      simp only [Nat.add_zero]
    have hq_tail_lt : a % 2 ^ m * 2 ^ k + (2 ^ k - 1) < 128 := by
      rw [← hpow]
      have h1 : a % 2 ^ m + 1 ≤ 2 ^ m := Nat.mod_lt a hpm_pos
      calc a % 2 ^ m * 2 ^ k + (2 ^ k - 1)
          < a % 2 ^ m * 2 ^ k + 2 ^ k := by omega
        _ = (a % 2 ^ m + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ h1
    have hq_div : q.toNat / 128 = (a % 2 ^ (m + 1)) / 2 ^ m := by
      rw [hq_decomp, Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hq_tail_lt, Nat.add_zero]
    have hq_mod : q.toNat % 128 = a % 2 ^ m * 2 ^ k + (2 ^ k - 1) := by
      rw [hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_tail_lt]
    have hlt256 : a / 2 ^ m < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
    have hr_next : (st'.1.extractLsb' 0 8).toNat = a / 2 ^ (8 - (k + 1)) := by
      rw [extract_0_8_toNat, hr', hr, hq_div, hm1, hm0,
          Nat.mul_comm (a / 2 ^ (m + 1)) 2, ← div_pow_step a m]
      exact Nat.mod_eq_of_lt hlt256
    have hq_next : st'.2.toNat = (a % 2 ^ (8 - (k + 1))) * 2 ^ (k + 1) + (2 ^ (k + 1) - 1) := by
      rw [hq', hq_mod, hm0, hpowk]
      have : (a % 2 ^ m * 2 ^ k + (2 ^ k - 1)) * 2 + 1 =
          a % 2 ^ m * (2 * 2 ^ k) + (2 * 2 ^ k - 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
        have : 2 ^ k * 2 = 2 * 2 ^ k := Nat.mul_comm _ _
        rw [this]
        omega
      exact this
    exact ih (k + 1) st'.1 st'.2 (by omega) hr_next hq_next

private theorem iterN_nonzero_inv (div : BitVec 8) (a k n : Nat) (r : BitVec 9) (q : BitVec 8)
    (hd0 : 0 < div.toNat) (ha : a < 256) (hkn : k + n = 8)
    (hr : r.toNat = (a / 2 ^ (8 - k)) % div.toNat)
    (hq : q.toNat = (a % 2 ^ (8 - k)) * 2 ^ k + (a / 2 ^ (8 - k)) / div.toNat) :
    let st := iterN n div (r, q)
    (st.1.extractLsb' 0 8).toNat = a % div.toNat ∧ st.2.toNat = a / div.toNat := by
  have hd256 : div.toNat < 256 := div.isLt
  induction n generalizing k r q with
  | zero =>
    have hk : k = 8 := by omega
    subst hk
    simp only [iterN, Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul,
      Nat.zero_add] at hr hq ⊢
    constructor
    · rw [extract_0_8_toNat, hr]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a hd0) hd256)
    · exact hq
  | succ n ih =>
    have hk8 : k < 8 := by omega
    let st' := activeStep r q div
    let m := 7 - k
    have hm1 : 8 - k = m + 1 := by omega
    have hm0 : 8 - (k + 1) = m := by omega
    have hpow : 2 ^ m * 2 ^ k = 128 := by
      have : m + k = 7 := by omega
      calc 2 ^ m * 2 ^ k = 2 ^ (m + k) := (Nat.pow_add 2 m k).symm
        _ = 2 ^ 7 := by rw [this]
        _ = 128 := by decide
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpowk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hr_lt256 : r.toNat < 256 := by
      rw [hr]; exact Nat.lt_trans (Nat.mod_lt _ hd0) hd256
    have hhi_lt : a / 2 ^ (m + 1) < 2 ^ k := by
      have h256 : 2 ^ (m + 1) * 2 ^ k = 256 := by
        rw [hpow2, Nat.mul_assoc, hpow]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hqdiv_lt : (a / 2 ^ (m + 1)) / div.toNat < 2 ^ k :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
    have hq_decomp : q.toNat =
        128 * ((a % 2 ^ (m + 1)) / 2 ^ m) +
        (a % 2 ^ m * 2 ^ k + (a / 2 ^ (m + 1)) / div.toNat) := by
      have hmid : 2 ^ m * ((a % 2 ^ (m + 1)) / 2 ^ m) * 2 ^ k = 128 * ((a % 2 ^ (m + 1)) / 2 ^ m) := by
        rw [Nat.mul_comm (2 ^ m), Nat.mul_assoc, hpow, Nat.mul_comm]
      have hms := mod_pow_succ_decomp a m
      have hstep1 : q.toNat = (a % 2 ^ (m + 1)) * 2 ^ k + (a / 2 ^ (m + 1)) / div.toNat := by
        rw [hq, hm1]
      rw [hstep1, hms, Nat.add_mul, hmid, Nat.add_assoc,
          Nat.mul_add_div hpm_pos, Nat.div_eq_of_lt (Nat.mod_lt a hpm_pos)]
      simp only [Nat.add_zero]
    have hq_tail_lt : a % 2 ^ m * 2 ^ k + (a / 2 ^ (m + 1)) / div.toNat < 128 := by
      rw [← hpow]
      have h1 : a % 2 ^ m + 1 ≤ 2 ^ m := Nat.mod_lt a hpm_pos
      calc a % 2 ^ m * 2 ^ k + (a / 2 ^ (m + 1)) / div.toNat
          < a % 2 ^ m * 2 ^ k + 2 ^ k := by omega
        _ = (a % 2 ^ m + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ h1
    have hq_div : q.toNat / 128 = (a % 2 ^ (m + 1)) / 2 ^ m := by
      rw [hq_decomp, Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hq_tail_lt, Nat.add_zero]
    have hq_mod : q.toNat % 128 = a % 2 ^ m * 2 ^ k + (a / 2 ^ (m + 1)) / div.toNat := by
      rw [hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_tail_lt]
    have hb_lt : (a % 2 ^ (m + 1)) / 2 ^ m < 2 := by
      have : a % 2 ^ (m + 1) < 2 * 2 ^ m := by rw [← hpow2]; exact Nat.mod_lt a (by omega)
      exact Nat.div_lt_of_lt_mul (by omega)
    let trial : BitVec 9 := r.extractLsb' 0 8 ++ q.extractLsb' 7 1
    let div9 : BitVec 9 := 0#1 ++ div
    have htrial_val : trial.toNat =
        ((a / 2 ^ (m + 1)) % div.toNat) * 2 + (a % 2 ^ (m + 1)) / 2 ^ m := by
      show (r.extractLsb' 0 8 ++ q.extractLsb' 7 1).toNat = _
      rw [append_toNat_1, extract_0_8_toNat, extract_7_1_toNat,
          Nat.mod_eq_of_lt hr_lt256, hr, hq_div, hm1]
    have hdiv9_val : div9.toNat = div.toNat := zero_div9_toNat div
    have htrial_lt_2d : trial.toNat < 2 * div.toNat := by
      rw [htrial_val]
      have : (a / 2 ^ (m + 1)) % div.toNat < div.toNat := Nat.mod_lt _ hd0
      omega
    have hhi_eq : a / 2 ^ m = div.toNat * (2 * ((a / 2 ^ (m + 1)) / div.toNat)) + trial.toNat := by
      rw [div_pow_step a m, htrial_val]
      have hdm : div.toNat * ((a / 2 ^ (m + 1)) / div.toNat) + (a / 2 ^ (m + 1)) % div.toNat =
          a / 2 ^ (m + 1) := Nat.div_add_mod (a / 2 ^ (m + 1)) div.toNat
      have hmul : div.toNat * (2 * ((a / 2 ^ (m + 1)) / div.toNat)) =
          2 * (div.toNat * ((a / 2 ^ (m + 1)) / div.toNat)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm div.toNat 2, Nat.mul_assoc]
      rw [hmul]
      omega
    have hule_eq : BitVec.ule div9 trial = decide (div.toNat ≤ trial.toNat) := by
      simp [BitVec.ule, hdiv9_val]
    have hr_next : st'.1.toNat = (a / 2 ^ (8 - (k + 1))) % div.toNat := by
      change (if BitVec.ule div9 trial then trial - div9 else trial).toNat = _
      rw [hm0, hule_eq]
      by_cases hge : div.toNat ≤ trial.toNat
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hsub : (trial - div9).toNat = trial.toNat - div.toNat := by
          rw [BitVec.toNat_sub, hdiv9_val]
          have : trial.toNat < 512 := trial.isLt
          omega
        rw [hsub, hhi_eq, Nat.mul_add_mod]
        have hrem_eq : trial.toNat = (trial.toNat - div.toNat) + div.toNat := by omega
        have hmod_t : trial.toNat % div.toNat = trial.toNat - div.toNat := by
          calc trial.toNat % div.toNat
              = ((trial.toNat - div.toNat) + div.toNat) % div.toNat := by rw [← hrem_eq]
            _ = (trial.toNat - div.toNat) % div.toNat := Nat.add_mod_right _ _
            _ = trial.toNat - div.toNat := Nat.mod_eq_of_lt (by omega)
        exact hmod_t.symm
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        rw [hhi_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hq_next : st'.2.toNat =
        (a % 2 ^ (8 - (k + 1))) * 2 ^ (k + 1) + (a / 2 ^ (8 - (k + 1))) / div.toNat := by
      change (q.extractLsb' 0 7 ++ if BitVec.ule div9 trial then 1#1 else 0#1).toNat = _
      rw [hm0, append_toNat_1, extract_0_7_toNat, hq_mod, hule_eq, hpowk]
      by_cases hge : div.toNat ≤ trial.toNat
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hbit : (1#1 : BitVec 1).toNat = 1 := by decide
        rw [hbit, hhi_eq, Nat.mul_add_div hd0]
        have hdiv_t : trial.toNat / div.toNat = 1 := by
          have h1 : trial.toNat = div.toNat + (trial.toNat - div.toNat) := by omega
          rw [h1, Nat.add_div_left _ hd0, Nat.div_eq_of_lt (by omega)]
        rw [hdiv_t, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
        omega
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        have hbit : (0#1 : BitVec 1).toNat = 0 := by decide
        have hlt_d : trial.toNat < div.toNat := Nat.lt_of_not_ge hge
        rw [hbit, hhi_eq, Nat.mul_add_div hd0, Nat.div_eq_of_lt hlt_d,
            Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
        omega
    exact ih (k + 1) st'.1 st'.2 (by omega) hr_next hq_next

theorem duv_eq_ir1 :
    ∀ inp,
      TheoremV.Proofs.RestoringDiv.DuvWrapper.eval inp =
        TheoremV.Proofs.RestoringDiv.IR1.eval inp := by
  intro inp
  rw [duv_eq_iterN]
  unfold TheoremV.Proofs.RestoringDiv.IR1.eval
  by_cases hzero : inp.divisor == 0#8
  · simp only [hzero, ↓reduceIte]
    have hd : inp.divisor = 0#8 := eq_of_beq hzero
    rw [hd]
    have hres := iterN_zero_inv inp.dividend.toNat 0 8 0#9 inp.dividend inp.dividend.isLt
      (by omega) (by simp; exact (Nat.div_eq_of_lt inp.dividend.isLt).symm)
      (by simp [Nat.mod_eq_of_lt inp.dividend.isLt])
    congr 1
    · exact BitVec.eq_of_toNat_eq (by simpa using hres.2)
    · exact BitVec.eq_of_toNat_eq hres.1
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hd0 : 0 < inp.divisor.toNat := by
      have hne : inp.divisor ≠ 0#8 := by intro h; exact hzero (beq_iff_eq.mpr h)
      have htn : inp.divisor.toNat ≠ 0 := by
        intro h; exact hne (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hres := iterN_nonzero_inv inp.divisor inp.dividend.toNat 0 8 0#9 inp.dividend
      hd0 inp.dividend.isLt (by omega)
      (by simp [Nat.div_eq_of_lt inp.dividend.isLt])
      (by simp [Nat.mod_eq_of_lt inp.dividend.isLt, Nat.div_eq_of_lt inp.dividend.isLt])
    congr 1
    · exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_udiv]; exact hres.2)
    · exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod]; exact hres.1)

end TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1
