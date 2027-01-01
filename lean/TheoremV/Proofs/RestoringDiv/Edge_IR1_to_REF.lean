import TheoremV.Ref.RestoringDiv
import TheoremV.Proofs.RestoringDiv.IR1

/-!
# Proof Edge: `IR1 ≡ REF` for `restoring_div`

Proves functional equivalence between the pure word-level `BitVec`
restoring-division datapath (`TheoremV.Proofs.RestoringDiv.IR1.eval`) and the
`Nat`-based golden reference (`TheoremV.Ref.RestoringDiv.eval`) for all 8-bit
dividend/divisor inputs, including RISC-V division-by-zero semantics.

The proof uses explicit loop invariants over `divLoop` for both `divisor = 0`
and `divisor > 0`, relying solely on Lean's standard kernel axioms.
-/

namespace TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

open TheoremV.Proofs.RestoringDiv.IR1

private theorem append_one_toNat {w : Nat} (hi : BitVec w) (lo : BitVec 1) :
    (hi ++ lo).toNat = hi.toNat * 2 + lo.toNat := by
  rw [BitVec.toNat_append]
  have hlo : lo.toNat < 2 := by simpa using lo.isLt
  have hval : lo.toNat = 0 ∨ lo.toNat = 1 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ j =>
    simp [Nat.testBit_succ]
    rcases hval with h | h <;> simp [h]
    · simp [Nat.shiftLeft_eq]
    · have h1 : (hi.toNat <<< 1 ||| 1) / 2 = (hi.toNat <<< 1 ||| 1) >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow]
      have h2 : (hi.toNat * 2 + 1) / 2 = hi.toNat := by omega
      rw [h1, h2, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1bit : Nat.testBit 1 (1 + j) = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 1 < 2 ^ (1 + j) := by
          have : 2 ≤ 2 ^ (1 + j) := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ (1 + j) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.div_eq_of_lt this]
      simp [h1bit]

private theorem append_zero_one_toNat (d : BitVec 8) :
    ((0#1 : BitVec 1) ++ d).toNat = d.toNat := by
  rw [BitVec.toNat_append]
  simp

private theorem extractLsb_rem_toNat (r : BitVec 9) :
    (r.extractLsb' 0 8).toNat = r.toNat % 256 := by
  simp [BitVec.extractLsb'_toNat]

private theorem extractLsb_q_lo_toNat (q : BitVec 8) :
    (q.extractLsb' 0 7).toNat = q.toNat % 128 := by
  simp [BitVec.extractLsb'_toNat]

private theorem extractLsb_q_hi_toNat (q : BitVec 8) :
    (q.extractLsb' 7 1).toNat = q.toNat / 128 := by
  simp [BitVec.extractLsb'_toNat]
  have hq : q.toNat < 256 := by simpa using q.isLt
  omega

private theorem divStep_zero_toNat (s : DivState) :
    (divStep 0#8 s).rem.toNat = (s.rem.toNat % 256) * 2 + s.q.toNat / 128 ∧
    (divStep 0#8 s).q.toNat = (s.q.toNat % 128) * 2 + 1 := by
  unfold divStep
  have hd : ((0#1 : BitVec 1) ++ (0#8 : BitVec 8)).toNat = 0 := by simp
  have hge : BitVec.ule ((0#1 : BitVec 1) ++ (0#8 : BitVec 8))
      (s.rem.extractLsb' 0 8 ++ s.q.extractLsb' 7 1) = true := by
    simp [BitVec.ule]
  simp only [hge, ↓reduceIte]
  constructor
  · rw [BitVec.toNat_sub, hd, append_one_toNat, extractLsb_rem_toNat, extractLsb_q_hi_toNat]
    have hrm : s.rem.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
    have hqd : s.q.toNat / 128 < 2 := by
      have hq : s.q.toNat < 256 := by simpa using s.q.isLt
      omega
    omega
  · rw [append_one_toNat, extractLsb_q_lo_toNat]
    simp

private theorem divLoop_zero_inv (n : Nat) (a : BitVec 8) (s : DivState) (hn : n ≤ 8)
    (hrem : s.rem.toNat = a.toNat / 2 ^ n)
    (hq : s.q.toNat = (a.toNat % 2 ^ n) * 2 ^ (8 - n) + (2 ^ (8 - n) - 1)) :
    (divLoop n 0#8 s).rem.toNat = a.toNat ∧
    (divLoop n 0#8 s).q.toNat = 255 := by
  induction n generalizing s with
  | zero =>
    simp [divLoop] at hrem hq ⊢
    exact ⟨hrem, by omega⟩
  | succ m ih =>
    have hm : m ≤ 8 := by omega
    have hpow_m : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow_sub : 2 ^ (8 - m) = 2 * 2 ^ (7 - m) := by
      have : 8 - m = (7 - m) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hprod : 2 ^ (m + 1) * 2 ^ (7 - m) = 256 := by
      have : (m + 1) + (7 - m) = 8 := by omega
      rw [← Nat.pow_add, this]
    have hprod_m : 2 ^ m * 2 ^ (7 - m) = 128 := by
      have : m + (7 - m) = 7 := by omega
      rw [← Nat.pow_add, this]
    have ha_lt : a.toNat < 256 := by simpa using a.isLt
    let p := a.toNat / 2 ^ (m + 1)
    let t := a.toNat % 2 ^ (m + 1)
    let bit := t / 2 ^ m
    let r := t % 2 ^ m
    have ha_decomp : a.toNat = 2 ^ m * (2 * p + bit) + r := by
      have h1 : a.toNat = 2 ^ (m + 1) * p + t := by
        simpa [p, t] using (Nat.div_add_mod a.toNat (2 ^ (m + 1))).symm
      have h2 : t = 2 ^ m * bit + r := by
        simpa [bit, r] using (Nat.div_add_mod t (2 ^ m)).symm
      rw [h1, h2, hpow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ m) p]
      omega
    have hr_lt : r < 2 ^ m := Nat.mod_lt t hpow_m
    have ht_lt : t < 2 ^ (m + 1) := Nat.mod_lt a.toNat (Nat.two_pow_pos (m + 1))
    have hbit_lt : bit < 2 := by
      dsimp [bit]
      exact (Nat.div_lt_iff_lt_mul hpow_m).2 (by rw [hpow_succ] at ht_lt; omega)
    have hdiv_m : a.toNat / 2 ^ m = 2 * p + bit := by
      rw [ha_decomp, Nat.mul_add_div hpow_m, Nat.div_eq_of_lt hr_lt]; omega
    have hmod_m : a.toNat % 2 ^ m = r := by
      rw [ha_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have h7m : 8 - (m + 1) = 7 - m := by omega
    have hq_decomp : s.q.toNat = 128 * bit + (r * 2 ^ (7 - m) + (2 ^ (7 - m) - 1)) := by
      rw [hq, h7m]
      have h2 : t = 2 ^ m * bit + r := by
        simpa [bit, r] using (Nat.div_add_mod t (2 ^ m)).symm
      have h2' : a.toNat % 2 ^ (m + 1) = t := rfl
      rw [h2', h2]
      calc
        (2 ^ m * bit + r) * 2 ^ (7 - m) + (2 ^ (7 - m) - 1)
            = (2 ^ m * 2 ^ (7 - m)) * bit + (r * 2 ^ (7 - m) + (2 ^ (7 - m) - 1)) := by
              rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_assoc]
        _ = 128 * bit + (r * 2 ^ (7 - m) + (2 ^ (7 - m) - 1)) := by rw [hprod_m]
    have hlow_lt : r * 2 ^ (7 - m) + (2 ^ (7 - m) - 1) < 128 := by
      have hpos7 : 0 < 2 ^ (7 - m) := Nat.two_pow_pos (7 - m)
      have hle : r * 2 ^ (7 - m) + 2 ^ (7 - m) ≤ 2 ^ m * 2 ^ (7 - m) := by
        calc
          r * 2 ^ (7 - m) + 2 ^ (7 - m) = (r + 1) * 2 ^ (7 - m) := by rw [Nat.succ_mul]
          _ ≤ 2 ^ m * 2 ^ (7 - m) := Nat.mul_le_mul_right _ (by omega)
      rw [hprod_m] at hle
      omega
    have hq_div : s.q.toNat / 128 = bit := by
      rw [hq_decomp, Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hlow_lt]; omega
    have hq_mod : s.q.toNat % 128 = r * 2 ^ (7 - m) + (2 ^ (7 - m) - 1) := by
      rw [hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
    have hp_lt : p < 256 := by
      have : p ≤ a.toNat := Nat.div_le_self _ _
      omega
    obtain ⟨hstep_r, hstep_q⟩ := divStep_zero_toNat s
    simp only [divLoop]
    apply ih _ hm
    · rw [hstep_r, hrem, show a.toNat / 2 ^ (m + 1) = p from rfl,
          Nat.mod_eq_of_lt hp_lt, hq_div, hdiv_m]
      omega
    · rw [hstep_q, hq_mod, hmod_m, hpow_sub]
      have hpos7 : 0 < 2 ^ (7 - m) := Nat.two_pow_pos (7 - m)
      have hr_mul : r * (2 * 2 ^ (7 - m)) = r * 2 ^ (7 - m) * 2 := by
        rw [Nat.mul_comm 2 (2 ^ (7 - m)), ← Nat.mul_assoc]
      rw [hr_mul]
      omega

private theorem divStep_pos_toNat (d : BitVec 8) (s : DivState)
    (hrem_lt : s.rem.toNat < d.toNat) :
    let nextRem := (s.rem.toNat * 2 + s.q.toNat / 128)
    (d.toNat ≤ nextRem →
      (divStep d s).rem.toNat = nextRem - d.toNat ∧
      (divStep d s).q.toNat = (s.q.toNat % 128) * 2 + 1) ∧
    (nextRem < d.toNat →
      (divStep d s).rem.toNat = nextRem ∧
      (divStep d s).q.toNat = (s.q.toNat % 128) * 2) := by
  intro nextRem
  have hd_lt : d.toNat < 256 := by simpa using d.isLt
  have hq_div_lt : s.q.toNat / 128 < 2 := by
    have hq_lt : s.q.toNat < 256 := by simpa using s.q.isLt
    omega
  have hrem_mod : s.rem.toNat % 256 = s.rem.toNat := Nat.mod_eq_of_lt (by omega)
  have hnr_eq : (s.rem.extractLsb' 0 8 ++ s.q.extractLsb' 7 1).toNat = nextRem := by
    rw [append_one_toNat, extractLsb_rem_toNat, extractLsb_q_hi_toNat, hrem_mod]
  have hd_eq : ((0#1 : BitVec 1) ++ d).toNat = d.toNat := append_zero_one_toNat d
  have hnr_lt : nextRem < 512 := by omega
  constructor
  · intro hge
    unfold divStep
    have hbool : BitVec.ule ((0#1 : BitVec 1) ++ d)
        (s.rem.extractLsb' 0 8 ++ s.q.extractLsb' 7 1) = true := by
      simp [BitVec.ule, hd_eq, hnr_eq, hge]
    simp only [hbool, ↓reduceIte]
    constructor
    · rw [BitVec.toNat_sub, hnr_eq, hd_eq]
      omega
    · rw [append_one_toNat, extractLsb_q_lo_toNat]
      simp
  · intro hlt
    unfold divStep
    have hbool : BitVec.ule ((0#1 : BitVec 1) ++ d)
        (s.rem.extractLsb' 0 8 ++ s.q.extractLsb' 7 1) = false := by
      simp [BitVec.ule, hd_eq, hnr_eq]
      omega
    simp only [hbool, Bool.false_eq_true, ↓reduceIte]
    constructor
    · exact hnr_eq
    · rw [append_one_toNat, extractLsb_q_lo_toNat]
      simp

private theorem divLoop_pos_inv (n : Nat) (a d : BitVec 8) (s : DivState)
    (hd : 0 < d.toNat) (hn : n ≤ 8)
    (hrem : s.rem.toNat = (a.toNat / 2 ^ n) % d.toNat)
    (hq : s.q.toNat = (a.toNat % 2 ^ n) * 2 ^ (8 - n) + (a.toNat / 2 ^ n) / d.toNat) :
    (divLoop n d s).rem.toNat = a.toNat % d.toNat ∧
    (divLoop n d s).q.toNat = a.toNat / d.toNat := by
  induction n generalizing s with
  | zero =>
    simp [divLoop, Nat.mod_one] at hrem hq ⊢
    exact ⟨hrem, hq⟩
  | succ m ih =>
    have hm : m ≤ 8 := by omega
    have hpow_m : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow_sub : 2 ^ (8 - m) = 2 * 2 ^ (7 - m) := by
      have : 8 - m = (7 - m) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hprod_m : 2 ^ m * 2 ^ (7 - m) = 128 := by
      have : m + (7 - m) = 7 := by omega
      rw [← Nat.pow_add, this]
    have hprod : 2 ^ (m + 1) * 2 ^ (7 - m) = 256 := by
      have : (m + 1) + (7 - m) = 8 := by omega
      rw [← Nat.pow_add, this]
    have ha_lt : a.toNat < 256 := by simpa using a.isLt
    let p := a.toNat / 2 ^ (m + 1)
    let t := a.toNat % 2 ^ (m + 1)
    let bit := t / 2 ^ m
    let r := t % 2 ^ m
    have ha_decomp : a.toNat = 2 ^ m * (2 * p + bit) + r := by
      have h1 : a.toNat = 2 ^ (m + 1) * p + t := by
        simpa [p, t] using (Nat.div_add_mod a.toNat (2 ^ (m + 1))).symm
      have h2 : t = 2 ^ m * bit + r := by
        simpa [bit, r] using (Nat.div_add_mod t (2 ^ m)).symm
      rw [h1, h2, hpow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ m) p]
      omega
    have hr_lt : r < 2 ^ m := Nat.mod_lt t hpow_m
    have ht_lt : t < 2 ^ (m + 1) := Nat.mod_lt a.toNat (Nat.two_pow_pos (m + 1))
    have hbit_lt : bit < 2 := by
      dsimp [bit]
      exact (Nat.div_lt_iff_lt_mul hpow_m).2 (by rw [hpow_succ] at ht_lt; omega)
    have hdiv_m : a.toNat / 2 ^ m = 2 * p + bit := by
      rw [ha_decomp, Nat.mul_add_div hpow_m, Nat.div_eq_of_lt hr_lt]; omega
    have hmod_m : a.toNat % 2 ^ m = r := by
      rw [ha_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hp_lt_pow : p < 2 ^ (7 - m) := by
      dsimp [p]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (m + 1))).2 (by rw [Nat.mul_comm, hprod]; exact ha_lt)
    have hp_div_lt : p / d.toNat < 2 ^ (7 - m) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp_lt_pow
    have h7m : 8 - (m + 1) = 7 - m := by omega
    have hq_decomp : s.q.toNat = 128 * bit + (r * 2 ^ (7 - m) + p / d.toNat) := by
      rw [hq, h7m]
      have h2 : t = 2 ^ m * bit + r := by
        simpa [bit, r] using (Nat.div_add_mod t (2 ^ m)).symm
      have h2' : a.toNat % 2 ^ (m + 1) = t := rfl
      have hp' : a.toNat / 2 ^ (m + 1) = p := rfl
      rw [h2', hp', h2]
      calc
        (2 ^ m * bit + r) * 2 ^ (7 - m) + p / d.toNat
            = (2 ^ m * 2 ^ (7 - m)) * bit + (r * 2 ^ (7 - m) + p / d.toNat) := by
              rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_assoc]
        _ = 128 * bit + (r * 2 ^ (7 - m) + p / d.toNat) := by rw [hprod_m]
    have hlow_lt : r * 2 ^ (7 - m) + p / d.toNat < 128 := by
      have hle : r * 2 ^ (7 - m) + 2 ^ (7 - m) ≤ 2 ^ m * 2 ^ (7 - m) := by
        calc
          r * 2 ^ (7 - m) + 2 ^ (7 - m) = (r + 1) * 2 ^ (7 - m) := by rw [Nat.succ_mul]
          _ ≤ 2 ^ m * 2 ^ (7 - m) := Nat.mul_le_mul_right _ (by omega)
      rw [hprod_m] at hle
      omega
    have hq_div : s.q.toNat / 128 = bit := by
      rw [hq_decomp, Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hlow_lt]; omega
    have hq_mod : s.q.toNat % 128 = r * 2 ^ (7 - m) + p / d.toNat := by
      rw [hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
    have hrem_lt_d : s.rem.toNat < d.toNat := by
      rw [hrem]; exact Nat.mod_lt _ hd
    have hnext_eq : s.rem.toNat * 2 + s.q.toNat / 128 = (p % d.toNat) * 2 + bit := by
      rw [hrem, hq_div]
    have hnext_decomp : 2 * p + bit = d.toNat * (2 * (p / d.toNat)) + ((p % d.toNat) * 2 + bit) := by
      have hdm : d.toNat * (p / d.toNat) + p % d.toNat = p := Nat.div_add_mod p d.toNat
      calc
        2 * p + bit = 2 * (d.toNat * (p / d.toNat) + p % d.toNat) + bit := by rw [hdm]
        _ = d.toNat * (2 * (p / d.toNat)) + ((p % d.toNat) * 2 + bit) := by
          rw [Nat.mul_add, Nat.mul_left_comm 2 d.toNat (p / d.toNat), Nat.mul_comm 2 (p % d.toNat)]
          omega
    obtain ⟨hge_branch, hlt_branch⟩ := divStep_pos_toNat d s hrem_lt_d
    simp only [divLoop]
    by_cases hcmp : d.toNat ≤ (p % d.toNat) * 2 + bit
    · have hcmp' : d.toNat ≤ s.rem.toNat * 2 + s.q.toNat / 128 := by rw [hnext_eq]; exact hcmp
      obtain ⟨hstep_r, hstep_q⟩ := hge_branch hcmp'
      have hnr_lt_2d : (p % d.toNat) * 2 + bit < 2 * d.toNat := by
        have := Nat.mod_lt p hd; omega
      have hnr_sub_lt : (p % d.toNat) * 2 + bit - d.toNat < d.toNat := by omega
      have hmod_step : (2 * p + bit) % d.toNat = (p % d.toNat) * 2 + bit - d.toNat := by
        have : 2 * p + bit = d.toNat * (2 * (p / d.toNat) + 1) + ((p % d.toNat) * 2 + bit - d.toNat) := by
          rw [hnext_decomp, Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hnr_sub_lt]
      have hdiv_step : (2 * p + bit) / d.toNat = 2 * (p / d.toNat) + 1 := by
        have : 2 * p + bit = d.toNat * (2 * (p / d.toNat) + 1) + ((p % d.toNat) * 2 + bit - d.toNat) := by
          rw [hnext_decomp, Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt hnr_sub_lt]
      apply ih _ hm
      · rw [hstep_r, hnext_eq, hdiv_m, hmod_step]
      · rw [hstep_q, hq_mod, hmod_m, hdiv_m, hdiv_step, hpow_sub]
        have hr_mul : r * (2 * 2 ^ (7 - m)) = r * 2 ^ (7 - m) * 2 := by
          rw [Nat.mul_comm 2 (2 ^ (7 - m)), ← Nat.mul_assoc]
        rw [hr_mul]
        omega
    · have hcmp' : s.rem.toNat * 2 + s.q.toNat / 128 < d.toNat := by rw [hnext_eq]; omega
      obtain ⟨hstep_r, hstep_q⟩ := hlt_branch hcmp'
      have hnr_lt_d : (p % d.toNat) * 2 + bit < d.toNat := by omega
      have hmod_step : (2 * p + bit) % d.toNat = (p % d.toNat) * 2 + bit := by
        rw [hnext_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hnr_lt_d]
      have hdiv_step : (2 * p + bit) / d.toNat = 2 * (p / d.toNat) := by
        rw [hnext_decomp, Nat.mul_add_div hd, Nat.div_eq_of_lt hnr_lt_d]; omega
      apply ih _ hm
      · rw [hstep_r, hnext_eq, hdiv_m, hmod_step]
      · rw [hstep_q, hq_mod, hmod_m, hdiv_m, hdiv_step, hpow_sub]
        have hr_mul : r * (2 * 2 ^ (7 - m)) = r * 2 ^ (7 - m) * 2 := by
          rw [Nat.mul_comm 2 (2 ^ (7 - m)), ← Nat.mul_assoc]
        rw [hr_mul]
        omega

/-- Main edge theorem: Speculated `IR1` restoring-division equals golden `REF`. -/
theorem ir1_eq_ref :
    ∀ inp : TheoremV.Ref.RestoringDiv.Input,
      TheoremV.Proofs.RestoringDiv.IR1.eval inp = TheoremV.Ref.RestoringDiv.eval inp := by
  intro inp
  unfold TheoremV.Proofs.RestoringDiv.IR1.eval TheoremV.Ref.RestoringDiv.eval
  by_cases hd0 : inp.divisor.toNat = 0
  · have hd_bv : inp.divisor = 0#8 := BitVec.eq_of_toNat_eq (by simpa using hd0)
    have hinv := divLoop_zero_inv 8 inp.dividend { rem := 0#9, q := inp.dividend } (by omega)
      (by simp [Nat.div_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256)])
      (by simp [Nat.mod_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256)])
    rw [hd_bv]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, BEq.rfl, ↓reduceIte]
    cases hfinal : divLoop 8 0#8 { rem := 0#9, q := inp.dividend }
    have ⟨hrem, hq⟩ := hfinal ▸ hinv
    congr 1
    · exact BitVec.eq_of_toNat_eq (by simpa using hq)
    · exact BitVec.eq_of_toNat_eq (by
        rw [extractLsb_rem_toNat, hrem]
        simp [Nat.mod_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256)])
  · have hd_pos : 0 < inp.divisor.toNat := Nat.pos_of_ne_zero hd0
    have hinv := divLoop_pos_inv 8 inp.dividend inp.divisor { rem := 0#9, q := inp.dividend } hd_pos
      (by omega)
      (by simp [Nat.div_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256)])
      (by simp [Nat.mod_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256),
                Nat.div_eq_of_lt (by simpa using inp.dividend.isLt : inp.dividend.toNat < 256)])
    have hbeq : (inp.divisor.toNat == 0) = false := beq_false_of_ne hd0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases hfinal : divLoop 8 inp.divisor { rem := 0#9, q := inp.dividend }
    have ⟨hrem, hq⟩ := hfinal ▸ hinv
    congr 1
    · exact BitVec.eq_of_toNat_eq (by
        rw [hq]
        have hq_lt : inp.dividend.toNat / inp.divisor.toNat < 256 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by simpa using inp.dividend.isLt)
        simp [Nat.mod_eq_of_lt hq_lt])
    · exact BitVec.eq_of_toNat_eq (by
        rw [extractLsb_rem_toNat, hrem]
        have hr_lt : inp.dividend.toNat % inp.divisor.toNat < 256 :=
          Nat.lt_trans (Nat.mod_lt _ hd_pos) (by simpa using inp.divisor.isLt)
        simp [Nat.mod_eq_of_lt hr_lt])

end TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.RestoringDiv.Edge_IR1_to_REF.ir1_eq_ref
