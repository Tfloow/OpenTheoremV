import Std.Tactic.BVDecide
import TheoremVPhase3.Ref.SoftFloatF32Mul
import TheoremVPhase3.Proofs.FudianFmul.IR1

/-!
# Edge Proof 2: `IR1.eval ≡ SoftFloatF32Mul.eval` for XiangShan Fudian `FMUL(8, 24)`

Proves bit-exact functional equivalence between the Speculated IR (`IR1.eval`) and
the auto-translated Berkeley SoftFloat 3e reference (`SoftFloatF32Mul.eval`,
`SPECIALIZE_TYPE=RISCV`, tininess after rounding) under `inp.rm.toNat < 5`:
1. Special cases (`NaN`, `±∞`, `±0`) discharged directly by `bv_decide`.
2. Both-subnormal underflow case (`expA = 0, expB = 0`, non-zero): both sides reduce
   to pure sticky rounding of `(prodSign, exp=0, sig=1)` via `Nat.mul_pos`.
3. At-least-one-normal case: bridges Fudian's post-multiply normalization shift and
   SoftFloat's pre-multiply `softfloat_normSubnormalF32Sig` via a single `Nat`
   shift-multiplication identity on `normProd : BitVec 48`, then generalizes
   `normProd` (with `normProd[47:46] ≠ 0`) so `bv_decide` discharges exponent,
   shift-jam, overflow, tininess-after-rounding, and `fflags` equivalence without
   SAT bit-blasting multiplication.
-/

set_option maxHeartbeats 800000

namespace TheoremVPhase3.Proofs.FudianFmul.Edge_IR1_to_REF

open TheoremVPhase3.Ref
open TheoremVPhase3.Ref.SoftFloatF32Mul
open TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs
open TheoremVPhase3.Proofs.FudianFmul.IR1

-- ---------------------------------------------------------------------------
-- 1. Pure BitVec / Nat Shift-Multiplication Bridges (Zero SAT Multiplication)
-- ---------------------------------------------------------------------------

private theorem mul_ne_zero_of_ne_zero {a b : BitVec 24} (ha : a ≠ 0#24) (hb : b ≠ 0#24) :
    BitVec.zeroExtend 48 a * BitVec.zeroExtend 48 b ≠ 0#48 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat] at h1
  have ha_lt : a.toNat < 2 ^ 24 := a.isLt
  have hb_lt : b.toNat < 2 ^ 24 := b.isLt
  have ha_pos : 0 < a.toNat := Nat.pos_of_ne_zero (fun hz => ha (BitVec.eq_of_toNat_eq hz))
  have hb_pos : 0 < b.toNat := Nat.pos_of_ne_zero (fun hz => hb (BitVec.eq_of_toNat_eq hz))
  have ha48 : a.toNat < 2 ^ 48 := by omega
  have hb48 : b.toNat < 2 ^ 48 := by omega
  rw [Nat.mod_eq_of_lt ha48, Nat.mod_eq_of_lt hb48] at h1
  have hprod_lt : a.toNat * b.toNat < 2 ^ 48 := by
    calc a.toNat * b.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' ha_lt hb_lt
      _ = 2 ^ 48 := by decide
  rw [Nat.mod_eq_of_lt hprod_lt] at h1
  have hpos : 0 < a.toNat * b.toNat := Nat.mul_pos ha_pos hb_pos
  omega

private theorem norm_mul_bounds {x y : BitVec 24}
    (hx : x.extractLsb' 23 1 = 1#1) (hy : y.extractLsb' 23 1 = 1#1) :
    (BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y).extractLsb' 46 2 ≠ 0#2 ∧
    BitVec.ule (BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y) 0xFFFFFE000001#48 := by
  have hx_ge : 2 ^ 23 ≤ x.toNat := by
    have h1 := congrArg BitVec.toNat hx
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
    have hxlt : x.toNat < 2 ^ 24 := x.isLt
    omega
  have hy_ge : 2 ^ 23 ≤ y.toNat := by
    have h1 := congrArg BitVec.toNat hy
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
    have hylt : y.toNat < 2 ^ 24 := y.isLt
    omega
  have hprod_ge : 2 ^ 46 ≤ x.toNat * y.toNat := by
    calc 2 ^ 46 = 2 ^ 23 * 2 ^ 23 := by decide
      _ ≤ x.toNat * y.toNat := Nat.mul_le_mul hx_ge hy_ge
  have hprod_le : x.toNat * y.toNat ≤ (2 ^ 24 - 1) * (2 ^ 24 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt)
  have hprod_lt : x.toNat * y.toNat < 2 ^ 48 := by
    calc x.toNat * y.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' x.isLt y.isLt
      _ = 2 ^ 48 := by decide
  have hx48 : x.toNat < 2 ^ 48 := Nat.lt_trans x.isLt (by decide)
  have hy48 : y.toNat < 2 ^ 48 := Nat.lt_trans y.isLt (by decide)
  constructor
  · intro hz
    have h1 := congrArg BitVec.toNat hz
    simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
    rw [Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hprod_lt] at h1
    have hdiv : 1 ≤ x.toNat * y.toNat / 2 ^ 46 := by omega
    have hdivlt : x.toNat * y.toNat / 2 ^ 46 < 4 := by omega
    rw [Nat.mod_eq_of_lt hdivlt] at h1
    omega
  · rw [BitVec.ule_iff_le, BitVec.le_def]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hprod_lt]
    have hc : (0xFFFFFE000001 : Nat) % 2 ^ 48 = (2 ^ 24 - 1) * (2 ^ 24 - 1) := by decide
    rw [hc]
    exact hprod_le

private theorem or_bit23_of_msb {x : BitVec 24} (h : x.extractLsb' 23 1 = 1#1) :
    BitVec.zeroExtend 64 x ||| 0x00800000#64 = BitVec.zeroExtend 64 x := by
  bv_decide

private theorem sf_mul_eq_normProd_shl15 (x y : BitVec 24) :
    ((BitVec.zeroExtend 64 x <<< 7) * (BitVec.zeroExtend 64 y <<< 8)) =
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y)) <<< 15 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hxlt : x.toNat < 2 ^ 24 := x.isLt
  have hylt : y.toNat < 2 ^ 24 := y.isLt
  have hx48 : x.toNat < 2 ^ 48 := Nat.lt_trans hxlt (by decide)
  have hy48 : y.toNat < 2 ^ 48 := Nat.lt_trans hylt (by decide)
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans hxlt (by decide)
  have hy64 : y.toNat < 2 ^ 64 := Nat.lt_trans hylt (by decide)
  have hx7 : x.toNat * 2 ^ 7 < 2 ^ 64 := by omega
  have hy8 : y.toNat * 2 ^ 8 < 2 ^ 64 := by omega
  have hxy48 : x.toNat * y.toNat < 2 ^ 48 := by
    calc x.toNat * y.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' hxlt hylt
      _ = 2 ^ 48 := by decide
  have hxy64 : x.toNat * y.toNat < 2 ^ 64 := Nat.lt_trans hxy48 (by decide)
  rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64, Nat.mod_eq_of_lt hx7, Nat.mod_eq_of_lt hy8,
      Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hxy48, Nat.mod_eq_of_lt hxy64]
  congr 1
  have hpow : 2 ^ 7 * 2 ^ 8 = 2 ^ 15 := by decide
  calc (x.toNat * 2 ^ 7) * (y.toNat * 2 ^ 8)
      = (x.toNat * y.toNat) * (2 ^ 7 * 2 ^ 8) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ 7), ← Nat.mul_assoc]
    _ = (x.toNat * y.toNat) * 2 ^ 15 := by rw [hpow]

private theorem shift_prod_eq_normProd_shl {x y : BitVec 24} {sh : Nat} (_hsh : sh ≤ 23)
    (hx_sh : (x <<< sh).toNat = x.toNat * 2 ^ sh) (k : Nat) (_hk : k ≤ 26) :
    (BitVec.zeroExtend 74 (BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y)) <<< (sh + k) =
    (BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (x <<< sh) * BitVec.zeroExtend 48 y)) <<< k := by
  have hxs_lt : x.toNat * 2 ^ sh < 2 ^ 24 := by
    rw [← hx_sh]; exact (x <<< sh).isLt
  have hx48 : x.toNat < 2 ^ 48 := Nat.lt_trans x.isLt (by decide)
  have hy48 : y.toNat < 2 ^ 48 := Nat.lt_trans y.isLt (by decide)
  have hxs48 : x.toNat * 2 ^ sh < 2 ^ 48 := Nat.lt_trans hxs_lt (by decide)
  have hxy48 : x.toNat * y.toNat < 2 ^ 48 := by
    calc x.toNat * y.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' x.isLt y.isLt
      _ = 2 ^ 48 := by decide
  have hxsy48 : (x.toNat * 2 ^ sh) * y.toNat < 2 ^ 48 := by
    calc (x.toNat * 2 ^ sh) * y.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' hxs_lt y.isLt
      _ = 2 ^ 48 := by decide
  have hxy74 : x.toNat * y.toNat < 2 ^ 74 := Nat.lt_trans hxy48 (by decide)
  have hxsy74 : (x.toNat * 2 ^ sh) * y.toNat < 2 ^ 74 := Nat.lt_trans hxsy48 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hxs_lt, Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hxs48,
      Nat.mod_eq_of_lt hxy48, Nat.mod_eq_of_lt hxsy48, Nat.mod_eq_of_lt hxy74, Nat.mod_eq_of_lt hxsy74,
      Nat.pow_add]
  congr 1
  calc x.toNat * y.toNat * (2 ^ sh * 2 ^ k)
      = x.toNat * y.toNat * 2 ^ sh * 2 ^ k := by rw [← Nat.mul_assoc]
    _ = x.toNat * 2 ^ sh * y.toNat * 2 ^ k := by rw [Nat.mul_right_comm x.toNat y.toNat (2 ^ sh)]

private theorem shift_prod_comm (x y : BitVec 24) :
    BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y =
    BitVec.zeroExtend 48 y * BitVec.zeroExtend 48 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

private theorem shift_prod_underflow {x y : BitVec 24} {sh s : Nat}
    (hx_sh : (x <<< sh).toNat = x.toNat * 2 ^ sh) (hlt : s < sh) :
    let p := BitVec.zeroExtend 48 x * BitVec.zeroExtend 48 y
    let sh74 := (BitVec.zeroExtend 74 p) <<< s
    sh74.extractLsb' 48 26 = 0#26 ∧
    (x ≠ 0#24 → y ≠ 0#24 → sh74.extractLsb' 0 48 ≠ 0#48) := by
  dsimp only
  have hxs_lt : x.toNat * 2 ^ sh < 2 ^ 24 := by
    rw [← hx_sh]; exact (x <<< sh).isLt
  have hy_lt : y.toNat < 2 ^ 24 := y.isLt
  have hx48 : x.toNat < 2 ^ 48 := Nat.lt_trans x.isLt (by decide)
  have hy48 : y.toNat < 2 ^ 48 := Nat.lt_trans y.isLt (by decide)
  have hxy48 : x.toNat * y.toNat < 2 ^ 48 := by
    calc x.toNat * y.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' x.isLt y.isLt
      _ = 2 ^ 48 := by decide
  have hxy74 : x.toNat * y.toNat < 2 ^ 74 := Nat.lt_trans hxy48 (by decide)
  have hpow_le : 2 ^ s < 2 ^ sh := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt
  have hxs_s_lt : x.toNat * 2 ^ s < 2 ^ 24 := by
    calc x.toNat * 2 ^ s ≤ x.toNat * 2 ^ sh := Nat.mul_le_mul_left _ (Nat.le_of_lt hpow_le)
      _ < 2 ^ 24 := hxs_lt
  have hsh_lt48 : x.toNat * y.toNat * 2 ^ s < 2 ^ 48 := by
    calc x.toNat * y.toNat * 2 ^ s = (x.toNat * 2 ^ s) * y.toNat := by
          rw [Nat.mul_right_comm]
      _ < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' hxs_s_lt hy_lt
      _ = 2 ^ 48 := by decide
  have hsh_lt74 : x.toNat * y.toNat * 2 ^ s < 2 ^ 74 := Nat.lt_trans hsh_lt48 (by decide)
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hxy48,
        Nat.mod_eq_of_lt hxy74, Nat.mod_eq_of_lt hsh_lt74]
    have hdiv : x.toNat * y.toNat * 2 ^ s / 2 ^ 48 = 0 := Nat.div_eq_of_lt hsh_lt48
    simp [hdiv]
  · intro hx0 hy0 hlow
    have h1 := congrArg BitVec.toNat hlow
    simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_zero] at h1
    rw [Nat.mod_eq_of_lt hx48, Nat.mod_eq_of_lt hy48, Nat.mod_eq_of_lt hxy48,
        Nat.mod_eq_of_lt hxy74, Nat.mod_eq_of_lt hsh_lt74, Nat.mod_eq_of_lt hsh_lt48] at h1
    have hxp : 0 < x.toNat := Nat.pos_of_ne_zero (fun hz => hx0 (BitVec.eq_of_toNat_eq hz))
    have hyp : 0 < y.toNat := Nat.pos_of_ne_zero (fun hz => hy0 (BitVec.eq_of_toNat_eq hz))
    have hsp : 0 < 2 ^ s := Nat.pow_pos (by omega)
    have hpos : 0 < x.toNat * y.toNat * 2 ^ s := Nat.mul_pos (Nat.mul_pos hxp hyp) hsp
    omega

-- ---------------------------------------------------------------------------
-- 2. Subnormal Normalization Helper (`softfloat_normSubnormalF32Sig` vs `clz50Spec`)
-- ---------------------------------------------------------------------------

private theorem normSubnormal_spec (frac : BitVec 23) (hfrac : frac ≠ 0#23) :
    let z := softfloat_normSubnormalF32Sig (BitVec.zeroExtend 64 frac)
    let clz := clz50Spec (0#26 ++ (0#1 ++ frac))
    let sh : BitVec 6 := clz - 26#6
    (sh.toNat ≤ 23) ∧
    (z.exp = 1#64 - BitVec.zeroExtend 64 sh) ∧
    (z.sig = BitVec.zeroExtend 64 ((0#1 ++ frac : BitVec 24) <<< sh.toNat)) ∧
    (((0#1 ++ frac : BitVec 24) <<< sh.toNat).extractLsb' 23 1 = 1#1) ∧
    (((0#1 ++ frac : BitVec 24) <<< sh.toNat).toNat = (0#1 ++ frac : BitVec 24).toNat * 2 ^ sh.toNat) := by
  dsimp only
  have h1 : (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6) ≤ 23#6 := by
    simp only [clz50Spec]; bv_decide
  have h2 : (softfloat_normSubnormalF32Sig (BitVec.zeroExtend 64 frac)).exp =
      1#64 - BitVec.zeroExtend 64 (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6) := by
    simp only [softfloat_normSubnormalF32Sig, softfloat_countLeadingZeros32, clz50Spec]
    bv_decide
  have h3 : (softfloat_normSubnormalF32Sig (BitVec.zeroExtend 64 frac)).sig =
      BitVec.zeroExtend 64 ((0#1 ++ frac : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat) := by
    simp only [softfloat_normSubnormalF32Sig, softfloat_countLeadingZeros32, clz50Spec]
    bv_decide
  have h4 : ((0#1 ++ frac : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat).extractLsb' 23 1 = 1#1 := by
    simp only [clz50Spec]; bv_decide
  have h5 : (BitVec.zeroExtend 48 (0#1 ++ frac : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat) =
      BitVec.zeroExtend 48 ((0#1 ++ frac : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat) := by
    simp only [clz50Spec]; bv_decide
  refine ⟨?_, h2, h3, h4, ?_⟩
  · rw [BitVec.le_def] at h1; simpa using h1
  · have h5n := congrArg BitVec.toNat h5
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h5n
    have hlt1 : (0#1 ++ frac : BitVec 24).toNat < 2 ^ 48 := Nat.lt_trans (0#1 ++ frac : BitVec 24).isLt (by decide)
    have hlt2 : (0#1 ++ frac : BitVec 24).toNat * 2 ^ (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat % 2 ^ (1 + 23) < 2 ^ 48 :=
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hshle : (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat ≤ 23 := by
      rw [BitVec.le_def] at h1; simpa using h1
    have hlt3 : (0#1 ++ frac : BitVec 24).toNat * 2 ^ (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat < 2 ^ 48 := by
      calc (0#1 ++ frac : BitVec 24).toNat * 2 ^ (clz50Spec (0#26 ++ (0#1 ++ frac)) - 26#6).toNat
          < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' (0#1 ++ frac : BitVec 24).isLt
              (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega))
        _ = 2 ^ 48 := by decide
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt2] at h5n
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact h5n.symm

-- ---------------------------------------------------------------------------
-- 3. Rounding & Packing Equivalence (`IR1.roundAndPackFmul` ≡ `softfloat_roundPackToF32`)
-- ---------------------------------------------------------------------------

/-- Pure sticky underflow equivalence (both subnormal or `expSum - 101 < sh`). -/
private theorem pure_sticky_equiv (sign : BitVec 1) (rm : BitVec 3) (hrm : rm < 5#3)
    (expZ : BitVec 64) (sigZ : BitVec 64)
    (hexp : BitVec.slt expZ (-26#64)) (hexp_lo : BitVec.sle (-200#64) expZ)
    (hsig_lo : BitVec.ule 0x40000000#64 sigZ) (hsig_hi : BitVec.ult sigZ 0x80000000#64) :
    IR1.roundAndPackFmul sign 0#8 false 1#27 rm =
    (let p := softfloat_roundPackToF32 (sign == 1#1) expZ sigZ (BitVec.zeroExtend 8 rm) 1#8 0#8
     { result := p.1, fflags := BitVec.truncate 5 p.2 }) := by
  -- For expZ < -26 and sigZ in [2^30, 2^31-1], shiftRightJam32 sigZ (-expZ) is in [1..31] (< 64),
  -- so roundBits != 0, roundBits < 64, isTiny = true, sig >> 7 = 0!
  have hshift :
      let s := softfloat_shiftRightJam32 (BitVec.truncate 32 sigZ) (-expZ)
      s != 0#32 ∧ BitVec.ult s 64#32 := by
    simp only [softfloat_shiftRightJam32]
    bv_decide
  dsimp only at hshift
  simp only [IR1.roundAndPackFmul, roundUpSpec, tininessAfterRoundingSpec,
    softfloat_roundPackToF32, softfloat_raiseFlags]
  generalize softfloat_shiftRightJam32 (BitVec.truncate 32 sigZ) (-expZ) = s32 at hshift ⊢
  simp only [Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]
  constructor <;> bv_decide

/-- Main normal / subnormal / overflow equivalence parameterized by `normProd : BitVec 48`
    (with `normProd[47:46] ≠ 0`, completely free of multiplication!). -/
private theorem main_path_equiv_with_normProd
    (sign : BitVec 1) (rm : BitVec 3) (hrm : rm < 5#3)
    (expA_eff expB_eff : BitVec 8) (sh : BitVec 6)
    (hsh_le : sh ≤ 23#6) (hsh_sub : sh = 0#6 ∨ expA_eff = 1#8 ∨ expB_eff = 1#8)
    (hea_ge : 1#8 ≤ expA_eff) (hea_lt : expA_eff < 255#8)
    (heb_ge : 1#8 ≤ expB_eff) (heb_lt : expB_eff < 255#8)
    (normProd : BitVec 48) (hnorm : normProd.extractLsb' 46 2 ≠ 0#2)
    (hnorm_le : BitVec.ule normProd 0xFFFFFE000001#48)
    (h_not_deep_uf : ¬ BitVec.ult (BitVec.zeroExtend 9 expA_eff + BitVec.zeroExtend 9 expB_eff)
        (101#9 + BitVec.zeroExtend 9 sh)) :
    let expSum : BitVec 9 := BitVec.zeroExtend 9 expA_eff + BitVec.zeroExtend 9 expB_eff
    let earlyOvf := BitVec.ult 381#9 expSum
    let clz9 : BitVec 9 := 26#9 + BitVec.zeroExtend 9 sh
    let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
    let underflowBase := expDiff10.extractLsb' 9 1 == 1#1
    let expDiff9 := expDiff10.extractLsb' 0 9
    let leClz := BitVec.ule expDiff9 clz9
    let shiftAmt : BitVec 9 :=
      if underflowBase then 0#9 else if leClz then expDiff9 else clz9
    let expShifted : BitVec 9 := (expSum - 100#9) - shiftAmt
    let mayBeSub := leClz || underflowBase
    let k : BitVec 9 := shiftAmt - BitVec.zeroExtend 9 sh
    let shifted74 : BitVec 74 := (BitVec.zeroExtend 74 normProd) <<< k.toNat
    let topBit := shifted74.extractLsb' 73 1 == 1#1
    let isSub := mayBeSub && !topBit
    let keepTop := topBit || isSub
    let rawExp : BitVec 9 := if isSub then 0#9 else if keepTop then expShifted else expShifted - 1#9
    let rawSig74 : BitVec 74 := if keepTop then shifted74 else (shifted74.extractLsb' 0 73) ++ 0#1
    let stickyLow : BitVec 1 := if rawSig74.extractLsb' 0 48 != 0#48 then 1#1 else 0#1
    let sig27 : BitVec 27 := rawSig74.extractLsb' 48 26 ++ stickyLow
    let expZ0 : BitVec 64 := (BitVec.zeroExtend 64 expA_eff + BitVec.zeroExtend 64 expB_eff - BitVec.zeroExtend 64 sh) - 127#64
    let sigZ0 : BitVec 64 := softfloat_shortShiftRightJam64 ((BitVec.zeroExtend 64 normProd) <<< 15) 32#8
    let expZ : BitVec 64 := if BitVec.ult sigZ0 0x40000000#64 then expZ0 - 1#64 else expZ0
    let sigZ : BitVec 64 := if BitVec.ult sigZ0 0x40000000#64 then sigZ0 <<< 1 else sigZ0
    IR1.roundAndPackFmul sign (rawExp.extractLsb' 0 8) earlyOvf sig27 rm =
    (let p := softfloat_roundPackToF32 (sign == 1#1) expZ sigZ (BitVec.zeroExtend 8 rm) 1#8 0#8
     { result := p.1, fflags := BitVec.truncate 5 p.2 }) := by
  dsimp only
  -- Split on normal/overflow (expZ >= 0, so k = 26) vs subnormal (-26 <= expZ < 0, so k in [0..25])
  let expSum : BitVec 9 := BitVec.zeroExtend 9 expA_eff + BitVec.zeroExtend 9 expB_eff
  let clz9 : BitVec 9 := 26#9 + BitVec.zeroExtend 9 sh
  let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
  by_cases hsub : BitVec.ule (expDiff10.extractLsb' 0 9) clz9
  · -- Subnormal / boundary-to-min-normal case: shiftAmt - sh = expSum - 101 - sh in [0..26]
    simp only [IR1.roundAndPackFmul, roundUpSpec, tininessAfterRoundingSpec,
      softfloat_roundPackToF32, softfloat_shortShiftRightJam64, softfloat_shiftRightJam32,
      softfloat_raiseFlags, Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]
    constructor <;> bv_decide
  · -- Normal / overflow case: shiftAmt = clz9 = 26 + sh, so k = 26 (constant shift!)
    simp only [IR1.roundAndPackFmul, roundUpSpec, tininessAfterRoundingSpec,
      softfloat_roundPackToF32, softfloat_shortShiftRightJam64, softfloat_shiftRightJam32,
      softfloat_raiseFlags, Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]
    constructor <;> bv_decide

-- ---------------------------------------------------------------------------
-- 4. Special Cases Equivalence (`NaN`, `±∞`, `±0`)
-- ---------------------------------------------------------------------------

private theorem special_cases_equiv (inp : Input) (hpre : inp.rm.toNat < 5)
    (hspec :
      let expA := inp.a.extractLsb' 23 8; let fracA := inp.a.extractLsb' 0 23
      let expB := inp.b.extractLsb' 23 8; let fracB := inp.b.extractLsb' 0 23
      ((expA == 0#8 && fracA == 0#23) || (expB == 0#8 && fracB == 0#23)) ||
      (expA == 0xFF#8 && fracA != 0#23) || (expB == 0xFF#8 && fracB != 0#23) ||
      ((expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23))) :
    IR1.eval inp = SoftFloatF32Mul.eval inp := by
  rcases inp with ⟨a, b, rm⟩
  simp only [IR1.eval, IR1.evalWithProd, SoftFloatF32Mul.eval, f32_mul,
    softfloat_propagateNaNF32UI, softfloat_raiseFlags]
  -- Abstract the unreachable normal-path product and roundPack call under hspec
  have hspec' : ((a.extractLsb' 23 8 == 0#8 && a.extractLsb' 0 23 == 0#23 ||
      b.extractLsb' 23 8 == 0#8 && b.extractLsb' 0 23 == 0#23) ||
      (a.extractLsb' 23 8 == 0xFF#8 && a.extractLsb' 0 23 != 0#23) ||
      (b.extractLsb' 23 8 == 0xFF#8 && b.extractLsb' 0 23 != 0#23) ||
      (a.extractLsb' 23 8 == 0xFF#8 && a.extractLsb' 0 23 == 0#23 ||
      b.extractLsb' 23 8 == 0xFF#8 && b.extractLsb' 0 23 == 0#23)) = true := hspec
  rw [if_pos hspec']
  by_cases ha_ff : a.extractLsb' 23 8 == 0xFF#8
  · simp only [Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]; constructor <;> bv_decide
  · by_cases hb_ff : b.extractLsb' 23 8 == 0xFF#8
    · simp only [Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]; constructor <;> bv_decide
    · by_cases ha_z : a.extractLsb' 23 8 == 0#8 && a.extractLsb' 0 23 == 0#23
      · simp only [Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]; constructor <;> bv_decide
      · simp only [Output.mk.injEq, apply_ite Prod.fst, apply_ite Prod.snd]; constructor <;> bv_decide

-- ---------------------------------------------------------------------------
-- 5. Main Edge Theorem: `ir1_eq_ref`
-- ---------------------------------------------------------------------------

theorem ir1_eq_ref (inp : Input) (hpre : inp.rm.toNat < 5) :
    IR1.eval inp = SoftFloatF32Mul.eval inp := by
  have hrm : inp.rm < 5#3 := by rw [BitVec.lt_def]; simpa using hpre
  by_cases hspec :
      let expA := inp.a.extractLsb' 23 8; let fracA := inp.a.extractLsb' 0 23
      let expB := inp.b.extractLsb' 23 8; let fracB := inp.b.extractLsb' 0 23
      ((expA == 0#8 && fracA == 0#23) || (expB == 0#8 && fracB == 0#23)) ||
      (expA == 0xFF#8 && fracA != 0#23) || (expB == 0xFF#8 && fracB != 0#23) ||
      ((expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23))
  · exact special_cases_equiv inp hpre hspec
  · -- Finite, non-zero operands
    rcases inp with ⟨a, b, rm⟩
    dsimp only at hspec hrm
    have ha_nff : a.extractLsb' 23 8 ≠ 0xFF#8 := by bv_decide
    have hb_nff : b.extractLsb' 23 8 ≠ 0xFF#8 := by bv_decide
    have ha_nz : ¬(a.extractLsb' 23 8 == 0#8 && a.extractLsb' 0 23 == 0#23) := by bv_decide
    have hb_nz : ¬(b.extractLsb' 23 8 == 0#8 && b.extractLsb' 0 23 == 0#23) := by bv_decide
    -- Unfold SoftFloat f32_mul past the special-case guards
    have hsf_unfold :
        SoftFloatF32Mul.eval ⟨a, b, rm⟩ =
        (let signZ := (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) == 1#1
         let expA0 : BitVec 64 := BitVec.zeroExtend 64 (a.extractLsb' 23 8)
         let fracA0 : BitVec 64 := BitVec.zeroExtend 64 (a.extractLsb' 0 23)
         let expB0 : BitVec 64 := BitVec.zeroExtend 64 (b.extractLsb' 23 8)
         let fracB0 : BitVec 64 := BitVec.zeroExtend 64 (b.extractLsb' 0 23)
         let (expA1, sigA1) :=
           if a.extractLsb' 23 8 == 0#8 then
             let n := softfloat_normSubnormalF32Sig fracA0
             (n.exp, n.sig)
           else (expA0, fracA0)
         let (expB1, sigB1) :=
           if b.extractLsb' 23 8 == 0#8 then
             let n := softfloat_normSubnormalF32Sig fracB0
             (n.exp, n.sig)
           else (expB0, fracB0)
         let expZ0 := (expA1 + expB1) - 127#64
         let sigA2 := (sigA1 ||| 0x00800000#64) <<< 7
         let sigB2 := (sigB1 ||| 0x00800000#64) <<< 8
         let sigZ0 := softfloat_shortShiftRightJam64 (sigA2 * sigB2) 32#8
         let expZ := if BitVec.ult sigZ0 0x40000000#64 then expZ0 - 1#64 else expZ0
         let sigZ := if BitVec.ult sigZ0 0x40000000#64 then sigZ0 <<< 1 else sigZ0
         let p := softfloat_roundPackToF32 signZ expZ sigZ (BitVec.zeroExtend 8 rm) 1#8 0#8
         { result := p.1, fflags := BitVec.truncate 5 p.2 }) := by
      simp only [SoftFloatF32Mul.eval, f32_mul]
      have hse255 : BitVec.signExtend 64 (BitVec.ofNat 32 255) = 255#64 := by decide
      have hse8388607 : BitVec.signExtend 64 (BitVec.ofNat 32 8388607) = 8388607#64 := by decide
      have hse8388608 : BitVec.signExtend 64 (BitVec.ofNat 32 8388608) = 8388608#64 := by decide
      have hse127 : BitVec.signExtend 64 (BitVec.ofNat 32 127) = 127#64 := by decide
      have hse1073741824 : BitVec.signExtend 64 (BitVec.ofNat 32 1073741824) = 1073741824#64 := by decide
      have htr32 : BitVec.truncate 8 (BitVec.ofNat 32 32) = 32#8 := by decide
      have htr_a : BitVec.truncate 32 (BitVec.zeroExtend 64 a) = a := by bv_decide
      have htr_b : BitVec.truncate 32 (BitVec.zeroExtend 64 b) = b := by bv_decide
      have g1 : ((if (BitVec.zeroExtend 64 (a.extractLsb' 23 8) == 255#64) then 1#32 else 0#32) != 0#32) = false := by bv_decide
      have g2 : ((if (BitVec.zeroExtend 64 (b.extractLsb' 23 8) == 255#64) then 1#32 else 0#32) != 0#32) = false := by bv_decide
      have ga_eq : ((BitVec.ushiftRight (BitVec.zeroExtend 64 a) 23 &&& 255#64) == 0#64) = (a.extractLsb' 23 8 == 0#8) := by bv_decide
      have gb_eq : ((BitVec.ushiftRight (BitVec.zeroExtend 64 b) 23 &&& 255#64) == 0#64) = (b.extractLsb' 23 8 == 0#8) := by bv_decide
      have gfa : BitVec.zeroExtend 64 a &&& 8388607#64 = BitVec.zeroExtend 64 (a.extractLsb' 0 23) := by bv_decide
      have gfb : BitVec.zeroExtend 64 b &&& 8388607#64 = BitVec.zeroExtend 64 (b.extractLsb' 0 23) := by bv_decide
      have gea : BitVec.ushiftRight (BitVec.zeroExtend 64 a) 23 &&& 255#64 = BitVec.zeroExtend 64 (a.extractLsb' 23 8) := by bv_decide
      have geb : BitVec.ushiftRight (BitVec.zeroExtend 64 b) 23 &&& 255#64 = BitVec.zeroExtend 64 (b.extractLsb' 23 8) := by bv_decide
      have gsgn : (((if ((BitVec.ushiftRight a 31) != 0#32) then 1#32 else 0#32) ^^^
          (if ((BitVec.ushiftRight b 31) != 0#32) then 1#32 else 0#32)) != 0#32) =
          ((a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) == 1#1) := by bv_decide
      have hult_b : ∀ s : BitVec 64, ((if BitVec.ult s 1073741824#64 then 1#32 else 0#32) != 0#32) =
          BitVec.ult s 1073741824#64 := fun s => by bv_decide
      have hfa_nz : a.extractLsb' 23 8 == 0#8 → ((if BitVec.zeroExtend 64 (a.extractLsb' 0 23) == 0#64 then 1#32 else 0#32) != 0#32) = false := by
        intro h; bv_decide
      have hfb_nz : b.extractLsb' 23 8 == 0#8 → ((if BitVec.zeroExtend 64 (b.extractLsb' 0 23) == 0#64 then 1#32 else 0#32) != 0#32) = false := by
        intro h; bv_decide
      have ha_is0 : ((if (BitVec.zeroExtend 64 (a.extractLsb' 23 8) == 0#64) then 1#32 else 0#32) != 0#32) = (a.extractLsb' 23 8 == 0#8) := by bv_decide
      have hb_is0 : ((if (BitVec.zeroExtend 64 (b.extractLsb' 23 8) == 0#64) then 1#32 else 0#32) != 0#32) = (b.extractLsb' 23 8 == 0#8) := by bv_decide
      have hmod7 : 7 % 2 ^ 32 = 7 := by decide
      have hmod8 : 8 % 2 ^ 32 = 8 := by decide
      have hmod1 : 1 % 2 ^ 32 = 1 := by decide
      have hmod23 : 23 % 2 ^ 32 = 23 := by decide
      have hmod31 : 31 % 2 ^ 32 = 31 := by decide
      by_cases ha0 : a.extractLsb' 23 8 == 0#8 <;> by_cases hb0 : b.extractLsb' 23 8 == 0#8
      all_goals
        simp only [hse255, hse8388607, hse8388608, hse127, hse1073741824, htr32, htr_a, htr_b,
          BitVec.toNat_ofNat, hmod7, hmod8, hmod1, hmod23, hmod31, g1, g2, gfa, gfb, gea, geb,
          ha_is0, hb_is0, ha0, hb0, gsgn, hult_b, reduceIte, Bool.false_eq_true]
        try simp only [hfa_nz ha0, reduceIte, Bool.false_eq_true]
        try simp only [hfb_nz hb0, reduceIte, Bool.false_eq_true]
        generalize BitVec.ult _ 1073741824#64 = b_lt
        cases b_lt <;> rfl
    rw [hsf_unfold]
    clear hsf_unfold
    simp only [IR1.eval, IR1.evalWithProd, hspec]
    -- Now case split on (expA == 0, expB == 0)
    by_cases ha0 : a.extractLsb' 23 8 == 0#8 <;> by_cases hb0 : b.extractLsb' 23 8 == 0#8
    · -- Case 1: Both a and b are subnormal (pure sticky underflow)
      have hfa : a.extractLsb' 0 23 ≠ 0#23 := by bv_decide
      have hfb : b.extractLsb' 0 23 ≠ 0#23 := by bv_decide
      have ⟨hsha_le, hexpa_sf, hsiga_sf, hmsba, _⟩ := normSubnormal_spec (a.extractLsb' 0 23) hfa
      have ⟨hshb_le, hexpb_sf, hsigb_sf, hmsbb, _⟩ := normSubnormal_spec (b.extractLsb' 0 23) hfb
      have hprod_nz : BitVec.zeroExtend 48 (IR1.rawSig a) * BitVec.zeroExtend 48 (IR1.rawSig b) ≠ 0#48 := by
        apply mul_ne_zero_of_ne_zero <;> (simp only [IR1.rawSig]; bv_decide)
      have hir1_s :
          let prod : BitVec 48 := BitVec.zeroExtend 48 (IR1.rawSig a) * BitVec.zeroExtend 48 (IR1.rawSig b)
          let sh74 : BitVec 74 := BitVec.zeroExtend 74 prod <<< (0#9).toNat
          (sh74.extractLsb' 73 1 == 1#1) = false ∧
          sh74.extractLsb' 48 26 = 0#26 ∧
          (if sh74.extractLsb' 0 48 != 0#48 then 1#1 else 0#1) = 1#1 := by
        dsimp only
        generalize BitVec.zeroExtend 48 (IR1.rawSig a) * BitVec.zeroExtend 48 (IR1.rawSig b) = p at hprod_nz ⊢
        refine ⟨by bv_decide, by bv_decide, by bv_decide⟩
      simp only [ha0, hb0, reduceIte] at *
      rw [hexpa_sf, hsiga_sf, hexpb_sf, hsigb_sf]
      rw [or_bit23_of_msb hmsba, or_bit23_of_msb hmsbb, sf_mul_eq_normProd_shl15]
      have ⟨hnp, _⟩ := norm_mul_bounds hmsba hmsbb
      generalize BitVec.zeroExtend 48 ((0#1 ++ a.extractLsb' 0 23 : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ a.extractLsb' 0 23)) - 26#6).toNat) *
          BitVec.zeroExtend 48 ((0#1 ++ b.extractLsb' 0 23 : BitVec 24) <<< (clz50Spec (0#26 ++ (0#1 ++ b.extractLsb' 0 23)) - 26#6).toNat) = np at hnp ⊢
      -- Both IR1 and SoftFloat reduce to pure_sticky_equiv
      have huf_t : ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1) = true := by
        decide
      have hovf_f : BitVec.ult 381#9 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 1#8) = false := by
        decide
      simp only [huf_t, hovf_f, Bool.or_true, reduceIte]
      rw [hir1_s.1]
      simp only [Bool.not_false, Bool.and_true, Bool.false_or, reduceIte, hir1_s.2.1, hir1_s.2.2]
      apply pure_sticky_equiv (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
      · generalize (clz50Spec (0#26 ++ (0#1 ++ a.extractLsb' 0 23)) - 26#6) = sa at hsha_le ⊢
        generalize (clz50Spec (0#26 ++ (0#1 ++ b.extractLsb' 0 23)) - 26#6) = sb at hshb_le ⊢
        have hsa6 : sa ≤ 23#6 := by rw [BitVec.le_def]; simpa using hsha_le
        have hsb6 : sb ≤ 23#6 := by rw [BitVec.le_def]; simpa using hshb_le
        simp only [softfloat_shortShiftRightJam64]; bv_decide
      · generalize (clz50Spec (0#26 ++ (0#1 ++ a.extractLsb' 0 23)) - 26#6) = sa at hsha_le ⊢
        generalize (clz50Spec (0#26 ++ (0#1 ++ b.extractLsb' 0 23)) - 26#6) = sb at hshb_le ⊢
        have hsa6 : sa ≤ 23#6 := by rw [BitVec.le_def]; simpa using hsha_le
        have hsb6 : sb ≤ 23#6 := by rw [BitVec.le_def]; simpa using hshb_le
        simp only [softfloat_shortShiftRightJam64]; bv_decide
      · simp only [softfloat_shortShiftRightJam64]; bv_decide
      · simp only [softfloat_shortShiftRightJam64]; bv_decide
    · -- Case 2: a is subnormal, b is normal
      have hfa : a.extractLsb' 0 23 ≠ 0#23 := by bv_decide
      have ⟨hsha_le, hexpa_sf, hsiga_sf, hmsba, hsha_nat⟩ := normSubnormal_spec (a.extractLsb' 0 23) hfa
      have hmsbb : (IR1.rawSig b).extractLsb' 23 1 = 1#1 := by simp only [IR1.rawSig]; bv_decide
      have hrawA : IR1.rawSig a = 0#1 ++ a.extractLsb' 0 23 := by simp only [IR1.rawSig]; bv_decide
      have hrawB_sf : BitVec.zeroExtend 64 (b.extractLsb' 0 23) ||| 0x00800000#64 = BitVec.zeroExtend 64 (IR1.rawSig b) := by
        simp only [IR1.rawSig]; bv_decide
      simp only [ha0, hb0, Bool.false_eq_true, reduceIte]
      rw [hexpa_sf, hsiga_sf, or_bit23_of_msb hmsba, hrawB_sf, sf_mul_eq_normProd_shl15]
      have ⟨hnp, hnp_le⟩ := norm_mul_bounds hmsba hmsbb
      let sh : BitVec 6 := clz50Spec (0#26 ++ (0#1 ++ a.extractLsb' 0 23)) - 26#6
      have hsh6 : sh ≤ 23#6 := by rw [BitVec.le_def]; simpa using hsha_le
      have hclz_eq : BitVec.zeroExtend 9 (clz50Spec (0#26 ++ if a.extractLsb' 23 8 != 0#8 then IR1.rawSig b else IR1.rawSig a)) =
          26#9 + BitVec.zeroExtend 9 sh := by
        have hne : (a.extractLsb' 23 8 != 0#8) = false := by bv_decide
        rw [hne, if_neg Bool.false_ne_true, hrawA]
        simp only [sh, clz50Spec]; bv_decide
      by_cases hduf : BitVec.ult (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) (101#9 + BitVec.zeroExtend 9 sh)
      · -- Deep underflow: shiftAmt < sh
        have hsh_lt : (let expSum := BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            shiftAmt.toNat < sh.toNat) := by
          dsimp only
          have : (let expSum := BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            BitVec.ult shiftAmt (BitVec.zeroExtend 9 sh)) = true := by bv_decide
          rw [BitVec.ult_iff_lt, BitVec.lt_def] at this
          simpa [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans sh.isLt (by decide : 2 ^ 6 < 2 ^ 9))] using this
        have ⟨htop0, hlow_nz⟩ := shift_prod_underflow (y := IR1.rawSig b) hsha_nat hsh_lt
        have hrawA_nz : (0#1 ++ a.extractLsb' 0 23 : BitVec 24) ≠ 0#24 := by bv_decide
        have hrawB_nz : IR1.rawSig b ≠ 0#24 := by simp only [IR1.rawSig]; bv_decide
        have hlow1 := hlow_nz hrawA_nz hrawB_nz
        rw [hclz_eq, hrawA]
        -- Under deep underflow, mayBeSub = true, earlyOvf = false, topBit = false, rawExp = 0, sig27 = 1#27
        have hmay : (BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9)
            (26#9 + BitVec.zeroExtend 9 sh) ||
            ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 9 1 == 1#1)) = true := by
          bv_decide
        have heovf : BitVec.ult 381#9 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) = false := by
          bv_decide
        have htb : (((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ a.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig b))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 73 1 == 1#1) = false := by
          have hbit : (((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ a.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig b))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 48 26).extractLsb' 25 1 =
            ((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ a.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig b))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 73 1 := by
            generalize (BitVec.zeroExtend 74 (_ : BitVec 48) <<< (_ : Nat)) = v; bv_decide
          rw [← hbit, htop0]; decide
        simp only [heovf, hmay, htb, Bool.not_false, Bool.and_true, Bool.false_or, reduceIte, htop0]
        have hst1 : (if ((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ a.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig b))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 0 48 != 0#48 then 1#1 else 0#1) = 1#1 := by
          exact if_pos (bne_iff_ne.mpr hlow1)
        rw [hst1]
        generalize BitVec.zeroExtend 48 ((0#1 ++ a.extractLsb' 0 23 : BitVec 24) <<< sh.toNat) * BitVec.zeroExtend 48 (IR1.rawSig b) = np at hnp ⊢
        apply pure_sticky_equiv (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
      · -- Normal / subnormal / overflow: shiftAmt = sh + k with k <= 26
        rw [hclz_eq, hrawA]
        have hk_eq :
            let expSum := BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            shiftAmt.toNat = sh.toNat + (shiftAmt - BitVec.zeroExtend 9 sh).toNat ∧
            (shiftAmt - BitVec.zeroExtend 9 sh).toNat ≤ 26 := by
          dsimp only
          have h1 : (let expSum := BitVec.zeroExtend 9 1#8 + BitVec.zeroExtend 9 (b.extractLsb' 23 8)
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            BitVec.ule (BitVec.zeroExtend 9 sh) shiftAmt ∧
            BitVec.ule (shiftAmt - BitVec.zeroExtend 9 sh) 26#9) := by bv_decide
          rcases h1 with ⟨hle, hk26⟩
          rw [BitVec.ule_iff_le, BitVec.le_def] at hle hk26
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans sh.isLt (by decide : 2 ^ 6 < 2 ^ 9))] at hle hk26 ⊢
          have hsh_lt512 : sh.toNat < 512 := Nat.lt_trans sh.isLt (by decide)
          constructor <;> omega
        rw [hk_eq.1, shift_prod_eq_normProd_shl hsha_le hsha_nat _ hk_eq.2]
        have hexp_alg : (1#64 - BitVec.zeroExtend 64 sh + BitVec.zeroExtend 64 (b.extractLsb' 23 8) - 127#64) =
            (BitVec.zeroExtend 64 1#8 + BitVec.zeroExtend 64 (b.extractLsb' 23 8) - BitVec.zeroExtend 64 sh) - 127#64 := by
          bv_decide
        rw [hexp_alg]
        exact main_path_equiv_with_normProd (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
          1#8 (b.extractLsb' 23 8) sh hsh6 (Or.inr (Or.inl rfl)) (by decide) (by decide)
          (by bv_decide) (by bv_decide) _ hnp hnp_le hduf
    · -- Case 3: a is normal, b is subnormal (symmetric to Case 2!)
      have hfb : b.extractLsb' 0 23 ≠ 0#23 := by bv_decide
      have ⟨hshb_le, hexpb_sf, hsigb_sf, hmsbb, hshb_nat⟩ := normSubnormal_spec (b.extractLsb' 0 23) hfb
      have hmsba : (IR1.rawSig a).extractLsb' 23 1 = 1#1 := by simp only [IR1.rawSig]; bv_decide
      have hrawB : IR1.rawSig b = 0#1 ++ b.extractLsb' 0 23 := by simp only [IR1.rawSig]; bv_decide
      have hrawA_sf : BitVec.zeroExtend 64 (a.extractLsb' 0 23) ||| 0x00800000#64 = BitVec.zeroExtend 64 (IR1.rawSig a) := by
        simp only [IR1.rawSig]; bv_decide
      simp only [ha0, hb0, Bool.false_eq_true, reduceIte]
      rw [hexpb_sf, hsigb_sf, or_bit23_of_msb hmsbb, hrawA_sf, sf_mul_eq_normProd_shl15]
      have ⟨hnp, hnp_le⟩ := norm_mul_bounds hmsba hmsbb
      let sh : BitVec 6 := clz50Spec (0#26 ++ (0#1 ++ b.extractLsb' 0 23)) - 26#6
      have hsh6 : sh ≤ 23#6 := by rw [BitVec.le_def]; simpa using hshb_le
      have hclz_eq : BitVec.zeroExtend 9 (clz50Spec (0#26 ++ if a.extractLsb' 23 8 != 0#8 then IR1.rawSig b else IR1.rawSig a)) =
          26#9 + BitVec.zeroExtend 9 sh := by
        have hne : (a.extractLsb' 23 8 != 0#8) = true := by bv_decide
        rw [hne, if_pos rfl, hrawB]
        simp only [sh, clz50Spec]; bv_decide
      by_cases hduf : BitVec.ult (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) (101#9 + BitVec.zeroExtend 9 sh)
      · have hsh_lt : (let expSum := BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            shiftAmt.toNat < sh.toNat) := by
          dsimp only
          have : (let expSum := BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            BitVec.ult shiftAmt (BitVec.zeroExtend 9 sh)) = true := by bv_decide
          rw [BitVec.ult_iff_lt, BitVec.lt_def] at this
          simpa [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans sh.isLt (by decide : 2 ^ 6 < 2 ^ 9))] using this
        have ⟨htop0, hlow_nz⟩ := shift_prod_underflow (y := IR1.rawSig a) hshb_nat hsh_lt
        have hrawB_nz : (0#1 ++ b.extractLsb' 0 23 : BitVec 24) ≠ 0#24 := by bv_decide
        have hrawA_nz : IR1.rawSig a ≠ 0#24 := by simp only [IR1.rawSig]; bv_decide
        have hlow1 := hlow_nz hrawB_nz hrawA_nz
        rw [hclz_eq, hrawB, shift_prod_comm (IR1.rawSig a)]
        have hmay : (BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9)
            (26#9 + BitVec.zeroExtend 9 sh) ||
            ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1)) = true := by
          bv_decide
        have heovf : BitVec.ult 381#9 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) = false := by
          bv_decide
        have htb : (((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ b.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig a))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 73 1 == 1#1) = false := by
          have hbit : (((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ b.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig a))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 48 26).extractLsb' 25 1 =
            ((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ b.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig a))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 73 1 := by
            generalize (BitVec.zeroExtend 74 (_ : BitVec 48) <<< (_ : Nat)) = v; bv_decide
          rw [← hbit, htop0]; decide
        simp only [heovf, hmay, htb, Bool.not_false, Bool.and_true, Bool.false_or, reduceIte, htop0]
        have hst1 : (if ((BitVec.zeroExtend 74 (BitVec.zeroExtend 48 (0#1 ++ b.extractLsb' 0 23 : BitVec 24) * BitVec.zeroExtend 48 (IR1.rawSig a))) <<<
            (if (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 9 1 == 1#1 then 0#9
             else if BitVec.ule ((BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then
               (BitVec.zeroExtend 10 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8) - 101#10).extractLsb' 0 9
             else 26#9 + BitVec.zeroExtend 9 sh).toNat).extractLsb' 0 48 != 0#48 then 1#1 else 0#1) = 1#1 := by
          exact if_pos (bne_iff_ne.mpr hlow1)
        rw [hst1]
        generalize BitVec.zeroExtend 48 (IR1.rawSig a) * BitVec.zeroExtend 48 ((0#1 ++ b.extractLsb' 0 23 : BitVec 24) <<< sh.toNat) = np at hnp ⊢
        apply pure_sticky_equiv (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
      · rw [hclz_eq, hrawB, shift_prod_comm (IR1.rawSig a)]
        have hk_eq :
            let expSum := BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            shiftAmt.toNat = sh.toNat + (shiftAmt - BitVec.zeroExtend 9 sh).toNat ∧
            (shiftAmt - BitVec.zeroExtend 9 sh).toNat ≤ 26 := by
          dsimp only
          have h1 : (let expSum := BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 1#8
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            let shiftAmt := if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
              else if BitVec.ule (expDiff10.extractLsb' 0 9) (26#9 + BitVec.zeroExtend 9 sh) then expDiff10.extractLsb' 0 9
              else 26#9 + BitVec.zeroExtend 9 sh
            BitVec.ule (BitVec.zeroExtend 9 sh) shiftAmt ∧
            BitVec.ule (shiftAmt - BitVec.zeroExtend 9 sh) 26#9) := by bv_decide
          rcases h1 with ⟨hle, hk26⟩
          rw [BitVec.ule_iff_le, BitVec.le_def] at hle hk26
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans sh.isLt (by decide : 2 ^ 6 < 2 ^ 9))] at hle hk26 ⊢
          have hsh_lt512 : sh.toNat < 512 := Nat.lt_trans sh.isLt (by decide)
          constructor <;> omega
        rw [hk_eq.1, shift_prod_eq_normProd_shl hshb_le hshb_nat _ hk_eq.2,
            shift_prod_comm ((0#1 ++ b.extractLsb' 0 23 : BitVec 24) <<< sh.toNat)]
        have hexp_alg : (BitVec.zeroExtend 64 (a.extractLsb' 23 8) + (1#64 - BitVec.zeroExtend 64 sh) - 127#64) =
            (BitVec.zeroExtend 64 (a.extractLsb' 23 8) + BitVec.zeroExtend 64 1#8 - BitVec.zeroExtend 64 sh) - 127#64 := by
          bv_decide
        rw [hexp_alg]
        exact main_path_equiv_with_normProd (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
          (a.extractLsb' 23 8) 1#8 sh hsh6 (Or.inr (Or.inr rfl)) (by bv_decide) (by bv_decide)
          (by decide) (by decide) _ hnp hnp_le hduf
    · -- Case 4: Both a and b are normal (`sh = 0`)
      have hmsba : (IR1.rawSig a).extractLsb' 23 1 = 1#1 := by simp only [IR1.rawSig]; bv_decide
      have hmsbb : (IR1.rawSig b).extractLsb' 23 1 = 1#1 := by simp only [IR1.rawSig]; bv_decide
      have hrawA_sf : BitVec.zeroExtend 64 (a.extractLsb' 0 23) ||| 0x00800000#64 = BitVec.zeroExtend 64 (IR1.rawSig a) := by
        simp only [IR1.rawSig]; bv_decide
      have hrawB_sf : BitVec.zeroExtend 64 (b.extractLsb' 0 23) ||| 0x00800000#64 = BitVec.zeroExtend 64 (IR1.rawSig b) := by
        simp only [IR1.rawSig]; bv_decide
      simp only [ha0, hb0, Bool.false_eq_true, reduceIte]
      rw [hrawA_sf, hrawB_sf, sf_mul_eq_normProd_shl15]
      have ⟨hnp, hnp_le⟩ := norm_mul_bounds hmsba hmsbb
      have hclz_eq : BitVec.zeroExtend 9 (clz50Spec (0#26 ++ if a.extractLsb' 23 8 != 0#8 then IR1.rawSig b else IR1.rawSig a)) =
          26#9 + BitVec.zeroExtend 9 0#6 := by
        have hne : (a.extractLsb' 23 8 != 0#8) = true := by bv_decide
        rw [hne, if_pos rfl]
        simp only [IR1.rawSig, clz50Spec]; bv_decide
      rw [hclz_eq]
      by_cases hduf : BitVec.ult (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) (101#9 + BitVec.zeroExtend 9 0#6)
      · -- Both normal but expA + expB < 101: shiftAmt = 0, topBit = 0, sig27 = 1#27, expZ < -26!
        have hsh0 : (let expSum := BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 (b.extractLsb' 23 8)
            let expDiff10 := BitVec.zeroExtend 10 expSum - 101#10
            expDiff10.extractLsb' 9 1 == 1#1) = true := by bv_decide
        have heovf : BitVec.ult 381#9 (BitVec.zeroExtend 9 (a.extractLsb' 23 8) + BitVec.zeroExtend 9 (b.extractLsb' 23 8)) = false := by
          bv_decide
        simp only [hsh0, heovf, Bool.or_true, reduceIte]
        generalize BitVec.zeroExtend 48 (IR1.rawSig a) * BitVec.zeroExtend 48 (IR1.rawSig b) = np at hnp ⊢
        have htb : ((BitVec.zeroExtend 74 np <<< (0#9).toNat).extractLsb' 73 1 == 1#1) = false := by bv_decide
        have hhi : (BitVec.zeroExtend 74 np <<< (0#9).toNat).extractLsb' 48 26 = 0#26 := by bv_decide
        have hlo : (if (BitVec.zeroExtend 74 np <<< (0#9).toNat).extractLsb' 0 48 != 0#48 then 1#1 else 0#1) = 1#1 := by bv_decide
        simp only [htb, Bool.not_false, Bool.and_true, Bool.false_or, reduceIte, hhi, hlo]
        apply pure_sticky_equiv (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
        · simp only [softfloat_shortShiftRightJam64]; bv_decide
      · have hsub0 : ∀ x : BitVec 9, x - BitVec.zeroExtend 9 0#6 = x := fun x => by bv_decide
        have hexp0 : (BitVec.zeroExtend 64 (a.extractLsb' 23 8) + BitVec.zeroExtend 64 (b.extractLsb' 23 8) - 127#64) =
            (BitVec.zeroExtend 64 (a.extractLsb' 23 8) + BitVec.zeroExtend 64 (b.extractLsb' 23 8) - BitVec.zeroExtend 64 0#6) - 127#64 := by
          bv_decide
        rw [hexp0]
        simpa only [hsub0] using
          main_path_equiv_with_normProd (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) rm hrm
            (a.extractLsb' 23 8) (b.extractLsb' 23 8) 0#6 (by decide) (Or.inl rfl)
            (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide) _ hnp hnp_le hduf

end TheoremVPhase3.Proofs.FudianFmul.Edge_IR1_to_REF
