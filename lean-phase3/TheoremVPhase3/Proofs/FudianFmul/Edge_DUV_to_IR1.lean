import Std.Tactic.BVDecide
import TheoremVPhase3.Proofs.FudianFmul.DuvWrapper
import TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs
import TheoremVPhase3.Proofs.FudianFmul.MultiplierSpec
import TheoremVPhase3.Proofs.FudianFmul.IR1

/-!
# Edge Proof 1: `DuvWrapper.duv_eval ≡ IR1.eval` for XiangShan Fudian `FMUL(8, 24)`

Proves bit-exact equivalence between the compiled hierarchical Fudian `FMUL` RTL
and the Speculated IR (`IR1.eval`) under `inp.rm.toNat < 5`:
1. Rewrites the 25×25 Booth/Wallace `Multiplier` submodule via `MultiplierSpec.multiplier_out_eq_mul`.
2. Rewrites `CLZ`, `RoundingUnit`, and `TininessRounder` via `SubmoduleSpecs`.
3. Eliminates the 585-bit Verilog left-shift width via `shl585_extract74` / `shl585_extract73` / `shl585_bit73`.
4. Proves each stage (`FMUL_s1`, `FMUL_s2`, `FMUL_s3`) matches `IR1.evalWithProd` cleanly
   with `prod : BitVec 48` generalized, avoiding SAT bit-blasting of multiplication.
-/

namespace TheoremVPhase3.Proofs.FudianFmul.Edge_DUV_to_IR1

open TheoremV.RTL
open TheoremVPhase3.Ref.SoftFloatF32Mul (Input Output)
open TheoremVPhase3.Generated.FudianFmul
open TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs
open TheoremVPhase3.Proofs.FudianFmul.MultiplierSpec

private theorem shl585_extract74 (prod : BitVec 48) (shamt : BitVec 9) :
    slice (yosysShl false 585 (BitVec.append (BitVec.ofNat 537 0) prod : BitVec 585) shamt) 0 74 =
    (BitVec.zeroExtend 74 prod) <<< shamt.toNat := by
  have hz : (BitVec.append (BitVec.ofNat 537 0) prod : BitVec 585) = BitVec.zeroExtend 585 prod := by
    apply BitVec.eq_of_toNat_eq
    have hlt : prod.toNat < 2 ^ 585 :=
      Nat.lt_trans prod.isLt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 48 < 585))
    have happ : (BitVec.append (BitVec.ofNat 537 0) prod).toNat = prod.toNat := by
      simpa using BitVec.toNat_append (BitVec.ofNat 537 0) prod
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] using happ
  rw [hz]
  ext i hi
  simp only [slice, yosysShl, ext, BitVec.getElem_extractLsb', BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.zeroExtend, Nat.zero_add]
  by_cases hlt : i < shamt.toNat
  · simp [hlt]
  · have hi585 : i - shamt.toNat < 585 := by omega
    simp [hlt, hi585]
    omega

private theorem shl585_extract73 (prod : BitVec 48) (shamt : BitVec 9) :
    slice (yosysShl false 585 (BitVec.append (BitVec.ofNat 537 0) prod : BitVec 585) shamt) 0 73 =
    ((BitVec.zeroExtend 74 prod) <<< shamt.toNat).extractLsb' 0 73 := by
  have h := shl585_extract74 prod shamt
  ext i hi
  have h' := congrArg (fun v => v[i]'(by omega)) h
  simpa only [slice, BitVec.getElem_extractLsb', Nat.zero_add] using h'

private theorem shl585_bit73 (prod : BitVec 48) (shamt : BitVec 9) :
    slice (yosysShl false 585 (BitVec.append (BitVec.ofNat 537 0) prod : BitVec 585) shamt) 73 1 =
    ((BitVec.zeroExtend 74 prod) <<< shamt.toNat).extractLsb' 73 1 := by
  have h := shl585_extract74 prod shamt
  ext i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have h' := congrArg (fun v => v[73]'(by omega)) h
  simpa only [slice, BitVec.getElem_extractLsb', Nat.add_zero] using h'

private theorem rawSig_append_eq (x : BitVec 32) :
    (BitVec.append (BitVec.append (BitVec.ofNat 1 0) (yosysReduceOr 1 (slice x 23 8)) : BitVec 2)
      (slice x 0 23) : BitVec 25) =
    0#1 ++ IR1.rawSig x := by
  simp only [IR1.rawSig, yosysReduceOr, slice, ofBool]
  bv_decide

-- ---------------------------------------------------------------------------
-- Stage 1 (`FMUL_s1`) Specifications
-- ---------------------------------------------------------------------------

private def s1ClzIn (a b : BitVec 32) : BitVec 50 :=
  0#26 ++ if a.extractLsb' 23 8 != 0#8 then IR1.rawSig b else IR1.rawSig a

private theorem s1_clz_in_eq (a b : BitVec 32) :
    (BitVec.append (BitVec.ofNat 26 0)
      (yosysMux
        (BitVec.append (yosysReduceOr 1 (slice a 23 8)) (slice a 0 23) : BitVec 24)
        (BitVec.append (yosysReduceOr 1 (slice b 23 8)) (slice b 0 23) : BitVec 24)
        (yosysReduceOr 1 (slice a 23 8))) : BitVec 50) = s1ClzIn a b := by
  simp only [s1ClzIn, IR1.rawSig, yosysMux, yosysReduceOr, slice, ofBool]
  bv_decide

private theorem s1_sv_eq (a b : BitVec 32) :
    (FMUL_s1.out_io_out_special_case_valid FMUL_s1.init { io_a := a, io_b := b } == 1#1) =
    (let expA := a.extractLsb' 23 8; let fracA := a.extractLsb' 0 23
     let expB := b.extractLsb' 23 8; let fracB := b.extractLsb' 0 23
     let hasZero := (expA == 0#8 && fracA == 0#23) || (expB == 0#8 && fracB == 0#23)
     let hasInf := (expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23)
     let isNaNA := expA == 0xFF#8 && fracA != 0#23
     let isNaNB := expB == 0xFF#8 && fracB != 0#23
     hasZero || isNaNA || isNaNB || hasInf) := by
  simp [FMUL_s1.out_io_out_special_case_valid, yosysOr, yosysAnd, yosysNot,
    yosysReduceOr, yosysReduceAnd, slice, ext, ofBool]
  bv_decide

private theorem s1_nan_eq (a b : BitVec 32) :
    (FMUL_s1.out_io_out_special_case_bits_nan FMUL_s1.init { io_a := a, io_b := b } == 1#1) =
    (let expA := a.extractLsb' 23 8; let fracA := a.extractLsb' 0 23
     let expB := b.extractLsb' 23 8; let fracB := b.extractLsb' 0 23
     let hasZero := (expA == 0#8 && fracA == 0#23) || (expB == 0#8 && fracB == 0#23)
     let hasInf := (expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23)
     let isNaNA := expA == 0xFF#8 && fracA != 0#23
     let isNaNB := expB == 0xFF#8 && fracB != 0#23
     isNaNA || isNaNB || (hasZero && hasInf)) := by
  simp [FMUL_s1.out_io_out_special_case_bits_nan, yosysOr, yosysAnd, yosysNot,
    yosysReduceOr, yosysReduceAnd, slice, ext, ofBool]
  bv_decide

private theorem s1_inf_eq (a b : BitVec 32) :
    (FMUL_s1.out_io_out_special_case_bits_inf FMUL_s1.init { io_a := a, io_b := b } == 1#1) =
    (let expA := a.extractLsb' 23 8; let fracA := a.extractLsb' 0 23
     let expB := b.extractLsb' 23 8; let fracB := b.extractLsb' 0 23
     (expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23)) := by
  simp [FMUL_s1.out_io_out_special_case_bits_inf, yosysOr, yosysAnd, yosysNot,
    yosysReduceOr, yosysReduceAnd, slice, ext, ofBool]
  bv_decide

private theorem s1_inv_eq (a b : BitVec 32) :
    FMUL_s1.out_io_out_special_case_bits_inv FMUL_s1.init { io_a := a, io_b := b } =
    (let expA := a.extractLsb' 23 8; let fracA := a.extractLsb' 0 23
     let expB := b.extractLsb' 23 8; let fracB := b.extractLsb' 0 23
     let hasZero := (expA == 0#8 && fracA == 0#23) || (expB == 0#8 && fracB == 0#23)
     let hasInf := (expA == 0xFF#8 && fracA == 0#23) || (expB == 0xFF#8 && fracB == 0#23)
     let isSNaNA := expA == 0xFF#8 && fracA != 0#23 && (fracA.extractLsb' 22 1 == 0#1)
     let isSNaNB := expB == 0xFF#8 && fracB != 0#23 && (fracB.extractLsb' 22 1 == 0#1)
     if isSNaNA || isSNaNB || (hasZero && hasInf) then 1#1 else 0#1) := by
  simp [FMUL_s1.out_io_out_special_case_bits_inv, yosysOr, yosysAnd, yosysNot,
    yosysReduceOr, yosysReduceAnd, slice, ext, ofBool]
  bv_decide

private theorem s1_sgn_eq (a b : BitVec 32) :
    FMUL_s1.out_io_out_prod_sign FMUL_s1.init { io_a := a, io_b := b } =
    (a.extractLsb' 31 1 ^^^ b.extractLsb' 31 1) := by
  simp only [FMUL_s1.out_io_out_prod_sign, yosysXor, slice, ext]
  bv_decide

private theorem s1_ovf_eq (a b : BitVec 32) :
    (FMUL_s1.out_io_out_early_overflow FMUL_s1.init { io_a := a, io_b := b } == 1#1) =
    (let expAEff : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
     let expBEff : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
     BitVec.ult 381#9 (BitVec.zeroExtend 9 expAEff + BitVec.zeroExtend 9 expBEff)) := by
  simp only [FMUL_s1.out_io_out_early_overflow, yosysGt, yosysAdd, yosysOr, yosysNot,
    yosysReduceOr, slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_sh_eq (a b : BitVec 32) :
    FMUL_s1.out_io_out_shift_amt FMUL_s1.init { io_a := a, io_b := b } =
    (let expAEff : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
     let expBEff : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
     let expSum : BitVec 9 := BitVec.zeroExtend 9 expAEff + BitVec.zeroExtend 9 expBEff
     let clz9 : BitVec 9 := BitVec.zeroExtend 9 (clz50Spec (s1ClzIn a b))
     let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
     if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
     else if BitVec.ule (expDiff10.extractLsb' 0 9) clz9 then expDiff10.extractLsb' 0 9
     else clz9) := by
  simp only [FMUL_s1.out_io_out_shift_amt, clz_out_eq_spec, s1_clz_in_eq]
  generalize clz50Spec (s1ClzIn a b) = clzVal
  simp only [yosysMux, yosysSub, yosysAdd, yosysOr, yosysNot, yosysReduceOr, yosysLe,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_exp_eq (a b : BitVec 32) :
    FMUL_s1.out_io_out_exp_shifted FMUL_s1.init { io_a := a, io_b := b } =
    (let expAEff : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
     let expBEff : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
     let expSum : BitVec 9 := BitVec.zeroExtend 9 expAEff + BitVec.zeroExtend 9 expBEff
     let clz9 : BitVec 9 := BitVec.zeroExtend 9 (clz50Spec (s1ClzIn a b))
     let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
     let shiftAmt : BitVec 9 :=
       if expDiff10.extractLsb' 9 1 == 1#1 then 0#9
       else if BitVec.ule (expDiff10.extractLsb' 0 9) clz9 then expDiff10.extractLsb' 0 9
       else clz9
     (expSum - 100#9) - shiftAmt) := by
  simp only [FMUL_s1.out_io_out_exp_shifted, clz_out_eq_spec, s1_clz_in_eq]
  generalize clz50Spec (s1ClzIn a b) = clzVal
  simp only [yosysMux, yosysSub, yosysAdd, yosysOr, yosysNot, yosysReduceOr, yosysLe,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_sub_eq (a b : BitVec 32) :
    FMUL_s1.out_io_out_may_be_subnormal FMUL_s1.init { io_a := a, io_b := b } =
    (let expAEff : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
     let expBEff : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
     let expSum : BitVec 9 := BitVec.zeroExtend 9 expAEff + BitVec.zeroExtend 9 expBEff
     let clz9 : BitVec 9 := BitVec.zeroExtend 9 (clz50Spec (s1ClzIn a b))
     let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
     if BitVec.ule (expDiff10.extractLsb' 0 9) clz9 || (expDiff10.extractLsb' 9 1 == 1#1)
     then 1#1 else 0#1) := by
  simp only [FMUL_s1.out_io_out_may_be_subnormal, clz_out_eq_spec, s1_clz_in_eq]
  generalize clz50Spec (s1ClzIn a b) = clzVal
  simp only [yosysOr, yosysSub, yosysAdd, yosysNot, yosysReduceOr, yosysLe,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

-- ---------------------------------------------------------------------------
-- Stage 2 (`FMUL_s2`) Specifications
-- ---------------------------------------------------------------------------

private theorem s2_exp_eq (expSh shamt : BitVec 9) (maySub : Bool) (prod : BitVec 48) :
    FMUL_s2.out_io_out_raw_out_exp FMUL_s2.init {
      io_in_exp_shifted := expSh,
      io_in_may_be_subnormal := if maySub then 1#1 else 0#1,
      io_in_shift_amt := shamt,
      io_prod := prod,
    } =
    (let shifted74 : BitVec 74 := (BitVec.zeroExtend 74 prod) <<< shamt.toNat
     let topBit := shifted74.extractLsb' 73 1 == 1#1
     let isSub := maySub && !topBit
     let keepTop := topBit || isSub
     if isSub then 0#9 else if keepTop then expSh else expSh - 1#9) := by
  simp only [FMUL_s2.out_io_out_raw_out_exp, shl585_bit73]
  generalize ((BitVec.zeroExtend 74 prod) <<< shamt.toNat).extractLsb' 73 1 = tb
  simp only [yosysMux, yosysSub, yosysOr, yosysAnd, yosysNot, ext]
  cases maySub <;> bv_decide

private theorem s2_sig_eq (shamt : BitVec 9) (maySub : Bool) (prod : BitVec 48) :
    FMUL_s2.out_io_out_raw_out_sig FMUL_s2.init {
      io_in_may_be_subnormal := if maySub then 1#1 else 0#1,
      io_in_shift_amt := shamt,
      io_prod := prod,
    } =
    (let shifted74 : BitVec 74 := (BitVec.zeroExtend 74 prod) <<< shamt.toNat
     let topBit := shifted74.extractLsb' 73 1 == 1#1
     let isSub := maySub && !topBit
     let keepTop := topBit || isSub
     if keepTop then shifted74 else (shifted74.extractLsb' 0 73) ++ 0#1) := by
  simp only [FMUL_s2.out_io_out_raw_out_sig, shl585_extract74, shl585_extract73, shl585_bit73]
  generalize (BitVec.zeroExtend 74 prod) <<< shamt.toNat = sh74
  have hcond :
      (yosysOr false false 1 (sh74.extractLsb' 73 1)
        (yosysAnd false false 1 (if maySub then 1#1 else 0#1)
          (yosysNot false 1 (sh74.extractLsb' 73 1))) == 1#1) =
      (sh74.extractLsb' 73 1 == 1#1 || (maySub && !(sh74.extractLsb' 73 1 == 1#1))) := by
    generalize sh74.extractLsb' 73 1 = tb
    simp only [yosysOr, yosysAnd, yosysNot, ext]
    cases maySub <;> bv_decide
  simp only [yosysMux, hcond]
  rfl

-- ---------------------------------------------------------------------------
-- Stage 3 (`FMUL_s3`) Specification
-- ---------------------------------------------------------------------------

private theorem fmul_s3_eq_ir1 (sign : BitVec 1) (exp9 : BitVec 9) (rawSig74 : BitVec 74)
    (earlyOvf : BitVec 1) (rm : BitVec 3) (hrm : rm < 5#3)
    (specValid specNan specInf specInv : BitVec 1) :
    let res := FMUL_s3.out_io_result FMUL_s3.init {
      io_in_early_overflow := earlyOvf,
      io_in_raw_out_exp := exp9,
      io_in_raw_out_sig := rawSig74,
      io_in_raw_out_sign := sign,
      io_in_rm := rm,
      io_in_special_case_bits_inf := specInf,
      io_in_special_case_bits_nan := specNan,
      io_in_special_case_valid := specValid,
    }
    let ffl := FMUL_s3.out_io_fflags FMUL_s3.init {
      io_in_early_overflow := earlyOvf,
      io_in_raw_out_exp := exp9,
      io_in_raw_out_sig := rawSig74,
      io_in_raw_out_sign := sign,
      io_in_rm := rm,
      io_in_special_case_bits_inv := specInv,
      io_in_special_case_valid := specValid,
    }
    ({ result := res, fflags := ffl } : Output) =
    (if specValid == 1#1 then
      let r :=
        if specNan == 1#1 then 0x7FC00000#32
        else if specInf == 1#1 then sign ++ 0xFF#8 ++ 0#23
        else sign ++ 0#31
      { result := r, fflags := specInv ++ 0#4 }
    else
      let stickyLow : BitVec 1 := if rawSig74.extractLsb' 0 48 != 0#48 then 1#1 else 0#1
      let sig27 : BitVec 27 := rawSig74.extractLsb' 48 26 ++ stickyLow
      IR1.roundAndPackFmul sign (exp9.extractLsb' 0 8) (earlyOvf == 1#1) sig27 rm) := by
  dsimp only
  simp only [FMUL_s3.out_io_result, FMUL_s3.out_io_fflags,
    rounding_out_eq_spec _ _ _ _ _ _ hrm,
    rounding_cout_eq_spec _ _ _ _ _ _ hrm,
    rounding_inexact_eq_spec,
    tininess_eq_spec _ _ _ _ hrm]
  have hs48 : (if rawSig74.extractLsb' 0 48 != 0#48 then 1#1 else 0#1) =
      yosysReduceOr 1 (slice rawSig74 0 48) := by
    simp only [yosysReduceOr, slice, ofBool]
    bv_decide
  have h50 : slice rawSig74 50 23 = (rawSig74.extractLsb' 48 26).extractLsb' 2 23 := by
    simp only [slice]; bv_decide
  have h49 : slice rawSig74 49 1 = (rawSig74.extractLsb' 48 26).extractLsb' 1 1 := by
    simp only [slice]; bv_decide
  have h48 : slice rawSig74 48 1 = (rawSig74.extractLsb' 48 26).extractLsb' 0 1 := by
    simp only [slice]; bv_decide
  have h26 : slice rawSig74 48 26 = rawSig74.extractLsb' 48 26 := rfl
  rw [hs48, h50, h49, h48, h26]
  clear hs48 h50 h49 h48 h26
  generalize rawSig74.extractLsb' 48 26 = t26
  generalize yosysReduceOr 1 (slice rawSig74 0 48) = st1
  by_cases hsv : specValid == 1#1
  · simp only [hsv, reduceIte, Output.mk.injEq]
    constructor
    · simp [yosysMux, hsv]; bv_decide
    · simp [yosysMux, hsv]
  · simp only [hsv, Bool.false_eq_true, reduceIte, IR1.roundAndPackFmul, Output.mk.injEq]
    have hfrac3 : (t26 ++ st1).extractLsb' 3 23 = t26.extractLsb' 2 23 := by bv_decide
    have hfrac2 : (t26 ++ st1).extractLsb' 2 23 = t26.extractLsb' 1 23 := by bv_decide
    by_cases h1 : t26.extractLsb' 1 23 == BitVec.allOnes 23 <;>
    by_cases h2 : t26.extractLsb' 2 23 == BitVec.allOnes 23
    all_goals
      constructor
      · simp only [roundUpSpec, yosysReduceOr, yosysEq, yosysNot, yosysAnd, yosysOr, yosysMux, yosysAdd,
          slice, ext, ofBool, Nat.max_def, hfrac3, h2, reduceIte]
        bv_decide
      · simp only [roundUpSpec, tininessAfterRoundingSpec,
          yosysReduceOr, yosysEq, yosysAnd, yosysOr, yosysMux,
          slice, ext, ofBool, Nat.max_def, hfrac3, hfrac2, h1, h2, reduceIte]
        bv_decide

-- ---------------------------------------------------------------------------
-- Composed Edge Theorem: `duv_eq_ir1`
-- ---------------------------------------------------------------------------

theorem duv_eq_ir1 (inp : Input) (hpre : inp.rm.toNat < 5) :
    DuvWrapper.duv_eval inp = IR1.eval inp := by
  have hrm : inp.rm < 5#3 := by
    rw [BitVec.lt_def]; simpa using hpre
  simp only [DuvWrapper.duv_eval, FMUL.outputs,
    FMUL_s2.out_io_out_special_case_valid, FMUL_s2.out_io_out_special_case_bits_nan,
    FMUL_s2.out_io_out_special_case_bits_inf, FMUL_s2.out_io_out_special_case_bits_inv,
    FMUL_s2.out_io_out_raw_out_sign, FMUL_s2.out_io_out_early_overflow,
    FMUL_s2.out_io_out_rm, FMUL_s1.out_io_out_rm]
  rw [rawSig_append_eq inp.a, rawSig_append_eq inp.b, multiplier_out_eq_mul]
  rw [fmul_s3_eq_ir1 _ _ _ _ _ hrm]
  rw [s1_sv_eq, s1_nan_eq, s1_inf_eq, s1_inv_eq, s1_sgn_eq, s1_ovf_eq,
      s1_sh_eq, s1_exp_eq, s1_sub_eq, s2_exp_eq, s2_sig_eq]
  rfl

end TheoremVPhase3.Proofs.FudianFmul.Edge_DUV_to_IR1
