import Std.Tactic.BVDecide
import TheoremVPhase3.Generated.FudianFadd
import TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

/-!
# Hierarchical `LZA` and `NearPath` Specifications for XiangShan Fudian `FADD(8, 24)`

Kernel-checked `bv_decide` specifications proving that Fudian's `LZA` + `CLZ` +
`lza_error` + `int_bit` hardware optimization in `NearPath` produces the exact
same normalized significand, exponent, sign, and zero flag as exact `clz25Spec`
on `diff25 = (a_sig ++ 0#1) - ((b_sig ++ 0#1) >>> need_shift_b)`.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs

open TheoremV.RTL
open TheoremVPhase3.Generated.FudianFadd
open TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

set_option linter.unusedSimpArgs false

-- ---------------------------------------------------------------------------
-- 1. LZA (25-bit Leading Zero Anticipator)
-- ---------------------------------------------------------------------------

def lza25Spec (a b : BitVec 25) : BitVec 25 :=
  ((a ^^^ b) ^^^ ((a ||| b) <<< 1#25)) &&& (~~~1#25)

theorem lza_out_eq_spec (st : LZA.State) (a b : BitVec 25) :
    LZA.out_io_f st { io_a := a, io_b := b } = lza25Spec a b := by
  simp [LZA.out_io_f, LZA._evalChunk_out_io_f_0, LZA._evalChunk_out_io_f_1, lza25Spec,
    yosysXor, yosysNot, yosysAnd, slice, ext]
  bv_decide

-- ---------------------------------------------------------------------------
-- 2. NearPath helper definitions
-- ---------------------------------------------------------------------------

def nearDiff25 (a_sig b_sig : BitVec 24) (need_shift_b : BitVec 1) : BitVec 25 :=
  let a25 : BitVec 25 := a_sig ++ 0#1
  let b25 : BitVec 25 := (b_sig ++ 0#1) >>> need_shift_b
  a25 - b25

def nearNormSigSpec (a_exp : BitVec 8) (a_sig b_sig : BitVec 24)
    (need_shift_b : BitVec 1) : BitVec 25 :=
  let diff25 := nearDiff25 a_sig b_sig need_shift_b
  let lzc := clz25Spec diff25
  let lzc8 := BitVec.zeroExtend 8 lzc
  let expLimit := BitVec.ule a_exp lzc8
  let shiftAmt : BitVec 5 :=
    if expLimit then BitVec.truncate 5 (a_exp - 1#8) else lzc
  diff25 <<< shiftAmt

def nearNormExpSpec (a_exp : BitVec 8) (a_sig b_sig : BitVec 24)
    (need_shift_b : BitVec 1) : BitVec 8 :=
  let diff25 := nearDiff25 a_sig b_sig need_shift_b
  let lzc := clz25Spec diff25
  let lzc8 := BitVec.zeroExtend 8 lzc
  let expLimit := BitVec.ule a_exp lzc8
  let normSig := nearNormSigSpec a_exp a_sig b_sig need_shift_b
  if normSig.extractLsb' 24 1 == 0#1 then 0#8
  else if expLimit then 0#8
  else a_exp - lzc8

-- ---------------------------------------------------------------------------
-- 3. NearPath simple output lemmas
-- ---------------------------------------------------------------------------

theorem nearpath_a_lt_b_eq_spec (st : NearPath.State) (inp : NearPath.Input) :
    NearPath.out_io_out_a_lt_b st inp =
    (if BitVec.ult (inp.io_in_a_sig ++ 0#1) ((inp.io_in_b_sig ++ 0#1) >>> inp.io_in_need_shift_b)
     then 1#1 else 0#1) := by
  cases inp
  simp [NearPath.out_io_out_a_lt_b, yosysShr, yosysNot, yosysAdd, slice, ext]
  bv_decide

theorem nearpath_sig_raw_eq_spec (st : NearPath.State) (inp : NearPath.Input) :
    NearPath.out_io_out_sig_raw st inp =
    nearDiff25 inp.io_in_a_sig inp.io_in_b_sig inp.io_in_need_shift_b := by
  cases inp
  simp [NearPath.out_io_out_sig_raw, nearDiff25, yosysShr, yosysNot, yosysAdd, slice, ext]
  bv_decide

theorem nearpath_result_exp_eq_spec (st : NearPath.State) (inp : NearPath.Input) :
    NearPath.out_io_out_result_exp st inp = inp.io_in_a_exp := rfl

theorem nearpath_result_sign_eq_spec (st : NearPath.State) (inp : NearPath.Input)
    (hge : !BitVec.ult (inp.io_in_a_sig ++ 0#1)
      ((inp.io_in_b_sig ++ 0#1) >>> inp.io_in_need_shift_b)) :
    NearPath.out_io_out_result_sign st inp = inp.io_in_a_sign := by
  cases inp
  simp only at hge ⊢
  simp [NearPath.out_io_out_result_sign, yosysShr, yosysNot, yosysAdd, yosysMux, slice, ext]
  bv_decide

theorem nearpath_sig_is_zero_eq_spec (st : NearPath.State) (inp : NearPath.Input)
    (hge : !BitVec.ult (inp.io_in_a_sig ++ 0#1)
      ((inp.io_in_b_sig ++ 0#1) >>> inp.io_in_need_shift_b)) :
    NearPath.out_io_out_sig_is_zero st inp =
    (if nearDiff25 inp.io_in_a_sig inp.io_in_b_sig inp.io_in_need_shift_b == 0#25
     then 1#1 else 0#1) := by
  cases inp
  simp only at hge ⊢
  simp [NearPath.out_io_out_sig_is_zero, lza_out_eq_spec, nearDiff25, lza25Spec,
    yosysShr, yosysNot, yosysAdd, yosysReduceOr, yosysAnd, slice, ext, ofBool]
  bv_decide

-- ---------------------------------------------------------------------------
-- 4. NearPath combined LZA + CLZ + lza_error normalization lemmas
-- ---------------------------------------------------------------------------

theorem nearpath_norm_sig_eq_spec (st : NearPath.State) (inp : NearPath.Input)
    (hexp : inp.io_in_a_exp != 0#8)
    (hge : !BitVec.ult (inp.io_in_a_sig ++ 0#1)
      ((inp.io_in_b_sig ++ 0#1) >>> inp.io_in_need_shift_b)) :
    let shl := yosysShl false 56
      ((BitVec.append (BitVec.ofNat 31 0) (NearPath.out_io_out_sig_raw st inp) : BitVec 56))
      (NearPath.out_io_out_lzc st inp)
    yosysMux ((slice shl 0 25))
      ((BitVec.append ((slice shl 0 24)) (BitVec.ofNat 1 0) : BitVec 25))
      (NearPath.out_io_out_lza_error st inp) =
    nearNormSigSpec inp.io_in_a_exp inp.io_in_a_sig inp.io_in_b_sig inp.io_in_need_shift_b := by
  cases inp
  simp only at hexp hge ⊢
  simp [-BitVec.ushiftRight_eq',
    nearpath_sig_raw_eq_spec, NearPath.out_io_out_lzc, NearPath.out_io_out_lza_error,
    lza_out_eq_spec, clz_out_eq_spec,
    nearNormSigSpec, nearDiff25, lza25Spec, clz25Spec,
    yosysShl, yosysShr, yosysLt, yosysMux, yosysNot, yosysOr, yosysAnd, yosysAdd, yosysReduceOr,
    slice, ext, ofBool, Nat.max_def]
  bv_decide (config := { timeout := 30 })

theorem nearpath_norm_exp_eq_spec (st : NearPath.State) (inp : NearPath.Input)
    (hexp : inp.io_in_a_exp != 0#8)
    (hge : !BitVec.ult (inp.io_in_a_sig ++ 0#1)
      ((inp.io_in_b_sig ++ 0#1) >>> inp.io_in_need_shift_b)) :
    let sub1 := yosysSub false false 8 inp.io_in_a_exp
      ((BitVec.append (BitVec.ofNat 3 0) (NearPath.out_io_out_lzc st inp) : BitVec 8))
    let sub2 := yosysSub false false 8 sub1
      ((BitVec.append (BitVec.ofNat 7 0) (NearPath.out_io_out_lza_error st inp) : BitVec 8))
    yosysMux (BitVec.ofNat 8 0) sub2 (NearPath.out_io_out_int_bit st inp) =
    nearNormExpSpec inp.io_in_a_exp inp.io_in_a_sig inp.io_in_b_sig inp.io_in_need_shift_b := by
  cases inp
  simp only at hexp hge ⊢
  simp [-BitVec.ushiftRight_eq',
    NearPath.out_io_out_lzc, NearPath.out_io_out_lza_error, NearPath.out_io_out_int_bit,
    lza_out_eq_spec, clz_out_eq_spec,
    nearNormExpSpec, nearNormSigSpec, nearDiff25, lza25Spec, clz25Spec,
    yosysSub, yosysShr, yosysLt, yosysMux, yosysNot, yosysOr, yosysAnd, yosysAdd, yosysReduceOr,
    slice, ext, ofBool, Nat.max_def]
  bv_decide (config := { timeout := 30 })

end TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs

#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.lza_out_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_a_lt_b_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_sig_raw_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_result_sign_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_sig_is_zero_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_norm_sig_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs.nearpath_norm_exp_eq_spec
