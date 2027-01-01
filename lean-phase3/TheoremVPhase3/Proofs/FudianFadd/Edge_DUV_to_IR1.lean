import Std.Tactic.BVDecide
import TheoremVPhase3.Generated.FudianFadd
import TheoremVPhase3.Proofs.FudianFadd.DuvWrapper
import TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs
import TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs
import TheoremVPhase3.Proofs.FudianFadd.IR1

/-!
# Edge Proof: `DUV ≡ IR1` for XiangShan Fudian `FADD(8, 24)`

Proves that the compiled XiangShan Fudian RTL (`DuvWrapper.duv_eval`) is
bit-exact equivalent to the 3-path Speculated IR (`IR1.eval`) for all valid
RISC-V rounding modes (`inp.rm.toNat < 5`).

Uses hierarchical submodule rewriting (`SubmoduleSpecs` + `NearPathSpecs`) and
`FCMA_ADD_s2` path isolation so `FCMA_ADD_s1` is never globally inlined.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1

open TheoremV.RTL
open TheoremVPhase3.Generated.FudianFadd
open TheoremVPhase3.Ref.SoftFloatF32Add (Input Output)
open TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs
open TheoremVPhase3.Proofs.FudianFadd.NearPathSpecs
open TheoremVPhase3.Proofs.FudianFadd.IR1

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

private theorem yosysMux_zero (a b : BitVec w) : yosysMux a b 0#1 = a := rfl
private theorem yosysMux_one (a b : BitVec w) : yosysMux a b 1#1 = b := rfl
private theorem yosysNot_one : yosysNot false 1 1#1 = 0#1 := rfl
private theorem yosysNot_zero : yosysNot false 1 0#1 = 1#1 := rfl
private theorem yosysAnd_zero_left (x : BitVec 1) : yosysAnd false false 1 0#1 x = 0#1 := by
  simp [yosysAnd, ext]
private theorem yosysAnd_zero_right (x : BitVec 1) : yosysAnd false false 1 x 0#1 = 0#1 := by
  simp [yosysAnd, ext]
private theorem yosysOr_zero_left (x : BitVec 1) : yosysOr false false 1 0#1 x = x := by
  simp [yosysOr, ext]
private theorem yosysOr_zero_right (x : BitVec 1) : yosysOr false false 1 x 0#1 = x := by
  simp [yosysOr, ext]

-- ---------------------------------------------------------------------------
-- 1. `FCMA_ADD_s2` Path Isolation Lemmas
-- ---------------------------------------------------------------------------

private theorem s2_special_result (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (hsp : inp.io_in_special_case_valid = 1#1) :
    FCMA_ADD_s2.out_io_result st inp =
    (if inp.io_in_special_case_bits_nan == 1#1 then 0x7FC00000#32
     else inp.io_in_special_case_bits_inf_sign ++ 0xFF#8 ++ 0#23) := by
  cases inp
  simp only at hsp ⊢
  subst hsp
  simp only [FCMA_ADD_s2.out_io_result, yosysMux_one]
  simp [yosysMux]
  bv_decide

private theorem s2_special_fflags (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (hsp : inp.io_in_special_case_valid = 1#1) :
    FCMA_ADD_s2.out_io_fflags st inp = inp.io_in_special_case_bits_iv ++ 0#4 := by
  cases inp
  simp only at hsp ⊢
  subst hsp
  simp only [FCMA_ADD_s2.out_io_fflags, yosysMux_one]
  rfl

/-- Pure specification of `FCMA_ADD_s2` on the far path (matches `IR1.farPath` tail). -/
private def s2FarSpec (bigSign : BitVec 1) (bigExp : BitVec 8) (bigSig : BitVec 24)
    (farSigB : BitVec 28) (smallAdd : Bool) (rm : BitVec 3) : Output :=
  let adderA : BitVec 28 := 0#1 ++ bigSig ++ 0#3
  let sum : BitVec 28 := adderA + farSigB
  let cout := sum.extractLsb' 27 1 == 1#1
  let keep := sum.extractLsb' 26 2 == 1#2
  let sig27 : BitVec 27 :=
    if cout then
      0#1 ++ sum.extractLsb' 3 25 ++ (if sum.extractLsb' 0 3 != 0#3 then 1#1 else 0#1)
    else if keep || smallAdd then
      0#1 ++ sum.extractLsb' 2 25 ++ (if sum.extractLsb' 0 2 != 0#2 then 1#1 else 0#1)
    else
      0#1 ++ sum.extractLsb' 1 25 ++ sum.extractLsb' 0 1
  let farExp : BitVec 8 :=
    if smallAdd then
      if sum.extractLsb' 26 1 == 1#1 then 1#8 else 0#8
    else if cout then bigExp + 1#8
    else if keep then bigExp
    else bigExp - 1#8
  roundAndPackCommon bigSign farExp sig27 rm smallAdd

private theorem s2_far_result (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (bigExp : BitVec 8) (smallAdd : Bool)
    (hrm : inp.io_in_rm < 5#3)
    (hsp : inp.io_in_special_case_valid = 0#1)
    (hsel : inp.io_in_sel_far_path = 1#1)
    (hmulof : inp.io_in_far_path_mul_of = 0#1)
    (hv0 : inp.io_in_far_exp_a_vec_0 = bigExp + 1#8)
    (hv1 : inp.io_in_far_exp_a_vec_1 = bigExp)
    (hv2 : inp.io_in_far_exp_a_vec_2 = bigExp - 1#8)
    (hsa : inp.io_in_small_add = if smallAdd then 1#1 else 0#1)
    (hsa_exp : smallAdd = true → bigExp = 1#8)
    (hsa_top : smallAdd = true →
      ((0#1 ++ inp.io_in_far_sig_a ++ 0#3 : BitVec 28) + inp.io_in_far_sig_b).extractLsb' 27 1 = 0#1) :
    FCMA_ADD_s2.out_io_result st inp =
    (s2FarSpec inp.io_in_far_path_out_sign bigExp inp.io_in_far_sig_a inp.io_in_far_sig_b
      smallAdd inp.io_in_rm).result := by
  cases smallAdd
  · cases inp
    simp only at hrm hsp hsel hmulof hv0 hv1 hv2 hsa ⊢
    subst hsp hsel hmulof hv0 hv1 hv2 hsa
    simp only [FCMA_ADD_s2.out_io_result, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    simp only [rounding_out_eq_spec _ _ _ _ _ _ hrm, rounding_cout_eq_spec _ _ _ _ _ _ hrm]
    simp [s2FarSpec, roundAndPackCommon, roundUpSpec, yosysAdd, yosysReduceOr, yosysMux, yosysEq,
      yosysOr, yosysLogicNot, yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide
  · have hb : bigExp = 1#8 := hsa_exp rfl
    have ht := hsa_top rfl
    subst hb
    cases inp
    simp only at hrm hsp hsel hmulof hv0 hv1 hv2 hsa ht ⊢
    subst hsp hsel hmulof hv0 hv1 hv2 hsa
    simp only [FCMA_ADD_s2.out_io_result, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    simp only [rounding_out_eq_spec _ _ _ _ _ _ hrm, rounding_cout_eq_spec _ _ _ _ _ _ hrm]
    simp [s2FarSpec, roundAndPackCommon, roundUpSpec, yosysAdd, yosysReduceOr, yosysMux, yosysEq,
      yosysOr, yosysLogicNot, yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide

private theorem s2_far_fflags (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (bigExp : BitVec 8) (smallAdd : Bool)
    (hrm : inp.io_in_rm < 5#3)
    (hsp : inp.io_in_special_case_valid = 0#1)
    (hsel : inp.io_in_sel_far_path = 1#1)
    (hmulof : inp.io_in_far_path_mul_of = 0#1)
    (hv0 : inp.io_in_far_exp_a_vec_0 = bigExp + 1#8)
    (hv1 : inp.io_in_far_exp_a_vec_1 = bigExp)
    (hv2 : inp.io_in_far_exp_a_vec_2 = bigExp - 1#8)
    (hsa : inp.io_in_small_add = if smallAdd then 1#1 else 0#1)
    (hsa_exp : smallAdd = true → bigExp = 1#8)
    (hsa_top : smallAdd = true →
      ((0#1 ++ inp.io_in_far_sig_a ++ 0#3 : BitVec 28) + inp.io_in_far_sig_b).extractLsb' 27 1 = 0#1)
    (hsa_low : smallAdd = true → inp.io_in_far_sig_b.extractLsb' 0 3 = 0#3) :
    FCMA_ADD_s2.out_io_fflags st inp =
    (s2FarSpec inp.io_in_far_path_out_sign bigExp inp.io_in_far_sig_a inp.io_in_far_sig_b
      smallAdd inp.io_in_rm).fflags := by
  cases smallAdd
  · cases inp
    simp only at hrm hsp hsel hmulof hv0 hv1 hv2 hsa ⊢
    subst hsp hsel hmulof hv0 hv1 hv2 hsa
    simp only [FCMA_ADD_s2.out_io_fflags, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    simp only [rounding_inexact_eq_spec, rounding_cout_eq_spec _ _ _ _ _ _ hrm,
      tininess_eq_spec _ _ _ _ hrm]
    simp [s2FarSpec, roundAndPackCommon, roundUpSpec, tininessAfterRoundingSpec,
      yosysAdd, yosysReduceOr, yosysMux, yosysEq, yosysOr, yosysLogicNot,
      yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide
  · have hb : bigExp = 1#8 := hsa_exp rfl
    have ht := hsa_top rfl
    have hl := hsa_low rfl
    subst hb
    cases inp
    simp only at hrm hsp hsel hmulof hv0 hv1 hv2 hsa ht hl ⊢
    subst hsp hsel hmulof hv0 hv1 hv2 hsa
    simp only [FCMA_ADD_s2.out_io_fflags, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    simp only [rounding_inexact_eq_spec, rounding_cout_eq_spec _ _ _ _ _ _ hrm,
      tininess_eq_spec _ _ _ _ hrm]
    simp [s2FarSpec, roundAndPackCommon, roundUpSpec, tininessAfterRoundingSpec,
      yosysAdd, yosysReduceOr, yosysMux, yosysEq, yosysOr, yosysLogicNot,
      yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide

/-- Pure specification of `FCMA_ADD_s2` on the near path (matches `IR1.nearPath` tail). -/
private def s2NearSpec (nearSign : BitVec 1) (normSig : BitVec 25) (normExp : BitVec 8)
    (isZero : Bool) (rm : BitVec 3) : Output :=
  let sig27 : BitVec 27 := 0#1 ++ normSig ++ 0#1
  let resSign : BitVec 1 :=
    if isZero then (if rm == 2#3 then 1#1 else 0#1) else nearSign
  if isZero then
    { result := resSign ++ 0#31, fflags := 0#5 }
  else
    let adjExp : BitVec 8 := if normSig.extractLsb' 24 1 == 0#1 then 0#8 else normExp
    roundAndPackCommon resSign adjExp sig27 rm (adjExp == 0#8)

private theorem s2_near_result (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (normSig : BitVec 25) (normExp : BitVec 8) (isZero : Bool)
    (hrm : inp.io_in_rm < 5#3)
    (hsp : inp.io_in_special_case_valid = 0#1)
    (hsel : inp.io_in_sel_far_path = 0#1)
    (hnsig :
      let shl := yosysShl false 56
        ((BitVec.append (BitVec.ofNat 31 0) inp.io_in_near_path_sig_raw : BitVec 56))
        inp.io_in_near_path_lzc
      yosysMux ((slice shl 0 25))
        ((BitVec.append ((slice shl 0 24)) (BitVec.ofNat 1 0) : BitVec 25))
        inp.io_in_near_path_lza_error = normSig)
    (hnexp :
      let sub1 := yosysSub false false 8 inp.io_in_near_path_out_exp
        ((BitVec.append (BitVec.ofNat 3 0) inp.io_in_near_path_lzc : BitVec 8))
      let sub2 := yosysSub false false 8 sub1
        ((BitVec.append (BitVec.ofNat 7 0) inp.io_in_near_path_lza_error : BitVec 8))
      yosysMux (BitVec.ofNat 8 0) sub2 inp.io_in_near_path_int_bit = normExp)
    (hzero : inp.io_in_near_path_sig_is_zero = if isZero then 1#1 else 0#1)
    (hz_sig : isZero = true → normSig = 0#25)
    (hz_exp : isZero = true → normExp = 0#8)
    (hne_top : normSig.extractLsb' 24 1 == 0#1 → normExp = 0#8)
    (hne_ovf : (BitVec.ult normExp 0xFE#8 || normSig.extractLsb' 1 23 != BitVec.allOnes 23) = true)
    (hne_lt : BitVec.ult normExp 0xFF#8 = true) :
    FCMA_ADD_s2.out_io_result st inp =
    (s2NearSpec inp.io_in_near_path_out_sign normSig normExp isZero inp.io_in_rm).result := by
  cases isZero
  · cases inp
    simp only at hrm hsp hsel hzero hne_top hne_ovf hne_lt ⊢
    dsimp only at hnsig hnexp
    subst hsp hsel hzero
    simp only [FCMA_ADD_s2.out_io_result, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    rw [hnsig, hnexp]
    clear hnsig hnexp
    simp only [rounding_out_eq_spec _ _ _ _ _ _ hrm, rounding_cout_eq_spec _ _ _ _ _ _ hrm]
    simp [s2NearSpec, roundAndPackCommon, roundUpSpec, yosysAdd, yosysMux, yosysEq, yosysOr,
      yosysLogicNot, yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide
  · have hs : normSig = 0#25 := hz_sig rfl
    have he : normExp = 0#8 := hz_exp rfl
    subst hs he
    cases inp
    simp only at hrm hsp hsel hzero ⊢
    dsimp only at hnsig hnexp
    subst hsp hsel hzero
    simp only [FCMA_ADD_s2.out_io_result, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    rw [hnsig, hnexp]
    clear hnsig hnexp
    simp only [rounding_out_eq_spec _ _ _ _ _ _ hrm, rounding_cout_eq_spec _ _ _ _ _ _ hrm]
    simp [s2NearSpec, roundUpSpec, yosysAdd, yosysMux, yosysEq, yosysOr, yosysLogicNot,
      yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide

private theorem s2_near_fflags (st : FCMA_ADD_s2.State) (inp : FCMA_ADD_s2.Input)
    (normSig : BitVec 25) (normExp : BitVec 8) (isZero : Bool)
    (hrm : inp.io_in_rm < 5#3)
    (hsp : inp.io_in_special_case_valid = 0#1)
    (hsel : inp.io_in_sel_far_path = 0#1)
    (hnsig :
      let shl := yosysShl false 56
        ((BitVec.append (BitVec.ofNat 31 0) inp.io_in_near_path_sig_raw : BitVec 56))
        inp.io_in_near_path_lzc
      yosysMux ((slice shl 0 25))
        ((BitVec.append ((slice shl 0 24)) (BitVec.ofNat 1 0) : BitVec 25))
        inp.io_in_near_path_lza_error = normSig)
    (hnexp :
      let sub1 := yosysSub false false 8 inp.io_in_near_path_out_exp
        ((BitVec.append (BitVec.ofNat 3 0) inp.io_in_near_path_lzc : BitVec 8))
      let sub2 := yosysSub false false 8 sub1
        ((BitVec.append (BitVec.ofNat 7 0) inp.io_in_near_path_lza_error : BitVec 8))
      yosysMux (BitVec.ofNat 8 0) sub2 inp.io_in_near_path_int_bit = normExp)
    (hz_sig : isZero = true → normSig = 0#25)
    (hz_exp : isZero = true → normExp = 0#8)
    (hne_top : normSig.extractLsb' 24 1 == 0#1 → normExp = 0#8)
    (hne_ovf : (BitVec.ult normExp 0xFE#8 || normSig.extractLsb' 1 23 != BitVec.allOnes 23) = true)
    (hne_lt : BitVec.ult normExp 0xFF#8 = true)
    (hne_tiny : (normExp == 0#8) = (normSig.extractLsb' 24 1 == 0#1)) :
    FCMA_ADD_s2.out_io_fflags st inp =
    (s2NearSpec inp.io_in_near_path_out_sign normSig normExp isZero inp.io_in_rm).fflags := by
  cases isZero
  · cases inp
    simp only at hrm hsp hsel hne_top hne_ovf hne_lt hne_tiny ⊢
    dsimp only at hnsig hnexp
    subst hsp hsel
    simp only [FCMA_ADD_s2.out_io_fflags, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    rw [hnsig, hnexp]
    clear hnsig hnexp
    simp only [rounding_inexact_eq_spec, rounding_cout_eq_spec _ _ _ _ _ _ hrm,
      tininess_eq_spec _ _ _ _ hrm]
    simp [s2NearSpec, roundAndPackCommon, roundUpSpec, tininessAfterRoundingSpec,
      yosysAdd, yosysMux, yosysEq, yosysOr, yosysLogicNot,
      yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
    bv_decide
  · have hs : normSig = 0#25 := hz_sig rfl
    have he : normExp = 0#8 := hz_exp rfl
    subst hs he
    cases inp
    simp only at hrm hsp hsel ⊢
    dsimp only at hnsig hnexp
    subst hsp hsel
    simp only [FCMA_ADD_s2.out_io_fflags, yosysMux_zero, yosysMux_one,
      yosysNot_one, yosysNot_zero, yosysAnd_zero_left, yosysAnd_zero_right,
      yosysOr_zero_left, yosysOr_zero_right]
    rw [hnsig, hnexp]
    clear hnsig hnexp
    simp only [rounding_inexact_eq_spec, rounding_cout_eq_spec _ _ _ _ _ _ hrm,
      tininess_eq_spec _ _ _ _ hrm]
    simp [s2NearSpec, roundUpSpec, tininessAfterRoundingSpec,
      yosysAdd, yosysMux, yosysEq, yosysOr, yosysLogicNot,
      yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]

-- ---------------------------------------------------------------------------
-- 2. `FCMA_ADD_s1` Control & Path Composition
-- ---------------------------------------------------------------------------

private theorem s1_special_valid_eq (st : FCMA_ADD_s1.State) (a b : BitVec 32) :
    FCMA_ADD_s1.out_io_out_special_case_valid st { io_a := a, io_b := b } =
    (if a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8 then 1#1 else 0#1) := by
  simp [FCMA_ADD_s1.out_io_out_special_case_valid,
    yosysReduceAnd, yosysReduceOr, yosysAnd, yosysOr, yosysNot, slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_sel_far_eq (st : FCMA_ADD_s1.State) (a b : BitVec 32) :
    FCMA_ADD_s1.out_io_out_sel_far_path st { io_a := a, io_b := b } =
    (let signA := a.extractLsb' 31 1
     let expA_raw := a.extractLsb' 23 8
     let signB := b.extractLsb' 31 1
     let expB_raw := b.extractLsb' 23 8
     let effSub := signA != signB
     let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
     let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
     let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
     let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
     let expDiff : BitVec 8 :=
       if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
     if (!effSub) || BitVec.ult 1#8 expDiff then 1#1 else 0#1) := by
  simp [FCMA_ADD_s1.out_io_out_sel_far_path,
    yosysXor, yosysNot, yosysReduceOr, yosysOr, yosysSub, yosysMux, yosysGt,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_far_mul_of_zero (st : FCMA_ADD_s1.State) (a b : BitVec 32)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false) :
    FCMA_ADD_s1.out_io_out_far_path_mul_of st { io_a := a, io_b := b } = 0#1 := by
  simp [FCMA_ADD_s1.out_io_out_far_path_mul_of,
    yosysReduceAnd, yosysXor, yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
  bv_decide

private theorem s1_small_add_eq (st : FCMA_ADD_s1.State) (a b : BitVec 32) :
    FCMA_ADD_s1.out_io_out_small_add st { io_a := a, io_b := b } =
    (if a.extractLsb' 23 8 == 0#8 && b.extractLsb' 23 8 == 0#8 then 1#1 else 0#1) := by
  simp [FCMA_ADD_s1.out_io_out_small_add,
    yosysReduceOr, yosysNot, yosysAnd, slice, ext, ofBool, Nat.max_def]
  bv_decide

-- ---------------------------------------------------------------------------
-- 3. Path Equivalence Theorems (`DUV ≡ IR1`)
-- ---------------------------------------------------------------------------

private theorem duv_eq_ir1_special (a b : BitVec 32) (rm : BitVec 3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = true) :
    DuvWrapper.duv_eval { a := a, b := b, rm := rm } = specialPath a b := by
  unfold DuvWrapper.duv_eval FADD.outputs FCMA_ADD.out_io_result FCMA_ADD.out_io_fflags
  dsimp only
  have hsv : FCMA_ADD_s1.out_io_out_special_case_valid FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 1#1 := by
    rw [s1_special_valid_eq, if_pos hsp]
  rw [s2_special_result _ _ hsv, s2_special_fflags _ _ hsv]
  congr 1
  · simp [FCMA_ADD_s1.out_io_out_special_case_bits_nan,
      FCMA_ADD_s1.out_io_out_special_case_bits_inf_sign, specialPath,
      yosysReduceAnd, yosysReduceOr, yosysAnd, yosysOr, yosysNot, yosysXor, yosysMux,
      slice, ext, ofBool, Nat.max_def]
    bv_decide
  · simp [FCMA_ADD_s1.out_io_out_special_case_bits_iv, specialPath,
      yosysReduceAnd, yosysReduceOr, yosysAnd, yosysOr, yosysNot, yosysXor,
      slice, ext, ofBool, Nat.max_def]
    bv_decide

private theorem duv_eq_ir1_far (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsel :
      let signA := a.extractLsb' 31 1
      let expA_raw := a.extractLsb' 23 8
      let signB := b.extractLsb' 31 1
      let expB_raw := b.extractLsb' 23 8
      let effSub := signA != signB
      let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
      let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      ((!effSub) || BitVec.ult 1#8 expDiff) = true) :
    DuvWrapper.duv_eval { a := a, b := b, rm := rm } = farPath a b rm := by
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let smallAdd := expA_raw == 0#8 && expB_raw == 0#8
  let effSub := signA != signB
  let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
  let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
  let sigA : BitVec 24 := (if expA_raw == 0#8 then 0#1 else 1#1) ++ fracA
  let sigB : BitVec 24 := (if expB_raw == 0#8 then 0#1 else 1#1) ++ fracB
  let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
  let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
  let needSwap := diffAB.extractLsb' 8 1 == 1#1
  let bigSign := if needSwap then signB else signA
  let bigExp := if needSwap then expB else expA
  let bigSig := if needSwap then sigB else sigA
  let smallSig := if needSwap then sigA else sigB
  let expDiff : BitVec 8 := if needSwap then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
  let farSigB : BitVec 28 := farPathSigBSpec smallSig expDiff (if effSub then 1#1 else 0#1)
  have hsv : FCMA_ADD_s1.out_io_out_special_case_valid FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 0#1 := by rw [s1_special_valid_eq, if_neg (by simp [hsp])]
  have hsf : FCMA_ADD_s1.out_io_out_sel_far_path FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 1#1 := by rw [s1_sel_far_eq]; exact if_pos hsel
  have hmo : FCMA_ADD_s1.out_io_out_far_path_mul_of FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 0#1 := s1_far_mul_of_zero _ a b hsp
  have hsa : FCMA_ADD_s1.out_io_out_small_add FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = (if smallAdd then 1#1 else 0#1) := s1_small_add_eq _ a b
  have hv0 : FCMA_ADD_s1.out_io_out_far_exp_a_vec_0 FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = bigExp + 1#8 := by
    simp [FCMA_ADD_s1.out_io_out_far_exp_a_vec_0, FarPath.out_io_out_exp_a_vec_0, bigExp,
      needSwap, diffAB, expA, expB, expA_raw, expB_raw,
      yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, yosysAdd, slice, ext, ofBool, Nat.max_def]
    bv_decide
  have hv1 : FCMA_ADD_s1.out_io_out_far_exp_a_vec_1 FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = bigExp := by
    simp [FCMA_ADD_s1.out_io_out_far_exp_a_vec_1, FarPath.out_io_out_exp_a_vec_1, bigExp,
      needSwap, diffAB, expA, expB, expA_raw, expB_raw,
      yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
    bv_decide
  have hv2 : FCMA_ADD_s1.out_io_out_far_exp_a_vec_2 FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = bigExp - 1#8 := by
    simp [FCMA_ADD_s1.out_io_out_far_exp_a_vec_2, FarPath.out_io_out_exp_a_vec_2, bigExp,
      needSwap, diffAB, expA, expB, expA_raw, expB_raw,
      yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
    bv_decide
  have hfsign : FCMA_ADD_s1.out_io_out_far_path_out_sign FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = bigSign := by
    simp [FCMA_ADD_s1.out_io_out_far_path_out_sign, FarPath.out_io_out_result_sign, bigSign,
      needSwap, diffAB, expA, expB, expA_raw, expB_raw, signA, signB,
      yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
    bv_decide
  have hfsiga : FCMA_ADD_s1.out_io_out_far_sig_a FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = bigSig := by
    simp [FCMA_ADD_s1.out_io_out_far_sig_a, FarPath.out_io_out_sig_a, bigSig,
      needSwap, diffAB, expA, expB, sigA, sigB, expA_raw, expB_raw, fracA, fracB,
      yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
    bv_decide
  have hfsigb : FCMA_ADD_s1.out_io_out_far_sig_b FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = farSigB := by
    simp only [FCMA_ADD_s1.out_io_out_far_sig_b, farpath_sig_b_eq_spec, farSigB]
    have h1 :
        yosysMux ((BitVec.append (yosysReduceOr 1 ((slice b 23 8))) ((slice b 0 23)) : BitVec 24))
          ((BitVec.append (yosysReduceOr 1 ((slice a 23 8))) ((slice a 0 23)) : BitVec 24))
          ((slice (yosysSub false false 9
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice a 23 8)))) : BitVec 8))) : BitVec 9))
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice b 23 8)))) : BitVec 8))) : BitVec 9))) 8 1)) = smallSig := by
      simp [smallSig, needSwap, diffAB, expA, expB, sigA, sigB, expA_raw, expB_raw, fracA, fracB,
        yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
      bv_decide
    have h2 :
        (slice (yosysMux
          (yosysSub false false 9
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice a 23 8)))) : BitVec 8))) : BitVec 9))
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice b 23 8)))) : BitVec 8))) : BitVec 9)))
          (yosysSub false false 9
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice b 23 8)))) : BitVec 8))) : BitVec 9))
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice a 23 8)))) : BitVec 8))) : BitVec 9)))
          ((slice (yosysSub false false 9
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice a 23 8)))) : BitVec 8))) : BitVec 9))
            ((BitVec.append (BitVec.ofNat 1 0) (yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice b 23 8)))) : BitVec 8))) : BitVec 9))) 8 1))) 0 8) = expDiff := by
      simp [expDiff, needSwap, diffAB, diffBA, expA, expB, expA_raw, expB_raw,
        yosysReduceOr, yosysNot, yosysOr, yosysSub, yosysMux, slice, ext, ofBool, Nat.max_def]
      bv_decide
    have h3 : yosysXor false false 1 ((slice a 31 1)) ((slice b 31 1)) = (if effSub then 1#1 else 0#1) := by
      simp [effSub, signA, signB, yosysXor, slice, ext, ofBool, Nat.max_def]
      bv_decide
    rw [h1, h2, h3]
  have hsa_exp : smallAdd = true → bigExp = 1#8 := by
    intro h; simp only [smallAdd, bigExp, needSwap, diffAB, expA, expB, expA_raw, expB_raw] at h ⊢
    bv_decide
  have hsa_top : smallAdd = true →
      ((0#1 ++ bigSig ++ 0#3 : BitVec 28) + farSigB).extractLsb' 27 1 = 0#1 := by
    intro h
    have hed0 : expDiff = 0#8 := by
      simp only [smallAdd, expDiff, needSwap, diffAB, diffBA, expA, expB, expA_raw, expB_raw] at h ⊢
      bv_decide
    have hes0 : effSub = false := by
      simp only [smallAdd, effSub, signA, signB, expA_raw, expB_raw] at h hsel ⊢
      bv_decide
    simp only [farSigB, hed0, hes0, Bool.false_eq_true, ↓reduceIte, farPathSigBSpec,
      shiftRightJam26Out, shiftRightJam26Sticky]
    simp only [smallAdd, bigSig, smallSig, needSwap, diffAB, expA, expB, sigA, sigB,
      expA_raw, expB_raw, fracA, fracB] at h ⊢
    bv_decide
  have hsa_low : smallAdd = true → farSigB.extractLsb' 0 3 = 0#3 := by
    intro h
    have hed0 : expDiff = 0#8 := by
      simp only [smallAdd, expDiff, needSwap, diffAB, diffBA, expA, expB, expA_raw, expB_raw] at h ⊢
      bv_decide
    have hes0 : effSub = false := by
      simp only [smallAdd, effSub, signA, signB, expA_raw, expB_raw] at h hsel ⊢
      bv_decide
    simp only [farSigB, hed0, hes0, Bool.false_eq_true, ↓reduceIte, farPathSigBSpec,
      shiftRightJam26Out, shiftRightJam26Sticky]
    bv_decide
  unfold DuvWrapper.duv_eval FADD.outputs FCMA_ADD.out_io_result FCMA_ADD.out_io_fflags
  dsimp only
  rw [s2_far_result _ _ bigExp smallAdd hrm hsv hsf hmo hv0 hv1 hv2 hsa hsa_exp (by rw [hfsiga, hfsigb]; exact hsa_top)]
  rw [s2_far_fflags _ _ bigExp smallAdd hrm hsv hsf hmo hv0 hv1 hv2 hsa hsa_exp (by rw [hfsiga, hfsigb]; exact hsa_top) (by rw [hfsigb]; exact hsa_low)]
  simp only [hfsign, hfsiga, hfsigb, FCMA_ADD_s1.out_io_out_rm]
  rfl

private theorem roundAndPack_congr {s1 s2 : BitVec 1} {e1 e2 : BitVec 8} {g1 g2 : BitVec 27}
    {rm : BitVec 3} {t1 t2 : Bool}
    (hs : s1 = s2) (he : e1 = e2) (hg : g1 = g2) (ht : t1 = t2) :
    roundAndPackCommon s1 e1 g1 rm t1 = roundAndPackCommon s2 e2 g2 rm t2 := by
  subst hs he hg ht; rfl

private theorem duv_near_s2_eq_ir1 (a b : BitVec 32) (rm : BitVec 3) :
    let signA := a.extractLsb' 31 1
    let expA_raw := a.extractLsb' 23 8
    let fracA := a.extractLsb' 0 23
    let signB := b.extractLsb' 31 1
    let expB_raw := b.extractLsb' 23 8
    let fracB := b.extractLsb' 0 23
    let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
    let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
    let sigA : BitVec 24 := (if expA_raw == 0#8 then 0#1 else 1#1) ++ fracA
    let sigB : BitVec 24 := (if expB_raw == 0#8 then 0#1 else 1#1) ++ fracB
    let expNeq := expA != expB
    let aExpLtB := (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1
    let aLtB := (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
    let swap := aExpLtB || aLtB
    let bigSign := if swap then signB else signA
    let bigExp := if swap then expB else expA
    let bigSig := if swap then sigB else sigA
    let smallSig := if swap then sigA else sigB
    let needShift : BitVec 1 := if expNeq then 1#1 else 0#1
    let diff25 := nearDiff25 bigSig smallSig needShift
    let isZero := diff25 == 0#25
    let normSig := nearNormSigSpec bigExp bigSig smallSig needShift
    let normExp := nearNormExpSpec bigExp bigSig smallSig needShift
    s2NearSpec bigSign normSig normExp isZero rm = nearPath a b rm := by
  intro signA expA_raw fracA signB expB_raw fracB expA expB sigA sigB expNeq aExpLtB aLtB swap
    bigSign bigExp bigSig smallSig needShift diff25 isZero normSig normExp
  unfold s2NearSpec nearPath
  dsimp only
  have hdiff_np :
      ((if (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1 ||
           (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
        then sigB ++ 0#1 else sigA ++ 0#1) -
       (if expNeq then
          (if (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1 ||
              (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
           then sigA ++ 0#1 else sigB ++ 0#1) >>> 1#5
        else
          (if (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1 ||
              (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
           then sigA ++ 0#1 else sigB ++ 0#1))) = diff25 := by
    simp only [diff25, nearDiff25]; bv_decide
  dsimp only [expA, expB, sigA, sigB, expNeq, expA_raw, expB_raw, fracA, fracB] at hdiff_np
  simp only [hdiff_np]
  by_cases hiz : (diff25 == 0#25) = true
  · simp only [isZero, hiz, ↓reduceIte]
  · simp only [isZero, hiz, Bool.false_eq_true, ↓reduceIte]
    apply roundAndPack_congr
    · rfl
    · simp only [normExp, nearNormExpSpec, normSig, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide
    · simp only [normSig, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide
    · simp only [normExp, nearNormExpSpec, normSig, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide

private theorem s1_near_outputs_eq (a b : BitVec 32)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsel :
      let signA := a.extractLsb' 31 1
      let expA_raw := a.extractLsb' 23 8
      let signB := b.extractLsb' 31 1
      let expB_raw := b.extractLsb' 23 8
      let effSub := signA != signB
      let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
      let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      ((!effSub) || BitVec.ult 1#8 expDiff) = false) :
    let signA := a.extractLsb' 31 1
    let expA_raw := a.extractLsb' 23 8
    let fracA := a.extractLsb' 0 23
    let signB := b.extractLsb' 31 1
    let expB_raw := b.extractLsb' 23 8
    let fracB := b.extractLsb' 0 23
    let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
    let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
    let sigA : BitVec 24 := (if expA_raw == 0#8 then 0#1 else 1#1) ++ fracA
    let sigB : BitVec 24 := (if expB_raw == 0#8 then 0#1 else 1#1) ++ fracB
    let expNeq := expA != expB
    let aExpLtB := (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1
    let aLtB := (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
    let swap := aExpLtB || aLtB
    let bigSign := if swap then signB else signA
    let bigExp := if swap then expB else expA
    let bigSig := if swap then sigB else sigA
    let smallSig := if swap then sigA else sigB
    let needShift : BitVec 1 := if expNeq then 1#1 else 0#1
    let diff25 := nearDiff25 bigSig smallSig needShift
    let isZero := diff25 == 0#25
    let normSig := nearNormSigSpec bigExp bigSig smallSig needShift
    let normExp := nearNormExpSpec bigExp bigSig smallSig needShift
    FCMA_ADD_s1.out_io_out_near_path_out_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b } = bigSign ∧
    FCMA_ADD_s1.out_io_out_near_path_sig_is_zero FADD.init.module_.fadd_s1 { io_a := a, io_b := b } = (if isZero then 1#1 else 0#1) ∧
    (let shl := yosysShl false 56
       ((BitVec.append (BitVec.ofNat 31 0) (FCMA_ADD_s1.out_io_out_near_path_sig_raw FADD.init.module_.fadd_s1 { io_a := a, io_b := b }) : BitVec 56))
       (FCMA_ADD_s1.out_io_out_near_path_lzc FADD.init.module_.fadd_s1 { io_a := a, io_b := b })
     yosysMux ((slice shl 0 25))
       ((BitVec.append ((slice shl 0 24)) (BitVec.ofNat 1 0) : BitVec 25))
       (FCMA_ADD_s1.out_io_out_near_path_lza_error FADD.init.module_.fadd_s1 { io_a := a, io_b := b }) = normSig) ∧
    (let sub1 := yosysSub false false 8
       (FCMA_ADD_s1.out_io_out_near_path_out_exp FADD.init.module_.fadd_s1 { io_a := a, io_b := b })
       ((BitVec.append (BitVec.ofNat 3 0) (FCMA_ADD_s1.out_io_out_near_path_lzc FADD.init.module_.fadd_s1 { io_a := a, io_b := b }) : BitVec 8))
     let sub2 := yosysSub false false 8 sub1
       ((BitVec.append (BitVec.ofNat 7 0) (FCMA_ADD_s1.out_io_out_near_path_lza_error FADD.init.module_.fadd_s1 { io_a := a, io_b := b }) : BitVec 8))
     yosysMux (BitVec.ofNat 8 0) sub2
       (FCMA_ADD_s1.out_io_out_near_path_int_bit FADD.init.module_.fadd_s1 { io_a := a, io_b := b }) = normExp) := by
  intro signA expA_raw fracA signB expB_raw fracB expA expB sigA sigB expNeq aExpLtB aLtB swap
    bigSign bigExp bigSig smallSig needShift diff25 isZero normSig normExp
  have hbigExp_ne0 : (bigExp != 0#8) = true := by bv_decide
  have hge : (!BitVec.ult (bigSig ++ 0#1) ((smallSig ++ 0#1) >>> needShift)) = true := by
    clear diff25 isZero normSig normExp; bv_decide
  have hmux_eq : ∀ {w : Nat} (x0 x1 : BitVec w),
      let reduce_or_L371_310 := yosysReduceOr 1 ((slice a 23 8))
      let reduce_or_L379_319 := yosysReduceOr 1 ((slice b 23 8))
      let not_L374_313 := yosysNot false 1 (reduce_or_L371_310)
      let or_L388_328 := yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (not_L374_313) : BitVec 8))
      let not_L382_322 := yosysNot false 1 (reduce_or_L379_319)
      let or_L391_329 := yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (not_L382_322) : BitVec 8))
      let ne_L493_371 := yosysNe false false 1 ((slice or_L388_328 0 2)) ((slice or_L391_329 0 2))
      let sub_L400_336 := yosysSub false false 9 ((BitVec.append (BitVec.ofNat 1 0) (or_L388_328) : BitVec 9)) ((BitVec.append (BitVec.ofNat 1 0) (or_L391_329) : BitVec 9))
      let ne_L407_342 := yosysNe false false 1 ((slice or_L388_328 0 2)) ((slice or_L391_329 0 2))
      let not_L408_343 := yosysNot false 1 (ne_L407_342)
      let so_near_path_mods_0_io_out_a_lt_b := NearPath.out_io_out_a_lt_b FADD.init.module_.fadd_s1.near_path_mods_0
        { io_in_a_sig := (BitVec.append (reduce_or_L371_310) ((slice a 0 23)) : BitVec 24),
          io_in_b_sig := (BitVec.append (reduce_or_L379_319) ((slice b 0 23)) : BitVec 24),
          io_in_need_shift_b := ne_L493_371 }
      let and_L408_344 := yosysAnd false false 1 (not_L408_343) (so_near_path_mods_0_io_out_a_lt_b)
      let or_L408_345 := yosysOr false false 1 ((slice sub_L400_336 8 1)) (and_L408_344)
      yosysMux x0 x1 or_L408_345 = if swap then x1 else x0 := by
    intro w x0 x1
    have hcond :
        (let reduce_or_L371_310 := yosysReduceOr 1 ((slice a 23 8))
         let reduce_or_L379_319 := yosysReduceOr 1 ((slice b 23 8))
         let not_L374_313 := yosysNot false 1 (reduce_or_L371_310)
         let or_L388_328 := yosysOr false false 8 ((slice a 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (not_L374_313) : BitVec 8))
         let not_L382_322 := yosysNot false 1 (reduce_or_L379_319)
         let or_L391_329 := yosysOr false false 8 ((slice b 23 8)) ((BitVec.append (BitVec.ofNat 7 0) (not_L382_322) : BitVec 8))
         let ne_L493_371 := yosysNe false false 1 ((slice or_L388_328 0 2)) ((slice or_L391_329 0 2))
         let sub_L400_336 := yosysSub false false 9 ((BitVec.append (BitVec.ofNat 1 0) (or_L388_328) : BitVec 9)) ((BitVec.append (BitVec.ofNat 1 0) (or_L391_329) : BitVec 9))
         let ne_L407_342 := yosysNe false false 1 ((slice or_L388_328 0 2)) ((slice or_L391_329 0 2))
         let not_L408_343 := yosysNot false 1 (ne_L407_342)
         let so_near_path_mods_0_io_out_a_lt_b := NearPath.out_io_out_a_lt_b FADD.init.module_.fadd_s1.near_path_mods_0
           { io_in_a_sig := (BitVec.append (reduce_or_L371_310) ((slice a 0 23)) : BitVec 24),
             io_in_b_sig := (BitVec.append (reduce_or_L379_319) ((slice b 0 23)) : BitVec 24),
             io_in_need_shift_b := ne_L493_371 }
         let and_L408_344 := yosysAnd false false 1 (not_L408_343) (so_near_path_mods_0_io_out_a_lt_b)
         yosysOr false false 1 ((slice sub_L400_336 8 1)) (and_L408_344)) =
        (if swap then 1#1 else 0#1) := by
      clear diff25 isZero normSig normExp hbigExp_ne0 hge
      simp only [nearpath_a_lt_b_eq_spec]
      simp [-BitVec.ushiftRight_eq', swap, aExpLtB, aLtB, expNeq, expA, expB, sigA, sigB,
        expA_raw, expB_raw, fracA, fracB, bne,
        yosysReduceOr, yosysNot, yosysOr, yosysNe, yosysSub, yosysAnd, slice, ext, ofBool, Nat.max_def]
      bv_decide
    dsimp only
    rw [hcond]
    by_cases hsw : swap <;> simp [hsw, yosysMux]
  have heA : yosysOr false false 8 ((slice a 23 8))
      ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice a 23 8)))) : BitVec 8)) = expA := by
    clear diff25 isZero normSig normExp hbigExp_ne0 hge hmux_eq
    simp [expA, expA_raw, yosysOr, yosysNot, yosysReduceOr, slice, ext, ofBool, Nat.max_def]; bv_decide
  have heB : yosysOr false false 8 ((slice b 23 8))
      ((BitVec.append (BitVec.ofNat 7 0) (yosysNot false 1 (yosysReduceOr 1 ((slice b 23 8)))) : BitVec 8)) = expB := by
    clear diff25 isZero normSig normExp hbigExp_ne0 hge hmux_eq heA
    simp [expB, expB_raw, yosysOr, yosysNot, yosysReduceOr, slice, ext, ofBool, Nat.max_def]; bv_decide
  have hsA : (BitVec.append (yosysReduceOr 1 ((slice a 23 8))) ((slice a 0 23)) : BitVec 24) = sigA := by
    clear diff25 isZero normSig normExp hbigExp_ne0 hge hmux_eq heA heB
    simp [sigA, expA_raw, fracA, yosysReduceOr, slice, ext, ofBool, Nat.max_def]
  have hsB : (BitVec.append (yosysReduceOr 1 ((slice b 23 8))) ((slice b 0 23)) : BitVec 24) = sigB := by
    clear diff25 isZero normSig normExp hbigExp_ne0 hge hmux_eq heA heB hsA
    simp [sigB, expB_raw, fracB, yosysReduceOr, slice, ext, ofBool, Nat.max_def]
  have hne : yosysNe false false 1 ((slice expA 0 2)) ((slice expB 0 2)) = needShift := by
    clear diff25 isZero normSig normExp hbigExp_ne0 hge hmux_eq heA heB hsA hsB
    simp [needShift, expNeq, expA, expB, expA_raw, expB_raw, bne, yosysNe, slice, ext, ofBool, Nat.max_def]
    bv_decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FCMA_ADD_s1.out_io_out_near_path_out_sign
    dsimp only
    rw [hmux_eq]
    simp only [heA, heB, hsA, hsB, hne]
    by_cases hsw : swap <;> simp only [bigSign, bigSig, smallSig, hsw, ↓reduceIte] at hge ⊢
    · exact nearpath_result_sign_eq_spec FADD.init.module_.fadd_s1.near_path_mods_1
        { io_in_a_sig := sigB, io_in_a_sign := slice b 31 1, io_in_b_sig := sigA,
          io_in_b_sign := slice a 31 1, io_in_need_shift_b := needShift } hge
    · exact nearpath_result_sign_eq_spec FADD.init.module_.fadd_s1.near_path_mods_0
        { io_in_a_sig := sigA, io_in_a_sign := slice a 31 1, io_in_b_sig := sigB,
          io_in_b_sign := slice b 31 1, io_in_need_shift_b := needShift } hge
  · unfold FCMA_ADD_s1.out_io_out_near_path_sig_is_zero
    dsimp only
    rw [hmux_eq]
    simp only [heA, heB, hsA, hsB, hne]
    by_cases hsw : swap <;> simp only [isZero, diff25, bigSig, smallSig, hsw, ↓reduceIte] at hge ⊢
    · exact nearpath_sig_is_zero_eq_spec FADD.init.module_.fadd_s1.near_path_mods_1
        { io_in_a_sig := sigB, io_in_b_sig := sigA, io_in_need_shift_b := needShift } hge
    · exact nearpath_sig_is_zero_eq_spec FADD.init.module_.fadd_s1.near_path_mods_0
        { io_in_a_sig := sigA, io_in_b_sig := sigB, io_in_need_shift_b := needShift } hge
  · dsimp only
    unfold FCMA_ADD_s1.out_io_out_near_path_sig_raw FCMA_ADD_s1.out_io_out_near_path_lzc
      FCMA_ADD_s1.out_io_out_near_path_lza_error
    dsimp only
    rw [hmux_eq, hmux_eq, hmux_eq]
    simp only [heA, heB, hsA, hsB, hne]
    by_cases hsw : swap <;> simp only [normSig, bigExp, bigSig, smallSig, hsw, ↓reduceIte] at hbigExp_ne0 hge ⊢
    · have hsr :
          NearPath.out_io_out_sig_raw FADD.init.module_.fadd_s1.near_path_mods_1
            { io_in_a_sig := sigB, io_in_b_sig := sigA, io_in_need_shift_b := needShift } =
          NearPath.out_io_out_sig_raw FADD.init.module_.fadd_s1.near_path_mods_1
            { io_in_a_exp := expB, io_in_a_sig := sigB, io_in_b_sig := sigA, io_in_need_shift_b := needShift } := by
        rw [nearpath_sig_raw_eq_spec, nearpath_sig_raw_eq_spec]
      rw [hsr]
      exact nearpath_norm_sig_eq_spec FADD.init.module_.fadd_s1.near_path_mods_1
        { io_in_a_exp := expB, io_in_a_sig := sigB, io_in_b_sig := sigA, io_in_need_shift_b := needShift }
        hbigExp_ne0 hge
    · have hsr :
          NearPath.out_io_out_sig_raw FADD.init.module_.fadd_s1.near_path_mods_0
            { io_in_a_sig := sigA, io_in_b_sig := sigB, io_in_need_shift_b := needShift } =
          NearPath.out_io_out_sig_raw FADD.init.module_.fadd_s1.near_path_mods_0
            { io_in_a_exp := expA, io_in_a_sig := sigA, io_in_b_sig := sigB, io_in_need_shift_b := needShift } := by
        rw [nearpath_sig_raw_eq_spec, nearpath_sig_raw_eq_spec]
      rw [hsr]
      exact nearpath_norm_sig_eq_spec FADD.init.module_.fadd_s1.near_path_mods_0
        { io_in_a_exp := expA, io_in_a_sig := sigA, io_in_b_sig := sigB, io_in_need_shift_b := needShift }
        hbigExp_ne0 hge
  · dsimp only
    unfold FCMA_ADD_s1.out_io_out_near_path_out_exp FCMA_ADD_s1.out_io_out_near_path_lzc
      FCMA_ADD_s1.out_io_out_near_path_lza_error FCMA_ADD_s1.out_io_out_near_path_int_bit
    dsimp only
    rw [hmux_eq, hmux_eq, hmux_eq, hmux_eq]
    simp only [heA, heB, hsA, hsB, hne, NearPath.out_io_out_result_exp]
    by_cases hsw : swap <;> simp only [normExp, bigExp, bigSig, smallSig, hsw, ↓reduceIte] at hbigExp_ne0 hge ⊢
    · exact nearpath_norm_exp_eq_spec FADD.init.module_.fadd_s1.near_path_mods_1
        { io_in_a_exp := expB, io_in_a_sig := sigB, io_in_b_sig := sigA, io_in_need_shift_b := needShift }
        hbigExp_ne0 hge
    · exact nearpath_norm_exp_eq_spec FADD.init.module_.fadd_s1.near_path_mods_0
        { io_in_a_exp := expA, io_in_a_sig := sigA, io_in_b_sig := sigB, io_in_need_shift_b := needShift }
        hbigExp_ne0 hge

private theorem duv_eq_ir1_near (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsel :
      let signA := a.extractLsb' 31 1
      let expA_raw := a.extractLsb' 23 8
      let signB := b.extractLsb' 31 1
      let expB_raw := b.extractLsb' 23 8
      let effSub := signA != signB
      let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
      let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      ((!effSub) || BitVec.ult 1#8 expDiff) = false) :
    DuvWrapper.duv_eval { a := a, b := b, rm := rm } = nearPath a b rm := by
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
  let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
  let sigA : BitVec 24 := (if expA_raw == 0#8 then 0#1 else 1#1) ++ fracA
  let sigB : BitVec 24 := (if expB_raw == 0#8 then 0#1 else 1#1) ++ fracB
  let expNeq := expA != expB
  let aExpLtB := (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1
  let aLtB := (!expNeq) && BitVec.ult (sigA ++ 0#1) (sigB ++ 0#1)
  let swap := aExpLtB || aLtB
  let bigSign := if swap then signB else signA
  let bigExp := if swap then expB else expA
  let bigSig := if swap then sigB else sigA
  let smallSig := if swap then sigA else sigB
  let needShift : BitVec 1 := if expNeq then 1#1 else 0#1
  let diff25 := nearDiff25 bigSig smallSig needShift
  let isZero := diff25 == 0#25
  let normSig := nearNormSigSpec bigExp bigSig smallSig needShift
  let normExp := nearNormExpSpec bigExp bigSig smallSig needShift
  have hsv : FCMA_ADD_s1.out_io_out_special_case_valid FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 0#1 := by rw [s1_special_valid_eq, if_neg (by simp [hsp])]
  have hsf : FCMA_ADD_s1.out_io_out_sel_far_path FADD.init.module_.fadd_s1
      { io_a := a, io_b := b } = 0#1 := by
    rw [s1_sel_far_eq]; dsimp only; exact if_neg (Bool.eq_false_iff.mp hsel)
  have hz_sig : isZero = true → normSig = 0#25 := by
    intro h; clear hsv hsf; simp only [isZero, diff25, normSig, nearNormSigSpec, nearDiff25, clz25Spec] at h ⊢; bv_decide
  have hz_exp : isZero = true → normExp = 0#8 := by
    intro h; clear hsv hsf; simp only [isZero, diff25, normExp, nearNormExpSpec, nearNormSigSpec, nearDiff25, clz25Spec] at h ⊢; bv_decide
  have hne_top : normSig.extractLsb' 24 1 == 0#1 → normExp = 0#8 := by
    intro h; simp only [normExp, nearNormExpSpec, normSig, h, ↓reduceIte]
  have hne_lt : BitVec.ult normExp 0xFF#8 = true := by
    clear hsv hsf; simp only [normExp, nearNormExpSpec, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide
  have hne_ovf : (BitVec.ult normExp 0xFE#8 || normSig.extractLsb' 1 23 != BitVec.allOnes 23) = true := by
    clear hsv hsf; simp only [normExp, nearNormExpSpec, normSig, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide
  have hne_tiny : (normExp == 0#8) = (normSig.extractLsb' 24 1 == 0#1) := by
    clear hsv hsf; simp only [normExp, nearNormExpSpec, normSig, nearNormSigSpec, nearDiff25, clz25Spec]; bv_decide
  obtain ⟨hnsign, hnz, hnsig, hnexp⟩ := s1_near_outputs_eq a b hsp hsel
  have hres : FCMA_ADD.out_io_result FADD.init.module_ { io_a := a, io_b := b, io_rm := rm } =
      (s2NearSpec bigSign normSig normExp isZero rm).result := by
    unfold FCMA_ADD.out_io_result
    dsimp only
    have h := s2_near_result FADD.init.module_.fadd_s2
      { io_in_far_exp_a_vec_0 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_0 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_exp_a_vec_1 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_1 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_exp_a_vec_2 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_2 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_path_mul_of := FCMA_ADD_s1.out_io_out_far_path_mul_of FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_path_out_sign := FCMA_ADD_s1.out_io_out_far_path_out_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_sig_a := FCMA_ADD_s1.out_io_out_far_sig_a FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_sig_b := FCMA_ADD_s1.out_io_out_far_sig_b FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_int_bit := FCMA_ADD_s1.out_io_out_near_path_int_bit FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_lza_error := FCMA_ADD_s1.out_io_out_near_path_lza_error FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_lzc := FCMA_ADD_s1.out_io_out_near_path_lzc FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_out_exp := FCMA_ADD_s1.out_io_out_near_path_out_exp FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_out_sign := FCMA_ADD_s1.out_io_out_near_path_out_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_sig_is_zero := FCMA_ADD_s1.out_io_out_near_path_sig_is_zero FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_sig_raw := FCMA_ADD_s1.out_io_out_near_path_sig_raw FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_rm := FCMA_ADD_s1.out_io_out_rm FADD.init.module_.fadd_s1 { io_rm := rm },
        io_in_sel_far_path := FCMA_ADD_s1.out_io_out_sel_far_path FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_small_add := FCMA_ADD_s1.out_io_out_small_add FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_special_case_bits_inf_sign := FCMA_ADD_s1.out_io_out_special_case_bits_inf_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_special_case_bits_nan := FCMA_ADD_s1.out_io_out_special_case_bits_nan FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_special_case_valid := FCMA_ADD_s1.out_io_out_special_case_valid FADD.init.module_.fadd_s1 { io_a := a, io_b := b } }
      normSig normExp isZero hrm hsv hsf hnsig hnexp hnz hz_sig hz_exp hne_top hne_ovf hne_lt
    rw [h, hnsign, FCMA_ADD_s1.out_io_out_rm]
  have hflg : FCMA_ADD.out_io_fflags FADD.init.module_ { io_a := a, io_b := b, io_rm := rm } =
      (s2NearSpec bigSign normSig normExp isZero rm).fflags := by
    unfold FCMA_ADD.out_io_fflags
    dsimp only
    have h := s2_near_fflags FADD.init.module_.fadd_s2
      { io_in_far_exp_a_vec_0 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_0 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_exp_a_vec_1 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_1 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_exp_a_vec_2 := FCMA_ADD_s1.out_io_out_far_exp_a_vec_2 FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_path_mul_of := FCMA_ADD_s1.out_io_out_far_path_mul_of FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_path_out_sign := FCMA_ADD_s1.out_io_out_far_path_out_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_sig_a := FCMA_ADD_s1.out_io_out_far_sig_a FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_far_sig_b := FCMA_ADD_s1.out_io_out_far_sig_b FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_int_bit := FCMA_ADD_s1.out_io_out_near_path_int_bit FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_lza_error := FCMA_ADD_s1.out_io_out_near_path_lza_error FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_lzc := FCMA_ADD_s1.out_io_out_near_path_lzc FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_out_exp := FCMA_ADD_s1.out_io_out_near_path_out_exp FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_out_sign := FCMA_ADD_s1.out_io_out_near_path_out_sign FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_near_path_sig_raw := FCMA_ADD_s1.out_io_out_near_path_sig_raw FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_rm := FCMA_ADD_s1.out_io_out_rm FADD.init.module_.fadd_s1 { io_rm := rm },
        io_in_sel_far_path := FCMA_ADD_s1.out_io_out_sel_far_path FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_small_add := FCMA_ADD_s1.out_io_out_small_add FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_special_case_bits_iv := FCMA_ADD_s1.out_io_out_special_case_bits_iv FADD.init.module_.fadd_s1 { io_a := a, io_b := b },
        io_in_special_case_valid := FCMA_ADD_s1.out_io_out_special_case_valid FADD.init.module_.fadd_s1 { io_a := a, io_b := b } }
      normSig normExp isZero hrm hsv hsf hnsig hnexp hz_sig hz_exp hne_top hne_ovf hne_lt hne_tiny
    rw [h, hnsign, FCMA_ADD_s1.out_io_out_rm]
  unfold DuvWrapper.duv_eval FADD.outputs
  dsimp only
  rw [hres, hflg]
  have heta : ∀ (o : Output), ({ result := o.result, fflags := o.fflags } : Output) = o := by
    intro o; cases o; rfl
  rw [heta (s2NearSpec bigSign normSig normExp isZero rm)]
  exact duv_near_s2_eq_ir1 a b rm

-- ---------------------------------------------------------------------------
-- 4. Top-level `DUV ≡ IR1` Theorem
-- ---------------------------------------------------------------------------

theorem duv_eq_ir1 (inp : Input) (hpre : inp.rm.toNat < 5) :
    DuvWrapper.duv_eval inp = IR1.eval inp := by
  cases inp with
  | mk a b rm =>
    have hrm : rm < 5#3 := BitVec.lt_def.mpr hpre
    unfold IR1.eval
    dsimp only
    by_cases hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = true
    · rw [if_pos hsp]
      exact duv_eq_ir1_special a b rm hsp
    · have hspF : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false :=
        Bool.eq_false_iff.mpr hsp
      rw [if_neg hsp]
      by_cases hsel :
          (let signA := a.extractLsb' 31 1
           let expA_raw := a.extractLsb' 23 8
           let signB := b.extractLsb' 31 1
           let expB_raw := b.extractLsb' 23 8
           let effSub := signA != signB
           let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
           let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
           let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
           let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
           let expDiff : BitVec 8 :=
             if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
           (!effSub) || BitVec.ult 1#8 expDiff) = true
      · rw [if_pos hsel]
        exact duv_eq_ir1_far a b rm hrm hspF hsel
      · have hselF :
            (let signA := a.extractLsb' 31 1
             let expA_raw := a.extractLsb' 23 8
             let signB := b.extractLsb' 31 1
             let expB_raw := b.extractLsb' 23 8
             let effSub := signA != signB
             let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
             let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
             let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
             let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
             let expDiff : BitVec 8 :=
               if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
             (!effSub) || BitVec.ult 1#8 expDiff) = false := Bool.eq_false_iff.mpr hsel
        rw [if_neg hsel]
        exact duv_eq_ir1_near a b rm hrm hspF hselF

end TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1

#print axioms TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1.duv_eq_ir1
