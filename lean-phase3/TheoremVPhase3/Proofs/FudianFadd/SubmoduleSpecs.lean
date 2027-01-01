import Std.Tactic.BVDecide
import TheoremVPhase3.Generated.FudianFadd

/-!
# Hierarchical Submodule Specifications for XiangShan Fudian `FADD(8, 24)`

Kernel-checked `bv_decide` specifications for each leaf submodule of Fudian `FADD`
(`CLZ`, `ShiftRightJam`, `RoundingUnit`, `TininessRounder`, `FarPath`).
Used to rewrite `FudianFadd` hierarchically without exponential cone duplication.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

open TheoremV.RTL
open TheoremVPhase3.Generated.FudianFadd

-- ---------------------------------------------------------------------------
-- 1. CLZ (25-bit leading-zero counter, clamped at 24 for zero input)
-- ---------------------------------------------------------------------------

def clz25Spec (x : BitVec 25) : BitVec 5 :=
  if x == 0#25 then 24#5 else BitVec.truncate 5 (BitVec.clz x)

theorem clz_out_eq_spec (st : CLZ.State) (x : BitVec 25) :
    CLZ.out_io_out st { io_in := x } = clz25Spec x := by
  simp [CLZ.out_io_out, clz25Spec, yosysMux, slice]
  bv_decide

-- ---------------------------------------------------------------------------
-- 2. ShiftRightJam (26-bit right shift with sticky bit)
-- ---------------------------------------------------------------------------

def shiftRightJam26Out (x : BitVec 26) (shamt : BitVec 8) : BitVec 26 :=
  if BitVec.ult 26#8 shamt then 0#26 else x >>> shamt

def shiftRightJam26Sticky (x : BitVec 26) (shamt : BitVec 8) : BitVec 1 :=
  if BitVec.ult 26#8 shamt then
    if x != 0#26 then 1#1 else 0#1
  else
    let sh5 : BitVec 5 := shamt.extractLsb' 0 5
    let mask : BitVec 26 := BitVec.extractLsb' 0 26 ((1#32 <<< sh5) - 1#32)
    if (x &&& mask) != 0#26 then 1#1 else 0#1

theorem srj_out_eq_spec (st : ShiftRightJam.State) (x : BitVec 26) (sh : BitVec 8) :
    ShiftRightJam.out_io_out st { io_in := x, io_shamt := sh } = shiftRightJam26Out x sh := by
  simp [ShiftRightJam.out_io_out, shiftRightJam26Out, yosysShr, yosysGt, yosysMux,
    ext, ofBool, Nat.max_def]
  bv_decide

theorem srj_sticky_eq_spec (st : ShiftRightJam.State) (x : BitVec 26) (sh : BitVec 8) :
    ShiftRightJam.out_io_sticky st { io_in := x, io_shamt := sh } = shiftRightJam26Sticky x sh := by
  simp only [ShiftRightJam.out_io_sticky, shiftRightJam26Sticky,
    yosysShl, yosysSub, yosysGt, yosysMux, yosysOr, yosysAnd, yosysReduceOr,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

-- ---------------------------------------------------------------------------
-- 3. RoundingUnit (5 RISC-V IEEE-754 rounding modes)
-- ---------------------------------------------------------------------------

def roundUpSpec (rm : BitVec 3) (sign lsb r s : BitVec 1) : BitVec 1 :=
  let inexact := r ||| s
  if rm == 0#3 then r &&& (s ||| lsb)
  else if rm == 1#3 then 0#1
  else if rm == 2#3 then inexact &&& sign
  else if rm == 3#3 then inexact &&& (~~~sign)
  else if rm == 4#3 then r
  else 0#1

theorem rounding_inexact_eq_spec (st : RoundingUnit.State) (x : BitVec 23) (rm : BitVec 3)
    (r sgn s : BitVec 1) :
    RoundingUnit.out_io_inexact st
      { io_in := x, io_rm := rm, io_roundIn := r, io_signIn := sgn, io_stickyIn := s } =
    (r ||| s) := by
  simp [RoundingUnit.out_io_inexact, yosysOr, ext]

theorem rounding_cout_eq_spec (st : RoundingUnit.State) (x : BitVec 23) (rm : BitVec 3)
    (r sgn s : BitVec 1) (hrm : rm < 5#3) :
    RoundingUnit.out_io_cout st
      { io_in := x, io_rm := rm, io_roundIn := r, io_signIn := sgn, io_stickyIn := s } =
    (roundUpSpec rm sgn (x.extractLsb' 0 1) r s &&& (if x == BitVec.allOnes 23 then 1#1 else 0#1)) := by
  simp [RoundingUnit.out_io_cout, roundUpSpec,
    yosysLogicNot, yosysAnd, yosysNot, yosysOr, yosysEq, yosysMux, yosysReduceAnd,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

theorem rounding_out_eq_spec (st : RoundingUnit.State) (x : BitVec 23) (rm : BitVec 3)
    (r sgn s : BitVec 1) (hrm : rm < 5#3) :
    RoundingUnit.out_io_out st
      { io_in := x, io_rm := rm, io_roundIn := r, io_signIn := sgn, io_stickyIn := s } =
    (if roundUpSpec rm sgn (x.extractLsb' 0 1) r s == 1#1 then x + 1#23 else x) := by
  simp only [RoundingUnit.out_io_out, roundUpSpec,
    yosysLogicNot, yosysAnd, yosysNot, yosysOr, yosysEq, yosysMux, yosysAdd,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

-- ---------------------------------------------------------------------------
-- 4. TininessRounder (tininess detected AFTER rounding per RISC-V spec)
-- ---------------------------------------------------------------------------

def tininessAfterRoundingSpec (sig : BitVec 27) (sign : BitVec 1) (rm : BitVec 3) : BitVec 1 :=
  let top2 := sig.extractLsb' 25 2
  let frac := sig.extractLsb' 2 23
  let r := sig.extractLsb' 1 1
  let s := sig.extractLsb' 0 1
  let cout := roundUpSpec rm sign (frac.extractLsb' 0 1) r s &&& (if frac == BitVec.allOnes 23 then 1#1 else 0#1)
  if top2 == 0#2 then 1#1
  else if top2 == 1#2 && cout == 0#1 then 1#1
  else 0#1

theorem tininess_eq_spec (st : TininessRounder.State) (sig : BitVec 27) (sign : BitVec 1)
    (rm : BitVec 3) (hrm : rm < 5#3) :
    TininessRounder.out_io_tininess st { io_in_sig := sig, io_in_sign := sign, io_rm := rm } =
    tininessAfterRoundingSpec sig sign rm := by
  rw [TininessRounder.out_io_tininess, rounding_cout_eq_spec _ _ _ _ _ _ hrm]
  simp [tininessAfterRoundingSpec, yosysLogicNot, yosysEq, yosysNot, yosysAnd, yosysOr,
    slice, ext, ofBool, Nat.max_def]
  bv_decide

-- ---------------------------------------------------------------------------
-- 5. FarPath (using ShiftRightJam spec lemmas)
-- ---------------------------------------------------------------------------

def farPathSigBSpec (b_sig : BitVec 24) (expDiff : BitVec 8) (effSub : BitVec 1) : BitVec 28 :=
  let b26 : BitVec 26 := BitVec.append b_sig 0#2
  let main := shiftRightJam26Out b26 expDiff
  let sticky := shiftRightJam26Sticky b26 expDiff
  let raw : BitVec 28 := BitVec.append (BitVec.append 0#1 main : BitVec 27) sticky
  let inv := if effSub == 1#1 then ~~~raw else raw
  inv + BitVec.zeroExtend 28 effSub

theorem farpath_sig_b_eq_spec (st : FarPath.State) (inp : FarPath.Input) :
    FarPath.out_io_out_sig_b st inp = farPathSigBSpec inp.io_in_b_sig inp.io_in_expDiff inp.io_in_effSub := by
  unfold FarPath.out_io_out_sig_b farPathSigBSpec
  rw [srj_out_eq_spec, srj_sticky_eq_spec]
  simp only [yosysNot, yosysMux, yosysAdd, ext]
  bv_decide

end TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.clz_out_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.srj_out_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.srj_sticky_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.rounding_cout_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.rounding_out_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.tininess_eq_spec
#print axioms TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs.farpath_sig_b_eq_spec
