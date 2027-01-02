import Std.Tactic.BVDecide
import TheoremVPhase3.Generated.FudianFmul

/-!
# Hierarchical Submodule Specifications for XiangShan Fudian `FMUL(8, 24)`

Kernel-checked specifications for every leaf submodule of Fudian `FMUL`:
1. `C22`, `C32`, `C53` compressor arithmetic conservation invariants (used for the
   algebraic proof of `Multiplier` without SAT bit-blasting).
2. `CLZ` (50-bit leading-zero counter clamped at 49).
3. `RoundingUnit` (5 RISC-V IEEE-754 rounding modes).
4. `TininessRounder` (tininess detected AFTER rounding per RISC-V spec).
-/

namespace TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs

open TheoremV.RTL
open TheoremVPhase3.Generated.FudianFmul

-- ---------------------------------------------------------------------------
-- 1. Compressor Arithmetic Conservation Invariants (C22, C32, C53)
-- ---------------------------------------------------------------------------

theorem c22_arith (st : C22.State) (a b : BitVec 1) :
    (C22.out_io_out_0 st { io_in_0 := a, io_in_1 := b }).toNat +
    2 * (C22.out_io_out_1 st { io_in_0 := a, io_in_1 := b }).toNat =
    a.toNat + b.toNat := by
  cases st with | mk u => cases u; revert a b; decide

theorem c32_arith (st : C32.State) (a b c : BitVec 1) :
    (C32.out_io_out_0 st { io_in_0 := a, io_in_1 := b, io_in_2 := c }).toNat +
    2 * (C32.out_io_out_1 st { io_in_0 := a, io_in_1 := b, io_in_2 := c }).toNat =
    a.toNat + b.toNat + c.toNat := by
  cases st with | mk u => cases u; revert a b c; decide

theorem c53_arith (st : C53.State) (a b c d e : BitVec 1) :
    (C53.out_io_out_0 st { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }).toNat +
    2 * (C53.out_io_out_1 st { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }).toNat +
    2 * (C53.out_io_out_2 st { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }).toNat =
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by
  cases st with | mk u => cases u; revert a b c d e; decide

theorem c22_bv50 (a b : BitVec 1) :
    BitVec.zeroExtend 50 (C22.out_io_out_0 C22.init { io_in_0 := a, io_in_1 := b }) +
    2#50 * BitVec.zeroExtend 50 (C22.out_io_out_1 C22.init { io_in_0 := a, io_in_1 := b }) =
    BitVec.zeroExtend 50 a + BitVec.zeroExtend 50 b := by
  revert a b; decide

theorem c32_bv50 (a b c : BitVec 1) :
    BitVec.zeroExtend 50 (C32.out_io_out_0 C32.init { io_in_0 := a, io_in_1 := b, io_in_2 := c }) +
    2#50 * BitVec.zeroExtend 50 (C32.out_io_out_1 C32.init { io_in_0 := a, io_in_1 := b, io_in_2 := c }) =
    BitVec.zeroExtend 50 a + BitVec.zeroExtend 50 b + BitVec.zeroExtend 50 c := by
  revert a b c; decide

theorem c53_bv50 (a b c d e : BitVec 1) :
    BitVec.zeroExtend 50 (C53.out_io_out_0 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) +
    2#50 * BitVec.zeroExtend 50 (C53.out_io_out_1 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) +
    2#50 * BitVec.zeroExtend 50 (C53.out_io_out_2 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) =
    BitVec.zeroExtend 50 a + BitVec.zeroExtend 50 b + BitVec.zeroExtend 50 c +
    BitVec.zeroExtend 50 d + BitVec.zeroExtend 50 e := by
  revert a b c d e; decide

-- ---------------------------------------------------------------------------
-- 2. CLZ (50-bit leading-zero counter, clamped at 49 for zero input)
-- ---------------------------------------------------------------------------

def clz50Spec (x : BitVec 50) : BitVec 6 :=
  if x == 0#50 then 49#6 else BitVec.truncate 6 (BitVec.clz x)

theorem clz_out_eq_spec (st : CLZ.State) (x : BitVec 50) :
    CLZ.out_io_out st { io_in := x } = clz50Spec x := by
  simp [CLZ.out_io_out, clz50Spec, yosysMux, slice]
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

end TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs
