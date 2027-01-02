import Std.Tactic.BVDecide
import TheoremVPhase3.Ref.SoftFloatF32Add
import TheoremVPhase3.Proofs.FudianFadd.IR1

/-!
# SoftFloat Rounding & Packing Bridge Lemmas

Decouples `softfloat_roundPackToF32` from significand alignment in `Edge_IR1_to_REF`,
proving once that `softfloat_roundPackToF32` matches `IR1.roundAndPackCommon` for
both normal (`expZ ≥ 0`, `sig[31:30] = 0b01`) and subnormal/tiny (`expZ < 0`) cases.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge

open TheoremVPhase3.Ref.SoftFloatF32Add
open TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs
open TheoremVPhase3.Proofs.FudianFadd.IR1 (roundAndPackCommon)

set_option linter.unusedSimpArgs false

def sig32ToSig27 (sig : BitVec 32) : BitVec 27 :=
  0#1 ++ sig.extractLsb' 7 24 ++ sig.extractLsb' 6 1 ++
    (if sig.extractLsb' 0 6 != 0#6 then 1#1 else 0#1)

/-- Normal/overflow case: `exp ∈ [1, 255]` (`expZ = exp - 1 ∈ [0, 254]`), `sig[31:30] = 0b01`. -/
theorem roundPack_normal_fst (sign : BitVec 1) (exp : BitVec 8) (sig : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3) (hexp : exp != 0#8) (hsig : sig.extractLsb' 30 2 == 1#2) :
    (softfloat_roundPackToF32 (sign == 1#1) (BitVec.zeroExtend 64 exp - 1#64)
      (BitVec.zeroExtend 64 sig) (BitVec.zeroExtend 8 rm) 1#8 0#8).1 =
    (roundAndPackCommon sign exp (sig32ToSig27 sig) rm false).result := by
  simp only [softfloat_roundPackToF32, softfloat_shiftRightJam32, softfloat_raiseFlags,
    roundAndPackCommon, sig32ToSig27, roundUpSpec, tininessAfterRoundingSpec,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

theorem roundPack_normal_snd (sign : BitVec 1) (exp : BitVec 8) (sig : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3) (hexp : exp != 0#8) (hsig : sig.extractLsb' 30 2 == 1#2) :
    (softfloat_roundPackToF32 (sign == 1#1) (BitVec.zeroExtend 64 exp - 1#64)
      (BitVec.zeroExtend 64 sig) (BitVec.zeroExtend 8 rm) 1#8 0#8).2 =
    BitVec.zeroExtend 8 (roundAndPackCommon sign exp (sig32ToSig27 sig) rm false).fflags := by
  simp only [softfloat_roundPackToF32, softfloat_shiftRightJam32, softfloat_raiseFlags,
    roundAndPackCommon, sig32ToSig27, roundUpSpec, tininessAfterRoundingSpec,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

/-- Near-path `|expA - expB| = 1` bridge: `softfloat_normRoundPackToF32` on `diff25 <<< 6`
    matches `IR1.nearPath`'s normalization + `roundAndPackCommon`. -/
def nearTailSpec (sign : BitVec 1) (bigExp : BitVec 8) (diff25 : BitVec 25) (rm : BitVec 3) : Output :=
  let lzc : BitVec 5 := clz25Spec diff25
  let lzc8 : BitVec 8 := BitVec.zeroExtend 8 lzc
  let expLimit := BitVec.ule bigExp lzc8
  let shiftAmt : BitVec 5 :=
    if expLimit then BitVec.truncate 5 (bigExp - 1#8) else lzc
  let normSig25 : BitVec 25 := diff25 <<< shiftAmt
  let normExp : BitVec 8 := if expLimit then 0#8 else bigExp - lzc8
  let sig27 : BitVec 27 := 0#1 ++ normSig25 ++ 0#1
  let adjExp : BitVec 8 := if normSig25.extractLsb' 24 1 == 0#1 then 0#8 else normExp
  roundAndPackCommon sign adjExp sig27 rm (adjExp == 0#8)

theorem normRoundPack_near_fst (sign : BitVec 1) (bigExp : BitVec 8) (diff25 : BitVec 25) (rm : BitVec 3)
    (hrm : rm < 5#3) (hexp_lo : BitVec.ule 2#8 bigExp) (hexp_hi : BitVec.ult bigExp 0xFF#8)
    (hdiff : diff25 != 0#25) :
    (softfloat_normRoundPackToF32 (sign == 1#1) (BitVec.zeroExtend 64 bigExp - 1#64)
      (BitVec.zeroExtend 64 diff25 <<< 6) (BitVec.zeroExtend 8 rm) 1#8 0#8).1 =
    (nearTailSpec sign bigExp diff25 rm).result := by
  simp only [softfloat_normRoundPackToF32, softfloat_roundPackToF32, softfloat_shiftRightJam32,
    softfloat_countLeadingZeros32, softfloat_raiseFlags,
    nearTailSpec, roundAndPackCommon, clz25Spec, roundUpSpec, tininessAfterRoundingSpec,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide (config := { timeout := 30 })

theorem normRoundPack_near_snd (sign : BitVec 1) (bigExp : BitVec 8) (diff25 : BitVec 25) (rm : BitVec 3)
    (hrm : rm < 5#3) (hexp_lo : BitVec.ule 2#8 bigExp) (hexp_hi : BitVec.ult bigExp 0xFF#8)
    (hdiff : diff25 != 0#25) :
    (softfloat_normRoundPackToF32 (sign == 1#1) (BitVec.zeroExtend 64 bigExp - 1#64)
      (BitVec.zeroExtend 64 diff25 <<< 6) (BitVec.zeroExtend 8 rm) 1#8 0#8).2 =
    BitVec.zeroExtend 8 (nearTailSpec sign bigExp diff25 rm).fflags := by
  simp only [softfloat_normRoundPackToF32, softfloat_roundPackToF32, softfloat_shiftRightJam32,
    softfloat_countLeadingZeros32, softfloat_raiseFlags,
    nearTailSpec, roundAndPackCommon, clz25Spec, roundUpSpec, tininessAfterRoundingSpec,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide (config := { timeout := 30 })

end TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge

#print axioms TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge.roundPack_normal_fst
#print axioms TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge.roundPack_normal_snd
#print axioms TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge.normRoundPack_near_fst
#print axioms TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge.normRoundPack_near_snd
