import Std.Tactic.BVDecide
import TheoremVPhase3.Ref.SoftFloatF32Add
import TheoremVPhase3.Proofs.FudianFadd.IR1
import TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge

/-!
# Edge Proof: `IR1 ≡ REF` for XiangShan Fudian `FADD(8, 24)`

Proves that the 3-path Speculated IR (`IR1.eval`) is bit-exact equivalent to
Berkeley SoftFloat 3e (`SoftFloatF32Add.eval`, `SPECIALIZE_TYPE=RISCV`,
tininess after rounding) for all valid RISC-V rounding modes (`inp.rm.toNat < 5`).

Decomposes cleanly across 4 mutually exclusive IEEE-754 paths and decouples
pre-rounding significand alignment from `softfloat_roundPackToF32` /
`softfloat_normRoundPackToF32` via `SoftFloatBridge`.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.Edge_IR1_to_REF

open TheoremVPhase3.Ref.SoftFloatF32Add
open TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs
open TheoremVPhase3.Proofs.FudianFadd.IR1 (specialPath farPath nearPath roundAndPackCommon)
open TheoremVPhase3.Proofs.FudianFadd.SoftFloatBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

private theorem roundPack_congr {s1 s2 : Bool} {e1 e2 sig1 sig2 : BitVec 64} {rm t f : BitVec 8}
    (hs : s1 = s2) (he : e1 = e2) (hsig : sig1 = sig2) :
    softfloat_roundPackToF32 s1 e1 sig1 rm t f = softfloat_roundPackToF32 s2 e2 sig2 rm t f := by
  subst hs he hsig; rfl

private theorem normRoundPack_congr {s1 s2 : Bool} {e1 e2 sig1 sig2 : BitVec 64} {rm t f : BitVec 8}
    (hs : s1 = s2) (he : e1 = e2) (hsig : sig1 = sig2) :
    softfloat_normRoundPackToF32 s1 e1 sig1 rm t f = softfloat_normRoundPackToF32 s2 e2 sig2 rm t f := by
  subst hs he hsig; rfl

-- ---------------------------------------------------------------------------
-- 1. Special path (`expA = 0xFF` or `expB = 0xFF`)
-- ---------------------------------------------------------------------------

private theorem case_special_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = true) :
    (specialPath a b).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  simp only [specialPath, TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_addMagsF32,
    softfloat_subMagsF32, softfloat_propagateNaNF32UI, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

private theorem case_special_fflags (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = true) :
    (specialPath a b).fflags = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).fflags := by
  simp only [specialPath, TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_addMagsF32,
    softfloat_subMagsF32, softfloat_propagateNaNF32UI, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

-- ---------------------------------------------------------------------------
-- 2. Effective addition (`signA = signB`)
-- ---------------------------------------------------------------------------

private theorem case_sameSign_eq_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true)
    (heq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = true) :
    (farPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  simp only [farPath, roundAndPackCommon, farPathSigBSpec, shiftRightJam26Out, shiftRightJam26Sticky,
    roundUpSpec, tininessAfterRoundingSpec,
    TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_addMagsF32, softfloat_roundPackToF32,
    softfloat_shiftRightJam32, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

/-- Pre-rounding extraction of `IR1.farPath` (`smallAdd = false`). -/
private def farPathPre (a b : BitVec 32) : BitVec 1 × BitVec 8 × BitVec 27 :=
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let expAZero := expA_raw == 0#8
  let expBZero := expB_raw == 0#8
  let effSub := signA != signB
  let expA : BitVec 8 := if expAZero then 1#8 else expA_raw
  let expB : BitVec 8 := if expBZero then 1#8 else expB_raw
  let sigA : BitVec 24 := (if expAZero then 0#1 else 1#1) ++ fracA
  let sigB : BitVec 24 := (if expBZero then 0#1 else 1#1) ++ fracB
  let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
  let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
  let needSwap := diffAB.extractLsb' 8 1 == 1#1
  let bigSign := if needSwap then signB else signA
  let bigExp := if needSwap then expB else expA
  let bigSig := if needSwap then sigB else sigA
  let smallSig := if needSwap then sigA else sigB
  let expDiff : BitVec 8 := if needSwap then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
  let adderA : BitVec 28 := 0#1 ++ bigSig ++ 0#3
  let adderB : BitVec 28 := farPathSigBSpec smallSig expDiff (if effSub then 1#1 else 0#1)
  let sum : BitVec 28 := adderA + adderB
  let cout := sum.extractLsb' 27 1 == 1#1
  let keep := sum.extractLsb' 26 2 == 1#2
  let sig27 : BitVec 27 :=
    if cout then
      0#1 ++ sum.extractLsb' 3 25 ++ (if sum.extractLsb' 0 3 != 0#3 then 1#1 else 0#1)
    else if keep then
      0#1 ++ sum.extractLsb' 2 25 ++ (if sum.extractLsb' 0 2 != 0#2 then 1#1 else 0#1)
    else
      0#1 ++ sum.extractLsb' 1 25 ++ sum.extractLsb' 0 1
  let farExp : BitVec 8 :=
    if cout then bigExp + 1#8
    else if keep then bigExp
    else bigExp - 1#8
  (bigSign, farExp, sig27)

private theorem farPath_eq_pre (a b : BitVec 32) (rm : BitVec 3)
    (hneq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false) :
    farPath a b rm =
    roundAndPackCommon (farPathPre a b).1 (farPathPre a b).2.1 (farPathPre a b).2.2 rm false := by
  have hsa : (a.extractLsb' 23 8 == 0#8 && b.extractLsb' 23 8 == 0#8) = false := by
    bv_decide
  simp only [farPath, farPathPre, hsa, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- Pre-rounding extraction of `softfloat_addMagsF32` when `expA ≠ expB`. -/
private def sfAddMagsNeqPre (a b : BitVec 32) : BitVec 1 × BitVec 8 × BitVec 32 :=
  let signZ := a.extractLsb' 31 1
  let expA := a.extractLsb' 23 8
  let expB := b.extractLsb' 23 8
  let sigA := BitVec.zeroExtend 32 (a.extractLsb' 0 23) <<< 6
  let sigB := BitVec.zeroExtend 32 (b.extractLsb' 0 23) <<< 6
  let (expZ, sigA', sigB') :=
    if BitVec.ult expA expB then
      let sA := sigA + (if expA != 0#8 then 0x20000000#32 else sigA)
      let sA' := softfloat_shiftRightJam32 sA (BitVec.zeroExtend 64 (expB - expA))
      (expB, sA', sigB)
    else
      let sB := sigB + (if expB != 0#8 then 0x20000000#32 else sigB)
      let sB' := softfloat_shiftRightJam32 sB (BitVec.zeroExtend 64 (expA - expB))
      (expA, sigA, sB')
  let sigZ := 0x20000000#32 + sigA' + sigB'
  if BitVec.ult sigZ 0x40000000#32 then
    (signZ, expZ, sigZ <<< 1)
  else
    (signZ, expZ + 1#8, sigZ)

private theorem sfAddMagsNeq_eq_roundPack (a b : BitVec 32) (rm : BitVec 3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true)
    (hneq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false) :
    f32_add a b (BitVec.zeroExtend 8 rm) 1#8 0#8 =
    softfloat_roundPackToF32 ((sfAddMagsNeqPre a b).1 == 1#1)
      (BitVec.zeroExtend 64 (sfAddMagsNeqPre a b).2.1 - 1#64)
      (BitVec.zeroExtend 64 (sfAddMagsNeqPre a b).2.2)
      (BitVec.zeroExtend 8 rm) 1#8 0#8 := by
  unfold f32_add softfloat_addMagsF32
  dsimp only
  rw [if_neg]
  · rw [if_neg]
    · cases hlt : BitVec.ult (a.extractLsb' 23 8) (b.extractLsb' 23 8)
      · rw [if_neg]
        · rw [if_neg]
          · by_cases hltZ : BitVec.ult (0x20000000#32 +
                (BitVec.zeroExtend 32 (a.extractLsb' 0 23) <<< 6) +
                softfloat_shiftRightJam32
                  ((BitVec.zeroExtend 32 (b.extractLsb' 0 23) <<< 6) +
                    if b.extractLsb' 23 8 != 0#8 then 0x20000000#32
                    else BitVec.zeroExtend 32 (b.extractLsb' 0 23) <<< 6)
                  (BitVec.zeroExtend 64 (a.extractLsb' 23 8 - b.extractLsb' 23 8))) 0x40000000#32
            · rw [if_pos]
              · simp only [sfAddMagsNeqPre, hlt, hltZ, ↓reduceIte, apply_ite Prod.fst, apply_ite Prod.snd]
                apply roundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢ <;> bv_decide
              · simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢; bv_decide
            · rw [if_neg]
              · simp only [sfAddMagsNeqPre, hlt, hltZ, ↓reduceIte, apply_ite Prod.fst, apply_ite Prod.snd]
                apply roundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢ <;> bv_decide
              · simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢; bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
        · simp only [BitVec.toNat_ofNat]; bv_decide
      · rw [if_pos]
        · rw [if_neg]
          · by_cases hltZ : BitVec.ult (0x20000000#32 +
                softfloat_shiftRightJam32
                  ((BitVec.zeroExtend 32 (a.extractLsb' 0 23) <<< 6) +
                    if a.extractLsb' 23 8 != 0#8 then 0x20000000#32
                    else BitVec.zeroExtend 32 (a.extractLsb' 0 23) <<< 6)
                  (BitVec.zeroExtend 64 (b.extractLsb' 23 8 - a.extractLsb' 23 8)) +
                (BitVec.zeroExtend 32 (b.extractLsb' 0 23) <<< 6)) 0x40000000#32
            · rw [if_pos]
              · simp only [sfAddMagsNeqPre, hlt, hltZ, ↓reduceIte, apply_ite Prod.fst, apply_ite Prod.snd]
                apply roundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢ <;> bv_decide
              · simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢; bv_decide
            · rw [if_neg]
              · simp only [sfAddMagsNeqPre, hlt, hltZ, ↓reduceIte, apply_ite Prod.fst, apply_ite Prod.snd]
                apply roundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢ <;> bv_decide
              · simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] at hltZ ⊢; bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
        · simp only [BitVec.toNat_ofNat]; bv_decide
    · simp only [BitVec.toNat_ofNat]; bv_decide
  · simp only [BitVec.toNat_ofNat]; bv_decide

private theorem farPathPre_eq_sfAddMagsNeqPre (a b : BitVec 32)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true)
    (hneq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false) :
    (farPathPre a b).1 = (sfAddMagsNeqPre a b).1 ∧
    (farPathPre a b).2.1 = (sfAddMagsNeqPre a b).2.1 ∧
    (farPathPre a b).2.2 = sig32ToSig27 (sfAddMagsNeqPre a b).2.2 ∧
    ((sfAddMagsNeqPre a b).2.1 != 0#8) = true ∧
    ((sfAddMagsNeqPre a b).2.2.extractLsb' 30 2 == 1#2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [farPathPre, sfAddMagsNeqPre, apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide
  · simp only [farPathPre, sfAddMagsNeqPre, farPathSigBSpec, shiftRightJam26Out,
      shiftRightJam26Sticky, softfloat_shiftRightJam32, BitVec.toNat_ofNat,
      apply_ite Prod.fst, apply_ite Prod.snd]
    bv_decide
  · simp only [farPathPre, sfAddMagsNeqPre, sig32ToSig27, farPathSigBSpec, shiftRightJam26Out,
      shiftRightJam26Sticky, softfloat_shiftRightJam32, BitVec.toNat_ofNat,
      apply_ite Prod.fst, apply_ite Prod.snd]
    bv_decide
  · simp only [sfAddMagsNeqPre, softfloat_shiftRightJam32, BitVec.toNat_ofNat,
      apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide
  · simp only [sfAddMagsNeqPre, softfloat_shiftRightJam32, BitVec.toNat_ofNat,
      apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide

private theorem case_sameSign_neq_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true)
    (hneq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false) :
    (farPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  rw [farPath_eq_pre a b rm hneq]
  simp only [TheoremVPhase3.Ref.SoftFloatF32Add.eval]
  rw [sfAddMagsNeq_eq_roundPack a b rm hsp hsign hneq]
  obtain ⟨hs, he, hsig, hexp, htop⟩ := farPathPre_eq_sfAddMagsNeqPre a b hsp hsign hneq
  rw [hs, he, hsig]
  exact (roundPack_normal_fst _ _ _ rm hrm hexp htop).symm

private theorem case_sameSign_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true) :
    (farPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  cases heq : (a.extractLsb' 23 8 == b.extractLsb' 23 8)
  · exact case_sameSign_neq_result a b rm hrm hsp hsign heq
  · exact case_sameSign_eq_result a b rm hrm hsp hsign heq

private theorem case_sameSign_fflags (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true) :
    (farPath a b rm).fflags = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).fflags := by
  simp only [farPath, roundAndPackCommon, farPathSigBSpec, shiftRightJam26Out, shiftRightJam26Sticky,
    roundUpSpec, tininessAfterRoundingSpec,
    TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_addMagsF32, softfloat_roundPackToF32,
    softfloat_shiftRightJam32, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

-- ---------------------------------------------------------------------------
-- 3. Effective subtraction, far path (`signA ≠ signB`, `|expA - expB| > 1`)
-- ---------------------------------------------------------------------------

/-- Pre-rounding extraction of `softfloat_subMagsF32` on the far path (`|expA - expB| > 1`). -/
private def sfSubMagsFarPre (a b : BitVec 32) : BitVec 1 × BitVec 8 × BitVec 32 :=
  let signA := a.extractLsb' 31 1
  let expA := a.extractLsb' 23 8
  let expB := b.extractLsb' 23 8
  let sigA := BitVec.zeroExtend 32 (a.extractLsb' 0 23) <<< 7
  let sigB := BitVec.zeroExtend 32 (b.extractLsb' 0 23) <<< 7
  let (signZ, expZ, sigDiff) :=
    if BitVec.ult expA expB then
      let sX := sigB ||| 0x40000000#32
      let sY := sigA + (if expA != 0#8 then 0x40000000#32 else sigA)
      let sY' := softfloat_shiftRightJam32 sY (BitVec.zeroExtend 64 (expB - expA))
      (~~~signA, expB - 1#8, sX - sY')
    else
      let sX := sigA ||| 0x40000000#32
      let sY := sigB + (if expB != 0#8 then 0x40000000#32 else sigB)
      let sY' := softfloat_shiftRightJam32 sY (BitVec.zeroExtend 64 (expA - expB))
      (signA, expA - 1#8, sX - sY')
  let shiftDist : BitVec 8 := softfloat_countLeadingZeros32 sigDiff - 1#8
  (signZ, (expZ - shiftDist) + 1#8, sigDiff <<< shiftDist)

private theorem sfSubMagsFar_eq_roundPack (a b : BitVec 32) (rm : BitVec 3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hfar :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = true) :
    f32_add a b (BitVec.zeroExtend 8 rm) 1#8 0#8 =
    softfloat_roundPackToF32 ((sfSubMagsFarPre a b).1 == 1#1)
      (BitVec.zeroExtend 64 (sfSubMagsFarPre a b).2.1 - 1#64)
      (BitVec.zeroExtend 64 (sfSubMagsFarPre a b).2.2)
      (BitVec.zeroExtend 8 rm) 1#8 0#8 := by
  unfold f32_add softfloat_subMagsF32
  dsimp only
  rw [if_pos]
  · rw [if_neg]
    · cases hlt : BitVec.ult (a.extractLsb' 23 8) (b.extractLsb' 23 8)
      · rw [if_neg]
        · rw [if_neg]
          · unfold softfloat_normRoundPackToF32
            dsimp only
            rw [if_neg]
            · apply roundPack_congr <;> simp only [sfSubMagsFarPre, hlt, softfloat_shiftRightJam32,
                softfloat_countLeadingZeros32, BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd] <;> bv_decide
            · simp only [softfloat_shiftRightJam32, softfloat_countLeadingZeros32, BitVec.toNat_ofNat]
              bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
        · simp only [BitVec.toNat_ofNat]; bv_decide
      · rw [if_pos]
        · rw [if_neg]
          · unfold softfloat_normRoundPackToF32
            dsimp only
            rw [if_neg]
            · apply roundPack_congr <;> simp only [sfSubMagsFarPre, hlt, softfloat_shiftRightJam32,
                softfloat_countLeadingZeros32, BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd] <;> bv_decide
            · simp only [softfloat_shiftRightJam32, softfloat_countLeadingZeros32, BitVec.toNat_ofNat]
              bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
        · simp only [BitVec.toNat_ofNat]; bv_decide
    · simp only [BitVec.toNat_ofNat]; bv_decide
  · simp only [BitVec.toNat_ofNat]; bv_decide

private theorem farPathPre_eq_sfSubMagsFarPre (a b : BitVec 32)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hfar :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = true) :
    (farPathPre a b).1 = (sfSubMagsFarPre a b).1 ∧
    (farPathPre a b).2.1 = (sfSubMagsFarPre a b).2.1 ∧
    (farPathPre a b).2.2 = sig32ToSig27 (sfSubMagsFarPre a b).2.2 ∧
    ((sfSubMagsFarPre a b).2.1 != 0#8) = true ∧
    ((sfSubMagsFarPre a b).2.2.extractLsb' 30 2 == 1#2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [farPathPre, sfSubMagsFarPre, apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide
  · simp only [farPathPre, sfSubMagsFarPre, farPathSigBSpec, shiftRightJam26Out,
      shiftRightJam26Sticky, softfloat_shiftRightJam32, softfloat_countLeadingZeros32,
      BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
    bv_decide
  · simp only [farPathPre, sfSubMagsFarPre, sig32ToSig27, farPathSigBSpec, shiftRightJam26Out,
      shiftRightJam26Sticky, softfloat_shiftRightJam32, softfloat_countLeadingZeros32,
      BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
    bv_decide
  · simp only [sfSubMagsFarPre, softfloat_shiftRightJam32, softfloat_countLeadingZeros32,
      BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide
  · simp only [sfSubMagsFarPre, softfloat_shiftRightJam32, softfloat_countLeadingZeros32,
      BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]; bv_decide

private theorem case_oppSignFar_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hfar :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = true) :
    (farPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  have hneq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false := by bv_decide
  rw [farPath_eq_pre a b rm hneq]
  simp only [TheoremVPhase3.Ref.SoftFloatF32Add.eval]
  rw [sfSubMagsFar_eq_roundPack a b rm hsp hsign hfar]
  obtain ⟨hs, he, hsig, hexp, htop⟩ := farPathPre_eq_sfSubMagsFarPre a b hsp hsign hfar
  rw [hs, he, hsig]
  exact (roundPack_normal_fst _ _ _ rm hrm hexp htop).symm

private theorem case_oppSignFar_fflags (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hfar :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = true) :
    (farPath a b rm).fflags = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).fflags := by
  simp only [farPath, roundAndPackCommon, farPathSigBSpec, shiftRightJam26Out, shiftRightJam26Sticky,
    roundUpSpec, tininessAfterRoundingSpec,
    TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_subMagsF32,
    softfloat_normRoundPackToF32, softfloat_roundPackToF32,
    softfloat_shiftRightJam32, softfloat_countLeadingZeros32, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

-- ---------------------------------------------------------------------------
-- 4. Effective subtraction, near path (`signA ≠ signB`, `|expA - expB| ≤ 1`)
-- ---------------------------------------------------------------------------

/-- When `sig27` has zero round & sticky bits and `exp < 0xFF`, `roundAndPackCommon` is exact. -/
private theorem roundAndPack_exact_result (sign : BitVec 1) (exp : BitVec 8) (sig27 : BitVec 27)
    (rm : BitVec 3) (checkTiny : Bool) (hrm : rm < 5#3)
    (hrs : sig27.extractLsb' 0 2 = 0#2) (hexp : BitVec.ult exp 0xFF#8 = true) :
    (roundAndPackCommon sign exp sig27 rm checkTiny).result =
    sign ++ exp ++ sig27.extractLsb' 2 23 := by
  simp only [roundAndPackCommon, roundUpSpec]
  bv_decide

private theorem case_oppSignNear_result_eq (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (heq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = true) :
    (nearPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  unfold nearPath
  dsimp only
  rw [apply_ite Output.result]
  by_cases hz : (a.extractLsb' 0 23 == b.extractLsb' 0 23) = true
  · rw [if_pos]
    · simp only [TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_subMagsF32,
        softfloat_countLeadingZeros32, BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
      bv_decide
    · bv_decide
  · rw [if_neg]
    · rw [roundAndPack_exact_result _ _ _ _ _ hrm]
      · simp only [clz25Spec, TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_subMagsF32,
          softfloat_countLeadingZeros32, BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
        bv_decide
      · simp only [clz25Spec]; bv_decide
      · simp only [clz25Spec]; bv_decide
    · bv_decide

private theorem case_oppSignNear_result_neq (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (heq : (a.extractLsb' 23 8 == b.extractLsb' 23 8) = false)
    (hnear :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = false) :
    (nearPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  -- Note: when `expA_raw ≠ expB_raw` and `|expA - expB| ≤ 1`, either `{expA_raw, expB_raw} = {0, 1}`
  -- (so `expA == expB == 1`, exact subtraction) or `|expA - expB| = 1` (normRoundPack_near_fst).
  by_cases h01 : (a.extractLsb' 23 8 == 0#8 && b.extractLsb' 23 8 == 1#8) ||
                 (a.extractLsb' 23 8 == 1#8 && b.extractLsb' 23 8 == 0#8)
  · simp only [nearPath, roundAndPackCommon, clz25Spec, roundUpSpec, tininessAfterRoundingSpec,
      TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_subMagsF32,
      softfloat_normRoundPackToF32, softfloat_roundPackToF32,
      softfloat_shiftRightJam32, softfloat_countLeadingZeros32, softfloat_raiseFlags,
      BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
    bv_decide (config := { timeout := 30 })
  · -- `|expA - expB| = 1`, `bigExp ≥ 2`, `diff25 ≠ 0`: rewrite directly with `normRoundPack_near_fst`.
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
    let aExpLtB := (BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB).extractLsb' 8 1 == 1#1
    let bigSign := if aExpLtB then signB else signA
    let bigExp := if aExpLtB then expB else expA
    let bigSig25 : BitVec 25 := (if aExpLtB then sigB else sigA) ++ 0#1
    let smallSig25 : BitVec 25 := (if aExpLtB then sigA else sigB) ++ 0#1
    let diff25 : BitVec 25 := bigSig25 - (smallSig25 >>> 1#5)
    have hdiff : diff25 != 0#25 := by bv_decide
    have hlo : BitVec.ule 2#8 bigExp := by bv_decide
    have hhi : BitVec.ult bigExp 0xFF#8 := by bv_decide
    have hnear_eq : (nearPath a b rm).result = (nearTailSpec bigSign bigExp diff25 rm).result := by
      unfold nearPath nearTailSpec
      dsimp only
      rw [apply_ite Output.result, if_neg]
      · have hsign_eq :
            (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                 BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1 ||
                !((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                  (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)) &&
                BitVec.ult ((if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1)
                           ((if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1)
             then b.extractLsb' 31 1 else a.extractLsb' 31 1) = bigSign := by bv_decide
        have hbigExp_eq :
            (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                 BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1 ||
                !((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                  (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)) &&
                BitVec.ult ((if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1)
                           ((if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1)
             then (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)
             else (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8)) = bigExp := by bv_decide
        have hdiff_eq :
            ((if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                  BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1 ||
                 !((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                   (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)) &&
                 BitVec.ult ((if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1)
                            ((if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1)
              then (if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1
              else (if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1) -
             (if ((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                  (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8))
              then (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                        BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1 ||
                       !((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                         (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)) &&
                       BitVec.ult ((if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1)
                                  ((if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1)
                    then (if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1
                    else (if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1) >>> 1#5
              else (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                        BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1 ||
                       !((if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) !=
                         (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)) &&
                       BitVec.ult ((if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1)
                                  ((if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1)
                    then (if a.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ a.extractLsb' 0 23 ++ 0#1
                    else (if b.extractLsb' 23 8 == 0#8 then 0#1 else 1#1) ++ b.extractLsb' 0 23 ++ 0#1))) = diff25 := by bv_decide
        have hnz : (diff25 == 0#25) = false := by bv_decide
        simp only [hdiff_eq, hnz, Bool.false_eq_true, ↓reduceIte, hsign_eq, hbigExp_eq]
      · bv_decide
    rw [hnear_eq, ← normRoundPack_near_fst bigSign bigExp diff25 rm hrm hlo hhi hdiff]
    simp only [TheoremVPhase3.Ref.SoftFloatF32Add.eval]
    unfold f32_add softfloat_subMagsF32
    dsimp only
    rw [if_pos]
    · rw [if_neg]
      · cases hlt : BitVec.ult (a.extractLsb' 23 8) (b.extractLsb' 23 8)
        · rw [if_neg]
          · rw [if_neg]
            · apply congrArg Prod.fst
              apply normRoundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] <;> bv_decide
            · simp only [BitVec.toNat_ofNat]; bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
        · rw [if_pos]
          · rw [if_neg]
            · apply congrArg Prod.fst
              apply normRoundPack_congr <;> simp only [softfloat_shiftRightJam32, BitVec.toNat_ofNat] <;> bv_decide
            · simp only [BitVec.toNat_ofNat]; bv_decide
          · simp only [BitVec.toNat_ofNat]; bv_decide
      · simp only [BitVec.toNat_ofNat]; bv_decide
    · simp only [BitVec.toNat_ofNat]; bv_decide

private theorem case_oppSignNear_result (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hnear :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = false) :
    (nearPath a b rm).result = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).result := by
  cases heq : (a.extractLsb' 23 8 == b.extractLsb' 23 8)
  · exact case_oppSignNear_result_neq a b rm hrm hsp hsign heq hnear
  · exact case_oppSignNear_result_eq a b rm hrm hsp hsign heq

private theorem case_oppSignNear_fflags (a b : BitVec 32) (rm : BitVec 3)
    (hrm : rm < 5#3)
    (hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false)
    (hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false)
    (hnear :
      let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
      let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
      let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
      let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
      let expDiff : BitVec 8 :=
        if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
      BitVec.ult 1#8 expDiff = false) :
    (nearPath a b rm).fflags = (TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }).fflags := by
  simp only [nearPath, roundAndPackCommon, clz25Spec, roundUpSpec, tininessAfterRoundingSpec,
    TheoremVPhase3.Ref.SoftFloatF32Add.eval, f32_add, softfloat_subMagsF32,
    softfloat_normRoundPackToF32, softfloat_roundPackToF32,
    softfloat_shiftRightJam32, softfloat_countLeadingZeros32, softfloat_raiseFlags,
    BitVec.toNat_ofNat, apply_ite Prod.fst, apply_ite Prod.snd]
  bv_decide

-- ---------------------------------------------------------------------------
-- 5. Top-level `IR1 ≡ REF` Theorem
-- ---------------------------------------------------------------------------

theorem ir1_eq_ref (inp : Input) (hpre : inp.rm.toNat < 5) :
    TheoremVPhase3.Proofs.FudianFadd.IR1.eval inp = TheoremVPhase3.Ref.SoftFloatF32Add.eval inp := by
  cases inp with
  | mk a b rm =>
    have hrm : rm < 5#3 := BitVec.lt_def.mpr hpre
    unfold IR1.eval
    dsimp only
    by_cases hsp : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = true
    · rw [if_pos hsp]
      have hr := case_special_result a b rm hrm hsp
      have hf := case_special_fflags a b rm hrm hsp
      cases h1 : specialPath a b
      cases h2 : TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }
      rw [h1, h2] at hr hf
      dsimp only at hr hf
      rw [hr, hf]
    · have hspF : (a.extractLsb' 23 8 == 0xFF#8 || b.extractLsb' 23 8 == 0xFF#8) = false :=
        Bool.eq_false_iff.mpr hsp
      rw [if_neg hsp]
      by_cases hsign : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = true
      · have hsel : ((!(a.extractLsb' 31 1 != b.extractLsb' 31 1)) ||
            BitVec.ult 1#8
              (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                   BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1
               then (BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8) -
                     BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8)).extractLsb' 0 8
               else (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                     BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 0 8)) = true := by
          simp [bne, hsign]
        rw [if_pos hsel]
        have hr := case_sameSign_result a b rm hrm hspF hsign
        have hf := case_sameSign_fflags a b rm hrm hspF hsign
        cases h1 : farPath a b rm
        cases h2 : TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }
        rw [h1, h2] at hr hf
        dsimp only at hr hf
        rw [hr, hf]
      · have hsignF : (a.extractLsb' 31 1 == b.extractLsb' 31 1) = false :=
          Bool.eq_false_iff.mpr hsign
        by_cases hfar :
            (let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
             let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
             let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
             let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
             let expDiff : BitVec 8 :=
               if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
             BitVec.ult 1#8 expDiff) = true
        · have hsel : ((!(a.extractLsb' 31 1 != b.extractLsb' 31 1)) ||
              BitVec.ult 1#8
                (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                     BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1
                 then (BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8) -
                       BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8)).extractLsb' 0 8
                 else (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                       BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 0 8)) = true := by
            bv_decide
          rw [if_pos hsel]
          have hr := case_oppSignFar_result a b rm hrm hspF hsignF hfar
          have hf := case_oppSignFar_fflags a b rm hrm hspF hsignF hfar
          cases h1 : farPath a b rm
          cases h2 : TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }
          rw [h1, h2] at hr hf
          dsimp only at hr hf
          rw [hr, hf]
        · have hnear :
              (let expA : BitVec 8 := if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8
               let expB : BitVec 8 := if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8
               let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
               let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
               let expDiff : BitVec 8 :=
                 if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
               BitVec.ult 1#8 expDiff) = false := Bool.eq_false_iff.mpr hfar
          have hsel : ((!(a.extractLsb' 31 1 != b.extractLsb' 31 1)) ||
              BitVec.ult 1#8
                (if (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                     BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 8 1 == 1#1
                 then (BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8) -
                       BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8)).extractLsb' 0 8
                 else (BitVec.zeroExtend 9 (if a.extractLsb' 23 8 == 0#8 then 1#8 else a.extractLsb' 23 8) -
                       BitVec.zeroExtend 9 (if b.extractLsb' 23 8 == 0#8 then 1#8 else b.extractLsb' 23 8)).extractLsb' 0 8)) = false := by
            bv_decide
          rw [if_neg (Bool.eq_false_iff.mp hsel)]
          have hr := case_oppSignNear_result a b rm hrm hspF hsignF hnear
          have hf := case_oppSignNear_fflags a b rm hrm hspF hsignF hnear
          cases h1 : nearPath a b rm
          cases h2 : TheoremVPhase3.Ref.SoftFloatF32Add.eval { a := a, b := b, rm := rm }
          rw [h1, h2] at hr hf
          dsimp only at hr hf
          rw [hr, hf]

end TheoremVPhase3.Proofs.FudianFadd.Edge_IR1_to_REF

#print axioms TheoremVPhase3.Proofs.FudianFadd.Edge_IR1_to_REF.ir1_eq_ref
