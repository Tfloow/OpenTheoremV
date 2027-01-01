import TheoremVPhase3.Ref.SoftFloatF32Add
import TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

/-!
# Speculated IR (`IR1`) for XiangShan Fudian `FADD(8, 24)`

Clean, flat, pure-`BitVec` 3-path IEEE-754 single-precision addition model
bridging the compiled Fudian RTL (`DuvWrapper.duv_eval`) and Berkeley SoftFloat 3e
(`SoftFloatF32Add.eval`):
1. `specialPath`: NaN (canonical qNaN `0x7FC00000`, NV on sNaN or `∞ - ∞`) and ±∞.
2. `farPath`: effective addition (`signA == signB`) or effective subtraction with `|expA - expB| ≥ 2`.
3. `nearPath`: effective subtraction with `|expA - expB| ≤ 1` (using exact `clz25Spec`,
   abstracting away Fudian's `LZA` + `lza_error` hardware optimization).
-/

namespace TheoremVPhase3.Proofs.FudianFadd.IR1

open TheoremVPhase3.Ref.SoftFloatF32Add
open TheoremVPhase3.Proofs.FudianFadd.SubmoduleSpecs

@[inline]
def specialPath (a b : BitVec 32) : Output :=
  let signA := a.extractLsb' 31 1
  let expA := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let isInfA := expA == 0xFF#8 && fracA == 0#23
  let isInfB := expB == 0xFF#8 && fracB == 0#23
  let isNaNA := expA == 0xFF#8 && fracA != 0#23
  let isNaNB := expB == 0xFF#8 && fracB != 0#23
  let isSNaNA := isNaNA && (fracA.extractLsb' 22 1 == 0#1)
  let isSNaNB := isNaNB && (fracB.extractLsb' 22 1 == 0#1)
  let effSub := signA != signB
  let infIv := isInfA && isInfB && effSub
  let res :=
    if isNaNA || isNaNB || infIv then 0x7FC00000#32
    else (if isInfA then signA else signB) ++ 0xFF#8 ++ 0#23
  let iv : BitVec 1 := if isSNaNA || isSNaNB || infIv then 1#1 else 0#1
  { result := res, fflags := iv ++ 0#4 }

@[inline]
def roundAndPackCommon (sign : BitVec 1) (exp : BitVec 8) (sig27 : BitVec 27)
    (rm : BitVec 3) (checkTiny : Bool) : Output :=
  let frac := sig27.extractLsb' 2 23
  let r := sig27.extractLsb' 1 1
  let s := sig27.extractLsb' 0 1
  let rup := roundUpSpec rm sign (frac.extractLsb' 0 1) r s
  let cout : BitVec 1 := rup &&& (if frac == BitVec.allOnes 23 then 1#1 else 0#1)
  let sigRounded : BitVec 23 := if rup == 1#1 then frac + 1#23 else frac
  let expRounded : BitVec 8 := exp + BitVec.zeroExtend 8 cout
  let inexact : BitVec 1 := r ||| s
  let ofBefore := exp == 0xFF#8
  let ofAfter := cout == 1#1 && exp == 0xFE#8
  let ovf := ofBefore || ofAfter
  let ix : BitVec 1 := if ovf then 1#1 else inexact
  let tiny : BitVec 1 := if checkTiny then tininessAfterRoundingSpec sig27 sign rm else 0#1
  let uf : BitVec 1 := tiny &&& ix
  let rmin := (rm == 1#3) || (rm == 2#3 && sign == 0#1) || (rm == 3#3 && sign == 1#1)
  let res :=
    if ovf then
      let ofExp : BitVec 8 := if rmin then 0xFE#8 else 0xFF#8
      let ofSig : BitVec 23 := if rmin then BitVec.allOnes 23 else 0#23
      sign ++ ofExp ++ ofSig
    else
      sign ++ expRounded ++ sigRounded
  let ofBit : BitVec 1 := if ovf then 1#1 else 0#1
  { result := res, fflags := 0#2 ++ ofBit ++ uf ++ ix }

@[inline]
def farPath (a b : BitVec 32) (rm : BitVec 3) : Output :=
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let expAZero := expA_raw == 0#8
  let expBZero := expB_raw == 0#8
  let smallAdd := expAZero && expBZero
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
  let cancel := sum.extractLsb' 26 2 == 0#2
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
  let _ := cancel
  roundAndPackCommon bigSign farExp sig27 rm smallAdd

@[inline]
def nearPath (a b : BitVec 32) (rm : BitVec 3) : Output :=
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let expAZero := expA_raw == 0#8
  let expBZero := expB_raw == 0#8
  let expA : BitVec 8 := if expAZero then 1#8 else expA_raw
  let expB : BitVec 8 := if expBZero then 1#8 else expB_raw
  let sigA : BitVec 24 := (if expAZero then 0#1 else 1#1) ++ fracA
  let sigB : BitVec 24 := (if expBZero then 0#1 else 1#1) ++ fracB
  let expNeq := expA != expB
  let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
  let aExpLtB := diffAB.extractLsb' 8 1 == 1#1
  let aSig25 : BitVec 25 := sigA ++ 0#1
  let bSig25 : BitVec 25 := sigB ++ 0#1
  let aLtB := (!expNeq) && BitVec.ult aSig25 bSig25
  let swap := aExpLtB || aLtB
  let bigSign := if swap then signB else signA
  let bigExp := if swap then expB else expA
  let bigSig25 := if swap then bSig25 else aSig25
  let smallSig25 := if swap then aSig25 else bSig25
  let smallShifted : BitVec 25 := if expNeq then smallSig25 >>> 1#5 else smallSig25
  let diff25 : BitVec 25 := bigSig25 - smallShifted
  let isZero := diff25 == 0#25
  let lzc : BitVec 5 := clz25Spec diff25
  let bigExpZ : BitVec 8 := bigExp
  let lzc8 : BitVec 8 := BitVec.zeroExtend 8 lzc
  let expLimit := BitVec.ule bigExpZ lzc8
  let shiftAmt : BitVec 5 :=
    if expLimit then BitVec.truncate 5 (bigExpZ - 1#8) else lzc
  let normSig25 : BitVec 25 := diff25 <<< shiftAmt
  let normExp : BitVec 8 := if expLimit then 0#8 else bigExpZ - lzc8
  let sig27 : BitVec 27 := 0#1 ++ normSig25 ++ 0#1
  let resSign : BitVec 1 :=
    if isZero then (if rm == 2#3 then 1#1 else 0#1) else bigSign
  if isZero then
    { result := resSign ++ 0#31, fflags := 0#5 }
  else
    let adjExp : BitVec 8 := if normSig25.extractLsb' 24 1 == 0#1 then 0#8 else normExp
    roundAndPackCommon resSign adjExp sig27 rm (adjExp == 0#8)

def eval (inp : Input) : Output :=
  let a := inp.a
  let b := inp.b
  let rm := inp.rm
  let signA := a.extractLsb' 31 1
  let expA_raw := a.extractLsb' 23 8
  let signB := b.extractLsb' 31 1
  let expB_raw := b.extractLsb' 23 8
  let special := expA_raw == 0xFF#8 || expB_raw == 0xFF#8
  let effSub := signA != signB
  let expA : BitVec 8 := if expA_raw == 0#8 then 1#8 else expA_raw
  let expB : BitVec 8 := if expB_raw == 0#8 then 1#8 else expB_raw
  let diffAB : BitVec 9 := BitVec.zeroExtend 9 expA - BitVec.zeroExtend 9 expB
  let diffBA : BitVec 9 := BitVec.zeroExtend 9 expB - BitVec.zeroExtend 9 expA
  let expDiff : BitVec 8 :=
    if diffAB.extractLsb' 8 1 == 1#1 then diffBA.extractLsb' 0 8 else diffAB.extractLsb' 0 8
  let selFar := (!effSub) || BitVec.ult 1#8 expDiff
  if special then specialPath a b
  else if selFar then farPath a b rm
  else nearPath a b rm

end TheoremVPhase3.Proofs.FudianFadd.IR1
