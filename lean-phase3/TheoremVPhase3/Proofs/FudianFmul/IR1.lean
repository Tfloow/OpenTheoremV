import TheoremVPhase3.Ref.SoftFloatF32Mul
import TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs

/-!
# Speculated IR (`IR1`) for XiangShan Fudian `FMUL(8, 24)`

Clean, flat, pure-`BitVec` IEEE-754 single-precision multiplication model
bridging the compiled Fudian RTL (`DuvWrapper.duv_eval`) and Berkeley SoftFloat 3e
(`SoftFloatF32Mul.eval`):
1. `specialPath`: NaN (canonical qNaN `0x7FC00000`, NV on sNaN or `0 × ∞`), ±∞, and ±0.
2. `normalPathWithProd`: parameterized by the 48-bit unsigned significand product
   `prod : BitVec 48`, so both `Edge_DUV_to_IR1` and `Edge_IR1_to_REF` abstract
   `prod = sigA * sigB` without SAT bit-blasting 24×24 multiplication.
-/

namespace TheoremVPhase3.Proofs.FudianFmul.IR1

open TheoremVPhase3.Ref.SoftFloatF32Mul
open TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs

@[inline]
def rawSig (x : BitVec 32) : BitVec 24 :=
  let exp := x.extractLsb' 23 8
  let frac := x.extractLsb' 0 23
  (if exp != 0#8 then 1#1 else 0#1) ++ frac

@[inline]
def roundAndPackFmul (sign : BitVec 1) (exp8 : BitVec 8) (earlyOvf : Bool)
    (sig27 : BitVec 27) (rm : BitVec 3) : Output :=
  let frac := sig27.extractLsb' 3 23
  let r := sig27.extractLsb' 2 1
  let s := sig27.extractLsb' 1 1 ||| sig27.extractLsb' 0 1
  let rup := roundUpSpec rm sign (frac.extractLsb' 0 1) r s
  let cout : BitVec 1 := rup &&& (if frac == BitVec.allOnes 23 then 1#1 else 0#1)
  let sigRounded : BitVec 23 := if rup == 1#1 then frac + 1#23 else frac
  let expRounded : BitVec 8 := exp8 + BitVec.zeroExtend 8 cout
  let inexact : BitVec 1 := r ||| s
  let ovf := earlyOvf || (if cout == 1#1 then exp8 == 0xFE#8 else exp8 == 0xFF#8)
  let ix : BitVec 1 := if ovf then 1#1 else inexact
  let tiny : BitVec 1 := tininessAfterRoundingSpec sig27 sign rm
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
def evalWithProd (a b : BitVec 32) (rm : BitVec 3) (prod : BitVec 48) : Output :=
  let signA := a.extractLsb' 31 1
  let expA := a.extractLsb' 23 8
  let fracA := a.extractLsb' 0 23
  let signB := b.extractLsb' 31 1
  let expB := b.extractLsb' 23 8
  let fracB := b.extractLsb' 0 23
  let prodSign := signA ^^^ signB
  let isZeroA := expA == 0#8 && fracA == 0#23
  let isZeroB := expB == 0#8 && fracB == 0#23
  let hasZero := isZeroA || isZeroB
  let isInfA := expA == 0xFF#8 && fracA == 0#23
  let isInfB := expB == 0xFF#8 && fracB == 0#23
  let hasInf := isInfA || isInfB
  let isNaNA := expA == 0xFF#8 && fracA != 0#23
  let isNaNB := expB == 0xFF#8 && fracB != 0#23
  let isSNaNA := isNaNA && (fracA.extractLsb' 22 1 == 0#1)
  let isSNaNB := isNaNB && (fracB.extractLsb' 22 1 == 0#1)
  let hasNaN := isNaNA || isNaNB || (hasZero && hasInf)
  let hasInv := isSNaNA || isSNaNB || (hasZero && hasInf)
  let specialValid := hasZero || isNaNA || isNaNB || hasInf
  if specialValid then
    let res :=
      if hasNaN then 0x7FC00000#32
      else if hasInf then prodSign ++ 0xFF#8 ++ 0#23
      else prodSign ++ 0#31
    let iv : BitVec 1 := if hasInv then 1#1 else 0#1
    { result := res, fflags := iv ++ 0#4 }
  else
    let expAEff : BitVec 8 := if expA == 0#8 then 1#8 else expA
    let expBEff : BitVec 8 := if expB == 0#8 then 1#8 else expB
    let expSum : BitVec 9 := BitVec.zeroExtend 9 expAEff + BitVec.zeroExtend 9 expBEff
    let earlyOvf := BitVec.ult 381#9 expSum
    let lzcIn : BitVec 24 := if expA != 0#8 then rawSig b else rawSig a
    let clz9 : BitVec 9 := BitVec.zeroExtend 9 (clz50Spec (0#26 ++ lzcIn))
    let expDiff10 : BitVec 10 := BitVec.zeroExtend 10 expSum - 101#10
    let underflowBase := expDiff10.extractLsb' 9 1 == 1#1
    let expDiff9 := expDiff10.extractLsb' 0 9
    let leClz := BitVec.ule expDiff9 clz9
    let shiftAmt : BitVec 9 :=
      if underflowBase then 0#9
      else if leClz then expDiff9
      else clz9
    let expShifted : BitVec 9 := (expSum - 100#9) - shiftAmt
    let mayBeSub := leClz || underflowBase
    let shifted74 : BitVec 74 := (BitVec.zeroExtend 74 prod) <<< shiftAmt.toNat
    let topBit := shifted74.extractLsb' 73 1 == 1#1
    let isSub := mayBeSub && !topBit
    let keepTop := topBit || isSub
    let rawExp : BitVec 9 :=
      if isSub then 0#9
      else if keepTop then expShifted
      else expShifted - 1#9
    let rawSig74 : BitVec 74 :=
      if keepTop then shifted74
      else (shifted74.extractLsb' 0 73) ++ 0#1
    let stickyLow : BitVec 1 := if rawSig74.extractLsb' 0 48 != 0#48 then 1#1 else 0#1
    let sig27 : BitVec 27 := rawSig74.extractLsb' 48 26 ++ stickyLow
    roundAndPackFmul prodSign (rawExp.extractLsb' 0 8) earlyOvf sig27 rm

@[inline]
def eval (inp : Input) : Output :=
  let prod : BitVec 48 :=
    BitVec.zeroExtend 48 (rawSig inp.a) * BitVec.zeroExtend 48 (rawSig inp.b)
  evalWithProd inp.a inp.b inp.rm prod

end TheoremVPhase3.Proofs.FudianFmul.IR1
