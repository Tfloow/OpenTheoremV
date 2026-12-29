import TheoremV.Ref.RestoringDiv

/-!
# Speculated IR1 (Algorithmic Recurrence): Restoring Unsigned Divider

Abstracts away FSM control states (`busy`, `done`, `cnt`) into a pure 8-step
restoring-division recurrence over `(rem, q, d)`.
-/

namespace TheoremV.Proofs.RestoringDiv.IR1

@[inline, simp]
def stepRec (rem : BitVec 9) (q d : BitVec 8) : BitVec 9 × BitVec 8 :=
  let nextRem : BitVec 9 := (rem.extractLsb' 0 8) ++ (BitVec.ofBool (q.getLsbD 7))
  let dExt : BitVec 9 := d.zeroExtend 9
  let qShift : BitVec 7 := q.extractLsb' 0 7
  let ge := dExt ≤ nextRem
  (if ge then nextRem - dExt else nextRem, if ge then qShift ++ 1#1 else qShift ++ 0#1)

@[inline, simp]
def loopRec (n : Nat) (rem : BitVec 9) (q d : BitVec 8) : BitVec 9 × BitVec 8 :=
  match n with
  | 0 => (rem, q)
  | k + 1 =>
    let (rem', q') := stepRec rem q d
    loopRec k rem' q' d

def eval (inp : TheoremV.Ref.RestoringDiv.Input) : TheoremV.Ref.RestoringDiv.Output :=
  let (rem, q) := loopRec 8 0#9 inp.dividend inp.divisor
  { quotient := q, remainder := rem.extractLsb' 0 8 }

end TheoremV.Proofs.RestoringDiv.IR1
