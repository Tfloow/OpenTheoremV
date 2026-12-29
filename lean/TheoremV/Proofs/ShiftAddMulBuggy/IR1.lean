import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 (Algorithmic Recurrence): Shift-and-Add Multiplier

Abstracts away FSM control states (`busy`, `done`, `cnt`) into a pure 8-step
bitvector recurrence over `(acc, mcand, mplier)`.
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.IR1

@[inline, simp]
def stepRec (acc mcand : BitVec 16) (mplier : BitVec 8) : BitVec 16 × BitVec 16 × BitVec 8 :=
  let acc' := if mplier.getLsbD 0 then acc + mcand else acc
  (acc', mcand <<< 1, mplier >>> 1)

@[inline, simp]
def loopRec (n : Nat) (acc mcand : BitVec 16) (mplier : BitVec 8) : BitVec 16 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let (acc', mcand', mplier') := stepRec acc mcand mplier
    loopRec k acc' mcand' mplier'

def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let acc := loopRec 8 0#16 (inp.a.zeroExtend 16) inp.b
  { product := acc }

end TheoremV.Proofs.ShiftAddMulBuggy.IR1
