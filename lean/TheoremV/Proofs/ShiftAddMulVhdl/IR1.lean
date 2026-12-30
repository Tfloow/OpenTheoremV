import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul_vhdl`

Algorithmic 8-step shift-and-add `BitVec` recurrence bridging the cycle-accurate
RTL FSM (`TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval`) and the `Nat`-level
golden reference (`TheoremV.Ref.ShiftAddMul.eval`).

Abstracts away the RTL FSM control state (`rst`, `start`, `busy`, `done`, `cnt`)
into a pure 8-iteration recurrence over `(acc, mcand, mplier)`:
- **DUV -> IR1**: Unrolling the fixed 2-cycle reset, 1-cycle start, and 8-cycle
  execution collapses all FSM control registers to constants, leaving a datapath
  directly matching `loopRec 8 0#16 (inp.a.zeroExtend 16) inp.b`.
- **IR1 -> REF**: The 8-step shift-and-add bitvector recurrence equals
  `inp.a.zeroExtend 16 * inp.b.zeroExtend 16 = BitVec.ofNat 16 (inp.a.toNat * inp.b.toNat)`.
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.IR1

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

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := loopRec 8 0#16 (inp.a.zeroExtend 16) inp.b }

end TheoremV.Proofs.ShiftAddMulVhdl.IR1
