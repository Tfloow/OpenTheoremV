import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR_sub_3 for `shift_add_mul`

Finer-grained intermediate IR bridging the 6-register cycle-accurate RTL FSM
(`TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval`) and the word-level multiplication
IR (`TheoremV.Proofs.ShiftAddMul.IR1.eval`).

This IR strips away the FSM control registers (`done`, `busy`, `count`) and
reset/start handshake while preserving the exact 8-iteration shift-and-add
datapath recurrence over `(acc, aReg, bReg)`:

- **DUV -> IR_sub_3**: Provable by 1-step induction on `n` (matching `runSteps n`
  with `loop n` for active states `busy = 1#1`, `count = n`), avoiding multi-cycle
  RTL term blowup from unfolding `Shift_add_mul.step` 8 times simultaneously.
- **IR_sub_3 -> IR1**: Because `acc` appears only once per step (`acc + if ...`),
  unfolding `loop 8` produces a compact linear-size 8-term partial-product sum
  that is directly decidable by `bv_decide` or provable by induction on `n`.
-/

namespace TheoremV.Proofs.ShiftAddMul.IR_sub_3

/-- Pure 3-register shift-and-add datapath recurrence for `n` active cycles. -/
@[inline, simp]
def loop : Nat → BitVec 16 → BitVec 16 → BitVec 8 → BitVec 16
  | 0, acc, _, _ => acc
  | n + 1, acc, aReg, bReg =>
      loop n
        (acc + (if bReg.getLsbD 0 then aReg else 0#16))
        (aReg <<< (1 : Nat))
        (bReg >>> (1 : Nat))

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := loop 8 0#16 (inp.a.zeroExtend 16) inp.b }

end TheoremV.Proofs.ShiftAddMul.IR_sub_3
