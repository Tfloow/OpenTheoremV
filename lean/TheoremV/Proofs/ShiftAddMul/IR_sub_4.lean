import TheoremV.Ref.ShiftAddMul
import TheoremV.Runtime

/-!
# Speculated IR_sub_4 for `shift_add_mul`

Finer-grained intermediate IR strictly between the 6-register RTL FSM
(`TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval`) and the clean `BitVec` shift-add
loop (`TheoremV.Proofs.ShiftAddMul.IR_sub_3.eval`).

This IR separates FSM control-register elimination from bit-level operator
normalization by preserving the exact Yosys RTL datapath primitives
(`yosysMux`, `yosysAdd`, `slice`, `++`) from `Shift_add_mul.step`:

- **DUV -> IR_sub_4**: Pure control-flow/state projection. After the concrete
  reset and start cycles (`st0 -> st1 -> st2`), `procdff_72 = 1#1` and
  `procdff_73 = 8#4`, and each active step of `Shift_add_mul.step` updates
  `(procdff_74, procdff_75, procdff_76)` identically to one step of `rtlLoop`
  without unfolding `yosysMux`, `yosysAdd`, or `slice`.
- **IR_sub_4 -> IR_sub_3**: Pure 1-step induction on `n` over `rtlLoop n` vs
  `IR_sub_3.loop n`, using three single-register `BitVec` identities
  (`yosysMux`/`yosysAdd` vs `acc + if getLsbD 0`, `slice ++ 0` vs `<<< 1`,
  `0 ++ slice` vs `>>> 1`) plus `BitVec.ofNat 8 0 ++ inp.a = inp.a.zeroExtend 16`.
-/

namespace TheoremV.Proofs.ShiftAddMul.IR_sub_4

open TheoremV.RTL

/-- Exact RTL datapath recurrence for `n` active cycles (without FSM control regs). -/
@[inline]
def rtlLoop : Nat → BitVec 16 → BitVec 16 → BitVec 8 → BitVec 16
  | 0, acc, _, _ => acc
  | n + 1, acc, aReg, bReg =>
      rtlLoop n
        (yosysMux acc (yosysAdd false false 16 acc aReg) (slice bReg 0 1))
        ((slice aReg 0 15) ++ BitVec.ofNat 1 0)
        (BitVec.ofNat 1 0 ++ (slice bReg 1 7))

@[inline]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := rtlLoop 8 (BitVec.ofNat 16 0) (BitVec.ofNat 8 0 ++ inp.a) inp.b }

end TheoremV.Proofs.ShiftAddMul.IR_sub_4
