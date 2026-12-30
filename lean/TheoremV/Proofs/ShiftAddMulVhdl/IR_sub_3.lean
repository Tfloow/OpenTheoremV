import TheoremV.Ref.ShiftAddMul
import TheoremV.Runtime

/-!
# Speculated IR_sub_3 for `shift_add_mul_vhdl`

Finer-grained intermediate IR strictly between the 6-register cycle-accurate
RTL FSM (`TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval`) and the normalized
`BitVec` shift-and-add recurrence (`TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval`).

This IR separates FSM control-register elimination from bit-level operator
normalization by preserving the exact Yosys RTL datapath primitives
(`yosysMux`, `yosysAdd`, `slice`, `++`) from `Shift_add_mul_vhdl.step`:

- **DUV -> IR_sub_3**: Pure control-flow/state projection. After the concrete
  reset and start cycles (`st0 -> st1 -> st2`), `procdff_56 = 1#1` (`busy`) and
  `procdff_54 = 8#4` (`cnt`), and each active step of `Shift_add_mul_vhdl.step`
  updates `(procdff_53, procdff_52, procdff_51)` identically to one step of
  `rtlLoop` without unfolding `yosysMux`, `yosysAdd`, or `slice`. Provable by
  1-step induction on `n` (`1 ≤ n ≤ 8`) over `DuvWrapper.runSteps n` vs
  `rtlLoop n`.
- **IR_sub_3 -> IR1**: Pure 1-step induction on `n` over `rtlLoop n` vs
  `IR1.loopRec n`, using three single-register `BitVec` identities
  (`yosysMux`/`yosysAdd` vs `if mplier.getLsbD 0 then acc + mcand else acc`,
  `(slice mcand 0 15) ++ BitVec.ofNat 1 0 = mcand <<< 1`,
  `BitVec.ofNat 1 0 ++ (slice mplier 1 7) = mplier >>> 1`) plus
  `BitVec.ofNat 8 0 ++ inp.a = inp.a.zeroExtend 16`.
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3

open TheoremV.RTL

/-- Exact RTL datapath recurrence for `n` active cycles (without FSM control regs). -/
@[inline]
def rtlLoop : Nat → BitVec 16 → BitVec 16 → BitVec 8 → BitVec 16
  | 0, acc, _, _ => acc
  | n + 1, acc, mcand, mplier =>
      rtlLoop n
        (yosysMux acc (yosysAdd false false 16 acc mcand) (slice mplier 0 1))
        ((slice mcand 0 15) ++ BitVec.ofNat 1 0)
        (BitVec.ofNat 1 0 ++ (slice mplier 1 7))

@[inline]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := rtlLoop 8 (BitVec.ofNat 16 0) (BitVec.ofNat 8 0 ++ inp.a) inp.b }

end TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3
