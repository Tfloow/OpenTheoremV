import TheoremV.Generated.Shift_add_mul_buggy
import TheoremV.Ref.ShiftAddMul

/-!
# DUV Transaction Wrapper for `shift_add_mul_buggy`

Lifts the cycle-accurate compiled RTL FSM (`init`, `outputs`, `step`)
to a transaction-level function `Ref.Input -> Ref.Output`.
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper

@[inline, simp]
def runSteps (n : Nat) (st : TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.State) (inp : TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.Input) : TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.State :=
  match n with
  | 0 => st
  | k + 1 => runSteps k (TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.step st inp) inp

def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let st0 := TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.init
  let st1 := TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.step (TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.step st0 { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 }) { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 }
  let st2 := TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.step st1 { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 }
  let stDone := runSteps 8 st2 { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }
  let out := TheoremV.Generated.Shift_add_mul_buggy.Shift_add_mul_buggy.outputs stDone { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }
  { product := out.product }

end TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper
-- duv_rtl_fingerprint: bfa51d3ee387aeeb
