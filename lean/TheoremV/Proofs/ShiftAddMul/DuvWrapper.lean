import TheoremV.Generated.Shift_add_mul
import TheoremV.Ref.ShiftAddMul

/-!
# DUV Transaction Wrapper for `shift_add_mul`

Lifts the cycle-accurate compiled RTL FSM (`init`, `outputs`, `step`)
to a transaction-level function `Ref.Input -> Ref.Output`.
-/

namespace TheoremV.Proofs.ShiftAddMul.DuvWrapper

@[inline, simp]
def runSteps (n : Nat) (st : TheoremV.Generated.Shift_add_mul.Shift_add_mul.State) (inp : TheoremV.Generated.Shift_add_mul.Shift_add_mul.Input) : TheoremV.Generated.Shift_add_mul.Shift_add_mul.State :=
  match n with
  | 0 => st
  | k + 1 => runSteps k (TheoremV.Generated.Shift_add_mul.Shift_add_mul.step st inp) inp

def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let st0 := TheoremV.Generated.Shift_add_mul.Shift_add_mul.init
  let st1 := TheoremV.Generated.Shift_add_mul.Shift_add_mul.step (TheoremV.Generated.Shift_add_mul.Shift_add_mul.step st0 { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 }) { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 }
  let st2 := TheoremV.Generated.Shift_add_mul.Shift_add_mul.step st1 { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 }
  let stDone := runSteps 8 st2 { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }
  let out := TheoremV.Generated.Shift_add_mul.Shift_add_mul.outputs stDone { a := inp.a, b := inp.b, rst := 0#1, start := 0#1 }
  { product := out.product }

end TheoremV.Proofs.ShiftAddMul.DuvWrapper
-- duv_rtl_fingerprint: 31ea54b6a6f26a8e
