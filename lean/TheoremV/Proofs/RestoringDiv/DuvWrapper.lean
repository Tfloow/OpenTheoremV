import TheoremV.Generated.Restoring_div
import TheoremV.Ref.RestoringDiv

/-!
# DUV Transaction Wrapper for `restoring_div`

Lifts the cycle-accurate compiled RTL FSM (`init`, `outputs`, `step`)
to a transaction-level function `Ref.Input -> Ref.Output`.
-/

namespace TheoremV.Proofs.RestoringDiv.DuvWrapper

@[inline, simp]
def runSteps (n : Nat) (st : TheoremV.Generated.Restoring_div.Restoring_div.State) (inp : TheoremV.Generated.Restoring_div.Restoring_div.Input) : TheoremV.Generated.Restoring_div.Restoring_div.State :=
  match n with
  | 0 => st
  | k + 1 => runSteps k (TheoremV.Generated.Restoring_div.Restoring_div.step st inp) inp

def eval (inp : TheoremV.Ref.RestoringDiv.Input) : TheoremV.Ref.RestoringDiv.Output :=
  let st0 := TheoremV.Generated.Restoring_div.Restoring_div.init
  let st1 := TheoremV.Generated.Restoring_div.Restoring_div.step (TheoremV.Generated.Restoring_div.Restoring_div.step st0 { dividend := 0#8, divisor := 0#8, rst := 1#1, start := 0#1 }) { dividend := 0#8, divisor := 0#8, rst := 1#1, start := 0#1 }
  let st2 := TheoremV.Generated.Restoring_div.Restoring_div.step st1 { dividend := inp.dividend, divisor := inp.divisor, rst := 0#1, start := 1#1 }
  let stDone := runSteps 8 st2 { dividend := inp.dividend, divisor := inp.divisor, rst := 0#1, start := 0#1 }
  let out := TheoremV.Generated.Restoring_div.Restoring_div.outputs stDone { dividend := inp.dividend, divisor := inp.divisor, rst := 0#1, start := 0#1 }
  { quotient := out.quotient, remainder := out.remainder }

end TheoremV.Proofs.RestoringDiv.DuvWrapper
-- duv_rtl_fingerprint: c99f5e1c08e2ab32
