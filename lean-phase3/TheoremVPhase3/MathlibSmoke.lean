import TheoremV.Runtime
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Phase 3 Mathlib Smoke Verification

Confirms that the isolated `lean-phase3/` workspace builds against both
`TheoremV.Runtime` (local path dependency `../lean`) and `mathlib @ v4.29.0`
with zero `sorry` and clean standard Lean axioms.
-/

namespace TheoremVPhase3.MathlibSmoke

theorem mul_add_expand (a b c : Int) : (a + b) * c = a * c + b * c := by
  ring

theorem linarith_bound (x y : Int) (hx : 0 ≤ x) (hy : x ≤ y) : 0 ≤ y := by
  linarith

theorem bv32_add_comm (a b : BitVec 32) : a + b = b + a := by
  bv_decide

end TheoremVPhase3.MathlibSmoke

#print axioms TheoremVPhase3.MathlibSmoke.mul_add_expand
#print axioms TheoremVPhase3.MathlibSmoke.linarith_bound
#print axioms TheoremVPhase3.MathlibSmoke.bv32_add_comm
