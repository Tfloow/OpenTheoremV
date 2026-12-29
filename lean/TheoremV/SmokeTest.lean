import Std.Tactic.BVDecide
import TheoremV.Runtime

namespace TheoremV.SmokeTest

open TheoremV.RTL

/-- Smoke test 1: 32-bit unsigned add commutativity via `bv_decide`. -/
theorem add32_comm (a b : BitVec 32) :
    yosysAdd false false 32 a b = yosysAdd false false 32 b a := by
  simp [yosysAdd, ext]
  bv_decide

/-- Smoke test 2: Hacker's Delight identity `(a & b) + (a | b) = a + b` via `bv_decide` (LRAT). -/
theorem and_or_add_identity (a b : BitVec 32) :
    yosysAdd false false 32 (yosysAnd false false 32 a b) (yosysOr false false 32 a b) =
    yosysAdd false false 32 a b := by
  simp [yosysAdd, yosysAnd, yosysOr, ext]
  bv_decide

/-- Smoke test 3: 32-bit mux + XOR cancellation. -/
theorem mux_xor_cancel (a b : BitVec 32) (s : BitVec 1) :
    yosysXor false false 32 (yosysMux a b s) (yosysMux a b s) = 0#32 := by
  simp [yosysXor, yosysMux, ext]

end TheoremV.SmokeTest

#print axioms TheoremV.SmokeTest.add32_comm
#print axioms TheoremV.SmokeTest.and_or_add_identity
#print axioms TheoremV.SmokeTest.mux_xor_cancel
