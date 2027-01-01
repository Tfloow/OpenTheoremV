import TheoremV.Ref.RestoringDiv

/-!
# Speculated IR1 for `restoring_div`

Pure word-level `BitVec` restoring-division model bridging:
- DUV (`TheoremV.Proofs.RestoringDiv.DuvWrapper.eval`), the cycle-accurate
  Yosys-compiled RTL FSM with reset/start handshaking and control registers
  (`busy`, `done`, `cnt`), and
- REF (`TheoremV.Ref.RestoringDiv.eval`), the `Nat`-based division/remainder
  specification with RISC-V division-by-zero semantics (`quotient = 255`,
  `remainder = dividend`).

`IR1` eliminates all FSM control state and Yosys cell wrappers, isolating the
8-iteration restoring-division datapath `(rem, q)` in a `bv_decide`-friendly
`BitVec` form (no tuple/struct branching inside `if`) so:
1. `DUV ≡ IR1` reduces to single-step FSM abstraction plus 8 concrete cycle rewrites.
2. `IR1 ≡ REF` reduces cleanly to pure `BitVec` restoring-division correctness
   (provable directly via `bv_decide` or loop invariant) plus `BitVec`/`Nat` bridging.
-/

namespace TheoremV.Proofs.RestoringDiv.IR1

/-- Pure restoring-division datapath state (9-bit partial remainder, 8-bit shift/quotient register). -/
structure DivState where
  rem : BitVec 9
  q   : BitVec 8
  deriving Repr, DecidableEq, BEq

/-- One restoring-division iteration shifting `q`'s MSB into `rem[7:0]` and conditionally subtracting `d`. -/
@[inline]
def divStep (d : BitVec 8) (s : DivState) : DivState :=
  let nextRem : BitVec 9 := (s.rem.extractLsb' 0 8) ++ (s.q.extractLsb' 7 1)
  let dExt : BitVec 9 := 0#1 ++ d
  let ge : Bool := BitVec.ule dExt nextRem
  { rem := if ge then nextRem - dExt else nextRem
    q   := if ge then (s.q.extractLsb' 0 7) ++ 1#1 else (s.q.extractLsb' 0 7) ++ 0#1 }

/-- Execute `n` restoring-division iterations for fixed divisor `d`. -/
@[inline]
def divLoop (n : Nat) (d : BitVec 8) (s : DivState) : DivState :=
  match n with
  | 0 => s
  | k + 1 => divLoop k d (divStep d s)

/-- Transaction-level Speculated IR1 evaluation matching `TheoremV.Ref.RestoringDiv`. -/
@[inline]
def eval (inp : TheoremV.Ref.RestoringDiv.Input) : TheoremV.Ref.RestoringDiv.Output :=
  let final := divLoop 8 inp.divisor { rem := 0#9, q := inp.dividend }
  { quotient := final.q, remainder := final.rem.extractLsb' 0 8 }

end TheoremV.Proofs.RestoringDiv.IR1
