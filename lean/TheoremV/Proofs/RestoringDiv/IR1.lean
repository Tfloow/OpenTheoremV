import TheoremV.Ref.RestoringDiv

/-!
# Speculated IR1 for `restoring_div`

Word-level 8-bit `BitVec` unsigned division/remainder IR bridging the 8-cycle
restoring-division RTL FSM (`TheoremV.Proofs.RestoringDiv.DuvWrapper.eval`)
and the `Nat`-level golden reference (`TheoremV.Ref.RestoringDiv.eval`).

- **DUV -> IR1**: Pure `BitVec` equivalence between the unrolled 8-cycle
  restoring-division FSM datapath and word-level `BitVec` unsigned division
  (`/` and `%`) with divide-by-zero returning `quotient = 255#8` and
  `remainder = inp.dividend`, amenable to `bv_decide` (or step-by-step
  subdivision if needed).
- **IR1 -> REF**: Direct `BitVec 8` to `Nat` correspondence via
  `BitVec.eq_of_toNat_eq`, `BitVec.toNat_udiv`, and `BitVec.toNat_umod`.
-/

namespace TheoremV.Proofs.RestoringDiv.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.RestoringDiv.Input) : TheoremV.Ref.RestoringDiv.Output :=
  if inp.divisor == 0#8 then
    { quotient := 255#8, remainder := inp.dividend }
  else
    { quotient := inp.dividend / inp.divisor, remainder := inp.dividend % inp.divisor }

end TheoremV.Proofs.RestoringDiv.IR1
