import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul_buggy`

Word-level 16-bit `BitVec` multiplication IR bridging the 8-cycle shift-and-add
RTL FSM (`TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval`) and the `Nat`-level
golden reference (`TheoremV.Ref.ShiftAddMul.eval`).

- **DUV -> IR1**: Pure `BitVec` equivalence obligation between the unrolled
  8-cycle shift-and-add RTL datapath and `(inp.a.zeroExtend 16) * (inp.b.zeroExtend 16)`,
  decidable directly by `bv_decide` (which either proves equivalence or returns
  a concrete counterexample exposing any RTL bug).
- **IR1 -> REF**: Direct correspondence between 16-bit zero-extended `BitVec`
  multiplication and `BitVec.ofNat 16 (inp.a.toNat * inp.b.toNat)`.
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := (inp.a.zeroExtend 16) * (inp.b.zeroExtend 16) }

end TheoremV.Proofs.ShiftAddMulBuggy.IR1
