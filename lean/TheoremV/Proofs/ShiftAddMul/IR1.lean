import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul`

Word-level 16-bit `BitVec` multiplication IR bridging the 8-cycle shift-and-add
RTL FSM (`TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval`) and the `Nat`-level
golden reference (`TheoremV.Ref.ShiftAddMul.eval`).

- **DUV -> IR1**: Pure `BitVec` equivalence between the unrolled 8-cycle
  shift-and-add FSM datapath and `(inp.a.zeroExtend 16) * (inp.b.zeroExtend 16)`,
  decidable directly by `bv_decide` after unfolding the RTL step definitions.
- **IR1 -> REF**: Direct `BitVec 16` multiplication to `Nat` multiplication
  correspondence (`BitVec.ofNat 16 (inp.a.toNat * inp.b.toNat)`), provable via
  `BitVec.eq_of_toNat_eq`, `BitVec.toNat_mul`, and `BitVec.toNat_zeroExtend`.
-/

namespace TheoremV.Proofs.ShiftAddMul.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  { product := (inp.a.zeroExtend 16) * (inp.b.zeroExtend 16) }

end TheoremV.Proofs.ShiftAddMul.IR1
