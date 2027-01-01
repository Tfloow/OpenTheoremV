import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul_buggy`

Word-level `BitVec 16` unsigned multiplication bridging:
- DUV (`TheoremV.Proofs.ShiftAddMulBuggy.DuvWrapper.eval`): cycle-accurate 8-step shift-and-add FSM
- REF (`TheoremV.Ref.ShiftAddMul.eval`): `Nat`-level unsigned multiplication (`BitVec.ofNat 16 (a.toNat * b.toNat)`)

Separating the proof at this `BitVec 16` word-level boundary lets:
- `DUV = IR1` stay purely in the `BitVec` domain (enabling loop-invariant reasoning or `bv_decide` to prove equivalence or pinpoint RTL defects), and
- `IR1 = REF` discharge immediately by `BitVec` / `Nat` arithmetic (`rfl`).
-/

namespace TheoremV.Proofs.ShiftAddMulBuggy.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let a16 : BitVec 16 := inp.a.zeroExtend 16
  let b16 : BitVec 16 := inp.b.zeroExtend 16
  { product := a16 * b16 }

end TheoremV.Proofs.ShiftAddMulBuggy.IR1
