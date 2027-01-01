import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul`

Word-level `BitVec 16` multiplication bridging:
- DUV (`TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval`): cycle-accurate 8-step shift-and-add FSM
- REF (`TheoremV.Ref.ShiftAddMul.eval`): `Nat`-level unsigned multiplication (`BitVec.ofNat 16 (a.toNat * b.toNat)`)

Separating the proof at this boundary lets:
- `DUV = IR1` discharge purely in the `BitVec` domain (e.g., via `simp` + `bv_decide`), and
- `IR1 = REF` discharge purely by `BitVec.toNat` arithmetic (`BitVec.toNat_mul`, `BitVec.toNat_setWidth`).
-/

namespace TheoremV.Proofs.ShiftAddMul.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let a16 : BitVec 16 := inp.a.zeroExtend 16
  let b16 : BitVec 16 := inp.b.zeroExtend 16
  { product := a16 * b16 }

end TheoremV.Proofs.ShiftAddMul.IR1
