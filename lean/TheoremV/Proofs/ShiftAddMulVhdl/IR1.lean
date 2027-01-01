import TheoremV.Ref.ShiftAddMul

/-!
# Speculated IR1 for `shift_add_mul_vhdl`

Word-level `BitVec 16` unsigned multiplication bridging:
- DUV (`TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval`): cycle-accurate 8-step VHDL shift-and-add FSM
- REF (`TheoremV.Ref.ShiftAddMul.eval`): `Nat`-level unsigned multiplication (`BitVec.ofNat 16 (a.toNat * b.toNat)`)

Separating the proof at this word-level `BitVec 16` boundary lets:
- `DUV = IR1` be discharged purely in the `BitVec` domain (e.g., via loop invariant or `bv_decide`), and
- `IR1 = REF` be discharged directly by `BitVec` arithmetic (`rfl` / `BitVec.toNat_mul`).
-/

namespace TheoremV.Proofs.ShiftAddMulVhdl.IR1

@[inline, simp]
def eval (inp : TheoremV.Ref.ShiftAddMul.Input) : TheoremV.Ref.ShiftAddMul.Output :=
  let a16 : BitVec 16 := inp.a.zeroExtend 16
  let b16 : BitVec 16 := inp.b.zeroExtend 16
  { product := a16 * b16 }

end TheoremV.Proofs.ShiftAddMulVhdl.IR1
