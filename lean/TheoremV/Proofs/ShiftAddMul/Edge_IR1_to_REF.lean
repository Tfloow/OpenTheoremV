import TheoremV.Proofs.ShiftAddMul.IR1
import TheoremV.Ref.ShiftAddMul

/-!
# Equivalence Proof: `ShiftAddMul` IR1 → REF

Proves that the word-level 16-bit `BitVec` multiplication IR (`IR1.eval`)
agrees with the `Nat`-level golden reference (`Ref.ShiftAddMul.eval`) for all
8-bit inputs `(a, b)`.
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

theorem ir1_eq_ref :
    ∀ inp, TheoremV.Proofs.ShiftAddMul.IR1.eval inp = TheoremV.Ref.ShiftAddMul.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMul.IR1.eval, TheoremV.Ref.ShiftAddMul.eval]
  congr 1

end TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_IR1_to_REF.ir1_eq_ref
