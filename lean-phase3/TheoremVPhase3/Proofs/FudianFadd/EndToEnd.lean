import TheoremVPhase3.Proofs.FudianFadd.DuvWrapper
import TheoremVPhase3.Proofs.FudianFadd.IR1
import TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1
import TheoremVPhase3.Proofs.FudianFadd.Edge_IR1_to_REF

/-!
# End-to-End Formal Equivalence Proof for XiangShan Fudian `FADD(8, 24)`

Composes the two Speculated-IR edge proofs (`Edge_DUV_to_IR1.duv_eq_ir1` and
`Edge_IR1_to_REF.ir1_eq_ref`) via `Eq.trans` to prove bit-exact functional
equivalence between the compiled XiangShan Fudian `FADD(8, 24)` RTL
(`DuvWrapper.duv_eval`) and Berkeley SoftFloat 3e (`SoftFloatF32Add.eval`,
`SPECIALIZE_TYPE=RISCV`, tininess after rounding) across all valid IEEE-754
single-precision inputs and all 5 RISC-V rounding modes (`inp.rm.toNat < 5`).
-/

namespace TheoremVPhase3.Proofs.FudianFadd.EndToEnd

open TheoremVPhase3.Ref.SoftFloatF32Add (Input)

theorem duv_equiv_ref (inp : Input) (hpre : inp.rm.toNat < 5) :
    TheoremVPhase3.Proofs.FudianFadd.DuvWrapper.duv_eval inp =
    TheoremVPhase3.Ref.SoftFloatF32Add.eval inp :=
  Eq.trans
    (TheoremVPhase3.Proofs.FudianFadd.Edge_DUV_to_IR1.duv_eq_ir1 inp hpre)
    (TheoremVPhase3.Proofs.FudianFadd.Edge_IR1_to_REF.ir1_eq_ref inp hpre)

end TheoremVPhase3.Proofs.FudianFadd.EndToEnd

#print axioms TheoremVPhase3.Proofs.FudianFadd.EndToEnd.duv_equiv_ref
