import TheoremVPhase3.Generated.FudianFadd
import TheoremVPhase3.Ref.SoftFloatF32Add

/-!
# DUV Transaction Wrapper for XiangShan Fudian `FADD(8, 24)`

Lifts the compiled combinational RTL model (`TheoremVPhase3.Generated.FudianFadd.FADD.outputs`)
to `SoftFloatF32Add.Input -> SoftFloatF32Add.Output`.
-/

namespace TheoremVPhase3.Proofs.FudianFadd.DuvWrapper

@[inline, simp]
def duv_eval (inp : TheoremVPhase3.Ref.SoftFloatF32Add.Input) :
    TheoremVPhase3.Ref.SoftFloatF32Add.Output :=
  let out := TheoremVPhase3.Generated.FudianFadd.FADD.outputs
    TheoremVPhase3.Generated.FudianFadd.FADD.init
    {
      clock := 0#1,
      reset := 0#1,
      io_a := inp.a,
      io_b := inp.b,
      io_rm := inp.rm,
    }
  { result := out.io_result, fflags := out.io_fflags }

end TheoremVPhase3.Proofs.FudianFadd.DuvWrapper
