import TheoremVPhase3.Generated.FudianFmul
import TheoremVPhase3.Ref.SoftFloatF32Mul

/-!
# DUV Transaction Wrapper for XiangShan Fudian `FMUL(8, 24)`

Lifts the compiled combinational RTL model (`TheoremVPhase3.Generated.FudianFmul.FMUL.outputs`)
to `SoftFloatF32Mul.Input -> SoftFloatF32Mul.Output`.
-/

namespace TheoremVPhase3.Proofs.FudianFmul.DuvWrapper

@[inline, simp]
def duv_eval (inp : TheoremVPhase3.Ref.SoftFloatF32Mul.Input) :
    TheoremVPhase3.Ref.SoftFloatF32Mul.Output :=
  let out := TheoremVPhase3.Generated.FudianFmul.FMUL.outputs
    TheoremVPhase3.Generated.FudianFmul.FMUL.init
    {
      clock := 0#1,
      reset := 0#1,
      io_a := inp.a,
      io_b := inp.b,
      io_rm := inp.rm,
    }
  { result := out.io_result, fflags := out.io_fflags }

end TheoremVPhase3.Proofs.FudianFmul.DuvWrapper
