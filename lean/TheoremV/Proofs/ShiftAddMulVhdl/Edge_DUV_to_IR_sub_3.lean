import TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper
import TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR_sub_3

open TheoremV.Generated.Shift_add_mul_vhdl
open TheoremV.RTL

private theorem runSteps_active_eq_rtlLoop
    (n : Nat) (acc mcand : BitVec 16) (mplier : BitVec 8) (done : BitVec 1)
    (a b : BitVec 8) (hn : n ≤ 8) :
    (TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.runSteps n
      { procdff_51 := mplier
        procdff_52 := mcand
        procdff_53 := acc
        procdff_54 := BitVec.ofNat 4 n
        procdff_55 := done
        procdff_56 := BitVec.ofNat 1 1 }
      { a := a, b := b, rst := 0#1, start := 0#1 }).procdff_53
    = TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.rtlLoop n acc mcand mplier := by
  induction n generalizing acc mcand mplier done with
  | zero =>
    rfl
  | succ k ih =>
    cases k with
    | zero =>
      unfold TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.runSteps
        TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.rtlLoop
        Shift_add_mul_vhdl.step
      simp only [TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.runSteps,
        TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.rtlLoop]
      simp [yosysMux, ext]
    | succ j =>
      have heq : yosysEq false false 1 (BitVec.ofNat 4 (j + 2)) (BitVec.ofNat 4 1) = 0#1 := by
        have hne : (BitVec.ofNat 4 (j + 2) == BitVec.ofNat 4 1) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : j + 2 < 16)] at this
        change (if (BitVec.ofNat 4 (j + 2) == BitVec.ofNat 4 1) = true then 1#1 else 0#1) = 0#1
        rw [hne]
        rfl
      have hsub : yosysSub false false 4 (BitVec.ofNat 4 (j + 2)) (BitVec.ofNat 4 1) =
          BitVec.ofNat 4 (j + 1) := by
        simp only [yosysSub, ext, Bool.false_eq_true, ↓reduceIte,
          BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j + 2 < 16),
          Nat.mod_eq_of_lt (by omega : j + 1 < 16)]
        omega
      have hstep :
          Shift_add_mul_vhdl.step
            { procdff_51 := mplier
              procdff_52 := mcand
              procdff_53 := acc
              procdff_54 := BitVec.ofNat 4 (j + 2)
              procdff_55 := done
              procdff_56 := BitVec.ofNat 1 1 }
            { a := a, b := b, rst := 0#1, start := 0#1 }
          = { procdff_51 := BitVec.ofNat 1 0 ++ slice mplier 1 7
              procdff_52 := slice mcand 0 15 ++ BitVec.ofNat 1 0
              procdff_53 := yosysMux acc (yosysAdd false false 16 acc mcand) (slice mplier 0 1)
              procdff_54 := BitVec.ofNat 4 (j + 1)
              procdff_55 := done
              procdff_56 := BitVec.ofNat 1 1 } := by
        unfold Shift_add_mul_vhdl.step
        dsimp only []
        rw [heq, hsub]
        have hzero1 : (BitVec.ofNat 1 0 == 1#1) = false := rfl
        have hone1 : (BitVec.ofNat 1 1 == 1#1) = true := rfl
        simp only [yosysMux, hzero1, hone1, Bool.false_eq_true, ↓reduceIte]
      rw [TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.runSteps, hstep]
      exact ih _ _ _ _ (by omega)

theorem duv_eq_ir_sub_3 :
    ∀ inp,
      TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval inp =
        TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.eval inp := by
  intro inp
  unfold TheoremV.Proofs.ShiftAddMulVhdl.DuvWrapper.eval
    TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.eval
  dsimp only []
  have hst_rst : ∀ st : Shift_add_mul_vhdl.State,
      Shift_add_mul_vhdl.step st { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 }
      = { procdff_51 := 0#8
          procdff_52 := 0#16
          procdff_53 := 0#16
          procdff_54 := 0#4
          procdff_55 := 0#1
          procdff_56 := 0#1 } := by
    intro st
    unfold Shift_add_mul_vhdl.step
    simp only [yosysMux]
    rfl
  have hst2 :
      Shift_add_mul_vhdl.step
        { procdff_51 := 0#8
          procdff_52 := 0#16
          procdff_53 := 0#16
          procdff_54 := 0#4
          procdff_55 := 0#1
          procdff_56 := 0#1 }
        { a := inp.a, b := inp.b, rst := 0#1, start := 1#1 }
      = { procdff_51 := inp.b
          procdff_52 := BitVec.ofNat 8 0 ++ inp.a
          procdff_53 := BitVec.ofNat 16 0
          procdff_54 := BitVec.ofNat 4 8
          procdff_55 := BitVec.ofNat 1 0
          procdff_56 := BitVec.ofNat 1 1 } := by
    unfold Shift_add_mul_vhdl.step
    simp only [yosysMux]
    rfl
  rw [hst_rst, hst2]
  simp only [Shift_add_mul_vhdl.outputs]
  exact congrArg TheoremV.Ref.ShiftAddMul.Output.mk
    (runSteps_active_eq_rtlLoop 8 (BitVec.ofNat 16 0) (BitVec.ofNat 8 0 ++ inp.a) inp.b
      (BitVec.ofNat 1 0) inp.a inp.b (Nat.le_refl 8))

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR_sub_3

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_DUV_to_IR_sub_3.duv_eq_ir_sub_3
