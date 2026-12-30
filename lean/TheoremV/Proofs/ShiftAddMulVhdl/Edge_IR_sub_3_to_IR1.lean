import TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3
import TheoremV.Proofs.ShiftAddMulVhdl.IR1
import TheoremV.Ref.ShiftAddMul

namespace TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR_sub_3_to_IR1

open TheoremV.RTL

private theorem acc_step_eq (acc mcand : BitVec 16) (mplier : BitVec 8) :
    yosysMux acc (yosysAdd false false 16 acc mcand) (slice mplier 0 1) =
      if mplier.getLsbD 0 then acc + mcand else acc := by
  have hs : (slice mplier 0 1 = 1#1) ↔ mplier.getLsbD 0 = true := by
    constructor
    · intro h
      have hb := congrArg (fun x : BitVec 1 => x.getLsbD 0) h
      simpa [slice, BitVec.getLsbD_extractLsb'] using hb
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [slice, BitVec.getLsbD_extractLsb'] using h
  simp only [yosysMux, yosysAdd, ext, Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend,
    BitVec.setWidth_eq, beq_iff_eq, hs]

private theorem mcand_step_eq (mcand : BitVec 16) :
    (slice mcand 0 15) ++ BitVec.ofNat 1 0 = mcand <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [slice, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hge : ¬ (i < 1) := by omega
    have hlt : i - 1 < 15 := by omega
    simp [hge, hlt, hi]

private theorem mplier_step_eq (mplier : BitVec 8) :
    BitVec.ofNat 1 0 ++ (slice mplier 1 7) = mplier >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [slice, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · simp [h7]
  · have heq : i = 7 := by omega
    subst heq
    simp

private theorem init_mcand_eq (a : BitVec 8) :
    BitVec.ofNat 8 0 ++ a = a.zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · have hoob : a.getLsbD i = false := BitVec.getLsbD_of_ge a i (by omega)
    simp [h8, hi, hoob]

private theorem rtlLoop_eq_loopRec (n : Nat) (acc mcand : BitVec 16) (mplier : BitVec 8) :
    TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.rtlLoop n acc mcand mplier =
      TheoremV.Proofs.ShiftAddMulVhdl.IR1.loopRec n acc mcand mplier := by
  induction n generalizing acc mcand mplier with
  | zero =>
    rfl
  | succ k ih =>
    simp only [TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.rtlLoop,
      TheoremV.Proofs.ShiftAddMulVhdl.IR1.loopRec,
      TheoremV.Proofs.ShiftAddMulVhdl.IR1.stepRec]
    rw [acc_step_eq, mcand_step_eq, mplier_step_eq]
    exact ih _ _ _

theorem ir_sub_3_eq_ir1 :
    ∀ inp,
      TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.eval inp =
      TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval inp := by
  intro inp
  simp only [TheoremV.Proofs.ShiftAddMulVhdl.IR_sub_3.eval,
    TheoremV.Proofs.ShiftAddMulVhdl.IR1.eval]
  congr 1
  rw [rtlLoop_eq_loopRec, init_mcand_eq]

end TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR_sub_3_to_IR1

#print axioms TheoremV.Proofs.ShiftAddMulVhdl.Edge_IR_sub_3_to_IR1.ir_sub_3_eq_ir1
