import TheoremV.Proofs.ShiftAddMul.DuvWrapper
import TheoremV.Proofs.ShiftAddMul.IR_sub_4

/-!
# Equivalence Proof: `ShiftAddMul` DUV → IR_sub_4

Proves that the cycle-accurate 6-register RTL FSM transaction wrapper
(`DuvWrapper.eval`) produces the exact same `product` as the 3-register
RTL datapath recurrence (`IR_sub_4.eval`) for all 8-bit inputs `(a, b)`,
by eliminating the FSM control registers (`procdff_71`, `procdff_72`, `procdff_73`).
-/

namespace TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR_sub_4

open TheoremV.RTL
open TheoremV.Generated.Shift_add_mul.Shift_add_mul

private theorem step_reset (st : State) :
    step st { a := 0#8, b := 0#8, rst := 1#1, start := 0#1 } =
      { procdff_71 := 0#1, procdff_72 := 0#1, procdff_73 := 0#4,
        procdff_74 := 0#16, procdff_75 := 0#16, procdff_76 := 0#8 } := by
  simp [step]

private theorem step_start (a b : BitVec 8) :
    step
      { procdff_71 := 0#1, procdff_72 := 0#1, procdff_73 := 0#4,
        procdff_74 := 0#16, procdff_75 := 0#16, procdff_76 := 0#8 }
      { a := a, b := b, rst := 0#1, start := 1#1 } =
      { procdff_71 := 0#1, procdff_72 := 1#1, procdff_73 := 8#4,
        procdff_74 := 0#16, procdff_75 := BitVec.ofNat 8 0 ++ a, procdff_76 := b } := by
  simp [step]

private theorem mux_one {w : Nat} (a b : BitVec w) : yosysMux a b 1#1 = b := by
  simp [yosysMux]

private theorem mux_zero {w : Nat} (a b : BitVec w) : yosysMux a b 0#1 = a := by
  simp [yosysMux]

private theorem step_active_gt1
    (done : BitVec 1) (k : BitVec 4) (acc aReg : BitVec 16) (bReg : BitVec 8) (a b : BitVec 8)
    (hne : k ≠ 1#4) :
    step
      { procdff_71 := done, procdff_72 := 1#1, procdff_73 := k,
        procdff_74 := acc, procdff_75 := aReg, procdff_76 := bReg }
      { a := a, b := b, rst := 0#1, start := 0#1 } =
      { procdff_71 := done,
        procdff_72 := 1#1,
        procdff_73 := yosysSub false false 4 k (BitVec.ofNat 4 1),
        procdff_74 := yosysMux acc (yosysAdd false false 16 acc aReg) (slice bReg 0 1),
        procdff_75 := (slice aReg 0 15) ++ BitVec.ofNat 1 0,
        procdff_76 := BitVec.ofNat 1 0 ++ (slice bReg 1 7) } := by
  dsimp only [step]
  have heq : yosysEq false false 1 k (BitVec.ofNat 4 1) = 0#1 := by
    simpa [yosysEq, ext, ofBool] using hne
  rw [heq]
  simp only [mux_one, mux_zero]

private theorem step_active_one
    (done : BitVec 1) (acc aReg : BitVec 16) (bReg : BitVec 8) (a b : BitVec 8) :
    step
      { procdff_71 := done, procdff_72 := 1#1, procdff_73 := 1#4,
        procdff_74 := acc, procdff_75 := aReg, procdff_76 := bReg }
      { a := a, b := b, rst := 0#1, start := 0#1 } =
      { procdff_71 := 1#1,
        procdff_72 := 0#1,
        procdff_73 := 0#4,
        procdff_74 := yosysMux acc (yosysAdd false false 16 acc aReg) (slice bReg 0 1),
        procdff_75 := (slice aReg 0 15) ++ BitVec.ofNat 1 0,
        procdff_76 := BitVec.ofNat 1 0 ++ (slice bReg 1 7) } := by
  dsimp only [step]
  have heq : yosysEq false false 1 (1#4) (BitVec.ofNat 4 1) = 1#1 := by
    simp [yosysEq, ext, ofBool]
  rw [heq]
  simp only [mux_one, mux_zero]

private theorem runSteps_active_eq_rtlLoop
    (n : Nat) (hn : 1 ≤ n) (hn_le : n ≤ 8)
    (done : BitVec 1) (acc aReg : BitVec 16) (bReg : BitVec 8) (a b : BitVec 8) :
    (DuvWrapper.runSteps n
      { procdff_71 := done, procdff_72 := 1#1, procdff_73 := BitVec.ofNat 4 n,
        procdff_74 := acc, procdff_75 := aReg, procdff_76 := bReg }
      { a := a, b := b, rst := 0#1, start := 0#1 }).procdff_74 =
      IR_sub_4.rtlLoop n acc aReg bReg := by
  induction n generalizing done acc aReg bReg with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [DuvWrapper.runSteps, IR_sub_4.rtlLoop]
      rw [show BitVec.ofNat 4 1 = 1#4 from rfl, step_active_one]
    | succ m =>
      have hne : BitVec.ofNat 4 (m + 2) ≠ 1#4 := by
        intro h
        have ht := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at ht
        omega
      have hsub : yosysSub false false 4 (BitVec.ofNat 4 (m + 2)) (BitVec.ofNat 4 1) =
          BitVec.ofNat 4 (m + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [yosysSub, ext, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      simp only [DuvWrapper.runSteps, IR_sub_4.rtlLoop]
      rw [step_active_gt1 done (BitVec.ofNat 4 (m + 2)) acc aReg bReg a b hne, hsub]
      exact ih (by omega) (by omega) done _ _ _

theorem duv_eq_ir_sub_4 :
    ∀ inp, TheoremV.Proofs.ShiftAddMul.DuvWrapper.eval inp = TheoremV.Proofs.ShiftAddMul.IR_sub_4.eval inp := by
  intro inp
  simp only [DuvWrapper.eval, IR_sub_4.eval, outputs]
  rw [step_reset, step_start]
  exact congrArg TheoremV.Ref.ShiftAddMul.Output.mk
    (runSteps_active_eq_rtlLoop 8 (by omega) (by omega) 0#1
      (BitVec.ofNat 16 0) (BitVec.ofNat 8 0 ++ inp.a) inp.b inp.a inp.b)

end TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR_sub_4

#print axioms TheoremV.Proofs.ShiftAddMul.Edge_DUV_to_IR_sub_4.duv_eq_ir_sub_4
