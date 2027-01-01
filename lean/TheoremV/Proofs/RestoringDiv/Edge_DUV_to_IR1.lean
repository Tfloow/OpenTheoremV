import TheoremV.Proofs.RestoringDiv.DuvWrapper
import TheoremV.Proofs.RestoringDiv.IR1

/-!
# Proof Edge: `DUV ≡ IR1` for `restoring_div`

Proves that the cycle-accurate compiled RTL FSM transaction wrapper
(`TheoremV.Proofs.RestoringDiv.DuvWrapper.eval`) is bit-exactly equivalent
to the pure word-level `BitVec` restoring-division model
(`TheoremV.Proofs.RestoringDiv.IR1.eval`).
-/

namespace TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

private theorem ofBool_eq_one (b : Bool) :
    (TheoremV.RTL.ofBool 1 b == 1#1) = b := by
  cases b <;> rfl

private theorem zeroExtend_self_bv {n : Nat} (x : BitVec n) :
    x.zeroExtend n = x := by
  simp [BitVec.zeroExtend, BitVec.setWidth_eq]

private theorem step_busy (done : BitVec 1) (cnt : BitVec 4) (rem : BitVec 9) (q : BitVec 8)
    (d : BitVec 8) (dividend divisor : BitVec 8) :
    TheoremV.Generated.Restoring_div.Restoring_div.step
      { procdff_74 := done
        procdff_75 := 1#1
        procdff_76 := cnt
        procdff_77 := rem
        procdff_78 := q
        procdff_79 := d }
      { dividend := dividend, divisor := divisor, rst := 0#1, start := 0#1 } =
    { procdff_74 := if cnt == 1#4 then 1#1 else done
      procdff_75 := if cnt == 1#4 then 0#1 else 1#1
      procdff_76 := if cnt == 1#4 then 0#4 else cnt - 1#4
      procdff_77 := (IR1.divStep d { rem := rem, q := q }).rem
      procdff_78 := (IR1.divStep d { rem := rem, q := q }).q
      procdff_79 := d } := by
  have h01 : (0#1 == 1#1) = false := by rfl
  have h11 : (1#1 == 1#1) = true := by rfl
  unfold TheoremV.Generated.Restoring_div.Restoring_div.step IR1.divStep
  simp only [TheoremV.RTL.yosysMux, TheoremV.RTL.yosysEq, TheoremV.RTL.yosysGe,
    TheoremV.RTL.yosysSub, TheoremV.RTL.ext, TheoremV.RTL.slice, ofBool_eq_one,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, h01, h11]
  have hz4 : ∀ x : BitVec 4, BitVec.zeroExtend (max 4 4) x = x := zeroExtend_self_bv
  have hz4' : ∀ x : BitVec 4, BitVec.zeroExtend 4 x = x := zeroExtend_self_bv
  have hz9 : ∀ x : BitVec (8 + 1), BitVec.zeroExtend (max (8 + 1) (1 + 8)) x = x := zeroExtend_self_bv
  have hz9a : ∀ x : BitVec (8 + 1), BitVec.zeroExtend 9 x = x := zeroExtend_self_bv
  simp only [hz4, hz4', hz9, hz9a]
  rfl

theorem duv_eq_ir1 :
    ∀ inp,
      TheoremV.Proofs.RestoringDiv.DuvWrapper.eval inp =
      TheoremV.Proofs.RestoringDiv.IR1.eval inp := by
  intro inp
  unfold TheoremV.Proofs.RestoringDiv.DuvWrapper.eval
  unfold TheoremV.Proofs.RestoringDiv.IR1.eval
  have hst1 :
      TheoremV.Generated.Restoring_div.Restoring_div.step
        (TheoremV.Generated.Restoring_div.Restoring_div.step
          TheoremV.Generated.Restoring_div.Restoring_div.init
          { dividend := 0#8, divisor := 0#8, rst := 1#1, start := 0#1 })
        { dividend := 0#8, divisor := 0#8, rst := 1#1, start := 0#1 } =
      { procdff_74 := 0#1, procdff_75 := 0#1, procdff_76 := 0#4,
        procdff_77 := 0#9, procdff_78 := 0#8, procdff_79 := 0#8 } := by
    rfl
  have hst2 :
      TheoremV.Generated.Restoring_div.Restoring_div.step
        { procdff_74 := 0#1, procdff_75 := 0#1, procdff_76 := 0#4,
          procdff_77 := 0#9, procdff_78 := 0#8, procdff_79 := 0#8 }
        { dividend := inp.dividend, divisor := inp.divisor, rst := 0#1, start := 1#1 } =
      { procdff_74 := 0#1, procdff_75 := 1#1, procdff_76 := 8#4,
        procdff_77 := 0#9, procdff_78 := inp.dividend, procdff_79 := inp.divisor } := by
    simp [TheoremV.Generated.Restoring_div.Restoring_div.step]
  dsimp only
  rw [hst1, hst2]
  have hcnt :
      (8#4 == 1#4) = false ∧ (7#4 == 1#4) = false ∧ (6#4 == 1#4) = false ∧
      (5#4 == 1#4) = false ∧ (4#4 == 1#4) = false ∧ (3#4 == 1#4) = false ∧
      (2#4 == 1#4) = false ∧ (1#4 == 1#4) = true ∧
      (8#4 - 1#4) = 7#4 ∧ (7#4 - 1#4) = 6#4 ∧ (6#4 - 1#4) = 5#4 ∧
      (5#4 - 1#4) = 4#4 ∧ (4#4 - 1#4) = 3#4 ∧ (3#4 - 1#4) = 2#4 ∧
      (2#4 - 1#4) = 1#4 := by
    decide
  rcases hcnt with ⟨hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hs8, hs7, hs6, hs5, hs4, hs3, hs2⟩
  simp only [DuvWrapper.runSteps, step_busy,
    hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hs8, hs7, hs6, hs5, hs4, hs3, hs2,
    Bool.false_eq_true, ↓reduceIte, IR1.divLoop]
  simp [TheoremV.Generated.Restoring_div.Restoring_div.outputs]

end TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1

#print axioms TheoremV.Proofs.RestoringDiv.Edge_DUV_to_IR1.duv_eq_ir1
