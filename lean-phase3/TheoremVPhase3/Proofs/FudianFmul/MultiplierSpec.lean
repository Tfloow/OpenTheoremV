import Mathlib.Data.BitVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import TheoremVPhase3.Generated.FudianFmul
import TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs

/-!
# Algebraic Proof of XiangShan Fudian `Multiplier` (25×25 Booth + Wallace Tree)

Proves `Multiplier.out_io_result` equals `(zeroExtend 50 io_a) * (zeroExtend 50 io_b)`
for 24-bit unsigned significands (`io_a = 0#1 ++ a`, `io_b = 0#1 ++ b`) without SAT
bit-blasting 25×25 multiplication:
1. Standalone zero-`let` per-column (`k = 0..49`) algebraic conservation lemmas over the
   264 hierarchical `C22`/`C32`/`C53` compressors in `CommRing (BitVec 50)`.
2. O(50) direct-term telescoping eliminating all internal carries without invoking
   `ring` or `linear_combination` inside the full netlist context.
3. Standalone Radix-4 Booth partial-product & sign-extension identity in `BitVec 50`.
-/

set_option maxHeartbeats 1600000

namespace TheoremVPhase3.Proofs.FudianFmul.MultiplierSpec

open TheoremV.RTL
open TheoremVPhase3.Generated.FudianFmul
open TheoremVPhase3.Proofs.FudianFmul.SubmoduleSpecs

@[inline]
def z50 (b : BitVec 1) : BitVec 50 := BitVec.zeroExtend 50 b

-- ---------------------------------------------------------------------------
-- 1. BitVec 50 Ring, Telescoping & Booth Encoding Lemmas
-- ---------------------------------------------------------------------------

theorem z50_zero : z50 (BitVec.ofNat 1 0) = (0 : BitVec 50) := by decide
theorem z50_one : z50 (BitVec.ofNat 1 1) = (1 : BitVec 50) := by decide

theorem c22_ring (a b : BitVec 1) :
    z50 (C22.out_io_out_0 C22.init { io_in_0 := a, io_in_1 := b }) +
    (2 : BitVec 50) * z50 (C22.out_io_out_1 C22.init { io_in_0 := a, io_in_1 := b }) =
    z50 a + z50 b := by
  revert a b; decide

theorem c32_ring (a b c : BitVec 1) :
    z50 (C32.out_io_out_0 C32.init { io_in_0 := a, io_in_1 := b, io_in_2 := c }) +
    (2 : BitVec 50) * z50 (C32.out_io_out_1 C32.init { io_in_0 := a, io_in_1 := b, io_in_2 := c }) =
    z50 a + z50 b + z50 c := by
  revert a b c; decide

theorem c53_ring (a b c d e : BitVec 1) :
    z50 (C53.out_io_out_0 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) +
    (2 : BitVec 50) * z50 (C53.out_io_out_1 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) +
    (2 : BitVec 50) * z50 (C53.out_io_out_2 C53.init { io_in_0 := a, io_in_1 := b, io_in_2 := c, io_in_3 := d, io_in_4 := e }) =
    z50 a + z50 b + z50 c + z50 d + z50 e := by
  revert a b c d e; decide

theorem c22_col49_ring (a b : BitVec 1) :
    (562949953421312 : BitVec 50) * z50 (C22.out_io_out_0 C22.init { io_in_0 := a, io_in_1 := b }) =
    (562949953421312 : BitVec 50) * (z50 a + z50 b) := by
  revert a b; decide

theorem telescope_step {F L Cprev Ccur f l : BitVec 50} (w w2 : BitVec 50)
    (hw : (2 : BitVec 50) * w = w2)
    (hacc : F + w * Cprev = L)
    (hcol : f + (2 : BitVec 50) * Ccur = l + Cprev) :
    (F + w * f) + w2 * Ccur = L + w * l := by
  rw [← hw]
  linear_combination hacc + w * hcol

theorem telescope_final {F L Cprev f l : BitVec 50}
    (hacc : F + (562949953421312 : BitVec 50) * Cprev = L)
    (hcol : (562949953421312 : BitVec 50) * f = (562949953421312 : BitVec 50) * (l + Cprev)) :
    F + (562949953421312 : BitVec 50) * f = L + (562949953421312 : BitVec 50) * l := by
  linear_combination hacc + hcol

theorem bv_append_to_bv50_step {n : Nat} (hi : BitVec n) (lo : BitVec 1) :
    BitVec.zeroExtend 50 (BitVec.append hi lo) =
    (2 : BitVec 50) * BitVec.zeroExtend 50 hi + z50 lo := by
  apply BitVec.eq_of_toNat_eq
  have happ : (BitVec.append hi lo).toNat = hi.toNat * 2 + lo.toNat := by
    have h := BitVec.toNat_append hi lo
    have hlo : lo.toNat < 2 := lo.isLt
    have hsh := Nat.shiftLeft_add_eq_or_of_lt (a := hi.toNat) (b := lo.toNat) (i := 1) (by omega)
    simpa [Nat.shiftLeft_eq] using h.trans hsh.symm
  simp only [z50, BitVec.zeroExtend, BitVec.toNat_setWidth, happ, BitVec.toNat_add, BitVec.toNat_mul]
  have hlo : lo.toNat < 2 := lo.isLt
  have h2 : (2 : BitVec 50).toNat = 2 := by decide
  have hlo50 : lo.toNat % 2 ^ 50 = lo.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h2, hlo50, Nat.mul_comm 2 (hi.toNat % 2 ^ 50), Nat.mod_mul_mod]
  omega

theorem bv_append_to_bv50_four (hi : BitVec 46) :
    BitVec.zeroExtend 50 (BitVec.append hi (BitVec.ofNat 4 0)) =
    (16 : BitVec 50) * BitVec.zeroExtend 50 hi := by
  bv_decide

theorem bv_zeroExtend_self (x : BitVec 50) : BitVec.zeroExtend 50 x = x := by
  bv_decide

private theorem add_expand (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47 s48 s49 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 : BitVec 1) :
    yosysAdd false false 50 (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (s49) (s48) : BitVec 2)) (s47) : BitVec 3)) (s46) : BitVec 4)) (s45) : BitVec 5)) (s44) : BitVec 6)) (s43) : BitVec 7)) (s42) : BitVec 8)) (s41) : BitVec 9)) (s40) : BitVec 10)) (s39) : BitVec 11)) (s38) : BitVec 12)) (s37) : BitVec 13)) (s36) : BitVec 14)) (s35) : BitVec 15)) (s34) : BitVec 16)) (s33) : BitVec 17)) (s32) : BitVec 18)) (s31) : BitVec 19)) (s30) : BitVec 20)) (s29) : BitVec 21)) (s28) : BitVec 22)) (s27) : BitVec 23)) (s26) : BitVec 24)) (s25) : BitVec 25)) (s24) : BitVec 26)) (s23) : BitVec 27)) (s22) : BitVec 28)) (s21) : BitVec 29)) (s20) : BitVec 30)) (s19) : BitVec 31)) (s18) : BitVec 32)) (s17) : BitVec 33)) (s16) : BitVec 34)) (s15) : BitVec 35)) (s14) : BitVec 36)) (s13) : BitVec 37)) (s12) : BitVec 38)) (s11) : BitVec 39)) (s10) : BitVec 40)) (s9) : BitVec 41)) (s8) : BitVec 42)) (s7) : BitVec 43)) (s6) : BitVec 44)) (s5) : BitVec 45)) (s4) : BitVec 46)) (s3) : BitVec 47)) (s2) : BitVec 48)) (s1) : BitVec 49)) (s0) : BitVec 50) (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (c49) (c48) : BitVec 2)) (c47) : BitVec 3)) (c46) : BitVec 4)) (c45) : BitVec 5)) (c44) : BitVec 6)) (c43) : BitVec 7)) (c42) : BitVec 8)) (c41) : BitVec 9)) (c40) : BitVec 10)) (c39) : BitVec 11)) (c38) : BitVec 12)) (c37) : BitVec 13)) (c36) : BitVec 14)) (c35) : BitVec 15)) (c34) : BitVec 16)) (c33) : BitVec 17)) (c32) : BitVec 18)) (c31) : BitVec 19)) (c30) : BitVec 20)) (c29) : BitVec 21)) (c28) : BitVec 22)) (c27) : BitVec 23)) (c26) : BitVec 24)) (c25) : BitVec 25)) (c24) : BitVec 26)) (c23) : BitVec 27)) (c22) : BitVec 28)) (c21) : BitVec 29)) (c20) : BitVec 30)) (c19) : BitVec 31)) (c18) : BitVec 32)) (c17) : BitVec 33)) (c16) : BitVec 34)) (c15) : BitVec 35)) (c14) : BitVec 36)) (c13) : BitVec 37)) (c12) : BitVec 38)) (c11) : BitVec 39)) (c10) : BitVec 40)) (c9) : BitVec 41)) (c8) : BitVec 42)) (c7) : BitVec 43)) (c6) : BitVec 44)) (c5) : BitVec 45)) (c4) : BitVec 46)) (BitVec.ofNat 4 0) : BitVec 50) = ((((((((((((((((((((((((((((((((((((((((((((((((((z50 s0) + (2 : BitVec 50) * (z50 s1)) + (4 : BitVec 50) * (z50 s2)) + (8 : BitVec 50) * (z50 s3)) + (16 : BitVec 50) * (z50 s4 + z50 c4)) + (32 : BitVec 50) * (z50 s5 + z50 c5)) + (64 : BitVec 50) * (z50 s6 + z50 c6)) + (128 : BitVec 50) * (z50 s7 + z50 c7)) + (256 : BitVec 50) * (z50 s8 + z50 c8)) + (512 : BitVec 50) * (z50 s9 + z50 c9)) + (1024 : BitVec 50) * (z50 s10 + z50 c10)) + (2048 : BitVec 50) * (z50 s11 + z50 c11)) + (4096 : BitVec 50) * (z50 s12 + z50 c12)) + (8192 : BitVec 50) * (z50 s13 + z50 c13)) + (16384 : BitVec 50) * (z50 s14 + z50 c14)) + (32768 : BitVec 50) * (z50 s15 + z50 c15)) + (65536 : BitVec 50) * (z50 s16 + z50 c16)) + (131072 : BitVec 50) * (z50 s17 + z50 c17)) + (262144 : BitVec 50) * (z50 s18 + z50 c18)) + (524288 : BitVec 50) * (z50 s19 + z50 c19)) + (1048576 : BitVec 50) * (z50 s20 + z50 c20)) + (2097152 : BitVec 50) * (z50 s21 + z50 c21)) + (4194304 : BitVec 50) * (z50 s22 + z50 c22)) + (8388608 : BitVec 50) * (z50 s23 + z50 c23)) + (16777216 : BitVec 50) * (z50 s24 + z50 c24)) + (33554432 : BitVec 50) * (z50 s25 + z50 c25)) + (67108864 : BitVec 50) * (z50 s26 + z50 c26)) + (134217728 : BitVec 50) * (z50 s27 + z50 c27)) + (268435456 : BitVec 50) * (z50 s28 + z50 c28)) + (536870912 : BitVec 50) * (z50 s29 + z50 c29)) + (1073741824 : BitVec 50) * (z50 s30 + z50 c30)) + (2147483648 : BitVec 50) * (z50 s31 + z50 c31)) + (4294967296 : BitVec 50) * (z50 s32 + z50 c32)) + (8589934592 : BitVec 50) * (z50 s33 + z50 c33)) + (17179869184 : BitVec 50) * (z50 s34 + z50 c34)) + (34359738368 : BitVec 50) * (z50 s35 + z50 c35)) + (68719476736 : BitVec 50) * (z50 s36 + z50 c36)) + (137438953472 : BitVec 50) * (z50 s37 + z50 c37)) + (274877906944 : BitVec 50) * (z50 s38 + z50 c38)) + (549755813888 : BitVec 50) * (z50 s39 + z50 c39)) + (1099511627776 : BitVec 50) * (z50 s40 + z50 c40)) + (2199023255552 : BitVec 50) * (z50 s41 + z50 c41)) + (4398046511104 : BitVec 50) * (z50 s42 + z50 c42)) + (8796093022208 : BitVec 50) * (z50 s43 + z50 c43)) + (17592186044416 : BitVec 50) * (z50 s44 + z50 c44)) + (35184372088832 : BitVec 50) * (z50 s45 + z50 c45)) + (70368744177664 : BitVec 50) * (z50 s46 + z50 c46)) + (140737488355328 : BitVec 50) * (z50 s47 + z50 c47)) + (281474976710656 : BitVec 50) * (z50 s48 + z50 c48)) + (562949953421312 : BitVec 50) * (z50 s49 + z50 c49)) := by
  have hyadd : ∀ x y : BitVec 50, yosysAdd false false 50 x y = x + y := fun x y => by simp [yosysAdd, ext]
  rw [hyadd]
  have hS : BitVec.zeroExtend 50 (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (s49) (s48) : BitVec 2)) (s47) : BitVec 3)) (s46) : BitVec 4)) (s45) : BitVec 5)) (s44) : BitVec 6)) (s43) : BitVec 7)) (s42) : BitVec 8)) (s41) : BitVec 9)) (s40) : BitVec 10)) (s39) : BitVec 11)) (s38) : BitVec 12)) (s37) : BitVec 13)) (s36) : BitVec 14)) (s35) : BitVec 15)) (s34) : BitVec 16)) (s33) : BitVec 17)) (s32) : BitVec 18)) (s31) : BitVec 19)) (s30) : BitVec 20)) (s29) : BitVec 21)) (s28) : BitVec 22)) (s27) : BitVec 23)) (s26) : BitVec 24)) (s25) : BitVec 25)) (s24) : BitVec 26)) (s23) : BitVec 27)) (s22) : BitVec 28)) (s21) : BitVec 29)) (s20) : BitVec 30)) (s19) : BitVec 31)) (s18) : BitVec 32)) (s17) : BitVec 33)) (s16) : BitVec 34)) (s15) : BitVec 35)) (s14) : BitVec 36)) (s13) : BitVec 37)) (s12) : BitVec 38)) (s11) : BitVec 39)) (s10) : BitVec 40)) (s9) : BitVec 41)) (s8) : BitVec 42)) (s7) : BitVec 43)) (s6) : BitVec 44)) (s5) : BitVec 45)) (s4) : BitVec 46)) (s3) : BitVec 47)) (s2) : BitVec 48)) (s1) : BitVec 49)) (s0) : BitVec 50) =
    (1 : BitVec 50) * z50 s0 + (2 : BitVec 50) * z50 s1 + (4 : BitVec 50) * z50 s2 + (8 : BitVec 50) * z50 s3 + (16 : BitVec 50) * z50 s4 + (32 : BitVec 50) * z50 s5 + (64 : BitVec 50) * z50 s6 + (128 : BitVec 50) * z50 s7 + (256 : BitVec 50) * z50 s8 + (512 : BitVec 50) * z50 s9 + (1024 : BitVec 50) * z50 s10 + (2048 : BitVec 50) * z50 s11 + (4096 : BitVec 50) * z50 s12 + (8192 : BitVec 50) * z50 s13 + (16384 : BitVec 50) * z50 s14 + (32768 : BitVec 50) * z50 s15 + (65536 : BitVec 50) * z50 s16 + (131072 : BitVec 50) * z50 s17 + (262144 : BitVec 50) * z50 s18 + (524288 : BitVec 50) * z50 s19 + (1048576 : BitVec 50) * z50 s20 + (2097152 : BitVec 50) * z50 s21 + (4194304 : BitVec 50) * z50 s22 + (8388608 : BitVec 50) * z50 s23 + (16777216 : BitVec 50) * z50 s24 + (33554432 : BitVec 50) * z50 s25 + (67108864 : BitVec 50) * z50 s26 + (134217728 : BitVec 50) * z50 s27 + (268435456 : BitVec 50) * z50 s28 + (536870912 : BitVec 50) * z50 s29 + (1073741824 : BitVec 50) * z50 s30 + (2147483648 : BitVec 50) * z50 s31 + (4294967296 : BitVec 50) * z50 s32 + (8589934592 : BitVec 50) * z50 s33 + (17179869184 : BitVec 50) * z50 s34 + (34359738368 : BitVec 50) * z50 s35 + (68719476736 : BitVec 50) * z50 s36 + (137438953472 : BitVec 50) * z50 s37 + (274877906944 : BitVec 50) * z50 s38 + (549755813888 : BitVec 50) * z50 s39 + (1099511627776 : BitVec 50) * z50 s40 + (2199023255552 : BitVec 50) * z50 s41 + (4398046511104 : BitVec 50) * z50 s42 + (8796093022208 : BitVec 50) * z50 s43 + (17592186044416 : BitVec 50) * z50 s44 + (35184372088832 : BitVec 50) * z50 s45 + (70368744177664 : BitVec 50) * z50 s46 + (140737488355328 : BitVec 50) * z50 s47 + (281474976710656 : BitVec 50) * z50 s48 + (562949953421312 : BitVec 50) * z50 s49 := by
    simp only [bv_append_to_bv50_step, z50]
    ring
  have hC : BitVec.zeroExtend 50 (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (c49) (c48) : BitVec 2)) (c47) : BitVec 3)) (c46) : BitVec 4)) (c45) : BitVec 5)) (c44) : BitVec 6)) (c43) : BitVec 7)) (c42) : BitVec 8)) (c41) : BitVec 9)) (c40) : BitVec 10)) (c39) : BitVec 11)) (c38) : BitVec 12)) (c37) : BitVec 13)) (c36) : BitVec 14)) (c35) : BitVec 15)) (c34) : BitVec 16)) (c33) : BitVec 17)) (c32) : BitVec 18)) (c31) : BitVec 19)) (c30) : BitVec 20)) (c29) : BitVec 21)) (c28) : BitVec 22)) (c27) : BitVec 23)) (c26) : BitVec 24)) (c25) : BitVec 25)) (c24) : BitVec 26)) (c23) : BitVec 27)) (c22) : BitVec 28)) (c21) : BitVec 29)) (c20) : BitVec 30)) (c19) : BitVec 31)) (c18) : BitVec 32)) (c17) : BitVec 33)) (c16) : BitVec 34)) (c15) : BitVec 35)) (c14) : BitVec 36)) (c13) : BitVec 37)) (c12) : BitVec 38)) (c11) : BitVec 39)) (c10) : BitVec 40)) (c9) : BitVec 41)) (c8) : BitVec 42)) (c7) : BitVec 43)) (c6) : BitVec 44)) (c5) : BitVec 45)) (c4) : BitVec 46)) (BitVec.ofNat 4 0) : BitVec 50) =
    (16 : BitVec 50) * z50 c4 + (32 : BitVec 50) * z50 c5 + (64 : BitVec 50) * z50 c6 + (128 : BitVec 50) * z50 c7 + (256 : BitVec 50) * z50 c8 + (512 : BitVec 50) * z50 c9 + (1024 : BitVec 50) * z50 c10 + (2048 : BitVec 50) * z50 c11 + (4096 : BitVec 50) * z50 c12 + (8192 : BitVec 50) * z50 c13 + (16384 : BitVec 50) * z50 c14 + (32768 : BitVec 50) * z50 c15 + (65536 : BitVec 50) * z50 c16 + (131072 : BitVec 50) * z50 c17 + (262144 : BitVec 50) * z50 c18 + (524288 : BitVec 50) * z50 c19 + (1048576 : BitVec 50) * z50 c20 + (2097152 : BitVec 50) * z50 c21 + (4194304 : BitVec 50) * z50 c22 + (8388608 : BitVec 50) * z50 c23 + (16777216 : BitVec 50) * z50 c24 + (33554432 : BitVec 50) * z50 c25 + (67108864 : BitVec 50) * z50 c26 + (134217728 : BitVec 50) * z50 c27 + (268435456 : BitVec 50) * z50 c28 + (536870912 : BitVec 50) * z50 c29 + (1073741824 : BitVec 50) * z50 c30 + (2147483648 : BitVec 50) * z50 c31 + (4294967296 : BitVec 50) * z50 c32 + (8589934592 : BitVec 50) * z50 c33 + (17179869184 : BitVec 50) * z50 c34 + (34359738368 : BitVec 50) * z50 c35 + (68719476736 : BitVec 50) * z50 c36 + (137438953472 : BitVec 50) * z50 c37 + (274877906944 : BitVec 50) * z50 c38 + (549755813888 : BitVec 50) * z50 c39 + (1099511627776 : BitVec 50) * z50 c40 + (2199023255552 : BitVec 50) * z50 c41 + (4398046511104 : BitVec 50) * z50 c42 + (8796093022208 : BitVec 50) * z50 c43 + (17592186044416 : BitVec 50) * z50 c44 + (35184372088832 : BitVec 50) * z50 c45 + (70368744177664 : BitVec 50) * z50 c46 + (140737488355328 : BitVec 50) * z50 c47 + (281474976710656 : BitVec 50) * z50 c48 + (562949953421312 : BitVec 50) * z50 c49 := by
    simp only [bv_append_to_bv50_four, bv_append_to_bv50_step, z50]
    ring
  rw [← bv_zeroExtend_self (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (s49) (s48) : BitVec 2)) (s47) : BitVec 3)) (s46) : BitVec 4)) (s45) : BitVec 5)) (s44) : BitVec 6)) (s43) : BitVec 7)) (s42) : BitVec 8)) (s41) : BitVec 9)) (s40) : BitVec 10)) (s39) : BitVec 11)) (s38) : BitVec 12)) (s37) : BitVec 13)) (s36) : BitVec 14)) (s35) : BitVec 15)) (s34) : BitVec 16)) (s33) : BitVec 17)) (s32) : BitVec 18)) (s31) : BitVec 19)) (s30) : BitVec 20)) (s29) : BitVec 21)) (s28) : BitVec 22)) (s27) : BitVec 23)) (s26) : BitVec 24)) (s25) : BitVec 25)) (s24) : BitVec 26)) (s23) : BitVec 27)) (s22) : BitVec 28)) (s21) : BitVec 29)) (s20) : BitVec 30)) (s19) : BitVec 31)) (s18) : BitVec 32)) (s17) : BitVec 33)) (s16) : BitVec 34)) (s15) : BitVec 35)) (s14) : BitVec 36)) (s13) : BitVec 37)) (s12) : BitVec 38)) (s11) : BitVec 39)) (s10) : BitVec 40)) (s9) : BitVec 41)) (s8) : BitVec 42)) (s7) : BitVec 43)) (s6) : BitVec 44)) (s5) : BitVec 45)) (s4) : BitVec 46)) (s3) : BitVec 47)) (s2) : BitVec 48)) (s1) : BitVec 49)) (s0) : BitVec 50), ← bv_zeroExtend_self (BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (c49) (c48) : BitVec 2)) (c47) : BitVec 3)) (c46) : BitVec 4)) (c45) : BitVec 5)) (c44) : BitVec 6)) (c43) : BitVec 7)) (c42) : BitVec 8)) (c41) : BitVec 9)) (c40) : BitVec 10)) (c39) : BitVec 11)) (c38) : BitVec 12)) (c37) : BitVec 13)) (c36) : BitVec 14)) (c35) : BitVec 15)) (c34) : BitVec 16)) (c33) : BitVec 17)) (c32) : BitVec 18)) (c31) : BitVec 19)) (c30) : BitVec 20)) (c29) : BitVec 21)) (c28) : BitVec 22)) (c27) : BitVec 23)) (c26) : BitVec 24)) (c25) : BitVec 25)) (c24) : BitVec 26)) (c23) : BitVec 27)) (c22) : BitVec 28)) (c21) : BitVec 29)) (c20) : BitVec 30)) (c19) : BitVec 31)) (c18) : BitVec 32)) (c17) : BitVec 33)) (c16) : BitVec 34)) (c15) : BitVec 35)) (c14) : BitVec 36)) (c13) : BitVec 37)) (c12) : BitVec 38)) (c11) : BitVec 39)) (c10) : BitVec 40)) (c9) : BitVec 41)) (c8) : BitVec 42)) (c7) : BitVec 43)) (c6) : BitVec 44)) (c5) : BitVec 45)) (c4) : BitVec 46)) (BitVec.ofNat 4 0) : BitVec 50), hS, hC]
  ring

theorem bv26_decomp (x : BitVec 26) :
    BitVec.zeroExtend 50 x =
    (1 : BitVec 50) * z50 (slice x 0 1) + (2 : BitVec 50) * z50 (slice x 1 1) + (4 : BitVec 50) * z50 (slice x 2 1) + (8 : BitVec 50) * z50 (slice x 3 1) + (16 : BitVec 50) * z50 (slice x 4 1) + (32 : BitVec 50) * z50 (slice x 5 1) + (64 : BitVec 50) * z50 (slice x 6 1) + (128 : BitVec 50) * z50 (slice x 7 1) + (256 : BitVec 50) * z50 (slice x 8 1) + (512 : BitVec 50) * z50 (slice x 9 1) + (1024 : BitVec 50) * z50 (slice x 10 1) + (2048 : BitVec 50) * z50 (slice x 11 1) + (4096 : BitVec 50) * z50 (slice x 12 1) + (8192 : BitVec 50) * z50 (slice x 13 1) + (16384 : BitVec 50) * z50 (slice x 14 1) + (32768 : BitVec 50) * z50 (slice x 15 1) + (65536 : BitVec 50) * z50 (slice x 16 1) + (131072 : BitVec 50) * z50 (slice x 17 1) + (262144 : BitVec 50) * z50 (slice x 18 1) + (524288 : BitVec 50) * z50 (slice x 19 1) + (1048576 : BitVec 50) * z50 (slice x 20 1) + (2097152 : BitVec 50) * z50 (slice x 21 1) + (4194304 : BitVec 50) * z50 (slice x 22 1) + (8388608 : BitVec 50) * z50 (slice x 23 1) + (16777216 : BitVec 50) * z50 (slice x 24 1) + (33554432 : BitVec 50) * z50 (slice x 25 1) := by
  simp only [z50, slice]
  bv_decide

theorem bv2_decomp (x : BitVec 2) :
    BitVec.zeroExtend 50 x =
    (1 : BitVec 50) * z50 (slice x 0 1) + (2 : BitVec 50) * z50 (slice x 1 1) := by
  simp only [z50, slice]
  bv_decide

theorem pp0_signext_trick (x : BitVec 26) :
    BitVec.zeroExtend 50 x +
    (67108864 : BitVec 50) * z50 (slice x 25 1) +
    (134217728 : BitVec 50) * z50 (slice x 25 1) +
    (268435456 : BitVec 50) * z50 (yosysNot false 1 (slice x 25 1)) =
    BitVec.signExtend 50 x + (268435456 : BitVec 50) := by
  simp only [z50, slice, yosysNot, ext]
  bv_decide

theorem ppi_signext_trick (x : BitVec 26) :
    BitVec.zeroExtend 50 x +
    (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice x 25 1)) +
    (134217728 : BitVec 50) =
    BitVec.signExtend 50 x + (201326592 : BitVec 50) := by
  simp only [z50, slice, yosysNot, ext]
  bv_decide

def boothDigit (w : BitVec 3) : BitVec 50 :=
  if w == 1#3 || w == 2#3 then (1 : BitVec 50)
  else if w == 3#3 then (2 : BitVec 50)
  else if w == 4#3 then (-2 : BitVec 50)
  else if w == 5#3 || w == 6#3 then (-1 : BitVec 50)
  else (0 : BitVec 50)

def boothPP (w : BitVec 3) (b : BitVec 25) : BitVec 26 :=
  let bExt : BitVec 26 := BitVec.append (slice b 24 1) b
  let notB : BitVec 26 := yosysNot false 26 bExt
  let t1 := yosysMux (BitVec.ofNat 26 0) bExt (yosysEq false false 1 (BitVec.ofNat 3 1) w)
  let t2 := yosysMux t1 bExt (yosysEq false false 1 (BitVec.ofNat 3 2) w)
  let t3 := yosysMux t2 (BitVec.append b (BitVec.ofNat 1 0)) (yosysEq false false 1 (BitVec.ofNat 3 3) w)
  let t4 := yosysMux t3 (BitVec.append (slice notB 0 25) (BitVec.ofNat 1 0)) (yosysEq false false 1 (BitVec.ofNat 3 4) w)
  let t5 := yosysMux t4 notB (yosysEq false false 1 (BitVec.ofNat 3 5) w)
  yosysMux t5 notB (yosysEq false false 1 (BitVec.ofNat 3 6) w)

def boothCorr (w : BitVec 3) : BitVec 2 :=
  let t1 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (yosysEq false false 1 (BitVec.ofNat 3 4) w)
  let t2 := yosysMux t1 (BitVec.ofNat 2 1) (yosysEq false false 1 (BitVec.ofNat 3 5) w)
  yosysMux t2 (BitVec.ofNat 2 1) (yosysEq false false 1 (BitVec.ofNat 3 6) w)

theorem booth_pp_eq (w : BitVec 3) (b : BitVec 25) :
    BitVec.signExtend 50 (boothPP w b) + BitVec.zeroExtend 50 (boothCorr w) =
    boothDigit w * BitVec.signExtend 50 b := by
  have hw : w = 0#3 ∨ w = 1#3 ∨ w = 2#3 ∨ w = 3#3 ∨ w = 4#3 ∨ w = 5#3 ∨ w = 6#3 ∨ w = 7#3 := by
    bv_decide
  have h0 : ∀ x : BitVec 50, (0 : BitVec 50) * x = 0 := fun _ => by ring
  have h1 : ∀ x : BitVec 50, (1 : BitVec 50) * x = x := fun _ => by ring
  have h2 : ∀ x : BitVec 50, (2 : BitVec 50) * x = x + x := fun _ => by ring
  have hm1 : ∀ x : BitVec 50, (-1 : BitVec 50) * x = -x := fun _ => by ring
  have hm2 : ∀ x : BitVec 50, (-2 : BitVec 50) * x = -(x + x) := fun _ => by ring
  have hd0 : boothDigit 0#3 = 0 := by decide
  have hd1 : boothDigit 1#3 = 1 := by decide
  have hd2 : boothDigit 2#3 = 1 := by decide
  have hd3 : boothDigit 3#3 = 2 := by decide
  have hd4 : boothDigit 4#3 = -2 := by decide
  have hd5 : boothDigit 5#3 = -1 := by decide
  have hd6 : boothDigit 6#3 = -1 := by decide
  have hd7 : boothDigit 7#3 = 0 := by decide
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hd0, h0]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd1, h1]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd2, h1]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd3, h2]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd4, hm2]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd5, hm1]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd6, hm1]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide
  · rw [hd7, h0]; simp only [boothPP, boothCorr, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]; bv_decide

theorem booth_pp12_eq (a23 : BitVec 1) (b : BitVec 25) :
    (16777216 : BitVec 50) * BitVec.zeroExtend 50 (boothPP (BitVec.append 0#1 (BitVec.append 0#1 a23 : BitVec 2) : BitVec 3) b) =
    ((16777216 : BitVec 50) * boothDigit (BitVec.append 0#1 (BitVec.append 0#1 a23 : BitVec 2) : BitVec 3)) *
      BitVec.signExtend 50 b := by
  have ha : a23 = 0#1 ∨ a23 = 1#1 := by bv_decide
  have hsh : ∀ x : BitVec 50, (16777216 : BitVec 50) * x = x <<< 24 := fun x => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  rcases ha with rfl | rfl
  · have hw0 : (BitVec.append 0#1 (BitVec.append 0#1 0#1 : BitVec 2) : BitVec 3) = 0#3 := by decide
    have hd0 : boothDigit 0#3 = 0 := by decide
    rw [hw0, hd0, mul_zero, zero_mul, hsh]
    simp only [boothPP, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]
    bv_decide
  · have hw1 : (BitVec.append 0#1 (BitVec.append 0#1 1#1 : BitVec 2) : BitVec 3) = 1#3 := by decide
    have hd1 : boothDigit 1#3 = 1 := by decide
    rw [hw1, hd1, mul_one, hsh, hsh]
    simp only [boothPP, yosysMux, yosysEq, yosysNot, slice, ext, ofBool, Nat.max_def]
    bv_decide

theorem booth_digits_sum (a : BitVec 24) :
    let ia : BitVec 25 := 0#1 ++ a
    boothDigit (BitVec.append (slice ia 0 2) (BitVec.ofNat 1 0) : BitVec 3) +
    (4 : BitVec 50) * boothDigit (slice ia 1 3) +
    (16 : BitVec 50) * boothDigit (slice ia 3 3) +
    (64 : BitVec 50) * boothDigit (slice ia 5 3) +
    (256 : BitVec 50) * boothDigit (slice ia 7 3) +
    (1024 : BitVec 50) * boothDigit (slice ia 9 3) +
    (4096 : BitVec 50) * boothDigit (slice ia 11 3) +
    (16384 : BitVec 50) * boothDigit (slice ia 13 3) +
    (65536 : BitVec 50) * boothDigit (slice ia 15 3) +
    (262144 : BitVec 50) * boothDigit (slice ia 17 3) +
    (1048576 : BitVec 50) * boothDigit (slice ia 19 3) +
    (4194304 : BitVec 50) * boothDigit (slice ia 21 3) +
    (16777216 : BitVec 50) * boothDigit (BitVec.append (slice ia 24 1) (slice ia 23 2) : BitVec 3) =
    BitVec.zeroExtend 50 a := by
  simp only [boothDigit, slice]
  bv_decide

theorem bias_telescopes_zero :
    (268435456 : BitVec 50) +
    (4 : BitVec 50) * (201326592 : BitVec 50) +
    (16 : BitVec 50) * (201326592 : BitVec 50) +
    (64 : BitVec 50) * (201326592 : BitVec 50) +
    (256 : BitVec 50) * (201326592 : BitVec 50) +
    (1024 : BitVec 50) * (201326592 : BitVec 50) +
    (4096 : BitVec 50) * (201326592 : BitVec 50) +
    (16384 : BitVec 50) * (201326592 : BitVec 50) +
    (65536 : BitVec 50) * (201326592 : BitVec 50) +
    (262144 : BitVec 50) * (201326592 : BitVec 50) +
    (1048576 : BitVec 50) * (201326592 : BitVec 50) +
    (4194304 : BitVec 50) * (201326592 : BitVec 50) = (0 : BitVec 50) := by
  decide

-- ---------------------------------------------------------------------------
-- 2. Standalone Per-Column Compressor Conservation Lemmas (Zero Outer Lets!)
-- ---------------------------------------------------------------------------

private theorem col_inv_0 (x0 : BitVec 1) (x1 : BitVec 1) :
  let so_c22_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  (z50 so_c22_io_out_0) + (2 : BitVec 50) * (z50 so_c22_io_out_1) = z50 x0 + z50 x1 := by
  intro so_c22_io_out_0 so_c22_io_out_1
  have hc0 := c22_ring x0 x1
  linear_combination hc0

private theorem col_inv_1 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) :
  let so_c22_1_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_1_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_12_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_1_io_out_0, io_in_1 := x2 }
  let so_c22_12_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_1_io_out_0, io_in_1 := x2 }
  (z50 so_c22_12_io_out_0) + (2 : BitVec 50) * (z50 so_c22_1_io_out_1 + z50 so_c22_12_io_out_1) = (z50 x0 + z50 x1) + (z50 x2) := by
  intro so_c22_1_io_out_0 so_c22_1_io_out_1 so_c22_12_io_out_0 so_c22_12_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c22_ring so_c22_1_io_out_0 x2
  linear_combination hc0 + hc1

private theorem col_inv_2 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) :
  let so_c32_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c32_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c22_13_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_io_out_0, io_in_1 := x3 }
  let so_c22_13_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_io_out_0, io_in_1 := x3 }
  let so_c22_32_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_13_io_out_0, io_in_1 := x4 }
  let so_c22_32_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_13_io_out_0, io_in_1 := x4 }
  (z50 so_c22_32_io_out_0) + (2 : BitVec 50) * (z50 so_c32_io_out_1 + z50 so_c22_13_io_out_1 + z50 so_c22_32_io_out_1) = (z50 x0 + z50 x1 + z50 x2) + (z50 x3 + z50 x4) := by
  intro so_c32_io_out_0 so_c32_io_out_1 so_c22_13_io_out_0 so_c22_13_io_out_1 so_c22_32_io_out_0 so_c22_32_io_out_1
  have hc0 := c32_ring x0 x1 x2
  have hc1 := c22_ring so_c32_io_out_0 x3
  have hc2 := c22_ring so_c22_13_io_out_0 x4
  linear_combination hc0 + hc1 + hc2

private theorem col_inv_3 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) :
  let so_c32_1_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c32_1_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c22_14_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_1_io_out_0, io_in_1 := x3 }
  let so_c22_14_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_1_io_out_0, io_in_1 := x3 }
  let so_c22_33_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_14_io_out_0, io_in_1 := x4 }
  let so_c22_33_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_14_io_out_0, io_in_1 := x4 }
  let so_c22_56_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_33_io_out_0, io_in_1 := x5 }
  let so_c22_56_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_33_io_out_0, io_in_1 := x5 }
  (z50 so_c22_56_io_out_0) + (2 : BitVec 50) * (z50 so_c32_1_io_out_1 + z50 so_c22_14_io_out_1 + z50 so_c22_33_io_out_1 + z50 so_c22_56_io_out_1) = (z50 x0 + z50 x1 + z50 x2) + (z50 x3 + z50 x4 + z50 x5) := by
  intro so_c32_1_io_out_0 so_c32_1_io_out_1 so_c22_14_io_out_0 so_c22_14_io_out_1 so_c22_33_io_out_0 so_c22_33_io_out_1 so_c22_56_io_out_0 so_c22_56_io_out_1
  have hc0 := c32_ring x0 x1 x2
  have hc1 := c22_ring so_c32_1_io_out_0 x3
  have hc2 := c22_ring so_c22_14_io_out_0 x4
  have hc3 := c22_ring so_c22_33_io_out_0 x5
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_4 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) :
  let so_c53_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_15_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_io_out_0, io_in_1 := x5 }
  let so_c22_15_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_io_out_0, io_in_1 := x5 }
  let so_c22_34_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_15_io_out_0, io_in_1 := x6 }
  let so_c22_34_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_15_io_out_0, io_in_1 := x6 }
  let so_c22_57_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_34_io_out_0, io_in_1 := x7 }
  let so_c22_57_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_34_io_out_0, io_in_1 := x7 }
  (z50 so_c22_57_io_out_0 + z50 x8) + (2 : BitVec 50) * (z50 so_c53_io_out_1 + z50 so_c53_io_out_2 + z50 so_c22_15_io_out_1 + z50 so_c22_34_io_out_1 + z50 so_c22_57_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x4) + (z50 x5 + z50 x6 + z50 x7 + z50 x8) := by
  intro so_c53_io_out_0 so_c53_io_out_1 so_c53_io_out_2 so_c22_15_io_out_0 so_c22_15_io_out_1 so_c22_34_io_out_0 so_c22_34_io_out_1 so_c22_57_io_out_0 so_c22_57_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring so_c53_io_out_0 x5
  have hc2 := c22_ring so_c22_15_io_out_0 x6
  have hc3 := c22_ring so_c22_34_io_out_0 x7
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_5 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) :
  let so_c53_1_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_1_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_1_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_16_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_1_io_out_0, io_in_1 := x5 }
  let so_c22_16_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_1_io_out_0, io_in_1 := x5 }
  let so_c22_35_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_16_io_out_0, io_in_1 := x6 }
  let so_c22_35_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_16_io_out_0, io_in_1 := x6 }
  let so_c22_58_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_35_io_out_0, io_in_1 := x7 }
  let so_c22_58_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_35_io_out_0, io_in_1 := x7 }
  (z50 so_c22_58_io_out_0 + z50 x8) + (2 : BitVec 50) * (z50 so_c53_1_io_out_1 + z50 so_c53_1_io_out_2 + z50 so_c22_16_io_out_1 + z50 so_c22_35_io_out_1 + z50 so_c22_58_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3) + (z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x8) := by
  intro so_c53_1_io_out_0 so_c53_1_io_out_1 so_c53_1_io_out_2 so_c22_16_io_out_0 so_c22_16_io_out_1 so_c22_35_io_out_0 so_c22_35_io_out_1 so_c22_58_io_out_0 so_c22_58_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring so_c53_1_io_out_0 x5
  have hc2 := c22_ring so_c22_16_io_out_0 x6
  have hc3 := c22_ring so_c22_35_io_out_0 x7
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_6 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) :
  let so_c53_2_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_2_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_2_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_12_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_2_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c32_12_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_2_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c22_36_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_12_io_out_0, io_in_1 := x7 }
  let so_c22_36_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_12_io_out_0, io_in_1 := x7 }
  let so_c22_59_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_36_io_out_0, io_in_1 := x8 }
  let so_c22_59_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_36_io_out_0, io_in_1 := x8 }
  (z50 so_c22_59_io_out_0 + z50 x9) + (2 : BitVec 50) * (z50 so_c53_2_io_out_1 + z50 so_c53_2_io_out_2 + z50 so_c32_12_io_out_1 + z50 so_c22_36_io_out_1 + z50 so_c22_59_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5) + (z50 x4 + z50 x6 + z50 x7 + z50 x8 + z50 x9) := by
  intro so_c53_2_io_out_0 so_c53_2_io_out_1 so_c53_2_io_out_2 so_c32_12_io_out_0 so_c32_12_io_out_1 so_c22_36_io_out_0 so_c22_36_io_out_1 so_c22_59_io_out_0 so_c22_59_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring so_c53_2_io_out_0 x5 x6
  have hc2 := c22_ring so_c32_12_io_out_0 x7
  have hc3 := c22_ring so_c22_36_io_out_0 x8
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_7 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) :
  let so_c53_3_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_3_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_3_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_13_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_3_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c32_13_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_3_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c22_37_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_13_io_out_0, io_in_1 := x7 }
  let so_c22_37_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_13_io_out_0, io_in_1 := x7 }
  let so_c22_60_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_37_io_out_0, io_in_1 := x8 }
  let so_c22_60_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_37_io_out_0, io_in_1 := x8 }
  (z50 so_c22_60_io_out_0 + z50 x9) + (2 : BitVec 50) * (z50 so_c53_3_io_out_1 + z50 so_c53_3_io_out_2 + z50 so_c32_13_io_out_1 + z50 so_c22_37_io_out_1 + z50 so_c22_60_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5) + (z50 x4 + z50 x6 + z50 x7 + z50 x8 + z50 x9) := by
  intro so_c53_3_io_out_0 so_c53_3_io_out_1 so_c53_3_io_out_2 so_c32_13_io_out_0 so_c32_13_io_out_1 so_c22_37_io_out_0 so_c22_37_io_out_1 so_c22_60_io_out_0 so_c22_60_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring so_c53_3_io_out_0 x5 x6
  have hc2 := c22_ring so_c32_13_io_out_0 x7
  have hc3 := c22_ring so_c22_37_io_out_0 x8
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_8 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) :
  let so_c22_2_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_2_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_4_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_4_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_4_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c32_14_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_4_io_out_0, io_in_1 := so_c22_2_io_out_0, io_in_2 := x7 }
  let so_c32_14_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_4_io_out_0, io_in_1 := so_c22_2_io_out_0, io_in_2 := x7 }
  let so_c22_38_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_14_io_out_0, io_in_1 := x8 }
  let so_c22_38_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_14_io_out_0, io_in_1 := x8 }
  let so_c22_61_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_38_io_out_0, io_in_1 := x9 }
  let so_c22_61_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_38_io_out_0, io_in_1 := x9 }
  (z50 so_c22_61_io_out_0 + z50 x10) + (2 : BitVec 50) * (z50 so_c22_2_io_out_1 + z50 so_c53_4_io_out_1 + z50 so_c53_4_io_out_2 + z50 so_c32_14_io_out_1 + z50 so_c22_38_io_out_1 + z50 so_c22_61_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x4 + z50 x5) + (z50 x6 + z50 x7 + z50 x8 + z50 x9 + z50 x10) := by
  intro so_c22_2_io_out_0 so_c22_2_io_out_1 so_c53_4_io_out_0 so_c53_4_io_out_1 so_c53_4_io_out_2 so_c32_14_io_out_0 so_c32_14_io_out_1 so_c22_38_io_out_0 so_c22_38_io_out_1 so_c22_61_io_out_0 so_c22_61_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c32_ring so_c53_4_io_out_0 so_c22_2_io_out_0 x7
  have hc3 := c22_ring so_c32_14_io_out_0 x8
  have hc4 := c22_ring so_c22_38_io_out_0 x9
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_9 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) :
  let so_c22_3_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_3_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_5_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_5_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_5_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_78_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_78_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_78_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c22_39_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_78_io_out_0, io_in_1 := x10 }
  let so_c22_39_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_78_io_out_0, io_in_1 := x10 }
  let so_c22_62_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_39_io_out_0, io_in_1 := x11 }
  let so_c22_62_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_39_io_out_0, io_in_1 := x11 }
  (z50 so_c22_62_io_out_0 + z50 x12) + (2 : BitVec 50) * (z50 so_c22_3_io_out_1 + z50 so_c53_5_io_out_1 + z50 so_c53_5_io_out_2 + z50 so_c53_78_io_out_1 + z50 so_c53_78_io_out_2 + z50 so_c22_39_io_out_1 + z50 so_c22_62_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x9) + (z50 x8 + z50 x6 + z50 x7 + z50 x10 + z50 x11 + z50 x12) := by
  intro so_c22_3_io_out_0 so_c22_3_io_out_1 so_c53_5_io_out_0 so_c53_5_io_out_1 so_c53_5_io_out_2 so_c53_78_io_out_0 so_c53_78_io_out_1 so_c53_78_io_out_2 so_c22_39_io_out_0 so_c22_39_io_out_1 so_c22_62_io_out_0 so_c22_62_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring so_c53_5_io_out_0 so_c22_3_io_out_0 x7 x8 x9
  have hc3 := c22_ring so_c53_78_io_out_0 x10
  have hc4 := c22_ring so_c22_39_io_out_0 x11
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_10 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) :
  let so_c53_6_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_6_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_6_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_2_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c32_2_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c53_79_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_79_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_79_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c22_40_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_79_io_out_0, io_in_1 := x11 }
  let so_c22_40_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_79_io_out_0, io_in_1 := x11 }
  let so_c22_63_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_40_io_out_0, io_in_1 := x12 }
  let so_c22_63_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_40_io_out_0, io_in_1 := x12 }
  (z50 so_c22_63_io_out_0 + z50 x13) + (2 : BitVec 50) * (z50 so_c53_6_io_out_1 + z50 so_c53_6_io_out_2 + z50 so_c32_2_io_out_1 + z50 so_c53_79_io_out_1 + z50 so_c53_79_io_out_2 + z50 so_c22_40_io_out_1 + z50 so_c22_63_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7) + (z50 x9 + z50 x4 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13) := by
  intro so_c53_6_io_out_0 so_c53_6_io_out_1 so_c53_6_io_out_2 so_c32_2_io_out_0 so_c32_2_io_out_1 so_c53_79_io_out_0 so_c53_79_io_out_1 so_c53_79_io_out_2 so_c22_40_io_out_0 so_c22_40_io_out_1 so_c22_63_io_out_0 so_c22_63_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring x5 x6 x7
  have hc2 := c53_ring so_c53_6_io_out_0 so_c32_2_io_out_0 x8 x9 x10
  have hc3 := c22_ring so_c53_79_io_out_0 x11
  have hc4 := c22_ring so_c22_40_io_out_0 x12
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_11 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) :
  let so_c53_7_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_7_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_7_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_3_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c32_3_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c53_80_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_80_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_80_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c22_41_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_80_io_out_0, io_in_1 := x11 }
  let so_c22_41_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_80_io_out_0, io_in_1 := x11 }
  let so_c22_64_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_41_io_out_0, io_in_1 := x12 }
  let so_c22_64_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_41_io_out_0, io_in_1 := x12 }
  (z50 so_c22_64_io_out_0 + z50 x13) + (2 : BitVec 50) * (z50 so_c53_7_io_out_1 + z50 so_c53_7_io_out_2 + z50 so_c32_3_io_out_1 + z50 so_c53_80_io_out_1 + z50 so_c53_80_io_out_2 + z50 so_c22_41_io_out_1 + z50 so_c22_64_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7) + (z50 x4 + z50 x8 + z50 x9 + z50 x10 + z50 x11 + z50 x12 + z50 x13) := by
  intro so_c53_7_io_out_0 so_c53_7_io_out_1 so_c53_7_io_out_2 so_c32_3_io_out_0 so_c32_3_io_out_1 so_c53_80_io_out_0 so_c53_80_io_out_1 so_c53_80_io_out_2 so_c22_41_io_out_0 so_c22_41_io_out_1 so_c22_64_io_out_0 so_c22_64_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring x5 x6 x7
  have hc2 := c53_ring so_c53_7_io_out_0 so_c32_3_io_out_0 x8 x9 x10
  have hc3 := c22_ring so_c53_80_io_out_0 x11
  have hc4 := c22_ring so_c22_41_io_out_0 x12
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_12 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) :
  let so_c53_8_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_8_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_8_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_9_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_9_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_9_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_81_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_81_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_81_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c22_42_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_81_io_out_0, io_in_1 := x13 }
  let so_c22_42_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_81_io_out_0, io_in_1 := x13 }
  let so_c22_65_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_42_io_out_0, io_in_1 := x14 }
  let so_c22_65_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_42_io_out_0, io_in_1 := x14 }
  (z50 so_c22_65_io_out_0 + z50 x15) + (2 : BitVec 50) * (z50 so_c53_8_io_out_1 + z50 so_c53_8_io_out_2 + z50 so_c53_9_io_out_1 + z50 so_c53_9_io_out_2 + z50 so_c53_81_io_out_1 + z50 so_c53_81_io_out_2 + z50 so_c22_42_io_out_1 + z50 so_c22_65_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x9) + (z50 x4 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x14 + z50 x15) := by
  intro so_c53_8_io_out_0 so_c53_8_io_out_1 so_c53_8_io_out_2 so_c53_9_io_out_0 so_c53_9_io_out_1 so_c53_9_io_out_2 so_c53_81_io_out_0 so_c53_81_io_out_1 so_c53_81_io_out_2 so_c22_42_io_out_0 so_c22_42_io_out_1 so_c22_65_io_out_0 so_c22_65_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_8_io_out_0 so_c53_9_io_out_0 x10 x11 x12
  have hc3 := c22_ring so_c53_81_io_out_0 x13
  have hc4 := c22_ring so_c22_42_io_out_0 x14
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_13 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) :
  let so_c53_10_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_10_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_10_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_11_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_11_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_11_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_82_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_82_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_82_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c22_43_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_82_io_out_0, io_in_1 := x13 }
  let so_c22_43_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_82_io_out_0, io_in_1 := x13 }
  let so_c22_66_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_43_io_out_0, io_in_1 := x14 }
  let so_c22_66_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_43_io_out_0, io_in_1 := x14 }
  (z50 so_c22_66_io_out_0 + z50 x15) + (2 : BitVec 50) * (z50 so_c53_10_io_out_1 + z50 so_c53_10_io_out_2 + z50 so_c53_11_io_out_1 + z50 so_c53_11_io_out_2 + z50 so_c53_82_io_out_1 + z50 so_c53_82_io_out_2 + z50 so_c22_43_io_out_1 + z50 so_c22_66_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8) + (z50 x4 + z50 x10 + z50 x9 + z50 x11 + z50 x12 + z50 x13 + z50 x14 + z50 x15) := by
  intro so_c53_10_io_out_0 so_c53_10_io_out_1 so_c53_10_io_out_2 so_c53_11_io_out_0 so_c53_11_io_out_1 so_c53_11_io_out_2 so_c53_82_io_out_0 so_c53_82_io_out_1 so_c53_82_io_out_2 so_c22_43_io_out_0 so_c22_43_io_out_1 so_c22_66_io_out_0 so_c22_66_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_10_io_out_0 so_c53_11_io_out_0 x10 x11 x12
  have hc3 := c22_ring so_c53_82_io_out_0 x13
  have hc4 := c22_ring so_c22_43_io_out_0 x14
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_14 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) :
  let so_c53_12_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_12_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_12_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_13_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_13_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_13_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_83_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_83_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_83_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c32_25_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_83_io_out_0, io_in_1 := x13, io_in_2 := x14 }
  let so_c32_25_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_83_io_out_0, io_in_1 := x13, io_in_2 := x14 }
  let so_c22_67_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_25_io_out_0, io_in_1 := x15 }
  let so_c22_67_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_25_io_out_0, io_in_1 := x15 }
  (z50 so_c22_67_io_out_0 + z50 x16) + (2 : BitVec 50) * (z50 so_c53_12_io_out_1 + z50 so_c53_12_io_out_2 + z50 so_c53_13_io_out_1 + z50 so_c53_13_io_out_2 + z50 so_c53_83_io_out_1 + z50 so_c53_83_io_out_2 + z50 so_c32_25_io_out_1 + z50 so_c22_67_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10) + (z50 x4 + z50 x11 + z50 x9 + z50 x13 + z50 x12 + z50 x14 + z50 x15 + z50 x16) := by
  intro so_c53_12_io_out_0 so_c53_12_io_out_1 so_c53_12_io_out_2 so_c53_13_io_out_0 so_c53_13_io_out_1 so_c53_13_io_out_2 so_c53_83_io_out_0 so_c53_83_io_out_1 so_c53_83_io_out_2 so_c32_25_io_out_0 so_c32_25_io_out_1 so_c22_67_io_out_0 so_c22_67_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_12_io_out_0 so_c53_13_io_out_0 x10 x11 x12
  have hc3 := c32_ring so_c53_83_io_out_0 x13 x14
  have hc4 := c22_ring so_c32_25_io_out_0 x15
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_15 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) :
  let so_c53_14_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_14_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_14_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_15_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_15_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_15_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_84_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_84_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_84_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c32_26_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_84_io_out_0, io_in_1 := x13, io_in_2 := x14 }
  let so_c32_26_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_84_io_out_0, io_in_1 := x13, io_in_2 := x14 }
  let so_c22_68_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_26_io_out_0, io_in_1 := x15 }
  let so_c22_68_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_26_io_out_0, io_in_1 := x15 }
  (z50 so_c22_68_io_out_0 + z50 x16) + (2 : BitVec 50) * (z50 so_c53_14_io_out_1 + z50 so_c53_14_io_out_2 + z50 so_c53_15_io_out_1 + z50 so_c53_15_io_out_2 + z50 so_c53_84_io_out_1 + z50 so_c53_84_io_out_2 + z50 so_c32_26_io_out_1 + z50 so_c22_68_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10) + (z50 x4 + z50 x11 + z50 x9 + z50 x13 + z50 x12 + z50 x14 + z50 x15 + z50 x16) := by
  intro so_c53_14_io_out_0 so_c53_14_io_out_1 so_c53_14_io_out_2 so_c53_15_io_out_0 so_c53_15_io_out_1 so_c53_15_io_out_2 so_c53_84_io_out_0 so_c53_84_io_out_1 so_c53_84_io_out_2 so_c32_26_io_out_0 so_c32_26_io_out_1 so_c22_68_io_out_0 so_c22_68_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_14_io_out_0 so_c53_15_io_out_0 x10 x11 x12
  have hc3 := c32_ring so_c53_84_io_out_0 x13 x14
  have hc4 := c22_ring so_c32_26_io_out_0 x15
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_16 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) :
  let so_c22_4_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_4_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_16_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_16_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_16_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_17_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_17_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_17_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_85_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_85_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_85_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0, io_in_3 := x12, io_in_4 := x13 }
  let so_c32_27_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_85_io_out_0, io_in_1 := x14, io_in_2 := x15 }
  let so_c32_27_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_85_io_out_0, io_in_1 := x14, io_in_2 := x15 }
  let so_c22_69_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_27_io_out_0, io_in_1 := x16 }
  let so_c22_69_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_27_io_out_0, io_in_1 := x16 }
  (z50 so_c22_69_io_out_0 + z50 x17) + (2 : BitVec 50) * (z50 so_c22_4_io_out_1 + z50 so_c53_16_io_out_1 + z50 so_c53_16_io_out_2 + z50 so_c53_17_io_out_1 + z50 so_c53_17_io_out_2 + z50 so_c53_85_io_out_1 + z50 so_c53_85_io_out_2 + z50 so_c32_27_io_out_1 + z50 so_c22_69_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10) + (z50 x6 + z50 x12 + z50 x11 + z50 x14 + z50 x13 + z50 x15 + z50 x16 + z50 x17) := by
  intro so_c22_4_io_out_0 so_c22_4_io_out_1 so_c53_16_io_out_0 so_c53_16_io_out_1 so_c53_16_io_out_2 so_c53_17_io_out_0 so_c53_17_io_out_1 so_c53_17_io_out_2 so_c53_85_io_out_0 so_c53_85_io_out_1 so_c53_85_io_out_2 so_c32_27_io_out_0 so_c32_27_io_out_1 so_c22_69_io_out_0 so_c22_69_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c53_ring so_c53_16_io_out_0 so_c53_17_io_out_0 so_c22_4_io_out_0 x12 x13
  have hc4 := c32_ring so_c53_85_io_out_0 x14 x15
  have hc5 := c22_ring so_c32_27_io_out_0 x16
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5

private theorem col_inv_17 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) :
  let so_c22_17_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_17_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_5_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c22_5_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c53_18_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_18_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_18_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_19_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_19_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_19_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_86_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_86_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_86_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c32_28_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_86_io_out_0, io_in_1 := so_c22_17_io_out_0, io_in_2 := x16 }
  let so_c32_28_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_86_io_out_0, io_in_1 := so_c22_17_io_out_0, io_in_2 := x16 }
  let so_c22_70_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_28_io_out_0, io_in_1 := x17 }
  let so_c22_70_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_28_io_out_0, io_in_1 := x17 }
  (z50 so_c22_70_io_out_0 + z50 x18) + (2 : BitVec 50) * (z50 so_c22_17_io_out_1 + z50 so_c22_5_io_out_1 + z50 so_c53_18_io_out_1 + z50 so_c53_18_io_out_2 + z50 so_c53_19_io_out_1 + z50 so_c53_19_io_out_2 + z50 so_c53_86_io_out_1 + z50 so_c53_86_io_out_2 + z50 so_c32_28_io_out_1 + z50 so_c22_70_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x9 + z50 x10 + z50 x11 + z50 x12) + (z50 x1 + z50 x8 + z50 x14 + z50 x13 + z50 x0 + z50 x15 + z50 x16 + z50 x17 + z50 x18) := by
  intro so_c22_17_io_out_0 so_c22_17_io_out_1 so_c22_5_io_out_0 so_c22_5_io_out_1 so_c53_18_io_out_0 so_c53_18_io_out_1 so_c53_18_io_out_2 so_c53_19_io_out_0 so_c53_19_io_out_1 so_c53_19_io_out_2 so_c53_86_io_out_0 so_c53_86_io_out_1 so_c53_86_io_out_2 so_c32_28_io_out_0 so_c32_28_io_out_1 so_c22_70_io_out_0 so_c22_70_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c22_ring x2 x3
  have hc2 := c53_ring x4 x5 x6 x7 x8
  have hc3 := c53_ring x9 x10 x11 x12 x13
  have hc4 := c53_ring so_c53_18_io_out_0 so_c53_19_io_out_0 so_c22_5_io_out_0 x14 x15
  have hc5 := c32_ring so_c53_86_io_out_0 so_c22_17_io_out_0 x16
  have hc6 := c22_ring so_c32_28_io_out_0 x17
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_18 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) :
  let so_c22_18_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_18_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_20_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_20_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_20_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_21_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_21_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_21_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c32_4_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c32_4_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c53_87_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_87_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_87_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_112_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_112_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_112_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c22_71_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_112_io_out_0, io_in_1 := x20 }
  let so_c22_71_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_112_io_out_0, io_in_1 := x20 }
  (z50 so_c22_71_io_out_0 + z50 x21) + (2 : BitVec 50) * (z50 so_c22_18_io_out_1 + z50 so_c53_20_io_out_1 + z50 so_c53_20_io_out_2 + z50 so_c53_21_io_out_1 + z50 so_c53_21_io_out_2 + z50 so_c32_4_io_out_1 + z50 so_c53_87_io_out_1 + z50 so_c53_87_io_out_2 + z50 so_c53_112_io_out_1 + z50 so_c53_112_io_out_2 + z50 so_c22_71_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14 + z50 x19) + (z50 x18 + z50 x1 + z50 x6 + z50 x15 + z50 x11 + z50 x0 + z50 x16 + z50 x17 + z50 x20 + z50 x21) := by
  intro so_c22_18_io_out_0 so_c22_18_io_out_1 so_c53_20_io_out_0 so_c53_20_io_out_1 so_c53_20_io_out_2 so_c53_21_io_out_0 so_c53_21_io_out_1 so_c53_21_io_out_2 so_c32_4_io_out_0 so_c32_4_io_out_1 so_c53_87_io_out_0 so_c53_87_io_out_1 so_c53_87_io_out_2 so_c53_112_io_out_0 so_c53_112_io_out_1 so_c53_112_io_out_2 so_c22_71_io_out_0 so_c22_71_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c32_ring x12 x13 x14
  have hc4 := c53_ring so_c53_20_io_out_0 so_c53_21_io_out_0 so_c32_4_io_out_0 x15 x16
  have hc5 := c53_ring so_c53_87_io_out_0 so_c22_18_io_out_0 x17 x18 x19
  have hc6 := c22_ring so_c53_112_io_out_0 x20
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_19 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) :
  let so_c22_19_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_19_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_22_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_22_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_22_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_23_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_23_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_23_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c32_5_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c32_5_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c53_88_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_88_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_88_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_113_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_113_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_113_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c22_72_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_113_io_out_0, io_in_1 := x20 }
  let so_c22_72_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_113_io_out_0, io_in_1 := x20 }
  (z50 so_c22_72_io_out_0 + z50 x21) + (2 : BitVec 50) * (z50 so_c22_19_io_out_1 + z50 so_c53_22_io_out_1 + z50 so_c53_22_io_out_2 + z50 so_c53_23_io_out_1 + z50 so_c53_23_io_out_2 + z50 so_c32_5_io_out_1 + z50 so_c53_88_io_out_1 + z50 so_c53_88_io_out_2 + z50 so_c53_113_io_out_1 + z50 so_c53_113_io_out_2 + z50 so_c22_72_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14) + (z50 x18 + z50 x6 + z50 x15 + z50 x11 + z50 x0 + z50 x1 + z50 x16 + z50 x17 + z50 x19 + z50 x20 + z50 x21) := by
  intro so_c22_19_io_out_0 so_c22_19_io_out_1 so_c53_22_io_out_0 so_c53_22_io_out_1 so_c53_22_io_out_2 so_c53_23_io_out_0 so_c53_23_io_out_1 so_c53_23_io_out_2 so_c32_5_io_out_0 so_c32_5_io_out_1 so_c53_88_io_out_0 so_c53_88_io_out_1 so_c53_88_io_out_2 so_c53_113_io_out_0 so_c53_113_io_out_1 so_c53_113_io_out_2 so_c22_72_io_out_0 so_c22_72_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c32_ring x12 x13 x14
  have hc4 := c53_ring so_c53_22_io_out_0 so_c53_23_io_out_0 so_c32_5_io_out_0 x15 x16
  have hc5 := c53_ring so_c53_88_io_out_0 so_c22_19_io_out_0 x17 x18 x19
  have hc6 := c22_ring so_c53_113_io_out_0 x20
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_20 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) :
  let so_c22_20_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_20_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_24_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_24_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_24_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_25_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_25_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_25_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_26_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_26_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_26_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_89_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_89_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_89_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_114_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_114_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_114_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c22_73_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_114_io_out_0, io_in_1 := x22 }
  let so_c22_73_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_114_io_out_0, io_in_1 := x22 }
  (z50 so_c22_73_io_out_0 + z50 x23) + (2 : BitVec 50) * (z50 so_c22_20_io_out_1 + z50 so_c53_24_io_out_1 + z50 so_c53_24_io_out_2 + z50 so_c53_25_io_out_1 + z50 so_c53_25_io_out_2 + z50 so_c53_26_io_out_1 + z50 so_c53_26_io_out_2 + z50 so_c53_89_io_out_1 + z50 so_c53_89_io_out_2 + z50 so_c53_114_io_out_1 + z50 so_c53_114_io_out_2 + z50 so_c22_73_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14 + z50 x15 + z50 x16) + (z50 x20 + z50 x6 + z50 x17 + z50 x11 + z50 x0 + z50 x1 + z50 x18 + z50 x19 + z50 x21 + z50 x22 + z50 x23) := by
  intro so_c22_20_io_out_0 so_c22_20_io_out_1 so_c53_24_io_out_0 so_c53_24_io_out_1 so_c53_24_io_out_2 so_c53_25_io_out_0 so_c53_25_io_out_1 so_c53_25_io_out_2 so_c53_26_io_out_0 so_c53_26_io_out_1 so_c53_26_io_out_2 so_c53_89_io_out_0 so_c53_89_io_out_1 so_c53_89_io_out_2 so_c53_114_io_out_0 so_c53_114_io_out_1 so_c53_114_io_out_2 so_c22_73_io_out_0 so_c22_73_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c53_ring x12 x13 x14 x15 x16
  have hc4 := c53_ring so_c53_24_io_out_0 so_c53_25_io_out_0 so_c53_26_io_out_0 x17 x18
  have hc5 := c53_ring so_c53_89_io_out_0 so_c22_20_io_out_0 x19 x20 x21
  have hc6 := c22_ring so_c53_114_io_out_0 x22
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_21 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) :
  let so_c22_21_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_21_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_27_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_27_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_27_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_28_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_28_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_28_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_29_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_29_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_29_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_90_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_90_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_90_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_115_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_115_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_115_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c22_74_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_115_io_out_0, io_in_1 := x22 }
  let so_c22_74_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_115_io_out_0, io_in_1 := x22 }
  (z50 so_c22_74_io_out_0 + z50 x23) + (2 : BitVec 50) * (z50 so_c22_21_io_out_1 + z50 so_c53_27_io_out_1 + z50 so_c53_27_io_out_2 + z50 so_c53_28_io_out_1 + z50 so_c53_28_io_out_2 + z50 so_c53_29_io_out_1 + z50 so_c53_29_io_out_2 + z50 so_c53_90_io_out_1 + z50 so_c53_90_io_out_2 + z50 so_c53_115_io_out_1 + z50 so_c53_115_io_out_2 + z50 so_c22_74_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14 + z50 x15) + (z50 x20 + z50 x6 + z50 x17 + z50 x11 + z50 x0 + z50 x16 + z50 x1 + z50 x18 + z50 x19 + z50 x21 + z50 x22 + z50 x23) := by
  intro so_c22_21_io_out_0 so_c22_21_io_out_1 so_c53_27_io_out_0 so_c53_27_io_out_1 so_c53_27_io_out_2 so_c53_28_io_out_0 so_c53_28_io_out_1 so_c53_28_io_out_2 so_c53_29_io_out_0 so_c53_29_io_out_1 so_c53_29_io_out_2 so_c53_90_io_out_0 so_c53_90_io_out_1 so_c53_90_io_out_2 so_c53_115_io_out_0 so_c53_115_io_out_1 so_c53_115_io_out_2 so_c22_74_io_out_0 so_c22_74_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c53_ring x12 x13 x14 x15 x16
  have hc4 := c53_ring so_c53_27_io_out_0 so_c53_28_io_out_0 so_c53_29_io_out_0 x17 x18
  have hc5 := c53_ring so_c53_90_io_out_0 so_c22_21_io_out_0 x19 x20 x21
  have hc6 := c22_ring so_c53_115_io_out_0 x22
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_22 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_30_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_30_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_30_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_31_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_31_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_31_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_32_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_32_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_32_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_91_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_91_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_91_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_15_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_15_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_116_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_116_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_116_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_75_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_116_io_out_0, io_in_1 := x23 }
  let so_c22_75_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_116_io_out_0, io_in_1 := x23 }
  (z50 so_c22_75_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_30_io_out_1 + z50 so_c53_30_io_out_2 + z50 so_c53_31_io_out_1 + z50 so_c53_31_io_out_2 + z50 so_c53_32_io_out_1 + z50 so_c53_32_io_out_2 + z50 so_c53_91_io_out_1 + z50 so_c53_91_io_out_2 + z50 so_c32_15_io_out_1 + z50 so_c53_116_io_out_1 + z50 so_c53_116_io_out_2 + z50 so_c22_75_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x21 + z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_30_io_out_0 so_c53_30_io_out_1 so_c53_30_io_out_2 so_c53_31_io_out_0 so_c53_31_io_out_1 so_c53_31_io_out_2 so_c53_32_io_out_0 so_c53_32_io_out_1 so_c53_32_io_out_2 so_c53_91_io_out_0 so_c53_91_io_out_1 so_c53_91_io_out_2 so_c32_15_io_out_0 so_c32_15_io_out_1 so_c53_116_io_out_0 so_c53_116_io_out_1 so_c53_116_io_out_2 so_c22_75_io_out_0 so_c22_75_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_30_io_out_0 so_c53_31_io_out_0 so_c53_32_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_91_io_out_0 so_c32_15_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_116_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_23 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_33_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_33_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_33_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_34_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_34_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_34_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_35_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_35_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_35_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_92_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_92_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_92_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_16_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_16_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_117_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_117_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_117_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_76_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_117_io_out_0, io_in_1 := x23 }
  let so_c22_76_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_117_io_out_0, io_in_1 := x23 }
  (z50 so_c22_76_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_33_io_out_1 + z50 so_c53_33_io_out_2 + z50 so_c53_34_io_out_1 + z50 so_c53_34_io_out_2 + z50 so_c53_35_io_out_1 + z50 so_c53_35_io_out_2 + z50 so_c53_92_io_out_1 + z50 so_c53_92_io_out_2 + z50 so_c32_16_io_out_1 + z50 so_c53_117_io_out_1 + z50 so_c53_117_io_out_2 + z50 so_c22_76_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_33_io_out_0 so_c53_33_io_out_1 so_c53_33_io_out_2 so_c53_34_io_out_0 so_c53_34_io_out_1 so_c53_34_io_out_2 so_c53_35_io_out_0 so_c53_35_io_out_1 so_c53_35_io_out_2 so_c53_92_io_out_0 so_c53_92_io_out_1 so_c53_92_io_out_2 so_c32_16_io_out_0 so_c32_16_io_out_1 so_c53_117_io_out_0 so_c53_117_io_out_1 so_c53_117_io_out_2 so_c22_76_io_out_0 so_c22_76_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_33_io_out_0 so_c53_34_io_out_0 so_c53_35_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_92_io_out_0 so_c32_16_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_117_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_24 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_36_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_36_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_36_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_37_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_37_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_37_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_38_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_38_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_38_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_93_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_93_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_93_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_17_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_17_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_118_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_118_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_118_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_77_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_118_io_out_0, io_in_1 := x23 }
  let so_c22_77_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_118_io_out_0, io_in_1 := x23 }
  (z50 so_c22_77_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_36_io_out_1 + z50 so_c53_36_io_out_2 + z50 so_c53_37_io_out_1 + z50 so_c53_37_io_out_2 + z50 so_c53_38_io_out_1 + z50 so_c53_38_io_out_2 + z50 so_c53_93_io_out_1 + z50 so_c53_93_io_out_2 + z50 so_c32_17_io_out_1 + z50 so_c53_118_io_out_1 + z50 so_c53_118_io_out_2 + z50 so_c22_77_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_36_io_out_0 so_c53_36_io_out_1 so_c53_36_io_out_2 so_c53_37_io_out_0 so_c53_37_io_out_1 so_c53_37_io_out_2 so_c53_38_io_out_0 so_c53_38_io_out_1 so_c53_38_io_out_2 so_c53_93_io_out_0 so_c53_93_io_out_1 so_c53_93_io_out_2 so_c32_17_io_out_0 so_c32_17_io_out_1 so_c53_118_io_out_0 so_c53_118_io_out_1 so_c53_118_io_out_2 so_c22_77_io_out_0 so_c22_77_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_36_io_out_0 so_c53_37_io_out_0 so_c53_38_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_93_io_out_0 so_c32_17_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_118_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_25 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_39_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_39_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_39_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_40_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_40_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_40_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_41_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_41_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_41_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_94_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_94_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_94_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_18_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_18_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_119_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_119_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_119_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_78_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_119_io_out_0, io_in_1 := x23 }
  let so_c22_78_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_119_io_out_0, io_in_1 := x23 }
  (z50 so_c22_78_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_39_io_out_1 + z50 so_c53_39_io_out_2 + z50 so_c53_40_io_out_1 + z50 so_c53_40_io_out_2 + z50 so_c53_41_io_out_1 + z50 so_c53_41_io_out_2 + z50 so_c53_94_io_out_1 + z50 so_c53_94_io_out_2 + z50 so_c32_18_io_out_1 + z50 so_c53_119_io_out_1 + z50 so_c53_119_io_out_2 + z50 so_c22_78_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_39_io_out_0 so_c53_39_io_out_1 so_c53_39_io_out_2 so_c53_40_io_out_0 so_c53_40_io_out_1 so_c53_40_io_out_2 so_c53_41_io_out_0 so_c53_41_io_out_1 so_c53_41_io_out_2 so_c53_94_io_out_0 so_c53_94_io_out_1 so_c53_94_io_out_2 so_c32_18_io_out_0 so_c32_18_io_out_1 so_c53_119_io_out_0 so_c53_119_io_out_1 so_c53_119_io_out_2 so_c22_78_io_out_0 so_c22_78_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_39_io_out_0 so_c53_40_io_out_0 so_c53_41_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_94_io_out_0 so_c32_18_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_119_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_26 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_42_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_42_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_42_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_43_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_43_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_43_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_44_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_44_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_44_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_95_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_95_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_95_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_19_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_19_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_120_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_120_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_120_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_79_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_120_io_out_0, io_in_1 := x23 }
  let so_c22_79_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_120_io_out_0, io_in_1 := x23 }
  (z50 so_c22_79_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_42_io_out_1 + z50 so_c53_42_io_out_2 + z50 so_c53_43_io_out_1 + z50 so_c53_43_io_out_2 + z50 so_c53_44_io_out_1 + z50 so_c53_44_io_out_2 + z50 so_c53_95_io_out_1 + z50 so_c53_95_io_out_2 + z50 so_c32_19_io_out_1 + z50 so_c53_120_io_out_1 + z50 so_c53_120_io_out_2 + z50 so_c22_79_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_42_io_out_0 so_c53_42_io_out_1 so_c53_42_io_out_2 so_c53_43_io_out_0 so_c53_43_io_out_1 so_c53_43_io_out_2 so_c53_44_io_out_0 so_c53_44_io_out_1 so_c53_44_io_out_2 so_c53_95_io_out_0 so_c53_95_io_out_1 so_c53_95_io_out_2 so_c32_19_io_out_0 so_c32_19_io_out_1 so_c53_120_io_out_0 so_c53_120_io_out_1 so_c53_120_io_out_2 so_c22_79_io_out_0 so_c22_79_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_42_io_out_0 so_c53_43_io_out_0 so_c53_44_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_95_io_out_0 so_c32_19_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_120_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_27 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_45_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_45_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_45_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_46_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_46_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_46_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_47_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_47_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_47_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_96_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_96_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_96_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_20_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_20_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_121_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_121_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_121_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_80_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_121_io_out_0, io_in_1 := x23 }
  let so_c22_80_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_121_io_out_0, io_in_1 := x23 }
  (z50 so_c22_80_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_45_io_out_1 + z50 so_c53_45_io_out_2 + z50 so_c53_46_io_out_1 + z50 so_c53_46_io_out_2 + z50 so_c53_47_io_out_1 + z50 so_c53_47_io_out_2 + z50 so_c53_96_io_out_1 + z50 so_c53_96_io_out_2 + z50 so_c32_20_io_out_1 + z50 so_c53_121_io_out_1 + z50 so_c53_121_io_out_2 + z50 so_c22_80_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_45_io_out_0 so_c53_45_io_out_1 so_c53_45_io_out_2 so_c53_46_io_out_0 so_c53_46_io_out_1 so_c53_46_io_out_2 so_c53_47_io_out_0 so_c53_47_io_out_1 so_c53_47_io_out_2 so_c53_96_io_out_0 so_c53_96_io_out_1 so_c53_96_io_out_2 so_c32_20_io_out_0 so_c32_20_io_out_1 so_c53_121_io_out_0 so_c53_121_io_out_1 so_c53_121_io_out_2 so_c22_80_io_out_0 so_c22_80_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_45_io_out_0 so_c53_46_io_out_0 so_c53_47_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_96_io_out_0 so_c32_20_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_121_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_28 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) (x24 : BitVec 1) :
  let so_c53_48_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_48_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_48_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_49_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_49_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_49_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_50_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_50_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_50_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_97_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_97_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_97_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c32_21_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c32_21_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x17, io_in_1 := x18, io_in_2 := x19 }
  let so_c53_122_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_122_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c53_122_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := x20, io_in_3 := x21, io_in_4 := x22 }
  let so_c22_81_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_122_io_out_0, io_in_1 := x23 }
  let so_c22_81_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_122_io_out_0, io_in_1 := x23 }
  (z50 so_c22_81_io_out_0 + z50 x24) + (2 : BitVec 50) * (z50 so_c53_48_io_out_1 + z50 so_c53_48_io_out_2 + z50 so_c53_49_io_out_1 + z50 so_c53_49_io_out_2 + z50 so_c53_50_io_out_1 + z50 so_c53_50_io_out_2 + z50 so_c53_97_io_out_1 + z50 so_c53_97_io_out_2 + z50 so_c32_21_io_out_1 + z50 so_c53_122_io_out_1 + z50 so_c53_122_io_out_2 + z50 so_c22_81_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12 + z50 x13 + z50 x15) + (z50 x4 + z50 x17 + z50 x9 + z50 x18 + z50 x14 + z50 x19 + z50 x16 + z50 x20 + z50 x21 + z50 x22 + z50 x23 + z50 x24) := by
  intro so_c53_48_io_out_0 so_c53_48_io_out_1 so_c53_48_io_out_2 so_c53_49_io_out_0 so_c53_49_io_out_1 so_c53_49_io_out_2 so_c53_50_io_out_0 so_c53_50_io_out_1 so_c53_50_io_out_2 so_c53_97_io_out_0 so_c53_97_io_out_1 so_c53_97_io_out_2 so_c32_21_io_out_0 so_c32_21_io_out_1 so_c53_122_io_out_0 so_c53_122_io_out_1 so_c53_122_io_out_2 so_c22_81_io_out_0 so_c22_81_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring x10 x11 x12 x13 x14
  have hc3 := c53_ring so_c53_48_io_out_0 so_c53_49_io_out_0 so_c53_50_io_out_0 x15 x16
  have hc4 := c32_ring x17 x18 x19
  have hc5 := c53_ring so_c53_97_io_out_0 so_c32_21_io_out_0 x20 x21 x22
  have hc6 := c22_ring so_c53_122_io_out_0 x23
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_29 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) (x23 : BitVec 1) :
  let so_c22_22_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_22_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_51_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_51_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_51_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_52_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_52_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_52_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_53_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_53_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_53_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_98_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_98_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_98_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_123_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_123_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c53_123_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := x19, io_in_3 := x20, io_in_4 := x21 }
  let so_c22_82_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_123_io_out_0, io_in_1 := x22 }
  let so_c22_82_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_123_io_out_0, io_in_1 := x22 }
  (z50 so_c22_82_io_out_0 + z50 x23) + (2 : BitVec 50) * (z50 so_c22_22_io_out_1 + z50 so_c53_51_io_out_1 + z50 so_c53_51_io_out_2 + z50 so_c53_52_io_out_1 + z50 so_c53_52_io_out_2 + z50 so_c53_53_io_out_1 + z50 so_c53_53_io_out_2 + z50 so_c53_98_io_out_1 + z50 so_c53_98_io_out_2 + z50 so_c53_123_io_out_1 + z50 so_c53_123_io_out_2 + z50 so_c22_82_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14 + z50 x15) + (z50 x6 + z50 x17 + z50 x11 + z50 x0 + z50 x16 + z50 x1 + z50 x18 + z50 x19 + z50 x20 + z50 x21 + z50 x22 + z50 x23) := by
  intro so_c22_22_io_out_0 so_c22_22_io_out_1 so_c53_51_io_out_0 so_c53_51_io_out_1 so_c53_51_io_out_2 so_c53_52_io_out_0 so_c53_52_io_out_1 so_c53_52_io_out_2 so_c53_53_io_out_0 so_c53_53_io_out_1 so_c53_53_io_out_2 so_c53_98_io_out_0 so_c53_98_io_out_1 so_c53_98_io_out_2 so_c53_123_io_out_0 so_c53_123_io_out_1 so_c53_123_io_out_2 so_c22_82_io_out_0 so_c22_82_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c53_ring x12 x13 x14 x15 x16
  have hc4 := c53_ring so_c53_51_io_out_0 so_c53_52_io_out_0 so_c53_53_io_out_0 x17 x18
  have hc5 := c53_ring so_c53_98_io_out_0 so_c22_22_io_out_0 x19 x20 x21
  have hc6 := c22_ring so_c53_123_io_out_0 x22
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_30 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) (x22 : BitVec 1) :
  let so_c53_54_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_54_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_54_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_55_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_55_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_55_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c32_6_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12 }
  let so_c32_6_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x10, io_in_1 := x11, io_in_2 := x12 }
  let so_c53_99_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_99_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_99_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0, io_in_3 := x13, io_in_4 := x14 }
  let so_c32_22_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x15, io_in_1 := x16, io_in_2 := x17 }
  let so_c32_22_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x15, io_in_1 := x16, io_in_2 := x17 }
  let so_c53_124_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := x18, io_in_3 := x19, io_in_4 := x20 }
  let so_c53_124_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := x18, io_in_3 := x19, io_in_4 := x20 }
  let so_c53_124_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := x18, io_in_3 := x19, io_in_4 := x20 }
  let so_c22_83_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_124_io_out_0, io_in_1 := x21 }
  let so_c22_83_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_124_io_out_0, io_in_1 := x21 }
  (z50 so_c22_83_io_out_0 + z50 x22) + (2 : BitVec 50) * (z50 so_c53_54_io_out_1 + z50 so_c53_54_io_out_2 + z50 so_c53_55_io_out_1 + z50 so_c53_55_io_out_2 + z50 so_c32_6_io_out_1 + z50 so_c53_99_io_out_1 + z50 so_c53_99_io_out_2 + z50 so_c32_22_io_out_1 + z50 so_c53_124_io_out_1 + z50 so_c53_124_io_out_2 + z50 so_c22_83_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10 + z50 x11 + z50 x12) + (z50 x19 + z50 x4 + z50 x15 + z50 x9 + z50 x16 + z50 x13 + z50 x17 + z50 x14 + z50 x18 + z50 x20 + z50 x21 + z50 x22) := by
  intro so_c53_54_io_out_0 so_c53_54_io_out_1 so_c53_54_io_out_2 so_c53_55_io_out_0 so_c53_55_io_out_1 so_c53_55_io_out_2 so_c32_6_io_out_0 so_c32_6_io_out_1 so_c53_99_io_out_0 so_c53_99_io_out_1 so_c53_99_io_out_2 so_c32_22_io_out_0 so_c32_22_io_out_1 so_c53_124_io_out_0 so_c53_124_io_out_1 so_c53_124_io_out_2 so_c22_83_io_out_0 so_c22_83_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c32_ring x10 x11 x12
  have hc3 := c53_ring so_c53_54_io_out_0 so_c53_55_io_out_0 so_c32_6_io_out_0 x13 x14
  have hc4 := c32_ring x15 x16 x17
  have hc5 := c53_ring so_c53_99_io_out_0 so_c32_22_io_out_0 x18 x19 x20
  have hc6 := c22_ring so_c53_124_io_out_0 x21
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_31 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) (x21 : BitVec 1) :
  let so_c22_23_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_23_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_56_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_56_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_56_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_57_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_57_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_57_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c32_7_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c32_7_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x12, io_in_1 := x13, io_in_2 := x14 }
  let so_c53_100_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_100_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_100_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_125_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_125_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c53_125_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := x17, io_in_3 := x18, io_in_4 := x19 }
  let so_c22_84_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_125_io_out_0, io_in_1 := x20 }
  let so_c22_84_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_125_io_out_0, io_in_1 := x20 }
  (z50 so_c22_84_io_out_0 + z50 x21) + (2 : BitVec 50) * (z50 so_c22_23_io_out_1 + z50 so_c53_56_io_out_1 + z50 so_c53_56_io_out_2 + z50 so_c53_57_io_out_1 + z50 so_c53_57_io_out_2 + z50 so_c32_7_io_out_1 + z50 so_c53_100_io_out_1 + z50 so_c53_100_io_out_2 + z50 so_c53_125_io_out_1 + z50 so_c53_125_io_out_2 + z50 so_c22_84_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12 + z50 x13 + z50 x14) + (z50 x6 + z50 x15 + z50 x11 + z50 x0 + z50 x1 + z50 x16 + z50 x17 + z50 x18 + z50 x19 + z50 x20 + z50 x21) := by
  intro so_c22_23_io_out_0 so_c22_23_io_out_1 so_c53_56_io_out_0 so_c53_56_io_out_1 so_c53_56_io_out_2 so_c53_57_io_out_0 so_c53_57_io_out_1 so_c53_57_io_out_2 so_c32_7_io_out_0 so_c32_7_io_out_1 so_c53_100_io_out_0 so_c53_100_io_out_1 so_c53_100_io_out_2 so_c53_125_io_out_0 so_c53_125_io_out_1 so_c53_125_io_out_2 so_c22_84_io_out_0 so_c22_84_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c32_ring x12 x13 x14
  have hc4 := c53_ring so_c53_56_io_out_0 so_c53_57_io_out_0 so_c32_7_io_out_0 x15 x16
  have hc5 := c53_ring so_c53_100_io_out_0 so_c22_23_io_out_0 x17 x18 x19
  have hc6 := c22_ring so_c53_125_io_out_0 x20
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_32 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) :
  let so_c22_24_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_24_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_6_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c22_6_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c53_58_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_58_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_58_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_59_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_59_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_59_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_101_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_101_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_101_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_126_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_126_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_126_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c22_85_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_126_io_out_0, io_in_1 := x19 }
  let so_c22_85_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_126_io_out_0, io_in_1 := x19 }
  (z50 so_c22_85_io_out_0 + z50 x20) + (2 : BitVec 50) * (z50 so_c22_24_io_out_1 + z50 so_c22_6_io_out_1 + z50 so_c53_58_io_out_1 + z50 so_c53_58_io_out_2 + z50 so_c53_59_io_out_1 + z50 so_c53_59_io_out_2 + z50 so_c53_101_io_out_1 + z50 so_c53_101_io_out_2 + z50 so_c53_126_io_out_1 + z50 so_c53_126_io_out_2 + z50 so_c22_85_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x9 + z50 x10 + z50 x11 + z50 x12) + (z50 x17 + z50 x8 + z50 x14 + z50 x13 + z50 x0 + z50 x1 + z50 x15 + z50 x16 + z50 x18 + z50 x19 + z50 x20) := by
  intro so_c22_24_io_out_0 so_c22_24_io_out_1 so_c22_6_io_out_0 so_c22_6_io_out_1 so_c53_58_io_out_0 so_c53_58_io_out_1 so_c53_58_io_out_2 so_c53_59_io_out_0 so_c53_59_io_out_1 so_c53_59_io_out_2 so_c53_101_io_out_0 so_c53_101_io_out_1 so_c53_101_io_out_2 so_c53_126_io_out_0 so_c53_126_io_out_1 so_c53_126_io_out_2 so_c22_85_io_out_0 so_c22_85_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c22_ring x2 x3
  have hc2 := c53_ring x4 x5 x6 x7 x8
  have hc3 := c53_ring x9 x10 x11 x12 x13
  have hc4 := c53_ring so_c53_58_io_out_0 so_c53_59_io_out_0 so_c22_6_io_out_0 x14 x15
  have hc5 := c53_ring so_c53_101_io_out_0 so_c22_24_io_out_0 x16 x17 x18
  have hc6 := c22_ring so_c53_126_io_out_0 x19
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_33 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) (x20 : BitVec 1) :
  let so_c22_25_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_25_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_7_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c22_7_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x2, io_in_1 := x3 }
  let so_c53_60_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_60_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_60_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x4, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_61_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_61_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_61_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x9, io_in_1 := x10, io_in_2 := x11, io_in_3 := x12, io_in_4 := x13 }
  let so_c53_102_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_102_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_102_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0, io_in_3 := x14, io_in_4 := x15 }
  let so_c53_127_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_127_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c53_127_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := x16, io_in_3 := x17, io_in_4 := x18 }
  let so_c22_86_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_127_io_out_0, io_in_1 := x19 }
  let so_c22_86_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_127_io_out_0, io_in_1 := x19 }
  (z50 so_c22_86_io_out_0 + z50 x20) + (2 : BitVec 50) * (z50 so_c22_25_io_out_1 + z50 so_c22_7_io_out_1 + z50 so_c53_60_io_out_1 + z50 so_c53_60_io_out_2 + z50 so_c53_61_io_out_1 + z50 so_c53_61_io_out_2 + z50 so_c53_102_io_out_1 + z50 so_c53_102_io_out_2 + z50 so_c53_127_io_out_1 + z50 so_c53_127_io_out_2 + z50 so_c22_86_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x9 + z50 x10 + z50 x11 + z50 x12) + (z50 x17 + z50 x1 + z50 x8 + z50 x14 + z50 x13 + z50 x0 + z50 x15 + z50 x16 + z50 x18 + z50 x19 + z50 x20) := by
  intro so_c22_25_io_out_0 so_c22_25_io_out_1 so_c22_7_io_out_0 so_c22_7_io_out_1 so_c53_60_io_out_0 so_c53_60_io_out_1 so_c53_60_io_out_2 so_c53_61_io_out_0 so_c53_61_io_out_1 so_c53_61_io_out_2 so_c53_102_io_out_0 so_c53_102_io_out_1 so_c53_102_io_out_2 so_c53_127_io_out_0 so_c53_127_io_out_1 so_c53_127_io_out_2 so_c22_86_io_out_0 so_c22_86_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c22_ring x2 x3
  have hc2 := c53_ring x4 x5 x6 x7 x8
  have hc3 := c53_ring x9 x10 x11 x12 x13
  have hc4 := c53_ring so_c53_60_io_out_0 so_c53_61_io_out_0 so_c22_7_io_out_0 x14 x15
  have hc5 := c53_ring so_c53_102_io_out_0 so_c22_25_io_out_0 x16 x17 x18
  have hc6 := c22_ring so_c53_127_io_out_0 x19
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6

private theorem col_inv_34 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) (x19 : BitVec 1) :
  let so_c22_26_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_26_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c53_62_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_62_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_62_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x2, io_in_1 := x3, io_in_2 := x4, io_in_3 := x5, io_in_4 := x6 }
  let so_c53_63_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_63_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_63_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x7, io_in_1 := x8, io_in_2 := x9, io_in_3 := x10, io_in_4 := x11 }
  let so_c53_103_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_103_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_103_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := x12, io_in_3 := x13, io_in_4 := x14 }
  let so_c53_128_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := x15, io_in_3 := x16, io_in_4 := x17 }
  let so_c53_128_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := x15, io_in_3 := x16, io_in_4 := x17 }
  let so_c53_128_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := x15, io_in_3 := x16, io_in_4 := x17 }
  let so_c22_87_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_128_io_out_0, io_in_1 := x18 }
  let so_c22_87_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_128_io_out_0, io_in_1 := x18 }
  (z50 so_c22_87_io_out_0 + z50 x19) + (2 : BitVec 50) * (z50 so_c22_26_io_out_1 + z50 so_c53_62_io_out_1 + z50 so_c53_62_io_out_2 + z50 so_c53_63_io_out_1 + z50 so_c53_63_io_out_2 + z50 so_c53_103_io_out_1 + z50 so_c53_103_io_out_2 + z50 so_c53_128_io_out_1 + z50 so_c53_128_io_out_2 + z50 so_c22_87_io_out_1) = (z50 x2 + z50 x3 + z50 x4 + z50 x5 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x12) + (z50 x16 + z50 x1 + z50 x6 + z50 x13 + z50 x11 + z50 x0 + z50 x14 + z50 x15 + z50 x17 + z50 x18 + z50 x19) := by
  intro so_c22_26_io_out_0 so_c22_26_io_out_1 so_c53_62_io_out_0 so_c53_62_io_out_1 so_c53_62_io_out_2 so_c53_63_io_out_0 so_c53_63_io_out_1 so_c53_63_io_out_2 so_c53_103_io_out_0 so_c53_103_io_out_1 so_c53_103_io_out_2 so_c53_128_io_out_0 so_c53_128_io_out_1 so_c53_128_io_out_2 so_c22_87_io_out_0 so_c22_87_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c53_ring x2 x3 x4 x5 x6
  have hc2 := c53_ring x7 x8 x9 x10 x11
  have hc3 := c53_ring so_c53_62_io_out_0 so_c53_63_io_out_0 x12 x13 x14
  have hc4 := c53_ring so_c53_103_io_out_0 so_c22_26_io_out_0 x15 x16 x17
  have hc5 := c22_ring so_c53_128_io_out_0 x18
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5

private theorem col_inv_35 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) (x17 : BitVec 1) (x18 : BitVec 1) :
  let so_c53_64_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_64_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_64_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_65_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_65_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_65_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_104_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_104_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_104_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_129_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_129_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c53_129_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := x13, io_in_2 := x14, io_in_3 := x15, io_in_4 := x16 }
  let so_c22_88_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_129_io_out_0, io_in_1 := x17 }
  let so_c22_88_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_129_io_out_0, io_in_1 := x17 }
  (z50 so_c22_88_io_out_0 + z50 x18) + (2 : BitVec 50) * (z50 so_c53_64_io_out_1 + z50 so_c53_64_io_out_2 + z50 so_c53_65_io_out_1 + z50 so_c53_65_io_out_2 + z50 so_c53_104_io_out_1 + z50 so_c53_104_io_out_2 + z50 so_c53_129_io_out_1 + z50 so_c53_129_io_out_2 + z50 so_c22_88_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8 + z50 x10) + (z50 x15 + z50 x4 + z50 x11 + z50 x9 + z50 x13 + z50 x12 + z50 x14 + z50 x16 + z50 x17 + z50 x18) := by
  intro so_c53_64_io_out_0 so_c53_64_io_out_1 so_c53_64_io_out_2 so_c53_65_io_out_0 so_c53_65_io_out_1 so_c53_65_io_out_2 so_c53_104_io_out_0 so_c53_104_io_out_1 so_c53_104_io_out_2 so_c53_129_io_out_0 so_c53_129_io_out_1 so_c53_129_io_out_2 so_c22_88_io_out_0 so_c22_88_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_64_io_out_0 so_c53_65_io_out_0 x10 x11 x12
  have hc3 := c53_ring so_c53_104_io_out_0 x13 x14 x15 x16
  have hc4 := c22_ring so_c53_129_io_out_0 x17
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_36 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) (x16 : BitVec 1) :
  let so_c53_66_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_66_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_66_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_67_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_67_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_67_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_105_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_105_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_105_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c22_44_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_105_io_out_0, io_in_1 := x13 }
  let so_c22_44_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_105_io_out_0, io_in_1 := x13 }
  let so_c32_31_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c22_44_io_out_0, io_in_1 := x14, io_in_2 := x15 }
  let so_c32_31_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c22_44_io_out_0, io_in_1 := x14, io_in_2 := x15 }
  (z50 so_c32_31_io_out_0 + z50 x16) + (2 : BitVec 50) * (z50 so_c53_66_io_out_1 + z50 so_c53_66_io_out_2 + z50 so_c53_67_io_out_1 + z50 so_c53_67_io_out_2 + z50 so_c53_105_io_out_1 + z50 so_c53_105_io_out_2 + z50 so_c22_44_io_out_1 + z50 so_c32_31_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8) + (z50 x4 + z50 x10 + z50 x9 + z50 x11 + z50 x12 + z50 x13 + z50 x14 + z50 x15 + z50 x16) := by
  intro so_c53_66_io_out_0 so_c53_66_io_out_1 so_c53_66_io_out_2 so_c53_67_io_out_0 so_c53_67_io_out_1 so_c53_67_io_out_2 so_c53_105_io_out_0 so_c53_105_io_out_1 so_c53_105_io_out_2 so_c22_44_io_out_0 so_c22_44_io_out_1 so_c32_31_io_out_0 so_c32_31_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_66_io_out_0 so_c53_67_io_out_0 x10 x11 x12
  have hc3 := c22_ring so_c53_105_io_out_0 x13
  have hc4 := c32_ring so_c22_44_io_out_0 x14 x15
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_37 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) (x15 : BitVec 1) :
  let so_c53_68_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_68_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_68_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_69_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_69_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_69_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_106_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_106_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c53_106_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := x10, io_in_3 := x11, io_in_4 := x12 }
  let so_c22_45_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_106_io_out_0, io_in_1 := x13 }
  let so_c22_45_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_106_io_out_0, io_in_1 := x13 }
  let so_c22_89_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_45_io_out_0, io_in_1 := x14 }
  let so_c22_89_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_45_io_out_0, io_in_1 := x14 }
  (z50 so_c22_89_io_out_0 + z50 x15) + (2 : BitVec 50) * (z50 so_c53_68_io_out_1 + z50 so_c53_68_io_out_2 + z50 so_c53_69_io_out_1 + z50 so_c53_69_io_out_2 + z50 so_c53_106_io_out_1 + z50 so_c53_106_io_out_2 + z50 so_c22_45_io_out_1 + z50 so_c22_89_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7 + z50 x8) + (z50 x4 + z50 x10 + z50 x9 + z50 x11 + z50 x12 + z50 x13 + z50 x14 + z50 x15) := by
  intro so_c53_68_io_out_0 so_c53_68_io_out_1 so_c53_68_io_out_2 so_c53_69_io_out_0 so_c53_69_io_out_1 so_c53_69_io_out_2 so_c53_106_io_out_0 so_c53_106_io_out_1 so_c53_106_io_out_2 so_c22_45_io_out_0 so_c22_45_io_out_1 so_c22_89_io_out_0 so_c22_89_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring x5 x6 x7 x8 x9
  have hc2 := c53_ring so_c53_68_io_out_0 so_c53_69_io_out_0 x10 x11 x12
  have hc3 := c22_ring so_c53_106_io_out_0 x13
  have hc4 := c22_ring so_c22_45_io_out_0 x14
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_38 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) (x14 : BitVec 1) :
  let so_c53_70_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_70_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_70_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_8_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c32_8_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c53_107_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_107_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_107_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c32_29_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_107_io_out_0, io_in_1 := x11, io_in_2 := x12 }
  let so_c32_29_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_107_io_out_0, io_in_1 := x11, io_in_2 := x12 }
  let so_c22_90_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_29_io_out_0, io_in_1 := x13 }
  let so_c22_90_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_29_io_out_0, io_in_1 := x13 }
  (z50 so_c22_90_io_out_0 + z50 x14) + (2 : BitVec 50) * (z50 so_c53_70_io_out_1 + z50 so_c53_70_io_out_2 + z50 so_c32_8_io_out_1 + z50 so_c53_107_io_out_1 + z50 so_c53_107_io_out_2 + z50 so_c32_29_io_out_1 + z50 so_c22_90_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7) + (z50 x4 + z50 x9 + z50 x8 + z50 x11 + z50 x10 + z50 x12 + z50 x13 + z50 x14) := by
  intro so_c53_70_io_out_0 so_c53_70_io_out_1 so_c53_70_io_out_2 so_c32_8_io_out_0 so_c32_8_io_out_1 so_c53_107_io_out_0 so_c53_107_io_out_1 so_c53_107_io_out_2 so_c32_29_io_out_0 so_c32_29_io_out_1 so_c22_90_io_out_0 so_c22_90_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring x5 x6 x7
  have hc2 := c53_ring so_c53_70_io_out_0 so_c32_8_io_out_0 x8 x9 x10
  have hc3 := c32_ring so_c53_107_io_out_0 x11 x12
  have hc4 := c22_ring so_c32_29_io_out_0 x13
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_39 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) (x13 : BitVec 1) :
  let so_c53_71_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_71_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_71_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_9_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c32_9_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x5, io_in_1 := x6, io_in_2 := x7 }
  let so_c53_108_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_108_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c53_108_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := x8, io_in_3 := x9, io_in_4 := x10 }
  let so_c22_46_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_108_io_out_0, io_in_1 := x11 }
  let so_c22_46_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_108_io_out_0, io_in_1 := x11 }
  let so_c22_91_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_46_io_out_0, io_in_1 := x12 }
  let so_c22_91_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_46_io_out_0, io_in_1 := x12 }
  (z50 so_c22_91_io_out_0 + z50 x13) + (2 : BitVec 50) * (z50 so_c53_71_io_out_1 + z50 so_c53_71_io_out_2 + z50 so_c32_9_io_out_1 + z50 so_c53_108_io_out_1 + z50 so_c53_108_io_out_2 + z50 so_c22_46_io_out_1 + z50 so_c22_91_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6 + z50 x7) + (z50 x4 + z50 x8 + z50 x9 + z50 x10 + z50 x11 + z50 x12 + z50 x13) := by
  intro so_c53_71_io_out_0 so_c53_71_io_out_1 so_c53_71_io_out_2 so_c32_9_io_out_0 so_c32_9_io_out_1 so_c53_108_io_out_0 so_c53_108_io_out_1 so_c53_108_io_out_2 so_c22_46_io_out_0 so_c22_46_io_out_1 so_c22_91_io_out_0 so_c22_91_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring x5 x6 x7
  have hc2 := c53_ring so_c53_71_io_out_0 so_c32_9_io_out_0 x8 x9 x10
  have hc3 := c22_ring so_c53_108_io_out_0 x11
  have hc4 := c22_ring so_c22_46_io_out_0 x12
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_40 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) :
  let so_c53_72_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_72_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_72_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_8_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x5, io_in_1 := x6 }
  let so_c22_8_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x5, io_in_1 := x6 }
  let so_c53_109_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_109_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_109_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c22_47_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_109_io_out_0, io_in_1 := x10 }
  let so_c22_47_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_109_io_out_0, io_in_1 := x10 }
  let so_c22_92_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_47_io_out_0, io_in_1 := x11 }
  let so_c22_92_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_47_io_out_0, io_in_1 := x11 }
  (z50 so_c22_92_io_out_0 + z50 x12) + (2 : BitVec 50) * (z50 so_c53_72_io_out_1 + z50 so_c53_72_io_out_2 + z50 so_c22_8_io_out_1 + z50 so_c53_109_io_out_1 + z50 so_c53_109_io_out_2 + z50 so_c22_47_io_out_1 + z50 so_c22_92_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6) + (z50 x4 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x11 + z50 x12) := by
  intro so_c53_72_io_out_0 so_c53_72_io_out_1 so_c53_72_io_out_2 so_c22_8_io_out_0 so_c22_8_io_out_1 so_c53_109_io_out_0 so_c53_109_io_out_1 so_c53_109_io_out_2 so_c22_47_io_out_0 so_c22_47_io_out_1 so_c22_92_io_out_0 so_c22_92_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring x5 x6
  have hc2 := c53_ring so_c53_72_io_out_0 so_c22_8_io_out_0 x7 x8 x9
  have hc3 := c22_ring so_c53_109_io_out_0 x10
  have hc4 := c22_ring so_c22_47_io_out_0 x11
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_41 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) (x12 : BitVec 1) :
  let so_c53_73_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_73_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_73_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_9_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x5, io_in_1 := x6 }
  let so_c22_9_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x5, io_in_1 := x6 }
  let so_c53_110_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_110_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c53_110_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := x7, io_in_3 := x8, io_in_4 := x9 }
  let so_c22_48_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_110_io_out_0, io_in_1 := x10 }
  let so_c22_48_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_110_io_out_0, io_in_1 := x10 }
  let so_c22_93_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_48_io_out_0, io_in_1 := x11 }
  let so_c22_93_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_48_io_out_0, io_in_1 := x11 }
  (z50 so_c22_93_io_out_0 + z50 x12) + (2 : BitVec 50) * (z50 so_c53_73_io_out_1 + z50 so_c53_73_io_out_2 + z50 so_c22_9_io_out_1 + z50 so_c53_110_io_out_1 + z50 so_c53_110_io_out_2 + z50 so_c22_48_io_out_1 + z50 so_c22_93_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5 + z50 x6) + (z50 x4 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x11 + z50 x12) := by
  intro so_c53_73_io_out_0 so_c53_73_io_out_1 so_c53_73_io_out_2 so_c22_9_io_out_0 so_c22_9_io_out_1 so_c53_110_io_out_0 so_c53_110_io_out_1 so_c53_110_io_out_2 so_c22_48_io_out_0 so_c22_48_io_out_1 so_c22_93_io_out_0 so_c22_93_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring x5 x6
  have hc2 := c53_ring so_c53_73_io_out_0 so_c22_9_io_out_0 x7 x8 x9
  have hc3 := c22_ring so_c53_110_io_out_0 x10
  have hc4 := c22_ring so_c22_48_io_out_0 x11
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4

private theorem col_inv_42 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) (x11 : BitVec 1) :
  let so_c53_74_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_74_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_74_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_111_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_111_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c53_111_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := x5, io_in_2 := x6, io_in_3 := x7, io_in_4 := x8 }
  let so_c22_49_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_111_io_out_0, io_in_1 := x9 }
  let so_c22_49_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_111_io_out_0, io_in_1 := x9 }
  let so_c22_94_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_49_io_out_0, io_in_1 := x10 }
  let so_c22_94_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_49_io_out_0, io_in_1 := x10 }
  (z50 so_c22_94_io_out_0 + z50 x11) + (2 : BitVec 50) * (z50 so_c53_74_io_out_1 + z50 so_c53_74_io_out_2 + z50 so_c53_111_io_out_1 + z50 so_c53_111_io_out_2 + z50 so_c22_49_io_out_1 + z50 so_c22_94_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5) + (z50 x4 + z50 x6 + z50 x7 + z50 x8 + z50 x9 + z50 x10 + z50 x11) := by
  intro so_c53_74_io_out_0 so_c53_74_io_out_1 so_c53_74_io_out_2 so_c53_111_io_out_0 so_c53_111_io_out_1 so_c53_111_io_out_2 so_c22_49_io_out_0 so_c22_49_io_out_1 so_c22_94_io_out_0 so_c22_94_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c53_ring so_c53_74_io_out_0 x5 x6 x7 x8
  have hc2 := c22_ring so_c53_111_io_out_0 x9
  have hc3 := c22_ring so_c22_49_io_out_0 x10
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_43 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) (x9 : BitVec 1) (x10 : BitVec 1) :
  let so_c53_75_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_75_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_75_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c32_23_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_75_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c32_23_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_75_io_out_0, io_in_1 := x5, io_in_2 := x6 }
  let so_c32_30_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c32_23_io_out_0, io_in_1 := x7, io_in_2 := x8 }
  let so_c32_30_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c32_23_io_out_0, io_in_1 := x7, io_in_2 := x8 }
  let so_c22_95_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_30_io_out_0, io_in_1 := x9 }
  let so_c22_95_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_30_io_out_0, io_in_1 := x9 }
  (z50 so_c22_95_io_out_0 + z50 x10) + (2 : BitVec 50) * (z50 so_c53_75_io_out_1 + z50 so_c53_75_io_out_2 + z50 so_c32_23_io_out_1 + z50 so_c32_30_io_out_1 + z50 so_c22_95_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3 + z50 x5) + (z50 x4 + z50 x6 + z50 x7 + z50 x8 + z50 x9 + z50 x10) := by
  intro so_c53_75_io_out_0 so_c53_75_io_out_1 so_c53_75_io_out_2 so_c32_23_io_out_0 so_c32_23_io_out_1 so_c32_30_io_out_0 so_c32_30_io_out_1 so_c22_95_io_out_0 so_c22_95_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c32_ring so_c53_75_io_out_0 x5 x6
  have hc2 := c32_ring so_c32_23_io_out_0 x7 x8
  have hc3 := c22_ring so_c32_30_io_out_0 x9
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_44 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) :
  let so_c53_76_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_76_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_76_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_27_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_76_io_out_0, io_in_1 := x5 }
  let so_c22_27_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_76_io_out_0, io_in_1 := x5 }
  let so_c22_50_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_27_io_out_0, io_in_1 := x6 }
  let so_c22_50_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_27_io_out_0, io_in_1 := x6 }
  let so_c22_96_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_50_io_out_0, io_in_1 := x7 }
  let so_c22_96_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_50_io_out_0, io_in_1 := x7 }
  (z50 so_c22_96_io_out_0 + z50 x8) + (2 : BitVec 50) * (z50 so_c53_76_io_out_1 + z50 so_c53_76_io_out_2 + z50 so_c22_27_io_out_1 + z50 so_c22_50_io_out_1 + z50 so_c22_96_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3) + (z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x8) := by
  intro so_c53_76_io_out_0 so_c53_76_io_out_1 so_c53_76_io_out_2 so_c22_27_io_out_0 so_c22_27_io_out_1 so_c22_50_io_out_0 so_c22_50_io_out_1 so_c22_96_io_out_0 so_c22_96_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring so_c53_76_io_out_0 x5
  have hc2 := c22_ring so_c22_27_io_out_0 x6
  have hc3 := c22_ring so_c22_50_io_out_0 x7
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_45 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) (x8 : BitVec 1) :
  let so_c53_77_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_77_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c53_77_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2, io_in_3 := x3, io_in_4 := x4 }
  let so_c22_28_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_77_io_out_0, io_in_1 := x5 }
  let so_c22_28_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_77_io_out_0, io_in_1 := x5 }
  let so_c22_51_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_28_io_out_0, io_in_1 := x6 }
  let so_c22_51_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_28_io_out_0, io_in_1 := x6 }
  let so_c22_97_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_51_io_out_0, io_in_1 := x7 }
  let so_c22_97_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_51_io_out_0, io_in_1 := x7 }
  (z50 so_c22_97_io_out_0 + z50 x8) + (2 : BitVec 50) * (z50 so_c53_77_io_out_1 + z50 so_c53_77_io_out_2 + z50 so_c22_28_io_out_1 + z50 so_c22_51_io_out_1 + z50 so_c22_97_io_out_1) = (z50 x0 + z50 x1 + z50 x2 + z50 x3) + (z50 x4 + z50 x5 + z50 x6 + z50 x7 + z50 x8) := by
  intro so_c53_77_io_out_0 so_c53_77_io_out_1 so_c53_77_io_out_2 so_c22_28_io_out_0 so_c22_28_io_out_1 so_c22_51_io_out_0 so_c22_51_io_out_1 so_c22_97_io_out_0 so_c22_97_io_out_1
  have hc0 := c53_ring x0 x1 x2 x3 x4
  have hc1 := c22_ring so_c53_77_io_out_0 x5
  have hc2 := c22_ring so_c22_28_io_out_0 x6
  have hc3 := c22_ring so_c22_51_io_out_0 x7
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_46 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) (x7 : BitVec 1) :
  let so_c32_10_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c32_10_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c32_24_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c32_10_io_out_0, io_in_1 := x3, io_in_2 := x4 }
  let so_c32_24_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c32_10_io_out_0, io_in_1 := x3, io_in_2 := x4 }
  let so_c22_52_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_24_io_out_0, io_in_1 := x5 }
  let so_c22_52_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_24_io_out_0, io_in_1 := x5 }
  let so_c22_98_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_52_io_out_0, io_in_1 := x6 }
  let so_c22_98_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_52_io_out_0, io_in_1 := x6 }
  (z50 so_c22_98_io_out_0 + z50 x7) + (2 : BitVec 50) * (z50 so_c32_10_io_out_1 + z50 so_c32_24_io_out_1 + z50 so_c22_52_io_out_1 + z50 so_c22_98_io_out_1) = (z50 x0 + z50 x1 + z50 x2) + (z50 x3 + z50 x4 + z50 x5 + z50 x6 + z50 x7) := by
  intro so_c32_10_io_out_0 so_c32_10_io_out_1 so_c32_24_io_out_0 so_c32_24_io_out_1 so_c22_52_io_out_0 so_c22_52_io_out_1 so_c22_98_io_out_0 so_c22_98_io_out_1
  have hc0 := c32_ring x0 x1 x2
  have hc1 := c32_ring so_c32_10_io_out_0 x3 x4
  have hc2 := c22_ring so_c32_24_io_out_0 x5
  have hc3 := c22_ring so_c22_52_io_out_0 x6
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_47 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) (x6 : BitVec 1) :
  let so_c32_11_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c32_11_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := x0, io_in_1 := x1, io_in_2 := x2 }
  let so_c22_29_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_11_io_out_0, io_in_1 := x3 }
  let so_c22_29_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_11_io_out_0, io_in_1 := x3 }
  let so_c22_53_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_29_io_out_0, io_in_1 := x4 }
  let so_c22_53_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_29_io_out_0, io_in_1 := x4 }
  let so_c22_99_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_53_io_out_0, io_in_1 := x5 }
  let so_c22_99_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_53_io_out_0, io_in_1 := x5 }
  (z50 so_c22_99_io_out_0 + z50 x6) + (2 : BitVec 50) * (z50 so_c32_11_io_out_1 + z50 so_c22_29_io_out_1 + z50 so_c22_53_io_out_1 + z50 so_c22_99_io_out_1) = (z50 x0 + z50 x1 + z50 x2) + (z50 x3 + z50 x4 + z50 x5 + z50 x6) := by
  intro so_c32_11_io_out_0 so_c32_11_io_out_1 so_c22_29_io_out_0 so_c22_29_io_out_1 so_c22_53_io_out_0 so_c22_53_io_out_1 so_c22_99_io_out_0 so_c22_99_io_out_1
  have hc0 := c32_ring x0 x1 x2
  have hc1 := c22_ring so_c32_11_io_out_0 x3
  have hc2 := c22_ring so_c22_29_io_out_0 x4
  have hc3 := c22_ring so_c22_53_io_out_0 x5
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_48 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) :
  let so_c22_10_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_10_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_30_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_10_io_out_0, io_in_1 := x2 }
  let so_c22_30_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_10_io_out_0, io_in_1 := x2 }
  let so_c22_54_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_30_io_out_0, io_in_1 := x3 }
  let so_c22_54_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_30_io_out_0, io_in_1 := x3 }
  let so_c22_100_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_54_io_out_0, io_in_1 := x4 }
  let so_c22_100_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_54_io_out_0, io_in_1 := x4 }
  (z50 so_c22_100_io_out_0 + z50 x5) + (2 : BitVec 50) * (z50 so_c22_10_io_out_1 + z50 so_c22_30_io_out_1 + z50 so_c22_54_io_out_1 + z50 so_c22_100_io_out_1) = (z50 x0 + z50 x1) + (z50 x2 + z50 x3 + z50 x4 + z50 x5) := by
  intro so_c22_10_io_out_0 so_c22_10_io_out_1 so_c22_30_io_out_0 so_c22_30_io_out_1 so_c22_54_io_out_0 so_c22_54_io_out_1 so_c22_100_io_out_0 so_c22_100_io_out_1
  have hc0 := c22_ring x0 x1
  have hc1 := c22_ring so_c22_10_io_out_0 x2
  have hc2 := c22_ring so_c22_30_io_out_0 x3
  have hc3 := c22_ring so_c22_54_io_out_0 x4
  linear_combination hc0 + hc1 + hc2 + hc3

private theorem col_inv_49 (x0 : BitVec 1) (x1 : BitVec 1) (x2 : BitVec 1) (x3 : BitVec 1) (x4 : BitVec 1) (x5 : BitVec 1) :
  let so_c22_11_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := x0, io_in_1 := x1 }
  let so_c22_31_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_11_io_out_0, io_in_1 := x2 }
  let so_c22_55_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_31_io_out_0, io_in_1 := x3 }
  let so_c22_101_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_55_io_out_0, io_in_1 := x4 }
  (562949953421312 : BitVec 50) * (z50 so_c22_101_io_out_0 + z50 x5) = (562949953421312 : BitVec 50) * ((z50 x0 + z50 x1) + (z50 x2 + z50 x3 + z50 x4 + z50 x5)) := by
  intro so_c22_11_io_out_0 so_c22_31_io_out_0 so_c22_55_io_out_0 so_c22_101_io_out_0
  have hc0 := c22_col49_ring x0 x1
  have hc1 := c22_col49_ring so_c22_11_io_out_0 x2
  have hc2 := c22_col49_ring so_c22_31_io_out_0 x3
  have hc3 := c22_col49_ring so_c22_55_io_out_0 x4
  linear_combination hc0 + hc1 + hc2 + hc3

-- ---------------------------------------------------------------------------
-- 3. Standalone Leaf Regrouping & Booth Product Combination (Zero Outer Lets!)
-- ---------------------------------------------------------------------------

private theorem group_leaves
    (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 : BitVec 26)
    (cr0 cr1 cr2 cr3 cr4 cr5 cr6 cr7 cr8 cr9 cr10 cr11 : BitVec 2)
    (nt0 nt1 nt2 nt3 nt4 nt5 nt6 nt7 nt8 nt9 nt10 nt11 : BitVec 1) :
    ((((((((((((((((((((((((((((((((((((((((((((((((((z50 ((slice pp0 0 1)) + z50 ((slice cr0 0 1))) + (2 : BitVec 50) * (z50 ((slice pp0 1 1)) + z50 ((slice cr0 1 1)))) + (4 : BitVec 50) * (z50 ((slice pp0 2 1)) + z50 ((slice pp1 0 1)) + z50 ((slice cr1 0 1)))) + (8 : BitVec 50) * (z50 ((slice pp0 3 1)) + z50 ((slice pp1 1 1)) + z50 ((slice cr1 1 1)))) + (16 : BitVec 50) * (z50 ((slice pp0 4 1)) + z50 ((slice pp1 2 1)) + z50 ((slice pp2 0 1)) + z50 ((slice cr2 0 1)) + z50 (BitVec.ofNat 1 0))) + (32 : BitVec 50) * (z50 ((slice pp0 5 1)) + z50 ((slice pp1 3 1)) + z50 ((slice pp2 1 1)) + z50 ((slice cr2 1 1)))) + (64 : BitVec 50) * (z50 ((slice pp0 6 1)) + z50 ((slice pp1 4 1)) + z50 ((slice pp2 2 1)) + z50 ((slice pp3 0 1)) + z50 ((slice cr3 0 1)))) + (128 : BitVec 50) * (z50 ((slice pp0 7 1)) + z50 ((slice pp1 5 1)) + z50 ((slice pp2 3 1)) + z50 ((slice pp3 1 1)) + z50 ((slice cr3 1 1)))) + (256 : BitVec 50) * (z50 ((slice pp4 0 1)) + z50 ((slice cr4 0 1)) + z50 ((slice pp0 8 1)) + z50 ((slice pp1 6 1)) + z50 ((slice pp2 4 1)) + z50 ((slice pp3 2 1)))) + (512 : BitVec 50) * (z50 ((slice pp4 1 1)) + z50 ((slice cr4 1 1)) + z50 ((slice pp0 9 1)) + z50 ((slice pp1 7 1)) + z50 ((slice pp2 5 1)) + z50 ((slice pp3 3 1)) + z50 (BitVec.ofNat 1 0))) + (1024 : BitVec 50) * (z50 ((slice pp0 10 1)) + z50 ((slice pp1 8 1)) + z50 ((slice pp2 6 1)) + z50 ((slice pp3 4 1)) + z50 ((slice pp4 2 1)) + z50 ((slice pp5 0 1)) + z50 ((slice cr5 0 1)))) + (2048 : BitVec 50) * (z50 ((slice pp0 11 1)) + z50 ((slice pp1 9 1)) + z50 ((slice pp2 7 1)) + z50 ((slice pp3 5 1)) + z50 ((slice pp4 3 1)) + z50 ((slice pp5 1 1)) + z50 ((slice cr5 1 1)))) + (4096 : BitVec 50) * (z50 ((slice pp0 12 1)) + z50 ((slice pp1 10 1)) + z50 ((slice pp2 8 1)) + z50 ((slice pp3 6 1)) + z50 ((slice pp4 4 1)) + z50 ((slice pp5 2 1)) + z50 ((slice pp6 0 1)) + z50 ((slice cr6 0 1)) + z50 (BitVec.ofNat 1 0))) + (8192 : BitVec 50) * (z50 ((slice pp0 13 1)) + z50 ((slice pp1 11 1)) + z50 ((slice pp2 9 1)) + z50 ((slice pp3 7 1)) + z50 ((slice pp4 5 1)) + z50 ((slice pp5 3 1)) + z50 ((slice pp6 1 1)) + z50 ((slice cr6 1 1)))) + (16384 : BitVec 50) * (z50 ((slice pp0 14 1)) + z50 ((slice pp1 12 1)) + z50 ((slice pp2 10 1)) + z50 ((slice pp3 8 1)) + z50 ((slice pp4 6 1)) + z50 ((slice pp5 4 1)) + z50 ((slice pp6 2 1)) + z50 ((slice pp7 0 1)) + z50 ((slice cr7 0 1)))) + (32768 : BitVec 50) * (z50 ((slice pp0 15 1)) + z50 ((slice pp1 13 1)) + z50 ((slice pp2 11 1)) + z50 ((slice pp3 9 1)) + z50 ((slice pp4 7 1)) + z50 ((slice pp5 5 1)) + z50 ((slice pp6 3 1)) + z50 ((slice pp7 1 1)) + z50 ((slice cr7 1 1)))) + (65536 : BitVec 50) * (z50 ((slice pp8 0 1)) + z50 ((slice cr8 0 1)) + z50 ((slice pp0 16 1)) + z50 ((slice pp1 14 1)) + z50 ((slice pp2 12 1)) + z50 ((slice pp3 10 1)) + z50 ((slice pp4 8 1)) + z50 ((slice pp5 6 1)) + z50 ((slice pp6 4 1)) + z50 ((slice pp7 2 1)))) + (131072 : BitVec 50) * (z50 ((slice pp8 1 1)) + z50 ((slice cr8 1 1)) + z50 ((slice pp0 17 1)) + z50 ((slice pp1 15 1)) + z50 ((slice pp2 13 1)) + z50 ((slice pp3 11 1)) + z50 ((slice pp4 9 1)) + z50 ((slice pp5 7 1)) + z50 ((slice pp6 5 1)) + z50 ((slice pp7 3 1)))) + (262144 : BitVec 50) * (z50 ((slice pp0 18 1)) + z50 ((slice pp1 16 1)) + z50 ((slice pp2 14 1)) + z50 ((slice pp3 12 1)) + z50 ((slice pp4 10 1)) + z50 ((slice pp5 8 1)) + z50 ((slice pp6 6 1)) + z50 ((slice pp7 4 1)) + z50 ((slice pp8 2 1)) + z50 ((slice pp9 0 1)) + z50 ((slice cr9 0 1)) + z50 (BitVec.ofNat 1 0))) + (524288 : BitVec 50) * (z50 ((slice pp0 19 1)) + z50 ((slice pp1 17 1)) + z50 ((slice pp2 15 1)) + z50 ((slice pp3 13 1)) + z50 ((slice pp4 11 1)) + z50 ((slice pp5 9 1)) + z50 ((slice pp6 7 1)) + z50 ((slice pp7 5 1)) + z50 ((slice pp8 3 1)) + z50 ((slice pp9 1 1)) + z50 ((slice cr9 1 1)))) + (1048576 : BitVec 50) * (z50 ((slice pp0 20 1)) + z50 ((slice pp1 18 1)) + z50 ((slice pp2 16 1)) + z50 ((slice pp3 14 1)) + z50 ((slice pp4 12 1)) + z50 ((slice pp5 10 1)) + z50 ((slice pp6 8 1)) + z50 ((slice pp7 6 1)) + z50 ((slice pp8 4 1)) + z50 ((slice pp9 2 1)) + z50 ((slice pp10 0 1)) + z50 ((slice cr10 0 1)) + z50 (BitVec.ofNat 1 0))) + (2097152 : BitVec 50) * (z50 ((slice pp0 21 1)) + z50 ((slice pp1 19 1)) + z50 ((slice pp2 17 1)) + z50 ((slice pp3 15 1)) + z50 ((slice pp4 13 1)) + z50 ((slice pp5 11 1)) + z50 ((slice pp6 9 1)) + z50 ((slice pp7 7 1)) + z50 ((slice pp8 5 1)) + z50 ((slice pp9 3 1)) + z50 ((slice pp10 1 1)) + z50 ((slice cr10 1 1)))) + (4194304 : BitVec 50) * (z50 ((slice pp0 22 1)) + z50 ((slice pp1 20 1)) + z50 ((slice pp2 18 1)) + z50 ((slice pp3 16 1)) + z50 ((slice pp4 14 1)) + z50 ((slice pp5 12 1)) + z50 ((slice pp6 10 1)) + z50 ((slice pp7 8 1)) + z50 ((slice pp8 6 1)) + z50 ((slice pp9 4 1)) + z50 ((slice pp10 2 1)) + z50 ((slice pp11 0 1)) + z50 ((slice cr11 0 1)))) + (8388608 : BitVec 50) * (z50 ((slice pp0 23 1)) + z50 ((slice pp1 21 1)) + z50 ((slice pp2 19 1)) + z50 ((slice pp3 17 1)) + z50 ((slice pp4 15 1)) + z50 ((slice pp5 13 1)) + z50 ((slice pp6 11 1)) + z50 ((slice pp7 9 1)) + z50 ((slice pp8 7 1)) + z50 ((slice pp9 5 1)) + z50 ((slice pp10 3 1)) + z50 ((slice pp11 1 1)) + z50 ((slice cr11 1 1)))) + (16777216 : BitVec 50) * (z50 ((slice pp0 24 1)) + z50 ((slice pp1 22 1)) + z50 ((slice pp2 20 1)) + z50 ((slice pp3 18 1)) + z50 ((slice pp4 16 1)) + z50 ((slice pp5 14 1)) + z50 ((slice pp6 12 1)) + z50 ((slice pp7 10 1)) + z50 ((slice pp8 8 1)) + z50 ((slice pp9 6 1)) + z50 ((slice pp10 4 1)) + z50 ((slice pp11 2 1)) + z50 ((slice pp12 0 1)))) + (33554432 : BitVec 50) * (z50 ((slice pp0 25 1)) + z50 ((slice pp1 23 1)) + z50 ((slice pp2 21 1)) + z50 ((slice pp3 19 1)) + z50 ((slice pp4 17 1)) + z50 ((slice pp5 15 1)) + z50 ((slice pp6 13 1)) + z50 ((slice pp7 11 1)) + z50 ((slice pp8 9 1)) + z50 ((slice pp9 7 1)) + z50 ((slice pp10 5 1)) + z50 ((slice pp11 3 1)) + z50 ((slice pp12 1 1)))) + (67108864 : BitVec 50) * (z50 ((slice pp0 25 1)) + z50 ((slice pp1 24 1)) + z50 ((slice pp2 22 1)) + z50 ((slice pp3 20 1)) + z50 ((slice pp4 18 1)) + z50 ((slice pp5 16 1)) + z50 ((slice pp6 14 1)) + z50 ((slice pp7 12 1)) + z50 ((slice pp8 10 1)) + z50 ((slice pp9 8 1)) + z50 ((slice pp10 6 1)) + z50 ((slice pp11 4 1)) + z50 ((slice pp12 2 1)))) + (134217728 : BitVec 50) * (z50 ((slice pp0 25 1)) + z50 ((slice pp1 25 1)) + z50 ((slice pp2 23 1)) + z50 ((slice pp3 21 1)) + z50 ((slice pp4 19 1)) + z50 ((slice pp5 17 1)) + z50 ((slice pp6 15 1)) + z50 ((slice pp7 13 1)) + z50 ((slice pp8 11 1)) + z50 ((slice pp9 9 1)) + z50 ((slice pp10 7 1)) + z50 ((slice pp11 5 1)) + z50 ((slice pp12 3 1)))) + (268435456 : BitVec 50) * (z50 (nt0) + z50 (nt1) + z50 ((slice pp2 24 1)) + z50 ((slice pp3 22 1)) + z50 ((slice pp4 20 1)) + z50 ((slice pp5 18 1)) + z50 ((slice pp6 16 1)) + z50 ((slice pp7 14 1)) + z50 ((slice pp8 12 1)) + z50 ((slice pp9 10 1)) + z50 ((slice pp10 8 1)) + z50 ((slice pp11 6 1)) + z50 ((slice pp12 4 1)))) + (536870912 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp2 25 1)) + z50 ((slice pp3 23 1)) + z50 ((slice pp4 21 1)) + z50 ((slice pp5 19 1)) + z50 ((slice pp6 17 1)) + z50 ((slice pp7 15 1)) + z50 ((slice pp8 13 1)) + z50 ((slice pp9 11 1)) + z50 ((slice pp10 9 1)) + z50 ((slice pp11 7 1)) + z50 ((slice pp12 5 1)))) + (1073741824 : BitVec 50) * (z50 (nt2) + z50 ((slice pp3 24 1)) + z50 ((slice pp4 22 1)) + z50 ((slice pp5 20 1)) + z50 ((slice pp6 18 1)) + z50 ((slice pp7 16 1)) + z50 ((slice pp8 14 1)) + z50 ((slice pp9 12 1)) + z50 ((slice pp10 10 1)) + z50 ((slice pp11 8 1)) + z50 ((slice pp12 6 1)))) + (2147483648 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp3 25 1)) + z50 ((slice pp4 23 1)) + z50 ((slice pp5 21 1)) + z50 ((slice pp6 19 1)) + z50 ((slice pp7 17 1)) + z50 ((slice pp8 15 1)) + z50 ((slice pp9 13 1)) + z50 ((slice pp10 11 1)) + z50 ((slice pp11 9 1)) + z50 ((slice pp12 7 1)))) + (4294967296 : BitVec 50) * (z50 ((slice pp11 10 1)) + z50 ((slice pp12 8 1)) + z50 (nt3) + z50 ((slice pp4 24 1)) + z50 ((slice pp5 22 1)) + z50 ((slice pp6 20 1)) + z50 ((slice pp7 18 1)) + z50 ((slice pp8 16 1)) + z50 ((slice pp9 14 1)) + z50 ((slice pp10 12 1)))) + (8589934592 : BitVec 50) * (z50 ((slice pp11 11 1)) + z50 ((slice pp12 9 1)) + z50 (BitVec.ofNat 1 1) + z50 ((slice pp4 25 1)) + z50 ((slice pp5 23 1)) + z50 ((slice pp6 21 1)) + z50 ((slice pp7 19 1)) + z50 ((slice pp8 17 1)) + z50 ((slice pp9 15 1)) + z50 ((slice pp10 13 1)))) + (17179869184 : BitVec 50) * (z50 (nt4) + z50 ((slice pp5 24 1)) + z50 ((slice pp6 22 1)) + z50 ((slice pp7 20 1)) + z50 ((slice pp8 18 1)) + z50 ((slice pp9 16 1)) + z50 ((slice pp10 14 1)) + z50 ((slice pp11 12 1)) + z50 ((slice pp12 10 1)))) + (34359738368 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp5 25 1)) + z50 ((slice pp6 23 1)) + z50 ((slice pp7 21 1)) + z50 ((slice pp8 19 1)) + z50 ((slice pp9 17 1)) + z50 ((slice pp10 15 1)) + z50 ((slice pp11 13 1)) + z50 ((slice pp12 11 1)))) + (68719476736 : BitVec 50) * (z50 (nt5) + z50 ((slice pp6 24 1)) + z50 ((slice pp7 22 1)) + z50 ((slice pp8 20 1)) + z50 ((slice pp9 18 1)) + z50 ((slice pp10 16 1)) + z50 ((slice pp11 14 1)) + z50 ((slice pp12 12 1)))) + (137438953472 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp6 25 1)) + z50 ((slice pp7 23 1)) + z50 ((slice pp8 21 1)) + z50 ((slice pp9 19 1)) + z50 ((slice pp10 17 1)) + z50 ((slice pp11 15 1)) + z50 ((slice pp12 13 1)))) + (274877906944 : BitVec 50) * (z50 (nt6) + z50 ((slice pp7 24 1)) + z50 ((slice pp8 22 1)) + z50 ((slice pp9 20 1)) + z50 ((slice pp10 18 1)) + z50 ((slice pp11 16 1)) + z50 ((slice pp12 14 1)))) + (549755813888 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp7 25 1)) + z50 ((slice pp8 23 1)) + z50 ((slice pp9 21 1)) + z50 ((slice pp10 19 1)) + z50 ((slice pp11 17 1)) + z50 ((slice pp12 15 1)))) + (1099511627776 : BitVec 50) * (z50 (nt7) + z50 ((slice pp8 24 1)) + z50 ((slice pp9 22 1)) + z50 ((slice pp10 20 1)) + z50 ((slice pp11 18 1)) + z50 ((slice pp12 16 1)))) + (2199023255552 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp8 25 1)) + z50 ((slice pp9 23 1)) + z50 ((slice pp10 21 1)) + z50 ((slice pp11 19 1)) + z50 ((slice pp12 17 1)))) + (4398046511104 : BitVec 50) * (z50 (nt8) + z50 ((slice pp9 24 1)) + z50 ((slice pp10 22 1)) + z50 ((slice pp11 20 1)) + z50 ((slice pp12 18 1)))) + (8796093022208 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp9 25 1)) + z50 ((slice pp10 23 1)) + z50 ((slice pp11 21 1)) + z50 ((slice pp12 19 1)))) + (17592186044416 : BitVec 50) * (z50 (nt9) + z50 ((slice pp10 24 1)) + z50 ((slice pp11 22 1)) + z50 ((slice pp12 20 1)))) + (35184372088832 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp10 25 1)) + z50 ((slice pp11 23 1)) + z50 ((slice pp12 21 1)))) + (70368744177664 : BitVec 50) * (z50 (nt10) + z50 ((slice pp11 24 1)) + z50 ((slice pp12 22 1)))) + (140737488355328 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp11 25 1)) + z50 ((slice pp12 23 1)))) + (281474976710656 : BitVec 50) * (z50 (nt11) + z50 ((slice pp12 24 1)))) + (562949953421312 : BitVec 50) * (z50 (BitVec.ofNat 1 1) + z50 ((slice pp12 25 1)))) = (BitVec.zeroExtend 50 pp0 + (67108864 : BitVec 50) * z50 (slice pp0 25 1) + (134217728 : BitVec 50) * z50 (slice pp0 25 1) + (268435456 : BitVec 50) * z50 nt0 + BitVec.zeroExtend 50 cr0) + (4 : BitVec 50) * (BitVec.zeroExtend 50 pp1 + (67108864 : BitVec 50) * z50 nt1 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr1) + (16 : BitVec 50) * (BitVec.zeroExtend 50 pp2 + (67108864 : BitVec 50) * z50 nt2 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr2) + (64 : BitVec 50) * (BitVec.zeroExtend 50 pp3 + (67108864 : BitVec 50) * z50 nt3 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr3) + (256 : BitVec 50) * (BitVec.zeroExtend 50 pp4 + (67108864 : BitVec 50) * z50 nt4 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr4) + (1024 : BitVec 50) * (BitVec.zeroExtend 50 pp5 + (67108864 : BitVec 50) * z50 nt5 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr5) + (4096 : BitVec 50) * (BitVec.zeroExtend 50 pp6 + (67108864 : BitVec 50) * z50 nt6 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr6) + (16384 : BitVec 50) * (BitVec.zeroExtend 50 pp7 + (67108864 : BitVec 50) * z50 nt7 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr7) + (65536 : BitVec 50) * (BitVec.zeroExtend 50 pp8 + (67108864 : BitVec 50) * z50 nt8 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr8) + (262144 : BitVec 50) * (BitVec.zeroExtend 50 pp9 + (67108864 : BitVec 50) * z50 nt9 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr9) + (1048576 : BitVec 50) * (BitVec.zeroExtend 50 pp10 + (67108864 : BitVec 50) * z50 nt10 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr10) + (4194304 : BitVec 50) * (BitVec.zeroExtend 50 pp11 + (67108864 : BitVec 50) * z50 nt11 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr11) + (16777216 : BitVec 50) * BitVec.zeroExtend 50 pp12 := by
  have h_bt0 : (BitVec.zeroExtend 50 pp0 + (67108864 : BitVec 50) * z50 (slice pp0 25 1) + (134217728 : BitVec 50) * z50 (slice pp0 25 1) + (268435456 : BitVec 50) * z50 nt0 + BitVec.zeroExtend 50 cr0) =
    (1 : BitVec 50) * z50 (slice pp0 0 1) + (2 : BitVec 50) * z50 (slice pp0 1 1) + (4 : BitVec 50) * z50 (slice pp0 2 1) + (8 : BitVec 50) * z50 (slice pp0 3 1) + (16 : BitVec 50) * z50 (slice pp0 4 1) + (32 : BitVec 50) * z50 (slice pp0 5 1) + (64 : BitVec 50) * z50 (slice pp0 6 1) + (128 : BitVec 50) * z50 (slice pp0 7 1) + (256 : BitVec 50) * z50 (slice pp0 8 1) + (512 : BitVec 50) * z50 (slice pp0 9 1) + (1024 : BitVec 50) * z50 (slice pp0 10 1) + (2048 : BitVec 50) * z50 (slice pp0 11 1) + (4096 : BitVec 50) * z50 (slice pp0 12 1) + (8192 : BitVec 50) * z50 (slice pp0 13 1) + (16384 : BitVec 50) * z50 (slice pp0 14 1) + (32768 : BitVec 50) * z50 (slice pp0 15 1) + (65536 : BitVec 50) * z50 (slice pp0 16 1) + (131072 : BitVec 50) * z50 (slice pp0 17 1) + (262144 : BitVec 50) * z50 (slice pp0 18 1) + (524288 : BitVec 50) * z50 (slice pp0 19 1) + (1048576 : BitVec 50) * z50 (slice pp0 20 1) + (2097152 : BitVec 50) * z50 (slice pp0 21 1) + (4194304 : BitVec 50) * z50 (slice pp0 22 1) + (8388608 : BitVec 50) * z50 (slice pp0 23 1) + (16777216 : BitVec 50) * z50 (slice pp0 24 1) + (33554432 : BitVec 50) * z50 (slice pp0 25 1) + (67108864 : BitVec 50) * z50 (slice pp0 25 1) + (134217728 : BitVec 50) * z50 (slice pp0 25 1) + (268435456 : BitVec 50) * z50 nt0 + (1 : BitVec 50) * z50 (slice cr0 0 1) + (2 : BitVec 50) * z50 (slice cr0 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt1 : (4 : BitVec 50) * (BitVec.zeroExtend 50 pp1 + (67108864 : BitVec 50) * z50 nt1 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr1) =
    (4 : BitVec 50) * z50 (slice pp1 0 1) + (8 : BitVec 50) * z50 (slice pp1 1 1) + (16 : BitVec 50) * z50 (slice pp1 2 1) + (32 : BitVec 50) * z50 (slice pp1 3 1) + (64 : BitVec 50) * z50 (slice pp1 4 1) + (128 : BitVec 50) * z50 (slice pp1 5 1) + (256 : BitVec 50) * z50 (slice pp1 6 1) + (512 : BitVec 50) * z50 (slice pp1 7 1) + (1024 : BitVec 50) * z50 (slice pp1 8 1) + (2048 : BitVec 50) * z50 (slice pp1 9 1) + (4096 : BitVec 50) * z50 (slice pp1 10 1) + (8192 : BitVec 50) * z50 (slice pp1 11 1) + (16384 : BitVec 50) * z50 (slice pp1 12 1) + (32768 : BitVec 50) * z50 (slice pp1 13 1) + (65536 : BitVec 50) * z50 (slice pp1 14 1) + (131072 : BitVec 50) * z50 (slice pp1 15 1) + (262144 : BitVec 50) * z50 (slice pp1 16 1) + (524288 : BitVec 50) * z50 (slice pp1 17 1) + (1048576 : BitVec 50) * z50 (slice pp1 18 1) + (2097152 : BitVec 50) * z50 (slice pp1 19 1) + (4194304 : BitVec 50) * z50 (slice pp1 20 1) + (8388608 : BitVec 50) * z50 (slice pp1 21 1) + (16777216 : BitVec 50) * z50 (slice pp1 22 1) + (33554432 : BitVec 50) * z50 (slice pp1 23 1) + (67108864 : BitVec 50) * z50 (slice pp1 24 1) + (134217728 : BitVec 50) * z50 (slice pp1 25 1) + (268435456 : BitVec 50) * z50 nt1 + (536870912 : BitVec 50) + (4 : BitVec 50) * z50 (slice cr1 0 1) + (8 : BitVec 50) * z50 (slice cr1 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt2 : (16 : BitVec 50) * (BitVec.zeroExtend 50 pp2 + (67108864 : BitVec 50) * z50 nt2 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr2) =
    (16 : BitVec 50) * z50 (slice pp2 0 1) + (32 : BitVec 50) * z50 (slice pp2 1 1) + (64 : BitVec 50) * z50 (slice pp2 2 1) + (128 : BitVec 50) * z50 (slice pp2 3 1) + (256 : BitVec 50) * z50 (slice pp2 4 1) + (512 : BitVec 50) * z50 (slice pp2 5 1) + (1024 : BitVec 50) * z50 (slice pp2 6 1) + (2048 : BitVec 50) * z50 (slice pp2 7 1) + (4096 : BitVec 50) * z50 (slice pp2 8 1) + (8192 : BitVec 50) * z50 (slice pp2 9 1) + (16384 : BitVec 50) * z50 (slice pp2 10 1) + (32768 : BitVec 50) * z50 (slice pp2 11 1) + (65536 : BitVec 50) * z50 (slice pp2 12 1) + (131072 : BitVec 50) * z50 (slice pp2 13 1) + (262144 : BitVec 50) * z50 (slice pp2 14 1) + (524288 : BitVec 50) * z50 (slice pp2 15 1) + (1048576 : BitVec 50) * z50 (slice pp2 16 1) + (2097152 : BitVec 50) * z50 (slice pp2 17 1) + (4194304 : BitVec 50) * z50 (slice pp2 18 1) + (8388608 : BitVec 50) * z50 (slice pp2 19 1) + (16777216 : BitVec 50) * z50 (slice pp2 20 1) + (33554432 : BitVec 50) * z50 (slice pp2 21 1) + (67108864 : BitVec 50) * z50 (slice pp2 22 1) + (134217728 : BitVec 50) * z50 (slice pp2 23 1) + (268435456 : BitVec 50) * z50 (slice pp2 24 1) + (536870912 : BitVec 50) * z50 (slice pp2 25 1) + (1073741824 : BitVec 50) * z50 nt2 + (2147483648 : BitVec 50) + (16 : BitVec 50) * z50 (slice cr2 0 1) + (32 : BitVec 50) * z50 (slice cr2 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt3 : (64 : BitVec 50) * (BitVec.zeroExtend 50 pp3 + (67108864 : BitVec 50) * z50 nt3 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr3) =
    (64 : BitVec 50) * z50 (slice pp3 0 1) + (128 : BitVec 50) * z50 (slice pp3 1 1) + (256 : BitVec 50) * z50 (slice pp3 2 1) + (512 : BitVec 50) * z50 (slice pp3 3 1) + (1024 : BitVec 50) * z50 (slice pp3 4 1) + (2048 : BitVec 50) * z50 (slice pp3 5 1) + (4096 : BitVec 50) * z50 (slice pp3 6 1) + (8192 : BitVec 50) * z50 (slice pp3 7 1) + (16384 : BitVec 50) * z50 (slice pp3 8 1) + (32768 : BitVec 50) * z50 (slice pp3 9 1) + (65536 : BitVec 50) * z50 (slice pp3 10 1) + (131072 : BitVec 50) * z50 (slice pp3 11 1) + (262144 : BitVec 50) * z50 (slice pp3 12 1) + (524288 : BitVec 50) * z50 (slice pp3 13 1) + (1048576 : BitVec 50) * z50 (slice pp3 14 1) + (2097152 : BitVec 50) * z50 (slice pp3 15 1) + (4194304 : BitVec 50) * z50 (slice pp3 16 1) + (8388608 : BitVec 50) * z50 (slice pp3 17 1) + (16777216 : BitVec 50) * z50 (slice pp3 18 1) + (33554432 : BitVec 50) * z50 (slice pp3 19 1) + (67108864 : BitVec 50) * z50 (slice pp3 20 1) + (134217728 : BitVec 50) * z50 (slice pp3 21 1) + (268435456 : BitVec 50) * z50 (slice pp3 22 1) + (536870912 : BitVec 50) * z50 (slice pp3 23 1) + (1073741824 : BitVec 50) * z50 (slice pp3 24 1) + (2147483648 : BitVec 50) * z50 (slice pp3 25 1) + (4294967296 : BitVec 50) * z50 nt3 + (8589934592 : BitVec 50) + (64 : BitVec 50) * z50 (slice cr3 0 1) + (128 : BitVec 50) * z50 (slice cr3 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt4 : (256 : BitVec 50) * (BitVec.zeroExtend 50 pp4 + (67108864 : BitVec 50) * z50 nt4 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr4) =
    (256 : BitVec 50) * z50 (slice pp4 0 1) + (512 : BitVec 50) * z50 (slice pp4 1 1) + (1024 : BitVec 50) * z50 (slice pp4 2 1) + (2048 : BitVec 50) * z50 (slice pp4 3 1) + (4096 : BitVec 50) * z50 (slice pp4 4 1) + (8192 : BitVec 50) * z50 (slice pp4 5 1) + (16384 : BitVec 50) * z50 (slice pp4 6 1) + (32768 : BitVec 50) * z50 (slice pp4 7 1) + (65536 : BitVec 50) * z50 (slice pp4 8 1) + (131072 : BitVec 50) * z50 (slice pp4 9 1) + (262144 : BitVec 50) * z50 (slice pp4 10 1) + (524288 : BitVec 50) * z50 (slice pp4 11 1) + (1048576 : BitVec 50) * z50 (slice pp4 12 1) + (2097152 : BitVec 50) * z50 (slice pp4 13 1) + (4194304 : BitVec 50) * z50 (slice pp4 14 1) + (8388608 : BitVec 50) * z50 (slice pp4 15 1) + (16777216 : BitVec 50) * z50 (slice pp4 16 1) + (33554432 : BitVec 50) * z50 (slice pp4 17 1) + (67108864 : BitVec 50) * z50 (slice pp4 18 1) + (134217728 : BitVec 50) * z50 (slice pp4 19 1) + (268435456 : BitVec 50) * z50 (slice pp4 20 1) + (536870912 : BitVec 50) * z50 (slice pp4 21 1) + (1073741824 : BitVec 50) * z50 (slice pp4 22 1) + (2147483648 : BitVec 50) * z50 (slice pp4 23 1) + (4294967296 : BitVec 50) * z50 (slice pp4 24 1) + (8589934592 : BitVec 50) * z50 (slice pp4 25 1) + (17179869184 : BitVec 50) * z50 nt4 + (34359738368 : BitVec 50) + (256 : BitVec 50) * z50 (slice cr4 0 1) + (512 : BitVec 50) * z50 (slice cr4 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt5 : (1024 : BitVec 50) * (BitVec.zeroExtend 50 pp5 + (67108864 : BitVec 50) * z50 nt5 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr5) =
    (1024 : BitVec 50) * z50 (slice pp5 0 1) + (2048 : BitVec 50) * z50 (slice pp5 1 1) + (4096 : BitVec 50) * z50 (slice pp5 2 1) + (8192 : BitVec 50) * z50 (slice pp5 3 1) + (16384 : BitVec 50) * z50 (slice pp5 4 1) + (32768 : BitVec 50) * z50 (slice pp5 5 1) + (65536 : BitVec 50) * z50 (slice pp5 6 1) + (131072 : BitVec 50) * z50 (slice pp5 7 1) + (262144 : BitVec 50) * z50 (slice pp5 8 1) + (524288 : BitVec 50) * z50 (slice pp5 9 1) + (1048576 : BitVec 50) * z50 (slice pp5 10 1) + (2097152 : BitVec 50) * z50 (slice pp5 11 1) + (4194304 : BitVec 50) * z50 (slice pp5 12 1) + (8388608 : BitVec 50) * z50 (slice pp5 13 1) + (16777216 : BitVec 50) * z50 (slice pp5 14 1) + (33554432 : BitVec 50) * z50 (slice pp5 15 1) + (67108864 : BitVec 50) * z50 (slice pp5 16 1) + (134217728 : BitVec 50) * z50 (slice pp5 17 1) + (268435456 : BitVec 50) * z50 (slice pp5 18 1) + (536870912 : BitVec 50) * z50 (slice pp5 19 1) + (1073741824 : BitVec 50) * z50 (slice pp5 20 1) + (2147483648 : BitVec 50) * z50 (slice pp5 21 1) + (4294967296 : BitVec 50) * z50 (slice pp5 22 1) + (8589934592 : BitVec 50) * z50 (slice pp5 23 1) + (17179869184 : BitVec 50) * z50 (slice pp5 24 1) + (34359738368 : BitVec 50) * z50 (slice pp5 25 1) + (68719476736 : BitVec 50) * z50 nt5 + (137438953472 : BitVec 50) + (1024 : BitVec 50) * z50 (slice cr5 0 1) + (2048 : BitVec 50) * z50 (slice cr5 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt6 : (4096 : BitVec 50) * (BitVec.zeroExtend 50 pp6 + (67108864 : BitVec 50) * z50 nt6 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr6) =
    (4096 : BitVec 50) * z50 (slice pp6 0 1) + (8192 : BitVec 50) * z50 (slice pp6 1 1) + (16384 : BitVec 50) * z50 (slice pp6 2 1) + (32768 : BitVec 50) * z50 (slice pp6 3 1) + (65536 : BitVec 50) * z50 (slice pp6 4 1) + (131072 : BitVec 50) * z50 (slice pp6 5 1) + (262144 : BitVec 50) * z50 (slice pp6 6 1) + (524288 : BitVec 50) * z50 (slice pp6 7 1) + (1048576 : BitVec 50) * z50 (slice pp6 8 1) + (2097152 : BitVec 50) * z50 (slice pp6 9 1) + (4194304 : BitVec 50) * z50 (slice pp6 10 1) + (8388608 : BitVec 50) * z50 (slice pp6 11 1) + (16777216 : BitVec 50) * z50 (slice pp6 12 1) + (33554432 : BitVec 50) * z50 (slice pp6 13 1) + (67108864 : BitVec 50) * z50 (slice pp6 14 1) + (134217728 : BitVec 50) * z50 (slice pp6 15 1) + (268435456 : BitVec 50) * z50 (slice pp6 16 1) + (536870912 : BitVec 50) * z50 (slice pp6 17 1) + (1073741824 : BitVec 50) * z50 (slice pp6 18 1) + (2147483648 : BitVec 50) * z50 (slice pp6 19 1) + (4294967296 : BitVec 50) * z50 (slice pp6 20 1) + (8589934592 : BitVec 50) * z50 (slice pp6 21 1) + (17179869184 : BitVec 50) * z50 (slice pp6 22 1) + (34359738368 : BitVec 50) * z50 (slice pp6 23 1) + (68719476736 : BitVec 50) * z50 (slice pp6 24 1) + (137438953472 : BitVec 50) * z50 (slice pp6 25 1) + (274877906944 : BitVec 50) * z50 nt6 + (549755813888 : BitVec 50) + (4096 : BitVec 50) * z50 (slice cr6 0 1) + (8192 : BitVec 50) * z50 (slice cr6 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt7 : (16384 : BitVec 50) * (BitVec.zeroExtend 50 pp7 + (67108864 : BitVec 50) * z50 nt7 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr7) =
    (16384 : BitVec 50) * z50 (slice pp7 0 1) + (32768 : BitVec 50) * z50 (slice pp7 1 1) + (65536 : BitVec 50) * z50 (slice pp7 2 1) + (131072 : BitVec 50) * z50 (slice pp7 3 1) + (262144 : BitVec 50) * z50 (slice pp7 4 1) + (524288 : BitVec 50) * z50 (slice pp7 5 1) + (1048576 : BitVec 50) * z50 (slice pp7 6 1) + (2097152 : BitVec 50) * z50 (slice pp7 7 1) + (4194304 : BitVec 50) * z50 (slice pp7 8 1) + (8388608 : BitVec 50) * z50 (slice pp7 9 1) + (16777216 : BitVec 50) * z50 (slice pp7 10 1) + (33554432 : BitVec 50) * z50 (slice pp7 11 1) + (67108864 : BitVec 50) * z50 (slice pp7 12 1) + (134217728 : BitVec 50) * z50 (slice pp7 13 1) + (268435456 : BitVec 50) * z50 (slice pp7 14 1) + (536870912 : BitVec 50) * z50 (slice pp7 15 1) + (1073741824 : BitVec 50) * z50 (slice pp7 16 1) + (2147483648 : BitVec 50) * z50 (slice pp7 17 1) + (4294967296 : BitVec 50) * z50 (slice pp7 18 1) + (8589934592 : BitVec 50) * z50 (slice pp7 19 1) + (17179869184 : BitVec 50) * z50 (slice pp7 20 1) + (34359738368 : BitVec 50) * z50 (slice pp7 21 1) + (68719476736 : BitVec 50) * z50 (slice pp7 22 1) + (137438953472 : BitVec 50) * z50 (slice pp7 23 1) + (274877906944 : BitVec 50) * z50 (slice pp7 24 1) + (549755813888 : BitVec 50) * z50 (slice pp7 25 1) + (1099511627776 : BitVec 50) * z50 nt7 + (2199023255552 : BitVec 50) + (16384 : BitVec 50) * z50 (slice cr7 0 1) + (32768 : BitVec 50) * z50 (slice cr7 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt8 : (65536 : BitVec 50) * (BitVec.zeroExtend 50 pp8 + (67108864 : BitVec 50) * z50 nt8 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr8) =
    (65536 : BitVec 50) * z50 (slice pp8 0 1) + (131072 : BitVec 50) * z50 (slice pp8 1 1) + (262144 : BitVec 50) * z50 (slice pp8 2 1) + (524288 : BitVec 50) * z50 (slice pp8 3 1) + (1048576 : BitVec 50) * z50 (slice pp8 4 1) + (2097152 : BitVec 50) * z50 (slice pp8 5 1) + (4194304 : BitVec 50) * z50 (slice pp8 6 1) + (8388608 : BitVec 50) * z50 (slice pp8 7 1) + (16777216 : BitVec 50) * z50 (slice pp8 8 1) + (33554432 : BitVec 50) * z50 (slice pp8 9 1) + (67108864 : BitVec 50) * z50 (slice pp8 10 1) + (134217728 : BitVec 50) * z50 (slice pp8 11 1) + (268435456 : BitVec 50) * z50 (slice pp8 12 1) + (536870912 : BitVec 50) * z50 (slice pp8 13 1) + (1073741824 : BitVec 50) * z50 (slice pp8 14 1) + (2147483648 : BitVec 50) * z50 (slice pp8 15 1) + (4294967296 : BitVec 50) * z50 (slice pp8 16 1) + (8589934592 : BitVec 50) * z50 (slice pp8 17 1) + (17179869184 : BitVec 50) * z50 (slice pp8 18 1) + (34359738368 : BitVec 50) * z50 (slice pp8 19 1) + (68719476736 : BitVec 50) * z50 (slice pp8 20 1) + (137438953472 : BitVec 50) * z50 (slice pp8 21 1) + (274877906944 : BitVec 50) * z50 (slice pp8 22 1) + (549755813888 : BitVec 50) * z50 (slice pp8 23 1) + (1099511627776 : BitVec 50) * z50 (slice pp8 24 1) + (2199023255552 : BitVec 50) * z50 (slice pp8 25 1) + (4398046511104 : BitVec 50) * z50 nt8 + (8796093022208 : BitVec 50) + (65536 : BitVec 50) * z50 (slice cr8 0 1) + (131072 : BitVec 50) * z50 (slice cr8 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt9 : (262144 : BitVec 50) * (BitVec.zeroExtend 50 pp9 + (67108864 : BitVec 50) * z50 nt9 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr9) =
    (262144 : BitVec 50) * z50 (slice pp9 0 1) + (524288 : BitVec 50) * z50 (slice pp9 1 1) + (1048576 : BitVec 50) * z50 (slice pp9 2 1) + (2097152 : BitVec 50) * z50 (slice pp9 3 1) + (4194304 : BitVec 50) * z50 (slice pp9 4 1) + (8388608 : BitVec 50) * z50 (slice pp9 5 1) + (16777216 : BitVec 50) * z50 (slice pp9 6 1) + (33554432 : BitVec 50) * z50 (slice pp9 7 1) + (67108864 : BitVec 50) * z50 (slice pp9 8 1) + (134217728 : BitVec 50) * z50 (slice pp9 9 1) + (268435456 : BitVec 50) * z50 (slice pp9 10 1) + (536870912 : BitVec 50) * z50 (slice pp9 11 1) + (1073741824 : BitVec 50) * z50 (slice pp9 12 1) + (2147483648 : BitVec 50) * z50 (slice pp9 13 1) + (4294967296 : BitVec 50) * z50 (slice pp9 14 1) + (8589934592 : BitVec 50) * z50 (slice pp9 15 1) + (17179869184 : BitVec 50) * z50 (slice pp9 16 1) + (34359738368 : BitVec 50) * z50 (slice pp9 17 1) + (68719476736 : BitVec 50) * z50 (slice pp9 18 1) + (137438953472 : BitVec 50) * z50 (slice pp9 19 1) + (274877906944 : BitVec 50) * z50 (slice pp9 20 1) + (549755813888 : BitVec 50) * z50 (slice pp9 21 1) + (1099511627776 : BitVec 50) * z50 (slice pp9 22 1) + (2199023255552 : BitVec 50) * z50 (slice pp9 23 1) + (4398046511104 : BitVec 50) * z50 (slice pp9 24 1) + (8796093022208 : BitVec 50) * z50 (slice pp9 25 1) + (17592186044416 : BitVec 50) * z50 nt9 + (35184372088832 : BitVec 50) + (262144 : BitVec 50) * z50 (slice cr9 0 1) + (524288 : BitVec 50) * z50 (slice cr9 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt10 : (1048576 : BitVec 50) * (BitVec.zeroExtend 50 pp10 + (67108864 : BitVec 50) * z50 nt10 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr10) =
    (1048576 : BitVec 50) * z50 (slice pp10 0 1) + (2097152 : BitVec 50) * z50 (slice pp10 1 1) + (4194304 : BitVec 50) * z50 (slice pp10 2 1) + (8388608 : BitVec 50) * z50 (slice pp10 3 1) + (16777216 : BitVec 50) * z50 (slice pp10 4 1) + (33554432 : BitVec 50) * z50 (slice pp10 5 1) + (67108864 : BitVec 50) * z50 (slice pp10 6 1) + (134217728 : BitVec 50) * z50 (slice pp10 7 1) + (268435456 : BitVec 50) * z50 (slice pp10 8 1) + (536870912 : BitVec 50) * z50 (slice pp10 9 1) + (1073741824 : BitVec 50) * z50 (slice pp10 10 1) + (2147483648 : BitVec 50) * z50 (slice pp10 11 1) + (4294967296 : BitVec 50) * z50 (slice pp10 12 1) + (8589934592 : BitVec 50) * z50 (slice pp10 13 1) + (17179869184 : BitVec 50) * z50 (slice pp10 14 1) + (34359738368 : BitVec 50) * z50 (slice pp10 15 1) + (68719476736 : BitVec 50) * z50 (slice pp10 16 1) + (137438953472 : BitVec 50) * z50 (slice pp10 17 1) + (274877906944 : BitVec 50) * z50 (slice pp10 18 1) + (549755813888 : BitVec 50) * z50 (slice pp10 19 1) + (1099511627776 : BitVec 50) * z50 (slice pp10 20 1) + (2199023255552 : BitVec 50) * z50 (slice pp10 21 1) + (4398046511104 : BitVec 50) * z50 (slice pp10 22 1) + (8796093022208 : BitVec 50) * z50 (slice pp10 23 1) + (17592186044416 : BitVec 50) * z50 (slice pp10 24 1) + (35184372088832 : BitVec 50) * z50 (slice pp10 25 1) + (70368744177664 : BitVec 50) * z50 nt10 + (140737488355328 : BitVec 50) + (1048576 : BitVec 50) * z50 (slice cr10 0 1) + (2097152 : BitVec 50) * z50 (slice cr10 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt11 : (4194304 : BitVec 50) * (BitVec.zeroExtend 50 pp11 + (67108864 : BitVec 50) * z50 nt11 + (134217728 : BitVec 50) + BitVec.zeroExtend 50 cr11) =
    (4194304 : BitVec 50) * z50 (slice pp11 0 1) + (8388608 : BitVec 50) * z50 (slice pp11 1 1) + (16777216 : BitVec 50) * z50 (slice pp11 2 1) + (33554432 : BitVec 50) * z50 (slice pp11 3 1) + (67108864 : BitVec 50) * z50 (slice pp11 4 1) + (134217728 : BitVec 50) * z50 (slice pp11 5 1) + (268435456 : BitVec 50) * z50 (slice pp11 6 1) + (536870912 : BitVec 50) * z50 (slice pp11 7 1) + (1073741824 : BitVec 50) * z50 (slice pp11 8 1) + (2147483648 : BitVec 50) * z50 (slice pp11 9 1) + (4294967296 : BitVec 50) * z50 (slice pp11 10 1) + (8589934592 : BitVec 50) * z50 (slice pp11 11 1) + (17179869184 : BitVec 50) * z50 (slice pp11 12 1) + (34359738368 : BitVec 50) * z50 (slice pp11 13 1) + (68719476736 : BitVec 50) * z50 (slice pp11 14 1) + (137438953472 : BitVec 50) * z50 (slice pp11 15 1) + (274877906944 : BitVec 50) * z50 (slice pp11 16 1) + (549755813888 : BitVec 50) * z50 (slice pp11 17 1) + (1099511627776 : BitVec 50) * z50 (slice pp11 18 1) + (2199023255552 : BitVec 50) * z50 (slice pp11 19 1) + (4398046511104 : BitVec 50) * z50 (slice pp11 20 1) + (8796093022208 : BitVec 50) * z50 (slice pp11 21 1) + (17592186044416 : BitVec 50) * z50 (slice pp11 22 1) + (35184372088832 : BitVec 50) * z50 (slice pp11 23 1) + (70368744177664 : BitVec 50) * z50 (slice pp11 24 1) + (140737488355328 : BitVec 50) * z50 (slice pp11 25 1) + (281474976710656 : BitVec 50) * z50 nt11 + (562949953421312 : BitVec 50) + (4194304 : BitVec 50) * z50 (slice cr11 0 1) + (8388608 : BitVec 50) * z50 (slice cr11 1 1) := by
    rw [bv26_decomp, bv2_decomp]; ring
  have h_bt12 : (16777216 : BitVec 50) * BitVec.zeroExtend 50 pp12 =
    (16777216 : BitVec 50) * z50 (slice pp12 0 1) + (33554432 : BitVec 50) * z50 (slice pp12 1 1) + (67108864 : BitVec 50) * z50 (slice pp12 2 1) + (134217728 : BitVec 50) * z50 (slice pp12 3 1) + (268435456 : BitVec 50) * z50 (slice pp12 4 1) + (536870912 : BitVec 50) * z50 (slice pp12 5 1) + (1073741824 : BitVec 50) * z50 (slice pp12 6 1) + (2147483648 : BitVec 50) * z50 (slice pp12 7 1) + (4294967296 : BitVec 50) * z50 (slice pp12 8 1) + (8589934592 : BitVec 50) * z50 (slice pp12 9 1) + (17179869184 : BitVec 50) * z50 (slice pp12 10 1) + (34359738368 : BitVec 50) * z50 (slice pp12 11 1) + (68719476736 : BitVec 50) * z50 (slice pp12 12 1) + (137438953472 : BitVec 50) * z50 (slice pp12 13 1) + (274877906944 : BitVec 50) * z50 (slice pp12 14 1) + (549755813888 : BitVec 50) * z50 (slice pp12 15 1) + (1099511627776 : BitVec 50) * z50 (slice pp12 16 1) + (2199023255552 : BitVec 50) * z50 (slice pp12 17 1) + (4398046511104 : BitVec 50) * z50 (slice pp12 18 1) + (8796093022208 : BitVec 50) * z50 (slice pp12 19 1) + (17592186044416 : BitVec 50) * z50 (slice pp12 20 1) + (35184372088832 : BitVec 50) * z50 (slice pp12 21 1) + (70368744177664 : BitVec 50) * z50 (slice pp12 22 1) + (140737488355328 : BitVec 50) * z50 (slice pp12 23 1) + (281474976710656 : BitVec 50) * z50 (slice pp12 24 1) + (562949953421312 : BitVec 50) * z50 (slice pp12 25 1) := by
    rw [bv26_decomp]; ring
  rw [h_bt0, h_bt1, h_bt2, h_bt3, h_bt4, h_bt5, h_bt6, h_bt7, h_bt8, h_bt9, h_bt10, h_bt11, h_bt12]
  simp only [z50_zero, z50_one, mul_add, mul_one, one_mul, add_zero]
  ac_rfl

private theorem booth_combine (a b : BitVec 24) :
    let ia : BitVec 25 := 0#1 ++ a
    let ib : BitVec 25 := 0#1 ++ b
    let w0 := (BitVec.append (slice ia 0 2) (BitVec.ofNat 1 0) : BitVec 3)
    let w1 := slice ia 1 3
    let w2 := slice ia 3 3
    let w3 := slice ia 5 3
    let w4 := slice ia 7 3
    let w5 := slice ia 9 3
    let w6 := slice ia 11 3
    let w7 := slice ia 13 3
    let w8 := slice ia 15 3
    let w9 := slice ia 17 3
    let w10 := slice ia 19 3
    let w11 := slice ia 21 3
    let w12 := (BitVec.append (slice ia 24 1) (slice ia 23 2) : BitVec 3)
    (BitVec.zeroExtend 50 (boothPP w0 ib) + (67108864 : BitVec 50) * z50 (slice (boothPP w0 ib) 25 1) + (134217728 : BitVec 50) * z50 (slice (boothPP w0 ib) 25 1) + (268435456 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w0 ib) 25 1)) + BitVec.zeroExtend 50 (boothCorr w0)) +
    (4 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w1 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w1 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w1)) + (16 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w2 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w2 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w2)) + (64 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w3 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w3 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w3)) + (256 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w4 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w4 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w4)) + (1024 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w5 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w5 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w5)) + (4096 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w6 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w6 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w6)) + (16384 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w7 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w7 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w7)) + (65536 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w8 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w8 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w8)) + (262144 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w9 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w9 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w9)) + (1048576 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w10 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w10 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w10)) + (4194304 : BitVec 50) * (BitVec.zeroExtend 50 (boothPP w11 ib) + (67108864 : BitVec 50) * z50 (yosysNot false 1 (slice (boothPP w11 ib) 25 1)) + (134217728 : BitVec 50) + BitVec.zeroExtend 50 (boothCorr w11)) +
    (16777216 : BitVec 50) * BitVec.zeroExtend 50 (boothPP w12 ib) =
    BitVec.zeroExtend 50 a * BitVec.zeroExtend 50 b := by
  intro ia ib w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  rw [pp0_signext_trick, ppi_signext_trick, ppi_signext_trick, ppi_signext_trick, ppi_signext_trick,
      ppi_signext_trick, ppi_signext_trick, ppi_signext_trick, ppi_signext_trick, ppi_signext_trick,
      ppi_signext_trick, ppi_signext_trick]
  have hpp_0 := booth_pp_eq w0 ib
  have hpp_1 := booth_pp_eq w1 ib
  have hpp_2 := booth_pp_eq w2 ib
  have hpp_3 := booth_pp_eq w3 ib
  have hpp_4 := booth_pp_eq w4 ib
  have hpp_5 := booth_pp_eq w5 ib
  have hpp_6 := booth_pp_eq w6 ib
  have hpp_7 := booth_pp_eq w7 ib
  have hpp_8 := booth_pp_eq w8 ib
  have hpp_9 := booth_pp_eq w9 ib
  have hpp_10 := booth_pp_eq w10 ib
  have hpp_11 := booth_pp_eq w11 ib
  have hpp_12 : (16777216 : BitVec 50) * BitVec.zeroExtend 50 (boothPP w12 ib) =
      ((16777216 : BitVec 50) * boothDigit w12) * BitVec.signExtend 50 ib := by
    have h12 := booth_pp12_eq (slice a 23 1) ib
    have hw12 : w12 = (BitVec.append 0#1 (BitVec.append 0#1 (slice a 23 1) : BitVec 2) : BitVec 3) := by
      dsimp only [w12, ia]; simp only [slice]; bv_decide
    rw [hw12]; exact h12
  have hsum : boothDigit w0 + (4 : BitVec 50) * boothDigit w1 + (16 : BitVec 50) * boothDigit w2 +
      (64 : BitVec 50) * boothDigit w3 + (256 : BitVec 50) * boothDigit w4 +
      (1024 : BitVec 50) * boothDigit w5 + (4096 : BitVec 50) * boothDigit w6 +
      (16384 : BitVec 50) * boothDigit w7 + (65536 : BitVec 50) * boothDigit w8 +
      (262144 : BitVec 50) * boothDigit w9 + (1048576 : BitVec 50) * boothDigit w10 +
      (4194304 : BitVec 50) * boothDigit w11 + (16777216 : BitVec 50) * boothDigit w12 =
      BitVec.zeroExtend 50 a := booth_digits_sum a
  have hb : BitVec.signExtend 50 ib = BitVec.zeroExtend 50 b := by
    dsimp only [ib]; bv_decide
  rw [hb] at hpp_0 hpp_1 hpp_2 hpp_3 hpp_4 hpp_5 hpp_6 hpp_7 hpp_8 hpp_9 hpp_10 hpp_11 hpp_12
  linear_combination
    hpp_0 + (4 : BitVec 50) * hpp_1 + (16 : BitVec 50) * hpp_2 + (64 : BitVec 50) * hpp_3 +
    (256 : BitVec 50) * hpp_4 + (1024 : BitVec 50) * hpp_5 + (4096 : BitVec 50) * hpp_6 +
    (16384 : BitVec 50) * hpp_7 + (65536 : BitVec 50) * hpp_8 + (262144 : BitVec 50) * hpp_9 +
    (1048576 : BitVec 50) * hpp_10 + (4194304 : BitVec 50) * hpp_11 + hpp_12 +
    bias_telescopes_zero + (BitVec.zeroExtend 50 b) * hsum

-- ---------------------------------------------------------------------------
-- 4. Main Hierarchical Multiplier Specification (Pure Term Composition!)
-- ---------------------------------------------------------------------------

theorem multiplier_out_eq_mul_50 (st : Multiplier.State) (a b : BitVec 24) :
    Multiplier.out_io_result st { io_a := 0#1 ++ a, io_b := 0#1 ++ b } =
    BitVec.zeroExtend 50 a * BitVec.zeroExtend 50 b := by
  let inp : Multiplier.Input := { io_a := 0#1 ++ a, io_b := 0#1 ++ b }

  let eq_L1691_9 := yosysEq false false 1 (BitVec.ofNat 3 1) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1691_10 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1691_9)
  let eq_L1692_11 := yosysEq false false 1 (BitVec.ofNat 3 2) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1692_12 := yosysMux (ternary_L1691_10) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1692_11)
  let eq_L1694_13 := yosysEq false false 1 (BitVec.ofNat 3 3) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1694_14 := yosysMux (ternary_L1692_12) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1694_13)
  let not_L1688_8 := yosysNot false 26 ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26))
  let eq_L1697_16 := yosysEq false false 1 (BitVec.ofNat 3 4) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1697_17 := yosysMux (ternary_L1694_14) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1697_16)
  let eq_L1699_19 := yosysEq false false 1 (BitVec.ofNat 3 5) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1699_20 := yosysMux (ternary_L1697_17) (not_L1688_8) (eq_L1699_19)
  let eq_L1701_22 := yosysEq false false 1 (BitVec.ofNat 3 6) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1701_23 := yosysMux (ternary_L1699_20) (not_L1688_8) (eq_L1701_22)
  let eq_L1695_15 := yosysEq false false 1 (BitVec.ofNat 3 4) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1716_40 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1695_15)
  let eq_L1698_18 := yosysEq false false 1 (BitVec.ofNat 3 5) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1717_41 := yosysMux (ternary_L1716_40) (BitVec.ofNat 2 1) (eq_L1698_18)
  let eq_L1700_21 := yosysEq false false 1 (BitVec.ofNat 3 6) ((BitVec.append ((slice inp.io_a 0 2)) (BitVec.ofNat 1 0) : BitVec 3))
  let ternary_L1718_42 := yosysMux (ternary_L1717_41) (BitVec.ofNat 2 1) (eq_L1700_21)
  let so_c22_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1701_23 0 1), io_in_1 := (slice ternary_L1718_42 0 1) }
  let so_c22_1_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1701_23 1 1), io_in_1 := (slice ternary_L1718_42 1 1) }
  let so_c22_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1701_23 0 1), io_in_1 := (slice ternary_L1718_42 0 1) }
  let so_c22_12_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_1_io_out_0, io_in_1 := so_c22_io_out_1 }
  let eq_L1706_25 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 1 3))
  let ternary_L1706_26 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1706_25)
  let eq_L1707_27 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 1 3))
  let ternary_L1707_28 := yosysMux (ternary_L1706_26) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1707_27)
  let eq_L1708_29 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 1 3))
  let ternary_L1708_30 := yosysMux (ternary_L1707_28) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1708_29)
  let eq_L1710_32 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 1 3))
  let ternary_L1710_33 := yosysMux (ternary_L1708_30) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1710_32)
  let eq_L1712_35 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 1 3))
  let ternary_L1712_36 := yosysMux (ternary_L1710_33) (not_L1688_8) (eq_L1712_35)
  let eq_L1714_38 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 1 3))
  let ternary_L1714_39 := yosysMux (ternary_L1712_36) (not_L1688_8) (eq_L1714_38)
  let eq_L1709_31 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 1 3))
  let ternary_L1732_59 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1709_31)
  let eq_L1711_34 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 1 3))
  let ternary_L1733_60 := yosysMux (ternary_L1732_59) (BitVec.ofNat 2 1) (eq_L1711_34)
  let eq_L1713_37 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 1 3))
  let ternary_L1734_61 := yosysMux (ternary_L1733_60) (BitVec.ofNat 2 1) (eq_L1713_37)
  let so_c32_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1701_23 2 1), io_in_1 := (slice ternary_L1714_39 0 1), io_in_2 := (slice ternary_L1734_61 0 1) }
  let so_c22_1_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1701_23 1 1), io_in_1 := (slice ternary_L1718_42 1 1) }
  let so_c22_13_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_io_out_0, io_in_1 := so_c22_1_io_out_1 }
  let so_c22_12_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_1_io_out_0, io_in_1 := so_c22_io_out_1 }
  let so_c22_32_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_13_io_out_0, io_in_1 := so_c22_12_io_out_1 }
  let so_c32_1_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1701_23 3 1), io_in_1 := (slice ternary_L1714_39 1 1), io_in_2 := (slice ternary_L1734_61 1 1) }
  let so_c32_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1701_23 2 1), io_in_1 := (slice ternary_L1714_39 0 1), io_in_2 := (slice ternary_L1734_61 0 1) }
  let so_c22_14_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_1_io_out_0, io_in_1 := so_c32_io_out_1 }
  let so_c22_13_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_io_out_0, io_in_1 := so_c22_1_io_out_1 }
  let so_c22_33_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_14_io_out_0, io_in_1 := so_c22_13_io_out_1 }
  let so_c22_32_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_13_io_out_0, io_in_1 := so_c22_12_io_out_1 }
  let so_c22_56_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_33_io_out_0, io_in_1 := so_c22_32_io_out_1 }
  let eq_L1722_44 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 3 3))
  let ternary_L1722_45 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1722_44)
  let eq_L1723_46 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 3 3))
  let ternary_L1723_47 := yosysMux (ternary_L1722_45) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1723_46)
  let eq_L1724_48 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 3 3))
  let ternary_L1724_49 := yosysMux (ternary_L1723_47) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1724_48)
  let eq_L1726_51 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 3 3))
  let ternary_L1726_52 := yosysMux (ternary_L1724_49) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1726_51)
  let eq_L1728_54 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 3 3))
  let ternary_L1728_55 := yosysMux (ternary_L1726_52) (not_L1688_8) (eq_L1728_54)
  let eq_L1730_57 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 3 3))
  let ternary_L1730_58 := yosysMux (ternary_L1728_55) (not_L1688_8) (eq_L1730_57)
  let eq_L1725_50 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 3 3))
  let ternary_L1748_78 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1725_50)
  let eq_L1727_53 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 3 3))
  let ternary_L1749_79 := yosysMux (ternary_L1748_78) (BitVec.ofNat 2 1) (eq_L1727_53)
  let eq_L1729_56 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 3 3))
  let ternary_L1750_80 := yosysMux (ternary_L1749_79) (BitVec.ofNat 2 1) (eq_L1729_56)
  let so_c53_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 4 1), io_in_1 := (slice ternary_L1714_39 2 1), io_in_2 := (slice ternary_L1730_58 0 1), io_in_3 := (slice ternary_L1750_80 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c32_1_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1701_23 3 1), io_in_1 := (slice ternary_L1714_39 1 1), io_in_2 := (slice ternary_L1734_61 1 1) }
  let so_c22_15_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_io_out_0, io_in_1 := so_c32_1_io_out_1 }
  let so_c22_14_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_1_io_out_0, io_in_1 := so_c32_io_out_1 }
  let so_c22_34_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_15_io_out_0, io_in_1 := so_c22_14_io_out_1 }
  let so_c22_33_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_14_io_out_0, io_in_1 := so_c22_13_io_out_1 }
  let so_c22_57_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_34_io_out_0, io_in_1 := so_c22_33_io_out_1 }
  let so_c53_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 4 1), io_in_1 := (slice ternary_L1714_39 2 1), io_in_2 := (slice ternary_L1730_58 0 1) }
  let so_c53_1_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 5 1), io_in_1 := (slice ternary_L1714_39 3 1), io_in_2 := (slice ternary_L1730_58 1 1), io_in_3 := (slice ternary_L1750_80 1 1), io_in_4 := so_c53_io_out_1 }
  let so_c53_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 4 1), io_in_1 := (slice ternary_L1714_39 2 1), io_in_2 := (slice ternary_L1730_58 0 1), io_in_3 := (slice ternary_L1750_80 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c22_16_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_1_io_out_0, io_in_1 := so_c53_io_out_2 }
  let so_c22_15_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_io_out_0, io_in_1 := so_c32_1_io_out_1 }
  let so_c22_35_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_16_io_out_0, io_in_1 := so_c22_15_io_out_1 }
  let so_c22_34_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_15_io_out_0, io_in_1 := so_c22_14_io_out_1 }
  let so_c22_58_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_35_io_out_0, io_in_1 := so_c22_34_io_out_1 }
  let eq_L1738_63 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 5 3))
  let ternary_L1738_64 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1738_63)
  let eq_L1739_65 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 5 3))
  let ternary_L1739_66 := yosysMux (ternary_L1738_64) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1739_65)
  let eq_L1740_67 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 5 3))
  let ternary_L1740_68 := yosysMux (ternary_L1739_66) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1740_67)
  let eq_L1742_70 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 5 3))
  let ternary_L1742_71 := yosysMux (ternary_L1740_68) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1742_70)
  let eq_L1744_73 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 5 3))
  let ternary_L1744_74 := yosysMux (ternary_L1742_71) (not_L1688_8) (eq_L1744_73)
  let eq_L1746_76 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 5 3))
  let ternary_L1746_77 := yosysMux (ternary_L1744_74) (not_L1688_8) (eq_L1746_76)
  let so_c53_1_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 5 1), io_in_1 := (slice ternary_L1714_39 3 1), io_in_2 := (slice ternary_L1730_58 1 1) }
  let so_c53_2_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 6 1), io_in_1 := (slice ternary_L1714_39 4 1), io_in_2 := (slice ternary_L1730_58 2 1), io_in_3 := (slice ternary_L1746_77 0 1), io_in_4 := so_c53_1_io_out_1 }
  let eq_L1741_69 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 5 3))
  let ternary_L1764_97 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1741_69)
  let eq_L1743_72 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 5 3))
  let ternary_L1765_98 := yosysMux (ternary_L1764_97) (BitVec.ofNat 2 1) (eq_L1743_72)
  let eq_L1745_75 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 5 3))
  let ternary_L1766_99 := yosysMux (ternary_L1765_98) (BitVec.ofNat 2 1) (eq_L1745_75)
  let so_c53_1_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 5 1), io_in_1 := (slice ternary_L1714_39 3 1), io_in_2 := (slice ternary_L1730_58 1 1), io_in_3 := (slice ternary_L1750_80 1 1), io_in_4 := so_c53_io_out_1 }
  let so_c32_12_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_2_io_out_0, io_in_1 := (slice ternary_L1766_99 0 1), io_in_2 := so_c53_1_io_out_2 }
  let so_c22_16_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_1_io_out_0, io_in_1 := so_c53_io_out_2 }
  let so_c22_36_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_12_io_out_0, io_in_1 := so_c22_16_io_out_1 }
  let so_c22_35_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_16_io_out_0, io_in_1 := so_c22_15_io_out_1 }
  let so_c22_59_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_36_io_out_0, io_in_1 := so_c22_35_io_out_1 }
  let so_c53_2_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 6 1), io_in_1 := (slice ternary_L1714_39 4 1), io_in_2 := (slice ternary_L1730_58 2 1) }
  let so_c53_3_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 7 1), io_in_1 := (slice ternary_L1714_39 5 1), io_in_2 := (slice ternary_L1730_58 3 1), io_in_3 := (slice ternary_L1746_77 1 1), io_in_4 := so_c53_2_io_out_1 }
  let so_c53_2_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 6 1), io_in_1 := (slice ternary_L1714_39 4 1), io_in_2 := (slice ternary_L1730_58 2 1), io_in_3 := (slice ternary_L1746_77 0 1), io_in_4 := so_c53_1_io_out_1 }
  let so_c32_13_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_3_io_out_0, io_in_1 := (slice ternary_L1766_99 1 1), io_in_2 := so_c53_2_io_out_2 }
  let so_c32_12_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_2_io_out_0, io_in_1 := (slice ternary_L1766_99 0 1), io_in_2 := so_c53_1_io_out_2 }
  let so_c22_37_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_13_io_out_0, io_in_1 := so_c32_12_io_out_1 }
  let so_c22_36_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_12_io_out_0, io_in_1 := so_c22_16_io_out_1 }
  let so_c22_60_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_37_io_out_0, io_in_1 := so_c22_36_io_out_1 }
  let so_c53_3_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 7 1), io_in_1 := (slice ternary_L1714_39 5 1), io_in_2 := (slice ternary_L1730_58 3 1) }
  let so_c53_4_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 8 1), io_in_1 := (slice ternary_L1714_39 6 1), io_in_2 := (slice ternary_L1730_58 4 1), io_in_3 := (slice ternary_L1746_77 2 1), io_in_4 := so_c53_3_io_out_1 }
  let eq_L1754_82 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 7 3))
  let ternary_L1754_83 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1754_82)
  let eq_L1755_84 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 7 3))
  let ternary_L1755_85 := yosysMux (ternary_L1754_83) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1755_84)
  let eq_L1756_86 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 7 3))
  let ternary_L1756_87 := yosysMux (ternary_L1755_85) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1756_86)
  let eq_L1758_89 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 7 3))
  let ternary_L1758_90 := yosysMux (ternary_L1756_87) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1758_89)
  let eq_L1760_92 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 7 3))
  let ternary_L1760_93 := yosysMux (ternary_L1758_90) (not_L1688_8) (eq_L1760_92)
  let eq_L1762_95 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 7 3))
  let ternary_L1762_96 := yosysMux (ternary_L1760_93) (not_L1688_8) (eq_L1762_95)
  let eq_L1757_88 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 7 3))
  let ternary_L1780_116 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1757_88)
  let eq_L1759_91 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 7 3))
  let ternary_L1781_117 := yosysMux (ternary_L1780_116) (BitVec.ofNat 2 1) (eq_L1759_91)
  let eq_L1761_94 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 7 3))
  let ternary_L1782_118 := yosysMux (ternary_L1781_117) (BitVec.ofNat 2 1) (eq_L1761_94)
  let so_c22_2_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1762_96 0 1), io_in_1 := (slice ternary_L1782_118 0 1) }
  let so_c53_3_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 7 1), io_in_1 := (slice ternary_L1714_39 5 1), io_in_2 := (slice ternary_L1730_58 3 1), io_in_3 := (slice ternary_L1746_77 1 1), io_in_4 := so_c53_2_io_out_1 }
  let so_c32_14_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_4_io_out_0, io_in_1 := so_c22_2_io_out_0, io_in_2 := so_c53_3_io_out_2 }
  let so_c32_13_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_3_io_out_0, io_in_1 := (slice ternary_L1766_99 1 1), io_in_2 := so_c53_2_io_out_2 }
  let so_c22_38_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_14_io_out_0, io_in_1 := so_c32_13_io_out_1 }
  let so_c22_37_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_13_io_out_0, io_in_1 := so_c32_12_io_out_1 }
  let so_c22_61_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_38_io_out_0, io_in_1 := so_c22_37_io_out_1 }
  let so_c53_4_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 8 1), io_in_1 := (slice ternary_L1714_39 6 1), io_in_2 := (slice ternary_L1730_58 4 1) }
  let so_c53_5_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 9 1), io_in_1 := (slice ternary_L1714_39 7 1), io_in_2 := (slice ternary_L1730_58 5 1), io_in_3 := (slice ternary_L1746_77 3 1), io_in_4 := so_c53_4_io_out_1 }
  let so_c22_3_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1762_96 1 1), io_in_1 := (slice ternary_L1782_118 1 1) }
  let so_c53_4_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 8 1), io_in_1 := (slice ternary_L1714_39 6 1), io_in_2 := (slice ternary_L1730_58 4 1), io_in_3 := (slice ternary_L1746_77 2 1), io_in_4 := so_c53_3_io_out_1 }
  let so_c22_2_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1762_96 0 1), io_in_1 := (slice ternary_L1782_118 0 1) }
  let so_c53_78_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := so_c53_4_io_out_2, io_in_3 := so_c22_2_io_out_1, io_in_4 := BitVec.ofNat 1 0 }
  let so_c32_14_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_4_io_out_0, io_in_1 := so_c22_2_io_out_0, io_in_2 := so_c53_3_io_out_2 }
  let so_c22_39_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_78_io_out_0, io_in_1 := so_c32_14_io_out_1 }
  let so_c22_38_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_14_io_out_0, io_in_1 := so_c32_13_io_out_1 }
  let so_c22_62_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_39_io_out_0, io_in_1 := so_c22_38_io_out_1 }
  let so_c53_5_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 9 1), io_in_1 := (slice ternary_L1714_39 7 1), io_in_2 := (slice ternary_L1730_58 5 1) }
  let so_c53_6_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 10 1), io_in_1 := (slice ternary_L1714_39 8 1), io_in_2 := (slice ternary_L1730_58 6 1), io_in_3 := (slice ternary_L1746_77 4 1), io_in_4 := so_c53_5_io_out_1 }
  let eq_L1770_101 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 9 3))
  let ternary_L1770_102 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1770_101)
  let eq_L1771_103 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 9 3))
  let ternary_L1771_104 := yosysMux (ternary_L1770_102) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1771_103)
  let eq_L1772_105 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 9 3))
  let ternary_L1772_106 := yosysMux (ternary_L1771_104) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1772_105)
  let eq_L1774_108 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 9 3))
  let ternary_L1774_109 := yosysMux (ternary_L1772_106) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1774_108)
  let eq_L1776_111 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 9 3))
  let ternary_L1776_112 := yosysMux (ternary_L1774_109) (not_L1688_8) (eq_L1776_111)
  let eq_L1778_114 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 9 3))
  let ternary_L1778_115 := yosysMux (ternary_L1776_112) (not_L1688_8) (eq_L1778_114)
  let eq_L1773_107 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 9 3))
  let ternary_L1796_135 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1773_107)
  let eq_L1775_110 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 9 3))
  let ternary_L1797_136 := yosysMux (ternary_L1796_135) (BitVec.ofNat 2 1) (eq_L1775_110)
  let eq_L1777_113 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 9 3))
  let ternary_L1798_137 := yosysMux (ternary_L1797_136) (BitVec.ofNat 2 1) (eq_L1777_113)
  let so_c32_2_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1762_96 2 1), io_in_1 := (slice ternary_L1778_115 0 1), io_in_2 := (slice ternary_L1798_137 0 1) }
  let so_c53_5_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 9 1), io_in_1 := (slice ternary_L1714_39 7 1), io_in_2 := (slice ternary_L1730_58 5 1), io_in_3 := (slice ternary_L1746_77 3 1), io_in_4 := so_c53_4_io_out_1 }
  let so_c22_3_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1762_96 1 1), io_in_1 := (slice ternary_L1782_118 1 1) }
  let so_c53_78_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := so_c53_4_io_out_2 }
  let so_c53_79_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := so_c53_5_io_out_2, io_in_3 := so_c22_3_io_out_1, io_in_4 := so_c53_78_io_out_1 }
  let so_c53_78_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_5_io_out_0, io_in_1 := so_c22_3_io_out_0, io_in_2 := so_c53_4_io_out_2, io_in_3 := so_c22_2_io_out_1, io_in_4 := BitVec.ofNat 1 0 }
  let so_c22_40_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_79_io_out_0, io_in_1 := so_c53_78_io_out_2 }
  let so_c22_39_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_78_io_out_0, io_in_1 := so_c32_14_io_out_1 }
  let so_c22_63_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_40_io_out_0, io_in_1 := so_c22_39_io_out_1 }
  let so_c53_6_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 10 1), io_in_1 := (slice ternary_L1714_39 8 1), io_in_2 := (slice ternary_L1730_58 6 1) }
  let so_c53_7_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 11 1), io_in_1 := (slice ternary_L1714_39 9 1), io_in_2 := (slice ternary_L1730_58 7 1), io_in_3 := (slice ternary_L1746_77 5 1), io_in_4 := so_c53_6_io_out_1 }
  let so_c32_3_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1762_96 3 1), io_in_1 := (slice ternary_L1778_115 1 1), io_in_2 := (slice ternary_L1798_137 1 1) }
  let so_c53_6_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 10 1), io_in_1 := (slice ternary_L1714_39 8 1), io_in_2 := (slice ternary_L1730_58 6 1), io_in_3 := (slice ternary_L1746_77 4 1), io_in_4 := so_c53_5_io_out_1 }
  let so_c32_2_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1762_96 2 1), io_in_1 := (slice ternary_L1778_115 0 1), io_in_2 := (slice ternary_L1798_137 0 1) }
  let so_c53_79_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := so_c53_5_io_out_2 }
  let so_c53_80_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := so_c53_6_io_out_2, io_in_3 := so_c32_2_io_out_1, io_in_4 := so_c53_79_io_out_1 }
  let so_c53_79_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_6_io_out_0, io_in_1 := so_c32_2_io_out_0, io_in_2 := so_c53_5_io_out_2, io_in_3 := so_c22_3_io_out_1, io_in_4 := so_c53_78_io_out_1 }
  let so_c22_41_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_80_io_out_0, io_in_1 := so_c53_79_io_out_2 }
  let so_c22_40_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_79_io_out_0, io_in_1 := so_c53_78_io_out_2 }
  let so_c22_64_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_41_io_out_0, io_in_1 := so_c22_40_io_out_1 }
  let so_c53_7_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 11 1), io_in_1 := (slice ternary_L1714_39 9 1), io_in_2 := (slice ternary_L1730_58 7 1) }
  let so_c53_8_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 12 1), io_in_1 := (slice ternary_L1714_39 10 1), io_in_2 := (slice ternary_L1730_58 8 1), io_in_3 := (slice ternary_L1746_77 6 1), io_in_4 := so_c53_7_io_out_1 }
  let eq_L1786_120 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 11 3))
  let ternary_L1786_121 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1786_120)
  let eq_L1787_122 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 11 3))
  let ternary_L1787_123 := yosysMux (ternary_L1786_121) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1787_122)
  let eq_L1788_124 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 11 3))
  let ternary_L1788_125 := yosysMux (ternary_L1787_123) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1788_124)
  let eq_L1790_127 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 11 3))
  let ternary_L1790_128 := yosysMux (ternary_L1788_125) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1790_127)
  let eq_L1792_130 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 11 3))
  let ternary_L1792_131 := yosysMux (ternary_L1790_128) (not_L1688_8) (eq_L1792_130)
  let eq_L1794_133 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 11 3))
  let ternary_L1794_134 := yosysMux (ternary_L1792_131) (not_L1688_8) (eq_L1794_133)
  let eq_L1789_126 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 11 3))
  let ternary_L1812_154 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1789_126)
  let eq_L1791_129 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 11 3))
  let ternary_L1813_155 := yosysMux (ternary_L1812_154) (BitVec.ofNat 2 1) (eq_L1791_129)
  let eq_L1793_132 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 11 3))
  let ternary_L1814_156 := yosysMux (ternary_L1813_155) (BitVec.ofNat 2 1) (eq_L1793_132)
  let so_c53_9_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 4 1), io_in_1 := (slice ternary_L1778_115 2 1), io_in_2 := (slice ternary_L1794_134 0 1), io_in_3 := (slice ternary_L1814_156 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c53_7_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 11 1), io_in_1 := (slice ternary_L1714_39 9 1), io_in_2 := (slice ternary_L1730_58 7 1), io_in_3 := (slice ternary_L1746_77 5 1), io_in_4 := so_c53_6_io_out_1 }
  let so_c32_3_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1762_96 3 1), io_in_1 := (slice ternary_L1778_115 1 1), io_in_2 := (slice ternary_L1798_137 1 1) }
  let so_c53_80_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := so_c53_6_io_out_2 }
  let so_c53_81_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := so_c53_7_io_out_2, io_in_3 := so_c32_3_io_out_1, io_in_4 := so_c53_80_io_out_1 }
  let so_c53_80_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_7_io_out_0, io_in_1 := so_c32_3_io_out_0, io_in_2 := so_c53_6_io_out_2, io_in_3 := so_c32_2_io_out_1, io_in_4 := so_c53_79_io_out_1 }
  let so_c22_42_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_81_io_out_0, io_in_1 := so_c53_80_io_out_2 }
  let so_c22_41_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_80_io_out_0, io_in_1 := so_c53_79_io_out_2 }
  let so_c22_65_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_42_io_out_0, io_in_1 := so_c22_41_io_out_1 }
  let so_c53_8_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 12 1), io_in_1 := (slice ternary_L1714_39 10 1), io_in_2 := (slice ternary_L1730_58 8 1) }
  let so_c53_10_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 13 1), io_in_1 := (slice ternary_L1714_39 11 1), io_in_2 := (slice ternary_L1730_58 9 1), io_in_3 := (slice ternary_L1746_77 7 1), io_in_4 := so_c53_8_io_out_1 }
  let so_c53_9_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 4 1), io_in_1 := (slice ternary_L1778_115 2 1), io_in_2 := (slice ternary_L1794_134 0 1) }
  let so_c53_11_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 5 1), io_in_1 := (slice ternary_L1778_115 3 1), io_in_2 := (slice ternary_L1794_134 1 1), io_in_3 := (slice ternary_L1814_156 1 1), io_in_4 := so_c53_9_io_out_1 }
  let so_c53_8_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 12 1), io_in_1 := (slice ternary_L1714_39 10 1), io_in_2 := (slice ternary_L1730_58 8 1), io_in_3 := (slice ternary_L1746_77 6 1), io_in_4 := so_c53_7_io_out_1 }
  let so_c53_9_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 4 1), io_in_1 := (slice ternary_L1778_115 2 1), io_in_2 := (slice ternary_L1794_134 0 1), io_in_3 := (slice ternary_L1814_156 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c53_81_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := so_c53_7_io_out_2 }
  let so_c53_82_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := so_c53_8_io_out_2, io_in_3 := so_c53_9_io_out_2, io_in_4 := so_c53_81_io_out_1 }
  let so_c53_81_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_8_io_out_0, io_in_1 := so_c53_9_io_out_0, io_in_2 := so_c53_7_io_out_2, io_in_3 := so_c32_3_io_out_1, io_in_4 := so_c53_80_io_out_1 }
  let so_c22_43_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_82_io_out_0, io_in_1 := so_c53_81_io_out_2 }
  let so_c22_42_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_81_io_out_0, io_in_1 := so_c53_80_io_out_2 }
  let so_c22_66_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_43_io_out_0, io_in_1 := so_c22_42_io_out_1 }
  let so_c53_10_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 13 1), io_in_1 := (slice ternary_L1714_39 11 1), io_in_2 := (slice ternary_L1730_58 9 1) }
  let so_c53_12_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 14 1), io_in_1 := (slice ternary_L1714_39 12 1), io_in_2 := (slice ternary_L1730_58 10 1), io_in_3 := (slice ternary_L1746_77 8 1), io_in_4 := so_c53_10_io_out_1 }
  let eq_L1802_139 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 13 3))
  let ternary_L1802_140 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1802_139)
  let eq_L1803_141 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 13 3))
  let ternary_L1803_142 := yosysMux (ternary_L1802_140) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1803_141)
  let eq_L1804_143 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 13 3))
  let ternary_L1804_144 := yosysMux (ternary_L1803_142) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1804_143)
  let eq_L1806_146 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 13 3))
  let ternary_L1806_147 := yosysMux (ternary_L1804_144) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1806_146)
  let eq_L1808_149 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 13 3))
  let ternary_L1808_150 := yosysMux (ternary_L1806_147) (not_L1688_8) (eq_L1808_149)
  let eq_L1810_152 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 13 3))
  let ternary_L1810_153 := yosysMux (ternary_L1808_150) (not_L1688_8) (eq_L1810_152)
  let so_c53_11_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 5 1), io_in_1 := (slice ternary_L1778_115 3 1), io_in_2 := (slice ternary_L1794_134 1 1) }
  let so_c53_13_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 6 1), io_in_1 := (slice ternary_L1778_115 4 1), io_in_2 := (slice ternary_L1794_134 2 1), io_in_3 := (slice ternary_L1810_153 0 1), io_in_4 := so_c53_11_io_out_1 }
  let eq_L1805_145 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 13 3))
  let ternary_L1828_173 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1805_145)
  let eq_L1807_148 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 13 3))
  let ternary_L1829_174 := yosysMux (ternary_L1828_173) (BitVec.ofNat 2 1) (eq_L1807_148)
  let eq_L1809_151 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 13 3))
  let ternary_L1830_175 := yosysMux (ternary_L1829_174) (BitVec.ofNat 2 1) (eq_L1809_151)
  let so_c53_10_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 13 1), io_in_1 := (slice ternary_L1714_39 11 1), io_in_2 := (slice ternary_L1730_58 9 1), io_in_3 := (slice ternary_L1746_77 7 1), io_in_4 := so_c53_8_io_out_1 }
  let so_c53_82_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := so_c53_8_io_out_2 }
  let so_c53_83_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := (slice ternary_L1830_175 0 1), io_in_3 := so_c53_10_io_out_2, io_in_4 := so_c53_82_io_out_1 }
  let so_c53_11_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 5 1), io_in_1 := (slice ternary_L1778_115 3 1), io_in_2 := (slice ternary_L1794_134 1 1), io_in_3 := (slice ternary_L1814_156 1 1), io_in_4 := so_c53_9_io_out_1 }
  let so_c53_82_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_10_io_out_0, io_in_1 := so_c53_11_io_out_0, io_in_2 := so_c53_8_io_out_2, io_in_3 := so_c53_9_io_out_2, io_in_4 := so_c53_81_io_out_1 }
  let so_c32_25_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_83_io_out_0, io_in_1 := so_c53_11_io_out_2, io_in_2 := so_c53_82_io_out_2 }
  let so_c22_43_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_82_io_out_0, io_in_1 := so_c53_81_io_out_2 }
  let so_c22_67_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_25_io_out_0, io_in_1 := so_c22_43_io_out_1 }
  let so_c53_12_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 14 1), io_in_1 := (slice ternary_L1714_39 12 1), io_in_2 := (slice ternary_L1730_58 10 1) }
  let so_c53_14_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 15 1), io_in_1 := (slice ternary_L1714_39 13 1), io_in_2 := (slice ternary_L1730_58 11 1), io_in_3 := (slice ternary_L1746_77 9 1), io_in_4 := so_c53_12_io_out_1 }
  let so_c53_13_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 6 1), io_in_1 := (slice ternary_L1778_115 4 1), io_in_2 := (slice ternary_L1794_134 2 1) }
  let so_c53_15_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 7 1), io_in_1 := (slice ternary_L1778_115 5 1), io_in_2 := (slice ternary_L1794_134 3 1), io_in_3 := (slice ternary_L1810_153 1 1), io_in_4 := so_c53_13_io_out_1 }
  let so_c53_12_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 14 1), io_in_1 := (slice ternary_L1714_39 12 1), io_in_2 := (slice ternary_L1730_58 10 1), io_in_3 := (slice ternary_L1746_77 8 1), io_in_4 := so_c53_10_io_out_1 }
  let so_c53_83_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := (slice ternary_L1830_175 0 1) }
  let so_c53_84_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := (slice ternary_L1830_175 1 1), io_in_3 := so_c53_12_io_out_2, io_in_4 := so_c53_83_io_out_1 }
  let so_c53_13_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 6 1), io_in_1 := (slice ternary_L1778_115 4 1), io_in_2 := (slice ternary_L1794_134 2 1), io_in_3 := (slice ternary_L1810_153 0 1), io_in_4 := so_c53_11_io_out_1 }
  let so_c53_83_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_12_io_out_0, io_in_1 := so_c53_13_io_out_0, io_in_2 := (slice ternary_L1830_175 0 1), io_in_3 := so_c53_10_io_out_2, io_in_4 := so_c53_82_io_out_1 }
  let so_c32_26_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_84_io_out_0, io_in_1 := so_c53_13_io_out_2, io_in_2 := so_c53_83_io_out_2 }
  let so_c32_25_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_83_io_out_0, io_in_1 := so_c53_11_io_out_2, io_in_2 := so_c53_82_io_out_2 }
  let so_c22_68_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_26_io_out_0, io_in_1 := so_c32_25_io_out_1 }
  let so_c53_14_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 15 1), io_in_1 := (slice ternary_L1714_39 13 1), io_in_2 := (slice ternary_L1730_58 11 1) }
  let so_c53_16_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 16 1), io_in_1 := (slice ternary_L1714_39 14 1), io_in_2 := (slice ternary_L1730_58 12 1), io_in_3 := (slice ternary_L1746_77 10 1), io_in_4 := so_c53_14_io_out_1 }
  let so_c53_15_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 7 1), io_in_1 := (slice ternary_L1778_115 5 1), io_in_2 := (slice ternary_L1794_134 3 1) }
  let so_c53_17_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 8 1), io_in_1 := (slice ternary_L1778_115 6 1), io_in_2 := (slice ternary_L1794_134 4 1), io_in_3 := (slice ternary_L1810_153 2 1), io_in_4 := so_c53_15_io_out_1 }
  let eq_L1818_158 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 15 3))
  let ternary_L1818_159 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1818_158)
  let eq_L1819_160 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 15 3))
  let ternary_L1819_161 := yosysMux (ternary_L1818_159) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1819_160)
  let eq_L1820_162 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 15 3))
  let ternary_L1820_163 := yosysMux (ternary_L1819_161) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1820_162)
  let eq_L1822_165 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 15 3))
  let ternary_L1822_166 := yosysMux (ternary_L1820_163) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1822_165)
  let eq_L1824_168 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 15 3))
  let ternary_L1824_169 := yosysMux (ternary_L1822_166) (not_L1688_8) (eq_L1824_168)
  let eq_L1826_171 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 15 3))
  let ternary_L1826_172 := yosysMux (ternary_L1824_169) (not_L1688_8) (eq_L1826_171)
  let eq_L1821_164 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 15 3))
  let ternary_L1844_192 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1821_164)
  let eq_L1823_167 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 15 3))
  let ternary_L1845_193 := yosysMux (ternary_L1844_192) (BitVec.ofNat 2 1) (eq_L1823_167)
  let eq_L1825_170 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 15 3))
  let ternary_L1846_194 := yosysMux (ternary_L1845_193) (BitVec.ofNat 2 1) (eq_L1825_170)
  let so_c22_4_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1826_172 0 1), io_in_1 := (slice ternary_L1846_194 0 1) }
  let so_c53_14_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 15 1), io_in_1 := (slice ternary_L1714_39 13 1), io_in_2 := (slice ternary_L1730_58 11 1), io_in_3 := (slice ternary_L1746_77 9 1), io_in_4 := so_c53_12_io_out_1 }
  let so_c53_84_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := (slice ternary_L1830_175 1 1) }
  let so_c53_85_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0, io_in_3 := so_c53_14_io_out_2, io_in_4 := so_c53_84_io_out_1 }
  let so_c53_15_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 7 1), io_in_1 := (slice ternary_L1778_115 5 1), io_in_2 := (slice ternary_L1794_134 3 1), io_in_3 := (slice ternary_L1810_153 1 1), io_in_4 := so_c53_13_io_out_1 }
  let so_c53_84_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_14_io_out_0, io_in_1 := so_c53_15_io_out_0, io_in_2 := (slice ternary_L1830_175 1 1), io_in_3 := so_c53_12_io_out_2, io_in_4 := so_c53_83_io_out_1 }
  let so_c32_27_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_85_io_out_0, io_in_1 := so_c53_15_io_out_2, io_in_2 := so_c53_84_io_out_2 }
  let so_c32_26_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_84_io_out_0, io_in_1 := so_c53_13_io_out_2, io_in_2 := so_c53_83_io_out_2 }
  let so_c22_69_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_27_io_out_0, io_in_1 := so_c32_26_io_out_1 }
  let so_c53_16_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 16 1), io_in_1 := (slice ternary_L1714_39 14 1), io_in_2 := (slice ternary_L1730_58 12 1) }
  let so_c53_18_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 17 1), io_in_1 := (slice ternary_L1714_39 15 1), io_in_2 := (slice ternary_L1730_58 13 1), io_in_3 := (slice ternary_L1746_77 11 1), io_in_4 := so_c53_16_io_out_1 }
  let so_c53_17_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 8 1), io_in_1 := (slice ternary_L1778_115 6 1), io_in_2 := (slice ternary_L1794_134 4 1) }
  let so_c53_19_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 9 1), io_in_1 := (slice ternary_L1778_115 7 1), io_in_2 := (slice ternary_L1794_134 5 1), io_in_3 := (slice ternary_L1810_153 3 1), io_in_4 := so_c53_17_io_out_1 }
  let so_c22_5_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1826_172 1 1), io_in_1 := (slice ternary_L1846_194 1 1) }
  let so_c53_16_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 16 1), io_in_1 := (slice ternary_L1714_39 14 1), io_in_2 := (slice ternary_L1730_58 12 1), io_in_3 := (slice ternary_L1746_77 10 1), io_in_4 := so_c53_14_io_out_1 }
  let so_c53_85_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0 }
  let so_c53_86_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0, io_in_3 := so_c53_16_io_out_2, io_in_4 := so_c53_85_io_out_1 }
  let so_c53_17_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 8 1), io_in_1 := (slice ternary_L1778_115 6 1), io_in_2 := (slice ternary_L1794_134 4 1), io_in_3 := (slice ternary_L1810_153 2 1), io_in_4 := so_c53_15_io_out_1 }
  let so_c22_4_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1826_172 0 1), io_in_1 := (slice ternary_L1846_194 0 1) }
  let so_c22_17_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_17_io_out_2, io_in_1 := so_c22_4_io_out_1 }
  let so_c53_85_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_16_io_out_0, io_in_1 := so_c53_17_io_out_0, io_in_2 := so_c22_4_io_out_0, io_in_3 := so_c53_14_io_out_2, io_in_4 := so_c53_84_io_out_1 }
  let so_c32_28_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_86_io_out_0, io_in_1 := so_c22_17_io_out_0, io_in_2 := so_c53_85_io_out_2 }
  let so_c32_27_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_85_io_out_0, io_in_1 := so_c53_15_io_out_2, io_in_2 := so_c53_84_io_out_2 }
  let so_c22_70_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_28_io_out_0, io_in_1 := so_c32_27_io_out_1 }
  let so_c53_18_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 17 1), io_in_1 := (slice ternary_L1714_39 15 1), io_in_2 := (slice ternary_L1730_58 13 1) }
  let so_c53_20_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 18 1), io_in_1 := (slice ternary_L1714_39 16 1), io_in_2 := (slice ternary_L1730_58 14 1), io_in_3 := (slice ternary_L1746_77 12 1), io_in_4 := so_c53_18_io_out_1 }
  let so_c53_19_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 9 1), io_in_1 := (slice ternary_L1778_115 7 1), io_in_2 := (slice ternary_L1794_134 5 1) }
  let so_c53_21_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 10 1), io_in_1 := (slice ternary_L1778_115 8 1), io_in_2 := (slice ternary_L1794_134 6 1), io_in_3 := (slice ternary_L1810_153 4 1), io_in_4 := so_c53_19_io_out_1 }
  let eq_L1834_177 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 17 3))
  let ternary_L1834_178 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1834_177)
  let eq_L1835_179 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 17 3))
  let ternary_L1835_180 := yosysMux (ternary_L1834_178) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1835_179)
  let eq_L1836_181 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 17 3))
  let ternary_L1836_182 := yosysMux (ternary_L1835_180) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1836_181)
  let eq_L1838_184 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 17 3))
  let ternary_L1838_185 := yosysMux (ternary_L1836_182) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1838_184)
  let eq_L1840_187 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 17 3))
  let ternary_L1840_188 := yosysMux (ternary_L1838_185) (not_L1688_8) (eq_L1840_187)
  let eq_L1842_190 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 17 3))
  let ternary_L1842_191 := yosysMux (ternary_L1840_188) (not_L1688_8) (eq_L1842_190)
  let eq_L1837_183 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 17 3))
  let ternary_L1860_211 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1837_183)
  let eq_L1839_186 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 17 3))
  let ternary_L1861_212 := yosysMux (ternary_L1860_211) (BitVec.ofNat 2 1) (eq_L1839_186)
  let eq_L1841_189 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 17 3))
  let ternary_L1862_213 := yosysMux (ternary_L1861_212) (BitVec.ofNat 2 1) (eq_L1841_189)
  let so_c32_4_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1826_172 2 1), io_in_1 := (slice ternary_L1842_191 0 1), io_in_2 := (slice ternary_L1862_213 0 1) }
  let so_c53_18_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 17 1), io_in_1 := (slice ternary_L1714_39 15 1), io_in_2 := (slice ternary_L1730_58 13 1), io_in_3 := (slice ternary_L1746_77 11 1), io_in_4 := so_c53_16_io_out_1 }
  let so_c53_86_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0 }
  let so_c53_87_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0, io_in_3 := so_c53_18_io_out_2, io_in_4 := so_c53_86_io_out_1 }
  let so_c53_19_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 9 1), io_in_1 := (slice ternary_L1778_115 7 1), io_in_2 := (slice ternary_L1794_134 5 1), io_in_3 := (slice ternary_L1810_153 3 1), io_in_4 := so_c53_17_io_out_1 }
  let so_c22_5_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1826_172 1 1), io_in_1 := (slice ternary_L1846_194 1 1) }
  let so_c22_18_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_19_io_out_2, io_in_1 := so_c22_5_io_out_1 }
  let so_c53_86_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_18_io_out_0, io_in_1 := so_c53_19_io_out_0, io_in_2 := so_c22_5_io_out_0, io_in_3 := so_c53_16_io_out_2, io_in_4 := so_c53_85_io_out_1 }
  let so_c22_17_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_17_io_out_2, io_in_1 := so_c22_4_io_out_1 }
  let so_c53_112_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := so_c53_86_io_out_2, io_in_3 := so_c22_17_io_out_1, io_in_4 := BitVec.ofNat 1 0 }
  let so_c32_28_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_86_io_out_0, io_in_1 := so_c22_17_io_out_0, io_in_2 := so_c53_85_io_out_2 }
  let so_c22_71_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_112_io_out_0, io_in_1 := so_c32_28_io_out_1 }
  let so_c53_20_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 18 1), io_in_1 := (slice ternary_L1714_39 16 1), io_in_2 := (slice ternary_L1730_58 14 1) }
  let so_c53_22_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 19 1), io_in_1 := (slice ternary_L1714_39 17 1), io_in_2 := (slice ternary_L1730_58 15 1), io_in_3 := (slice ternary_L1746_77 13 1), io_in_4 := so_c53_20_io_out_1 }
  let so_c53_21_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 10 1), io_in_1 := (slice ternary_L1778_115 8 1), io_in_2 := (slice ternary_L1794_134 6 1) }
  let so_c53_23_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 11 1), io_in_1 := (slice ternary_L1778_115 9 1), io_in_2 := (slice ternary_L1794_134 7 1), io_in_3 := (slice ternary_L1810_153 5 1), io_in_4 := so_c53_21_io_out_1 }
  let so_c32_5_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1826_172 3 1), io_in_1 := (slice ternary_L1842_191 1 1), io_in_2 := (slice ternary_L1862_213 1 1) }
  let so_c53_20_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 18 1), io_in_1 := (slice ternary_L1714_39 16 1), io_in_2 := (slice ternary_L1730_58 14 1), io_in_3 := (slice ternary_L1746_77 12 1), io_in_4 := so_c53_18_io_out_1 }
  let so_c53_87_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0 }
  let so_c53_88_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0, io_in_3 := so_c53_20_io_out_2, io_in_4 := so_c53_87_io_out_1 }
  let so_c53_21_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 10 1), io_in_1 := (slice ternary_L1778_115 8 1), io_in_2 := (slice ternary_L1794_134 6 1), io_in_3 := (slice ternary_L1810_153 4 1), io_in_4 := so_c53_19_io_out_1 }
  let so_c32_4_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1826_172 2 1), io_in_1 := (slice ternary_L1842_191 0 1), io_in_2 := (slice ternary_L1862_213 0 1) }
  let so_c22_19_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_21_io_out_2, io_in_1 := so_c32_4_io_out_1 }
  let so_c53_87_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_20_io_out_0, io_in_1 := so_c53_21_io_out_0, io_in_2 := so_c32_4_io_out_0, io_in_3 := so_c53_18_io_out_2, io_in_4 := so_c53_86_io_out_1 }
  let so_c22_18_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_19_io_out_2, io_in_1 := so_c22_5_io_out_1 }
  let so_c53_112_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := so_c53_86_io_out_2 }
  let so_c53_113_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := so_c53_87_io_out_2, io_in_3 := so_c22_18_io_out_1, io_in_4 := so_c53_112_io_out_1 }
  let so_c53_112_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_87_io_out_0, io_in_1 := so_c22_18_io_out_0, io_in_2 := so_c53_86_io_out_2, io_in_3 := so_c22_17_io_out_1, io_in_4 := BitVec.ofNat 1 0 }
  let so_c22_72_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_113_io_out_0, io_in_1 := so_c53_112_io_out_2 }
  let so_c53_22_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 19 1), io_in_1 := (slice ternary_L1714_39 17 1), io_in_2 := (slice ternary_L1730_58 15 1) }
  let so_c53_24_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 20 1), io_in_1 := (slice ternary_L1714_39 18 1), io_in_2 := (slice ternary_L1730_58 16 1), io_in_3 := (slice ternary_L1746_77 14 1), io_in_4 := so_c53_22_io_out_1 }
  let so_c53_23_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 11 1), io_in_1 := (slice ternary_L1778_115 9 1), io_in_2 := (slice ternary_L1794_134 7 1) }
  let so_c53_25_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 12 1), io_in_1 := (slice ternary_L1778_115 10 1), io_in_2 := (slice ternary_L1794_134 8 1), io_in_3 := (slice ternary_L1810_153 6 1), io_in_4 := so_c53_23_io_out_1 }
  let eq_L1850_196 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 19 3))
  let ternary_L1850_197 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1850_196)
  let eq_L1851_198 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 19 3))
  let ternary_L1851_199 := yosysMux (ternary_L1850_197) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1851_198)
  let eq_L1852_200 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 19 3))
  let ternary_L1852_201 := yosysMux (ternary_L1851_199) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1852_200)
  let eq_L1854_203 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 19 3))
  let ternary_L1854_204 := yosysMux (ternary_L1852_201) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1854_203)
  let eq_L1856_206 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 19 3))
  let ternary_L1856_207 := yosysMux (ternary_L1854_204) (not_L1688_8) (eq_L1856_206)
  let eq_L1858_209 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 19 3))
  let ternary_L1858_210 := yosysMux (ternary_L1856_207) (not_L1688_8) (eq_L1858_209)
  let eq_L1853_202 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 19 3))
  let ternary_L1876_230 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1853_202)
  let eq_L1855_205 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 19 3))
  let ternary_L1877_231 := yosysMux (ternary_L1876_230) (BitVec.ofNat 2 1) (eq_L1855_205)
  let eq_L1857_208 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 19 3))
  let ternary_L1878_232 := yosysMux (ternary_L1877_231) (BitVec.ofNat 2 1) (eq_L1857_208)
  let so_c53_26_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 4 1), io_in_1 := (slice ternary_L1842_191 2 1), io_in_2 := (slice ternary_L1858_210 0 1), io_in_3 := (slice ternary_L1878_232 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c53_22_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 19 1), io_in_1 := (slice ternary_L1714_39 17 1), io_in_2 := (slice ternary_L1730_58 15 1), io_in_3 := (slice ternary_L1746_77 13 1), io_in_4 := so_c53_20_io_out_1 }
  let so_c53_88_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0 }
  let so_c53_89_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0, io_in_3 := so_c53_22_io_out_2, io_in_4 := so_c53_88_io_out_1 }
  let so_c53_23_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 11 1), io_in_1 := (slice ternary_L1778_115 9 1), io_in_2 := (slice ternary_L1794_134 7 1), io_in_3 := (slice ternary_L1810_153 5 1), io_in_4 := so_c53_21_io_out_1 }
  let so_c32_5_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1826_172 3 1), io_in_1 := (slice ternary_L1842_191 1 1), io_in_2 := (slice ternary_L1862_213 1 1) }
  let so_c22_20_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_23_io_out_2, io_in_1 := so_c32_5_io_out_1 }
  let so_c53_88_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_22_io_out_0, io_in_1 := so_c53_23_io_out_0, io_in_2 := so_c32_5_io_out_0, io_in_3 := so_c53_20_io_out_2, io_in_4 := so_c53_87_io_out_1 }
  let so_c22_19_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_21_io_out_2, io_in_1 := so_c32_4_io_out_1 }
  let so_c53_113_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := so_c53_87_io_out_2 }
  let so_c53_114_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := so_c53_88_io_out_2, io_in_3 := so_c22_19_io_out_1, io_in_4 := so_c53_113_io_out_1 }
  let so_c53_113_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_88_io_out_0, io_in_1 := so_c22_19_io_out_0, io_in_2 := so_c53_87_io_out_2, io_in_3 := so_c22_18_io_out_1, io_in_4 := so_c53_112_io_out_1 }
  let so_c22_73_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_114_io_out_0, io_in_1 := so_c53_113_io_out_2 }
  let so_c53_24_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 20 1), io_in_1 := (slice ternary_L1714_39 18 1), io_in_2 := (slice ternary_L1730_58 16 1) }
  let so_c53_27_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 21 1), io_in_1 := (slice ternary_L1714_39 19 1), io_in_2 := (slice ternary_L1730_58 17 1), io_in_3 := (slice ternary_L1746_77 15 1), io_in_4 := so_c53_24_io_out_1 }
  let so_c53_25_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 12 1), io_in_1 := (slice ternary_L1778_115 10 1), io_in_2 := (slice ternary_L1794_134 8 1) }
  let so_c53_28_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 13 1), io_in_1 := (slice ternary_L1778_115 11 1), io_in_2 := (slice ternary_L1794_134 9 1), io_in_3 := (slice ternary_L1810_153 7 1), io_in_4 := so_c53_25_io_out_1 }
  let so_c53_26_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 4 1), io_in_1 := (slice ternary_L1842_191 2 1), io_in_2 := (slice ternary_L1858_210 0 1) }
  let so_c53_29_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 5 1), io_in_1 := (slice ternary_L1842_191 3 1), io_in_2 := (slice ternary_L1858_210 1 1), io_in_3 := (slice ternary_L1878_232 1 1), io_in_4 := so_c53_26_io_out_1 }
  let so_c53_24_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 20 1), io_in_1 := (slice ternary_L1714_39 18 1), io_in_2 := (slice ternary_L1730_58 16 1), io_in_3 := (slice ternary_L1746_77 14 1), io_in_4 := so_c53_22_io_out_1 }
  let so_c53_89_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0 }
  let so_c53_90_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0, io_in_3 := so_c53_24_io_out_2, io_in_4 := so_c53_89_io_out_1 }
  let so_c53_25_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 12 1), io_in_1 := (slice ternary_L1778_115 10 1), io_in_2 := (slice ternary_L1794_134 8 1), io_in_3 := (slice ternary_L1810_153 6 1), io_in_4 := so_c53_23_io_out_1 }
  let so_c53_26_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 4 1), io_in_1 := (slice ternary_L1842_191 2 1), io_in_2 := (slice ternary_L1858_210 0 1), io_in_3 := (slice ternary_L1878_232 0 1), io_in_4 := BitVec.ofNat 1 0 }
  let so_c22_21_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_25_io_out_2, io_in_1 := so_c53_26_io_out_2 }
  let so_c53_89_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_24_io_out_0, io_in_1 := so_c53_25_io_out_0, io_in_2 := so_c53_26_io_out_0, io_in_3 := so_c53_22_io_out_2, io_in_4 := so_c53_88_io_out_1 }
  let so_c22_20_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_23_io_out_2, io_in_1 := so_c32_5_io_out_1 }
  let so_c53_114_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := so_c53_88_io_out_2 }
  let so_c53_115_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := so_c53_89_io_out_2, io_in_3 := so_c22_20_io_out_1, io_in_4 := so_c53_114_io_out_1 }
  let so_c53_114_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_89_io_out_0, io_in_1 := so_c22_20_io_out_0, io_in_2 := so_c53_88_io_out_2, io_in_3 := so_c22_19_io_out_1, io_in_4 := so_c53_113_io_out_1 }
  let so_c22_74_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_115_io_out_0, io_in_1 := so_c53_114_io_out_2 }
  let so_c53_27_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 21 1), io_in_1 := (slice ternary_L1714_39 19 1), io_in_2 := (slice ternary_L1730_58 17 1) }
  let so_c53_30_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 22 1), io_in_1 := (slice ternary_L1714_39 20 1), io_in_2 := (slice ternary_L1730_58 18 1), io_in_3 := (slice ternary_L1746_77 16 1), io_in_4 := so_c53_27_io_out_1 }
  let so_c53_28_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 13 1), io_in_1 := (slice ternary_L1778_115 11 1), io_in_2 := (slice ternary_L1794_134 9 1) }
  let so_c53_31_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 14 1), io_in_1 := (slice ternary_L1778_115 12 1), io_in_2 := (slice ternary_L1794_134 10 1), io_in_3 := (slice ternary_L1810_153 8 1), io_in_4 := so_c53_28_io_out_1 }
  let eq_L1866_215 := yosysEq false false 1 (BitVec.ofNat 3 1) ((slice inp.io_a 21 3))
  let ternary_L1866_216 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1866_215)
  let eq_L1867_217 := yosysEq false false 1 (BitVec.ofNat 3 2) ((slice inp.io_a 21 3))
  let ternary_L1867_218 := yosysMux (ternary_L1866_216) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1867_217)
  let eq_L1868_219 := yosysEq false false 1 (BitVec.ofNat 3 3) ((slice inp.io_a 21 3))
  let ternary_L1868_220 := yosysMux (ternary_L1867_218) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1868_219)
  let eq_L1870_222 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 21 3))
  let ternary_L1870_223 := yosysMux (ternary_L1868_220) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1870_222)
  let eq_L1872_225 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 21 3))
  let ternary_L1872_226 := yosysMux (ternary_L1870_223) (not_L1688_8) (eq_L1872_225)
  let eq_L1874_228 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 21 3))
  let ternary_L1874_229 := yosysMux (ternary_L1872_226) (not_L1688_8) (eq_L1874_228)
  let so_c53_29_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 5 1), io_in_1 := (slice ternary_L1842_191 3 1), io_in_2 := (slice ternary_L1858_210 1 1) }
  let so_c53_32_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 6 1), io_in_1 := (slice ternary_L1842_191 4 1), io_in_2 := (slice ternary_L1858_210 2 1), io_in_3 := (slice ternary_L1874_229 0 1), io_in_4 := so_c53_29_io_out_1 }
  let eq_L1869_221 := yosysEq false false 1 (BitVec.ofNat 3 4) ((slice inp.io_a 21 3))
  let ternary_L1890_246 := yosysMux (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (eq_L1869_221)
  let eq_L1871_224 := yosysEq false false 1 (BitVec.ofNat 3 5) ((slice inp.io_a 21 3))
  let ternary_L1891_247 := yosysMux (ternary_L1890_246) (BitVec.ofNat 2 1) (eq_L1871_224)
  let eq_L1873_227 := yosysEq false false 1 (BitVec.ofNat 3 6) ((slice inp.io_a 21 3))
  let ternary_L1892_248 := yosysMux (ternary_L1891_247) (BitVec.ofNat 2 1) (eq_L1873_227)
  let so_c53_90_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0 }
  let so_c53_91_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0, io_in_3 := (slice ternary_L1892_248 0 1), io_in_4 := so_c53_90_io_out_1 }
  let so_c53_27_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 21 1), io_in_1 := (slice ternary_L1714_39 19 1), io_in_2 := (slice ternary_L1730_58 17 1), io_in_3 := (slice ternary_L1746_77 15 1), io_in_4 := so_c53_24_io_out_1 }
  let so_c53_28_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 13 1), io_in_1 := (slice ternary_L1778_115 11 1), io_in_2 := (slice ternary_L1794_134 9 1), io_in_3 := (slice ternary_L1810_153 7 1), io_in_4 := so_c53_25_io_out_1 }
  let so_c53_29_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 5 1), io_in_1 := (slice ternary_L1842_191 3 1), io_in_2 := (slice ternary_L1858_210 1 1), io_in_3 := (slice ternary_L1878_232 1 1), io_in_4 := so_c53_26_io_out_1 }
  let so_c32_15_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_27_io_out_2, io_in_1 := so_c53_28_io_out_2, io_in_2 := so_c53_29_io_out_2 }
  let so_c53_90_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_27_io_out_0, io_in_1 := so_c53_28_io_out_0, io_in_2 := so_c53_29_io_out_0, io_in_3 := so_c53_24_io_out_2, io_in_4 := so_c53_89_io_out_1 }
  let so_c22_21_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_25_io_out_2, io_in_1 := so_c53_26_io_out_2 }
  let so_c53_115_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := so_c53_89_io_out_2 }
  let so_c53_116_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := so_c53_90_io_out_2, io_in_3 := so_c22_21_io_out_1, io_in_4 := so_c53_115_io_out_1 }
  let so_c53_115_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_90_io_out_0, io_in_1 := so_c22_21_io_out_0, io_in_2 := so_c53_89_io_out_2, io_in_3 := so_c22_20_io_out_1, io_in_4 := so_c53_114_io_out_1 }
  let so_c22_75_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_116_io_out_0, io_in_1 := so_c53_115_io_out_2 }
  let so_c53_30_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 22 1), io_in_1 := (slice ternary_L1714_39 20 1), io_in_2 := (slice ternary_L1730_58 18 1) }
  let so_c53_33_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 23 1), io_in_1 := (slice ternary_L1714_39 21 1), io_in_2 := (slice ternary_L1730_58 19 1), io_in_3 := (slice ternary_L1746_77 17 1), io_in_4 := so_c53_30_io_out_1 }
  let so_c53_31_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 14 1), io_in_1 := (slice ternary_L1778_115 12 1), io_in_2 := (slice ternary_L1794_134 10 1) }
  let so_c53_34_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 15 1), io_in_1 := (slice ternary_L1778_115 13 1), io_in_2 := (slice ternary_L1794_134 11 1), io_in_3 := (slice ternary_L1810_153 9 1), io_in_4 := so_c53_31_io_out_1 }
  let so_c53_32_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 6 1), io_in_1 := (slice ternary_L1842_191 4 1), io_in_2 := (slice ternary_L1858_210 2 1) }
  let so_c53_35_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 7 1), io_in_1 := (slice ternary_L1842_191 5 1), io_in_2 := (slice ternary_L1858_210 3 1), io_in_3 := (slice ternary_L1874_229 1 1), io_in_4 := so_c53_32_io_out_1 }
  let so_c53_91_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0 }
  let so_c53_92_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0, io_in_3 := (slice ternary_L1892_248 1 1), io_in_4 := so_c53_91_io_out_1 }
  let so_c53_30_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 22 1), io_in_1 := (slice ternary_L1714_39 20 1), io_in_2 := (slice ternary_L1730_58 18 1), io_in_3 := (slice ternary_L1746_77 16 1), io_in_4 := so_c53_27_io_out_1 }
  let so_c53_31_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 14 1), io_in_1 := (slice ternary_L1778_115 12 1), io_in_2 := (slice ternary_L1794_134 10 1), io_in_3 := (slice ternary_L1810_153 8 1), io_in_4 := so_c53_28_io_out_1 }
  let so_c53_32_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 6 1), io_in_1 := (slice ternary_L1842_191 4 1), io_in_2 := (slice ternary_L1858_210 2 1), io_in_3 := (slice ternary_L1874_229 0 1), io_in_4 := so_c53_29_io_out_1 }
  let so_c32_16_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_30_io_out_2, io_in_1 := so_c53_31_io_out_2, io_in_2 := so_c53_32_io_out_2 }
  let so_c53_91_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_30_io_out_0, io_in_1 := so_c53_31_io_out_0, io_in_2 := so_c53_32_io_out_0, io_in_3 := (slice ternary_L1892_248 0 1), io_in_4 := so_c53_90_io_out_1 }
  let so_c32_15_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_27_io_out_2, io_in_1 := so_c53_28_io_out_2, io_in_2 := so_c53_29_io_out_2 }
  let so_c53_116_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := so_c53_90_io_out_2 }
  let so_c53_117_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := so_c53_91_io_out_2, io_in_3 := so_c32_15_io_out_1, io_in_4 := so_c53_116_io_out_1 }
  let so_c53_116_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_91_io_out_0, io_in_1 := so_c32_15_io_out_0, io_in_2 := so_c53_90_io_out_2, io_in_3 := so_c22_21_io_out_1, io_in_4 := so_c53_115_io_out_1 }
  let so_c22_76_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_117_io_out_0, io_in_1 := so_c53_116_io_out_2 }
  let so_c53_33_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 23 1), io_in_1 := (slice ternary_L1714_39 21 1), io_in_2 := (slice ternary_L1730_58 19 1) }
  let so_c53_36_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 24 1), io_in_1 := (slice ternary_L1714_39 22 1), io_in_2 := (slice ternary_L1730_58 20 1), io_in_3 := (slice ternary_L1746_77 18 1), io_in_4 := so_c53_33_io_out_1 }
  let so_c53_34_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 15 1), io_in_1 := (slice ternary_L1778_115 13 1), io_in_2 := (slice ternary_L1794_134 11 1) }
  let so_c53_37_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 16 1), io_in_1 := (slice ternary_L1778_115 14 1), io_in_2 := (slice ternary_L1794_134 12 1), io_in_3 := (slice ternary_L1810_153 10 1), io_in_4 := so_c53_34_io_out_1 }
  let so_c53_35_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 7 1), io_in_1 := (slice ternary_L1842_191 5 1), io_in_2 := (slice ternary_L1858_210 3 1) }
  let so_c53_38_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 8 1), io_in_1 := (slice ternary_L1842_191 6 1), io_in_2 := (slice ternary_L1858_210 4 1), io_in_3 := (slice ternary_L1874_229 2 1), io_in_4 := so_c53_35_io_out_1 }
  let eq_L1883_234 := yosysEq false false 1 (BitVec.ofNat 3 1) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1883_235 := yosysMux (BitVec.ofNat 26 0) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1883_234)
  let eq_L1884_236 := yosysEq false false 1 (BitVec.ofNat 3 2) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1884_237 := yosysMux (ternary_L1883_235) ((BitVec.append ((slice inp.io_b 24 1)) (inp.io_b) : BitVec 26)) (eq_L1884_236)
  let eq_L1885_238 := yosysEq false false 1 (BitVec.ofNat 3 3) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1885_239 := yosysMux (ternary_L1884_237) ((BitVec.append (inp.io_b) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1885_238)
  let eq_L1886_240 := yosysEq false false 1 (BitVec.ofNat 3 4) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1886_241 := yosysMux (ternary_L1885_239) ((BitVec.append ((slice not_L1688_8 0 25)) (BitVec.ofNat 1 0) : BitVec 26)) (eq_L1886_240)
  let eq_L1887_242 := yosysEq false false 1 (BitVec.ofNat 3 5) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1887_243 := yosysMux (ternary_L1886_241) (not_L1688_8) (eq_L1887_242)
  let eq_L1888_244 := yosysEq false false 1 (BitVec.ofNat 3 6) ((BitVec.append ((slice inp.io_a 24 1)) ((slice inp.io_a 23 2)) : BitVec 3))
  let ternary_L1888_245 := yosysMux (ternary_L1887_243) (not_L1688_8) (eq_L1888_244)
  let so_c53_92_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0 }
  let so_c53_93_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0, io_in_3 := (slice ternary_L1888_245 0 1), io_in_4 := so_c53_92_io_out_1 }
  let so_c53_33_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 23 1), io_in_1 := (slice ternary_L1714_39 21 1), io_in_2 := (slice ternary_L1730_58 19 1), io_in_3 := (slice ternary_L1746_77 17 1), io_in_4 := so_c53_30_io_out_1 }
  let so_c53_34_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 15 1), io_in_1 := (slice ternary_L1778_115 13 1), io_in_2 := (slice ternary_L1794_134 11 1), io_in_3 := (slice ternary_L1810_153 9 1), io_in_4 := so_c53_31_io_out_1 }
  let so_c53_35_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 7 1), io_in_1 := (slice ternary_L1842_191 5 1), io_in_2 := (slice ternary_L1858_210 3 1), io_in_3 := (slice ternary_L1874_229 1 1), io_in_4 := so_c53_32_io_out_1 }
  let so_c32_17_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_33_io_out_2, io_in_1 := so_c53_34_io_out_2, io_in_2 := so_c53_35_io_out_2 }
  let so_c53_92_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_33_io_out_0, io_in_1 := so_c53_34_io_out_0, io_in_2 := so_c53_35_io_out_0, io_in_3 := (slice ternary_L1892_248 1 1), io_in_4 := so_c53_91_io_out_1 }
  let so_c32_16_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_30_io_out_2, io_in_1 := so_c53_31_io_out_2, io_in_2 := so_c53_32_io_out_2 }
  let so_c53_117_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := so_c53_91_io_out_2 }
  let so_c53_118_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := so_c53_92_io_out_2, io_in_3 := so_c32_16_io_out_1, io_in_4 := so_c53_117_io_out_1 }
  let so_c53_117_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_92_io_out_0, io_in_1 := so_c32_16_io_out_0, io_in_2 := so_c53_91_io_out_2, io_in_3 := so_c32_15_io_out_1, io_in_4 := so_c53_116_io_out_1 }
  let so_c22_77_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_118_io_out_0, io_in_1 := so_c53_117_io_out_2 }
  let so_c53_36_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 24 1), io_in_1 := (slice ternary_L1714_39 22 1), io_in_2 := (slice ternary_L1730_58 20 1) }
  let so_c53_39_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 23 1), io_in_2 := (slice ternary_L1730_58 21 1), io_in_3 := (slice ternary_L1746_77 19 1), io_in_4 := so_c53_36_io_out_1 }
  let so_c53_37_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 16 1), io_in_1 := (slice ternary_L1778_115 14 1), io_in_2 := (slice ternary_L1794_134 12 1) }
  let so_c53_40_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 17 1), io_in_1 := (slice ternary_L1778_115 15 1), io_in_2 := (slice ternary_L1794_134 13 1), io_in_3 := (slice ternary_L1810_153 11 1), io_in_4 := so_c53_37_io_out_1 }
  let so_c53_38_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 8 1), io_in_1 := (slice ternary_L1842_191 6 1), io_in_2 := (slice ternary_L1858_210 4 1) }
  let so_c53_41_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 9 1), io_in_1 := (slice ternary_L1842_191 7 1), io_in_2 := (slice ternary_L1858_210 5 1), io_in_3 := (slice ternary_L1874_229 3 1), io_in_4 := so_c53_38_io_out_1 }
  let so_c53_93_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0 }
  let so_c53_94_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0, io_in_3 := (slice ternary_L1888_245 1 1), io_in_4 := so_c53_93_io_out_1 }
  let so_c53_36_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 24 1), io_in_1 := (slice ternary_L1714_39 22 1), io_in_2 := (slice ternary_L1730_58 20 1), io_in_3 := (slice ternary_L1746_77 18 1), io_in_4 := so_c53_33_io_out_1 }
  let so_c53_37_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 16 1), io_in_1 := (slice ternary_L1778_115 14 1), io_in_2 := (slice ternary_L1794_134 12 1), io_in_3 := (slice ternary_L1810_153 10 1), io_in_4 := so_c53_34_io_out_1 }
  let so_c53_38_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 8 1), io_in_1 := (slice ternary_L1842_191 6 1), io_in_2 := (slice ternary_L1858_210 4 1), io_in_3 := (slice ternary_L1874_229 2 1), io_in_4 := so_c53_35_io_out_1 }
  let so_c32_18_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_36_io_out_2, io_in_1 := so_c53_37_io_out_2, io_in_2 := so_c53_38_io_out_2 }
  let so_c53_93_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_36_io_out_0, io_in_1 := so_c53_37_io_out_0, io_in_2 := so_c53_38_io_out_0, io_in_3 := (slice ternary_L1888_245 0 1), io_in_4 := so_c53_92_io_out_1 }
  let so_c32_17_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_33_io_out_2, io_in_1 := so_c53_34_io_out_2, io_in_2 := so_c53_35_io_out_2 }
  let so_c53_118_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := so_c53_92_io_out_2 }
  let so_c53_119_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := so_c53_93_io_out_2, io_in_3 := so_c32_17_io_out_1, io_in_4 := so_c53_118_io_out_1 }
  let so_c53_118_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_93_io_out_0, io_in_1 := so_c32_17_io_out_0, io_in_2 := so_c53_92_io_out_2, io_in_3 := so_c32_16_io_out_1, io_in_4 := so_c53_117_io_out_1 }
  let so_c22_78_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_119_io_out_0, io_in_1 := so_c53_118_io_out_2 }
  let so_c53_39_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 23 1), io_in_2 := (slice ternary_L1730_58 21 1) }
  let so_c53_42_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 24 1), io_in_2 := (slice ternary_L1730_58 22 1), io_in_3 := (slice ternary_L1746_77 20 1), io_in_4 := so_c53_39_io_out_1 }
  let so_c53_40_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 17 1), io_in_1 := (slice ternary_L1778_115 15 1), io_in_2 := (slice ternary_L1794_134 13 1) }
  let so_c53_43_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 18 1), io_in_1 := (slice ternary_L1778_115 16 1), io_in_2 := (slice ternary_L1794_134 14 1), io_in_3 := (slice ternary_L1810_153 12 1), io_in_4 := so_c53_40_io_out_1 }
  let so_c53_41_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 9 1), io_in_1 := (slice ternary_L1842_191 7 1), io_in_2 := (slice ternary_L1858_210 5 1) }
  let so_c53_44_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 10 1), io_in_1 := (slice ternary_L1842_191 8 1), io_in_2 := (slice ternary_L1858_210 6 1), io_in_3 := (slice ternary_L1874_229 4 1), io_in_4 := so_c53_41_io_out_1 }
  let so_c53_94_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0 }
  let so_c53_95_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0, io_in_3 := (slice ternary_L1888_245 2 1), io_in_4 := so_c53_94_io_out_1 }
  let so_c53_39_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 23 1), io_in_2 := (slice ternary_L1730_58 21 1), io_in_3 := (slice ternary_L1746_77 19 1), io_in_4 := so_c53_36_io_out_1 }
  let so_c53_40_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 17 1), io_in_1 := (slice ternary_L1778_115 15 1), io_in_2 := (slice ternary_L1794_134 13 1), io_in_3 := (slice ternary_L1810_153 11 1), io_in_4 := so_c53_37_io_out_1 }
  let so_c53_41_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 9 1), io_in_1 := (slice ternary_L1842_191 7 1), io_in_2 := (slice ternary_L1858_210 5 1), io_in_3 := (slice ternary_L1874_229 3 1), io_in_4 := so_c53_38_io_out_1 }
  let so_c32_19_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_39_io_out_2, io_in_1 := so_c53_40_io_out_2, io_in_2 := so_c53_41_io_out_2 }
  let so_c53_94_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_39_io_out_0, io_in_1 := so_c53_40_io_out_0, io_in_2 := so_c53_41_io_out_0, io_in_3 := (slice ternary_L1888_245 1 1), io_in_4 := so_c53_93_io_out_1 }
  let so_c32_18_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_36_io_out_2, io_in_1 := so_c53_37_io_out_2, io_in_2 := so_c53_38_io_out_2 }
  let so_c53_119_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := so_c53_93_io_out_2 }
  let so_c53_120_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := so_c53_94_io_out_2, io_in_3 := so_c32_18_io_out_1, io_in_4 := so_c53_119_io_out_1 }
  let so_c53_119_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_94_io_out_0, io_in_1 := so_c32_18_io_out_0, io_in_2 := so_c53_93_io_out_2, io_in_3 := so_c32_17_io_out_1, io_in_4 := so_c53_118_io_out_1 }
  let so_c22_79_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_120_io_out_0, io_in_1 := so_c53_119_io_out_2 }
  let so_c53_42_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 24 1), io_in_2 := (slice ternary_L1730_58 22 1) }
  let so_c53_45_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 25 1), io_in_2 := (slice ternary_L1730_58 23 1), io_in_3 := (slice ternary_L1746_77 21 1), io_in_4 := so_c53_42_io_out_1 }
  let so_c53_43_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 18 1), io_in_1 := (slice ternary_L1778_115 16 1), io_in_2 := (slice ternary_L1794_134 14 1) }
  let so_c53_46_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 19 1), io_in_1 := (slice ternary_L1778_115 17 1), io_in_2 := (slice ternary_L1794_134 15 1), io_in_3 := (slice ternary_L1810_153 13 1), io_in_4 := so_c53_43_io_out_1 }
  let so_c53_44_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 10 1), io_in_1 := (slice ternary_L1842_191 8 1), io_in_2 := (slice ternary_L1858_210 6 1) }
  let so_c53_47_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 11 1), io_in_1 := (slice ternary_L1842_191 9 1), io_in_2 := (slice ternary_L1858_210 7 1), io_in_3 := (slice ternary_L1874_229 5 1), io_in_4 := so_c53_44_io_out_1 }
  let so_c53_95_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0 }
  let so_c53_96_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0, io_in_3 := (slice ternary_L1888_245 3 1), io_in_4 := so_c53_95_io_out_1 }
  let so_c53_42_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 24 1), io_in_2 := (slice ternary_L1730_58 22 1), io_in_3 := (slice ternary_L1746_77 20 1), io_in_4 := so_c53_39_io_out_1 }
  let so_c53_43_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 18 1), io_in_1 := (slice ternary_L1778_115 16 1), io_in_2 := (slice ternary_L1794_134 14 1), io_in_3 := (slice ternary_L1810_153 12 1), io_in_4 := so_c53_40_io_out_1 }
  let so_c53_44_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 10 1), io_in_1 := (slice ternary_L1842_191 8 1), io_in_2 := (slice ternary_L1858_210 6 1), io_in_3 := (slice ternary_L1874_229 4 1), io_in_4 := so_c53_41_io_out_1 }
  let so_c32_20_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_42_io_out_2, io_in_1 := so_c53_43_io_out_2, io_in_2 := so_c53_44_io_out_2 }
  let so_c53_95_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_42_io_out_0, io_in_1 := so_c53_43_io_out_0, io_in_2 := so_c53_44_io_out_0, io_in_3 := (slice ternary_L1888_245 2 1), io_in_4 := so_c53_94_io_out_1 }
  let so_c32_19_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_39_io_out_2, io_in_1 := so_c53_40_io_out_2, io_in_2 := so_c53_41_io_out_2 }
  let so_c53_120_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := so_c53_94_io_out_2 }
  let so_c53_121_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := so_c53_95_io_out_2, io_in_3 := so_c32_19_io_out_1, io_in_4 := so_c53_120_io_out_1 }
  let so_c53_120_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_95_io_out_0, io_in_1 := so_c32_19_io_out_0, io_in_2 := so_c53_94_io_out_2, io_in_3 := so_c32_18_io_out_1, io_in_4 := so_c53_119_io_out_1 }
  let so_c22_80_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_121_io_out_0, io_in_1 := so_c53_120_io_out_2 }
  let not_L1703_24 := yosysNot false 1 ((slice ternary_L1701_23 25 1))
  let not_L1719_43 := yosysNot false 1 ((slice ternary_L1714_39 25 1))
  let so_c53_45_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 25 1), io_in_2 := (slice ternary_L1730_58 23 1) }
  let so_c53_48_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1703_24, io_in_1 := not_L1719_43, io_in_2 := (slice ternary_L1730_58 24 1), io_in_3 := (slice ternary_L1746_77 22 1), io_in_4 := so_c53_45_io_out_1 }
  let so_c53_46_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 19 1), io_in_1 := (slice ternary_L1778_115 17 1), io_in_2 := (slice ternary_L1794_134 15 1) }
  let so_c53_49_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1762_96 20 1), io_in_1 := (slice ternary_L1778_115 18 1), io_in_2 := (slice ternary_L1794_134 16 1), io_in_3 := (slice ternary_L1810_153 14 1), io_in_4 := so_c53_46_io_out_1 }
  let so_c53_47_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 11 1), io_in_1 := (slice ternary_L1842_191 9 1), io_in_2 := (slice ternary_L1858_210 7 1) }
  let so_c53_50_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 12 1), io_in_1 := (slice ternary_L1842_191 10 1), io_in_2 := (slice ternary_L1858_210 8 1), io_in_3 := (slice ternary_L1874_229 6 1), io_in_4 := so_c53_47_io_out_1 }
  let so_c53_96_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0 }
  let so_c53_97_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0, io_in_3 := (slice ternary_L1888_245 4 1), io_in_4 := so_c53_96_io_out_1 }
  let so_c53_45_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1701_23 25 1), io_in_1 := (slice ternary_L1714_39 25 1), io_in_2 := (slice ternary_L1730_58 23 1), io_in_3 := (slice ternary_L1746_77 21 1), io_in_4 := so_c53_42_io_out_1 }
  let so_c53_46_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 19 1), io_in_1 := (slice ternary_L1778_115 17 1), io_in_2 := (slice ternary_L1794_134 15 1), io_in_3 := (slice ternary_L1810_153 13 1), io_in_4 := so_c53_43_io_out_1 }
  let so_c53_47_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 11 1), io_in_1 := (slice ternary_L1842_191 9 1), io_in_2 := (slice ternary_L1858_210 7 1), io_in_3 := (slice ternary_L1874_229 5 1), io_in_4 := so_c53_44_io_out_1 }
  let so_c32_21_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_45_io_out_2, io_in_1 := so_c53_46_io_out_2, io_in_2 := so_c53_47_io_out_2 }
  let so_c53_96_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_45_io_out_0, io_in_1 := so_c53_46_io_out_0, io_in_2 := so_c53_47_io_out_0, io_in_3 := (slice ternary_L1888_245 3 1), io_in_4 := so_c53_95_io_out_1 }
  let so_c32_20_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_42_io_out_2, io_in_1 := so_c53_43_io_out_2, io_in_2 := so_c53_44_io_out_2 }
  let so_c53_121_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := so_c53_95_io_out_2 }
  let so_c53_122_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := so_c53_96_io_out_2, io_in_3 := so_c32_20_io_out_1, io_in_4 := so_c53_121_io_out_1 }
  let so_c53_121_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_96_io_out_0, io_in_1 := so_c32_20_io_out_0, io_in_2 := so_c53_95_io_out_2, io_in_3 := so_c32_19_io_out_1, io_in_4 := so_c53_120_io_out_1 }
  let so_c22_81_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_122_io_out_0, io_in_1 := so_c53_121_io_out_2 }
  let so_c53_48_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1703_24, io_in_1 := not_L1719_43, io_in_2 := (slice ternary_L1730_58 24 1) }
  let so_c53_51_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1730_58 25 1), io_in_2 := (slice ternary_L1746_77 23 1), io_in_3 := (slice ternary_L1762_96 21 1), io_in_4 := so_c53_48_io_out_1 }
  let so_c53_49_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1762_96 20 1), io_in_1 := (slice ternary_L1778_115 18 1), io_in_2 := (slice ternary_L1794_134 16 1) }
  let so_c53_52_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1778_115 19 1), io_in_1 := (slice ternary_L1794_134 17 1), io_in_2 := (slice ternary_L1810_153 15 1), io_in_3 := (slice ternary_L1826_172 13 1), io_in_4 := so_c53_49_io_out_1 }
  let so_c53_50_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 12 1), io_in_1 := (slice ternary_L1842_191 10 1), io_in_2 := (slice ternary_L1858_210 8 1) }
  let so_c53_53_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1842_191 11 1), io_in_1 := (slice ternary_L1858_210 9 1), io_in_2 := (slice ternary_L1874_229 7 1), io_in_3 := (slice ternary_L1888_245 5 1), io_in_4 := so_c53_50_io_out_1 }
  let so_c53_48_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1703_24, io_in_1 := not_L1719_43, io_in_2 := (slice ternary_L1730_58 24 1), io_in_3 := (slice ternary_L1746_77 22 1), io_in_4 := so_c53_45_io_out_1 }
  let so_c53_97_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0 }
  let so_c53_98_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0, io_in_3 := so_c53_48_io_out_2, io_in_4 := so_c53_97_io_out_1 }
  let so_c53_49_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1762_96 20 1), io_in_1 := (slice ternary_L1778_115 18 1), io_in_2 := (slice ternary_L1794_134 16 1), io_in_3 := (slice ternary_L1810_153 14 1), io_in_4 := so_c53_46_io_out_1 }
  let so_c53_50_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 12 1), io_in_1 := (slice ternary_L1842_191 10 1), io_in_2 := (slice ternary_L1858_210 8 1), io_in_3 := (slice ternary_L1874_229 6 1), io_in_4 := so_c53_47_io_out_1 }
  let so_c22_22_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_49_io_out_2, io_in_1 := so_c53_50_io_out_2 }
  let so_c53_97_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_48_io_out_0, io_in_1 := so_c53_49_io_out_0, io_in_2 := so_c53_50_io_out_0, io_in_3 := (slice ternary_L1888_245 4 1), io_in_4 := so_c53_96_io_out_1 }
  let so_c32_21_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_45_io_out_2, io_in_1 := so_c53_46_io_out_2, io_in_2 := so_c53_47_io_out_2 }
  let so_c53_122_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := so_c53_96_io_out_2 }
  let so_c53_123_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := so_c53_97_io_out_2, io_in_3 := so_c32_21_io_out_1, io_in_4 := so_c53_122_io_out_1 }
  let so_c53_122_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_97_io_out_0, io_in_1 := so_c32_21_io_out_0, io_in_2 := so_c53_96_io_out_2, io_in_3 := so_c32_20_io_out_1, io_in_4 := so_c53_121_io_out_1 }
  let so_c22_82_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_123_io_out_0, io_in_1 := so_c53_122_io_out_2 }
  let not_L1735_62 := yosysNot false 1 ((slice ternary_L1730_58 25 1))
  let so_c53_51_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1730_58 25 1), io_in_2 := (slice ternary_L1746_77 23 1) }
  let so_c53_54_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1735_62, io_in_1 := (slice ternary_L1746_77 24 1), io_in_2 := (slice ternary_L1762_96 22 1), io_in_3 := (slice ternary_L1778_115 20 1), io_in_4 := so_c53_51_io_out_1 }
  let so_c53_52_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1778_115 19 1), io_in_1 := (slice ternary_L1794_134 17 1), io_in_2 := (slice ternary_L1810_153 15 1) }
  let so_c53_55_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1794_134 18 1), io_in_1 := (slice ternary_L1810_153 16 1), io_in_2 := (slice ternary_L1826_172 14 1), io_in_3 := (slice ternary_L1842_191 12 1), io_in_4 := so_c53_52_io_out_1 }
  let so_c32_6_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1858_210 10 1), io_in_1 := (slice ternary_L1874_229 8 1), io_in_2 := (slice ternary_L1888_245 6 1) }
  let so_c53_53_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1842_191 11 1), io_in_1 := (slice ternary_L1858_210 9 1), io_in_2 := (slice ternary_L1874_229 7 1) }
  let so_c53_98_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0 }
  let so_c53_99_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0, io_in_3 := so_c53_53_io_out_1, io_in_4 := so_c53_98_io_out_1 }
  let so_c53_51_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1730_58 25 1), io_in_2 := (slice ternary_L1746_77 23 1), io_in_3 := (slice ternary_L1762_96 21 1), io_in_4 := so_c53_48_io_out_1 }
  let so_c53_52_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1778_115 19 1), io_in_1 := (slice ternary_L1794_134 17 1), io_in_2 := (slice ternary_L1810_153 15 1), io_in_3 := (slice ternary_L1826_172 13 1), io_in_4 := so_c53_49_io_out_1 }
  let so_c53_53_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1842_191 11 1), io_in_1 := (slice ternary_L1858_210 9 1), io_in_2 := (slice ternary_L1874_229 7 1), io_in_3 := (slice ternary_L1888_245 5 1), io_in_4 := so_c53_50_io_out_1 }
  let so_c32_22_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_51_io_out_2, io_in_1 := so_c53_52_io_out_2, io_in_2 := so_c53_53_io_out_2 }
  let so_c53_98_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_51_io_out_0, io_in_1 := so_c53_52_io_out_0, io_in_2 := so_c53_53_io_out_0, io_in_3 := so_c53_48_io_out_2, io_in_4 := so_c53_97_io_out_1 }
  let so_c22_22_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_49_io_out_2, io_in_1 := so_c53_50_io_out_2 }
  let so_c53_123_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := so_c53_97_io_out_2 }
  let so_c53_124_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := so_c53_98_io_out_2, io_in_3 := so_c22_22_io_out_1, io_in_4 := so_c53_123_io_out_1 }
  let so_c53_123_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_98_io_out_0, io_in_1 := so_c22_22_io_out_0, io_in_2 := so_c53_97_io_out_2, io_in_3 := so_c32_21_io_out_1, io_in_4 := so_c53_122_io_out_1 }
  let so_c22_83_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_124_io_out_0, io_in_1 := so_c53_123_io_out_2 }
  let so_c53_54_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1735_62, io_in_1 := (slice ternary_L1746_77 24 1), io_in_2 := (slice ternary_L1762_96 22 1) }
  let so_c53_56_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1746_77 25 1), io_in_2 := (slice ternary_L1762_96 23 1), io_in_3 := (slice ternary_L1778_115 21 1), io_in_4 := so_c53_54_io_out_1 }
  let so_c53_55_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1794_134 18 1), io_in_1 := (slice ternary_L1810_153 16 1), io_in_2 := (slice ternary_L1826_172 14 1) }
  let so_c53_57_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1794_134 19 1), io_in_1 := (slice ternary_L1810_153 17 1), io_in_2 := (slice ternary_L1826_172 15 1), io_in_3 := (slice ternary_L1842_191 13 1), io_in_4 := so_c53_55_io_out_1 }
  let so_c32_7_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1858_210 11 1), io_in_1 := (slice ternary_L1874_229 9 1), io_in_2 := (slice ternary_L1888_245 7 1) }
  let so_c53_54_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1735_62, io_in_1 := (slice ternary_L1746_77 24 1), io_in_2 := (slice ternary_L1762_96 22 1), io_in_3 := (slice ternary_L1778_115 20 1), io_in_4 := so_c53_51_io_out_1 }
  let so_c53_99_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0 }
  let so_c53_100_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0, io_in_3 := so_c53_54_io_out_2, io_in_4 := so_c53_99_io_out_1 }
  let so_c53_55_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1794_134 18 1), io_in_1 := (slice ternary_L1810_153 16 1), io_in_2 := (slice ternary_L1826_172 14 1), io_in_3 := (slice ternary_L1842_191 12 1), io_in_4 := so_c53_52_io_out_1 }
  let so_c32_6_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1858_210 10 1), io_in_1 := (slice ternary_L1874_229 8 1), io_in_2 := (slice ternary_L1888_245 6 1) }
  let so_c22_23_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_55_io_out_2, io_in_1 := so_c32_6_io_out_1 }
  let so_c53_99_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_54_io_out_0, io_in_1 := so_c53_55_io_out_0, io_in_2 := so_c32_6_io_out_0, io_in_3 := so_c53_53_io_out_1, io_in_4 := so_c53_98_io_out_1 }
  let so_c32_22_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_51_io_out_2, io_in_1 := so_c53_52_io_out_2, io_in_2 := so_c53_53_io_out_2 }
  let so_c53_124_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := so_c53_98_io_out_2 }
  let so_c53_125_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := so_c53_99_io_out_2, io_in_3 := so_c32_22_io_out_1, io_in_4 := so_c53_124_io_out_1 }
  let so_c53_124_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_99_io_out_0, io_in_1 := so_c32_22_io_out_0, io_in_2 := so_c53_98_io_out_2, io_in_3 := so_c22_22_io_out_1, io_in_4 := so_c53_123_io_out_1 }
  let so_c22_84_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_125_io_out_0, io_in_1 := so_c53_124_io_out_2 }
  let not_L1751_81 := yosysNot false 1 ((slice ternary_L1746_77 25 1))
  let so_c53_56_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1746_77 25 1), io_in_2 := (slice ternary_L1762_96 23 1) }
  let so_c53_58_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1751_81, io_in_1 := (slice ternary_L1762_96 24 1), io_in_2 := (slice ternary_L1778_115 22 1), io_in_3 := (slice ternary_L1794_134 20 1), io_in_4 := so_c53_56_io_out_1 }
  let so_c53_57_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1794_134 19 1), io_in_1 := (slice ternary_L1810_153 17 1), io_in_2 := (slice ternary_L1826_172 15 1) }
  let so_c53_59_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1810_153 18 1), io_in_1 := (slice ternary_L1826_172 16 1), io_in_2 := (slice ternary_L1842_191 14 1), io_in_3 := (slice ternary_L1858_210 12 1), io_in_4 := so_c53_57_io_out_1 }
  let so_c22_6_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1874_229 10 1), io_in_1 := (slice ternary_L1888_245 8 1) }
  let so_c53_56_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1746_77 25 1), io_in_2 := (slice ternary_L1762_96 23 1), io_in_3 := (slice ternary_L1778_115 21 1), io_in_4 := so_c53_54_io_out_1 }
  let so_c53_100_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0 }
  let so_c53_101_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0, io_in_3 := so_c53_56_io_out_2, io_in_4 := so_c53_100_io_out_1 }
  let so_c53_57_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1794_134 19 1), io_in_1 := (slice ternary_L1810_153 17 1), io_in_2 := (slice ternary_L1826_172 15 1), io_in_3 := (slice ternary_L1842_191 13 1), io_in_4 := so_c53_55_io_out_1 }
  let so_c32_7_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1858_210 11 1), io_in_1 := (slice ternary_L1874_229 9 1), io_in_2 := (slice ternary_L1888_245 7 1) }
  let so_c22_24_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_57_io_out_2, io_in_1 := so_c32_7_io_out_1 }
  let so_c53_100_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_56_io_out_0, io_in_1 := so_c53_57_io_out_0, io_in_2 := so_c32_7_io_out_0, io_in_3 := so_c53_54_io_out_2, io_in_4 := so_c53_99_io_out_1 }
  let so_c22_23_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_55_io_out_2, io_in_1 := so_c32_6_io_out_1 }
  let so_c53_125_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := so_c53_99_io_out_2 }
  let so_c53_126_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := so_c53_100_io_out_2, io_in_3 := so_c22_23_io_out_1, io_in_4 := so_c53_125_io_out_1 }
  let so_c53_125_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_100_io_out_0, io_in_1 := so_c22_23_io_out_0, io_in_2 := so_c53_99_io_out_2, io_in_3 := so_c32_22_io_out_1, io_in_4 := so_c53_124_io_out_1 }
  let so_c22_85_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_126_io_out_0, io_in_1 := so_c53_125_io_out_2 }
  let so_c53_58_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1751_81, io_in_1 := (slice ternary_L1762_96 24 1), io_in_2 := (slice ternary_L1778_115 22 1) }
  let so_c53_60_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1762_96 25 1), io_in_2 := (slice ternary_L1778_115 23 1), io_in_3 := (slice ternary_L1794_134 21 1), io_in_4 := so_c53_58_io_out_1 }
  let so_c53_59_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1810_153 18 1), io_in_1 := (slice ternary_L1826_172 16 1), io_in_2 := (slice ternary_L1842_191 14 1) }
  let so_c53_61_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1810_153 19 1), io_in_1 := (slice ternary_L1826_172 17 1), io_in_2 := (slice ternary_L1842_191 15 1), io_in_3 := (slice ternary_L1858_210 13 1), io_in_4 := so_c53_59_io_out_1 }
  let so_c22_7_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1874_229 11 1), io_in_1 := (slice ternary_L1888_245 9 1) }
  let so_c53_58_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1751_81, io_in_1 := (slice ternary_L1762_96 24 1), io_in_2 := (slice ternary_L1778_115 22 1), io_in_3 := (slice ternary_L1794_134 20 1), io_in_4 := so_c53_56_io_out_1 }
  let so_c53_101_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0 }
  let so_c53_102_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0, io_in_3 := so_c53_58_io_out_2, io_in_4 := so_c53_101_io_out_1 }
  let so_c53_59_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1810_153 18 1), io_in_1 := (slice ternary_L1826_172 16 1), io_in_2 := (slice ternary_L1842_191 14 1), io_in_3 := (slice ternary_L1858_210 12 1), io_in_4 := so_c53_57_io_out_1 }
  let so_c22_6_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1874_229 10 1), io_in_1 := (slice ternary_L1888_245 8 1) }
  let so_c22_25_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_59_io_out_2, io_in_1 := so_c22_6_io_out_1 }
  let so_c53_101_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_58_io_out_0, io_in_1 := so_c53_59_io_out_0, io_in_2 := so_c22_6_io_out_0, io_in_3 := so_c53_56_io_out_2, io_in_4 := so_c53_100_io_out_1 }
  let so_c22_24_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_57_io_out_2, io_in_1 := so_c32_7_io_out_1 }
  let so_c53_126_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := so_c53_100_io_out_2 }
  let so_c53_127_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := so_c53_101_io_out_2, io_in_3 := so_c22_24_io_out_1, io_in_4 := so_c53_126_io_out_1 }
  let so_c53_126_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_101_io_out_0, io_in_1 := so_c22_24_io_out_0, io_in_2 := so_c53_100_io_out_2, io_in_3 := so_c22_23_io_out_1, io_in_4 := so_c53_125_io_out_1 }
  let so_c22_86_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_127_io_out_0, io_in_1 := so_c53_126_io_out_2 }
  let not_L1767_100 := yosysNot false 1 ((slice ternary_L1762_96 25 1))
  let so_c53_60_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1762_96 25 1), io_in_2 := (slice ternary_L1778_115 23 1) }
  let so_c53_62_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1767_100, io_in_1 := (slice ternary_L1778_115 24 1), io_in_2 := (slice ternary_L1794_134 22 1), io_in_3 := (slice ternary_L1810_153 20 1), io_in_4 := so_c53_60_io_out_1 }
  let so_c53_61_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1810_153 19 1), io_in_1 := (slice ternary_L1826_172 17 1), io_in_2 := (slice ternary_L1842_191 15 1) }
  let so_c53_63_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 18 1), io_in_1 := (slice ternary_L1842_191 16 1), io_in_2 := (slice ternary_L1858_210 14 1), io_in_3 := (slice ternary_L1874_229 12 1), io_in_4 := so_c53_61_io_out_1 }
  let so_c53_60_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1762_96 25 1), io_in_2 := (slice ternary_L1778_115 23 1), io_in_3 := (slice ternary_L1794_134 21 1), io_in_4 := so_c53_58_io_out_1 }
  let so_c53_102_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0 }
  let so_c53_103_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := (slice ternary_L1888_245 10 1), io_in_3 := so_c53_60_io_out_2, io_in_4 := so_c53_102_io_out_1 }
  let so_c53_61_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1810_153 19 1), io_in_1 := (slice ternary_L1826_172 17 1), io_in_2 := (slice ternary_L1842_191 15 1), io_in_3 := (slice ternary_L1858_210 13 1), io_in_4 := so_c53_59_io_out_1 }
  let so_c22_7_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1874_229 11 1), io_in_1 := (slice ternary_L1888_245 9 1) }
  let so_c22_26_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_61_io_out_2, io_in_1 := so_c22_7_io_out_1 }
  let so_c53_102_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_60_io_out_0, io_in_1 := so_c53_61_io_out_0, io_in_2 := so_c22_7_io_out_0, io_in_3 := so_c53_58_io_out_2, io_in_4 := so_c53_101_io_out_1 }
  let so_c22_25_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_59_io_out_2, io_in_1 := so_c22_6_io_out_1 }
  let so_c53_127_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := so_c53_101_io_out_2 }
  let so_c53_128_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := so_c53_102_io_out_2, io_in_3 := so_c22_25_io_out_1, io_in_4 := so_c53_127_io_out_1 }
  let so_c53_127_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_102_io_out_0, io_in_1 := so_c22_25_io_out_0, io_in_2 := so_c53_101_io_out_2, io_in_3 := so_c22_24_io_out_1, io_in_4 := so_c53_126_io_out_1 }
  let so_c22_87_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_128_io_out_0, io_in_1 := so_c53_127_io_out_2 }
  let so_c53_62_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1767_100, io_in_1 := (slice ternary_L1778_115 24 1), io_in_2 := (slice ternary_L1794_134 22 1) }
  let so_c53_64_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1778_115 25 1), io_in_2 := (slice ternary_L1794_134 23 1), io_in_3 := (slice ternary_L1810_153 21 1), io_in_4 := so_c53_62_io_out_1 }
  let so_c53_63_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 18 1), io_in_1 := (slice ternary_L1842_191 16 1), io_in_2 := (slice ternary_L1858_210 14 1) }
  let so_c53_65_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1826_172 19 1), io_in_1 := (slice ternary_L1842_191 17 1), io_in_2 := (slice ternary_L1858_210 15 1), io_in_3 := (slice ternary_L1874_229 13 1), io_in_4 := so_c53_63_io_out_1 }
  let so_c53_62_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1767_100, io_in_1 := (slice ternary_L1778_115 24 1), io_in_2 := (slice ternary_L1794_134 22 1), io_in_3 := (slice ternary_L1810_153 20 1), io_in_4 := so_c53_60_io_out_1 }
  let so_c53_103_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := (slice ternary_L1888_245 10 1) }
  let so_c53_104_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := (slice ternary_L1888_245 11 1), io_in_3 := so_c53_62_io_out_2, io_in_4 := so_c53_103_io_out_1 }
  let so_c53_63_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 18 1), io_in_1 := (slice ternary_L1842_191 16 1), io_in_2 := (slice ternary_L1858_210 14 1), io_in_3 := (slice ternary_L1874_229 12 1), io_in_4 := so_c53_61_io_out_1 }
  let so_c53_103_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_62_io_out_0, io_in_1 := so_c53_63_io_out_0, io_in_2 := (slice ternary_L1888_245 10 1), io_in_3 := so_c53_60_io_out_2, io_in_4 := so_c53_102_io_out_1 }
  let so_c22_26_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_61_io_out_2, io_in_1 := so_c22_7_io_out_1 }
  let so_c53_128_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := so_c53_102_io_out_2 }
  let so_c53_129_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := so_c53_63_io_out_2, io_in_2 := so_c53_103_io_out_2, io_in_3 := so_c22_26_io_out_1, io_in_4 := so_c53_128_io_out_1 }
  let so_c53_128_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_103_io_out_0, io_in_1 := so_c22_26_io_out_0, io_in_2 := so_c53_102_io_out_2, io_in_3 := so_c22_25_io_out_1, io_in_4 := so_c53_127_io_out_1 }
  let so_c22_88_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_129_io_out_0, io_in_1 := so_c53_128_io_out_2 }
  let not_L1783_119 := yosysNot false 1 ((slice ternary_L1778_115 25 1))
  let so_c53_64_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1778_115 25 1), io_in_2 := (slice ternary_L1794_134 23 1) }
  let so_c53_66_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1783_119, io_in_1 := (slice ternary_L1794_134 24 1), io_in_2 := (slice ternary_L1810_153 22 1), io_in_3 := (slice ternary_L1826_172 20 1), io_in_4 := so_c53_64_io_out_1 }
  let so_c53_65_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1826_172 19 1), io_in_1 := (slice ternary_L1842_191 17 1), io_in_2 := (slice ternary_L1858_210 15 1) }
  let so_c53_67_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1842_191 18 1), io_in_1 := (slice ternary_L1858_210 16 1), io_in_2 := (slice ternary_L1874_229 14 1), io_in_3 := (slice ternary_L1888_245 12 1), io_in_4 := so_c53_65_io_out_1 }
  let so_c53_64_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1778_115 25 1), io_in_2 := (slice ternary_L1794_134 23 1), io_in_3 := (slice ternary_L1810_153 21 1), io_in_4 := so_c53_62_io_out_1 }
  let so_c53_65_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1826_172 19 1), io_in_1 := (slice ternary_L1842_191 17 1), io_in_2 := (slice ternary_L1858_210 15 1), io_in_3 := (slice ternary_L1874_229 13 1), io_in_4 := so_c53_63_io_out_1 }
  let so_c53_104_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := (slice ternary_L1888_245 11 1) }
  let so_c53_105_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := so_c53_64_io_out_2, io_in_3 := so_c53_65_io_out_2, io_in_4 := so_c53_104_io_out_1 }
  let so_c53_104_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_64_io_out_0, io_in_1 := so_c53_65_io_out_0, io_in_2 := (slice ternary_L1888_245 11 1), io_in_3 := so_c53_62_io_out_2, io_in_4 := so_c53_103_io_out_1 }
  let so_c22_44_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_105_io_out_0, io_in_1 := so_c53_104_io_out_2 }
  let so_c53_129_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := so_c53_63_io_out_2, io_in_2 := so_c53_103_io_out_2 }
  let so_c53_129_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_104_io_out_0, io_in_1 := so_c53_63_io_out_2, io_in_2 := so_c53_103_io_out_2, io_in_3 := so_c22_26_io_out_1, io_in_4 := so_c53_128_io_out_1 }
  let so_c32_31_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c22_44_io_out_0, io_in_1 := so_c53_129_io_out_1, io_in_2 := so_c53_129_io_out_2 }
  let so_c53_66_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1783_119, io_in_1 := (slice ternary_L1794_134 24 1), io_in_2 := (slice ternary_L1810_153 22 1) }
  let so_c53_68_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1794_134 25 1), io_in_2 := (slice ternary_L1810_153 23 1), io_in_3 := (slice ternary_L1826_172 21 1), io_in_4 := so_c53_66_io_out_1 }
  let so_c53_67_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1842_191 18 1), io_in_1 := (slice ternary_L1858_210 16 1), io_in_2 := (slice ternary_L1874_229 14 1) }
  let so_c53_69_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := (slice ternary_L1842_191 19 1), io_in_1 := (slice ternary_L1858_210 17 1), io_in_2 := (slice ternary_L1874_229 15 1), io_in_3 := (slice ternary_L1888_245 13 1), io_in_4 := so_c53_67_io_out_1 }
  let so_c53_66_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1783_119, io_in_1 := (slice ternary_L1794_134 24 1), io_in_2 := (slice ternary_L1810_153 22 1), io_in_3 := (slice ternary_L1826_172 20 1), io_in_4 := so_c53_64_io_out_1 }
  let so_c53_67_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1842_191 18 1), io_in_1 := (slice ternary_L1858_210 16 1), io_in_2 := (slice ternary_L1874_229 14 1), io_in_3 := (slice ternary_L1888_245 12 1), io_in_4 := so_c53_65_io_out_1 }
  let so_c53_105_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := so_c53_64_io_out_2 }
  let so_c53_106_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := so_c53_66_io_out_2, io_in_3 := so_c53_67_io_out_2, io_in_4 := so_c53_105_io_out_1 }
  let so_c53_105_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_66_io_out_0, io_in_1 := so_c53_67_io_out_0, io_in_2 := so_c53_64_io_out_2, io_in_3 := so_c53_65_io_out_2, io_in_4 := so_c53_104_io_out_1 }
  let so_c22_45_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_106_io_out_0, io_in_1 := so_c53_105_io_out_2 }
  let so_c22_44_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_105_io_out_0, io_in_1 := so_c53_104_io_out_2 }
  let so_c22_89_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_45_io_out_0, io_in_1 := so_c22_44_io_out_1 }
  let not_L1799_138 := yosysNot false 1 ((slice ternary_L1794_134 25 1))
  let so_c53_68_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1794_134 25 1), io_in_2 := (slice ternary_L1810_153 23 1) }
  let so_c53_70_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1799_138, io_in_1 := (slice ternary_L1810_153 24 1), io_in_2 := (slice ternary_L1826_172 22 1), io_in_3 := (slice ternary_L1842_191 20 1), io_in_4 := so_c53_68_io_out_1 }
  let so_c32_8_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1858_210 18 1), io_in_1 := (slice ternary_L1874_229 16 1), io_in_2 := (slice ternary_L1888_245 14 1) }
  let so_c53_69_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := (slice ternary_L1842_191 19 1), io_in_1 := (slice ternary_L1858_210 17 1), io_in_2 := (slice ternary_L1874_229 15 1) }
  let so_c53_68_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1794_134 25 1), io_in_2 := (slice ternary_L1810_153 23 1), io_in_3 := (slice ternary_L1826_172 21 1), io_in_4 := so_c53_66_io_out_1 }
  let so_c53_106_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := so_c53_66_io_out_2 }
  let so_c53_107_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := so_c53_69_io_out_1, io_in_3 := so_c53_68_io_out_2, io_in_4 := so_c53_106_io_out_1 }
  let so_c53_69_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := (slice ternary_L1842_191 19 1), io_in_1 := (slice ternary_L1858_210 17 1), io_in_2 := (slice ternary_L1874_229 15 1), io_in_3 := (slice ternary_L1888_245 13 1), io_in_4 := so_c53_67_io_out_1 }
  let so_c53_106_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_68_io_out_0, io_in_1 := so_c53_69_io_out_0, io_in_2 := so_c53_66_io_out_2, io_in_3 := so_c53_67_io_out_2, io_in_4 := so_c53_105_io_out_1 }
  let so_c32_29_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_107_io_out_0, io_in_1 := so_c53_69_io_out_2, io_in_2 := so_c53_106_io_out_2 }
  let so_c22_45_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_106_io_out_0, io_in_1 := so_c53_105_io_out_2 }
  let so_c22_90_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_29_io_out_0, io_in_1 := so_c22_45_io_out_1 }
  let so_c53_70_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1799_138, io_in_1 := (slice ternary_L1810_153 24 1), io_in_2 := (slice ternary_L1826_172 22 1) }
  let so_c53_71_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1810_153 25 1), io_in_2 := (slice ternary_L1826_172 23 1), io_in_3 := (slice ternary_L1842_191 21 1), io_in_4 := so_c53_70_io_out_1 }
  let so_c32_9_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := (slice ternary_L1858_210 19 1), io_in_1 := (slice ternary_L1874_229 17 1), io_in_2 := (slice ternary_L1888_245 15 1) }
  let so_c53_70_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1799_138, io_in_1 := (slice ternary_L1810_153 24 1), io_in_2 := (slice ternary_L1826_172 22 1), io_in_3 := (slice ternary_L1842_191 20 1), io_in_4 := so_c53_68_io_out_1 }
  let so_c32_8_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1858_210 18 1), io_in_1 := (slice ternary_L1874_229 16 1), io_in_2 := (slice ternary_L1888_245 14 1) }
  let so_c53_107_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := so_c53_69_io_out_1 }
  let so_c53_108_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := so_c53_70_io_out_2, io_in_3 := so_c32_8_io_out_1, io_in_4 := so_c53_107_io_out_1 }
  let so_c53_107_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_70_io_out_0, io_in_1 := so_c32_8_io_out_0, io_in_2 := so_c53_69_io_out_1, io_in_3 := so_c53_68_io_out_2, io_in_4 := so_c53_106_io_out_1 }
  let so_c22_46_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_108_io_out_0, io_in_1 := so_c53_107_io_out_2 }
  let so_c32_29_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_107_io_out_0, io_in_1 := so_c53_69_io_out_2, io_in_2 := so_c53_106_io_out_2 }
  let so_c22_91_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_46_io_out_0, io_in_1 := so_c32_29_io_out_1 }
  let not_L1815_157 := yosysNot false 1 ((slice ternary_L1810_153 25 1))
  let so_c53_71_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1810_153 25 1), io_in_2 := (slice ternary_L1826_172 23 1) }
  let so_c53_72_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1815_157, io_in_1 := (slice ternary_L1826_172 24 1), io_in_2 := (slice ternary_L1842_191 22 1), io_in_3 := (slice ternary_L1858_210 20 1), io_in_4 := so_c53_71_io_out_1 }
  let so_c22_8_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1874_229 18 1), io_in_1 := (slice ternary_L1888_245 16 1) }
  let so_c53_71_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1810_153 25 1), io_in_2 := (slice ternary_L1826_172 23 1), io_in_3 := (slice ternary_L1842_191 21 1), io_in_4 := so_c53_70_io_out_1 }
  let so_c32_9_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := (slice ternary_L1858_210 19 1), io_in_1 := (slice ternary_L1874_229 17 1), io_in_2 := (slice ternary_L1888_245 15 1) }
  let so_c53_108_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := so_c53_70_io_out_2 }
  let so_c53_109_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := so_c53_71_io_out_2, io_in_3 := so_c32_9_io_out_1, io_in_4 := so_c53_108_io_out_1 }
  let so_c53_108_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_71_io_out_0, io_in_1 := so_c32_9_io_out_0, io_in_2 := so_c53_70_io_out_2, io_in_3 := so_c32_8_io_out_1, io_in_4 := so_c53_107_io_out_1 }
  let so_c22_47_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_109_io_out_0, io_in_1 := so_c53_108_io_out_2 }
  let so_c22_46_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_108_io_out_0, io_in_1 := so_c53_107_io_out_2 }
  let so_c22_92_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_47_io_out_0, io_in_1 := so_c22_46_io_out_1 }
  let so_c53_72_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1815_157, io_in_1 := (slice ternary_L1826_172 24 1), io_in_2 := (slice ternary_L1842_191 22 1) }
  let so_c53_73_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1826_172 25 1), io_in_2 := (slice ternary_L1842_191 23 1), io_in_3 := (slice ternary_L1858_210 21 1), io_in_4 := so_c53_72_io_out_1 }
  let so_c22_9_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := (slice ternary_L1874_229 19 1), io_in_1 := (slice ternary_L1888_245 17 1) }
  let so_c53_72_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1815_157, io_in_1 := (slice ternary_L1826_172 24 1), io_in_2 := (slice ternary_L1842_191 22 1), io_in_3 := (slice ternary_L1858_210 20 1), io_in_4 := so_c53_71_io_out_1 }
  let so_c22_8_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1874_229 18 1), io_in_1 := (slice ternary_L1888_245 16 1) }
  let so_c53_109_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := so_c53_71_io_out_2 }
  let so_c53_110_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := so_c53_72_io_out_2, io_in_3 := so_c22_8_io_out_1, io_in_4 := so_c53_109_io_out_1 }
  let so_c53_109_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_72_io_out_0, io_in_1 := so_c22_8_io_out_0, io_in_2 := so_c53_71_io_out_2, io_in_3 := so_c32_9_io_out_1, io_in_4 := so_c53_108_io_out_1 }
  let so_c22_48_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_110_io_out_0, io_in_1 := so_c53_109_io_out_2 }
  let so_c22_47_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_109_io_out_0, io_in_1 := so_c53_108_io_out_2 }
  let so_c22_93_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_48_io_out_0, io_in_1 := so_c22_47_io_out_1 }
  let not_L1831_176 := yosysNot false 1 ((slice ternary_L1826_172 25 1))
  let so_c53_73_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1826_172 25 1), io_in_2 := (slice ternary_L1842_191 23 1) }
  let so_c53_74_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1831_176, io_in_1 := (slice ternary_L1842_191 24 1), io_in_2 := (slice ternary_L1858_210 22 1), io_in_3 := (slice ternary_L1874_229 20 1), io_in_4 := so_c53_73_io_out_1 }
  let so_c53_73_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1826_172 25 1), io_in_2 := (slice ternary_L1842_191 23 1), io_in_3 := (slice ternary_L1858_210 21 1), io_in_4 := so_c53_72_io_out_1 }
  let so_c22_9_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := (slice ternary_L1874_229 19 1), io_in_1 := (slice ternary_L1888_245 17 1) }
  let so_c53_110_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := so_c53_72_io_out_2 }
  let so_c53_111_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := (slice ternary_L1888_245 18 1), io_in_2 := so_c53_73_io_out_2, io_in_3 := so_c22_9_io_out_1, io_in_4 := so_c53_110_io_out_1 }
  let so_c53_110_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_73_io_out_0, io_in_1 := so_c22_9_io_out_0, io_in_2 := so_c53_72_io_out_2, io_in_3 := so_c22_8_io_out_1, io_in_4 := so_c53_109_io_out_1 }
  let so_c22_49_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_111_io_out_0, io_in_1 := so_c53_110_io_out_2 }
  let so_c22_48_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_110_io_out_0, io_in_1 := so_c53_109_io_out_2 }
  let so_c22_94_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_49_io_out_0, io_in_1 := so_c22_48_io_out_1 }
  let so_c53_74_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1831_176, io_in_1 := (slice ternary_L1842_191 24 1), io_in_2 := (slice ternary_L1858_210 22 1) }
  let so_c53_75_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1842_191 25 1), io_in_2 := (slice ternary_L1858_210 23 1), io_in_3 := (slice ternary_L1874_229 21 1), io_in_4 := so_c53_74_io_out_1 }
  let so_c53_74_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1831_176, io_in_1 := (slice ternary_L1842_191 24 1), io_in_2 := (slice ternary_L1858_210 22 1), io_in_3 := (slice ternary_L1874_229 20 1), io_in_4 := so_c53_73_io_out_1 }
  let so_c32_23_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c53_75_io_out_0, io_in_1 := (slice ternary_L1888_245 19 1), io_in_2 := so_c53_74_io_out_2 }
  let so_c53_111_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := (slice ternary_L1888_245 18 1), io_in_2 := so_c53_73_io_out_2 }
  let so_c53_111_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := so_c53_74_io_out_0, io_in_1 := (slice ternary_L1888_245 18 1), io_in_2 := so_c53_73_io_out_2, io_in_3 := so_c22_9_io_out_1, io_in_4 := so_c53_110_io_out_1 }
  let so_c32_30_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c32_23_io_out_0, io_in_1 := so_c53_111_io_out_1, io_in_2 := so_c53_111_io_out_2 }
  let so_c22_49_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_111_io_out_0, io_in_1 := so_c53_110_io_out_2 }
  let so_c22_95_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_30_io_out_0, io_in_1 := so_c22_49_io_out_1 }
  let not_L1847_195 := yosysNot false 1 ((slice ternary_L1842_191 25 1))
  let so_c53_75_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1842_191 25 1), io_in_2 := (slice ternary_L1858_210 23 1) }
  let so_c53_76_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := not_L1847_195, io_in_1 := (slice ternary_L1858_210 24 1), io_in_2 := (slice ternary_L1874_229 22 1), io_in_3 := (slice ternary_L1888_245 20 1), io_in_4 := so_c53_75_io_out_1 }
  let so_c53_75_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1842_191 25 1), io_in_2 := (slice ternary_L1858_210 23 1), io_in_3 := (slice ternary_L1874_229 21 1), io_in_4 := so_c53_74_io_out_1 }
  let so_c22_27_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_76_io_out_0, io_in_1 := so_c53_75_io_out_2 }
  let so_c32_23_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c53_75_io_out_0, io_in_1 := (slice ternary_L1888_245 19 1), io_in_2 := so_c53_74_io_out_2 }
  let so_c22_50_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_27_io_out_0, io_in_1 := so_c32_23_io_out_1 }
  let so_c32_30_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c32_23_io_out_0, io_in_1 := so_c53_111_io_out_1, io_in_2 := so_c53_111_io_out_2 }
  let so_c22_96_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_50_io_out_0, io_in_1 := so_c32_30_io_out_1 }
  let so_c53_76_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := not_L1847_195, io_in_1 := (slice ternary_L1858_210 24 1), io_in_2 := (slice ternary_L1874_229 22 1) }
  let so_c53_77_io_out_0 := C53.out_io_out_0 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1858_210 25 1), io_in_2 := (slice ternary_L1874_229 23 1), io_in_3 := (slice ternary_L1888_245 21 1), io_in_4 := so_c53_76_io_out_1 }
  let so_c53_76_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := not_L1847_195, io_in_1 := (slice ternary_L1858_210 24 1), io_in_2 := (slice ternary_L1874_229 22 1), io_in_3 := (slice ternary_L1888_245 20 1), io_in_4 := so_c53_75_io_out_1 }
  let so_c22_28_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c53_77_io_out_0, io_in_1 := so_c53_76_io_out_2 }
  let so_c22_27_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_76_io_out_0, io_in_1 := so_c53_75_io_out_2 }
  let so_c22_51_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_28_io_out_0, io_in_1 := so_c22_27_io_out_1 }
  let so_c22_50_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_27_io_out_0, io_in_1 := so_c32_23_io_out_1 }
  let so_c22_97_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_51_io_out_0, io_in_1 := so_c22_50_io_out_1 }
  let not_L1863_214 := yosysNot false 1 ((slice ternary_L1858_210 25 1))
  let so_c32_10_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := not_L1863_214, io_in_1 := (slice ternary_L1874_229 24 1), io_in_2 := (slice ternary_L1888_245 22 1) }
  let so_c53_77_io_out_1 := C53.out_io_out_1 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1858_210 25 1), io_in_2 := (slice ternary_L1874_229 23 1) }
  let so_c53_77_io_out_2 := C53.out_io_out_2 C53.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1858_210 25 1), io_in_2 := (slice ternary_L1874_229 23 1), io_in_3 := (slice ternary_L1888_245 21 1), io_in_4 := so_c53_76_io_out_1 }
  let so_c32_24_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := so_c32_10_io_out_0, io_in_1 := so_c53_77_io_out_1, io_in_2 := so_c53_77_io_out_2 }
  let so_c22_28_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_77_io_out_0, io_in_1 := so_c53_76_io_out_2 }
  let so_c22_52_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_24_io_out_0, io_in_1 := so_c22_28_io_out_1 }
  let so_c22_51_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_28_io_out_0, io_in_1 := so_c22_27_io_out_1 }
  let so_c22_98_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_52_io_out_0, io_in_1 := so_c22_51_io_out_1 }
  let so_c32_11_io_out_0 := C32.out_io_out_0 C32.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1874_229 25 1), io_in_2 := (slice ternary_L1888_245 23 1) }
  let so_c32_10_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := not_L1863_214, io_in_1 := (slice ternary_L1874_229 24 1), io_in_2 := (slice ternary_L1888_245 22 1) }
  let so_c22_29_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c32_11_io_out_0, io_in_1 := so_c32_10_io_out_1 }
  let so_c32_24_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c32_10_io_out_0, io_in_1 := so_c53_77_io_out_1, io_in_2 := so_c53_77_io_out_2 }
  let so_c22_53_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_29_io_out_0, io_in_1 := so_c32_24_io_out_1 }
  let so_c22_52_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_24_io_out_0, io_in_1 := so_c22_28_io_out_1 }
  let so_c22_99_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_53_io_out_0, io_in_1 := so_c22_52_io_out_1 }
  let not_L1879_233 := yosysNot false 1 ((slice ternary_L1874_229 25 1))
  let so_c22_10_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := not_L1879_233, io_in_1 := (slice ternary_L1888_245 24 1) }
  let so_c32_11_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1874_229 25 1), io_in_2 := (slice ternary_L1888_245 23 1) }
  let so_c22_30_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_10_io_out_0, io_in_1 := so_c32_11_io_out_1 }
  let so_c22_29_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_11_io_out_0, io_in_1 := so_c32_10_io_out_1 }
  let so_c22_54_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_30_io_out_0, io_in_1 := so_c22_29_io_out_1 }
  let so_c22_53_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_29_io_out_0, io_in_1 := so_c32_24_io_out_1 }
  let so_c22_100_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_54_io_out_0, io_in_1 := so_c22_53_io_out_1 }
  let so_c22_11_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := BitVec.ofNat 1 1, io_in_1 := (slice ternary_L1888_245 25 1) }
  let so_c22_10_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := not_L1879_233, io_in_1 := (slice ternary_L1888_245 24 1) }
  let so_c22_31_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_11_io_out_0, io_in_1 := so_c22_10_io_out_1 }
  let so_c22_30_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_10_io_out_0, io_in_1 := so_c32_11_io_out_1 }
  let so_c22_55_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_31_io_out_0, io_in_1 := so_c22_30_io_out_1 }
  let so_c22_54_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_30_io_out_0, io_in_1 := so_c22_29_io_out_1 }
  let so_c22_101_io_out_0 := C22.out_io_out_0 C22.init { io_in_0 := so_c22_55_io_out_0, io_in_1 := so_c22_54_io_out_1 }
  let so_c22_56_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_33_io_out_0, io_in_1 := so_c22_32_io_out_1 }
  let so_c22_57_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_34_io_out_0, io_in_1 := so_c22_33_io_out_1 }
  let so_c22_58_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_35_io_out_0, io_in_1 := so_c22_34_io_out_1 }
  let so_c22_59_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_36_io_out_0, io_in_1 := so_c22_35_io_out_1 }
  let so_c22_60_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_37_io_out_0, io_in_1 := so_c22_36_io_out_1 }
  let so_c22_61_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_38_io_out_0, io_in_1 := so_c22_37_io_out_1 }
  let so_c22_62_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_39_io_out_0, io_in_1 := so_c22_38_io_out_1 }
  let so_c22_63_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_40_io_out_0, io_in_1 := so_c22_39_io_out_1 }
  let so_c22_64_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_41_io_out_0, io_in_1 := so_c22_40_io_out_1 }
  let so_c22_65_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_42_io_out_0, io_in_1 := so_c22_41_io_out_1 }
  let so_c22_66_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_43_io_out_0, io_in_1 := so_c22_42_io_out_1 }
  let so_c22_67_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_25_io_out_0, io_in_1 := so_c22_43_io_out_1 }
  let so_c22_68_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_26_io_out_0, io_in_1 := so_c32_25_io_out_1 }
  let so_c22_69_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_27_io_out_0, io_in_1 := so_c32_26_io_out_1 }
  let so_c22_70_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_28_io_out_0, io_in_1 := so_c32_27_io_out_1 }
  let so_c22_71_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_112_io_out_0, io_in_1 := so_c32_28_io_out_1 }
  let so_c22_72_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_113_io_out_0, io_in_1 := so_c53_112_io_out_2 }
  let so_c22_73_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_114_io_out_0, io_in_1 := so_c53_113_io_out_2 }
  let so_c22_74_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_115_io_out_0, io_in_1 := so_c53_114_io_out_2 }
  let so_c22_75_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_116_io_out_0, io_in_1 := so_c53_115_io_out_2 }
  let so_c22_76_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_117_io_out_0, io_in_1 := so_c53_116_io_out_2 }
  let so_c22_77_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_118_io_out_0, io_in_1 := so_c53_117_io_out_2 }
  let so_c22_78_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_119_io_out_0, io_in_1 := so_c53_118_io_out_2 }
  let so_c22_79_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_120_io_out_0, io_in_1 := so_c53_119_io_out_2 }
  let so_c22_80_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_121_io_out_0, io_in_1 := so_c53_120_io_out_2 }
  let so_c22_81_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_122_io_out_0, io_in_1 := so_c53_121_io_out_2 }
  let so_c22_82_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_123_io_out_0, io_in_1 := so_c53_122_io_out_2 }
  let so_c22_83_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_124_io_out_0, io_in_1 := so_c53_123_io_out_2 }
  let so_c22_84_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_125_io_out_0, io_in_1 := so_c53_124_io_out_2 }
  let so_c22_85_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_126_io_out_0, io_in_1 := so_c53_125_io_out_2 }
  let so_c22_86_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_127_io_out_0, io_in_1 := so_c53_126_io_out_2 }
  let so_c22_87_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_128_io_out_0, io_in_1 := so_c53_127_io_out_2 }
  let so_c22_88_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c53_129_io_out_0, io_in_1 := so_c53_128_io_out_2 }
  let so_c32_31_io_out_1 := C32.out_io_out_1 C32.init { io_in_0 := so_c22_44_io_out_0, io_in_1 := so_c53_129_io_out_1, io_in_2 := so_c53_129_io_out_2 }
  let so_c22_89_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_45_io_out_0, io_in_1 := so_c22_44_io_out_1 }
  let so_c22_90_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_29_io_out_0, io_in_1 := so_c22_45_io_out_1 }
  let so_c22_91_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_46_io_out_0, io_in_1 := so_c32_29_io_out_1 }
  let so_c22_92_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_47_io_out_0, io_in_1 := so_c22_46_io_out_1 }
  let so_c22_93_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_48_io_out_0, io_in_1 := so_c22_47_io_out_1 }
  let so_c22_94_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_49_io_out_0, io_in_1 := so_c22_48_io_out_1 }
  let so_c22_95_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c32_30_io_out_0, io_in_1 := so_c22_49_io_out_1 }
  let so_c22_96_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_50_io_out_0, io_in_1 := so_c32_30_io_out_1 }
  let so_c22_97_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_51_io_out_0, io_in_1 := so_c22_50_io_out_1 }
  let so_c22_98_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_52_io_out_0, io_in_1 := so_c22_51_io_out_1 }
  let so_c22_99_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_53_io_out_0, io_in_1 := so_c22_52_io_out_1 }
  let so_c22_100_io_out_1 := C22.out_io_out_1 C22.init { io_in_0 := so_c22_54_io_out_0, io_in_1 := so_c22_53_io_out_1 }
  let add_L4144_250 := yosysAdd false false 50 ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (so_c22_101_io_out_0) (so_c22_100_io_out_0) : BitVec 2)) (so_c22_99_io_out_0) : BitVec 3)) (so_c22_98_io_out_0) : BitVec 4)) (so_c22_97_io_out_0) : BitVec 5)) (so_c22_96_io_out_0) : BitVec 6)) (so_c22_95_io_out_0) : BitVec 7)) (so_c22_94_io_out_0) : BitVec 8)) (so_c22_93_io_out_0) : BitVec 9)) (so_c22_92_io_out_0) : BitVec 10)) (so_c22_91_io_out_0) : BitVec 11)) (so_c22_90_io_out_0) : BitVec 12)) (so_c22_89_io_out_0) : BitVec 13)) (so_c32_31_io_out_0) : BitVec 14)) (so_c22_88_io_out_0) : BitVec 15)) (so_c22_87_io_out_0) : BitVec 16)) (so_c22_86_io_out_0) : BitVec 17)) (so_c22_85_io_out_0) : BitVec 18)) (so_c22_84_io_out_0) : BitVec 19)) (so_c22_83_io_out_0) : BitVec 20)) (so_c22_82_io_out_0) : BitVec 21)) (so_c22_81_io_out_0) : BitVec 22)) (so_c22_80_io_out_0) : BitVec 23)) (so_c22_79_io_out_0) : BitVec 24)) (so_c22_78_io_out_0) : BitVec 25)) (so_c22_77_io_out_0) : BitVec 26)) (so_c22_76_io_out_0) : BitVec 27)) (so_c22_75_io_out_0) : BitVec 28)) (so_c22_74_io_out_0) : BitVec 29)) (so_c22_73_io_out_0) : BitVec 30)) (so_c22_72_io_out_0) : BitVec 31)) (so_c22_71_io_out_0) : BitVec 32)) (so_c22_70_io_out_0) : BitVec 33)) (so_c22_69_io_out_0) : BitVec 34)) (so_c22_68_io_out_0) : BitVec 35)) (so_c22_67_io_out_0) : BitVec 36)) (so_c22_66_io_out_0) : BitVec 37)) (so_c22_65_io_out_0) : BitVec 38)) (so_c22_64_io_out_0) : BitVec 39)) (so_c22_63_io_out_0) : BitVec 40)) (so_c22_62_io_out_0) : BitVec 41)) (so_c22_61_io_out_0) : BitVec 42)) (so_c22_60_io_out_0) : BitVec 43)) (so_c22_59_io_out_0) : BitVec 44)) (so_c22_58_io_out_0) : BitVec 45)) (so_c22_57_io_out_0) : BitVec 46)) (so_c22_56_io_out_0) : BitVec 47)) (so_c22_32_io_out_0) : BitVec 48)) (so_c22_12_io_out_0) : BitVec 49)) (so_c22_io_out_0) : BitVec 50)) ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append ((BitVec.append (so_c22_100_io_out_1) (so_c22_99_io_out_1) : BitVec 2)) (so_c22_98_io_out_1) : BitVec 3)) (so_c22_97_io_out_1) : BitVec 4)) (so_c22_96_io_out_1) : BitVec 5)) (so_c22_95_io_out_1) : BitVec 6)) (so_c22_94_io_out_1) : BitVec 7)) (so_c22_93_io_out_1) : BitVec 8)) (so_c22_92_io_out_1) : BitVec 9)) (so_c22_91_io_out_1) : BitVec 10)) (so_c22_90_io_out_1) : BitVec 11)) (so_c22_89_io_out_1) : BitVec 12)) (so_c32_31_io_out_1) : BitVec 13)) (so_c22_88_io_out_1) : BitVec 14)) (so_c22_87_io_out_1) : BitVec 15)) (so_c22_86_io_out_1) : BitVec 16)) (so_c22_85_io_out_1) : BitVec 17)) (so_c22_84_io_out_1) : BitVec 18)) (so_c22_83_io_out_1) : BitVec 19)) (so_c22_82_io_out_1) : BitVec 20)) (so_c22_81_io_out_1) : BitVec 21)) (so_c22_80_io_out_1) : BitVec 22)) (so_c22_79_io_out_1) : BitVec 23)) (so_c22_78_io_out_1) : BitVec 24)) (so_c22_77_io_out_1) : BitVec 25)) (so_c22_76_io_out_1) : BitVec 26)) (so_c22_75_io_out_1) : BitVec 27)) (so_c22_74_io_out_1) : BitVec 28)) (so_c22_73_io_out_1) : BitVec 29)) (so_c22_72_io_out_1) : BitVec 30)) (so_c22_71_io_out_1) : BitVec 31)) (so_c22_70_io_out_1) : BitVec 32)) (so_c22_69_io_out_1) : BitVec 33)) (so_c22_68_io_out_1) : BitVec 34)) (so_c22_67_io_out_1) : BitVec 35)) (so_c22_66_io_out_1) : BitVec 36)) (so_c22_65_io_out_1) : BitVec 37)) (so_c22_64_io_out_1) : BitVec 38)) (so_c22_63_io_out_1) : BitVec 39)) (so_c22_62_io_out_1) : BitVec 40)) (so_c22_61_io_out_1) : BitVec 41)) (so_c22_60_io_out_1) : BitVec 42)) (so_c22_59_io_out_1) : BitVec 43)) (so_c22_58_io_out_1) : BitVec 44)) (so_c22_57_io_out_1) : BitVec 45)) (so_c22_56_io_out_1) : BitVec 46)) (BitVec.ofNat 4 0) : BitVec 50))
  change add_L4144_250 = BitVec.zeroExtend 50 a * BitVec.zeroExtend 50 b
  have h_add := add_expand so_c22_io_out_0 so_c22_12_io_out_0 so_c22_32_io_out_0 so_c22_56_io_out_0 so_c22_57_io_out_0 so_c22_58_io_out_0 so_c22_59_io_out_0 so_c22_60_io_out_0 so_c22_61_io_out_0 so_c22_62_io_out_0 so_c22_63_io_out_0 so_c22_64_io_out_0 so_c22_65_io_out_0 so_c22_66_io_out_0 so_c22_67_io_out_0 so_c22_68_io_out_0 so_c22_69_io_out_0 so_c22_70_io_out_0 so_c22_71_io_out_0 so_c22_72_io_out_0 so_c22_73_io_out_0 so_c22_74_io_out_0 so_c22_75_io_out_0 so_c22_76_io_out_0 so_c22_77_io_out_0 so_c22_78_io_out_0 so_c22_79_io_out_0 so_c22_80_io_out_0 so_c22_81_io_out_0 so_c22_82_io_out_0 so_c22_83_io_out_0 so_c22_84_io_out_0 so_c22_85_io_out_0 so_c22_86_io_out_0 so_c22_87_io_out_0 so_c22_88_io_out_0 so_c32_31_io_out_0 so_c22_89_io_out_0 so_c22_90_io_out_0 so_c22_91_io_out_0 so_c22_92_io_out_0 so_c22_93_io_out_0 so_c22_94_io_out_0 so_c22_95_io_out_0 so_c22_96_io_out_0 so_c22_97_io_out_0 so_c22_98_io_out_0 so_c22_99_io_out_0 so_c22_100_io_out_0 so_c22_101_io_out_0 so_c22_56_io_out_1 so_c22_57_io_out_1 so_c22_58_io_out_1 so_c22_59_io_out_1 so_c22_60_io_out_1 so_c22_61_io_out_1 so_c22_62_io_out_1 so_c22_63_io_out_1 so_c22_64_io_out_1 so_c22_65_io_out_1 so_c22_66_io_out_1 so_c22_67_io_out_1 so_c22_68_io_out_1 so_c22_69_io_out_1 so_c22_70_io_out_1 so_c22_71_io_out_1 so_c22_72_io_out_1 so_c22_73_io_out_1 so_c22_74_io_out_1 so_c22_75_io_out_1 so_c22_76_io_out_1 so_c22_77_io_out_1 so_c22_78_io_out_1 so_c22_79_io_out_1 so_c22_80_io_out_1 so_c22_81_io_out_1 so_c22_82_io_out_1 so_c22_83_io_out_1 so_c22_84_io_out_1 so_c22_85_io_out_1 so_c22_86_io_out_1 so_c22_87_io_out_1 so_c22_88_io_out_1 so_c32_31_io_out_1 so_c22_89_io_out_1 so_c22_90_io_out_1 so_c22_91_io_out_1 so_c22_92_io_out_1 so_c22_93_io_out_1 so_c22_94_io_out_1 so_c22_95_io_out_1 so_c22_96_io_out_1 so_c22_97_io_out_1 so_c22_98_io_out_1 so_c22_99_io_out_1 so_c22_100_io_out_1
  have hcol_0 := col_inv_0 ((slice ternary_L1701_23 0 1)) ((slice ternary_L1718_42 0 1))
  have hcol_1 := col_inv_1 ((slice ternary_L1701_23 1 1)) ((slice ternary_L1718_42 1 1)) (so_c22_io_out_1)
  have hcol_2 := col_inv_2 ((slice ternary_L1701_23 2 1)) ((slice ternary_L1714_39 0 1)) ((slice ternary_L1734_61 0 1)) (so_c22_1_io_out_1) (so_c22_12_io_out_1)
  have hcol_3 := col_inv_3 ((slice ternary_L1701_23 3 1)) ((slice ternary_L1714_39 1 1)) ((slice ternary_L1734_61 1 1)) (so_c32_io_out_1) (so_c22_13_io_out_1) (so_c22_32_io_out_1)
  have hcol_4 := col_inv_4 ((slice ternary_L1701_23 4 1)) ((slice ternary_L1714_39 2 1)) ((slice ternary_L1730_58 0 1)) ((slice ternary_L1750_80 0 1)) (BitVec.ofNat 1 0) (so_c32_1_io_out_1) (so_c22_14_io_out_1) (so_c22_33_io_out_1) (so_c22_56_io_out_1)
  have hcol_5 := col_inv_5 ((slice ternary_L1701_23 5 1)) ((slice ternary_L1714_39 3 1)) ((slice ternary_L1730_58 1 1)) ((slice ternary_L1750_80 1 1)) (so_c53_io_out_1) (so_c53_io_out_2) (so_c22_15_io_out_1) (so_c22_34_io_out_1) (so_c22_57_io_out_1)
  have hcol_6 := col_inv_6 ((slice ternary_L1701_23 6 1)) ((slice ternary_L1714_39 4 1)) ((slice ternary_L1730_58 2 1)) ((slice ternary_L1746_77 0 1)) (so_c53_1_io_out_1) ((slice ternary_L1766_99 0 1)) (so_c53_1_io_out_2) (so_c22_16_io_out_1) (so_c22_35_io_out_1) (so_c22_58_io_out_1)
  have hcol_7 := col_inv_7 ((slice ternary_L1701_23 7 1)) ((slice ternary_L1714_39 5 1)) ((slice ternary_L1730_58 3 1)) ((slice ternary_L1746_77 1 1)) (so_c53_2_io_out_1) ((slice ternary_L1766_99 1 1)) (so_c53_2_io_out_2) (so_c32_12_io_out_1) (so_c22_36_io_out_1) (so_c22_59_io_out_1)
  have hcol_8 := col_inv_8 ((slice ternary_L1762_96 0 1)) ((slice ternary_L1782_118 0 1)) ((slice ternary_L1701_23 8 1)) ((slice ternary_L1714_39 6 1)) ((slice ternary_L1730_58 4 1)) ((slice ternary_L1746_77 2 1)) (so_c53_3_io_out_1) (so_c53_3_io_out_2) (so_c32_13_io_out_1) (so_c22_37_io_out_1) (so_c22_60_io_out_1)
  have hcol_9 := col_inv_9 ((slice ternary_L1762_96 1 1)) ((slice ternary_L1782_118 1 1)) ((slice ternary_L1701_23 9 1)) ((slice ternary_L1714_39 7 1)) ((slice ternary_L1730_58 5 1)) ((slice ternary_L1746_77 3 1)) (so_c53_4_io_out_1) (so_c53_4_io_out_2) (so_c22_2_io_out_1) (BitVec.ofNat 1 0) (so_c32_14_io_out_1) (so_c22_38_io_out_1) (so_c22_61_io_out_1)
  have hcol_10 := col_inv_10 ((slice ternary_L1701_23 10 1)) ((slice ternary_L1714_39 8 1)) ((slice ternary_L1730_58 6 1)) ((slice ternary_L1746_77 4 1)) (so_c53_5_io_out_1) ((slice ternary_L1762_96 2 1)) ((slice ternary_L1778_115 0 1)) ((slice ternary_L1798_137 0 1)) (so_c53_5_io_out_2) (so_c22_3_io_out_1) (so_c53_78_io_out_1) (so_c53_78_io_out_2) (so_c22_39_io_out_1) (so_c22_62_io_out_1)
  have hcol_11 := col_inv_11 ((slice ternary_L1701_23 11 1)) ((slice ternary_L1714_39 9 1)) ((slice ternary_L1730_58 7 1)) ((slice ternary_L1746_77 5 1)) (so_c53_6_io_out_1) ((slice ternary_L1762_96 3 1)) ((slice ternary_L1778_115 1 1)) ((slice ternary_L1798_137 1 1)) (so_c53_6_io_out_2) (so_c32_2_io_out_1) (so_c53_79_io_out_1) (so_c53_79_io_out_2) (so_c22_40_io_out_1) (so_c22_63_io_out_1)
  have hcol_12 := col_inv_12 ((slice ternary_L1701_23 12 1)) ((slice ternary_L1714_39 10 1)) ((slice ternary_L1730_58 8 1)) ((slice ternary_L1746_77 6 1)) (so_c53_7_io_out_1) ((slice ternary_L1762_96 4 1)) ((slice ternary_L1778_115 2 1)) ((slice ternary_L1794_134 0 1)) ((slice ternary_L1814_156 0 1)) (BitVec.ofNat 1 0) (so_c53_7_io_out_2) (so_c32_3_io_out_1) (so_c53_80_io_out_1) (so_c53_80_io_out_2) (so_c22_41_io_out_1) (so_c22_64_io_out_1)
  have hcol_13 := col_inv_13 ((slice ternary_L1701_23 13 1)) ((slice ternary_L1714_39 11 1)) ((slice ternary_L1730_58 9 1)) ((slice ternary_L1746_77 7 1)) (so_c53_8_io_out_1) ((slice ternary_L1762_96 5 1)) ((slice ternary_L1778_115 3 1)) ((slice ternary_L1794_134 1 1)) ((slice ternary_L1814_156 1 1)) (so_c53_9_io_out_1) (so_c53_8_io_out_2) (so_c53_9_io_out_2) (so_c53_81_io_out_1) (so_c53_81_io_out_2) (so_c22_42_io_out_1) (so_c22_65_io_out_1)
  have hcol_14 := col_inv_14 ((slice ternary_L1701_23 14 1)) ((slice ternary_L1714_39 12 1)) ((slice ternary_L1730_58 10 1)) ((slice ternary_L1746_77 8 1)) (so_c53_10_io_out_1) ((slice ternary_L1762_96 6 1)) ((slice ternary_L1778_115 4 1)) ((slice ternary_L1794_134 2 1)) ((slice ternary_L1810_153 0 1)) (so_c53_11_io_out_1) ((slice ternary_L1830_175 0 1)) (so_c53_10_io_out_2) (so_c53_82_io_out_1) (so_c53_11_io_out_2) (so_c53_82_io_out_2) (so_c22_43_io_out_1) (so_c22_66_io_out_1)
  have hcol_15 := col_inv_15 ((slice ternary_L1701_23 15 1)) ((slice ternary_L1714_39 13 1)) ((slice ternary_L1730_58 11 1)) ((slice ternary_L1746_77 9 1)) (so_c53_12_io_out_1) ((slice ternary_L1762_96 7 1)) ((slice ternary_L1778_115 5 1)) ((slice ternary_L1794_134 3 1)) ((slice ternary_L1810_153 1 1)) (so_c53_13_io_out_1) ((slice ternary_L1830_175 1 1)) (so_c53_12_io_out_2) (so_c53_83_io_out_1) (so_c53_13_io_out_2) (so_c53_83_io_out_2) (so_c32_25_io_out_1) (so_c22_67_io_out_1)
  have hcol_16 := col_inv_16 ((slice ternary_L1826_172 0 1)) ((slice ternary_L1846_194 0 1)) ((slice ternary_L1701_23 16 1)) ((slice ternary_L1714_39 14 1)) ((slice ternary_L1730_58 12 1)) ((slice ternary_L1746_77 10 1)) (so_c53_14_io_out_1) ((slice ternary_L1762_96 8 1)) ((slice ternary_L1778_115 6 1)) ((slice ternary_L1794_134 4 1)) ((slice ternary_L1810_153 2 1)) (so_c53_15_io_out_1) (so_c53_14_io_out_2) (so_c53_84_io_out_1) (so_c53_15_io_out_2) (so_c53_84_io_out_2) (so_c32_26_io_out_1) (so_c22_68_io_out_1)
  have hcol_17 := col_inv_17 (so_c53_17_io_out_2) (so_c22_4_io_out_1) ((slice ternary_L1826_172 1 1)) ((slice ternary_L1846_194 1 1)) ((slice ternary_L1701_23 17 1)) ((slice ternary_L1714_39 15 1)) ((slice ternary_L1730_58 13 1)) ((slice ternary_L1746_77 11 1)) (so_c53_16_io_out_1) ((slice ternary_L1762_96 9 1)) ((slice ternary_L1778_115 7 1)) ((slice ternary_L1794_134 5 1)) ((slice ternary_L1810_153 3 1)) (so_c53_17_io_out_1) (so_c53_16_io_out_2) (so_c53_85_io_out_1) (so_c53_85_io_out_2) (so_c32_27_io_out_1) (so_c22_69_io_out_1)
  have hcol_18 := col_inv_18 (so_c53_19_io_out_2) (so_c22_5_io_out_1) ((slice ternary_L1701_23 18 1)) ((slice ternary_L1714_39 16 1)) ((slice ternary_L1730_58 14 1)) ((slice ternary_L1746_77 12 1)) (so_c53_18_io_out_1) ((slice ternary_L1762_96 10 1)) ((slice ternary_L1778_115 8 1)) ((slice ternary_L1794_134 6 1)) ((slice ternary_L1810_153 4 1)) (so_c53_19_io_out_1) ((slice ternary_L1826_172 2 1)) ((slice ternary_L1842_191 0 1)) ((slice ternary_L1862_213 0 1)) (so_c53_18_io_out_2) (so_c53_86_io_out_1) (so_c53_86_io_out_2) (so_c22_17_io_out_1) (BitVec.ofNat 1 0) (so_c32_28_io_out_1) (so_c22_70_io_out_1)
  have hcol_19 := col_inv_19 (so_c53_21_io_out_2) (so_c32_4_io_out_1) ((slice ternary_L1701_23 19 1)) ((slice ternary_L1714_39 17 1)) ((slice ternary_L1730_58 15 1)) ((slice ternary_L1746_77 13 1)) (so_c53_20_io_out_1) ((slice ternary_L1762_96 11 1)) ((slice ternary_L1778_115 9 1)) ((slice ternary_L1794_134 7 1)) ((slice ternary_L1810_153 5 1)) (so_c53_21_io_out_1) ((slice ternary_L1826_172 3 1)) ((slice ternary_L1842_191 1 1)) ((slice ternary_L1862_213 1 1)) (so_c53_20_io_out_2) (so_c53_87_io_out_1) (so_c53_87_io_out_2) (so_c22_18_io_out_1) (so_c53_112_io_out_1) (so_c53_112_io_out_2) (so_c22_71_io_out_1)
  have hcol_20 := col_inv_20 (so_c53_23_io_out_2) (so_c32_5_io_out_1) ((slice ternary_L1701_23 20 1)) ((slice ternary_L1714_39 18 1)) ((slice ternary_L1730_58 16 1)) ((slice ternary_L1746_77 14 1)) (so_c53_22_io_out_1) ((slice ternary_L1762_96 12 1)) ((slice ternary_L1778_115 10 1)) ((slice ternary_L1794_134 8 1)) ((slice ternary_L1810_153 6 1)) (so_c53_23_io_out_1) ((slice ternary_L1826_172 4 1)) ((slice ternary_L1842_191 2 1)) ((slice ternary_L1858_210 0 1)) ((slice ternary_L1878_232 0 1)) (BitVec.ofNat 1 0) (so_c53_22_io_out_2) (so_c53_88_io_out_1) (so_c53_88_io_out_2) (so_c22_19_io_out_1) (so_c53_113_io_out_1) (so_c53_113_io_out_2) (so_c22_72_io_out_1)
  have hcol_21 := col_inv_21 (so_c53_25_io_out_2) (so_c53_26_io_out_2) ((slice ternary_L1701_23 21 1)) ((slice ternary_L1714_39 19 1)) ((slice ternary_L1730_58 17 1)) ((slice ternary_L1746_77 15 1)) (so_c53_24_io_out_1) ((slice ternary_L1762_96 13 1)) ((slice ternary_L1778_115 11 1)) ((slice ternary_L1794_134 9 1)) ((slice ternary_L1810_153 7 1)) (so_c53_25_io_out_1) ((slice ternary_L1826_172 5 1)) ((slice ternary_L1842_191 3 1)) ((slice ternary_L1858_210 1 1)) ((slice ternary_L1878_232 1 1)) (so_c53_26_io_out_1) (so_c53_24_io_out_2) (so_c53_89_io_out_1) (so_c53_89_io_out_2) (so_c22_20_io_out_1) (so_c53_114_io_out_1) (so_c53_114_io_out_2) (so_c22_73_io_out_1)
  have hcol_22 := col_inv_22 ((slice ternary_L1701_23 22 1)) ((slice ternary_L1714_39 20 1)) ((slice ternary_L1730_58 18 1)) ((slice ternary_L1746_77 16 1)) (so_c53_27_io_out_1) ((slice ternary_L1762_96 14 1)) ((slice ternary_L1778_115 12 1)) ((slice ternary_L1794_134 10 1)) ((slice ternary_L1810_153 8 1)) (so_c53_28_io_out_1) ((slice ternary_L1826_172 6 1)) ((slice ternary_L1842_191 4 1)) ((slice ternary_L1858_210 2 1)) ((slice ternary_L1874_229 0 1)) (so_c53_29_io_out_1) ((slice ternary_L1892_248 0 1)) (so_c53_90_io_out_1) (so_c53_27_io_out_2) (so_c53_28_io_out_2) (so_c53_29_io_out_2) (so_c53_90_io_out_2) (so_c22_21_io_out_1) (so_c53_115_io_out_1) (so_c53_115_io_out_2) (so_c22_74_io_out_1)
  have hcol_23 := col_inv_23 ((slice ternary_L1701_23 23 1)) ((slice ternary_L1714_39 21 1)) ((slice ternary_L1730_58 19 1)) ((slice ternary_L1746_77 17 1)) (so_c53_30_io_out_1) ((slice ternary_L1762_96 15 1)) ((slice ternary_L1778_115 13 1)) ((slice ternary_L1794_134 11 1)) ((slice ternary_L1810_153 9 1)) (so_c53_31_io_out_1) ((slice ternary_L1826_172 7 1)) ((slice ternary_L1842_191 5 1)) ((slice ternary_L1858_210 3 1)) ((slice ternary_L1874_229 1 1)) (so_c53_32_io_out_1) ((slice ternary_L1892_248 1 1)) (so_c53_91_io_out_1) (so_c53_30_io_out_2) (so_c53_31_io_out_2) (so_c53_32_io_out_2) (so_c53_91_io_out_2) (so_c32_15_io_out_1) (so_c53_116_io_out_1) (so_c53_116_io_out_2) (so_c22_75_io_out_1)
  have hcol_24 := col_inv_24 ((slice ternary_L1701_23 24 1)) ((slice ternary_L1714_39 22 1)) ((slice ternary_L1730_58 20 1)) ((slice ternary_L1746_77 18 1)) (so_c53_33_io_out_1) ((slice ternary_L1762_96 16 1)) ((slice ternary_L1778_115 14 1)) ((slice ternary_L1794_134 12 1)) ((slice ternary_L1810_153 10 1)) (so_c53_34_io_out_1) ((slice ternary_L1826_172 8 1)) ((slice ternary_L1842_191 6 1)) ((slice ternary_L1858_210 4 1)) ((slice ternary_L1874_229 2 1)) (so_c53_35_io_out_1) ((slice ternary_L1888_245 0 1)) (so_c53_92_io_out_1) (so_c53_33_io_out_2) (so_c53_34_io_out_2) (so_c53_35_io_out_2) (so_c53_92_io_out_2) (so_c32_16_io_out_1) (so_c53_117_io_out_1) (so_c53_117_io_out_2) (so_c22_76_io_out_1)
  have hcol_25 := col_inv_25 ((slice ternary_L1701_23 25 1)) ((slice ternary_L1714_39 23 1)) ((slice ternary_L1730_58 21 1)) ((slice ternary_L1746_77 19 1)) (so_c53_36_io_out_1) ((slice ternary_L1762_96 17 1)) ((slice ternary_L1778_115 15 1)) ((slice ternary_L1794_134 13 1)) ((slice ternary_L1810_153 11 1)) (so_c53_37_io_out_1) ((slice ternary_L1826_172 9 1)) ((slice ternary_L1842_191 7 1)) ((slice ternary_L1858_210 5 1)) ((slice ternary_L1874_229 3 1)) (so_c53_38_io_out_1) ((slice ternary_L1888_245 1 1)) (so_c53_93_io_out_1) (so_c53_36_io_out_2) (so_c53_37_io_out_2) (so_c53_38_io_out_2) (so_c53_93_io_out_2) (so_c32_17_io_out_1) (so_c53_118_io_out_1) (so_c53_118_io_out_2) (so_c22_77_io_out_1)
  have hcol_26 := col_inv_26 ((slice ternary_L1701_23 25 1)) ((slice ternary_L1714_39 24 1)) ((slice ternary_L1730_58 22 1)) ((slice ternary_L1746_77 20 1)) (so_c53_39_io_out_1) ((slice ternary_L1762_96 18 1)) ((slice ternary_L1778_115 16 1)) ((slice ternary_L1794_134 14 1)) ((slice ternary_L1810_153 12 1)) (so_c53_40_io_out_1) ((slice ternary_L1826_172 10 1)) ((slice ternary_L1842_191 8 1)) ((slice ternary_L1858_210 6 1)) ((slice ternary_L1874_229 4 1)) (so_c53_41_io_out_1) ((slice ternary_L1888_245 2 1)) (so_c53_94_io_out_1) (so_c53_39_io_out_2) (so_c53_40_io_out_2) (so_c53_41_io_out_2) (so_c53_94_io_out_2) (so_c32_18_io_out_1) (so_c53_119_io_out_1) (so_c53_119_io_out_2) (so_c22_78_io_out_1)
  have hcol_27 := col_inv_27 ((slice ternary_L1701_23 25 1)) ((slice ternary_L1714_39 25 1)) ((slice ternary_L1730_58 23 1)) ((slice ternary_L1746_77 21 1)) (so_c53_42_io_out_1) ((slice ternary_L1762_96 19 1)) ((slice ternary_L1778_115 17 1)) ((slice ternary_L1794_134 15 1)) ((slice ternary_L1810_153 13 1)) (so_c53_43_io_out_1) ((slice ternary_L1826_172 11 1)) ((slice ternary_L1842_191 9 1)) ((slice ternary_L1858_210 7 1)) ((slice ternary_L1874_229 5 1)) (so_c53_44_io_out_1) ((slice ternary_L1888_245 3 1)) (so_c53_95_io_out_1) (so_c53_42_io_out_2) (so_c53_43_io_out_2) (so_c53_44_io_out_2) (so_c53_95_io_out_2) (so_c32_19_io_out_1) (so_c53_120_io_out_1) (so_c53_120_io_out_2) (so_c22_79_io_out_1)
  have hcol_28 := col_inv_28 (not_L1703_24) (not_L1719_43) ((slice ternary_L1730_58 24 1)) ((slice ternary_L1746_77 22 1)) (so_c53_45_io_out_1) ((slice ternary_L1762_96 20 1)) ((slice ternary_L1778_115 18 1)) ((slice ternary_L1794_134 16 1)) ((slice ternary_L1810_153 14 1)) (so_c53_46_io_out_1) ((slice ternary_L1826_172 12 1)) ((slice ternary_L1842_191 10 1)) ((slice ternary_L1858_210 8 1)) ((slice ternary_L1874_229 6 1)) (so_c53_47_io_out_1) ((slice ternary_L1888_245 4 1)) (so_c53_96_io_out_1) (so_c53_45_io_out_2) (so_c53_46_io_out_2) (so_c53_47_io_out_2) (so_c53_96_io_out_2) (so_c32_20_io_out_1) (so_c53_121_io_out_1) (so_c53_121_io_out_2) (so_c22_80_io_out_1)
  have hcol_29 := col_inv_29 (so_c53_49_io_out_2) (so_c53_50_io_out_2) (BitVec.ofNat 1 1) ((slice ternary_L1730_58 25 1)) ((slice ternary_L1746_77 23 1)) ((slice ternary_L1762_96 21 1)) (so_c53_48_io_out_1) ((slice ternary_L1778_115 19 1)) ((slice ternary_L1794_134 17 1)) ((slice ternary_L1810_153 15 1)) ((slice ternary_L1826_172 13 1)) (so_c53_49_io_out_1) ((slice ternary_L1842_191 11 1)) ((slice ternary_L1858_210 9 1)) ((slice ternary_L1874_229 7 1)) ((slice ternary_L1888_245 5 1)) (so_c53_50_io_out_1) (so_c53_48_io_out_2) (so_c53_97_io_out_1) (so_c53_97_io_out_2) (so_c32_21_io_out_1) (so_c53_122_io_out_1) (so_c53_122_io_out_2) (so_c22_81_io_out_1)
  have hcol_30 := col_inv_30 (not_L1735_62) ((slice ternary_L1746_77 24 1)) ((slice ternary_L1762_96 22 1)) ((slice ternary_L1778_115 20 1)) (so_c53_51_io_out_1) ((slice ternary_L1794_134 18 1)) ((slice ternary_L1810_153 16 1)) ((slice ternary_L1826_172 14 1)) ((slice ternary_L1842_191 12 1)) (so_c53_52_io_out_1) ((slice ternary_L1858_210 10 1)) ((slice ternary_L1874_229 8 1)) ((slice ternary_L1888_245 6 1)) (so_c53_53_io_out_1) (so_c53_98_io_out_1) (so_c53_51_io_out_2) (so_c53_52_io_out_2) (so_c53_53_io_out_2) (so_c53_98_io_out_2) (so_c22_22_io_out_1) (so_c53_123_io_out_1) (so_c53_123_io_out_2) (so_c22_82_io_out_1)
  have hcol_31 := col_inv_31 (so_c53_55_io_out_2) (so_c32_6_io_out_1) (BitVec.ofNat 1 1) ((slice ternary_L1746_77 25 1)) ((slice ternary_L1762_96 23 1)) ((slice ternary_L1778_115 21 1)) (so_c53_54_io_out_1) ((slice ternary_L1794_134 19 1)) ((slice ternary_L1810_153 17 1)) ((slice ternary_L1826_172 15 1)) ((slice ternary_L1842_191 13 1)) (so_c53_55_io_out_1) ((slice ternary_L1858_210 11 1)) ((slice ternary_L1874_229 9 1)) ((slice ternary_L1888_245 7 1)) (so_c53_54_io_out_2) (so_c53_99_io_out_1) (so_c53_99_io_out_2) (so_c32_22_io_out_1) (so_c53_124_io_out_1) (so_c53_124_io_out_2) (so_c22_83_io_out_1)
  have hcol_32 := col_inv_32 (so_c53_57_io_out_2) (so_c32_7_io_out_1) ((slice ternary_L1874_229 10 1)) ((slice ternary_L1888_245 8 1)) (not_L1751_81) ((slice ternary_L1762_96 24 1)) ((slice ternary_L1778_115 22 1)) ((slice ternary_L1794_134 20 1)) (so_c53_56_io_out_1) ((slice ternary_L1810_153 18 1)) ((slice ternary_L1826_172 16 1)) ((slice ternary_L1842_191 14 1)) ((slice ternary_L1858_210 12 1)) (so_c53_57_io_out_1) (so_c53_56_io_out_2) (so_c53_100_io_out_1) (so_c53_100_io_out_2) (so_c22_23_io_out_1) (so_c53_125_io_out_1) (so_c53_125_io_out_2) (so_c22_84_io_out_1)
  have hcol_33 := col_inv_33 (so_c53_59_io_out_2) (so_c22_6_io_out_1) ((slice ternary_L1874_229 11 1)) ((slice ternary_L1888_245 9 1)) (BitVec.ofNat 1 1) ((slice ternary_L1762_96 25 1)) ((slice ternary_L1778_115 23 1)) ((slice ternary_L1794_134 21 1)) (so_c53_58_io_out_1) ((slice ternary_L1810_153 19 1)) ((slice ternary_L1826_172 17 1)) ((slice ternary_L1842_191 15 1)) ((slice ternary_L1858_210 13 1)) (so_c53_59_io_out_1) (so_c53_58_io_out_2) (so_c53_101_io_out_1) (so_c53_101_io_out_2) (so_c22_24_io_out_1) (so_c53_126_io_out_1) (so_c53_126_io_out_2) (so_c22_85_io_out_1)
  have hcol_34 := col_inv_34 (so_c53_61_io_out_2) (so_c22_7_io_out_1) (not_L1767_100) ((slice ternary_L1778_115 24 1)) ((slice ternary_L1794_134 22 1)) ((slice ternary_L1810_153 20 1)) (so_c53_60_io_out_1) ((slice ternary_L1826_172 18 1)) ((slice ternary_L1842_191 16 1)) ((slice ternary_L1858_210 14 1)) ((slice ternary_L1874_229 12 1)) (so_c53_61_io_out_1) ((slice ternary_L1888_245 10 1)) (so_c53_60_io_out_2) (so_c53_102_io_out_1) (so_c53_102_io_out_2) (so_c22_25_io_out_1) (so_c53_127_io_out_1) (so_c53_127_io_out_2) (so_c22_86_io_out_1)
  have hcol_35 := col_inv_35 (BitVec.ofNat 1 1) ((slice ternary_L1778_115 25 1)) ((slice ternary_L1794_134 23 1)) ((slice ternary_L1810_153 21 1)) (so_c53_62_io_out_1) ((slice ternary_L1826_172 19 1)) ((slice ternary_L1842_191 17 1)) ((slice ternary_L1858_210 15 1)) ((slice ternary_L1874_229 13 1)) (so_c53_63_io_out_1) ((slice ternary_L1888_245 11 1)) (so_c53_62_io_out_2) (so_c53_103_io_out_1) (so_c53_63_io_out_2) (so_c53_103_io_out_2) (so_c22_26_io_out_1) (so_c53_128_io_out_1) (so_c53_128_io_out_2) (so_c22_87_io_out_1)
  have hcol_36 := col_inv_36 (not_L1783_119) ((slice ternary_L1794_134 24 1)) ((slice ternary_L1810_153 22 1)) ((slice ternary_L1826_172 20 1)) (so_c53_64_io_out_1) ((slice ternary_L1842_191 18 1)) ((slice ternary_L1858_210 16 1)) ((slice ternary_L1874_229 14 1)) ((slice ternary_L1888_245 12 1)) (so_c53_65_io_out_1) (so_c53_64_io_out_2) (so_c53_65_io_out_2) (so_c53_104_io_out_1) (so_c53_104_io_out_2) (so_c53_129_io_out_1) (so_c53_129_io_out_2) (so_c22_88_io_out_1)
  have hcol_37 := col_inv_37 (BitVec.ofNat 1 1) ((slice ternary_L1794_134 25 1)) ((slice ternary_L1810_153 23 1)) ((slice ternary_L1826_172 21 1)) (so_c53_66_io_out_1) ((slice ternary_L1842_191 19 1)) ((slice ternary_L1858_210 17 1)) ((slice ternary_L1874_229 15 1)) ((slice ternary_L1888_245 13 1)) (so_c53_67_io_out_1) (so_c53_66_io_out_2) (so_c53_67_io_out_2) (so_c53_105_io_out_1) (so_c53_105_io_out_2) (so_c22_44_io_out_1) (so_c32_31_io_out_1)
  have hcol_38 := col_inv_38 (not_L1799_138) ((slice ternary_L1810_153 24 1)) ((slice ternary_L1826_172 22 1)) ((slice ternary_L1842_191 20 1)) (so_c53_68_io_out_1) ((slice ternary_L1858_210 18 1)) ((slice ternary_L1874_229 16 1)) ((slice ternary_L1888_245 14 1)) (so_c53_69_io_out_1) (so_c53_68_io_out_2) (so_c53_106_io_out_1) (so_c53_69_io_out_2) (so_c53_106_io_out_2) (so_c22_45_io_out_1) (so_c22_89_io_out_1)
  have hcol_39 := col_inv_39 (BitVec.ofNat 1 1) ((slice ternary_L1810_153 25 1)) ((slice ternary_L1826_172 23 1)) ((slice ternary_L1842_191 21 1)) (so_c53_70_io_out_1) ((slice ternary_L1858_210 19 1)) ((slice ternary_L1874_229 17 1)) ((slice ternary_L1888_245 15 1)) (so_c53_70_io_out_2) (so_c32_8_io_out_1) (so_c53_107_io_out_1) (so_c53_107_io_out_2) (so_c32_29_io_out_1) (so_c22_90_io_out_1)
  have hcol_40 := col_inv_40 (not_L1815_157) ((slice ternary_L1826_172 24 1)) ((slice ternary_L1842_191 22 1)) ((slice ternary_L1858_210 20 1)) (so_c53_71_io_out_1) ((slice ternary_L1874_229 18 1)) ((slice ternary_L1888_245 16 1)) (so_c53_71_io_out_2) (so_c32_9_io_out_1) (so_c53_108_io_out_1) (so_c53_108_io_out_2) (so_c22_46_io_out_1) (so_c22_91_io_out_1)
  have hcol_41 := col_inv_41 (BitVec.ofNat 1 1) ((slice ternary_L1826_172 25 1)) ((slice ternary_L1842_191 23 1)) ((slice ternary_L1858_210 21 1)) (so_c53_72_io_out_1) ((slice ternary_L1874_229 19 1)) ((slice ternary_L1888_245 17 1)) (so_c53_72_io_out_2) (so_c22_8_io_out_1) (so_c53_109_io_out_1) (so_c53_109_io_out_2) (so_c22_47_io_out_1) (so_c22_92_io_out_1)
  have hcol_42 := col_inv_42 (not_L1831_176) ((slice ternary_L1842_191 24 1)) ((slice ternary_L1858_210 22 1)) ((slice ternary_L1874_229 20 1)) (so_c53_73_io_out_1) ((slice ternary_L1888_245 18 1)) (so_c53_73_io_out_2) (so_c22_9_io_out_1) (so_c53_110_io_out_1) (so_c53_110_io_out_2) (so_c22_48_io_out_1) (so_c22_93_io_out_1)
  have hcol_43 := col_inv_43 (BitVec.ofNat 1 1) ((slice ternary_L1842_191 25 1)) ((slice ternary_L1858_210 23 1)) ((slice ternary_L1874_229 21 1)) (so_c53_74_io_out_1) ((slice ternary_L1888_245 19 1)) (so_c53_74_io_out_2) (so_c53_111_io_out_1) (so_c53_111_io_out_2) (so_c22_49_io_out_1) (so_c22_94_io_out_1)
  have hcol_44 := col_inv_44 (not_L1847_195) ((slice ternary_L1858_210 24 1)) ((slice ternary_L1874_229 22 1)) ((slice ternary_L1888_245 20 1)) (so_c53_75_io_out_1) (so_c53_75_io_out_2) (so_c32_23_io_out_1) (so_c32_30_io_out_1) (so_c22_95_io_out_1)
  have hcol_45 := col_inv_45 (BitVec.ofNat 1 1) ((slice ternary_L1858_210 25 1)) ((slice ternary_L1874_229 23 1)) ((slice ternary_L1888_245 21 1)) (so_c53_76_io_out_1) (so_c53_76_io_out_2) (so_c22_27_io_out_1) (so_c22_50_io_out_1) (so_c22_96_io_out_1)
  have hcol_46 := col_inv_46 (not_L1863_214) ((slice ternary_L1874_229 24 1)) ((slice ternary_L1888_245 22 1)) (so_c53_77_io_out_1) (so_c53_77_io_out_2) (so_c22_28_io_out_1) (so_c22_51_io_out_1) (so_c22_97_io_out_1)
  have hcol_47 := col_inv_47 (BitVec.ofNat 1 1) ((slice ternary_L1874_229 25 1)) ((slice ternary_L1888_245 23 1)) (so_c32_10_io_out_1) (so_c32_24_io_out_1) (so_c22_52_io_out_1) (so_c22_98_io_out_1)
  have hcol_48 := col_inv_48 (not_L1879_233) ((slice ternary_L1888_245 24 1)) (so_c32_11_io_out_1) (so_c22_29_io_out_1) (so_c22_53_io_out_1) (so_c22_99_io_out_1)
  have hcol_49 := col_inv_49 (BitVec.ofNat 1 1) ((slice ternary_L1888_245 25 1)) (so_c22_10_io_out_1) (so_c22_30_io_out_1) (so_c22_54_io_out_1) (so_c22_100_io_out_1)
  have hacc_0 := hcol_0
  have hacc_1 := telescope_step (2 : BitVec 50) (4 : BitVec 50) (by decide) hacc_0 hcol_1
  have hacc_2 := telescope_step (4 : BitVec 50) (8 : BitVec 50) (by decide) hacc_1 hcol_2
  have hacc_3 := telescope_step (8 : BitVec 50) (16 : BitVec 50) (by decide) hacc_2 hcol_3
  have hacc_4 := telescope_step (16 : BitVec 50) (32 : BitVec 50) (by decide) hacc_3 hcol_4
  have hacc_5 := telescope_step (32 : BitVec 50) (64 : BitVec 50) (by decide) hacc_4 hcol_5
  have hacc_6 := telescope_step (64 : BitVec 50) (128 : BitVec 50) (by decide) hacc_5 hcol_6
  have hacc_7 := telescope_step (128 : BitVec 50) (256 : BitVec 50) (by decide) hacc_6 hcol_7
  have hacc_8 := telescope_step (256 : BitVec 50) (512 : BitVec 50) (by decide) hacc_7 hcol_8
  have hacc_9 := telescope_step (512 : BitVec 50) (1024 : BitVec 50) (by decide) hacc_8 hcol_9
  have hacc_10 := telescope_step (1024 : BitVec 50) (2048 : BitVec 50) (by decide) hacc_9 hcol_10
  have hacc_11 := telescope_step (2048 : BitVec 50) (4096 : BitVec 50) (by decide) hacc_10 hcol_11
  have hacc_12 := telescope_step (4096 : BitVec 50) (8192 : BitVec 50) (by decide) hacc_11 hcol_12
  have hacc_13 := telescope_step (8192 : BitVec 50) (16384 : BitVec 50) (by decide) hacc_12 hcol_13
  have hacc_14 := telescope_step (16384 : BitVec 50) (32768 : BitVec 50) (by decide) hacc_13 hcol_14
  have hacc_15 := telescope_step (32768 : BitVec 50) (65536 : BitVec 50) (by decide) hacc_14 hcol_15
  have hacc_16 := telescope_step (65536 : BitVec 50) (131072 : BitVec 50) (by decide) hacc_15 hcol_16
  have hacc_17 := telescope_step (131072 : BitVec 50) (262144 : BitVec 50) (by decide) hacc_16 hcol_17
  have hacc_18 := telescope_step (262144 : BitVec 50) (524288 : BitVec 50) (by decide) hacc_17 hcol_18
  have hacc_19 := telescope_step (524288 : BitVec 50) (1048576 : BitVec 50) (by decide) hacc_18 hcol_19
  have hacc_20 := telescope_step (1048576 : BitVec 50) (2097152 : BitVec 50) (by decide) hacc_19 hcol_20
  have hacc_21 := telescope_step (2097152 : BitVec 50) (4194304 : BitVec 50) (by decide) hacc_20 hcol_21
  have hacc_22 := telescope_step (4194304 : BitVec 50) (8388608 : BitVec 50) (by decide) hacc_21 hcol_22
  have hacc_23 := telescope_step (8388608 : BitVec 50) (16777216 : BitVec 50) (by decide) hacc_22 hcol_23
  have hacc_24 := telescope_step (16777216 : BitVec 50) (33554432 : BitVec 50) (by decide) hacc_23 hcol_24
  have hacc_25 := telescope_step (33554432 : BitVec 50) (67108864 : BitVec 50) (by decide) hacc_24 hcol_25
  have hacc_26 := telescope_step (67108864 : BitVec 50) (134217728 : BitVec 50) (by decide) hacc_25 hcol_26
  have hacc_27 := telescope_step (134217728 : BitVec 50) (268435456 : BitVec 50) (by decide) hacc_26 hcol_27
  have hacc_28 := telescope_step (268435456 : BitVec 50) (536870912 : BitVec 50) (by decide) hacc_27 hcol_28
  have hacc_29 := telescope_step (536870912 : BitVec 50) (1073741824 : BitVec 50) (by decide) hacc_28 hcol_29
  have hacc_30 := telescope_step (1073741824 : BitVec 50) (2147483648 : BitVec 50) (by decide) hacc_29 hcol_30
  have hacc_31 := telescope_step (2147483648 : BitVec 50) (4294967296 : BitVec 50) (by decide) hacc_30 hcol_31
  have hacc_32 := telescope_step (4294967296 : BitVec 50) (8589934592 : BitVec 50) (by decide) hacc_31 hcol_32
  have hacc_33 := telescope_step (8589934592 : BitVec 50) (17179869184 : BitVec 50) (by decide) hacc_32 hcol_33
  have hacc_34 := telescope_step (17179869184 : BitVec 50) (34359738368 : BitVec 50) (by decide) hacc_33 hcol_34
  have hacc_35 := telescope_step (34359738368 : BitVec 50) (68719476736 : BitVec 50) (by decide) hacc_34 hcol_35
  have hacc_36 := telescope_step (68719476736 : BitVec 50) (137438953472 : BitVec 50) (by decide) hacc_35 hcol_36
  have hacc_37 := telescope_step (137438953472 : BitVec 50) (274877906944 : BitVec 50) (by decide) hacc_36 hcol_37
  have hacc_38 := telescope_step (274877906944 : BitVec 50) (549755813888 : BitVec 50) (by decide) hacc_37 hcol_38
  have hacc_39 := telescope_step (549755813888 : BitVec 50) (1099511627776 : BitVec 50) (by decide) hacc_38 hcol_39
  have hacc_40 := telescope_step (1099511627776 : BitVec 50) (2199023255552 : BitVec 50) (by decide) hacc_39 hcol_40
  have hacc_41 := telescope_step (2199023255552 : BitVec 50) (4398046511104 : BitVec 50) (by decide) hacc_40 hcol_41
  have hacc_42 := telescope_step (4398046511104 : BitVec 50) (8796093022208 : BitVec 50) (by decide) hacc_41 hcol_42
  have hacc_43 := telescope_step (8796093022208 : BitVec 50) (17592186044416 : BitVec 50) (by decide) hacc_42 hcol_43
  have hacc_44 := telescope_step (17592186044416 : BitVec 50) (35184372088832 : BitVec 50) (by decide) hacc_43 hcol_44
  have hacc_45 := telescope_step (35184372088832 : BitVec 50) (70368744177664 : BitVec 50) (by decide) hacc_44 hcol_45
  have hacc_46 := telescope_step (70368744177664 : BitVec 50) (140737488355328 : BitVec 50) (by decide) hacc_45 hcol_46
  have hacc_47 := telescope_step (140737488355328 : BitVec 50) (281474976710656 : BitVec 50) (by decide) hacc_46 hcol_47
  have hacc_48 := telescope_step (281474976710656 : BitVec 50) (562949953421312 : BitVec 50) (by decide) hacc_47 hcol_48
  have hacc_49 := telescope_final hacc_48 hcol_49
  have h_grp := group_leaves ternary_L1701_23 ternary_L1714_39 ternary_L1730_58 ternary_L1746_77 ternary_L1762_96 ternary_L1778_115 ternary_L1794_134 ternary_L1810_153 ternary_L1826_172 ternary_L1842_191 ternary_L1858_210 ternary_L1874_229 ternary_L1888_245 ternary_L1718_42 ternary_L1734_61 ternary_L1750_80 ternary_L1766_99 ternary_L1782_118 ternary_L1798_137 ternary_L1814_156 ternary_L1830_175 ternary_L1846_194 ternary_L1862_213 ternary_L1878_232 ternary_L1892_248 not_L1703_24 not_L1719_43 not_L1735_62 not_L1751_81 not_L1767_100 not_L1783_119 not_L1799_138 not_L1815_157 not_L1831_176 not_L1847_195 not_L1863_214 not_L1879_233
  have h_bc := booth_combine a b
  exact Eq.trans (Eq.trans (Eq.trans h_add hacc_49) h_grp) h_bc

theorem multiplier_out_eq_mul (st : Multiplier.State) (a b : BitVec 24) :
    slice (Multiplier.out_io_result st { io_a := 0#1 ++ a, io_b := 0#1 ++ b }) 0 48 =
    BitVec.zeroExtend 48 a * BitVec.zeroExtend 48 b := by
  rw [multiplier_out_eq_mul_50]
  apply BitVec.eq_of_toNat_eq
  simp only [slice, BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_mul, Nat.shiftRight_zero, BitVec.toNat_ofNat]
  have ha : a.toNat < 2 ^ 24 := a.isLt
  have hb : b.toNat < 2 ^ 24 := b.isLt
  have ha50 : a.toNat < 2 ^ 50 := by omega
  have hb50 : b.toNat < 2 ^ 50 := by omega
  have ha48 : a.toNat < 2 ^ 48 := by omega
  have hb48 : b.toNat < 2 ^ 48 := by omega
  rw [Nat.mod_eq_of_lt ha50, Nat.mod_eq_of_lt hb50, Nat.mod_eq_of_lt ha48, Nat.mod_eq_of_lt hb48]
  have hprod : a.toNat * b.toNat < 2 ^ 48 := by
    calc a.toNat * b.toNat < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 48 := by decide
  have hprod50 : a.toNat * b.toNat < 2 ^ 50 := by omega
  rw [Nat.mod_eq_of_lt hprod50, Nat.mod_eq_of_lt hprod]

end TheoremVPhase3.Proofs.FudianFmul.MultiplierSpec
