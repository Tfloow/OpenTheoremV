/-!
# TheoremV RTL BitVec Runtime

Core word-level `BitVec` primitives matching Yosys RTLIL cell semantics.
All helpers are marked `@[inline, simp]` / `abbrev` so `bv_decide`, `simp`,
and native Lean `#eval` / compiled differential simulation all work seamlessly.

Divergence from `paper.pdf` (tracked in `AGENTS.md`):
- Uses Lean `v4.29.0` core (`BitVec` + `bv_decide`) in Phases 0 to 2; cached Mathlib is deferred
  to Phase 3 to keep incremental builds fast.
-/

namespace TheoremV.RTL

/-- Resize a `BitVec` using either sign-extension (`signed = true`) or zero-extension (`signed = false`). -/
@[inline, simp]
def ext (signed : Bool) (w : Nat) {n : Nat} (x : BitVec n) : BitVec w :=
  if signed then x.signExtend w else x.zeroExtend w

/-- Convert a `Bool` to a `BitVec w` (1 if true, 0 if false). -/
@[inline, simp]
def ofBool (w : Nat) (b : Bool) : BitVec w :=
  if b then BitVec.ofNat w 1 else BitVec.ofNat w 0

/-- Extract a single bit at index `i` as a 1-bit `BitVec 1`. -/
@[inline, simp]
def getBit {n : Nat} (x : BitVec n) (i : Nat) : BitVec 1 :=
  BitVec.ofBool (x.getLsbD i)

/-- Extract `len` bits starting at `start` (LSB-indexed). -/
@[inline, simp]
def slice {n : Nat} (x : BitVec n) (start len : Nat) : BitVec len :=
  x.extractLsb' start len

/-- Concatenate `hi` (MSB) and `lo` (LSB). -/
@[inline, simp]
def cat {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) : BitVec (w1 + w2) :=
  hi ++ lo

-- Unary operations
@[inline, simp]
def yosysPos (aSigned : Bool) (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ext aSigned yw a

@[inline, simp]
def yosysNot (aSigned : Bool) (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ~~~(ext aSigned yw a)

@[inline, simp]
def yosysNeg (aSigned : Bool) (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  -(ext aSigned yw a)

@[inline, simp]
def yosysReduceAnd (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ofBool yw (a == BitVec.allOnes aw)

@[inline, simp]
def yosysReduceOr (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ofBool yw (a != 0#aw)

@[inline, simp]
def yosysReduceBool (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ofBool yw (a != 0#aw)

@[inline, simp]
def yosysLogicNot (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  ofBool yw (a == 0#aw)

@[inline]
def yosysReduceXor (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  let rec go (i : Nat) (acc : Bool) : Bool :=
    match i with
    | 0 => acc
    | k + 1 => go k (xor acc (a.getLsbD k))
  ofBool yw (go aw false)

@[inline]
def yosysReduceXnor (yw : Nat) {aw : Nat} (a : BitVec aw) : BitVec yw :=
  let rec go (i : Nat) (acc : Bool) : Bool :=
    match i with
    | 0 => !acc
    | k + 1 => go k (xor acc (a.getLsbD k))
  ofBool yw (go aw false)

-- Binary bitwise & logical operations
@[inline, simp]
def yosysAnd (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) &&& (ext bS yw b)

@[inline, simp]
def yosysOr (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) ||| (ext bS yw b)

@[inline, simp]
def yosysXor (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) ^^^ (ext bS yw b)

@[inline, simp]
def yosysXnor (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  ~~~((ext aS yw a) ^^^ (ext bS yw b))

@[inline, simp]
def yosysLogicAnd (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  ofBool yw ((a != 0#aw) && (b != 0#bw))

@[inline, simp]
def yosysLogicOr (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  ofBool yw ((a != 0#aw) || (b != 0#bw))

-- Binary arithmetic operations
@[inline, simp]
def yosysAdd (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) + (ext bS yw b)

@[inline, simp]
def yosysSub (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) - (ext bS yw b)

@[inline, simp]
def yosysMul (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) * (ext bS yw b)

-- Shifts
@[inline, simp]
def yosysShl (aS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) <<< b

@[inline, simp]
def yosysSshl (aS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  (ext aS yw a) <<< b

@[inline, simp]
def yosysShr (aS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw yw
  ((ext aS w a) >>> b).truncate yw

@[inline, simp]
def yosysSshr (aS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw yw
  let aExt := ext aS w a
  let shifted := if aS then BitVec.sshiftRight' aExt b else aExt >>> b
  shifted.truncate yw

@[inline, simp]
def yosysShift (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw yw
  let aExt := ext aS w a
  if bS && b.msb then
    (aExt <<< (-b)).truncate yw
  else
    (aExt >>> b).truncate yw

-- Comparisons
@[inline, simp]
def yosysEq (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  ofBool yw (ext signed w a == ext signed w b)

@[inline, simp]
def yosysNe (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  ofBool yw (ext signed w a != ext signed w b)

@[inline, simp]
def yosysLt (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  let ae := ext signed w a
  let be := ext signed w b
  ofBool yw (if signed then BitVec.slt ae be else BitVec.ult ae be)

@[inline, simp]
def yosysLe (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  let ae := ext signed w a
  let be := ext signed w b
  ofBool yw (if signed then BitVec.sle ae be else BitVec.ule ae be)

@[inline, simp]
def yosysGt (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  let ae := ext signed w a
  let be := ext signed w b
  ofBool yw (if signed then BitVec.slt be ae else BitVec.ult be ae)

@[inline, simp]
def yosysGe (aS bS : Bool) (yw : Nat) {aw bw : Nat} (a : BitVec aw) (b : BitVec bw) : BitVec yw :=
  let w := max aw bw
  let signed := aS && bS
  let ae := ext signed w a
  let be := ext signed w b
  ofBool yw (if signed then BitVec.sle be ae else BitVec.ule be ae)

-- Muxes
@[inline, simp]
def yosysMux {w : Nat} (a b : BitVec w) (s : BitVec 1) : BitVec w :=
  if s == 1#1 then b else a

-- Memory arrays (functional word-level array model for RTL register files / SRAMs)
abbrev MemArray (addrW dataW : Nat) := BitVec addrW → BitVec dataW

@[inline, simp]
def memInit (addrW dataW : Nat) (val : BitVec dataW := 0#dataW) : MemArray addrW dataW :=
  fun _ => val

@[inline, simp]
def memRead {addrW dataW : Nat} (m : MemArray addrW dataW) (addr : BitVec addrW) : BitVec dataW :=
  m addr

@[inline, simp]
def memWrite {addrW dataW : Nat} (m : MemArray addrW dataW) (addr : BitVec addrW)
    (data : BitVec dataW) : MemArray addrW dataW :=
  fun a => if a == addr then data else m a

end TheoremV.RTL
