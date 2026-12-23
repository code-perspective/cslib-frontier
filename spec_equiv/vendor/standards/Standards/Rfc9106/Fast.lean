import Standards.Basic.Recompile
import Standards.Rfc9106.Lemmas

/-! Functions that are proved equal to the definitions and replace them in compiled code: blocks of machine words,
memory that is changed in place, and the reference block computed without the set `W`. -/
namespace Standards.Rfc9106.Fast

/-! ## The compression function -/

/-- Eight registers. -/
structure Row where
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt64)

def join (x y : UInt64) : Register := y.toBitVec ++ x.toBitVec

theorem halves_join (x y : UInt64) : halves (join x y) = (x.toBitVec, y.toBitVec) := halves_append ..

theorem getLsbD_join (x y : UInt64) (i : Nat) :
    (join x y).getLsbD i = if i < 64 then x.toBitVec.getLsbD i else y.toBitVec.getLsbD (i - 64) :=
  BitVec.getLsbD_append

def Row.registers (S : Row) : Vector Register 8 := #v[join S.v0 S.v1, join S.v2 S.v3, join S.v4 S.v5, join S.v6 S.v7,
  join S.v8 S.v9, join S.v10 S.v11, join S.v12 S.v13, join S.v14 S.v15]

@[inline] def Row.ofFn (f g : Fin 8 → UInt64) : Row :=
  ⟨f 0, g 0, f 1, g 1, f 2, g 2, f 3, g 3, f 4, g 4, f 5, g 5, f 6, g 6, f 7, g 7⟩

def Row.low (S : Row) : Fin 8 → UInt64
  | 0 => S.v0 | 1 => S.v2 | 2 => S.v4 | 3 => S.v6 | 4 => S.v8 | 5 => S.v10 | 6 => S.v12 | 7 => S.v14

def Row.high (S : Row) : Fin 8 → UInt64
  | 0 => S.v1 | 1 => S.v3 | 2 => S.v5 | 3 => S.v7 | 4 => S.v9 | 5 => S.v11 | 6 => S.v13 | 7 => S.v15

theorem Row.getElem_registers (S : Row) (i : Nat) (h : i < 8) : S.registers[i] = join (S.low ⟨i, h⟩) (S.high ⟨i, h⟩) :=
  match i, h with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

@[simp] theorem Row.low_ofFn (f g : Fin 8 → UInt64) (i : Fin 8) : (ofFn f g).low i = f i :=
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

@[simp] theorem Row.high_ofFn (f g : Fin 8 → UInt64) (i : Fin 8) : (ofFn f g).high i = g i :=
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

@[inline] def GB (a b c d : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let add (a b : UInt64) := a + b + 2 * (a &&& 0xFFFFFFFF) * (b &&& 0xFFFFFFFF)
  let a := add a b; let d := d ^^^ a; let d := d >>> 32 ^^^ d <<< 32
  let c := add c d; let b := b ^^^ c; let b := b >>> 24 ^^^ b <<< 40
  let a := add a b; let d := d ^^^ a; let d := d >>> 16 ^^^ d <<< 48
  let c := add c d; let b := b ^^^ c; let b := b >>> 63 ^^^ b <<< 1
  (a, b, c, d)

theorem GB_eq (a b c d : UInt64) : Rfc9106.GB a.toBitVec b.toBitVec c.toBitVec d.toBitVec =
    ((GB a b c d).1.toBitVec, (GB a b c d).2.1.toBitVec, (GB a b c d).2.2.1.toBitVec, (GB a b c d).2.2.2.toBitVec) :=
  rfl

def P (S : Row) : Row :=
  let a := GB S.v0 S.v4 S.v8 S.v12
  let b := GB S.v1 S.v5 S.v9 S.v13
  let c := GB S.v2 S.v6 S.v10 S.v14
  let d := GB S.v3 S.v7 S.v11 S.v15
  let e := GB a.1 b.2.1 c.2.2.1 d.2.2.2
  let f := GB b.1 c.2.1 d.2.2.1 a.2.2.2
  let g := GB c.1 d.2.1 a.2.2.1 b.2.2.2
  let h := GB d.1 a.2.1 b.2.2.1 c.2.2.2
  ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1, f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩

theorem P_eq (S : Row) : Rfc9106.P S.registers = (P S).registers := by
  have e := GB_eq
  rw [P_eq_words, P]
  generalize GB = f, Rfc9106.GB = g at e ⊢
  simp only [Row.registers, Vector.mk.injEq, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, halves_join, e]
  rfl

/-- A block, as eight rows. -/
abbrev Block := Vector Row 8

def Block.registers (X : Block) : Vector Register 64 := .ofFn fun k => X[k.val / 8].registers[k.val % 8]

def Block.bytes (X : Block) : Rfc9106.Block := ofRegisters X.registers

def Block.ofBytes (X : Rfc9106.Block) : Block :=
  let R := Rfc9106.registers X
  .ofFn fun i => .ofFn (fun j => .ofBitVec (halves R[8 * i.val + j]).1) fun j => .ofBitVec (halves R[8 * i.val + j]).2

def Row.xor (S T : Row) : Row := ⟨
  S.v0 ^^^ T.v0, S.v1 ^^^ T.v1, S.v2 ^^^ T.v2, S.v3 ^^^ T.v3, S.v4 ^^^ T.v4, S.v5 ^^^ T.v5, S.v6 ^^^ T.v6,
  S.v7 ^^^ T.v7, S.v8 ^^^ T.v8, S.v9 ^^^ T.v9, S.v10 ^^^ T.v10, S.v11 ^^^ T.v11,
  S.v12 ^^^ T.v12, S.v13 ^^^ T.v13, S.v14 ^^^ T.v14, S.v15 ^^^ T.v15⟩

theorem Row.xor_eq (S T : Row) : S.xor T = ofFn (fun j => S.low j ^^^ T.low j) fun j => S.high j ^^^ T.high j := rfl

def Block.xor (X Y : Block) : Block := .zipWith Row.xor X Y

def Block.transpose (X : Block) : Block := .ofFn fun j => .ofFn (X[·].low j) (X[·].high j)

def Block.G (X Y : Block) : Block :=
  let R := X.xor Y
  (Block.transpose ((Block.transpose (R.map P)).map P)).xor R

theorem Block.getElem_registers (X : Block) (k : Nat) (h : k < 64) :
    X.registers[k] = join (X[k / 8].low ⟨k % 8, by omega⟩) (X[k / 8].high ⟨k % 8, by omega⟩) := by
  rw [registers, Vector.getElem_ofFn, Row.getElem_registers]

theorem Block.bytes_ofBytes (X : Rfc9106.Block) : (ofBytes X).bytes = X := by
  refine .trans (congrArg ofRegisters (Vector.ext fun k hk => ?_)) (ofRegisters_registers X)
  simp only [getElem_registers, ofBytes, Vector.getElem_ofFn, Row.low_ofFn, Row.high_ofFn, Nat.div_add_mod]
  exact append_halves _

theorem Block.bytes_xor (X Y : Block) : (X.xor Y).bytes = X.bytes ^^^ Y.bytes := by
  refine Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [show (X.bytes ^^^ Y.bytes)[k] = X.bytes[k] ^^^ Y.bytes[k] from Vector.getElem_zipWith .., BitVec.getLsbD_xor]
  simp [bytes, getLsbD_ofRegisters _ _ _ hk hi, getElem_registers, xor, Row.xor_eq, getLsbD_join,
    -BitVec.getLsbD_eq_getElem]
  split <;> rfl

theorem Block.core_eq (R : Block) :
    core R.registers = (Block.transpose ((Block.transpose (R.map P)).map P)).registers := by
  have row (X : Block) (i : Fin 8) : (Vector.ofFn fun j : Fin 8 => X.registers[8 * i.val + j]) = X[i].registers := by
    ext j hj : 1
    simp [registers, show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt hj]
  have column (X : Block) (j : Fin 8) :
      (Vector.ofFn fun i : Fin 8 => X.registers[8 * i.val + j]) = X.transpose[j].registers := by
    ext i hi : 1
    simp [getElem_registers, Row.getElem_registers, transpose, show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt]
  have back (X : Block) (k : Nat) (hk : k < 64) : X.transpose.registers[k] = X[k % 8].registers[k / 8] := by
    simp [getElem_registers, Row.getElem_registers, transpose]
  unfold core
  extract_lets rows Q columns
  have e : Q = Block.registers (R.map P) := by
    ext k hk : 1
    simp only [Q, rows, row, P_eq, Vector.getElem_ofFn]
    simp only [registers, Vector.getElem_ofFn, Vector.getElem_map, Fin.getElem_fin]
  ext k hk : 1
  simp only [columns, e, column, P_eq, back, Vector.getElem_ofFn, Vector.getElem_map, Fin.getElem_fin]

theorem Block.bytes_G (X Y : Block) : (X.G Y).bytes = Rfc9106.G X.bytes Y.bytes := by
  rw [Rfc9106.G]; dsimp only
  rw [← bytes_xor, G, bytes_xor, show Rfc9106.registers (X.xor Y).bytes = _ from registers_ofRegisters _, core_eq]
  rfl

def G (X Y : Rfc9106.Block) : Rfc9106.Block := ((Block.ofBytes X).G (.ofBytes Y)).bytes

@[csimp] theorem G_eq : @Rfc9106.G = @G := by
  funext X Y; rw [G, Block.bytes_G, Block.bytes_ofBytes, Block.bytes_ofBytes]

/-! ## The passes over the memory -/

variable [I : Inputs]

def X (r : Fin t) (l : Fin p) (sl : Fin SL) : Vector (Vector Byte 8) (q / SL) :=
  have := I.range; have := sizes
  let values := (Vector.ofFn fun i : Fin (ceilDiv q (128 * SL)) => Rfc9106.G (ZERO 1024) (Rfc9106.G (ZERO 1024)
    (Argon2i.Z r l sl ++ LE64 (i + 1) (by have := i.isLt; simp [ceilDiv] at *; omega) ++ ZERO 968))).flatten
  .ofFn fun k => .ofFn fun b => values[8 * k.val + b]'(by have := k.isLt; simp [ceilDiv] at *; omega)

omit I in
@[csimp] theorem X_eq : @Argon2i.X = @X := by
  funext I r l sl; ext k hk b hb : 2; simp [Argon2i.X, X, block]

def reference (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (J : Nat × Nat)
    (h : r.val = 0 → 2 ≤ (column sl k).val) : Fin p × Fin q :=
  let l := lane r i sl J.2
  (l, Fin.ofNat q (q / 4 * (4 * r + sl - 3) + zz (size r i sl k l) J.1 (reference_eq r i sl k J h).1))

omit I in
@[csimp] theorem reference_eq : @Rfc9106.reference = @reference := by
  funext I r i sl k J h; exact (Rfc9106.reference_eq r i sl k J h).2

def J (r : Fin t) (sl : Fin SL) (previous : Block) (X : Vector Byte 8) : Nat × Nat :=
  if y = Argon2i ∨ y = Argon2id ∧ r.val = 0 ∧ sl.val < 2 then Argon2i.J X
  else ((previous[0].v0 &&& 0xFFFFFFFF).toNat, (previous[0].v0 >>> 32).toNat)

theorem J_eq (r : Fin t) (sl : Fin SL) (previous : Block) (X : Vector Byte 8) :
    Rfc9106.J r sl previous.bytes X = J r sl previous X := by
  have bit (e n : Nat) (he : e < 2) : (int32 (extract previous.bytes e)).testBit n =
      (decide (n < 32) && previous[0].v0.toBitVec.getLsbD (32 * e + n)) := by
    by_cases h : n < 32
    · have := getLsbD_ofRegisters previous.registers (4 * e + n / 8) (n % 8) (by omega) (by omega)
      simp only [show (4 * e + n / 8) / 16 = 0 by omega, show 8 * ((4 * e + n / 8) % 16) + n % 8 = 32 * e + n by omega,
        Block.getElem_registers, getLsbD_join, show 32 * e + n < 64 by omega] at this
      simpa [int32, extract, Rfc7693.testBit_natOfBytesLE, h, show n / 8 < 4 by omega, Block.bytes,
        show 4 * e + n / 8 < 1024 by omega, -BitVec.getLsbD_eq_getElem, Row.low] using this
    · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (int32_lt _) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))]
  have : Argon2d.J previous.bytes = ((previous[0].v0 &&& 0xFFFFFFFF).toNat, (previous[0].v0 >>> 32).toNat) := by
    refine Prod.ext (Nat.eq_of_testBit_eq fun n => ?_) (Nat.eq_of_testBit_eq fun n => ?_)
    · simp only [Argon2d.J, bit 0 n (by omega)]
      rw [show (previous[0].v0 &&& 0xFFFFFFFF).toNat = _ from toNat_trunc _, Nat.testBit_mod_two_pow, Nat.zero_add]; rfl
    · simp only [Argon2d.J, bit 1 n (by omega), UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
      by_cases h : n < 32
      · simp [h]; rfl
      · simpa [h, ← BitVec.testBit_toNat] using previous[0].v0.toBitVec.getLsbD_of_ge (32 + n) (by omega)
  simp only [Rfc9106.J, J, this]
  grind

abbrev Memory := Vector (Vector Block q) p

def Memory.bytes (B : Memory) : Rfc9106.Memory := B.map (·.map Block.bytes)

def Memory.put (B : Memory) (i : Fin p) (j : Fin q) (X : Block) : Memory :=
  ⟨B.toArray.modify i (·.set j X), by simp⟩

theorem Memory.getElem_bytes (B : Memory) (i : Fin p) (j : Fin q) : B.bytes[i][j] = B[i][j].bytes := by simp [bytes]

theorem Memory.bytes_put (B : Memory) (i : Fin p) (j : Fin q) (X : Block) :
    (B.put i j X).bytes = B.bytes.put i j X.bytes := by
  ext l hl : 1
  simp [bytes, put, Rfc9106.Memory.put, Array.getElem_modify, Vector.getElem_set]
  split <;> simp_all

def fillBlock (r : Fin t) (sl : Fin SL) (i : Fin p) (X : Vector (Vector Byte 8) (q / SL)) (B : Memory)
    (k : Fin (q / SL)) : Memory :=
  let j := column sl k
  if h : r.val = 0 → 2 ≤ j.val then
    let lz := Rfc9106.reference r i sl k (J r sl B[i][previous j] X[k]) h
    let Y := B[i][previous j].G B[lz.1][lz.2]
    B.put i j (if r.val = 0 then Y else Y.xor B[i][j])
  else B

theorem bytes_fillBlock (r sl i X) (B : Memory) (k) :
    (fillBlock r sl i X B k).bytes = Rfc9106.fillBlock r sl i X B.bytes k := by
  simp only [fillBlock, Rfc9106.fillBlock]
  split
  · rw [Memory.bytes_put, Memory.getElem_bytes, Memory.getElem_bytes, J_eq, Memory.at, Memory.getElem_bytes,
      ← Block.bytes_G, ← Block.bytes_xor, ← apply_ite]
  · rfl

def pass (B : Memory) (r : Fin t) : Memory :=
  (List.finRange SL).foldl (fun B sl => (List.finRange p).foldl (fun B i =>
    (List.finRange _).foldl (fillBlock r sl i (Argon2i.X r i sl)) B) B) B

theorem bytes_pass (B : Memory) (r : Fin t) : (pass B r).bytes = Rfc9106.pass B.bytes r := by
  simp only [pass_eq, fillSegment_eq]
  exact (List.foldl_hom _ fun _ _ => List.foldl_hom _ fun _ _ => List.foldl_hom _ fun _ _ =>
    (bytes_fillBlock ..).symm).symm

end Fast

recompile H

def V.fast (V1 : Vector Byte 64) : (n : Nat) → Vector (Vector Byte 64) n
  | 0 => #v[]
  | n + 1 =>
    let Vs := fast V1 n
    Vs.push (if h : n = 0 then V1 else H 64 Vs[n - 1])

@[csimp] theorem V.eq_fast : @V = @V.fast := by
  funext V1 n; induction n <;> simp_all [V, V.fast]

recompile H' H0

namespace Fast
variable [I : Inputs]

def start (H0 : Vector Byte 64) : Memory :=
  let zero := Block.ofBytes (ZERO 1024)
  .ofFn fun i => .ofFn fun j =>
    if h : j.val < 2 then .ofBytes (H' 1024 (H0 ++ LE32 j ++ LE32 i (by have := I.range; omega))) else zero

theorem bytes_start (H0 : Vector Byte 64) : (start H0).bytes = Rfc9106.start H0 := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => .trans ?_ (getElem_start H0 ⟨i, hi⟩ ⟨j, hj⟩).symm
  simp only [Memory.bytes, start, Vector.getElem_map, Vector.getElem_ofFn]
  split <;> exact Block.bytes_ofBytes _

omit I

def Argon2 (I : Inputs) : Vector Byte I.T :=
  let B := (List.finRange t).foldl pass (start H0)
  let C := (List.finRange p).foldl (fun C i => C ^^^ B[i][previous 0].bytes) (ZERO 1024)
  H' T C (by have := I.range; bound)

@[csimp] theorem Argon2_eq : @Rfc9106.Argon2 = @Argon2 := by
  funext I
  rw [Rfc9106.Argon2_eq, ← bytes_start, List.foldl_hom Memory.bytes fun _ _ => (bytes_pass ..).symm, C_eq]
  simp only [Memory.getElem_bytes, Argon2]

end Standards.Rfc9106.Fast
