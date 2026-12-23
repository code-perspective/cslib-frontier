/-
Equivalence proofs between `CslibFrontier.Crypto.Protocols.Scrypt.{ROMix, Scrypt}` and
`Standards.Rfc7914` (RFC 7914: The scrypt Password-Based Key Derivation Function).

Reference specification attribution:
  `Standards.Rfc7914` and its transitive `Standards.*` modules are derived from the upstream
  reference specification repository (Copyright (c) 2026 Anthropic PBC, licensed under
  MIT OR CC0-1.0, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).
-/

import CslibFrontier.Crypto.Protocols.Scrypt.Scrypt
import Standards.Rfc7914.Lemmas

namespace SpecEquiv.Rfc7914Scrypt

open Standards
open Cslib.Crypto (Byte xorByte xorBytes bytesToNatLE natToFixedBytesBE)
open Cslib.Crypto.ChaCha20 (ChaCha20State rotl32 addState loadLE32 storeLE32 serializeState)
open Cslib.Crypto.Protocols.Scrypt

/-! ## Section 1: Byte, List, and Vector representation bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofNatLT b.val b.isLt

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  ⟨b.toNat, b.isLt⟩

/-- Convert a `Cslib.Crypto` byte list to a `Standards.Bytes` list. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert a `Standards.Bytes` list to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- Convert a fixed-length `Cslib.Crypto` byte list to a `Vector Standards.Byte n`. -/
def toStdVector {n : Nat} (bs : List Cslib.Crypto.Byte) (h : bs.length = n) :
    Vector Standards.Byte n :=
  ⟨(toStdBytes bs).toArray, by simp [toStdBytes, h]⟩

/-- Convert a `Vector Standards.Byte n` to a `Cslib.Crypto` byte list. -/
def ofStdVector {n : Nat} (v : Vector Standards.Byte n) : List Cslib.Crypto.Byte :=
  ofStdBytes v.toList

@[local simp] theorem toStdByte_toNat (b : Cslib.Crypto.Byte) :
    (toStdByte b).toNat = b.val := rfl

@[local simp] theorem ofStdByte_val (b : Standards.Byte) :
    (ofStdByte b).val = b.toNat := rfl

@[local simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    ofStdByte (toStdByte b) = b := by
  ext; rfl

@[local simp] theorem toStdByte_ofStdByte (b : Standards.Byte) :
    toStdByte (ofStdByte b) = b := by
  apply BitVec.eq_of_toNat_eq; rfl

@[local simp] theorem toStdByte_zero : toStdByte (0 : Cslib.Crypto.Byte) = (0 : Standards.Byte) :=
  BitVec.eq_of_toNat_eq rfl

@[local simp] theorem ofStdByte_zero : ofStdByte (0 : Standards.Byte) = (0 : Cslib.Crypto.Byte) :=
  Fin.ext rfl

@[local simp] theorem toStdByte_xorByte (a b : Cslib.Crypto.Byte) :
    toStdByte (xorByte a b) = toStdByte a ^^^ toStdByte b := by
  apply BitVec.eq_of_toNat_eq
  simp [xorByte, toStdByte]

@[local simp] theorem ofStdByte_xor (a b : Standards.Byte) :
    ofStdByte (a ^^^ b) = xorByte (ofStdByte a) (ofStdByte b) := by
  ext
  simp [xorByte, ofStdByte]

@[local simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length :=
  List.length_map _

@[local simp] theorem length_ofStdBytes (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length :=
  List.length_map _

@[local simp] theorem length_ofStdVector {n : Nat} (v : Vector Standards.Byte n) :
    (ofStdVector v).length = n := by
  simp [ofStdVector]

@[local simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, List.map_map, Function.comp_def]

@[local simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, List.map_map, Function.comp_def]

@[local simp] theorem ofStdVector_toStdVector {n : Nat} (bs : List Cslib.Crypto.Byte)
    (h : bs.length = n) : ofStdVector (toStdVector bs h) = bs := by
  simp [ofStdVector, toStdVector]

@[local simp] theorem toStdVector_ofStdVector {n : Nat} (v : Vector Standards.Byte n) :
    toStdVector (ofStdVector v) (length_ofStdVector v) = v := by
  ext i hi
  simp [toStdVector, ofStdVector, toStdBytes, ofStdBytes]

@[local simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl
@[local simp] theorem ofStdBytes_nil : ofStdBytes [] = [] := rfl

@[local simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[local simp] theorem ofStdBytes_cons (b : Standards.Byte) (bs : Standards.Bytes) :
    ofStdBytes (b :: bs) = ofStdByte b :: ofStdBytes bs := rfl

@[local simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys :=
  List.map_append ..

@[local simp] theorem ofStdBytes_append (xs ys : Standards.Bytes) :
    ofStdBytes (xs ++ ys) = ofStdBytes xs ++ ofStdBytes ys :=
  List.map_append ..

@[local simp] theorem toStdBytes_take (k : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.take k) = (toStdBytes bs).take k :=
  List.map_take ..

@[local simp] theorem ofStdBytes_take (k : Nat) (bs : Standards.Bytes) :
    ofStdBytes (bs.take k) = (ofStdBytes bs).take k :=
  List.map_take ..

@[local simp] theorem toStdBytes_drop (k : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.drop k) = (toStdBytes bs).drop k :=
  List.map_drop ..

@[local simp] theorem ofStdBytes_drop (k : Nat) (bs : Standards.Bytes) :
    ofStdBytes (bs.drop k) = (ofStdBytes bs).drop k :=
  List.map_drop ..

@[local simp] theorem ofStdBytes_replicate (n : Nat) (b : Standards.Byte) :
    ofStdBytes (List.replicate n b) = List.replicate n (ofStdByte b) :=
  List.map_replicate ..

@[local simp] theorem toStdBytes_replicate (n : Nat) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) :=
  List.map_replicate ..

private theorem getElem_vector_xor {n : Nat} (x y : Vector Standards.Byte n) (i : Nat) (hi : i < n) :
    (x ^^^ y)[i] = x[i] ^^^ y[i] :=
  Vector.getElem_zipWith ..

@[local simp] theorem ofStdBytes_xorBytes {n : Nat} (x y : Vector Standards.Byte n) :
    xorBytes (ofStdVector x) (ofStdVector y) = ofStdVector (x ^^^ y) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [xorBytes, ofStdVector, ofStdBytes, List.getElem_zipWith, List.getElem_map,
    Vector.getElem_toList, getElem_vector_xor x y i hi, ofStdByte_xor]

@[local simp] theorem toStdBytes_xorBytes (x y : List Cslib.Crypto.Byte) :
    toStdBytes (xorBytes x y) = List.zipWith (· ^^^ ·) (toStdBytes x) (toStdBytes y) := by
  induction x generalizing y with
  | nil => simp [xorBytes]
  | cons a as ih =>
    cases y with
    | nil => simp [xorBytes]
    | cons b bs =>
      simp only [Cslib.Crypto.xorBytes_cons, toStdBytes_cons, toStdByte_xorByte,
        List.zipWith_cons_cons, ih]

theorem toStdBytes_injective : Function.Injective toStdBytes := fun x y h => by
  have := congrArg ofStdBytes h
  simpa using this

theorem toStdBytes_eq_ofStdVector_iff {n : Nat} (xs : List Cslib.Crypto.Byte)
    (v : Vector Standards.Byte n) :
    toStdBytes xs = v.toList ↔ xs = ofStdVector v := by
  constructor
  · intro h
    apply toStdBytes_injective
    simpa [ofStdVector] using h
  · rintro rfl
    simp [ofStdVector]

private theorem bytesToNatLE_ofStdBytes (bs : Standards.Bytes) :
    bytesToNatLE (ofStdBytes bs) = Standards.natOfBytesLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [ofStdBytes_cons, Cslib.Crypto.bytesToNatLE_cons, ofStdByte_val, ih]
    rfl

private theorem list_getElem_congr {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length) :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem getElem_flatten_of_const_len {α : Type*} (w : Nat) (hw : 0 < w)
    (ls : List (List α)) (hlen : ∀ l ∈ ls, l.length = w) (k : Nat) (hk : k < ls.flatten.length) :
    ls.flatten[k]'hk =
      (ls[k / w]'(by
        have hfl : ls.flatten.length = ls.length * w := by
          rw [List.length_flatten, List.sum_eq_length_nsmul _ w (fun n hn => by
            rcases List.mem_map.mp hn with ⟨l, hl, rfl⟩
            exact hlen l hl)]
          simp
        rw [hfl] at hk
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)))[k % w]'(by
        rw [hlen _ (List.getElem_mem _)]
        exact Nat.mod_lt k hw) := by
  induction ls generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    have ha : a.length = w := hlen a (by simp)
    have has : ∀ l ∈ as, l.length = w := fun l hl => hlen l (by simp [hl])
    simp only [List.flatten_cons, List.getElem_append]
    split
    · next hka =>
      have hklt : k < w := by omega
      simp [Nat.div_eq_of_lt hklt, Nat.mod_eq_of_lt hklt]
    · next hka =>
      have hkge : w ≤ k := by omega
      have hdiv : k / w = (k - w) / w + 1 := by
        rw [Nat.div_eq_sub_div hw hkge, Nat.add_comm]
      have hmod : k % w = (k - w) % w := by
        rw [Nat.mod_eq_sub_mod hkge]
      have hsub : k - a.length = k - w := by omega
      simp only [hsub, hdiv, hmod, List.getElem_cons_succ]
      exact ih has (k - w) (by simp only [List.flatten_cons, List.length_append] at hk; omega)

private theorem vector_toList_flatten {α : Type*} {m n : Nat} (v : Vector (Vector α n) m) :
    v.flatten.toList = (v.toList.map Vector.toList).flatten := by
  have hlen_rhs : (v.toList.map Vector.toList).flatten.length = m * n := by
    rw [List.length_flatten, List.sum_eq_length_nsmul _ n (fun x hx => by
      rcases List.mem_map.mp hx with ⟨l, hl, rfl⟩
      rcases List.mem_map.mp hl with ⟨w, _, rfl⟩
      exact w.length_toList)]
    simp
  refine List.ext_getElem (by simp [hlen_rhs]) fun k h1 h2 => ?_
  have hk : k < m * n := by simpa using h1
  have hn : 0 < n := by
    cases n with
    | zero => simp at hk
    | succ _ => exact Nat.succ_pos _
  rw [Vector.getElem_toList, Vector.getElem_flatten,
    getElem_flatten_of_const_len n hn (v.toList.map Vector.toList)
      (fun l hl => by rcases List.mem_map.mp hl with ⟨w, _, rfl⟩; exact w.length_toList) k h2]
  simp

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

/-! ## Section 2: Parameter predicates (RFC 7914 §§2, 6) -/

/-- Exact equivalence between `Standards.Rfc7914.Cost` and the cost-parameter clauses of
`Cslib.Crypto.Protocols.Scrypt.ValidScryptParams`. -/
theorem cost_iff (N r : Nat) :
    Standards.Rfc7914.Cost N r ↔ 1 < N ∧ (∃ k, N = 2 ^ k) ∧ N < 2 ^ (16 * r) ∧ 0 < r := by
  constructor
  · intro h
    have hpos := h.pos
    rcases h with ⟨h1, ⟨k, hk⟩, hhi⟩
    exact ⟨h1, ⟨k, hk⟩, by simpa [show 128 * r / 8 = 16 * r by omega] using hhi, hpos.2⟩
  · rintro ⟨h1, ⟨k, hk⟩, hhi, _⟩
    exact ⟨h1, ⟨k, hk⟩, by simpa [show 128 * r / 8 = 16 * r by omega] using hhi⟩

/-- Exact logical equivalence between `Cslib.Crypto.Protocols.Scrypt.ValidScryptParams` and
`Standards.Rfc7914.Parameters`. -/
theorem validScryptParams_iff_parameters (N r p dkLen : Nat) :
    ValidScryptParams N r p dkLen ↔ Standards.Rfc7914.Parameters N r p dkLen := by
  rw [ValidScryptParams, Standards.Rfc7914.Parameters, cost_iff]
  constructor
  · rintro ⟨h1, hpow, hhi, hr, hp0, hpmul, hdk0, hdkhi⟩
    have h128 : 0 < 128 * r := by omega
    exact ⟨⟨h1, hpow, hhi, hr⟩, ⟨hp0, (Nat.le_div_iff_mul_le h128).2 hpmul⟩, ⟨hdk0, hdkhi⟩⟩
  · rintro ⟨⟨h1, hpow, hhi, hr⟩, ⟨hp0, hpdiv⟩, ⟨hdk0, hdkhi⟩⟩
    have h128 : 0 < 128 * r := by omega
    exact ⟨h1, hpow, hhi, hr, hp0, (Nat.le_div_iff_mul_le h128).1 hpdiv, hdk0, hdkhi⟩

/-! ## Section 3: Salsa20/8 Core (RFC 7914 §3) -/

/-- Convert a 16-word `Standards.Rfc7914.Word` vector to a `ChaCha20State`. -/
def ofStdState (v : Vector Standards.Rfc7914.Word 16) : ChaCha20State :=
  { w0 := v[0].toNat, w1 := v[1].toNat, w2 := v[2].toNat, w3 := v[3].toNat
    w4 := v[4].toNat, w5 := v[5].toNat, w6 := v[6].toNat, w7 := v[7].toNat
    w8 := v[8].toNat, w9 := v[9].toNat, w10 := v[10].toNat, w11 := v[11].toNat
    w12 := v[12].toNat, w13 := v[13].toNat, w14 := v[14].toNat, w15 := v[15].toNat }

private theorem rotl32_eq_rotateLeft_toNat (x y : Standards.Rfc7914.Word) {k : Nat}
    (hk0 : 0 < k) (hk32 : k < 32) :
    rotl32 (x.toNat + y.toNat) k = ((x + y).rotateLeft k).toNat := by
  have hsum : (x.toNat + y.toNat) % 0x100000000 = (x + y).toNat := by
    simp [BitVec.toNat_add]
  unfold rotl32
  rw [hsum]
  set z : BitVec 32 := x + y
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 32
  · rw [show (0x100000000 : Nat) = 2 ^ 32 by decide]
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have hlt : z.toNat < 2 ^ 32 := z.isLt
    rw [decide_eq_true hi, Bool.true_and]
    rw [BitVec.testBit_toNat (x := z.rotateLeft k), BitVec.getLsbD_rotateLeft]
    simp only [hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hk32]
    by_cases hik : i < k
    · have hge : ¬ k ≤ i := by omega
      simp [hge, hik, BitVec.testBit_toNat]
    · have hle : k ≤ i := by omega
      have hge32 : 32 ≤ (32 - k) + i := by omega
      have hright : z.toNat.testBit ((32 - k) + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge32))
      simp [hle, hik, hright, BitVec.testBit_toNat]
  · have hge : 32 ≤ i := by omega
    have hL : ((((z.toNat <<< k) % 0x100000000) ||| (z.toNat >>> (32 - k)))).testBit i = false := by
      have h1 : ((z.toNat <<< k) % 0x100000000) < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have h2 : z.toNat >>> (32 - k) < 2 ^ 32 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) z.isLt
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.or_lt_two_pow h1 h2)
        (Nat.pow_le_pow_right (by decide) hge))
    have hR : (z.rotateLeft k).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (z.rotateLeft k).isLt
        (Nat.pow_le_pow_right (by decide) hge))
    rw [hL, hR]

/-- Equivalence of the Salsa20 quarter round on four 32-bit words. -/
theorem salsaQuarterRound_equiv (y0 y1 y2 y3 : Standards.Rfc7914.Word) :
    let z1 := y1 ^^^ (y0 + y3).rotateLeft 7
    let z2 := y2 ^^^ (z1 + y0).rotateLeft 9
    let z3 := y3 ^^^ (z2 + z1).rotateLeft 13
    let z0 := y0 ^^^ (z3 + z2).rotateLeft 18
    salsaQuarterRound y0.toNat y1.toNat y2.toNat y3.toNat =
      ⟨z0.toNat, z1.toNat, z2.toNat, z3.toNat⟩ := by
  dsimp only [salsaQuarterRound]
  rw [Nat.mod_eq_of_lt y0.isLt, Nat.mod_eq_of_lt y1.isLt,
    Nat.mod_eq_of_lt y2.isLt, Nat.mod_eq_of_lt y3.isLt]
  rw [rotl32_eq_rotateLeft_toNat y0 y3 (by decide) (by decide)]
  rw [← BitVec.toNat_xor]
  set z1 := y1 ^^^ (y0 + y3).rotateLeft 7
  rw [rotl32_eq_rotateLeft_toNat z1 y0 (by decide) (by decide)]
  rw [← BitVec.toNat_xor]
  set z2 := y2 ^^^ (z1 + y0).rotateLeft 9
  rw [rotl32_eq_rotateLeft_toNat z2 z1 (by decide) (by decide)]
  rw [← BitVec.toNat_xor]
  set z3 := y3 ^^^ (z2 + z1).rotateLeft 13
  rw [rotl32_eq_rotateLeft_toNat z3 z2 (by decide) (by decide)]
  rw [← BitVec.toNat_xor]

/-- Equivalence of `salsaColumnRound` and `Standards.Rfc7914.columnround`. -/
theorem salsaColumnRound_equiv (v : Vector Standards.Rfc7914.Word 16) :
    salsaColumnRound (ofStdState v) = ofStdState (Standards.Rfc7914.columnround v) := by
  simp only [salsaColumnRound, ofStdState, Standards.Rfc7914.columnround,
    Standards.Rfc7914.quarterround, salsaQuarterRound_equiv]
  ext <;> simp

/-- Equivalence of `salsaRowRound` and `Standards.Rfc7914.rowround`. -/
theorem salsaRowRound_equiv (v : Vector Standards.Rfc7914.Word 16) :
    salsaRowRound (ofStdState v) = ofStdState (Standards.Rfc7914.rowround v) := by
  simp only [salsaRowRound, ofStdState, Standards.Rfc7914.rowround,
    Standards.Rfc7914.quarterround, salsaQuarterRound_equiv]
  ext <;> simp

/-- Equivalence of `salsaDoubleRound` and `Standards.Rfc7914.doubleround`. -/
theorem salsaDoubleRound_equiv (v : Vector Standards.Rfc7914.Word 16) :
    salsaDoubleRound (ofStdState v) = ofStdState (Standards.Rfc7914.doubleround v) := by
  rw [salsaDoubleRound, Standards.Rfc7914.doubleround, salsaColumnRound_equiv, salsaRowRound_equiv]

private theorem loadWordLE32_equiv (T : Vector Standards.Byte 64) (i : Fin 16) :
    loadWordLE32 (ofStdVector T) i.val =
      (BitVec.ofNat 32 (natOfBytesLE (block 4 T.toList ⟨i.val, by simp⟩))).toNat := by
  have htake : (T.toList.drop (4 * i.val)).take 4 =
      [T[4 * i.val], T[4 * i.val + 1], T[4 * i.val + 2], T[4 * i.val + 3]] := by
    refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have hlt : T[4 * i.val].toNat + 256 * (T[4 * i.val + 1].toNat +
      256 * (T[4 * i.val + 2].toNat + 256 * T[4 * i.val + 3].toNat)) < 2 ^ 32 := by
    have h0 := T[4 * i.val].isLt
    have h1 := T[4 * i.val + 1].isLt
    have h2 := T[4 * i.val + 2].isLt
    have h3 := T[4 * i.val + 3].isLt
    omega
  simp only [loadWordLE32, loadLE32, ofStdVector, ofStdBytes, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show 4 * i.val < (T.toList.map ofStdByte).length by simp; omega),
    List.getElem?_eq_getElem (show 4 * i.val + 1 < (T.toList.map ofStdByte).length by simp; omega),
    List.getElem?_eq_getElem (show 4 * i.val + 2 < (T.toList.map ofStdByte).length by simp; omega),
    List.getElem?_eq_getElem (show 4 * i.val + 3 < (T.toList.map ofStdByte).length by simp; omega),
    Option.getD_some, List.getElem_map, ofStdByte_val, Vector.getElem_toList,
    toList_block, htake, natOfBytesLE, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem loadStateLE_equiv (T : Vector Standards.Byte 64) :
    loadStateLE (ofStdVector T) =
      ofStdState (Vector.ofFn fun i : Fin 16 =>
        BitVec.ofNat 32 (natOfBytesLE (block 4 T.toList ⟨i.val, by simp⟩))) := by
  have h := loadWordLE32_equiv T
  refine ChaCha20State.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [loadStateLE, ofStdState, Vector.getElem_ofFn]
  · exact h ⟨0, by decide⟩
  · exact h ⟨1, by decide⟩
  · exact h ⟨2, by decide⟩
  · exact h ⟨3, by decide⟩
  · exact h ⟨4, by decide⟩
  · exact h ⟨5, by decide⟩
  · exact h ⟨6, by decide⟩
  · exact h ⟨7, by decide⟩
  · exact h ⟨8, by decide⟩
  · exact h ⟨9, by decide⟩
  · exact h ⟨10, by decide⟩
  · exact h ⟨11, by decide⟩
  · exact h ⟨12, by decide⟩
  · exact h ⟨13, by decide⟩
  · exact h ⟨14, by decide⟩
  · exact h ⟨15, by decide⟩

private theorem addState_equiv (v w : Vector Standards.Rfc7914.Word 16) :
    addState (ofStdState v) (ofStdState w) = ofStdState (v + w) := by
  ext <;> simp [addState, ofStdState, BitVec.toNat_add]

private theorem toStdBytes_storeLE32 (w : Standards.Rfc7914.Word) :
    toStdBytes (storeLE32 w.toNat) = (bytesLE (n := 4) w).toList := by
  refine List.ext_getElem (by simp [storeLE32]) fun j hj _ => ?_
  have hj4 : j < 4 := by simpa [storeLE32] using hj
  apply BitVec.eq_of_toNat_eq
  match j, hj4 with
  | 0, _ =>
    simp [storeLE32, toStdBytes, toStdByte, bytesLE, BitVec.extractLsb']
  | 1, _ =>
    simp [storeLE32, toStdBytes, toStdByte, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  | 2, _ =>
    simp [storeLE32, toStdBytes, toStdByte, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  | 3, _ =>
    simp [storeLE32, toStdBytes, toStdByte, bytesLE, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem serializeState_equiv (v : Vector Standards.Rfc7914.Word 16) :
    toStdBytes (serializeState (ofStdState v)) =
      ((v.map (bytesLE (n := 4))).flatten).toList := by
  have h16 : (v.map (bytesLE (n := 4))).toList =
      [bytesLE (n := 4) v[0], bytesLE (n := 4) v[1], bytesLE (n := 4) v[2], bytesLE (n := 4) v[3],
       bytesLE (n := 4) v[4], bytesLE (n := 4) v[5], bytesLE (n := 4) v[6], bytesLE (n := 4) v[7],
       bytesLE (n := 4) v[8], bytesLE (n := 4) v[9], bytesLE (n := 4) v[10], bytesLE (n := 4) v[11],
       bytesLE (n := 4) v[12], bytesLE (n := 4) v[13], bytesLE (n := 4) v[14], bytesLE (n := 4) v[15]] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi16 : i < 16 := by simpa using hi
    match i, hi16 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
    | _ + 16, h => omega
  rw [vector_toList_flatten, h16]
  simp only [serializeState, ofStdState, toStdBytes_append, toStdBytes_storeLE32,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

/-- **Main Theorem (RFC 7914 §3, Salsa20/8 Core):** `Cslib.Crypto.Protocols.Scrypt.salsa20Core8`
agrees identically with `Standards.Rfc7914.Salsa` on all 64-byte inputs. -/
theorem salsa20Core8_equiv (T : Vector Standards.Byte 64) :
    toStdBytes (salsa20Core8 (ofStdVector T)) = (Standards.Rfc7914.Salsa T).toList := by
  unfold salsa20Core8 Standards.Rfc7914.Salsa Standards.Rfc7914.core
  rw [loadStateLE_equiv T]
  simp only [salsaDoubleRound_equiv, addState_equiv, serializeState_equiv]
  rfl

/-- `List Byte` form of `salsa20Core8_equiv`. -/
theorem salsa20Core8_equiv_of_length (input : List Cslib.Crypto.Byte) (h : input.length = 64) :
    toStdBytes (salsa20Core8 input) = (Standards.Rfc7914.Salsa (toStdVector input h)).toList := by
  simpa using salsa20Core8_equiv (toStdVector input h)

/-! ## Section 4: `scryptBlockMix` (RFC 7914 §4) -/

private theorem getElem_splitBlocks (blockSize count : Nat) (bs : List Cslib.Crypto.Byte)
    (i : Nat) (hi : i < count) :
    (splitBlocks blockSize count bs)[i]'(by rw [length_splitBlocks]; exact hi) =
      (bs.drop (blockSize * i)).take blockSize := by
  induction count generalizing bs i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [splitBlocks]
    | succ i =>
      simp only [splitBlocks, List.getElem_cons_succ]
      rw [ih (bs.drop blockSize) i (by omega), List.drop_drop,
        show blockSize * (i + 1) = blockSize + blockSize * i by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]

private theorem splitBlocks_ofStdVector {r : Nat} (B : Vector Standards.Byte (128 * r)) :
    splitBlocks 64 (2 * r) (ofStdVector B) =
      (Standards.Rfc7914.blocks r B).toList.map ofStdVector := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < 2 * r := by simpa using h1
  rw [getElem_splitBlocks 64 (2 * r) (ofStdVector B) i hi]
  simp [ofStdVector, Standards.Rfc7914.blocks, Standards.block]

private theorem blockMixLoop_getElem (H : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (x0 : List Cslib.Crypto.Byte) (bs : List (List Cslib.Crypto.Byte))
    (i : Nat) (hi : i < bs.length) :
    (blockMixLoop H x0 bs)[i]'(by rw [length_blockMixLoop]; exact hi) =
      (bs.take (i + 1)).foldl (fun x b => H (xorBytes x b)) x0 := by
  induction bs generalizing x0 i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [blockMixLoop]
    | succ i =>
      simp only [blockMixLoop, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (H (xorBytes x0 b)) i (by simpa using hi)

private theorem length_evenIndexed {α : Type*} : ∀ (l : List α),
    (evenIndexed l).length = (l.length + 1) / 2
  | [] => by simp [evenIndexed]
  | [_] => by simp [evenIndexed]
  | _ :: _ :: xs => by
    simp only [evenIndexed, List.length_cons, length_evenIndexed xs]
    omega

private theorem length_oddIndexed {α : Type*} : ∀ (l : List α),
    (oddIndexed l).length = l.length / 2
  | [] => by simp [oddIndexed]
  | [_] => by simp [oddIndexed]
  | _ :: _ :: xs => by
    simp only [oddIndexed, List.length_cons, length_oddIndexed xs]
    omega

private theorem getElem_evenIndexed {α : Type*} : ∀ (l : List α) (k : Nat) (hk : 2 * k < l.length),
    (evenIndexed l)[k]'(by rw [length_evenIndexed]; omega) = l[2 * k]
  | [], _, hk => by simp at hk
  | [_], 0, _ => rfl
  | [_], k + 1, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: xs, k + 1, hk => by
    simp only [evenIndexed, List.getElem_cons_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact getElem_evenIndexed xs k (by simp at hk; omega)

private theorem getElem_oddIndexed {α : Type*} : ∀ (l : List α) (k : Nat) (hk : 2 * k + 1 < l.length),
    (oddIndexed l)[k]'(by rw [length_oddIndexed]; omega) = l[2 * k + 1]
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: xs, k + 1, hk => by
    simp only [oddIndexed, List.getElem_cons_succ, show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
    exact getElem_oddIndexed xs k (by simp at hk; omega)

private theorem foldl_salsa_bridge (x0 : Vector Standards.Byte 64)
    (bs : List (Vector Standards.Byte 64)) :
    (bs.map ofStdVector).foldl (fun x b => salsa20Core8 (xorBytes x b)) (ofStdVector x0) =
      ofStdVector (bs.foldl (fun X B => Standards.Rfc7914.Salsa (X ^^^ B)) x0) := by
  induction bs generalizing x0 with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldl_cons, ofStdBytes_xorBytes]
    have hstep : salsa20Core8 (ofStdVector (x0 ^^^ b)) =
        ofStdVector (Standards.Rfc7914.Salsa (x0 ^^^ b)) := by
      rw [← toStdBytes_eq_ofStdVector_iff]
      exact salsa20Core8_equiv (x0 ^^^ b)
    rw [hstep]
    exact ih (Standards.Rfc7914.Salsa (x0 ^^^ b))

/-- **Main Theorem (RFC 7914 §4, `scryptBlockMix`):** `Cslib.Crypto.Protocols.Scrypt.scryptBlockMix`
agrees identically with `Standards.Rfc7914.scryptBlockMix` whenever `0 < r` and `B` has length
`128 * r`. -/
theorem scryptBlockMix_equiv (r : Nat) (hr : 0 < r) (B : Vector Standards.Byte (128 * r)) :
    toStdBytes (scryptBlockMix r (ofStdVector B)) =
      (Standards.Rfc7914.scryptBlockMix r B hr).toList := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < 128 * r := by simpa using h1
  set blkIdx := k / 64
  set off := k % 64
  have hblkIdx : blkIdx < 2 * r := by omega
  have hoff : off < 64 := Nat.mod_lt k (by decide)
  have hkEq : 64 * blkIdx + off = k := Nat.div_add_mod k 64
  have hR : (Standards.Rfc7914.scryptBlockMix r B hr).toList[k]'(by simpa using hk) =
      (Standards.Rfc7914.blocks r (Standards.Rfc7914.scryptBlockMix r B hr))[blkIdx][off] := by
    rw [Standards.Rfc7914.getElem_blocks]
    simp only [hkEq, Vector.getElem_toList]
  rw [hR, Standards.Rfc7914.getElem_scryptBlockMix B hr blkIdx hblkIdx]
  unfold scryptBlockMix blockMixWith
  set bs := splitBlocks 64 (2 * r) (ofStdVector B)
  set x0 := bs.getD (2 * r - 1) (List.replicate 64 0)
  set ys := blockMixLoop salsa20Core8 x0 bs
  have hbs_eq : bs = (Standards.Rfc7914.blocks r B).toList.map ofStdVector :=
    splitBlocks_ofStdVector B
  have hx0_eq : x0 = ofStdVector (Standards.Rfc7914.blocks r B)[2 * r - 1] := by
    simp only [x0, hbs_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 2 * r - 1 < ((Standards.Rfc7914.blocks r B).toList.map ofStdVector).length by simp; omega),
      Option.getD_some, List.getElem_map, Vector.getElem_toList]
  have hlen_ys : ys.length = 2 * r := by simp [ys, bs]
  have hmem64 : ∀ l ∈ evenIndexed ys ++ oddIndexed ys, l.length = 64 := fun l hl =>
    mem_blockMixLoop_length length_salsa20Core8 x0 bs l
      ((List.mem_append.mp hl).elim mem_of_mem_evenIndexed mem_of_mem_oddIndexed)
  have hflat_len : (evenIndexed ys ++ oddIndexed ys).flatten.length = 128 * r := by
    simpa [scryptBlockMix, blockMixWith, bs, x0, ys] using length_scryptBlockMix r (ofStdVector B)
  simp only [toStdBytes, List.getElem_map]
  rw [getElem_flatten_of_const_len 64 (by decide) (evenIndexed ys ++ oddIndexed ys) hmem64 k
    (by omega)]
  have heven_len : (evenIndexed ys).length = r := by rw [length_evenIndexed, hlen_ys]; omega
  have hodd_len : (oddIndexed ys).length = r := by rw [length_oddIndexed, hlen_ys]; omega
  by_cases hlt : blkIdx < r
  · have hsel : (evenIndexed ys ++ oddIndexed ys)[blkIdx]'(by rw [List.length_append, heven_len, hodd_len]; omega) =
        ofStdVector (Standards.Rfc7914.Y (fun X B => Standards.Rfc7914.Salsa (X ^^^ B))
          (Standards.Rfc7914.blocks r B) (2 * blkIdx) hr) := by
      rw [List.getElem_append_left (by omega), getElem_evenIndexed ys blkIdx (by omega)]
      have hloop := blockMixLoop_getElem salsa20Core8 x0 bs (2 * blkIdx) (by simp [bs]; omega)
      simp only [ys] at hloop ⊢
      rw [hloop, hbs_eq, hx0_eq, ← List.map_take, foldl_salsa_bridge]
      rfl
    have hidx : (if blkIdx < r then 2 * blkIdx else 2 * (blkIdx - r) + 1) = 2 * blkIdx :=
      ite_eq_left hlt
    rw [hidx]
    have hbyte := list_getElem_congr hsel (i := off) (by rw [hmem64 _ (List.getElem_mem _)]; exact hoff)
      (by simp [hoff])
    change toStdByte (((evenIndexed ys ++ oddIndexed ys)[blkIdx]'(by rw [List.length_append, heven_len, hodd_len]; omega))[off]'(by rw [hmem64 _ (List.getElem_mem _)]; exact hoff)) = _
    rw [hbyte]
    simp [ofStdVector, ofStdBytes]
  · have hsel : (evenIndexed ys ++ oddIndexed ys)[blkIdx]'(by rw [List.length_append, heven_len, hodd_len]; omega) =
        ofStdVector (Standards.Rfc7914.Y (fun X B => Standards.Rfc7914.Salsa (X ^^^ B))
          (Standards.Rfc7914.blocks r B) (2 * (blkIdx - r) + 1) hr) := by
      rw [List.getElem_append_right (by omega)]
      simp only [heven_len]
      rw [getElem_oddIndexed ys (blkIdx - r) (by omega)]
      have hloop := blockMixLoop_getElem salsa20Core8 x0 bs (2 * (blkIdx - r) + 1) (by simp [bs]; omega)
      simp only [ys] at hloop ⊢
      rw [hloop, hbs_eq, hx0_eq, ← List.map_take, foldl_salsa_bridge]
      rfl
    have hidx : (if blkIdx < r then 2 * blkIdx else 2 * (blkIdx - r) + 1) = 2 * (blkIdx - r) + 1 :=
      ite_eq_right hlt
    rw [hidx]
    have hbyte := list_getElem_congr hsel (i := off) (by rw [hmem64 _ (List.getElem_mem _)]; exact hoff)
      (by simp [hoff])
    change toStdByte (((evenIndexed ys ++ oddIndexed ys)[blkIdx]'(by rw [List.length_append, heven_len, hodd_len]; omega))[off]'(by rw [hmem64 _ (List.getElem_mem _)]; exact hoff)) = _
    rw [hbyte]
    simp [ofStdVector, ofStdBytes]

/-- `List Byte` form of `scryptBlockMix_equiv`. -/
theorem scryptBlockMix_equiv_of_length (r : Nat) (hr : 0 < r) (B : List Cslib.Crypto.Byte)
    (hB : B.length = 128 * r) :
    toStdBytes (scryptBlockMix r B) =
      (Standards.Rfc7914.scryptBlockMix r (toStdVector B hB) hr).toList := by
  simpa using scryptBlockMix_equiv r hr (toStdVector B hB)

/-! ## Section 5: `Integerify` and `scryptROMix` (RFC 7914 §5) -/

/-- **Main Theorem (RFC 7914 §5, `Integerify`):** `Cslib.Crypto.Protocols.Scrypt.integerify`
agrees identically with `Standards.Rfc7914.Integerify` whenever `0 < r` and `B` has length
`128 * r`. -/
theorem integerify_equiv (r : Nat) (hr : 0 < r) (B : Vector Standards.Byte (128 * r)) :
    integerify r (ofStdVector B) = Standards.Rfc7914.Integerify r B hr := by
  unfold integerify Standards.Rfc7914.Integerify
  rw [← bytesToNatLE_ofStdBytes]
  congr 1
  simp [Standards.Rfc7914.blocks, Standards.block, ofStdVector]

/-- `List Byte` form of `integerify_equiv`. -/
theorem integerify_equiv_of_length (r : Nat) (hr : 0 < r) (B : List Cslib.Crypto.Byte)
    (hB : B.length = 128 * r) :
    integerify r B = Standards.Rfc7914.Integerify r (toStdVector B hB) hr := by
  simpa using integerify_equiv r hr (toStdVector B hB)

/-- Equivalence of `Scrypt.lean`'s concrete index extractor `rfc7914Index` with
`Standards.Rfc7914.Integerify mod 2 ^ k`. -/
theorem rfc7914Index_equiv (r k : Nat) (hr : 0 < r) (x : Cslib.BitString (1024 * r)) :
    (rfc7914Index r k x).val =
      Standards.Rfc7914.Integerify r
        (toStdVector (blockBitsToBytes r x) (length_blockBitsToBytes r x)) hr % 2 ^ k := by
  simp only [rfc7914Index]
  rw [integerify_equiv_of_length r hr (blockBitsToBytes r x) (length_blockBitsToBytes r x)]

private theorem iterate_scryptBlockMix_equiv (r : Nat) (hr : 0 < r)
    (B : Vector Standards.Byte (128 * r)) (k : Nat) :
    (scryptBlockMix r)^[k] (ofStdVector B) =
      ofStdVector (Nat.iterate (fun X => Standards.Rfc7914.scryptBlockMix r X hr) k B) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.iterate, ih]
    rw [← toStdBytes_eq_ofStdVector_iff]
    exact scryptBlockMix_equiv r hr _

private theorem romixPhase2_equiv (r N : Nat) (hr : 0 < r) (hN : 0 < N)
    (B : Vector Standards.Byte (128 * r)) (k : Nat) (X : Vector Standards.Byte (128 * r)) :
    romixPhase2 (scryptBlockMix r) (integerify r)
      (romixPhase1 (scryptBlockMix r) N (ofStdVector B)).1 N k (ofStdVector X) =
      ofStdVector ((fun Y =>
        Standards.Rfc7914.scryptBlockMix r
          (Y ^^^ Nat.iterate (fun Z => Standards.Rfc7914.scryptBlockMix r Z hr)
            (Standards.Rfc7914.Integerify r Y hr % N) B) hr)^[k] X) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [romixPhase2]
    rw [integerify_equiv r hr X]
    set j := Standards.Rfc7914.Integerify r X hr % N
    have hj : j < N := Nat.mod_lt _ hN
    have hvj : (romixPhase1 (scryptBlockMix r) N (ofStdVector B)).1.getD j [] =
        ofStdVector (Nat.iterate (fun Z => Standards.Rfc7914.scryptBlockMix r Z hr) j B) := by
      have hlen : (romixPhase1 (scryptBlockMix r) N (ofStdVector B)).1.length = N :=
        length_romixPhase1_fst ..
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        romixPhase1_fst_getElem]
      exact iterate_scryptBlockMix_equiv r hr B j
    rw [hvj, ofStdBytes_xorBytes]
    have hbm : scryptBlockMix r (ofStdVector (X ^^^
        Nat.iterate (fun Z => Standards.Rfc7914.scryptBlockMix r Z hr) j B)) =
        ofStdVector (Standards.Rfc7914.scryptBlockMix r (X ^^^
          Nat.iterate (fun Z => Standards.Rfc7914.scryptBlockMix r Z hr) j B) hr) := by
      rw [← toStdBytes_eq_ofStdVector_iff]
      exact scryptBlockMix_equiv r hr _
    rw [hbm]
    exact ih _

/-- **Main Theorem (RFC 7914 §5, `scryptROMix`):** `Cslib.Crypto.Protocols.Scrypt.scryptROMix`
agrees identically with `Standards.Rfc7914.scryptROMix` for every valid cost parameter `Cost N r`
and `128 * r`-byte block `B`. -/
theorem scryptROMix_equiv (r N : Nat) (B : Vector Standards.Byte (128 * r))
    (h : Standards.Rfc7914.Cost N r) :
    toStdBytes (scryptROMix r N (ofStdVector B)) =
      (Standards.Rfc7914.scryptROMix r B N h).toList := by
  rw [toStdBytes_eq_ofStdVector_iff, Standards.Rfc7914.scryptROMix_eq]
  dsimp only [scryptROMix, romixWith]
  rw [romixPhase1_snd, iterate_scryptBlockMix_equiv r h.pos.2 B N,
    romixPhase2_equiv r N h.pos.2 h.pos.1 B N _]

/-- `List Byte` form of `scryptROMix_equiv`. -/
theorem scryptROMix_equiv_of_length (r N : Nat) (B : List Cslib.Crypto.Byte)
    (hB : B.length = 128 * r) (h : Standards.Rfc7914.Cost N r) :
    toStdBytes (scryptROMix r N B) =
      (Standards.Rfc7914.scryptROMix r (toStdVector B hB) N h).toList := by
  simpa using scryptROMix_equiv r N (toStdVector B hB) h

/-! ## Section 6: `PBKDF2`, `HMAC-SHA-256`, and top-level `scrypt` (RFC 7914 §6) -/

private theorem natToFixedBytesBE4_equiv (i : Nat) (hi : i < 2 ^ 32) :
    toStdBytes (natToFixedBytesBE 4 i).toList = (Standards.Rfc8018.INT i hi).toList := by
  refine List.ext_getElem (by simp [Standards.Rfc8018.INT]) fun j hj _ => ?_
  have hj4 : j < 4 := by simpa using hj
  apply BitVec.eq_of_toNat_eq
  simp only [toStdBytes, Cslib.Crypto.FixedBytes.toList, natToFixedBytesBE,
    Standards.Rfc8018.INT, Standards.bytesBE, Standards.bytesLE,
    List.getElem_map, List.getElem_ofFn, toStdByte_toNat, Vector.getElem_toList,
    Vector.getElem_reverse, Vector.getElem_ofFn, BitVec.extractLsb', BitVec.toNat_ofNat,
    BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]

private theorem pbkdf2BlockIter_equiv
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32) :
    ∀ (c : Nat),
      pbkdf2BlockIter prfCslib (ofStdBytes P) c
        (ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c + 1))[0]'(by omega)))
        (ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c + 1))[0]'(by omega))) =
        ofStdVector (Standards.Rfc8018.F prfStd P S ⟨c + 1, Nat.succ_pos c⟩ i h) := by
  have hgen : ∀ (k m : Nat),
      let u0 := (Standards.Rfc8018.U prfStd P S i h (m + 1))[m]'(by omega)
      let f0 := Standards.Rfc8018.F prfStd P S ⟨m + 1, Nat.succ_pos m⟩ i h
      pbkdf2BlockIter prfCslib (ofStdBytes P) k (ofStdVector u0) (ofStdVector f0) =
        ofStdVector (Standards.Rfc8018.F prfStd P S ⟨m + k + 1, Nat.succ_pos _⟩ i h) := by
    intro k
    induction k with
    | zero =>
      intro m
      simp [pbkdf2BlockIter]
    | succ k ih =>
      intro m
      dsimp only [pbkdf2BlockIter]
      have hU_next :
          prfCslib (ofStdBytes P)
            (ofStdVector ((Standards.Rfc8018.U prfStd P S i h (m + 1))[m]'(by omega))) =
          ofStdVector ((Standards.Rfc8018.U prfStd P S i h (m + 2))[m + 1]'(by omega)) := by
        rw [← toStdBytes_eq_ofStdVector_iff]
        have hlen : ((Standards.Rfc8018.U prfStd P S i h (m + 1))[m]'(by omega)).toList.length <
            prfStd.textMax := by
          simpa using prfStd.sizes
        rw [ofStdVector, h_prf P _ h.1 hlen]
        have hsucc := Standards.Rfc8018.getElem_U_succ prfStd P S (i := i) (h := h)
          (c := m + 2) (j := m) (by omega)
        have hlt := Standards.Rfc8018.getElem_U_of_lt prfStd P S (i := i) (h := h)
          (c := m + 2) (j := m) (by omega)
        rw [hsucc, hlt]
      rw [hU_next, ofStdBytes_xorBytes]
      have hF_succ :
          Standards.Rfc8018.F prfStd P S ⟨m + 1, Nat.succ_pos m⟩ i h ^^^
            (Standards.Rfc8018.U prfStd P S i h (m + 2))[m + 1]'(by omega) =
          Standards.Rfc8018.F prfStd P S ⟨m + 1 + 1, Nat.succ_pos _⟩ i h :=
        (Standards.Rfc8018.F_succ prfStd P S ⟨m + 1, Nat.succ_pos m⟩ i h).symm
      rw [hF_succ]
      have hstep := ih (m + 1)
      have heq : m + 1 + k + 1 = m + (k + 1) + 1 := by omega
      simpa [heq] using hstep
  intro c
  have h0 := hgen c 0
  dsimp only at h0
  have hF1 : Standards.Rfc8018.F prfStd P S ⟨1, by decide⟩ i h =
      (Standards.Rfc8018.U prfStd P S i h 1)[0]'(by decide) := by
    rw [Standards.Rfc8018.F_one, Standards.Rfc8018.getElem_U_zero _ _ _ (by decide)]
  have hU0 : (Standards.Rfc8018.U prfStd P S i h (c + 1))[0]'(by omega) =
      (Standards.Rfc8018.U prfStd P S i h 1)[0]'(by decide) :=
    Standards.Rfc8018.getElem_U_of_lt prfStd P S (i := i) (h := h) (c := c + 1) (j := 0) (by omega)
  rw [hF1] at h0
  rw [hU0]
  simpa only [Nat.zero_add] using h0

private theorem pbkdf2Block_equiv
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (c : Nat) (hc : 0 < c) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32) :
    pbkdf2Block prfCslib (ofStdBytes P) (ofStdBytes S) c i =
      ofStdVector (Standards.Rfc8018.F prfStd P S ⟨c, hc⟩ i h) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  dsimp only [pbkdf2Block]
  have hint : (natToFixedBytesBE 4 i).toList = ofStdBytes (Standards.Rfc8018.INT i h.2.2).toList := by
    apply toStdBytes_injective
    simp [natToFixedBytesBE4_equiv i h.2.2]
  rw [hint, ← ofStdBytes_append]
  have hu1 : prfCslib (ofStdBytes P) (ofStdBytes (S ++ (Standards.Rfc8018.INT i h.2.2).toList)) =
      ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c' + 1))[0]'(by omega)) := by
    rw [← toStdBytes_eq_ofStdVector_iff,
      h_prf P (S ++ (Standards.Rfc8018.INT i h.2.2).toList) h.1 (by simp; omega),
      Standards.Rfc8018.getElem_U_zero prfStd P S (by omega)]
  rw [hu1]
  exact pbkdf2BlockIter_equiv prfCslib prfStd h_prf P S i h c'

private theorem getElem_pbkdf2With
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    {hLen : Nat} (hh : 0 < hLen)
    (h_len : ∀ k m, (prfCslib k m).length = hLen)
    (P S : List Cslib.Crypto.Byte) {c : Nat} (hc : 0 < c) (dkLen : Nat)
    (k : Nat) (hk : k < dkLen) :
    (pbkdf2With prfCslib hLen P S c dkLen)[k]'(by
        rw [length_pbkdf2With hh h_len P S hc dkLen]; exact hk) =
      (pbkdf2Block prfCslib P S c (k / hLen + 1))[k % hLen]'(by
        rw [length_pbkdf2Block h_len P S hc]; exact Nat.mod_lt k hh) := by
  unfold pbkdf2With
  rw [List.getElem_take]
  simp only [flatMap_eq_flatten_map]
  rw [getElem_flatten_of_const_len hLen hh _ (fun l hl => by
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact length_pbkdf2Block h_len P S hc (i + 1))]
  simp

/-- **Main Theorem (RFC 8018 §5.2 / RFC 7914 §6, generic PBKDF2):** `pbkdf2With` agrees
identically with `Standards.Rfc8018.PBKDF2` for any matching PRF on all valid inputs. -/
theorem pbkdf2With_equiv
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_len : ∀ k m, (prfCslib k m).length = prfStd.hLen.val)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * prfStd.hLen.val)
    {DK : Vector Standards.Byte dkLen}
    (hPBKDF2 : Standards.Rfc8018.PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩ = some DK) :
    toStdBytes (pbkdf2With prfCslib prfStd.hLen.val (ofStdBytes P) (ofStdBytes S) c dkLen) =
      DK.toList := by
  have hsome := (Standards.Rfc8018.isSome_PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).1
    (by simp [hPBKDF2])
  refine List.ext_getElem (by
    rw [length_toStdBytes, length_pbkdf2With prfStd.hLen.2 h_len _ _ hc dkLen, Vector.length_toList])
    fun k h1 h2 => ?_
  have hk : k < dkLen := by simpa using h2
  have hblockLt : k / prfStd.hLen.val + 1 < 2 ^ 32 := by
    have hdiv : k / prfStd.hLen.val < 2 ^ 32 - 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le hk (by rw [Nat.mul_comm]; exact hdkMax))
    omega
  have hF_dom : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧
      k / prfStd.hLen.val + 1 < 2 ^ 32 := ⟨hsome.2.1, hsome.2.2, hblockLt⟩
  simp only [toStdBytes, List.getElem_map]
  rw [getElem_pbkdf2With prfCslib prfStd.hLen.2 h_len (ofStdBytes P) (ofStdBytes S) hc dkLen k hk]
  rw [Vector.getElem_toList,
    Standards.Rfc8018.getElem_PBKDF2 prfStd P S hPBKDF2 k hk hF_dom]
  have hblk := pbkdf2Block_equiv prfCslib prfStd h_prf P S c hc (k / prfStd.hLen.val + 1) hF_dom
  have hbyte := list_getElem_congr hblk (i := k % prfStd.hLen.val)
    (by rw [length_pbkdf2Block h_len _ _ hc]; exact Nat.mod_lt k prfStd.hLen.2)
    (by simp [Nat.mod_lt k prfStd.hLen.2])
  rw [hbyte]
  simp [ofStdVector, ofStdBytes]

/-- **Main Theorem (RFC 7914 §6, `PBKDF2-HMAC-SHA256`):** `pbkdf2HMACSHA256` agrees identically
with `Standards.Rfc7914.PBKDF2_HMAC_SHA256` given HMAC-SHA-256 equivalence `h_hmac_sha256`. -/
theorem pbkdf2HMACSHA256_equiv
    (h_hmac_sha256 : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : Standards.Bytes) (c dkLen : Nat)
    (h : Standards.Rfc7914.Takes P S ∧ 0 < c ∧ 0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32) :
    toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) c dkLen) =
      (Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S c dkLen h).toList := by
  exact pbkdf2With_equiv Cslib.Crypto.HMAC.hmacSHA256Bytes
    (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
    Cslib.Crypto.HMAC.length_hmacSHA256Bytes
    (fun k m hk hm => h_hmac_sha256 k m hk (by
      change m.length < 2 ^ 61 - 64 at hm; omega))
    P S c dkLen h.2.1 h.2.2.1 h.2.2.2
    (Standards.Rfc7914.PBKDF2_HMAC_SHA256_eq P S c h)

private theorem xorBothPads_fst (bs : List Cslib.Crypto.Byte) :
    (Cslib.Crypto.HMAC.Internal.xorBothPads bs).1 =
      bs.map fun b => xorByte b ⟨0x36, by decide⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [Cslib.Crypto.HMAC.Internal.xorBothPads, ih, xorByte]

private theorem xorBothPads_snd (bs : List Cslib.Crypto.Byte) :
    (Cslib.Crypto.HMAC.Internal.xorBothPads bs).2 =
      bs.map fun b => xorByte b ⟨0x5c, by decide⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [Cslib.Crypto.HMAC.Internal.xorBothPads, ih, xorByte]

private theorem map_xorByte_ofStdVector {n : Nat} (v : Vector Standards.Byte n) (c : Standards.Byte) :
    (ofStdVector v).map (fun b => xorByte b (ofStdByte c)) =
      ofStdVector (v ^^^ Vector.replicate n c) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [ofStdVector, ofStdBytes, List.getElem_map, Vector.getElem_toList,
    getElem_vector_xor v (Vector.replicate n c) i hi, Vector.getElem_replicate, ofStdByte_xor]

/-- Helper bridge: `Cslib.Crypto.HMAC.hmacSHA256Bytes` agrees with
`Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes` given SHA-256 equivalence `h_sha256`. -/
theorem hmacSHA256Bytes_equiv_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (K text : Standards.Bytes) (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList := by
  have hshort : ∀ (H : Standards.Hash) (hB : H.B = 64) (hMax : H.max = 2 ^ 61)
      (h_hash : ∀ (M : Standards.Bytes) (hM : M.length < H.max),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) = (H M hM).toList)
      (K0 : Standards.Bytes) (hK0 : K0.length ≤ H.B) (hT' : H.B + text.length < H.max),
      let kb := ofStdBytes K0 ++ List.replicate (64 - (ofStdBytes K0).length) 0
      toStdBytes (Cslib.Crypto.SHA2.sha256Bytes
        ((Cslib.Crypto.HMAC.Internal.xorBothPads kb).2 ++
          Cslib.Crypto.SHA2.sha256Bytes ((Cslib.Crypto.HMAC.Internal.xorBothPads kb).1 ++ ofStdBytes text))) =
        (Standards.Rfc2104.HMAC.short H K0 text ⟨hK0, hT'⟩).toList := by
    intro H hB hMax h_hash K0 hK0 hT'
    dsimp only
    set S1 : Vector Standards.Byte H.B :=
      (Standards.first K0.length K0 ++ Vector.replicate (H.B - K0.length) (0x00 : Standards.Byte)).cast
        (by omega)
    have hkb : ofStdBytes K0 ++ List.replicate (64 - (ofStdBytes K0).length) 0 = ofStdVector S1 := by
      refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      have hiB : i < H.B := by simp at hi; omega
      rw [List.getElem_append]
      simp only [ofStdVector, ofStdBytes, S1, Vector.getElem_toList, Vector.getElem_cast,
        Vector.getElem_append, List.getElem_map, List.length_map]
      split
      · simp [Standards.first]
      · simp [List.getElem_replicate]
        rfl
    rw [xorBothPads_fst, xorBothPads_snd, hkb]
    have h36 : (⟨0x36, by decide⟩ : Cslib.Crypto.Byte) = ofStdByte 0x36 := rfl
    have h5c : (⟨0x5c, by decide⟩ : Cslib.Crypto.Byte) = ofStdByte 0x5C := rfl
    rw [h36, h5c, map_xorByte_ofStdVector, map_xorByte_ofStdVector]
    simp only [ofStdVector, ← ofStdBytes_append]
    have hinner_len : ((S1 ^^^ Standards.Rfc2104.ipad H.B).toList ++ text).length < H.max := by
      simp [Standards.Rfc2104.ipad]; omega
    have hinner : Cslib.Crypto.SHA2.sha256Bytes
        (ofStdBytes ((S1 ^^^ Vector.replicate H.B 0x36).toList ++ text)) =
        ofStdBytes (H ((S1 ^^^ Standards.Rfc2104.ipad H.B).toList ++ text) hinner_len).toList := by
      apply toStdBytes_injective
      simpa [Standards.Rfc2104.ipad] using h_hash _ hinner_len
    rw [hinner, ← ofStdBytes_append]
    have houter_len : ((S1 ^^^ Standards.Rfc2104.opad H.B) ++
        H ((S1 ^^^ Standards.Rfc2104.ipad H.B).toList ++ text) hinner_len).toList.length < H.max := by
      have := H.sizes
      simp [Standards.Rfc2104.opad]; omega
    have houter := h_hash _ houter_len
    simpa [S1, Standards.Rfc2104.HMAC.short, Standards.Rfc2104.ipad, Standards.Rfc2104.opad,
      Vector.toList_append] using houter
  unfold Cslib.Crypto.HMAC.hmacSHA256Bytes Cslib.Crypto.HMAC.Internal.hmacOuterInput
    Cslib.Crypto.HMAC.Internal.keyBlockList Standards.Rfc2104.HMAC
  by_cases hgt : 64 < K.length
  · have hlen_gt : 64 < (ofStdBytes K).length := by simpa using hgt
    have hkey_hash : Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes K) =
        ofStdBytes (Standards.Fips180.SHA256.bytes K hK).toList := by
      apply toStdBytes_injective
      simpa using h_sha256 K hK
    have hcond : K.length > Standards.Fips180.SHA256.bytes.B := hgt
    simp only [hlen_gt, ↓reduceIte, hkey_hash, hcond, ↓reduceDIte]
    exact hshort Standards.Fips180.SHA256.bytes rfl rfl h_sha256
      (Standards.Fips180.SHA256.bytes K hK).toList (by simp) hT
  · have hlen_le : ¬ 64 < (ofStdBytes K).length := by simpa using hgt
    have hcond : ¬ K.length > Standards.Fips180.SHA256.bytes.B := hgt
    simp only [hlen_le, ↓reduceIte, hcond, ↓reduceDIte]
    exact hshort Standards.Fips180.SHA256.bytes rfl rfl h_sha256 K (by omega) hT

/-- **Pointwise Main Theorem (RFC 7914 §6, `scrypt`):** `Cslib.Crypto.Protocols.Scrypt.scrypt`
agrees identically with `Standards.Rfc7914.scrypt` assuming agreement of the two
`PBKDF2-HMAC-SHA256` invocations (Step 1 and Step 3). -/
theorem scrypt_equiv_of_pbkdf2_at
    (P S : Standards.Bytes) (N r p dkLen : Nat)
    (h : Standards.Rfc7914.Parameters N r p dkLen) (hP : Standards.Rfc7914.Takes P S)
    (hStep1 :
      have hr : 0 < r := h.1.pos.2
      have hB0 : 0 < p * (128 * r) ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32 :=
        ⟨Nat.mul_pos h.2.1.1 (by omega), (Nat.le_div_iff_mul_le (by omega)).1 h.2.1.2⟩
      toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) 1 (p * (128 * r))) =
        (Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r))
          ⟨hP, Nat.one_pos, hB0.1, hB0.2⟩).toList)
    (hStep3 :
      have hr : 0 < r := h.1.pos.2
      have hB0 : 0 < p * (128 * r) ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32 :=
        ⟨Nat.mul_pos h.2.1.1 (by omega), (Nat.le_div_iff_mul_le (by omega)).1 h.2.1.2⟩
      let B₀ := Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r))
        ⟨hP, Nat.one_pos, hB0.1, hB0.2⟩
      let B' : Vector (Vector Standards.Byte (128 * r)) p :=
        Vector.ofFn fun i : Fin p =>
          Standards.Rfc7914.scryptROMix r
            (Standards.block (128 * r) B₀.toList
              (i.cast (by simp only [Vector.length_toList]; exact (Nat.mul_div_cancel p (by omega)).symm))) N h.1
      have hTakesB' : Standards.Rfc7914.Takes P B'.flatten.toList := by
        refine ⟨hP.1, ?_⟩
        simp only [Vector.length_toList]
        have := hB0.2
        omega
      toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes B'.flatten.toList) 1 dkLen) =
        (Standards.Rfc7914.PBKDF2_HMAC_SHA256 P B'.flatten.toList 1 dkLen
          ⟨hTakesB', Nat.one_pos, h.2.2.1, h.2.2.2⟩).toList) :
    toStdBytes (scrypt (ofStdBytes P) (ofStdBytes S) N r p dkLen) =
      (Standards.Rfc7914.scrypt P S N r p dkLen h hP).toList := by
  have hr : 0 < r := h.1.pos.2
  have hB0 : 0 < p * (128 * r) ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32 :=
    ⟨Nat.mul_pos h.2.1.1 (by omega), (Nat.le_div_iff_mul_le (by omega)).1 h.2.1.2⟩
  have h1 : Standards.Rfc7914.Takes P S ∧ 0 < 1 ∧ 0 < p * (128 * r) ∧
      p * (128 * r) ≤ (2 ^ 32 - 1) * 32 := ⟨hP, Nat.one_pos, hB0.1, hB0.2⟩
  have h2 : p = (Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r)) h1).toList.length /
      (128 * r) := by
    simp only [Vector.length_toList]
    exact (Nat.mul_div_cancel p (by omega)).symm
  set B₀ := Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r)) h1
  set B' : Vector (Vector Standards.Byte (128 * r)) p :=
    Vector.ofFn fun i : Fin p =>
      Standards.Rfc7914.scryptROMix r
        (Standards.block (128 * r) B₀.toList (i.cast h2)) N h.1
  have h3 : Standards.Rfc7914.Takes P B'.flatten.toList ∧ 0 < 1 ∧ 0 < dkLen ∧
      dkLen ≤ (2 ^ 32 - 1) * 32 := by
    refine ⟨⟨hP.1, ?_⟩, Nat.one_pos, h.2.2.1, h.2.2.2⟩
    simp only [Vector.length_toList]
    have := hB0.2
    omega
  rw [Standards.Rfc7914.scrypt_eq P S h hP h1 h2 h3]
  have hinit : pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) 1 (p * (128 * r)) =
      ofStdVector B₀ := (toStdBytes_eq_ofStdVector_iff _ _).1 hStep1
  have hblocks : splitBlocks (128 * r) p (ofStdVector B₀) =
      (Vector.ofFn fun i : Fin p => Standards.block (128 * r) B₀.toList (i.cast h2)).toList.map
        ofStdVector := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hip : i < p := by simpa using hi
    rw [getElem_splitBlocks (128 * r) p (ofStdVector B₀) i hip]
    simp [ofStdVector, Standards.block]
  have hmixed : ((splitBlocks (128 * r) p (ofStdVector B₀)).map (scryptROMix r N)).flatten =
      ofStdBytes B'.flatten.toList := by
    rw [hblocks, List.map_map]
    have hmap : (Vector.ofFn fun i : Fin p =>
          Standards.block (128 * r) B₀.toList (i.cast h2)).toList.map
          (scryptROMix r N ∘ ofStdVector) =
        B'.toList.map ofStdVector := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hip : i < p := by simpa using hi
      simp only [B', List.getElem_map, Function.comp_apply, Vector.getElem_toList,
        Vector.getElem_ofFn]
      rw [← toStdBytes_eq_ofStdVector_iff]
      exact scryptROMix_equiv r N _ h.1
    rw [hmap, vector_toList_flatten]
    simp only [ofStdBytes, List.map_flatten, List.map_map, Function.comp_def]
    rfl
  dsimp only [scrypt]
  rw [hinit, hmixed]
  exact hStep3

/-- **Main Theorem (RFC 7914 §6, `scrypt` parameterized by `h_pbkdf2`):**
`Cslib.Crypto.Protocols.Scrypt.scrypt` agrees identically with `Standards.Rfc7914.scrypt` under
`Standards.Rfc7914.Parameters` and `Standards.Rfc7914.Takes`, given `PBKDF2-HMAC-SHA256`
equivalence at `c = 1`. -/
theorem scrypt_equiv_of_pbkdf2
    (h_pbkdf2 : ∀ (P S : Standards.Bytes) (dkLen : Nat)
        (h : Standards.Rfc7914.Takes P S ∧ 0 < 1 ∧ 0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32),
        toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) 1 dkLen) =
          (Standards.Rfc7914.PBKDF2_HMAC_SHA256 P S 1 dkLen h).toList)
    (P S : Standards.Bytes) (N r p dkLen : Nat)
    (h : Standards.Rfc7914.Parameters N r p dkLen) (hP : Standards.Rfc7914.Takes P S) :
    toStdBytes (scrypt (ofStdBytes P) (ofStdBytes S) N r p dkLen) =
      (Standards.Rfc7914.scrypt P S N r p dkLen h hP).toList :=
  scrypt_equiv_of_pbkdf2_at P S N r p dkLen h hP (h_pbkdf2 P S _ _) (h_pbkdf2 P _ dkLen _)

/-- **Main Theorem (RFC 7914 §6, `scrypt` parameterized by `h_hmac_sha256`):**
`Cslib.Crypto.Protocols.Scrypt.scrypt` agrees identically with `Standards.Rfc7914.scrypt` under
`Standards.Rfc7914.Parameters` and `Standards.Rfc7914.Takes`, given `HMAC-SHA-256` equivalence. -/
theorem scrypt_equiv_of_hmac_sha256
    (h_hmac_sha256 : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : Standards.Bytes) (N r p dkLen : Nat)
    (h : Standards.Rfc7914.Parameters N r p dkLen) (hP : Standards.Rfc7914.Takes P S) :
    toStdBytes (scrypt (ofStdBytes P) (ofStdBytes S) N r p dkLen) =
      (Standards.Rfc7914.scrypt P S N r p dkLen h hP).toList :=
  scrypt_equiv_of_pbkdf2 (fun P S dkLen h' => pbkdf2HMACSHA256_equiv h_hmac_sha256 P S 1 dkLen h')
    P S N r p dkLen h hP

/-- **Main Theorem (RFC 7914 §6, `scrypt` parameterized by `h_sha256`):**
`Cslib.Crypto.Protocols.Scrypt.scrypt` agrees identically with `Standards.Rfc7914.scrypt` under
`Standards.Rfc7914.Parameters` and `Standards.Rfc7914.Takes`, given `SHA-256` equivalence. -/
theorem scrypt_equiv_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (P S : Standards.Bytes) (N r p dkLen : Nat)
    (h : Standards.Rfc7914.Parameters N r p dkLen) (hP : Standards.Rfc7914.Takes P S) :
    toStdBytes (scrypt (ofStdBytes P) (ofStdBytes S) N r p dkLen) =
      (Standards.Rfc7914.scrypt P S N r p dkLen h hP).toList :=
  scrypt_equiv_of_hmac_sha256 (hmacSHA256Bytes_equiv_of_sha256 h_sha256) P S N r p dkLen h hP

/-- **Main Theorem (RFC 7914 §6, `ValidScryptParams` entry point):** stated directly on
`Cslib.Crypto.Protocols.Scrypt.ValidScryptParams` and `List Cslib.Crypto.Byte` inputs. -/
theorem scrypt_equiv_validParams
    (h_hmac_sha256 : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : List Cslib.Crypto.Byte) (N r p dkLen : Nat)
    (hValid : ValidScryptParams N r p dkLen)
    (hTakes : Standards.Rfc7914.Takes (toStdBytes P) (toStdBytes S)) :
    toStdBytes (scrypt P S N r p dkLen) =
      (Standards.Rfc7914.scrypt (toStdBytes P) (toStdBytes S) N r p dkLen
        ((validScryptParams_iff_parameters N r p dkLen).1 hValid) hTakes).toList := by
  simpa using scrypt_equiv_of_hmac_sha256 h_hmac_sha256 (toStdBytes P) (toStdBytes S)
    N r p dkLen ((validScryptParams_iff_parameters N r p dkLen).1 hValid) hTakes

/-! ## Section 7: Non-vacuity witnesses (standard axioms only) -/

/-- Non-vacuity of RFC 7914 parameter and input-length preconditions (`N = 16, r = 1, p = 1,
dkLen = 64` and multi-lane `N = 4, r = 2, p = 2, dkLen = 32`). -/
example :
    ValidScryptParams 16 1 1 64 ∧
    Standards.Rfc7914.Parameters 16 1 1 64 ∧
    Standards.Rfc7914.Takes [] [] ∧
    ValidScryptParams 4 2 2 32 ∧
    Standards.Rfc7914.Parameters 4 2 2 32 := by
  have h1 : ValidScryptParams 16 1 1 64 :=
    ⟨by decide, ⟨4, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h2 : ValidScryptParams 4 2 2 32 :=
    ⟨by decide, ⟨2, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨h1, (validScryptParams_iff_parameters 16 1 1 64).1 h1,
    ⟨by decide, by decide⟩, h2, (validScryptParams_iff_parameters 4 2 2 32).1 h2⟩

/-- Non-vacuity of `salsa20Core8_equiv`, `scryptBlockMix_equiv`, `integerify_equiv`, and
`scryptROMix_equiv` on concrete inputs. -/
example :
    toStdBytes (salsa20Core8 (ofStdVector (Vector.replicate 64 0))) =
      (Standards.Rfc7914.Salsa (Vector.replicate 64 0)).toList ∧
    toStdBytes (scryptBlockMix 1 (ofStdVector (Vector.replicate 128 0))) =
      (Standards.Rfc7914.scryptBlockMix 1 (Vector.replicate 128 0) (by decide)).toList ∧
    integerify 1 (ofStdVector (Vector.replicate 128 0)) =
      Standards.Rfc7914.Integerify 1 (Vector.replicate 128 0) (by decide) ∧
    toStdBytes (scryptROMix 1 16 (ofStdVector (Vector.replicate 128 0))) =
      (Standards.Rfc7914.scryptROMix 1 (Vector.replicate 128 0) 16
        ⟨by decide, ⟨4, by decide⟩, by decide⟩).toList :=
  ⟨salsa20Core8_equiv _, scryptBlockMix_equiv 1 (by decide) _,
    integerify_equiv 1 (by decide) _, scryptROMix_equiv 1 16 _ ⟨by decide, ⟨4, by decide⟩, by decide⟩⟩

/-- Non-vacuity of `pbkdf2With_equiv`: instantiated with a concrete 32-byte constant-zero PRF so
every precondition (including `h_prf` and `hPBKDF2 = some DK`) is simultaneously satisfied. -/
example :
    let prfStd : Standards.Rfc8018.PRF :=
      { hLen := ⟨32, by decide⟩
        keyMax := 100
        textMax := 100
        apply := fun _ _ _ => Vector.replicate 32 0
        sizes := by decide }
    let prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte :=
      fun _ _ => List.replicate 32 0
    ∃ (DK : Vector Standards.Byte 64),
      Standards.Rfc8018.PBKDF2 prfStd [] [] ⟨2, by decide⟩ ⟨64, by decide⟩ = some DK ∧
      toStdBytes (pbkdf2With prfCslib 32 [] [] 2 64) = DK.toList := by
  intro prfStd prfCslib
  have hsome : (Standards.Rfc8018.PBKDF2 prfStd [] [] ⟨2, by decide⟩ ⟨64, by decide⟩).isSome :=
    (Standards.Rfc8018.isSome_PBKDF2 prfStd [] [] ⟨2, by decide⟩ ⟨64, by decide⟩).2
      ⟨by decide, by decide, by decide⟩
  obtain ⟨DK, hDK⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨DK, hDK, ?_⟩
  exact pbkdf2With_equiv prfCslib prfStd
    (fun _ _ => List.length_replicate)
    (fun _ _ _ _ => by
      dsimp only [prfCslib, prfStd]
      rw [toStdBytes_replicate, toStdByte_zero, Vector.toList_replicate])
    [] [] 2 64 (by decide) (by decide) (by decide) hDK

end SpecEquiv.Rfc7914Scrypt
