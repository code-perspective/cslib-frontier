/-
Equivalence proofs between `CslibFrontier.Crypto.Protocols.Scrypt.{ROMix, Scrypt}` PBKDF2
definitions (`pbkdf2BlockIter`, `pbkdf2Block`, `pbkdf2With`, `pbkdf2HMACSHA256`) and both:
  * `Standards.Rfc8018` (RFC 8018, PKCS #5 v2.1, Section 5.2 and Appendix B.1.2)
  * `Standards.Sp800132` (NIST SP 800-132, Section 5.3)

Reference specification attribution:
  `Standards.Rfc8018`, `Standards.Sp800132`, `Standards.Fips198`, and their transitive
  `Standards.*` modules are derived from the upstream reference specification repository
  (Copyright (c) 2026 Anthropic PBC, licensed under MIT OR CC0-1.0,
  commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).
-/

import CslibFrontier.Crypto.Protocols.Scrypt.Scrypt
import Standards.Rfc8018.Lemmas
import Standards.Sp800132.Lemmas
import Standards.Fips198.Lemmas

namespace SpecEquiv.Rfc8018Sp800132Pbkdf2

open Standards
open Cslib.Crypto (Byte xorByte xorBytes natToFixedBytesBE byteBitsBE bytesToBitsBE)
open Cslib.Crypto.HMAC (hmacSHA256Bytes length_hmacSHA256Bytes)
open Cslib.Crypto.Protocols.Scrypt

/-! ## Section 1: Byte, Bit, List, Vector, and Counter Bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `Cslib.Crypto` byte list to a `Standards.Bytes` list. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert a `Standards.Bytes` list to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- Convert a `Vector Standards.Byte n` to a `Cslib.Crypto` byte list. -/
def ofStdVector {n : Nat} (v : Vector Standards.Byte n) : List Cslib.Crypto.Byte :=
  ofStdBytes v.toList

@[local simp] theorem toStdByte_toNat (b : Cslib.Crypto.Byte) :
    (toStdByte b).toNat = b.val := by
  simp [toStdByte]

@[local simp] theorem ofStdByte_val (b : Standards.Byte) :
    (ofStdByte b).val = b.toNat := rfl

@[local simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    ofStdByte (toStdByte b) = b := by
  simp [ofStdByte, toStdByte]

@[local simp] theorem toStdByte_ofStdByte (b : Standards.Byte) :
    toStdByte (ofStdByte b) = b := by
  simp [ofStdByte, toStdByte]

@[local simp] theorem toStdByte_zero :
    toStdByte (0 : Cslib.Crypto.Byte) = (0 : Standards.Byte) := rfl

@[local simp] theorem ofStdByte_zero :
    ofStdByte (0 : Standards.Byte) = (0 : Cslib.Crypto.Byte) := rfl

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

@[local simp] theorem ofStdBytes_replicate (n : Nat) (b : Standards.Byte) :
    ofStdBytes (List.replicate n b) = List.replicate n (ofStdByte b) :=
  List.map_replicate ..

@[local simp] theorem toStdBytes_replicate (n : Nat) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) :=
  List.map_replicate ..

theorem toStdBytes_injective : Function.Injective toStdBytes := fun _ _ h => by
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

private theorem getElem_vector_byte_xor {n : Nat} (x y : Vector Standards.Byte n)
    (i : Nat) (hi : i < n) :
    (x ^^^ y)[i] = x[i] ^^^ y[i] :=
  Vector.getElem_zipWith ..

@[local simp] theorem xorBytes_ofStdVector {n : Nat} (x y : Vector Standards.Byte n) :
    xorBytes (ofStdVector x) (ofStdVector y) = ofStdVector (x ^^^ y) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [xorBytes, ofStdVector, ofStdBytes, List.getElem_zipWith, List.getElem_map,
    Vector.getElem_toList, getElem_vector_byte_xor x y i hi, ofStdByte_xor]

/-- `Cslib.Crypto.byteBitsBE` matches `Standards.bitsMsb` on `toStdByte`. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    byteBitsBE b = (Standards.bitsMsb (toStdByte b)).toList := by
  have hrev : (byteBitsBE b).reverse = Cslib.BitString.lowBits 8 b.val :=
    Cslib.BitString.binaryWord_reverse_eq_lowBits b.isLt
  have hlsb : (Standards.bitsLsb (toStdByte b)).toList = Cslib.BitString.lowBits 8 b.val := by
    rw [Cslib.BitString.lowBits_eq_ofFn]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [Standards.bitsLsb, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_ofFn,
      toStdByte]
    change (BitVec.ofFin b)[i]'(by simpa using hi) = b.val.testBit i
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofFin]
  have hmsb : (Standards.bitsMsb (toStdByte b)).toList =
      (Standards.bitsLsb (toStdByte b)).toList.reverse := by
    simp [Standards.bitsMsb]
  rw [hmsb, hlsb, ← hrev, List.reverse_reverse]

/-- `Cslib.Crypto.bytesToBitsBE` matches `Standards.bitsOfBytesMsb ∘ toStdBytes`. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (bs : List Cslib.Crypto.Byte) :
    bytesToBitsBE bs = Standards.bitsOfBytesMsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToBitsBE, toStdBytes_cons, Standards.bitsOfBytesMsb_cons,
      byteBitsBE_eq_bitsMsb, ih]

@[local simp] theorem bytesToBitsBE_ofStdBytes (bs : Standards.Bytes) :
    bytesToBitsBE (ofStdBytes bs) = Standards.bitsOfBytesMsb bs := by
  rw [bytesToBitsBE_eq_bitsOfBytesMsb, toStdBytes_ofStdBytes]

/-- `Standards.bitsMsb` is XOR-linear on bytes. -/
theorem bitsMsb_xor (x y : Standards.Byte) :
    Standards.bitsMsb (x ^^^ y) = Standards.bitsMsb x ^^^ Standards.bitsMsb y := by
  ext i hi
  simp [Standards.getElem_bitsMsb, Standards.getElem_xor, BitVec.getElem_xor]

private theorem bytesToBitsBE_xorBytes_eq_vector_xor {n : Nat}
    (x y : List Cslib.Crypto.Byte) (hx : x.length = n) (hy : y.length = n)
    (X Y : Vector Bool (8 * n))
    (hX : bytesToBitsBE x = X.toList) (hY : bytesToBitsBE y = Y.toList) :
    bytesToBitsBE (xorBytes x y) = (X ^^^ Y).toList := by
  have hlen : (bytesToBitsBE (xorBytes x y)).length = 8 * n := by
    simp [Cslib.Crypto.xorBytes_length, hx, hy]
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
  have hk : k < 8 * n := by simpa using hk2
  have hk8 : k / 8 < n := by omega
  rw [Vector.getElem_toList, Standards.getElem_xor]
  have hget_bytes : ∀ (bs : List Cslib.Crypto.Byte) (hbs : bs.length = n)
      (V : Vector Bool (8 * n)) (hV : bytesToBitsBE bs = V.toList),
      V[k]'hk = (toStdByte (bs[k / 8]'(by omega)))[7 - k % 8] := by
    intro bs hbs V hV
    have h1 : V[k]'hk = (bytesToBitsBE bs)[k]'(by simp [hbs]; omega) := by
      rw [← Vector.getElem_toList (by simpa using hk)]
      exact (List.getElem_of_eq hV _).symm
    rw [h1]
    have h2 : (bytesToBitsBE bs)[k]'(by simp [hbs]; omega) =
        (Standards.bitsOfBytesMsb (toStdBytes bs))[k]'(by simp [hbs]; omega) :=
      List.getElem_of_eq (bytesToBitsBE_eq_bitsOfBytesMsb bs) _
    rw [h2, Standards.getElem_bitsOfBytesMsb]
    simp [toStdBytes]
  have hX' := hget_bytes x hx X hX
  have hY' := hget_bytes y hy Y hY
  rw [hX', hY']
  have hZ : (bytesToBitsBE (xorBytes x y))[k]'hk1 =
      (Standards.bitsOfBytesMsb (toStdBytes (xorBytes x y)))[k]'(by
        simp [Cslib.Crypto.xorBytes_length, hx, hy]; omega) :=
    List.getElem_of_eq (bytesToBitsBE_eq_bitsOfBytesMsb (xorBytes x y)) _
  rw [hZ, Standards.getElem_bitsOfBytesMsb]
  simp only [toStdBytes, List.getElem_map, xorBytes, List.getElem_zipWith, toStdByte_xorByte,
    BitVec.getElem_xor]

private theorem list_getElem_congr {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length) :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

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

/-- **Counter encoding bridge (RFC 8018 Section 5.2):** `natToFixedBytesBE 4 i` matches
`Standards.Rfc8018.INT i` for every 32-bit block counter `i < 2 ^ 32`. -/
theorem natToFixedBytesBE4_equiv_rfc8018_INT (i : Nat) (hi : i < 2 ^ 32) :
    toStdBytes (natToFixedBytesBE 4 i).toList = (Standards.Rfc8018.INT i hi).toList := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  have hj : j < 4 := by simpa using hj1
  apply BitVec.eq_of_getElem_eq
  intro b hb
  have hL : (toStdBytes (natToFixedBytesBE 4 i).toList)[j]'hj1 =
      toStdByte (natToFixedBytesBE 4 i ⟨j, hj⟩) := by
    simp only [toStdBytes, List.getElem_map, Cslib.Crypto.FixedBytes.toList, List.getElem_ofFn]
  have hR : (Standards.Rfc8018.INT i hi).toList[j]'(by simp [hj]) =
      (BitVec.ofNatLT i hi).extractLsb' (8 * (3 - j)) 8 := by
    simp [Standards.Rfc8018.INT, Standards.bytesBE, Standards.bytesLE]
  rw [hL, hR, BitVec.getElem_extractLsb', BitVec.getElem_eq_testBit_toNat, toStdByte_toNat]
  dsimp only [natToFixedBytesBE]
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, decide_eq_true hb,
    Bool.true_and, Nat.testBit_div_two_pow]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNatLT]
  congr 1
  omega

/-- **Bit-level counter encoding bridge (NIST SP 800-132 Section 3.3 / 5.3):**
`bytesToBitsBE (natToFixedBytesBE 4 i).toList` matches `Standards.Sp800132.Int i`
for every `i < 2 ^ 32`. -/
theorem bytesToBitsBE_natToFixedBytesBE4_equiv_sp800132_Int (i : Nat) (hi : i < 2 ^ 32) :
    bytesToBitsBE (natToFixedBytesBE 4 i).toList = (Standards.Sp800132.Int i hi).toList := by
  rw [bytesToBitsBE_eq_bitsOfBytesMsb, natToFixedBytesBE4_equiv_rfc8018_INT i hi]
  exact Standards.bitsOfBytesMsb_bytesBE (BitVec.ofNatLT i hi)

/-- `natToFixedBytesBE 4` is periodic modulo `2 ^ 32`. -/
theorem natToFixedBytesBE4_add_two_pow_32 (i : Nat) :
    natToFixedBytesBE 4 (i + 2 ^ 32) = natToFixedBytesBE 4 i := by
  funext j
  ext
  simp only [natToFixedBytesBE]
  have hj : j.val < 4 := j.isLt
  have hdiv : (i + 2 ^ 32) / 2 ^ (8 * (4 - 1 - j.val)) =
      i / 2 ^ (8 * (4 - 1 - j.val)) + 2 ^ (8 * (j.val + 1)) := by
    have hpow : 2 ^ 32 = 2 ^ (8 * (j.val + 1)) * 2 ^ (8 * (4 - 1 - j.val)) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  have hdvd : 256 ∣ 2 ^ (8 * (j.val + 1)) := by
    have hpow : 2 ^ (8 * (j.val + 1)) = 256 * 2 ^ (8 * j.val) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
      congr 1
      omega
    exact ⟨2 ^ (8 * j.val), hpow⟩
  rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hdvd, Nat.add_zero, Nat.mod_mod]

/-! ## Section 2: RFC 8018 Section 5.2 Generic PBKDF2 Equivalence -/

private theorem pbkdf2BlockIter_equiv_rfc8018_aux
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32)
    (c : Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      pbkdf2BlockIter prfCslib (ofStdBytes P) (c - k)
        (ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c + 1))[k]'(by omega)))
        (ofStdVector (Standards.Rfc8018.F prfStd P S ⟨k + 1, by omega⟩ i h)) =
      ofStdVector (Standards.Rfc8018.F prfStd P S ⟨c + 1, by omega⟩ i h) := by
  intro k _hk
  obtain ⟨d, hd⟩ : ∃ d, c - k = d := ⟨c - k, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkc : k = c := by omega
    subst hkc
    simp [pbkdf2BlockIter]
  | succ d ih =>
    have hklt : k + 1 ≤ c := by omega
    have hck : c - k = d + 1 := hd
    rw [hck]
    dsimp only [pbkdf2BlockIter]
    have hNextU :
        prfCslib (ofStdBytes P)
          (ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c + 1))[k]'(by omega))) =
        ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c + 1))[k + 1]'(by omega)) := by
      rw [← toStdBytes_eq_ofStdVector_iff]
      have hsize : prfStd.hLen.val < prfStd.textMax := prfStd.sizes
      have hcall := h_prf P
        ((Standards.Rfc8018.U prfStd P S i h (c + 1))[k]'(by omega)).toList
        h.1 (by simp; omega)
      rw [ofStdVector, hcall]
      exact congrArg Vector.toList
        (Standards.Rfc8018.getElem_U_succ prfStd P S (i := i) (h := h) (c := c + 1) (j := k)
          (by omega)).symm
    have hNextF :
        Standards.Rfc8018.F prfStd P S ⟨k + 1, by omega⟩ i h ^^^
          (Standards.Rfc8018.U prfStd P S i h (c + 1))[k + 1]'(by omega) =
        Standards.Rfc8018.F prfStd P S ⟨k + 2, by omega⟩ i h := by
      have hsucc := Standards.Rfc8018.F_succ prfStd P S ⟨k + 1, by omega⟩ i h
      have hUeq :
          (Standards.Rfc8018.U prfStd P S i h (c + 1))[k + 1]'(by omega) =
          (Standards.Rfc8018.U prfStd P S i h (k + 1 + 1))[k + 1]'(by omega) := by
        rw [Standards.Rfc8018.getElem_U_of_lt prfStd P S (i := i) (h := h) (c := c + 1)
          (j := k + 1) (by omega)]
      rw [hsucc, hUeq]
    rw [hNextU, xorBytes_ofStdVector, hNextF]
    have hsub : c - (k + 1) = d := by omega
    rw [← hsub]
    exact ih (k + 1) hklt hsub

/-- **Main Theorem (RFC 8018 Section 5.2, `pbkdf2BlockIter`):** running `c'` XOR-feedback
iterations starting from `U_1 = PRF(P, S || INT(i))` produces `Standards.Rfc8018.F` at
iteration count `c' + 1`. -/
theorem pbkdf2BlockIter_equiv_rfc8018
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32)
    (c' : Nat) :
    let u1 := ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c' + 1))[0]'(by omega))
    toStdBytes (pbkdf2BlockIter prfCslib (ofStdBytes P) c' u1 u1) =
      (Standards.Rfc8018.F prfStd P S ⟨c' + 1, by omega⟩ i h).toList := by
  intro u1
  rw [toStdBytes_eq_ofStdVector_iff]
  have h0 := pbkdf2BlockIter_equiv_rfc8018_aux prfCslib prfStd h_prf P S i h c' 0 (Nat.zero_le c')
  have hF1 : Standards.Rfc8018.F prfStd P S ⟨1, by decide⟩ i h =
      (Standards.Rfc8018.U prfStd P S i h 1)[0]'(by decide) := by
    rw [Standards.Rfc8018.F_one, Standards.Rfc8018.getElem_U_zero prfStd P S Nat.one_pos]
  have hU0 : (Standards.Rfc8018.U prfStd P S i h (c' + 1))[0]'(by omega) =
      (Standards.Rfc8018.U prfStd P S i h 1)[0]'(by decide) :=
    Standards.Rfc8018.getElem_U_of_lt prfStd P S (i := i) (h := h) (c := c' + 1) (j := 0)
      (by omega)
  rw [hF1, hU0] at h0
  rw [show u1 = ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c' + 1))[0]'(by omega)) from rfl]
  rw [hU0]
  simpa only [Nat.sub_zero, Nat.zero_add] using h0

/-- **Main Theorem (RFC 8018 Section 5.2, `pbkdf2Block` vs `Standards.Rfc8018.F`):**
for any matching PRF, `pbkdf2Block` agrees byte-for-byte with `Standards.Rfc8018.F`
on all valid inputs `0 < c`, `i < 2 ^ 32`, `P.length < prfStd.keyMax`, and
`S.length + 4 < prfStd.textMax`. -/
theorem pbkdf2Block_equiv_rfc8018
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (c : Nat) (hc : 0 < c) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32) :
    toStdBytes (pbkdf2Block prfCslib (ofStdBytes P) (ofStdBytes S) c i) =
      (Standards.Rfc8018.F prfStd P S ⟨c, hc⟩ i h).toList := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  dsimp only [pbkdf2Block]
  have hint : (natToFixedBytesBE 4 i).toList =
      ofStdBytes (Standards.Rfc8018.INT i h.2.2).toList := by
    apply toStdBytes_injective
    simp [natToFixedBytesBE4_equiv_rfc8018_INT i h.2.2]
  rw [hint, ← ofStdBytes_append]
  have hu1 : prfCslib (ofStdBytes P)
        (ofStdBytes (S ++ (Standards.Rfc8018.INT i h.2.2).toList)) =
      ofStdVector ((Standards.Rfc8018.U prfStd P S i h (c' + 1))[0]'(by omega)) := by
    rw [← toStdBytes_eq_ofStdVector_iff,
      h_prf P (S ++ (Standards.Rfc8018.INT i h.2.2).toList) h.1 (by simp; omega),
      Standards.Rfc8018.getElem_U_zero prfStd P S (by omega)]
  rw [hu1]
  exact pbkdf2BlockIter_equiv_rfc8018 prfCslib prfStd h_prf P S i h c'

/-- Direct `List Cslib.Crypto.Byte` entry point for `pbkdf2Block_equiv_rfc8018`. -/
theorem pbkdf2Block_equiv_rfc8018_bytes
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : List Cslib.Crypto.Byte) (c : Nat) (hc : 0 < c) (i : Nat)
    (h : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧ i < 2 ^ 32) :
    toStdBytes (pbkdf2Block prfCslib P S c i) =
      (Standards.Rfc8018.F prfStd (toStdBytes P) (toStdBytes S) ⟨c, hc⟩ i (by simpa using h)).toList := by
  simpa using pbkdf2Block_equiv_rfc8018 prfCslib prfStd h_prf (toStdBytes P) (toStdBytes S) c hc i
    (by simpa using h)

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

/-- **Main Theorem (RFC 8018 Section 5.2, `pbkdf2With` vs `Standards.Rfc8018.PBKDF2`, `Option` form):**
on the complete valid RFC 8018 Section 5.2 domain (`0 < c`, `0 < dkLen ≤ (2 ^ 32 - 1) * hLen`,
`P.length < keyMax`, `S.length + 4 < textMax`), `Standards.Rfc8018.PBKDF2` succeeds and equals
`toStdBytes (pbkdf2With ...)`. -/
theorem pbkdf2With_equiv_rfc8018
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_len : ∀ k m, (prfCslib k m).length = prfStd.hLen.val)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * prfStd.hLen.val)
    (hP : P.length < prfStd.keyMax) (hS : S.length + 4 < prfStd.textMax) :
    (Standards.Rfc8018.PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).map (·.toList) =
      some (toStdBytes (pbkdf2With prfCslib prfStd.hLen.val (ofStdBytes P) (ofStdBytes S) c dkLen)) := by
  have hsome : (Standards.Rfc8018.PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).isSome :=
    (Standards.Rfc8018.isSome_PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).2 ⟨hdkMax, hP, hS⟩
  obtain ⟨DK, hDK⟩ := Option.isSome_iff_exists.1 hsome
  rw [hDK, Option.map_some, Option.some.injEq]
  refine List.ext_getElem (by
    rw [Vector.length_toList, length_toStdBytes,
      length_pbkdf2With prfStd.hLen.2 h_len _ _ hc dkLen])
    fun k h1 _ => ?_
  have hk : k < dkLen := by simpa using h1
  have hblockLt : k / prfStd.hLen.val + 1 < 2 ^ 32 := by
    have hdiv : k / prfStd.hLen.val < 2 ^ 32 - 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le hk (by rw [Nat.mul_comm]; exact hdkMax))
    omega
  have hF_dom : P.length < prfStd.keyMax ∧ S.length + 4 < prfStd.textMax ∧
      k / prfStd.hLen.val + 1 < 2 ^ 32 := ⟨hP, hS, hblockLt⟩
  rw [Vector.getElem_toList, Standards.Rfc8018.getElem_PBKDF2 prfStd P S hDK k hk hF_dom]
  simp only [toStdBytes, List.getElem_map]
  rw [getElem_pbkdf2With prfCslib prfStd.hLen.2 h_len (ofStdBytes P) (ofStdBytes S) hc dkLen k hk]
  have hblk := pbkdf2Block_equiv_rfc8018 prfCslib prfStd h_prf P S c hc
    (k / prfStd.hLen.val + 1) hF_dom
  have hbyte := list_getElem_congr hblk (i := k % prfStd.hLen.val)
    (by rw [length_toStdBytes, length_pbkdf2Block h_len _ _ hc]; exact Nat.mod_lt k prfStd.hLen.2)
    (by simp [Nat.mod_lt k prfStd.hLen.2])
  simpa [toStdBytes] using hbyte.symm

/-- Corollary of `pbkdf2With_equiv_rfc8018` extracting `DK` directly from `PBKDF2 = some DK`. -/
theorem pbkdf2With_equiv_rfc8018_of_some
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_len : ∀ k m, (prfCslib k m).length = prfStd.hLen.val)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : Standards.Bytes) (c dkLen : Nat) (hc : 0 < c) (hdk : 0 < dkLen)
    {DK : Vector Standards.Byte dkLen}
    (hPBKDF2 : Standards.Rfc8018.PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩ = some DK) :
    toStdBytes (pbkdf2With prfCslib prfStd.hLen.val (ofStdBytes P) (ofStdBytes S) c dkLen) =
      DK.toList := by
  have hdom := (Standards.Rfc8018.isSome_PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).1
    (by simp [hPBKDF2])
  have heq := pbkdf2With_equiv_rfc8018 prfCslib prfStd h_len h_prf P S c dkLen hc hdk
    hdom.1 hdom.2.1 hdom.2.2
  rw [hPBKDF2] at heq
  exact (Option.some.inj heq).symm

/-- Direct `List Cslib.Crypto.Byte` entry point for `pbkdf2With_equiv_rfc8018`. -/
theorem pbkdf2With_equiv_rfc8018_bytes
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_len : ∀ k m, (prfCslib k m).length = prfStd.hLen.val)
    (h_prf : ∀ (k m : Standards.Bytes)
        (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
        toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList)
    (P S : List Cslib.Crypto.Byte) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * prfStd.hLen.val)
    (hP : P.length < prfStd.keyMax) (hS : S.length + 4 < prfStd.textMax) :
    (Standards.Rfc8018.PBKDF2 prfStd (toStdBytes P) (toStdBytes S) ⟨c, hc⟩ ⟨dkLen, hdk⟩).map
        (·.toList) =
      some (toStdBytes (pbkdf2With prfCslib prfStd.hLen.val P S c dkLen)) := by
  simpa using pbkdf2With_equiv_rfc8018 prfCslib prfStd h_len h_prf (toStdBytes P) (toStdBytes S)
    c dkLen hc hdk hdkMax (by simpa using hP) (by simpa using hS)

/-- RFC 8018 Appendix B.1.2 / A.2: `id_hmacWithSHA256` resolves to
`HMAC.PRF SHA256.bytes` with either `NULL` or omitted ASN.1 parameters. -/
theorem rfc8018_PBKDF2_PRFs_sha256 :
    Standards.Rfc8018.PBKDF2_PRFs ⟨Standards.Rfc8018.id_hmacWithSHA256, some .null⟩ =
      some (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes) ∧
    Standards.Rfc8018.PBKDF2_PRFs ⟨Standards.Rfc8018.id_hmacWithSHA256, none⟩ =
      some (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes) := by
  constructor <;> rfl

/-! ## Section 3: HMAC-SHA-256 Bridges (RFC 2104 and FIPS 198-1) -/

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

private theorem map_xorByte_ofStdVector {n : Nat} (v : Vector Standards.Byte n)
    (c : Standards.Byte) :
    (ofStdVector v).map (fun b => xorByte b (ofStdByte c)) =
      ofStdVector (v ^^^ Vector.replicate n c) := by
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have hi : i < n := by simpa using h1
  simp only [ofStdVector, ofStdBytes, List.getElem_map, Vector.getElem_toList,
    getElem_vector_byte_xor v (Vector.replicate n c) i hi, Vector.getElem_replicate, ofStdByte_xor]

/-- **HMAC-SHA-256 bridge (RFC 2104):** `Cslib.Crypto.HMAC.hmacSHA256Bytes` agrees with
`Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes` given SHA-256 equivalence `h_sha256`. -/
theorem hmacSHA256Bytes_equiv_rfc2104_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (K text : Standards.Bytes) (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61) :
    toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList := by
  have hshort : ∀ (H : Standards.Hash) (hB : H.B = 64) (hMax : H.max = 2 ^ 61)
      (h_hash : ∀ (M : Standards.Bytes) (hM : M.length < H.max),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) = (H M hM).toList)
      (K0 : Standards.Bytes) (hK0 : K0.length ≤ H.B) (hT' : H.B + text.length < H.max),
      let kb := ofStdBytes K0 ++ List.replicate (64 - (ofStdBytes K0).length) 0
      toStdBytes (Cslib.Crypto.SHA2.sha256Bytes
        ((Cslib.Crypto.HMAC.Internal.xorBothPads kb).2 ++
          Cslib.Crypto.SHA2.sha256Bytes
            ((Cslib.Crypto.HMAC.Internal.xorBothPads kb).1 ++ ofStdBytes text))) =
        (Standards.Rfc2104.HMAC.short H K0 text ⟨hK0, hT'⟩).toList := by
    intro H hB hMax h_hash K0 hK0 hT'
    dsimp only
    set S1 : Vector Standards.Byte H.B :=
      (Standards.first K0.length K0 ++
        Vector.replicate (H.B - K0.length) (0x00 : Standards.Byte)).cast (by omega)
    have hkb : ofStdBytes K0 ++ List.replicate (64 - (ofStdBytes K0).length) 0 =
        ofStdVector S1 := by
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
        H ((S1 ^^^ Standards.Rfc2104.ipad H.B).toList ++ text) hinner_len).toList.length <
        H.max := by
      have := H.sizes
      simp [Standards.Rfc2104.opad]; omega
    have houter := h_hash _ houter_len
    simpa [S1, Standards.Rfc2104.HMAC.short, Standards.Rfc2104.ipad, Standards.Rfc2104.opad,
      Vector.toList_append] using houter
  unfold hmacSHA256Bytes Cslib.Crypto.HMAC.Internal.hmacOuterInput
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

private theorem fips198_hmac_eq_rfc2104_ofBitsMsb
    {B L max : Nat} (H : Standards.Fips198.HashFunction B L)
    (hm : 8 * max ≤ 2 ^ B) (sizes : 0 < L ∧ L ≤ B ∧ B + L < max)
    (K text : Standards.Bytes)
    (hK : L ≤ B ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ B)
    (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B)
    (h' : K.length < max ∧ B + text.length < max) :
    (Standards.Fips198.HMAC Standards.bitsMsb (@H)
        (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList =
      Standards.bitsOfBytesMsb
        (Standards.Rfc2104.HMAC
          (Standards.Hash.ofBitsMsb B L max (fun M h => H M (by omega)) sizes) K text h') :=
  Standards.Fips198.HMAC_eq_Rfc2104 (bits := Standards.bitsMsb) bitsMsb_xor
    (Standards.Hash.ofBitsMsb B L max (fun M h => H M (by omega)) sizes) (@H)
    (fun _ _ _ => (Standards.bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK hT h'

/-- **HMAC-SHA-256 bridge (RFC 2104 -> FIPS 198-1):** given RFC 2104 HMAC-SHA-256 agreement
`h_hmac_rfc2104`, `bytesToBitsBE ∘ hmacSHA256Bytes` agrees with
`Standards.Fips198.HMAC bitsMsb (@Standards.Fips180.SHA256)` on all whole-byte inputs. -/
theorem hmacSHA256Bytes_equiv_fips198_of_rfc2104
    (h_hmac_rfc2104 : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (K text : Standards.Bytes)
    (hK : 32 ≤ 64 ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ 64)
    (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ 64 - 8 * 64 ∧ 8 * 32 < 2 ^ 64 - 8 * 64) :
    bytesToBitsBE (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
      (Standards.Fips198.HMAC Standards.bitsMsb (@Standards.Fips180.SHA256)
        (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList := by
  have hK' : K.length < 2 ^ 61 := by simp at hK; omega
  have hT' : 64 + text.length < 2 ^ 61 := by simp at hT; omega
  have hFips := fips198_hmac_eq_rfc2104_ofBitsMsb (B := 64) (L := 32) (max := 2 ^ 61)
    (@Standards.Fips180.SHA256) (by omega) (by omega) K text hK hT ⟨hK', hT'⟩
  rw [bytesToBitsBE_eq_bitsOfBytesMsb, h_hmac_rfc2104 K text hK' hT']
  exact hFips.symm

/-- **HMAC-SHA-256 bridge (SHA-256 -> FIPS 198-1):** given SHA-256 agreement `h_sha256`,
`bytesToBitsBE ∘ hmacSHA256Bytes` agrees with
`Standards.Fips198.HMAC bitsMsb (@Standards.Fips180.SHA256)` on all whole-byte inputs. -/
theorem hmacSHA256Bytes_equiv_fips198_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (K text : Standards.Bytes)
    (hK : 32 ≤ 64 ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ 64)
    (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ 64 - 8 * 64 ∧ 8 * 32 < 2 ^ 64 - 8 * 64) :
    bytesToBitsBE (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
      (Standards.Fips198.HMAC Standards.bitsMsb (@Standards.Fips180.SHA256)
        (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList :=
  hmacSHA256Bytes_equiv_fips198_of_rfc2104 (hmacSHA256Bytes_equiv_rfc2104_of_sha256 h_sha256)
    K text hK hT

/-! ## Section 4: RFC 8018 Section 5.2 + Appendix B.1.2 Concrete `PBKDF2-HMAC-SHA256` -/

/-- **Main Theorem (RFC 8018 Section 5.2 & B.1.2, `pbkdf2HMACSHA256` parameterized by `h_hmac`):**
`Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256` agrees identically with
`Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)`
on the full valid RFC 8018 SHA-256 domain. -/
theorem pbkdf2HMACSHA256_equiv_rfc8018
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : Standards.Bytes) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
        P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).map (·.toList) =
      some (toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) c dkLen)) :=
  pbkdf2With_equiv_rfc8018 hmacSHA256Bytes
    (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
    length_hmacSHA256Bytes
    (fun k m hk hm => h_hmac k m hk (by change m.length < 2 ^ 61 - 64 at hm; omega))
    P S c dkLen hc hdk hdkMax hP hS

/-- **Main Theorem (RFC 8018 Section 5.2 & B.1.2, `pbkdf2HMACSHA256` parameterized by `h_sha256`):**
reduces `pbkdf2HMACSHA256` equivalence against `Standards.Rfc8018.PBKDF2` solely to `h_sha256`. -/
theorem pbkdf2HMACSHA256_equiv_rfc8018_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (P S : Standards.Bytes) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
        P S ⟨c, hc⟩ ⟨dkLen, hdk⟩).map (·.toList) =
      some (toStdBytes (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) c dkLen)) :=
  pbkdf2HMACSHA256_equiv_rfc8018 (hmacSHA256Bytes_equiv_rfc2104_of_sha256 h_sha256)
    P S c dkLen hc hdk hdkMax hP hS

/-- Direct `List Cslib.Crypto.Byte` entry point for `pbkdf2HMACSHA256_equiv_rfc8018`. -/
theorem pbkdf2HMACSHA256_equiv_rfc8018_bytes
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : List Cslib.Crypto.Byte) (c dkLen : Nat)
    (hc : 0 < c) (hdk : 0 < dkLen) (hdkMax : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
        (toStdBytes P) (toStdBytes S) ⟨c, hc⟩ ⟨dkLen, hdk⟩).map (·.toList) =
      some (toStdBytes (pbkdf2HMACSHA256 P S c dkLen)) := by
  simpa using pbkdf2HMACSHA256_equiv_rfc8018 h_hmac (toStdBytes P) (toStdBytes S)
    c dkLen hc hdk hdkMax (by simpa using hP) (by simpa using hS)

/-! ## Section 5: NIST SP 800-132 Section 5.3 PBKDF Equivalence -/

private theorem sp800132_hmac_congr {B L : Nat} (H : Standards.Fips198.HashFunction B L)
    (P : Standards.Bits) {X Y : Standards.Bits} (hXY : X = Y)
    (hK : L ≤ B ∧ P.length < 2 ^ B)
    (hX : X.length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B)
    (hY : Y.length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B) :
    Standards.Fips198.HMAC Standards.bitsMsb (@H) P X hK hX =
      Standards.Fips198.HMAC Standards.bitsMsb (@H) P Y hK hY := by
  subst hXY; rfl

private theorem pbkdf2BlockIter_equiv_sp800132_aux
    {B L : Nat} (H : Standards.Fips198.HashFunction B L)
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (h_len : ∀ k m, (prfCslib k m).length = L)
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : L ≤ B ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ B)
        (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B),
        bytesToBitsBE (prfCslib (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Fips198.HMAC Standards.bitsMsb (@H)
            (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList)
    (P S : Standards.Bytes) (i : Nat)
    (h : Standards.Sp800132.Takes B L (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) ∧
        i < 2 ^ 32)
    (C : Nat) :
    ∀ (k : Nat), k ≤ C → ∀ (uPrev acc : List Cslib.Crypto.Byte),
      uPrev.length = L →
      acc.length = L →
      bytesToBitsBE uPrev =
        (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          i h (k + 1)).val →
      bytesToBitsBE acc =
        (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          (k + 1) i h).toList →
      bytesToBitsBE (pbkdf2BlockIter prfCslib (ofStdBytes P) (C - k) uPrev acc) =
        (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          (C + 1) i h).toList := by
  intro k _hk
  obtain ⟨d, hd⟩ : ∃ d, C - k = d := ⟨C - k, rfl⟩
  induction d generalizing k with
  | zero =>
    intro uPrev acc _ _ _ hacc
    have hkc : k = C := by omega
    subst hkc
    simpa [pbkdf2BlockIter] using hacc
  | succ d ih =>
    intro uPrev acc huLen haccLen huBits haccBits
    have hck : C - k = d + 1 := hd
    rw [hck]
    dsimp only [pbkdf2BlockIter]
    set uNext := prfCslib (ofStdBytes P) uPrev
    have huNextLen : uNext.length = L := h_len _ _
    have huNextBits : bytesToBitsBE uNext =
        (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          i h (k + 2)).val := by
      have hU_len : (Standards.bitsOfBytesMsb (toStdBytes uPrev)).length < 2 ^ B - 8 * B := by
        rw [← bytesToBitsBE_eq_bitsOfBytesMsb, huBits]
        exact (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          i h (k + 1)).2
      have hcall := h_hmac P (toStdBytes uPrev) h.1.1 ⟨hU_len, h.1.2.2⟩
      rw [ofStdBytes_toStdBytes] at hcall
      rw [show uNext = prfCslib (ofStdBytes P) uPrev from rfl, hcall]
      change (Standards.Fips198.HMAC Standards.bitsMsb (@H) (Standards.bitsOfBytesMsb P)
          (Standards.bitsOfBytesMsb (toStdBytes uPrev)) h.1.1 ⟨hU_len, h.1.2.2⟩).toList =
        (Standards.Fips198.HMAC Standards.bitsMsb (@H) (Standards.bitsOfBytesMsb P)
          (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
            i h (k + 1)).val h.1.1
          ⟨(Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
            i h (k + 1)).2, h.1.2.2⟩).toList
      exact congrArg Vector.toList
        (sp800132_hmac_congr (@H) (Standards.bitsOfBytesMsb P)
          (by rw [← bytesToBitsBE_eq_bitsOfBytesMsb, huBits])
          h.1.1 ⟨hU_len, h.1.2.2⟩
          ⟨(Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
            i h (k + 1)).2, h.1.2.2⟩)
    have haccNextLen : (xorBytes acc uNext).length = L := by
      rw [Cslib.Crypto.xorBytes_length, haccLen, huNextLen, min_self]
    have haccNextBits : bytesToBitsBE (xorBytes acc uNext) =
        (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          (k + 2) i h).toList := by
      rw [Standards.Sp800132.T_succ]
      exact bytesToBitsBE_xorBytes_eq_vector_xor acc uNext haccLen huNextLen
        (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
          (k + 1) i h)
        (Standards.Fips198.HMAC Standards.bitsMsb (@H) (Standards.bitsOfBytesMsb P)
          (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
            i h (k + 1)).val h.1.1
          ⟨(Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
            i h (k + 1)).2, h.1.2.2⟩)
        haccBits huNextBits
    have hsub : C - (k + 1) = d := by omega
    rw [← hsub]
    exact ih (k + 1) (by omega) hsub uNext (xorBytes acc uNext) huNextLen haccNextLen
      huNextBits haccNextBits

/-- **Main Theorem (NIST SP 800-132 Section 5.3, `pbkdf2Block` vs `Standards.Sp800132.T`):**
for any FIPS 198-1 `HashFunction B L` and any matching byte-level HMAC PRF `prfCslib`,
`bytesToBitsBE ∘ pbkdf2Block` agrees bit-for-bit with `Standards.Sp800132.T` for all
`0 < C`, `i < 2 ^ 32`, and whole-byte inputs satisfying `Standards.Sp800132.Takes`. -/
theorem pbkdf2Block_equiv_sp800132
    {B L : Nat} (H : Standards.Fips198.HashFunction B L)
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (h_len : ∀ k m, (prfCslib k m).length = L)
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : L ≤ B ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ B)
        (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B),
        bytesToBitsBE (prfCslib (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Fips198.HMAC Standards.bitsMsb (@H)
            (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList)
    (P S : Standards.Bytes) (C : Nat) (hC : 0 < C) (i : Nat)
    (h : Standards.Sp800132.Takes B L (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) ∧
        i < 2 ^ 32) :
    bytesToBitsBE (pbkdf2Block prfCslib (ofStdBytes P) (ofStdBytes S) C i) =
      (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        C i h).toList := by
  obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
  dsimp only [pbkdf2Block]
  set u1 := prfCslib (ofStdBytes P) (ofStdBytes S ++ (natToFixedBytesBE 4 i).toList)
  have hu1_len : u1.length = L := h_len _ _
  have hSInt_bytes : ofStdBytes S ++ (natToFixedBytesBE 4 i).toList =
      ofStdBytes (S ++ (Standards.Rfc8018.INT i h.2).toList) := by
    rw [ofStdBytes_append]
    congr 1
    apply toStdBytes_injective
    simp [natToFixedBytesBE4_equiv_rfc8018_INT i h.2]
  have hSInt_bits :
      Standards.bitsOfBytesMsb (S ++ (Standards.Rfc8018.INT i h.2).toList) =
        Standards.bitsOfBytesMsb S ++ (Standards.Sp800132.Int i h.2).toList := by
    rw [Standards.bitsOfBytesMsb_append, Standards.Rfc8018.INT, Standards.bitsOfBytesMsb_bytesBE]
    rfl
  have hSInt_lt :
      (Standards.bitsOfBytesMsb (S ++ (Standards.Rfc8018.INT i h.2).toList)).length <
        2 ^ B - 8 * B := by
    rw [hSInt_bits, List.length_append, Vector.length_toList]
    exact h.1.2.1
  have hu1_bits : bytesToBitsBE u1 =
      (Standards.Sp800132.U (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        i h 1).val := by
    rw [show u1 = prfCslib (ofStdBytes P) (ofStdBytes (S ++ (Standards.Rfc8018.INT i h.2).toList))
      by simp only [u1, hSInt_bytes]]
    rw [h_hmac P (S ++ (Standards.Rfc8018.INT i h.2).toList) h.1.1 ⟨hSInt_lt, h.1.2.2⟩]
    dsimp only [Standards.Sp800132.U]
    exact congrArg Vector.toList
      (sp800132_hmac_congr (@H) (Standards.bitsOfBytesMsb P) hSInt_bits
        h.1.1 ⟨hSInt_lt, h.1.2.2⟩ ⟨by rw [← hSInt_bits]; exact hSInt_lt, h.1.2.2⟩)
  have hT1_bits : bytesToBitsBE u1 =
      (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        1 i h).toList := by
    rw [hu1_bits, Standards.Sp800132.T_succ, Standards.Sp800132.T_zero]
    dsimp only [Standards.Sp800132.U]
    refine congrArg Vector.toList ?_
    ext k hk
    simp [Standards.zeros, Standards.getElem_xor, Standards.bit_zero]
  simpa only [Nat.sub_zero] using
    pbkdf2BlockIter_equiv_sp800132_aux (@H) prfCslib h_len h_hmac P S i h C' 0 (Nat.zero_le C')
      u1 u1 hu1_len hu1_len hu1_bits hT1_bits

/-- **Main Theorem (NIST SP 800-132 Section 5.3, arbitrary bit length `kLen`):**
for any FIPS 198-1 `HashFunction B L`, any matching byte-level HMAC PRF `prfCslib`,
and any bit length `112 ≤ kLen ≤ (2 ^ 32 - 1) * (8 * L)` (not necessarily a multiple of 8),
`Standards.Sp800132.PBKDF` on whole-byte `P` and `S` (`16 ≤ S.length`, `1 ≤ C`, `Takes`)
equals the first `kLen` bits of `bytesToBitsBE (pbkdf2With prfCslib L ... C (ceilDiv kLen 8))`. -/
theorem pbkdf2With_equiv_sp800132_bitTrunc
    {B L : Nat} [NeZero (8 * L)] (H : Standards.Fips198.HashFunction B L)
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (h_len : ∀ k m, (prfCslib k m).length = L)
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : L ≤ B ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ B)
        (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B),
        bytesToBitsBE (prfCslib (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Fips198.HMAC Standards.bitsMsb (@H)
            (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList)
    (P S : Standards.Bytes) (C kLen : Nat)
    (hkLen_lo : 112 ≤ kLen) (hkLen_hi : kLen ≤ (2 ^ 32 - 1) * (8 * L))
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (h : Standards.Sp800132.Takes B L (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)) :
    (Standards.Sp800132.PBKDF (@H) C (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        kLen (by simp; omega) h).map (·.toList) =
      some ((bytesToBitsBE (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S)
        C (Standards.ceilDiv kLen 8))).take kLen) := by
  have hL_pos : 0 < L := by
    have h8L : 0 < 8 * L := Nat.pos_of_neZero (8 * L)
    omega
  have hdk_ge : kLen ≤ 8 * Standards.ceilDiv kLen 8 := by
    have := Standards.le_ceilDiv_mul kLen 8
    omega
  have hsome :
      (Standards.Sp800132.PBKDF (@H) C (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        kLen (by simp; omega) h).isSome :=
    (Standards.Sp800132.isSome_PBKDF (@H) _ _ C kLen (by simp; omega) h).2 hkLen_hi
  obtain ⟨mk, hmk⟩ := Option.isSome_iff_exists.1 hsome
  rw [hmk, Option.map_some, Option.some.injEq]
  have hlen_rhs :
      ((bytesToBitsBE (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S)
        C (Standards.ceilDiv kLen 8))).take kLen).length = kLen := by
    rw [List.length_take, Cslib.Crypto.length_bytesToBitsBE,
      length_pbkdf2With hL_pos h_len _ _ hC]
    exact Nat.min_eq_left hdk_ge
  refine List.ext_getElem (by rw [Vector.length_toList, hlen_rhs]) fun k h1 _ => ?_
  have hk : k < kLen := by simpa using h1
  have hblockLt : k / (8 * L) + 1 < 2 ^ 32 := by
    have hdiv : k / (8 * L) < 2 ^ 32 - 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le hk (by rw [Nat.mul_comm]; exact hkLen_hi))
    omega
  rw [Vector.getElem_toList,
    Standards.Sp800132.getElem_PBKDF (@H) _ _ C kLen hmk k hk ⟨h, hblockLt⟩]
  rw [List.getElem_take]
  have hbits_eq := bytesToBitsBE_eq_bitsOfBytesMsb
    (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S) C (Standards.ceilDiv kLen 8))
  have hget1 :
      (bytesToBitsBE (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S)
        C (Standards.ceilDiv kLen 8)))[k]'(by
          rw [Cslib.Crypto.length_bytesToBitsBE, length_pbkdf2With hL_pos h_len _ _ hC]; omega) =
      (Standards.bitsOfBytesMsb (toStdBytes (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S)
        C (Standards.ceilDiv kLen 8))))[k]'(by
          rw [Standards.length_bitsOfBytesMsb, length_toStdBytes,
            length_pbkdf2With hL_pos h_len _ _ hC]; omega) :=
    list_getElem_congr hbits_eq _ _
  rw [hget1, Standards.getElem_bitsOfBytesMsb]
  have hk8_lt : k / 8 < Standards.ceilDiv kLen 8 := by omega
  have hget2 :
      (toStdBytes (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S) C
        (Standards.ceilDiv kLen 8)))[k / 8]'(by
          rw [length_toStdBytes, length_pbkdf2With hL_pos h_len _ _ hC]; exact hk8_lt) =
      toStdByte ((pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S) C
        (Standards.ceilDiv kLen 8))[k / 8]'(by
          rw [length_pbkdf2With hL_pos h_len _ _ hC]; exact hk8_lt)) :=
    List.getElem_map _
  rw [hget2,
    getElem_pbkdf2With prfCslib hL_pos h_len (ofStdBytes P) (ofStdBytes S) hC _ (k / 8) hk8_lt]
  have hdiv : k / 8 / L = k / (8 * L) := Nat.div_div_eq_div_mul k 8 L
  have hblk := pbkdf2Block_equiv_sp800132 (@H) prfCslib h_len h_hmac P S C hC
    (k / (8 * L) + 1) ⟨h, hblockLt⟩
  have hblk_bytes :
      (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        C (k / (8 * L) + 1) ⟨h, hblockLt⟩)[k % (8 * L)]'(Nat.mod_lt k (Nat.pos_of_neZero _)) =
      (Standards.bitsOfBytesMsb (toStdBytes (pbkdf2Block prfCslib (ofStdBytes P) (ofStdBytes S)
        C (k / (8 * L) + 1))))[k % (8 * L)]'(by
          rw [Standards.length_bitsOfBytesMsb, length_toStdBytes,
            length_pbkdf2Block h_len _ _ hC]
          exact Nat.mod_lt k (Nat.pos_of_neZero _)) := by
    rw [← Vector.getElem_toList (by simpa using Nat.mod_lt k (Nat.pos_of_neZero (8 * L)))]
    exact list_getElem_congr (hblk.symm.trans (bytesToBitsBE_eq_bitsOfBytesMsb _)) _ _
  rw [hblk_bytes, Standards.getElem_bitsOfBytesMsb]
  simp only [toStdBytes, List.getElem_map, hdiv, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]

/-- **Main Theorem (NIST SP 800-132 Section 5.3, whole-byte `pbkdf2With` vs `Standards.Sp800132.PBKDF`):**
for whole-byte `kLen = 8 * dkLen` (`14 ≤ dkLen ≤ (2 ^ 32 - 1) * L`, `16 ≤ S.length`, `1 ≤ C`),
`Standards.Sp800132.PBKDF` agrees bit-for-bit with `bytesToBitsBE (pbkdf2With ...)`. -/
theorem pbkdf2With_equiv_sp800132
    {B L : Nat} [NeZero (8 * L)] (H : Standards.Fips198.HashFunction B L)
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (h_len : ∀ k m, (prfCslib k m).length = L)
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : L ≤ B ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ B)
        (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B),
        bytesToBitsBE (prfCslib (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Fips198.HMAC Standards.bitsMsb (@H)
            (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList)
    (P S : Standards.Bytes) (C dkLen : Nat)
    (hdk_lo : 14 ≤ dkLen) (hdk_hi : dkLen ≤ (2 ^ 32 - 1) * L)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (h : Standards.Sp800132.Takes B L (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)) :
    (Standards.Sp800132.PBKDF (@H) C (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S)
        (8 * dkLen) (by simp; omega) h).map (·.toList) =
      some (bytesToBitsBE (pbkdf2With prfCslib L (ofStdBytes P) (ofStdBytes S) C dkLen)) := by
  have hL_pos : 0 < L := by
    have h8L : 0 < 8 * L := Nat.pos_of_neZero (8 * L)
    omega
  have hceil : Standards.ceilDiv (8 * dkLen) 8 = dkLen := by
    simp only [Standards.ceilDiv]
    omega
  have htrunc := pbkdf2With_equiv_sp800132_bitTrunc (@H) prfCslib h_len h_hmac P S C (8 * dkLen)
    (by omega) (by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 32 - 1) 8, Nat.mul_assoc]; omega)
    hS_lo hC h
  rw [hceil, List.take_of_length_le (by
    rw [Cslib.Crypto.length_bytesToBitsBE, length_pbkdf2With hL_pos h_len _ _ hC])] at htrunc
  exact htrunc

/-- **Main Theorem (NIST SP 800-132 Section 5.3, `pbkdf2HMACSHA256` parameterized by FIPS 198-1 HMAC):**
whole-byte equivalence of `pbkdf2HMACSHA256` against
`Standards.Sp800132.PBKDF (@Standards.Fips180.SHA256)`. -/
theorem pbkdf2HMACSHA256_equiv_sp800132_of_fips198_hmac
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : 32 ≤ 64 ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ 64)
        (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ 64 - 8 * 64 ∧ 8 * 32 < 2 ^ 64 - 8 * 64),
        bytesToBitsBE (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Fips198.HMAC Standards.bitsMsb (@Standards.Fips180.SHA256)
            (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList)
    (P S : Standards.Bytes) (C dkLen : Nat)
    (hdk_lo : 14 ≤ dkLen) (hdk_hi : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
        (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) (8 * dkLen)
        (by simp; omega) (by simp [Standards.Sp800132.Takes]; omega)).map (·.toList) =
      some (bytesToBitsBE (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) C dkLen)) :=
  pbkdf2With_equiv_sp800132 (B := 64) (L := 32) (@Standards.Fips180.SHA256)
    hmacSHA256Bytes length_hmacSHA256Bytes h_hmac P S C dkLen hdk_lo hdk_hi hS_lo hC
    (by simp [Standards.Sp800132.Takes]; omega)

/-- **Main Theorem (NIST SP 800-132 Section 5.3, `pbkdf2HMACSHA256` parameterized by RFC 2104 HMAC):**
whole-byte equivalence of `pbkdf2HMACSHA256` against
`Standards.Sp800132.PBKDF (@Standards.Fips180.SHA256)`. -/
theorem pbkdf2HMACSHA256_equiv_sp800132_of_rfc2104_hmac
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : Standards.Bytes) (C dkLen : Nat)
    (hdk_lo : 14 ≤ dkLen) (hdk_hi : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
        (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) (8 * dkLen)
        (by simp; omega) (by simp [Standards.Sp800132.Takes]; omega)).map (·.toList) =
      some (bytesToBitsBE (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) C dkLen)) :=
  pbkdf2HMACSHA256_equiv_sp800132_of_fips198_hmac
    (hmacSHA256Bytes_equiv_fips198_of_rfc2104 h_hmac)
    P S C dkLen hdk_lo hdk_hi hS_lo hC hP hS

/-- **Main Theorem (NIST SP 800-132 Section 5.3, `pbkdf2HMACSHA256` parameterized by `h_sha256`):**
reduces `pbkdf2HMACSHA256` equivalence against `Standards.Sp800132.PBKDF` solely to `h_sha256`. -/
theorem pbkdf2HMACSHA256_equiv_sp800132_of_sha256
    (h_sha256 : ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 61),
        toStdBytes (Cslib.Crypto.SHA2.sha256Bytes (ofStdBytes M)) =
          (Standards.Fips180.SHA256.bytes M hM).toList)
    (P S : Standards.Bytes) (C dkLen : Nat)
    (hdk_lo : 14 ≤ dkLen) (hdk_hi : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
        (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) (8 * dkLen)
        (by simp; omega) (by simp [Standards.Sp800132.Takes]; omega)).map (·.toList) =
      some (bytesToBitsBE (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S) C dkLen)) :=
  pbkdf2HMACSHA256_equiv_sp800132_of_fips198_hmac
    (hmacSHA256Bytes_equiv_fips198_of_sha256 h_sha256)
    P S C dkLen hdk_lo hdk_hi hS_lo hC hP hS

/-- **Main Theorem (NIST SP 800-132 Section 5.3, arbitrary bit-length `kLen` for SHA-256):**
handles non-byte-aligned `kLen` (`112 ≤ kLen ≤ (2 ^ 32 - 1) * 256`) by taking the leading `kLen`
MSB-first bits of `pbkdf2HMACSHA256` with `ceilDiv kLen 8` bytes. -/
theorem pbkdf2HMACSHA256_equiv_sp800132_bitTrunc
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : Standards.Bytes) (C kLen : Nat)
    (hkLen_lo : 112 ≤ kLen) (hkLen_hi : kLen ≤ (2 ^ 32 - 1) * 256)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
        (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) kLen
        (by simp; omega) (by simp [Standards.Sp800132.Takes]; omega)).map (·.toList) =
      some ((bytesToBitsBE (pbkdf2HMACSHA256 (ofStdBytes P) (ofStdBytes S)
        C (Standards.ceilDiv kLen 8))).take kLen) :=
  pbkdf2With_equiv_sp800132_bitTrunc (B := 64) (L := 32) (@Standards.Fips180.SHA256)
    hmacSHA256Bytes length_hmacSHA256Bytes
    (hmacSHA256Bytes_equiv_fips198_of_rfc2104 h_hmac)
    P S C kLen hkLen_lo hkLen_hi hS_lo hC
    (by simp [Standards.Sp800132.Takes]; omega)

private theorem sp800132_pbkdf_congr_bits {B L : Nat} [NeZero (8 * L)]
    (H : Standards.Fips198.HashFunction B L) (C : Nat) {P P' S S' : Standards.Bits}
    (hP : P = P') (hS : S = S') (kLen : Nat) (hk hk' h h') :
    Standards.Sp800132.PBKDF (@H) C P S kLen hk h =
      Standards.Sp800132.PBKDF (@H) C P' S' kLen hk' h' := by
  subst hP; subst hS; rfl

/-- Direct `List Cslib.Crypto.Byte` entry point for `pbkdf2HMACSHA256_equiv_sp800132_of_rfc2104_hmac`. -/
theorem pbkdf2HMACSHA256_equiv_sp800132_bytes
    (h_hmac : ∀ (K text : Standards.Bytes)
        (hK : K.length < 2 ^ 61) (hT : 64 + text.length < 2 ^ 61),
        toStdBytes (hmacSHA256Bytes (ofStdBytes K) (ofStdBytes text)) =
          (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes K text ⟨hK, hT⟩).toList)
    (P S : List Cslib.Crypto.Byte) (C dkLen : Nat)
    (hdk_lo : 14 ≤ dkLen) (hdk_hi : dkLen ≤ (2 ^ 32 - 1) * 32)
    (hS_lo : 16 ≤ S.length) (hC : 1 ≤ C)
    (hP : P.length < 2 ^ 61) (hS : S.length + 4 < 2 ^ 61 - 64) :
    (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
        (bytesToBitsBE P) (bytesToBitsBE S) (8 * dkLen)
        (by rw [Cslib.Crypto.length_bytesToBitsBE]; omega)
        (by simp [Standards.Sp800132.Takes, Cslib.Crypto.length_bytesToBitsBE]; omega)).map
        (·.toList) =
      some (bytesToBitsBE (pbkdf2HMACSHA256 P S C dkLen)) := by
  have h := pbkdf2HMACSHA256_equiv_sp800132_of_rfc2104_hmac h_hmac (toStdBytes P) (toStdBytes S)
    C dkLen hdk_lo hdk_hi (by simpa using hS_lo) hC (by simpa using hP) (by simpa using hS)
  rw [ofStdBytes_toStdBytes, ofStdBytes_toStdBytes] at h
  rw [sp800132_pbkdf_congr_bits (B := 64) (L := 32) (@Standards.Fips180.SHA256) C
    (bytesToBitsBE_eq_bitsOfBytesMsb P) (bytesToBitsBE_eq_bitsOfBytesMsb S) (8 * dkLen)
    _ (by simp; omega) _ (by simp [Standards.Sp800132.Takes]; omega)]
  exact h

/-! ## Section 6: Formal Divergence and Boundary Witness Theorems -/

/-- **Divergence witness (32-bit block counter wraparound):** `pbkdf2Block` reduces `blockIdx`
modulo `2 ^ 32`, so block `2 ^ 32 + i` is identical to block `i` (in particular, block
`2 ^ 32 + 1` repeats block `1`). -/
theorem divergence_pbkdf2Block_counter_wrap
    (prf : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (P S : List Cslib.Crypto.Byte) (c i : Nat) :
    pbkdf2Block prf P S c (i + 2 ^ 32) = pbkdf2Block prf P S c i := by
  cases c with
  | zero => rfl
  | succ c' =>
    simp only [pbkdf2Block, natToFixedBytesBE4_add_two_pow_32]

private theorem pbkdf2With_counter_wrap_repeat
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    {hLen : Nat} (hh : 0 < hLen) (h_len : ∀ k m, (prfCslib k m).length = hLen)
    (P S : List Cslib.Crypto.Byte) (c : Nat) (hc : 0 < c) :
    let dkLen := (2 ^ 32 + 1) * hLen
    (pbkdf2With prfCslib hLen P S c dkLen).length = dkLen ∧
    ∀ (j : Nat) (hj : j < hLen),
      (pbkdf2With prfCslib hLen P S c dkLen)[2 ^ 32 * hLen + j]'(by
          rw [length_pbkdf2With hh h_len P S hc dkLen]
          dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega) =
      (pbkdf2With prfCslib hLen P S c dkLen)[j]'(by
          rw [length_pbkdf2With hh h_len P S hc dkLen]
          dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega) := by
  intro dkLen
  refine ⟨length_pbkdf2With hh h_len P S hc dkLen, ?_⟩
  intro j hj
  have hlt1 : 2 ^ 32 * hLen + j < dkLen := by
    dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hlt2 : j < dkLen := by
    dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega
  rw [getElem_pbkdf2With prfCslib hh h_len P S hc dkLen (2 ^ 32 * hLen + j) hlt1,
    getElem_pbkdf2With prfCslib hh h_len P S hc dkLen j hlt2]
  have hdiv1 : (2 ^ 32 * hLen + j) / hLen = 2 ^ 32 := by
    rw [Nat.mul_comm (2 ^ 32) hLen, Nat.mul_add_div hh, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod1 : (2 ^ 32 * hLen + j) % hLen = j := by
    rw [Nat.mul_comm (2 ^ 32) hLen, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hdiv2 : j / hLen = 0 := Nat.div_eq_of_lt hj
  have hmod2 : j % hLen = j := Nat.mod_eq_of_lt hj
  simp only [hdiv1, hmod1, hdiv2, hmod2, Nat.zero_add]
  have hwrap : pbkdf2Block prfCslib P S c (2 ^ 32 + 1) = pbkdf2Block prfCslib P S c 1 := by
    rw [Nat.add_comm]
    exact divergence_pbkdf2Block_counter_wrap prfCslib P S c 1
  exact list_getElem_congr hwrap _ _

/-- **Divergence witness (RFC 8018 Section 5.2 Step 1, `dkLen > (2 ^ 32 - 1) * hLen`):**
for `dkLen = (2 ^ 32 + 1) * prfStd.hLen`, `Standards.Rfc8018.PBKDF2` returns `none`
("derived key too long"), whereas `pbkdf2With` returns `dkLen` bytes whose block `2 ^ 32 + 1`
(at byte offset `2 ^ 32 * hLen`) repeats block `1` (at byte offset `0`) identically. -/
theorem divergence_pbkdf2With_overlong_rfc8018
    (prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prfStd : Standards.Rfc8018.PRF)
    (h_len : ∀ k m, (prfCslib k m).length = prfStd.hLen.val)
    (P S : Standards.Bytes) (c : Nat) (hc : 0 < c) :
    let hLen := prfStd.hLen.val
    let dkLen := (2 ^ 32 + 1) * hLen
    have hdk : 0 < dkLen := Nat.mul_pos (by omega) prfStd.hLen.2
    Standards.Rfc8018.PBKDF2 prfStd P S ⟨c, hc⟩ ⟨dkLen, hdk⟩ = none ∧
    (pbkdf2With prfCslib hLen (ofStdBytes P) (ofStdBytes S) c dkLen).length = dkLen ∧
    ∀ (j : Nat) (hj : j < hLen),
      (pbkdf2With prfCslib hLen (ofStdBytes P) (ofStdBytes S) c dkLen)[2 ^ 32 * hLen + j]'(by
          rw [length_pbkdf2With prfStd.hLen.2 h_len _ _ hc dkLen]
          dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega) =
      (pbkdf2With prfCslib hLen (ofStdBytes P) (ofStdBytes S) c dkLen)[j]'(by
          rw [length_pbkdf2With prfStd.hLen.2 h_len _ _ hc dkLen]
          dsimp only [dkLen]; rw [Nat.add_mul, Nat.one_mul]; omega) := by
  intro hLen dkLen hdk
  have hgt : ¬ (dkLen ≤ (2 ^ 32 - 1) * hLen) := by
    have hh : 0 < hLen := prfStd.hLen.2
    dsimp only [dkLen]
    have hlt : (2 ^ 32 - 1) * hLen < (2 ^ 32 + 1) * hLen :=
      Nat.mul_lt_mul_of_pos_right (by omega) hh
    omega
  have hrep := pbkdf2With_counter_wrap_repeat prfCslib prfStd.hLen.2 h_len
    (ofStdBytes P) (ofStdBytes S) c hc
  refine ⟨?_, hrep.1, hrep.2⟩
  exact Option.not_isSome_iff_eq_none.1 (by
    rw [Standards.Rfc8018.isSome_PBKDF2]
    intro hsome
    exact hgt hsome.1)

/-- **Concrete divergence witness (RFC 8018 Section 5.2 Step 1, `pbkdf2HMACSHA256`):**
at `dkLen = (2 ^ 32 + 1) * 32`, `Standards.Rfc8018.PBKDF2` with HMAC-SHA-256 returns `none`,
whereas `pbkdf2HMACSHA256` returns `(2 ^ 32 + 1) * 32` bytes whose block `2 ^ 32 + 1` repeats
block `1` verbatim. -/
theorem divergence_pbkdf2HMACSHA256_overlong_rfc8018 :
    let dkLen := (2 ^ 32 + 1) * 32
    Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
        [] (List.replicate 16 0) ⟨1, by omega⟩ ⟨dkLen, by dsimp only [dkLen]; omega⟩ = none ∧
    (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen).length = dkLen ∧
    ∀ (j : Nat) (hj : j < 32),
      (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen)[2 ^ 32 * 32 + j]'(by
          rw [length_pbkdf2HMACSHA256 _ _ (by omega)]; dsimp only [dkLen]; omega) =
      (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen)[j]'(by
          rw [length_pbkdf2HMACSHA256 _ _ (by omega)]; dsimp only [dkLen]; omega) := by
  intro dkLen
  have hrep := pbkdf2With_counter_wrap_repeat hmacSHA256Bytes (by omega) length_hmacSHA256Bytes
    [] (List.replicate 16 0) 1 (by omega)
  refine ⟨?_, hrep.1, hrep.2⟩
  exact Option.not_isSome_iff_eq_none.1 (by
    rw [Standards.Rfc8018.isSome_PBKDF2]
    intro hsome
    have hh : (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes).hLen.val = 32 := rfl
    have hle := hsome.1
    rw [hh] at hle
    dsimp only [dkLen] at hle
    omega)

/-- **Concrete divergence witness (NIST SP 800-132 Section 5.3 Step 1, `pbkdf2HMACSHA256`):**
at `kLen = (2 ^ 32 + 1) * 256` (`dkLen = (2 ^ 32 + 1) * 32`, `S = 16` zero bytes),
`Standards.Sp800132.PBKDF` returns `none`, whereas `pbkdf2HMACSHA256` returns `(2 ^ 32 + 1) * 32`
bytes whose block `2 ^ 32 + 1` repeats block `1` verbatim. -/
theorem divergence_pbkdf2HMACSHA256_overlong_sp800132 :
    let dkLen := (2 ^ 32 + 1) * 32
    let kLen := 8 * dkLen
    let S : Standards.Bytes := List.replicate 16 0
    Standards.Sp800132.PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256) 1
        (Standards.bitsOfBytesMsb []) (Standards.bitsOfBytesMsb S) kLen
        (by
          dsimp only [kLen, dkLen, S]
          rw [Standards.length_bitsOfBytesMsb, List.length_replicate]
          omega)
        (by
          dsimp only [Standards.Sp800132.Takes, S]
          rw [Standards.length_bitsOfBytesMsb, Standards.length_bitsOfBytesMsb,
            List.length_nil, List.length_replicate]
          omega) = none ∧
    (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen).length = dkLen ∧
    ∀ (j : Nat) (hj : j < 32),
      (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen)[2 ^ 32 * 32 + j]'(by
          rw [length_pbkdf2HMACSHA256 _ _ (by omega)]; dsimp only [dkLen]; omega) =
      (pbkdf2HMACSHA256 [] (List.replicate 16 0) 1 dkLen)[j]'(by
          rw [length_pbkdf2HMACSHA256 _ _ (by omega)]; dsimp only [dkLen]; omega) := by
  intro dkLen kLen S
  have hrep := pbkdf2With_counter_wrap_repeat hmacSHA256Bytes (by omega) length_hmacSHA256Bytes
    [] (List.replicate 16 0) 1 (by omega)
  refine ⟨?_, hrep.1, hrep.2⟩
  refine Option.not_isSome_iff_eq_none.1 fun hsome => ?_
  have hle := (Standards.Sp800132.isSome_PBKDF (B := 64) (L := 32) (@Standards.Fips180.SHA256)
    (Standards.bitsOfBytesMsb []) (Standards.bitsOfBytesMsb S) 1 kLen _ _).1 hsome
  dsimp only [kLen, dkLen] at hle
  omega

/-- **Boundary witness (`c = 0`):** both RFC 8018 Section 5.2 and SP 800-132 Section 5.3 restrict
to positive iteration counts `c ≥ 1`. Outside that domain (`c = 0`), `pbkdf2Block` and
`pbkdf2With` return `[]` even for `dkLen = 32`, whereas `Standards.Sp800132.T` at `C = 0` returns
`zeros (8 * L)`. -/
theorem boundary_witness_c_zero :
    pbkdf2Block hmacSHA256Bytes [] [] 0 1 = [] ∧
    pbkdf2HMACSHA256 [] [] 0 32 = [] ∧
    Standards.Sp800132.T (B := 64) (L := 32) (@Standards.Fips180.SHA256) [] [] 0 1
      (by simp [Standards.Sp800132.Takes]) = Standards.zeros 256 := by
  refine ⟨rfl, ?_, Standards.Sp800132.T_zero _ _ _ 1 _⟩
  unfold pbkdf2HMACSHA256 pbkdf2With
  simp [pbkdf2Block]

/-- **Boundary witness (SP 800-132 minimum salt/key policy vs RFC 8018):** RFC 8018 Section 5.2
permits empty salt `S = []` and short derived keys such as `dkLen = 1` byte (matching
`pbkdf2HMACSHA256`), whereas NIST SP 800-132 Sections 5 and 5.1 require `112 ≤ kLen` bits
(`14` bytes) and `128 ≤ len(S)` bits (`16` bytes). -/
theorem boundary_witness_sp800132_short_salt_and_key :
    (Standards.Rfc8018.PBKDF2 (Standards.Rfc8018.HMAC.PRF Standards.Fips180.SHA256.bytes)
        [] [] ⟨1, by omega⟩ ⟨1, by omega⟩).isSome ∧
    (pbkdf2HMACSHA256 [] [] 1 1).length = 1 ∧
    ¬ (112 ≤ 8 * 1 ∧ 128 ≤ (Standards.bitsOfBytesMsb []).length ∧ 1 ≤ 1) := by
  refine ⟨?_, length_pbkdf2HMACSHA256 [] [] (by omega) 1, by simp⟩
  exact (Standards.Rfc8018.isSome_PBKDF2 _ [] [] ⟨1, by omega⟩ ⟨1, by omega⟩).2
    ⟨by change 1 ≤ (2 ^ 32 - 1) * 32; omega,
     by change ([] : Standards.Bytes).length < 2 ^ 61; simp,
     by change ([] : Standards.Bytes).length + 4 < 2 ^ 61 - 64; simp⟩

/-! ## Section 7: Non-Vacuity Witnesses (Standard Axioms Only) -/

/-- Non-vacuity of RFC 8018 `pbkdf2Block_equiv_rfc8018` and `pbkdf2With_equiv_rfc8018`:
instantiated with a concrete 32-byte constant-zero PRF so every hypothesis (`h_len`, `h_prf`,
bounds) is simultaneously satisfied. -/
example :
    let prfStd : Standards.Rfc8018.PRF :=
      { hLen := ⟨32, by decide⟩
        keyMax := 100
        textMax := 100
        apply := fun _ _ _ => Vector.replicate 32 0
        sizes := by decide }
    let prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte :=
      fun _ _ => List.replicate 32 0
    toStdBytes (pbkdf2Block prfCslib [] [] 2 1) =
      (Standards.Rfc8018.F prfStd [] [] ⟨2, by decide⟩ 1 (by decide)).toList ∧
    (Standards.Rfc8018.PBKDF2 prfStd [] [] ⟨2, by decide⟩ ⟨64, by decide⟩).map (·.toList) =
      some (toStdBytes (pbkdf2With prfCslib 32 [] [] 2 64)) := by
  intro prfStd prfCslib
  have hprf : ∀ (k m : Standards.Bytes)
      (hk : k.length < prfStd.keyMax) (hm : m.length < prfStd.textMax),
      toStdBytes (prfCslib (ofStdBytes k) (ofStdBytes m)) = (prfStd k m ⟨hk, hm⟩).toList := by
    intro _ _ _ _
    dsimp only [prfCslib, prfStd]
    rw [toStdBytes_replicate, toStdByte_zero, Vector.toList_replicate]
  exact ⟨pbkdf2Block_equiv_rfc8018 prfCslib prfStd hprf [] [] 2 (by omega) 1 (by simp [prfStd]),
    pbkdf2With_equiv_rfc8018 prfCslib prfStd (fun _ _ => List.length_replicate) hprf
      [] [] 2 64 (by omega) (by omega) (by simp [prfStd]) (by simp [prfStd]) (by simp [prfStd])⟩

/-- Non-vacuity of NIST SP 800-132 `pbkdf2Block_equiv_sp800132`, `pbkdf2With_equiv_sp800132`, and
`pbkdf2With_equiv_sp800132_bitTrunc` (including non-byte-aligned `kLen = 113`): instantiated with
a concrete constant-zero `HashFunction 64 32` and matching 32-byte constant-zero PRF. -/
example :
    let H : Standards.Fips198.HashFunction 64 32 := fun _ _ => Standards.zeros 256
    let prfCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte :=
      fun _ _ => List.replicate 32 0
    let S : Standards.Bytes := List.replicate 16 0
    bytesToBitsBE (pbkdf2Block prfCslib [] (ofStdBytes S) 2 1) =
      (Standards.Sp800132.T (@H) (Standards.bitsOfBytesMsb []) (Standards.bitsOfBytesMsb S) 2 1
        (by simp [S, Standards.Sp800132.Takes])).toList ∧
    (Standards.Sp800132.PBKDF (@H) 2 (Standards.bitsOfBytesMsb []) (Standards.bitsOfBytesMsb S)
        (8 * 32) (by simp [S]) (by simp [S, Standards.Sp800132.Takes])).map (·.toList) =
      some (bytesToBitsBE (pbkdf2With prfCslib 32 [] (ofStdBytes S) 2 32)) ∧
    (Standards.Sp800132.PBKDF (@H) 2 (Standards.bitsOfBytesMsb []) (Standards.bitsOfBytesMsb S)
        113 (by simp [S]) (by simp [S, Standards.Sp800132.Takes])).map (·.toList) =
      some ((bytesToBitsBE (pbkdf2With prfCslib 32 [] (ofStdBytes S) 2
        (Standards.ceilDiv 113 8))).take 113) := by
  intro H prfCslib S
  have hhmac : ∀ (K text : Standards.Bytes)
      (hK : 32 ≤ 64 ∧ (Standards.bitsOfBytesMsb K).length < 2 ^ 64)
      (hT : (Standards.bitsOfBytesMsb text).length < 2 ^ 64 - 8 * 64 ∧ 8 * 32 < 2 ^ 64 - 8 * 64),
      bytesToBitsBE (prfCslib (ofStdBytes K) (ofStdBytes text)) =
        (Standards.Fips198.HMAC Standards.bitsMsb (@H)
          (Standards.bitsOfBytesMsb K) (Standards.bitsOfBytesMsb text) hK hT).toList := by
    intro _ _ _ _
    dsimp only [prfCslib, Standards.Fips198.HMAC, H]
    rw [bytesToBitsBE_eq_bitsOfBytesMsb, toStdBytes_replicate, toStdByte_zero]
    have hzero : Standards.bitsOfBytesMsb (List.replicate 32 (0 : Standards.Byte)) =
        (Standards.zeros 256).toList := by
      rw [Standards.zeros, Vector.toList_replicate]
      exact Standards.Fips198.string_zeros (bits := Standards.bitsMsb) bitsMsb_xor 32
    exact hzero
  exact ⟨pbkdf2Block_equiv_sp800132 (@H) prfCslib (fun _ _ => List.length_replicate) hhmac
      [] S 2 (by omega) 1 (by simp [S, Standards.Sp800132.Takes]),
    pbkdf2With_equiv_sp800132 (@H) prfCslib (fun _ _ => List.length_replicate) hhmac
      [] S 2 32 (by omega) (by omega) (by simp [S]) (by omega)
      (by simp [S, Standards.Sp800132.Takes]),
    pbkdf2With_equiv_sp800132_bitTrunc (@H) prfCslib (fun _ _ => List.length_replicate) hhmac
      [] S 2 113 (by omega) (by omega) (by simp [S]) (by omega)
      (by simp [S, Standards.Sp800132.Takes])⟩

/-- Non-vacuity of joint SHA-256 RFC 8018 and NIST SP 800-132 domain preconditions
at `(P = "password", S = 16-byte salt, c = 1000, dkLen = 32)` (satisfying both RFC 8018
`RecommendedSalt`/`RecommendedCount` and SP 800-132 `112 ≤ kLen`/`128 ≤ len(S)`/`RecommendedCount`). -/
example :
    let P : Standards.Bytes := List.replicate 8 0x70
    let S : Standards.Bytes := List.replicate 16 0x73
    0 < 1000 ∧
    14 ≤ 32 ∧ 32 ≤ (2 ^ 32 - 1) * 32 ∧
    16 ≤ S.length ∧
    P.length < 2 ^ 61 ∧ S.length + 4 < 2 ^ 61 - 64 ∧
    Standards.Rfc8018.RecommendedSalt S ∧
    Standards.Rfc8018.RecommendedCount 1000 ∧
    Standards.Sp800132.RecommendedCount 1000 ∧
    Standards.Sp800132.Takes 64 32 (Standards.bitsOfBytesMsb P) (Standards.bitsOfBytesMsb S) := by
  intro P S
  refine ⟨by omega, by omega, by omega, by simp [S], by simp [P], by simp [S],
    by simp [S, Standards.Rfc8018.RecommendedSalt],
    by simp [Standards.Rfc8018.RecommendedCount],
    by simp [Standards.Sp800132.RecommendedCount],
    by simp [P, S, Standards.Sp800132.Takes]⟩

end SpecEquiv.Rfc8018Sp800132Pbkdf2
