/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import SpecEquiv.Fips180SHA2
import Standards.Basic
import Standards.Fips180
import Standards.Fips198
import Standards.Fips198.Requirements
import Standards.Rfc2104
import Standards.Rfc5869
import Standards.Rfc5869.Requirements

/-!
# Specification Equivalence: HMAC (FIPS 198-1, RFC 2104) and HKDF (RFC 5869)

This module proves machine-checked equivalence between `CslibFrontier`'s byte-level HMAC and HKDF
specifications (`Cslib.Crypto.HMAC`, `Cslib.Crypto.HKDF`) and the independent Lean 4 reference
specifications of FIPS 198-1, RFC 2104, and RFC 5869 from `anthropics/crypto-notes`
(`notes/000014-standards`, `Copyright (c) 2026 Anthropic PBC`, dual-licensed `MIT OR CC0-1.0`,
commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).

Generic composition theorems are parameterized by hash-function agreement (`HashAgrees` /
`MacAgrees` / XOR-linear `BitOrder`), and concrete SHA-256 and SHA-512 HMAC and HKDF theorems are
instantiated unconditionally end-to-end via `SpecEquiv.Fips180SHA2`.

## Main results

* **Representation bridge:**
  * `toStdByte`, `fromStdByte`, `toStdBytes`, `fromStdBytes`: exact bijection between
    `Cslib.Crypto.Byte` (`Fin 256`) and `Standards.Byte` (`BitVec 8`).
  * `bytesToBitsBE_eq_bitsOfBytesMsb`: exact equality of MSB-first byte-to-bit encodings.
  * `hashAgrees_of_sha256AgreesFips180`, `hashAgrees_of_sha512AgreesFips180`: lift bit-level
    FIPS 180-4 SHA-256/SHA-512 agreement to byte-level `Standards.Hash` agreement.
* **RFC 2104 (HMAC):**
  * `hmacOuterInput_eq_rfc2104_HMAC`: generic equivalence for any `H : Standards.Hash`.
  * `hmacSHA256Bytes_eq_rfc2104_HMAC`, `hmacSHA256_eq_rfc2104_HMAC`,
    `hmacSHA512Bytes_eq_rfc2104_HMAC`, `hmacSHA512_eq_rfc2104_HMAC`: concrete SHA-256 and
    SHA-512 instances parameterized by hash agreement.
  * `hmacOuterInput_eq_rfc2104_HMAC_t_full`: agreement with full-length `Standards.Rfc2104.HMAC_t`.
* **FIPS 198-1 (HMAC):**
  * `hmacOuterInput_eq_fips198_HMAC`: generic bit-level equivalence for any XOR-linear
    `Standards.Fips198.BitOrder` and `Standards.Fips198.HashFunction B L`.
  * `hmacSHA256Bytes_eq_fips198_HMAC`, `hmacSHA256_eq_fips198_HMAC`,
    `hmacSHA512Bytes_eq_fips198_HMAC`, `hmacSHA512_eq_fips198_HMAC`: concrete SHA-256 and
    SHA-512 instances against `Standards.Fips198.HMAC Standards.bitsMsb`.
  * `hmacSHA256Bytes_iff_fips198_verify_full`: agreement with full-length
    `Standards.Fips198.verify`.
* **RFC 5869 (HKDF):**
  * `hkdfExtractWith_eq_rfc5869_HKDF_Extract`,
    `hkdfExtractWith_nil_eq_rfc5869_HKDF_Extract_default`: generic `HKDF-Extract` equivalence for
    both explicit salts (including `[]`) and omitted default `HashLen`-zero salts.
  * `hkdfExpandStep_eq_rfc5869_T`: exact recurrence agreement for `n ≤ 255`.
  * `hkdfExpandWith_eq_some_rfc5869_HKDF_Expand`: generic `HKDF-Expand` equivalence under
    RFC 5869 §2.3 preconditions (`H.L ≤ PRK.length ∧ L ≤ 255 * H.L` and hash length bounds), plus
    `hkdfExpandWith_eq_none_of_gt` characterizing out-of-range rejection (`L > 255 * H.L`).
  * `hkdfWith_eq_some_rfc5869_HKDF`: generic combined `HKDF` equivalence against
    `Standards.Rfc5869.HKDF` (requiring no separate `PRK.length` guard).
  * Concrete SHA-256, SHA-512, and `byteKDFSHA256` instances parameterized by hash agreement.
* **Non-vacuity and boundary witnesses:**
  * Concrete instantiations showing all preconditions are simultaneously satisfiable.
  * Concrete Lean proofs exhibiting the `L > 255 * HashLen` and `PRK.length < HashLen` boundary
    design differences.
-/

namespace SpecEquiv.HmacHkdf

open Cslib.Crypto
open Standards

/-! ## Section 1: Byte and Bit Representation Bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def fromStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def fromStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map fromStdByte

@[simp] theorem fromStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    fromStdByte (toStdByte b) = b := by
  simp [fromStdByte, toStdByte]

@[simp] theorem toStdByte_fromStdByte (b : Standards.Byte) :
    toStdByte (fromStdByte b) = b := by
  simp [fromStdByte, toStdByte]

@[simp] theorem fromStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    fromStdBytes (toStdBytes bs) = bs := by
  simp [fromStdBytes, toStdBytes, Function.comp_def]

@[simp] theorem toStdBytes_fromStdBytes (bs : Standards.Bytes) :
    toStdBytes (fromStdBytes bs) = bs := by
  simp [fromStdBytes, toStdBytes, Function.comp_def]

theorem toStdBytes_injective : Function.Injective toStdBytes := by
  intro a b h
  have := congrArg fromStdBytes h
  simpa using this

@[simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl

@[simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_take (n : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.take n) = (toStdBytes bs).take n := by
  simp [toStdBytes]

@[simp] theorem toStdByte_zero : toStdByte (0 : Cslib.Crypto.Byte) = (0 : Standards.Byte) := rfl

@[simp] theorem toStdBytes_replicate_zero (n : Nat) :
    toStdBytes (List.replicate n (0 : Cslib.Crypto.Byte)) =
      List.replicate n (0 : Standards.Byte) := by
  simp [toStdBytes]

theorem toStdByte_xor_nat (b : Cslib.Crypto.Byte) (c : Nat) (hc : c < 256) :
    toStdByte ⟨b.val ^^^ c, Nat.xor_lt_two_pow b.isLt hc⟩ =
      toStdByte b ^^^ BitVec.ofNat 8 c := by
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte, BitVec.toNat_xor, Nat.mod_eq_of_lt hc]

/-- `Cslib.Crypto.byteBitsBE` matches `Standards.bitsMsb` on `toStdByte`. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    Cslib.Crypto.byteBitsBE b = (Standards.bitsMsb (toStdByte b)).toList := by
  have hrev : (Cslib.Crypto.byteBitsBE b).reverse = Cslib.BitString.lowBits 8 b.val :=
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

/-- `Cslib.Crypto.bytesToBitsBE` matches `Standards.bitsOfBytesMsb` on `toStdBytes`. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (bs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.bytesToBitsBE bs = Standards.bitsOfBytesMsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Cslib.Crypto.bytesToBitsBE, toStdBytes_cons, Standards.bitsOfBytesMsb,
      List.flatMap_cons, byteBitsBE_eq_bitsMsb, ih]

private theorem getElem_vec_xor {n : Nat} (X Y : Vector Bool n) (i : Nat) (h : i < n) :
    (X ^^^ Y)[i] = (X[i] ^^ Y[i]) :=
  Vector.getElem_zipWith ..

private theorem toList_vec_xor {n : Nat} (X Y : Vector Bool n) :
    (X ^^^ Y).toList = List.zipWith (· ^^ ·) X.toList Y.toList :=
  Vector.toList_zipWith

/-- `Standards.bitsLsb` is linear with respect to bitwise XOR. -/
theorem bitsLsb_xor (x y : Standards.Byte) :
    Standards.bitsLsb (x ^^^ y) = Standards.bitsLsb x ^^^ Standards.bitsLsb y := by
  ext i hi
  rw [getElem_vec_xor]
  simp [Standards.bitsLsb]

/-- `Standards.bitsMsb` is linear with respect to bitwise XOR. -/
theorem bitsMsb_xor (x y : Standards.Byte) :
    Standards.bitsMsb (x ^^^ y) = Standards.bitsMsb x ^^^ Standards.bitsMsb y := by
  ext i hi
  rw [getElem_vec_xor]
  simp [Standards.bitsMsb, Standards.bitsLsb]

/-! ### Self-contained `Standards.Basic` bit/byte helper lemmas -/

private theorem testBit_natOfBitsLsb (X : Standards.Bits) (i : Nat) :
    (Standards.natOfBitsLsb X).testBit i = X[i]?.getD false := by
  induction X generalizing i with
  | nil => simp [Standards.natOfBitsLsb]
  | cons b X ih =>
    have e : Standards.natOfBitsLsb (b :: X) = b.toNat + 2 * Standards.natOfBitsLsb X := rfl
    cases i with
    | zero => cases b <;> simp [e, Nat.testBit_zero]
    | succ i =>
      rw [e, Nat.testBit_succ, List.getElem?_cons_succ, ← ih]
      congr 1
      cases b
      · simp
      · simp; omega

private theorem bitsMsb_ofNat_natOfBitsMsb {n : Nat} (X : Vector Bool n) :
    Standards.bitsMsb (BitVec.ofNat n (Standards.natOfBitsMsb X.toList)) = X := by
  ext i hi
  have h1 : (Standards.bitsMsb (BitVec.ofNat n (Standards.natOfBitsMsb X.toList)))[i] =
      (BitVec.ofNat n (Standards.natOfBitsMsb X.toList))[n - 1 - i]'(by omega) := by
    simp [Standards.bitsMsb, Standards.bitsLsb]
  rw [h1, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Standards.natOfBitsMsb,
    testBit_natOfBitsLsb, List.getElem?_reverse (by simp; omega)]
  simp [show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega, hi]

private theorem getElem_bitsOfBytesMsb (X : Standards.Bytes) (k : Nat)
    (h : k < (Standards.bitsOfBytesMsb X).length) :
    (Standards.bitsOfBytesMsb X)[k]'h =
      (X[k / 8]'(by simp at h; omega))[7 - k % 8]'(by omega) := by
  induction X generalizing k with
  | nil => simp [Standards.bitsOfBytesMsb] at h
  | cons b X ih =>
    have hcons : Standards.bitsOfBytesMsb (b :: X) =
        (Standards.bitsMsb b).toList ++ Standards.bitsOfBytesMsb X := rfl
    simp only [hcons, List.getElem_append, Vector.length_toList]
    split
    · rename_i hk
      simp [Standards.bitsMsb, Standards.bitsLsb, show k / 8 = 0 by omega,
        show k % 8 = k by omega]
    · rename_i hk
      rw [ih]
      simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]

private theorem bitsOfBytesMsb_bytesOfBitsMsb {n : Nat} (X : Vector Bool (8 * n)) :
    Standards.bitsOfBytesMsb (Standards.bytesOfBitsMsb X).toList = X.toList := by
  refine List.ext_getElem (by simp) fun k h _ => ?_
  have h1 := congrArg (·[k % 8]'(by omega)) (bitsMsb_ofNat_natOfBitsMsb (n := 8)
    (Vector.ofFn fun j : Fin 8 => X[8 * (k / 8) + j.val]'(by simp at h; omega)))
  simpa [getElem_bitsOfBytesMsb, Standards.bytesOfBitsMsb, Standards.bitsMsb, Standards.bitsLsb,
    Nat.div_add_mod] using h1

private theorem bitsMsb_injective {n : Nat} {x y : BitVec n}
    (h : Standards.bitsMsb x = Standards.bitsMsb y) : x = y := by
  ext i hi
  have := congrArg (·[n - 1 - i]'(by omega)) h
  simpa [Standards.bitsMsb, Standards.bitsLsb, show n - 1 - (n - 1 - i) = i by omega] using this

private theorem bitsOfBytesMsb_injective {X Y : Standards.Bytes}
    (h : Standards.bitsOfBytesMsb X = Standards.bitsOfBytesMsb Y) : X = Y := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => rfl
    | cons => simpa using congrArg List.length h
  | cons a X ih =>
    cases Y with
    | nil => simpa using congrArg List.length h
    | cons b Y =>
      have hcons : (Standards.bitsMsb a).toList ++ Standards.bitsOfBytesMsb X =
          (Standards.bitsMsb b).toList ++ Standards.bitsOfBytesMsb Y := h
      obtain ⟨h1, h2⟩ := List.append_inj hcons (by simp)
      rw [bitsMsb_injective (Vector.toList_inj.1 h1), ih h2]

private theorem hash_congr_bits {B L : Nat} (H : Standards.Fips198.HashFunction B L)
    {M M' : Standards.Bits} (e : M = M') (h : M.length < 2 ^ B) :
    H M h = H M' (e ▸ h) := by
  subst e; rfl

/-! ## Section 2: Hash Agreement Predicates and FIPS 180-4 Bridge -/

/-- Byte-level hash agreement between a `Cslib.Crypto` byte-list hash function and a
`Standards.Hash` on `H`'s message-length domain. -/
def HashAgrees (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (H : Standards.Hash) : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (hM : (toStdBytes M).length < H.max),
    toStdBytes (hFun M) = (H (toStdBytes M) hM).toList

/-- Whole-byte FIPS 180-4 SHA-256 agreement between `Cslib.Crypto.SHA2.sha256Bytes` and
`Standards.Fips180.SHA256`. -/
def SHA256AgreesFips180 : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (hM : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 64),
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.SHA2.sha256Bytes M) =
      (Standards.Fips180.SHA256 (Cslib.Crypto.bytesToBitsBE M) hM).toList

/-- Whole-byte FIPS 180-4 SHA-512 agreement between `Cslib.Crypto.SHA2.sha512Bytes` and
`Standards.Fips180.SHA512`. -/
def SHA512AgreesFips180 : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (hM : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 128),
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.SHA2.sha512Bytes M) =
      (Standards.Fips180.SHA512 (Cslib.Crypto.bytesToBitsBE M) hM).toList

/-- Bit-level FIPS 180-4 SHA-256 agreement implies byte-level `Standards.Fips180.SHA256.bytes`
agreement. -/
theorem hashAgrees_of_sha256AgreesFips180 (h : SHA256AgreesFips180) :
    HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes := by
  intro M hM
  apply bitsOfBytesMsb_injective
  rw [← bytesToBitsBE_eq_bitsOfBytesMsb]
  have hbits : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 64 := by
    simp only [Cslib.Crypto.length_bytesToBitsBE]
    simp only [length_toStdBytes] at hM
    omega
  rw [h M hbits]
  have hbytes :
      Standards.bitsOfBytesMsb (Standards.Fips180.SHA256.bytes (toStdBytes M) hM).toList =
        (Standards.Fips180.SHA256 (Standards.bitsOfBytesMsb (toStdBytes M))
          (by simp only [Standards.length_bitsOfBytesMsb, length_toStdBytes]; simp only [length_toStdBytes] at hM; omega)).toList := by
    simpa only [Standards.Fips180.SHA256.bytes, Standards.Hash.ofBitsMsb] using
      bitsOfBytesMsb_bytesOfBitsMsb (n := 32)
        (Standards.Fips180.SHA256 (Standards.bitsOfBytesMsb (toStdBytes M))
          (by simp only [Standards.length_bitsOfBytesMsb, length_toStdBytes]; simp only [length_toStdBytes] at hM; omega))
  rw [hbytes]
  exact congrArg Vector.toList
    (hash_congr_bits (B := 64) (L := 32) (@Standards.Fips180.SHA256)
      (bytesToBitsBE_eq_bitsOfBytesMsb M) hbits)

/-- Bit-level FIPS 180-4 SHA-512 agreement implies byte-level `Standards.Fips180.SHA512.bytes`
agreement. -/
theorem hashAgrees_of_sha512AgreesFips180 (h : SHA512AgreesFips180) :
    HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes := by
  intro M hM
  apply bitsOfBytesMsb_injective
  rw [← bytesToBitsBE_eq_bitsOfBytesMsb]
  have hbits : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 128 := by
    simp only [Cslib.Crypto.length_bytesToBitsBE]
    simp only [length_toStdBytes] at hM
    omega
  rw [h M hbits]
  have hbytes :
      Standards.bitsOfBytesMsb (Standards.Fips180.SHA512.bytes (toStdBytes M) hM).toList =
        (Standards.Fips180.SHA512 (Standards.bitsOfBytesMsb (toStdBytes M))
          (by simp only [Standards.length_bitsOfBytesMsb, length_toStdBytes]; simp only [length_toStdBytes] at hM; omega)).toList := by
    simpa only [Standards.Fips180.SHA512.bytes, Standards.Hash.ofBitsMsb] using
      bitsOfBytesMsb_bytesOfBitsMsb (n := 64)
        (Standards.Fips180.SHA512 (Standards.bitsOfBytesMsb (toStdBytes M))
          (by simp only [Standards.length_bitsOfBytesMsb, length_toStdBytes]; simp only [length_toStdBytes] at hM; omega))
  rw [hbytes]
  exact congrArg Vector.toList
    (hash_congr_bits (B := 128) (L := 64) (@Standards.Fips180.SHA512)
      (bytesToBitsBE_eq_bitsOfBytesMsb M) hbits)

/-- Unconditional whole-byte FIPS 180-4 SHA-256 agreement, discharged via
`SpecEquiv.Fips180SHA2.sha256_bytesToBitsBE_equiv`. -/
theorem sha256AgreesFips180 : SHA256AgreesFips180 := by
  intro M hM
  have hvalid : Cslib.Crypto.SHA2.ValidSHA256Input M := by
    unfold Cslib.Crypto.SHA2.ValidSHA256Input
    simp only [Cslib.Crypto.length_bytesToBitsBE] at hM
    omega
  rw [Cslib.Crypto.SHA2.sha256Bytes_eq_toList]
  exact SpecEquiv.Fips180SHA2.sha256_bytesToBitsBE_equiv M hvalid

/-- Unconditional whole-byte FIPS 180-4 SHA-512 agreement, discharged via
`SpecEquiv.Fips180SHA2.sha512_bytesToBitsBE_equiv`. -/
theorem sha512AgreesFips180 : SHA512AgreesFips180 := by
  intro M hM
  have hvalid : Cslib.Crypto.SHA2.ValidSHA512Input M := by
    unfold Cslib.Crypto.SHA2.ValidSHA512Input
    simp only [Cslib.Crypto.length_bytesToBitsBE] at hM
    omega
  rw [Cslib.Crypto.SHA2.sha512Bytes_eq_toList]
  exact SpecEquiv.Fips180SHA2.sha512_bytesToBitsBE_equiv M hvalid

/-- Unconditional byte-level SHA-256 hash agreement between `Cslib.Crypto.SHA2.sha256Bytes` and
`Standards.Fips180.SHA256.bytes`. -/
theorem sha256Bytes_hashAgrees :
    HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes :=
  hashAgrees_of_sha256AgreesFips180 sha256AgreesFips180

/-- Unconditional byte-level SHA-512 hash agreement between `Cslib.Crypto.SHA2.sha512Bytes` and
`Standards.Fips180.SHA512.bytes`. -/
theorem sha512Bytes_hashAgrees :
    HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes :=
  hashAgrees_of_sha512AgreesFips180 sha512AgreesFips180

/-! ## Section 3: HMAC Equivalence vs RFC 2104 (`Standards.Rfc2104`) -/

private theorem toStdBytes_xorBothPads (bs : List Cslib.Crypto.Byte) :
    toStdBytes (Cslib.Crypto.HMAC.Internal.xorBothPads bs).1 =
      (toStdBytes bs).map (· ^^^ (0x36 : Standards.Byte)) ∧
    toStdBytes (Cslib.Crypto.HMAC.Internal.xorBothPads bs).2 =
      (toStdBytes bs).map (· ^^^ (0x5c : Standards.Byte)) := by
  induction bs with
  | nil => simp [Cslib.Crypto.HMAC.Internal.xorBothPads]
  | cons b bs ih =>
    simp only [Cslib.Crypto.HMAC.Internal.xorBothPads, toStdBytes_cons, List.map_cons,
      List.cons.injEq]
    exact ⟨⟨toStdByte_xor_nat b 0x36 (by decide), ih.1⟩,
      ⟨toStdByte_xor_nat b 0x5c (by decide), ih.2⟩⟩

private theorem toList_xor_replicate_byte {n : Nat} (X : Vector Standards.Byte n)
    (c : Standards.Byte) :
    (X ^^^ Vector.replicate n c).toList = X.toList.map (· ^^^ c) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [Vector.getElem_toList, List.getElem_map]
  exact (Vector.getElem_zipWith ..).trans (by simp)

private theorem hash_congr_bytes (H : Standards.Hash) {M M' : Standards.Bytes} (e : M = M')
    (h : M.length < H.max) : H M h = H M' (e ▸ h) := by
  subst e; rfl

private theorem toList_first_eq {α : Type} (s : Nat) (X : List α) (h : s ≤ X.length) :
    (Standards.first s X h).toList = X.take s := rfl

private theorem rfc2104_HMAC_short_eq (H : Standards.Hash) (K text : Standards.Bytes)
    (h : K.length ≤ H.B ∧ H.B + text.length < H.max) :
    Standards.Rfc2104.HMAC.short H K text h =
      H ((K ++ List.replicate (H.B - K.length) (0 : Standards.Byte)).map
            (· ^^^ (0x5c : Standards.Byte)) ++
          (H ((K ++ List.replicate (H.B - K.length) (0 : Standards.Byte)).map
              (· ^^^ (0x36 : Standards.Byte)) ++ text) (by simp; omega)).toList)
        (by have := H.sizes; simp; omega) := by
  unfold Standards.Rfc2104.HMAC.short
  dsimp only
  refine hash_congr_bytes H ?_ _
  rw [Vector.toList_append,
    show Standards.Rfc2104.opad H.B = Vector.replicate H.B (0x5c : Standards.Byte) from rfl,
    toList_xor_replicate_byte]
  simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate, toList_first_eq,
    List.take_of_length_le (Nat.le_refl K.length)]
  congr 2
  refine hash_congr_bytes H ?_ _
  rw [show Standards.Rfc2104.ipad H.B = Vector.replicate H.B (0x36 : Standards.Byte) from rfl,
    toList_xor_replicate_byte]
  simp [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate,
    List.take_of_length_le (Nat.le_refl K.length)]

/-- Generic RFC 2104 HMAC equivalence: `Cslib.Crypto.HMAC`'s outer-input construction over any
byte-list hash function `hFun` agreeing with `H : Standards.Hash` equals
`Standards.Rfc2104.HMAC H` on the full RFC 2104 / hash length domain. -/
theorem hmacOuterInput_eq_rfc2104_HMAC
    (H : Standards.Hash) (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hHash : HashAgrees hFun H) (key text : List Cslib.Crypto.Byte)
    (h : (toStdBytes key).length < H.max ∧ H.B + (toStdBytes text).length < H.max) :
    toStdBytes (hFun (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun H.B key text)) =
      (Standards.Rfc2104.HMAC H (toStdBytes key) (toStdBytes text) h).toList := by
  have hsizes := H.sizes
  -- Identify the normalized key `K'` and its padded `H.B`-byte key block `K0`.
  obtain ⟨K', hK'len, hK0, hRfc⟩ :
      ∃ (K' : Standards.Bytes) (hK'len : K'.length ≤ H.B),
        toStdBytes (Cslib.Crypto.HMAC.Internal.keyBlockList hFun H.B key) =
          K' ++ List.replicate (H.B - K'.length) (0 : Standards.Byte) ∧
        Standards.Rfc2104.HMAC H (toStdBytes key) (toStdBytes text) h =
          Standards.Rfc2104.HMAC.short H K' (toStdBytes text) ⟨hK'len, h.2⟩ := by
    by_cases hgt : H.B < key.length
    · have hkm : toStdBytes (hFun key) = (H (toStdBytes key) h.1).toList := hHash key h.1
      have hkmLen : (hFun key).length = H.L := by
        have := congrArg List.length hkm
        simpa using this
      refine ⟨(H (toStdBytes key) h.1).toList, by simp [hsizes.2.1], ?_, ?_⟩
      · simp [Cslib.Crypto.HMAC.Internal.keyBlockList, hgt, hkm, hkmLen]
      · simp [Standards.Rfc2104.HMAC, hgt]
    · refine ⟨toStdBytes key, by simp; omega, ?_, ?_⟩
      · simp [Cslib.Crypto.HMAC.Internal.keyBlockList, hgt]
      · have hng : ¬ H.B < key.length := hgt
        simp [Standards.Rfc2104.HMAC, hng]
  have hK0len : (toStdBytes (Cslib.Crypto.HMAC.Internal.keyBlockList hFun H.B key)).length = H.B := by
    rw [hK0]
    simp; omega
  have hPads := toStdBytes_xorBothPads (Cslib.Crypto.HMAC.Internal.keyBlockList hFun H.B key)
  have hInnerLen :
      (toStdBytes ((Cslib.Crypto.HMAC.Internal.xorBothPads
        (Cslib.Crypto.HMAC.Internal.keyBlockList hFun H.B key)).1 ++ text)).length < H.max := by
    rw [toStdBytes_append, List.length_append, hPads.1, List.length_map, hK0len]
    exact h.2
  have hInnerHash :
      toStdBytes (hFun ((Cslib.Crypto.HMAC.Internal.xorBothPads
        (Cslib.Crypto.HMAC.Internal.keyBlockList hFun H.B key)).1 ++ text)) =
      (H ((K' ++ List.replicate (H.B - K'.length) (0 : Standards.Byte)).map
            (· ^^^ (0x36 : Standards.Byte)) ++ toStdBytes text)
        (by have h2 := h.2; simp at h2 ⊢; omega)).toList := by
    rw [hHash _ hInnerLen]
    congr 1
    refine hash_congr_bytes H ?_ _
    rw [toStdBytes_append, hPads.1, hK0]
  have hOuterLen :
      (toStdBytes (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun H.B key text)).length < H.max := by
    unfold Cslib.Crypto.HMAC.Internal.hmacOuterInput
    dsimp only
    rw [toStdBytes_append, List.length_append, hPads.2, List.length_map, hK0len, hInnerHash,
      Vector.length_toList]
    exact hsizes.2.2
  rw [hHash _ hOuterLen, hRfc, rfc2104_HMAC_short_eq]
  congr 1
  refine hash_congr_bytes H ?_ _
  unfold Cslib.Crypto.HMAC.Internal.hmacOuterInput
  dsimp only
  rw [toStdBytes_append, hPads.2, hK0, hInnerHash]

/-- Full-length `Standards.Rfc2104.HMAC_t` equivalence: taking all `8 * H.L` MSB-first bits of
`Standards.Rfc2104.HMAC` agrees with `bytesToBitsBE` of `Cslib.Crypto.HMAC`'s byte output. -/
theorem hmacOuterInput_eq_rfc2104_HMAC_t_full
    (H : Standards.Hash) (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hHash : HashAgrees hFun H) (key text : List Cslib.Crypto.Byte)
    (h : (toStdBytes key).length < H.max ∧ H.B + (toStdBytes text).length < H.max) :
    Cslib.Crypto.bytesToBitsBE
        (hFun (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun H.B key text)) =
      (Standards.Rfc2104.HMAC_t H (8 * H.L) (toStdBytes key) (toStdBytes text) h
        (Nat.le_refl _)).toList := by
  rw [bytesToBitsBE_eq_bitsOfBytesMsb, hmacOuterInput_eq_rfc2104_HMAC H hFun hHash key text h]
  simp [Standards.Rfc2104.HMAC_t, List.take_of_length_le]

/-- Concrete RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA256Bytes`, parameterized by
SHA-256 agreement. -/
theorem hmacSHA256Bytes_eq_rfc2104_HMAC_of_hashAgrees
    (hSHA256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes key text) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList :=
  hmacOuterInput_eq_rfc2104_HMAC Standards.Fips180.SHA256.bytes Cslib.Crypto.SHA2.sha256Bytes
    hSHA256 key text (by simpa [length_toStdBytes] using h)

/-- Unconditional RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA256Bytes` over the full
SHA-256 message-length domain. -/
theorem hmacSHA256Bytes_eq_rfc2104_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes key text) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList :=
  hmacSHA256Bytes_eq_rfc2104_HMAC_of_hashAgrees sha256Bytes_hashAgrees key text h

/-- Unconditional RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA256` over the full
SHA-256 message-length domain. -/
theorem hmacSHA256_eq_rfc2104_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA256 key text).toList =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList := by
  rw [← Cslib.Crypto.HMAC.hmacSHA256Bytes_eq_toList]
  exact hmacSHA256Bytes_eq_rfc2104_HMAC key text h

/-- Unconditional full-length `Standards.Rfc2104.HMAC_t` equivalence for HMAC-SHA-256. -/
theorem hmacSHA256Bytes_eq_rfc2104_HMAC_t_full
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA256Bytes key text) =
      (Standards.Rfc2104.HMAC_t Standards.Fips180.SHA256.bytes 256
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)
        (Nat.le_refl _)).toList :=
  hmacOuterInput_eq_rfc2104_HMAC_t_full Standards.Fips180.SHA256.bytes
    Cslib.Crypto.SHA2.sha256Bytes sha256Bytes_hashAgrees key text
    (by simpa [length_toStdBytes] using h)

/-- Concrete RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA512Bytes`, parameterized by
SHA-512 agreement. -/
theorem hmacSHA512Bytes_eq_rfc2104_HMAC_of_hashAgrees
    (hSHA512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA512Bytes key text) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA512.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList :=
  hmacOuterInput_eq_rfc2104_HMAC Standards.Fips180.SHA512.bytes Cslib.Crypto.SHA2.sha512Bytes
    hSHA512 key text (by simpa [length_toStdBytes] using h)

/-- Unconditional RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA512Bytes` over the full
SHA-512 message-length domain. -/
theorem hmacSHA512Bytes_eq_rfc2104_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA512Bytes key text) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA512.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList :=
  hmacSHA512Bytes_eq_rfc2104_HMAC_of_hashAgrees sha512Bytes_hashAgrees key text h

/-- Unconditional RFC 2104 equivalence for `Cslib.Crypto.HMAC.hmacSHA512` over the full
SHA-512 message-length domain. -/
theorem hmacSHA512_eq_rfc2104_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA512 key text).toList =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA512.bytes
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)).toList := by
  rw [← Cslib.Crypto.HMAC.hmacSHA512Bytes_eq_toList]
  exact hmacSHA512Bytes_eq_rfc2104_HMAC key text h

/-- Unconditional full-length `Standards.Rfc2104.HMAC_t` equivalence for HMAC-SHA-512. -/
theorem hmacSHA512Bytes_eq_rfc2104_HMAC_t_full
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA512Bytes key text) =
      (Standards.Rfc2104.HMAC_t Standards.Fips180.SHA512.bytes 512
        (toStdBytes key) (toStdBytes text) (by simpa [length_toStdBytes] using h)
        (Nat.le_refl _)).toList :=
  hmacOuterInput_eq_rfc2104_HMAC_t_full Standards.Fips180.SHA512.bytes
    Cslib.Crypto.SHA2.sha512Bytes sha512Bytes_hashAgrees key text
    (by simpa [length_toStdBytes] using h)

/-! ## Section 4: HMAC Equivalence vs FIPS 198-1 (`Standards.Fips198`) -/

/-- Serialize `Standards.Bytes` into `Standards.Bits` under an arbitrary `BitOrder`. -/
def bitsOfBytesOrder (bits : Standards.Fips198.BitOrder) (bs : Standards.Bytes) :
    Standards.Bits :=
  bs.flatMap fun b => (bits b).toList

@[simp] theorem length_bitsOfBytesOrder (bits : Standards.Fips198.BitOrder)
    (bs : Standards.Bytes) :
    (bitsOfBytesOrder bits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [bitsOfBytesOrder]
  | cons b bs ih =>
    simp only [bitsOfBytesOrder, List.flatMap_cons, List.length_append, Vector.length_toList,
      List.length_cons] at ih ⊢
    omega

@[simp] theorem bitsOfBytesOrder_append (bits : Standards.Fips198.BitOrder)
    (xs ys : Standards.Bytes) :
    bitsOfBytesOrder bits (xs ++ ys) =
      bitsOfBytesOrder bits xs ++ bitsOfBytesOrder bits ys :=
  List.flatMap_append

theorem bitsOfBytesOrder_bitsMsb (bs : Standards.Bytes) :
    bitsOfBytesOrder Standards.bitsMsb bs = Standards.bitsOfBytesMsb bs := rfl

private theorem bits_zero_of_xor_linear (bits : Standards.Fips198.BitOrder)
    (hlin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y) :
    bits (0 : Standards.Byte) = Standards.zeros 8 := by
  ext i hi
  have h := congrArg (·[i]'hi) (hlin 0 0)
  rw [getElem_vec_xor] at h
  simp only [BitVec.xor_self, Bool.xor_self] at h
  rw [Standards.zeros, Vector.getElem_replicate]
  exact h

private theorem bitsOfBytesOrder_replicate_zero (bits : Standards.Fips198.BitOrder)
    (hlin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y) (n : Nat) :
    bitsOfBytesOrder bits (List.replicate n (0 : Standards.Byte)) =
      List.replicate (8 * n) (0 : Bool) := by
  have hz := bits_zero_of_xor_linear bits hlin
  simp only [bitsOfBytesOrder, List.flatMap_replicate, hz, Vector.toList_replicate,
    List.flatten_replicate_replicate, Nat.mul_comm]

private theorem bitsOfBytesOrder_map_xor (bits : Standards.Fips198.BitOrder)
    (hlin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y)
    (X : Standards.Bytes) (c : Standards.Byte) :
    bitsOfBytesOrder bits (X.map (· ^^^ c)) =
      List.zipWith (· ^^ ·) (bitsOfBytesOrder bits X)
        (List.replicate X.length (bits c).toList).flatten := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [bitsOfBytesOrder, List.map_cons, List.flatMap_cons, List.length_cons,
      List.replicate_succ, List.flatten_cons, hlin, toList_vec_xor] at ih ⊢
    rw [ih, List.zipWith_append (by simp)]

private theorem toList_flatten_replicate {α : Type} {n m : Nat} (v : Vector α m) :
    (Vector.replicate n v).flatten.toList = (List.replicate n v.toList).flatten := by
  simp [Vector.flatten]
  rfl

/-- Generic FIPS 198-1 HMAC equivalence on whole-byte keys and messages for any XOR-linear
`BitOrder` and `Standards.Fips198.HashFunction B L`. -/
theorem hmacOuterInput_eq_fips198_HMAC
    {B L : Nat} (bits : Standards.Fips198.BitOrder)
    (hlin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y)
    (H : Standards.Fips198.HashFunction B L)
    (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hHash : ∀ (M : List Cslib.Crypto.Byte)
      (hM : (bitsOfBytesOrder bits (toStdBytes M)).length < 2 ^ B),
      bitsOfBytesOrder bits (toStdBytes (hFun M)) =
        (H (bitsOfBytesOrder bits (toStdBytes M)) hM).toList)
    (key text : List Cslib.Crypto.Byte)
    (hK : L ≤ B ∧ (bitsOfBytesOrder bits (toStdBytes key)).length < 2 ^ B)
    (hT : (bitsOfBytesOrder bits (toStdBytes text)).length < 2 ^ B - 8 * B ∧
      8 * L < 2 ^ B - 8 * B) :
    bitsOfBytesOrder bits
        (toStdBytes (hFun (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun B key text))) =
      (Standards.Fips198.HMAC bits (@H)
        (bitsOfBytesOrder bits (toStdBytes key))
        (bitsOfBytesOrder bits (toStdBytes text)) hK hT).toList := by
  -- Step 1-3: `keyBlockList` matches `Standards.Fips198.K0` bit-for-bit.
  have hK0 :
      bitsOfBytesOrder bits (toStdBytes (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)) =
        (Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK).toList := by
    by_cases hgt : B < key.length
    · have hkm := hHash key hK.2
      have hkmLen : (hFun key).length = L := by
        have := congrArg List.length hkm
        simp at this
        omega
      have hne : ¬ (bitsOfBytesOrder bits (toStdBytes key)).length = 8 * B := by simp; omega
      have hgtBits : (bitsOfBytesOrder bits (toStdBytes key)).length > 8 * B := by simp; omega
      simp only [Cslib.Crypto.HMAC.Internal.keyBlockList, hgt, ↓reduceIte, toStdBytes_append,
        toStdBytes_replicate_zero, bitsOfBytesOrder_append, hkm, hkmLen,
        bitsOfBytesOrder_replicate_zero bits hlin, Standards.Fips198.K0, hne, hgtBits,
        ↓reduceDIte, Vector.toList_cast, Vector.toList_append, Vector.toList_replicate]
    · by_cases heq : key.length = B
      · have heqBits : (bitsOfBytesOrder bits (toStdBytes key)).length = 8 * B := by
          simp [heq]
        have hkb : Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key = key := by
          simp [Cslib.Crypto.HMAC.Internal.keyBlockList, heq]
        rw [hkb]
        simp only [Standards.Fips198.K0, heqBits, ↓reduceDIte, toList_first_eq,
          List.take_of_length_le (le_of_eq heqBits)]
      · have hne : ¬ (bitsOfBytesOrder bits (toStdBytes key)).length = 8 * B := by simp; omega
        have hng : ¬ (bitsOfBytesOrder bits (toStdBytes key)).length > 8 * B := by simp; omega
        have hkb : Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key =
            key ++ List.replicate (B - key.length) 0 := by
          simp [Cslib.Crypto.HMAC.Internal.keyBlockList, hgt]
        rw [hkb, Standards.Fips198.K0, dite_eq_right hne, dite_eq_right hng]
        simp only [toStdBytes_append, toStdBytes_replicate_zero, bitsOfBytesOrder_append,
          bitsOfBytesOrder_replicate_zero bits hlin, Vector.toList_cast, Vector.toList_append,
          Vector.toList_replicate, toList_first_eq, length_bitsOfBytesOrder, length_toStdBytes,
          Nat.mul_sub]
        rw [List.take_of_length_le (by simp)]
  have hK0lenBytes :
      (toStdBytes (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)).length = B := by
    have := congrArg List.length hK0
    simp only [length_bitsOfBytesOrder, Vector.length_toList] at this
    omega
  -- Step 4 & 7: `xorBothPads` matches `K0 ^^^ ipad` and `K0 ^^^ opad`.
  have hPad (c : Standards.Byte) :
      bitsOfBytesOrder bits
          ((toStdBytes (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)).map (· ^^^ c)) =
        (Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK ^^^
          (Vector.replicate B (bits c)).flatten.cast (by omega)).toList := by
    rw [bitsOfBytesOrder_map_xor bits hlin, hK0, hK0lenBytes, toList_vec_xor]
    congr 1
    rw [Vector.toList_cast, toList_flatten_replicate]
  have hPads := toStdBytes_xorBothPads (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)
  -- Step 5-6: Inner hash.
  have hInnerEq :
      bitsOfBytesOrder bits (toStdBytes ((Cslib.Crypto.HMAC.Internal.xorBothPads
        (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)).1 ++ text)) =
      (Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK ^^^
        Standards.Fips198.ipad bits B).toList ++ bitsOfBytesOrder bits (toStdBytes text) := by
    rw [toStdBytes_append, bitsOfBytesOrder_append, hPads.1]
    exact congrArg (· ++ bitsOfBytesOrder bits (toStdBytes text)) (hPad 0x36)
  have hInnerLen :
      (bitsOfBytesOrder bits (toStdBytes ((Cslib.Crypto.HMAC.Internal.xorBothPads
        (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)).1 ++ text))).length < 2 ^ B := by
    rw [hInnerEq, List.length_append, Vector.length_toList]
    omega
  have hInnerHash :
      bitsOfBytesOrder bits (toStdBytes (hFun ((Cslib.Crypto.HMAC.Internal.xorBothPads
        (Cslib.Crypto.HMAC.Internal.keyBlockList hFun B key)).1 ++ text))) =
      (H ((Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK ^^^
            Standards.Fips198.ipad bits B).toList ++ bitsOfBytesOrder bits (toStdBytes text))
        (by rw [List.length_append, Vector.length_toList]; omega)).toList := by
    rw [hHash _ hInnerLen]
    exact congrArg Vector.toList (hash_congr_bits (@H) hInnerEq hInnerLen)
  -- Step 8-9: Outer hash.
  have hOuterEq :
      bitsOfBytesOrder bits
        (toStdBytes (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun B key text)) =
      ((Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK ^^^
          Standards.Fips198.opad bits B) ++
        H ((Standards.Fips198.K0 (@H) (bitsOfBytesOrder bits (toStdBytes key)) hK ^^^
            Standards.Fips198.ipad bits B).toList ++ bitsOfBytesOrder bits (toStdBytes text))
          (by rw [List.length_append, Vector.length_toList]; omega)).toList := by
    unfold Cslib.Crypto.HMAC.Internal.hmacOuterInput
    dsimp only
    rw [toStdBytes_append, bitsOfBytesOrder_append, hPads.2, Vector.toList_append, hInnerHash]
    exact congrArg (· ++ _) (hPad 0x5c)
  have hOuterLen :
      (bitsOfBytesOrder bits
        (toStdBytes (Cslib.Crypto.HMAC.Internal.hmacOuterInput hFun B key text))).length < 2 ^ B := by
    rw [hOuterEq, Vector.length_toList]
    omega
  rw [hHash _ hOuterLen]
  unfold Standards.Fips198.HMAC
  exact congrArg Vector.toList (hash_congr_bits (@H) hOuterEq hOuterLen)

/-- Parameterized FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA256Bytes`. -/
theorem hmacSHA256Bytes_eq_fips198_HMAC_of_hashAgrees
    (hSHA256 : SHA256AgreesFips180)
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA256Bytes key text) =
      (Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList := by
  have hHash : ∀ (M : List Cslib.Crypto.Byte)
      (hM : (bitsOfBytesOrder Standards.bitsMsb (toStdBytes M)).length < 2 ^ 64),
      bitsOfBytesOrder Standards.bitsMsb (toStdBytes (Cslib.Crypto.SHA2.sha256Bytes M)) =
        (Standards.Fips180.SHA256 (bitsOfBytesOrder Standards.bitsMsb (toStdBytes M)) hM).toList := by
    intro M hM
    rw [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb]
    have hM' : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 64 := by
      simpa [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb] using hM
    rw [hSHA256 M hM']
    exact congrArg Vector.toList
      (hash_congr_bits (B := 64) (L := 32) (@Standards.Fips180.SHA256)
        (bytesToBitsBE_eq_bitsOfBytesMsb M) hM')
  have hmain := hmacOuterInput_eq_fips198_HMAC (B := 64) (L := 32)
    Standards.bitsMsb bitsMsb_xor (@Standards.Fips180.SHA256) Cslib.Crypto.SHA2.sha256Bytes hHash
    key text (by simp; omega) (by simp; omega)
  have hcongr : ∀ {k1 k2 t1 t2 : Standards.Bits} (ek : k1 = k2) (et : t1 = t2) (hk1 : _) (ht1 : _),
      Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
          k1 t1 hk1 ht1 =
        Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
          k2 t2 (ek ▸ hk1) (et ▸ ht1) := by
    intro k1 k2 t1 t2 ek et hk1 ht1; subst ek; subst et; rfl
  calc
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA256Bytes key text)
        = bitsOfBytesOrder Standards.bitsMsb
            (toStdBytes (Cslib.Crypto.HMAC.hmacSHA256Bytes key text)) := by
          rw [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb]
    _ = (Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
          (bitsOfBytesOrder Standards.bitsMsb (toStdBytes key))
          (bitsOfBytesOrder Standards.bitsMsb (toStdBytes text))
          (by simp; omega) (by simp; omega)).toList := hmain
    _ = _ := congrArg Vector.toList
          (hcongr (bytesToBitsBE_eq_bitsOfBytesMsb key).symm
            (bytesToBitsBE_eq_bitsOfBytesMsb text).symm _ _)

/-- Unconditional FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA256Bytes` against
`Standards.Fips198.HMAC Standards.bitsMsb (@Standards.Fips180.SHA256)`. -/
theorem hmacSHA256Bytes_eq_fips198_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA256Bytes key text) =
      (Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList :=
  hmacSHA256Bytes_eq_fips198_HMAC_of_hashAgrees sha256AgreesFips180 key text h

/-- Unconditional FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA256`. -/
theorem hmacSHA256_eq_fips198_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA256 key text).toList =
      (Standards.Fips198.HMAC (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList := by
  rw [← Cslib.Crypto.HMAC.hmacSHA256Bytes_eq_toList]
  exact hmacSHA256Bytes_eq_fips198_HMAC key text h

/-- Parameterized FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA512Bytes`. -/
theorem hmacSHA512Bytes_eq_fips198_HMAC_of_hashAgrees
    (hSHA512 : SHA512AgreesFips180)
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA512Bytes key text) =
      (Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList := by
  have hHash : ∀ (M : List Cslib.Crypto.Byte)
      (hM : (bitsOfBytesOrder Standards.bitsMsb (toStdBytes M)).length < 2 ^ 128),
      bitsOfBytesOrder Standards.bitsMsb (toStdBytes (Cslib.Crypto.SHA2.sha512Bytes M)) =
        (Standards.Fips180.SHA512 (bitsOfBytesOrder Standards.bitsMsb (toStdBytes M)) hM).toList := by
    intro M hM
    rw [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb]
    have hM' : (Cslib.Crypto.bytesToBitsBE M).length < 2 ^ 128 := by
      simpa [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb] using hM
    rw [hSHA512 M hM']
    exact congrArg Vector.toList
      (hash_congr_bits (B := 128) (L := 64) (@Standards.Fips180.SHA512)
        (bytesToBitsBE_eq_bitsOfBytesMsb M) hM')
  have hmain := hmacOuterInput_eq_fips198_HMAC (B := 128) (L := 64)
    Standards.bitsMsb bitsMsb_xor (@Standards.Fips180.SHA512) Cslib.Crypto.SHA2.sha512Bytes hHash
    key text (by simp; omega) (by simp; omega)
  have hcongr : ∀ {k1 k2 t1 t2 : Standards.Bits} (ek : k1 = k2) (et : t1 = t2) (hk1 : _) (ht1 : _),
      Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
          k1 t1 hk1 ht1 =
        Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
          k2 t2 (ek ▸ hk1) (et ▸ ht1) := by
    intro k1 k2 t1 t2 ek et hk1 ht1; subst ek; subst et; rfl
  calc
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA512Bytes key text)
        = bitsOfBytesOrder Standards.bitsMsb
            (toStdBytes (Cslib.Crypto.HMAC.hmacSHA512Bytes key text)) := by
          rw [bitsOfBytesOrder_bitsMsb, ← bytesToBitsBE_eq_bitsOfBytesMsb]
    _ = (Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
          (bitsOfBytesOrder Standards.bitsMsb (toStdBytes key))
          (bitsOfBytesOrder Standards.bitsMsb (toStdBytes text))
          (by simp; omega) (by simp; omega)).toList := hmain
    _ = _ := congrArg Vector.toList
          (hcongr (bytesToBitsBE_eq_bitsOfBytesMsb key).symm
            (bytesToBitsBE_eq_bitsOfBytesMsb text).symm _ _)

/-- Unconditional FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA512Bytes` against
`Standards.Fips198.HMAC Standards.bitsMsb (@Standards.Fips180.SHA512)`. -/
theorem hmacSHA512Bytes_eq_fips198_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA512Bytes key text) =
      (Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList :=
  hmacSHA512Bytes_eq_fips198_HMAC_of_hashAgrees sha512AgreesFips180 key text h

/-- Unconditional FIPS 198-1 equivalence for `Cslib.Crypto.HMAC.hmacSHA512`. -/
theorem hmacSHA512_eq_fips198_HMAC
    (key text : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.HMAC.hmacSHA512 key text).toList =
      (Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (by simp; omega) (by simp; omega)).toList := by
  rw [← Cslib.Crypto.HMAC.hmacSHA512Bytes_eq_toList]
  exact hmacSHA512Bytes_eq_fips198_HMAC key text h

/-- Unconditional full-length FIPS 198-1 verification (`Standards.Fips198.verify` with `n = 256`)
accepts a byte-aligned MAC tag iff it equals `Cslib.Crypto.HMAC.hmacSHA256Bytes`. -/
theorem hmacSHA256Bytes_iff_fips198_verify_full
    (key text tag : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) :
    Standards.Fips198.verify (B := 64) (L := 32) Standards.bitsMsb (@Standards.Fips180.SHA256) 256
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (Cslib.Crypto.bytesToBitsBE tag) (by simp; omega) (by simp; omega) (Nat.le_refl _) = true ↔
      Cslib.Crypto.HMAC.hmacSHA256Bytes key text = tag := by
  have heq := hmacSHA256Bytes_eq_fips198_HMAC key text h
  unfold Standards.Fips198.verify Standards.Fips198.truncate
  rw [toList_first_eq, List.take_of_length_le (by simp), ← heq]
  simp only [decide_eq_true_eq]
  exact ⟨fun hbits => Cslib.Crypto.bytesToBitsBE_injective hbits, fun htag => congrArg _ htag⟩

/-- Unconditional full-length FIPS 198-1 verification (`Standards.Fips198.verify` with `n = 512`)
accepts a byte-aligned MAC tag iff it equals `Cslib.Crypto.HMAC.hmacSHA512Bytes`. -/
theorem hmacSHA512Bytes_iff_fips198_verify_full
    (key text tag : List Cslib.Crypto.Byte)
    (h : key.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) :
    Standards.Fips198.verify (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512) 512
        (Cslib.Crypto.bytesToBitsBE key) (Cslib.Crypto.bytesToBitsBE text)
        (Cslib.Crypto.bytesToBitsBE tag) (by simp; omega) (by simp; omega) (Nat.le_refl _) = true ↔
      Cslib.Crypto.HMAC.hmacSHA512Bytes key text = tag := by
  have heq := hmacSHA512Bytes_eq_fips198_HMAC key text h
  unfold Standards.Fips198.verify Standards.Fips198.truncate
  rw [toList_first_eq, List.take_of_length_le (by simp), ← heq]
  simp only [decide_eq_true_eq]
  exact ⟨fun hbits => Cslib.Crypto.bytesToBitsBE_injective hbits, fun htag => congrArg _ htag⟩

/-! ## Section 5: HKDF Equivalence vs RFC 5869 (`Standards.Rfc5869`) -/

/-- Agreement between a byte-list MAC function and `Standards.Rfc2104.HMAC H` on `H`'s domain. -/
def MacAgrees (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (H : Standards.Hash) : Prop :=
  ∀ (key text : List Cslib.Crypto.Byte)
    (h : (toStdBytes key).length < H.max ∧ H.B + (toStdBytes text).length < H.max),
    toStdBytes (mac key text) = (Standards.Rfc2104.HMAC H (toStdBytes key) (toStdBytes text) h).toList

/-- `HashAgrees` for SHA-256 yields `MacAgrees` for `Cslib.Crypto.HMAC.hmacSHA256Bytes`. -/
theorem macAgrees_hmacSHA256Bytes
    (hSHA256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes) :
    MacAgrees Cslib.Crypto.HMAC.hmacSHA256Bytes Standards.Fips180.SHA256.bytes := by
  intro key text h
  exact hmacOuterInput_eq_rfc2104_HMAC Standards.Fips180.SHA256.bytes Cslib.Crypto.SHA2.sha256Bytes
    hSHA256 key text h

/-- `HashAgrees` for SHA-512 yields `MacAgrees` for `Cslib.Crypto.HMAC.hmacSHA512Bytes`. -/
theorem macAgrees_hmacSHA512Bytes
    (hSHA512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes) :
    MacAgrees Cslib.Crypto.HMAC.hmacSHA512Bytes Standards.Fips180.SHA512.bytes := by
  intro key text h
  exact hmacOuterInput_eq_rfc2104_HMAC Standards.Fips180.SHA512.bytes Cslib.Crypto.SHA2.sha512Bytes
    hSHA512 key text h

/-- Appending zeros to an empty key up to `H.L ≤ H.B` bytes does not change
`Standards.Rfc2104.HMAC`. -/
private theorem rfc2104_HMAC_replicate_zero_eq_nil (H : Standards.Hash) (text : Standards.Bytes)
    (h0 : ([] : Standards.Bytes).length < H.max ∧ H.B + text.length < H.max)
    (hL : (List.replicate H.L (0 : Standards.Byte)).length < H.max ∧ H.B + text.length < H.max) :
    Standards.Rfc2104.HMAC H (List.replicate H.L (0 : Standards.Byte)) text hL =
      Standards.Rfc2104.HMAC H [] text h0 := by
  have hsizes := H.sizes
  have h1 : ¬ (List.replicate H.L (0 : Standards.Byte)).length > H.B := by simp; omega
  have h2 : ¬ ([] : Standards.Bytes).length > H.B := by simp
  have hadd : H.L + (H.B - H.L) = H.B := by omega
  simp only [Standards.Rfc2104.HMAC, h1, h2, ↓reduceDIte]
  rw [rfc2104_HMAC_short_eq, rfc2104_HMAC_short_eq]
  refine hash_congr_bytes H ?_ _
  simp [hadd]

/-- Generic RFC 5869 §2.2 `HKDF-Extract` equivalence for all `salt` (including `salt = []`). -/
theorem hkdfExtractWith_eq_rfc5869_HKDF_Extract
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hMac : MacAgrees mac H) (salt ikm : List Cslib.Crypto.Byte)
    (h : (toStdBytes salt).length < H.max ∧ H.B + (toStdBytes ikm).length < H.max) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractWith mac H.L salt ikm) =
      (Standards.Rfc5869.HKDF_Extract H (toStdBytes salt) (toStdBytes ikm) h).toList := by
  have hsizes := H.sizes
  unfold Cslib.Crypto.HKDF.hkdfExtractWith Standards.Rfc5869.HKDF_Extract
  cases salt with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, toStdBytes_nil]
    have hL : (toStdBytes (List.replicate H.L (0 : Cslib.Crypto.Byte))).length < H.max ∧
        H.B + (toStdBytes ikm).length < H.max := by
      refine ⟨?_, h.2⟩
      simp only [length_toStdBytes, List.length_replicate]
      omega
    rw [hMac (List.replicate H.L 0) ikm hL]
    congr 1
    have hL' : (List.replicate H.L (0 : Standards.Byte)).length < H.max ∧
        H.B + (toStdBytes ikm).length < H.max := by
      simpa [toStdBytes_replicate_zero] using hL
    calc
      Standards.Rfc2104.HMAC H (toStdBytes (List.replicate H.L 0)) (toStdBytes ikm) hL
          = Standards.Rfc2104.HMAC H (List.replicate H.L (0 : Standards.Byte)) (toStdBytes ikm) hL' := by
            simp [toStdBytes_replicate_zero]
      _ = Standards.Rfc2104.HMAC H [] (toStdBytes ikm) h :=
            rfc2104_HMAC_replicate_zero_eq_nil H (toStdBytes ikm) h hL'
  | cons b bs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact hMac (b :: bs) ikm h

/-- Generic RFC 5869 §2.2 `HKDF-Extract` equivalence for empty salt against `Standards.Rfc5869`'s
default (omitted) `HashLen`-zero salt. -/
theorem hkdfExtractWith_nil_eq_rfc5869_HKDF_Extract_default
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hMac : MacAgrees mac H) (ikm : List Cslib.Crypto.Byte)
    (h : (List.replicate H.L (0 : Standards.Byte)).length < H.max ∧
      H.B + (toStdBytes ikm).length < H.max) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractWith mac H.L [] ikm) =
      (Standards.Rfc5869.HKDF_Extract H (IKM := toStdBytes ikm) (h := h)).toList := by
  unfold Cslib.Crypto.HKDF.hkdfExtractWith Standards.Rfc5869.HKDF_Extract
  simp only [List.isEmpty_nil, ↓reduceIte]
  have hL : (toStdBytes (List.replicate H.L (0 : Cslib.Crypto.Byte))).length < H.max ∧
      H.B + (toStdBytes ikm).length < H.max := by
    simpa [toStdBytes_replicate_zero] using h
  rw [hMac (List.replicate H.L 0) ikm hL]
  congr 1
  simp [toStdBytes_replicate_zero]

/-- `Nat.ceilDiv` agrees with `Standards.ceilDiv` whenever `0 < n`. -/
theorem ceilDiv_eq_standards_ceilDiv (m n : Nat) [NeZero n] :
    m ⌈/⌉ n = Standards.ceilDiv m n := by
  have hpos : 0 < n := Nat.pos_of_neZero n
  unfold Standards.ceilDiv
  rw [Nat.ceilDiv_eq_add_pred_div]
  congr 1
  omega

private theorem toList_flatten_push {α : Type} {n m : Nat}
    (v : Vector (Vector α m) n) (x : Vector α m) :
    (v.push x).flatten.toList = v.flatten.toList ++ x.toList := by
  refine List.ext_getElem (by simp [Nat.add_mul]) fun i hi _ => ?_
  have hm : 0 < m := by
    cases m with
    | zero => simp at hi
    | succ _ => exact Nat.succ_pos _
  simp only [Vector.getElem_toList, Vector.getElem_flatten, List.getElem_append,
    Vector.length_toList]
  split
  · rename_i hlt
    have hdiv : i / m < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    rw [Vector.getElem_push_lt hdiv]
  · rename_i hge
    have hge' : n * m ≤ i := Nat.not_lt.mp hge
    have hi' : i < (n + 1) * m := by simpa using hi
    have hdiv : i / m = n := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi'))
      · exact (Nat.le_div_iff_mul_le hm).2 hge'
    have hmod : i % m = i - n * m := by
      have hdm := Nat.div_add_mod i m
      rw [hdiv, Nat.mul_comm] at hdm
      omega
    simp [hdiv, hmod]

/-- Exact recurrence equivalence between `Cslib.Crypto.HKDF.hkdfExpandStep` and
`Standards.Rfc5869.T` for all block counts `n ≤ 255`. -/
theorem hkdfExpandStep_eq_rfc5869_T
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hMac : MacAgrees mac H) (prk info : List Cslib.Crypto.Byte)
    (h : (toStdBytes prk).length < H.max ∧ H.B + H.L + (toStdBytes info).length + 1 < H.max)
    (n : Nat) (hn : n ≤ 255) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExpandStep mac prk info n).2 =
      (Standards.Rfc5869.T H (toStdBytes prk) (toStdBytes info) h n hn).flatten.toList ∧
    (if h0 : n = 0 then (Cslib.Crypto.HKDF.hkdfExpandStep mac prk info n).1 = []
     else toStdBytes (Cslib.Crypto.HKDF.hkdfExpandStep mac prk info n).1 =
       ((Standards.Rfc5869.T H (toStdBytes prk) (toStdBytes info) h n hn)[n - 1]'(by omega)).toList) := by
  have hprkLen : prk.length < H.max := by simpa using h.1
  have hinfoLen : H.B + H.L + info.length + 1 < H.max := by simpa using h.2
  induction n with
  | zero =>
    simp [Cslib.Crypto.HKDF.hkdfExpandStep, Standards.Rfc5869.T]
  | succ n ih =>
    obtain ⟨ihAcc, ihPrev⟩ := ih (by omega)
    have hoctet : toStdByte ⟨(n + 1) % 256, Nat.mod_lt _ (by decide)⟩ =
        BitVec.ofNatLT (n + 1) (by omega) := by
      apply BitVec.eq_of_toNat_eq
      simp [toStdByte, Nat.mod_eq_of_lt (by omega : n + 1 < 256)]
    set prev := (Cslib.Crypto.HKDF.hkdfExpandStep mac prk info n).1
    set acc := (Cslib.Crypto.HKDF.hkdfExpandStep mac prk info n).2
    set Ts := Standards.Rfc5869.T H (toStdBytes prk) (toStdBytes info) h n (by omega)
    set ctrByte : Cslib.Crypto.Byte := ⟨(n + 1) % 256, Nat.mod_lt _ (by decide)⟩
    set octet : Standards.Byte := BitVec.ofNatLT (n + 1) (by omega)
    have hNext :
        toStdBytes (mac prk (prev ++ info ++ [ctrByte])) =
          (if h0 : n = 0 then
            Standards.Rfc2104.HMAC H (toStdBytes prk) ([] ++ toStdBytes info ++ [octet])
              (by simp; omega)
           else
            Standards.Rfc2104.HMAC H (toStdBytes prk)
              ((Ts[n - 1]'(by omega)).toList ++ toStdBytes info ++ [octet])
              (by simp; omega)).toList := by
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceDIte] at ihPrev ⊢
        have hprevNil : prev = [] := ihPrev
        have hdom : (toStdBytes prk).length < H.max ∧
            H.B + (toStdBytes (prev ++ info ++ [ctrByte])).length < H.max := by
          simp [hprevNil]; omega
        rw [hMac prk (prev ++ info ++ [ctrByte]) hdom]
        congr 1
        have hinp : toStdBytes (prev ++ info ++ [ctrByte]) = [] ++ toStdBytes info ++ [octet] := by
          simp [hprevNil, hoctet, octet]
        have hcongr : ∀ {m1 m2 : Standards.Bytes} (e : m1 = m2) (hm1 : _),
            Standards.Rfc2104.HMAC H (toStdBytes prk) m1 hm1 =
              Standards.Rfc2104.HMAC H (toStdBytes prk) m2 (e ▸ hm1) := by
          intro m1 m2 e hm1; subst e; rfl
        exact hcongr hinp hdom
      · simp only [h0, ↓reduceDIte] at ihPrev ⊢
        have hprevLen : prev.length = H.L := by
          have := congrArg List.length ihPrev
          simpa using this
        have hdom : (toStdBytes prk).length < H.max ∧
            H.B + (toStdBytes (prev ++ info ++ [ctrByte])).length < H.max := by
          simp [hprevLen]; omega
        rw [hMac prk (prev ++ info ++ [ctrByte]) hdom]
        congr 1
        have hinp : toStdBytes (prev ++ info ++ [ctrByte]) =
            (Ts[n - 1]'(by omega)).toList ++ toStdBytes info ++ [octet] := by
          simp [ihPrev, hoctet, octet]
        have hcongr : ∀ {m1 m2 : Standards.Bytes} (e : m1 = m2) (hm1 : _),
            Standards.Rfc2104.HMAC H (toStdBytes prk) m1 hm1 =
              Standards.Rfc2104.HMAC H (toStdBytes prk) m2 (e ▸ hm1) := by
          intro m1 m2 e hm1; subst e; rfl
        exact hcongr hinp hdom
    constructor
    · simp only [Cslib.Crypto.HKDF.hkdfExpandStep, Standards.Rfc5869.T, toStdBytes_append]
      rw [toList_flatten_push, ihAcc, hNext]
    · simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_one_sub_one,
        Cslib.Crypto.HKDF.hkdfExpandStep, Standards.Rfc5869.T, Vector.getElem_push_eq]
      exact hNext

/-- Generic RFC 5869 §2.3 `HKDF-Expand` equivalence on the full RFC 5869 §2.3 domain
(`H.L ≤ PRK.length ∧ L ≤ 255 * H.L` and hash length bounds). -/
theorem hkdfExpandWith_eq_some_rfc5869_HKDF_Expand
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hMac : MacAgrees mac H) (prk info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : H.L ≤ (toStdBytes prk).length ∧ L ≤ 255 * H.L)
    (h : (toStdBytes prk).length < H.max ∧ H.B + H.L + (toStdBytes info).length + 1 < H.max) :
    (Cslib.Crypto.HKDF.hkdfExpandWith mac H.L prk info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF_Expand H (toStdBytes prk) (toStdBytes info) L hL h).toList := by
  have : NeZero H.L := ⟨by have := H.sizes; omega⟩
  have hvalid : Cslib.Crypto.HKDF.ValidHKDFExpandLen H.L L := hL.2
  unfold Cslib.Crypto.HKDF.hkdfExpandWith Standards.Rfc5869.HKDF_Expand
  simp only [hvalid, ↓reduceIte, Option.map_some, Option.some.injEq, toList_first_eq,
    toStdBytes_take, ceilDiv_eq_standards_ceilDiv L H.L]
  rw [(hkdfExpandStep_eq_rfc5869_T H mac hMac prk info h (Standards.ceilDiv L H.L)
    (Standards.ceilDiv_le hL.2)).1]

/-- Out-of-domain rejection for `L > 255 * H.L`: `Cslib.Crypto.HKDF.hkdfExpandWith` returns `none`
while `Standards.Rfc5869.HKDF_Expand` excludes such `L` via its `L ≤ 255 * H.L` proof obligation. -/
theorem hkdfExpandWith_eq_none_of_gt
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (prk info : List Cslib.Crypto.Byte) (L : Nat) (hgt : 255 * H.L < L) :
    Cslib.Crypto.HKDF.hkdfExpandWith mac H.L prk info L = none := by
  rw [Cslib.Crypto.HKDF.hkdfExpandWith_eq_none_iff]
  unfold Cslib.Crypto.HKDF.ValidHKDFExpandLen
  omega

/-- Generic combined RFC 5869 `HKDF` equivalence against `Standards.Rfc5869.HKDF`.
Because `HKDF-Extract` always produces a `PRK` of length `H.L`, no separate `PRK.length`
precondition is needed. -/
theorem hkdfWith_eq_some_rfc5869_HKDF
    (H : Standards.Hash)
    (mac : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hMac : MacAgrees mac H) (salt ikm info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : L ≤ 255 * H.L)
    (h : (toStdBytes salt).length < H.max ∧ H.B + (toStdBytes ikm).length < H.max ∧
      H.B + H.L + (toStdBytes info).length + 1 < H.max) :
    (Cslib.Crypto.HKDF.hkdfWith mac H.L salt ikm info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF H (toStdBytes salt) (toStdBytes ikm) (toStdBytes info)
        L hL h).toList := by
  have hsizes := H.sizes
  unfold Cslib.Crypto.HKDF.hkdfWith Standards.Rfc5869.HKDF
  have hExt := hkdfExtractWith_eq_rfc5869_HKDF_Extract H mac hMac salt ikm ⟨h.1, h.2.1⟩
  have hPrkLen : (toStdBytes (Cslib.Crypto.HKDF.hkdfExtractWith mac H.L salt ikm)).length = H.L := by
    rw [hExt, Vector.length_toList]
  have hExpL : H.L ≤ (toStdBytes (Cslib.Crypto.HKDF.hkdfExtractWith mac H.L salt ikm)).length ∧
      L ≤ 255 * H.L := ⟨by omega, hL⟩
  have hExpDom : (toStdBytes (Cslib.Crypto.HKDF.hkdfExtractWith mac H.L salt ikm)).length < H.max ∧
      H.B + H.L + (toStdBytes info).length + 1 < H.max := ⟨by omega, h.2.2⟩
  rw [hkdfExpandWith_eq_some_rfc5869_HKDF_Expand H mac hMac _ info L hExpL hExpDom]
  congr 2
  have hcongr : ∀ {p1 p2 : Standards.Bytes} (e : p1 = p2) (hp1 : _) (hd1 : _),
      Standards.Rfc5869.HKDF_Expand H p1 (toStdBytes info) L hp1 hd1 =
        Standards.Rfc5869.HKDF_Expand H p2 (toStdBytes info) L (e ▸ hp1) (e ▸ hd1) := by
    intro p1 p2 e hp1 hd1; subst e; rfl
  exact hcongr hExt hExpL hExpDom

/-! ### Concrete Unconditional SHA-256 and SHA-512 HKDF Equivalence Theorems -/

/-- Unconditional RFC 5869 `HKDF-Extract` equivalence for SHA-256 (all salts, including `[]`). -/
theorem hkdfExtractSHA256_eq_rfc5869
    (salt ikm : List Cslib.Crypto.Byte)
    (h : salt.length < 2 ^ 61 ∧ 64 + ikm.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractSHA256 salt ikm) =
      (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA256.bytes
        (toStdBytes salt) (toStdBytes ikm) (by simpa [length_toStdBytes] using h)).toList :=
  hkdfExtractWith_eq_rfc5869_HKDF_Extract Standards.Fips180.SHA256.bytes
    Cslib.Crypto.HMAC.hmacSHA256Bytes (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) salt ikm
    (by simpa [length_toStdBytes] using h)

/-- Unconditional RFC 5869 `HKDF-Extract` equivalence for SHA-256 empty salt vs omitted default
salt. -/
theorem hkdfExtractSHA256_nil_eq_rfc5869_default
    (ikm : List Cslib.Crypto.Byte) (h : 64 + ikm.length < 2 ^ 61) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractSHA256 [] ikm) =
      (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA256.bytes
        (IKM := toStdBytes ikm) (h := by simp; omega)).toList :=
  hkdfExtractWith_nil_eq_rfc5869_HKDF_Extract_default Standards.Fips180.SHA256.bytes
    Cslib.Crypto.HMAC.hmacSHA256Bytes (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) ikm
    (by simp; omega)

/-- Unconditional RFC 5869 `HKDF-Expand` equivalence for SHA-256 under RFC 5869 §2.3
preconditions. -/
theorem hkdfExpandSHA256_eq_rfc5869
    (prk info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : 32 ≤ prk.length ∧ L ≤ 255 * 32)
    (h : prk.length < 2 ^ 61 ∧ 64 + 32 + info.length + 1 < 2 ^ 61) :
    (Cslib.Crypto.HKDF.hkdfExpandSHA256 prk info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF_Expand Standards.Fips180.SHA256.bytes
        (toStdBytes prk) (toStdBytes info) L
        (by simpa [length_toStdBytes] using hL)
        (by simpa [length_toStdBytes] using h)).toList :=
  hkdfExpandWith_eq_some_rfc5869_HKDF_Expand Standards.Fips180.SHA256.bytes
    Cslib.Crypto.HMAC.hmacSHA256Bytes (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) prk info L
    (by simpa [length_toStdBytes] using hL) (by simpa [length_toStdBytes] using h)

/-- Unconditional combined RFC 5869 `HKDF` equivalence for SHA-256. -/
theorem hkdfSHA256_eq_rfc5869
    (salt ikm info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : L ≤ 255 * 32)
    (h : salt.length < 2 ^ 61 ∧ 64 + ikm.length < 2 ^ 61 ∧ 64 + 32 + info.length + 1 < 2 ^ 61) :
    (Cslib.Crypto.HKDF.hkdfSHA256 salt ikm info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF Standards.Fips180.SHA256.bytes
        (toStdBytes salt) (toStdBytes ikm) (toStdBytes info) L hL
        (by simpa [length_toStdBytes] using h)).toList :=
  hkdfWith_eq_some_rfc5869_HKDF Standards.Fips180.SHA256.bytes
    Cslib.Crypto.HMAC.hmacSHA256Bytes (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees)
    salt ikm info L hL (by simpa [length_toStdBytes] using h)

/-- Unconditional equivalence of `Cslib.Crypto.HKDF.byteKDFSHA256` with `Standards.Rfc5869` on
both `extract` and `expand`. -/
theorem byteKDFSHA256_eq_rfc5869 :
    (∀ (salt ikm : List Cslib.Crypto.Byte) (h : salt.length < 2 ^ 61 ∧ 64 + ikm.length < 2 ^ 61),
      toStdBytes (Cslib.Crypto.HKDF.byteKDFSHA256.extract salt ikm) =
        (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA256.bytes
          (toStdBytes salt) (toStdBytes ikm) (by simpa [length_toStdBytes] using h)).toList) ∧
    (∀ (prk info : List Cslib.Crypto.Byte) (L : Nat)
      (hL : 32 ≤ prk.length ∧ L ≤ 255 * 32)
      (h : prk.length < 2 ^ 61 ∧ 64 + 32 + info.length + 1 < 2 ^ 61),
      (Cslib.Crypto.HKDF.byteKDFSHA256.expand prk info L).map toStdBytes =
        some (Standards.Rfc5869.HKDF_Expand Standards.Fips180.SHA256.bytes
          (toStdBytes prk) (toStdBytes info) L
          (by simpa [length_toStdBytes] using hL)
          (by simpa [length_toStdBytes] using h)).toList) :=
  ⟨fun salt ikm h => hkdfExtractSHA256_eq_rfc5869 salt ikm h,
   fun prk info L hL h => hkdfExpandSHA256_eq_rfc5869 prk info L hL h⟩

/-- Unconditional RFC 5869 `HKDF-Extract` equivalence for SHA-512 (all salts, including `[]`). -/
theorem hkdfExtractSHA512_eq_rfc5869
    (salt ikm : List Cslib.Crypto.Byte)
    (h : salt.length < 2 ^ 125 ∧ 128 + ikm.length < 2 ^ 125) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractSHA512 salt ikm) =
      (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA512.bytes
        (toStdBytes salt) (toStdBytes ikm) (by simpa [length_toStdBytes] using h)).toList :=
  hkdfExtractWith_eq_rfc5869_HKDF_Extract Standards.Fips180.SHA512.bytes
    Cslib.Crypto.HMAC.hmacSHA512Bytes (macAgrees_hmacSHA512Bytes sha512Bytes_hashAgrees) salt ikm
    (by simpa [length_toStdBytes] using h)

/-- Unconditional RFC 5869 `HKDF-Extract` equivalence for SHA-512 empty salt vs omitted default
salt. -/
theorem hkdfExtractSHA512_nil_eq_rfc5869_default
    (ikm : List Cslib.Crypto.Byte) (h : 128 + ikm.length < 2 ^ 125) :
    toStdBytes (Cslib.Crypto.HKDF.hkdfExtractSHA512 [] ikm) =
      (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA512.bytes
        (IKM := toStdBytes ikm) (h := by simp; omega)).toList :=
  hkdfExtractWith_nil_eq_rfc5869_HKDF_Extract_default Standards.Fips180.SHA512.bytes
    Cslib.Crypto.HMAC.hmacSHA512Bytes (macAgrees_hmacSHA512Bytes sha512Bytes_hashAgrees) ikm
    (by simp; omega)

/-- Unconditional RFC 5869 `HKDF-Expand` equivalence for SHA-512 under RFC 5869 §2.3
preconditions. -/
theorem hkdfExpandSHA512_eq_rfc5869
    (prk info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : 64 ≤ prk.length ∧ L ≤ 255 * 64)
    (h : prk.length < 2 ^ 125 ∧ 128 + 64 + info.length + 1 < 2 ^ 125) :
    (Cslib.Crypto.HKDF.hkdfExpandSHA512 prk info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF_Expand Standards.Fips180.SHA512.bytes
        (toStdBytes prk) (toStdBytes info) L
        (by simpa [length_toStdBytes] using hL)
        (by simpa [length_toStdBytes] using h)).toList :=
  hkdfExpandWith_eq_some_rfc5869_HKDF_Expand Standards.Fips180.SHA512.bytes
    Cslib.Crypto.HMAC.hmacSHA512Bytes (macAgrees_hmacSHA512Bytes sha512Bytes_hashAgrees) prk info L
    (by simpa [length_toStdBytes] using hL) (by simpa [length_toStdBytes] using h)

/-- Unconditional combined RFC 5869 `HKDF` equivalence for SHA-512. -/
theorem hkdfSHA512_eq_rfc5869
    (salt ikm info : List Cslib.Crypto.Byte) (L : Nat)
    (hL : L ≤ 255 * 64)
    (h : salt.length < 2 ^ 125 ∧ 128 + ikm.length < 2 ^ 125 ∧ 128 + 64 + info.length + 1 < 2 ^ 125) :
    (Cslib.Crypto.HKDF.hkdfSHA512 salt ikm info L).map toStdBytes =
      some (Standards.Rfc5869.HKDF Standards.Fips180.SHA512.bytes
        (toStdBytes salt) (toStdBytes ikm) (toStdBytes info) L hL
        (by simpa [length_toStdBytes] using h)).toList :=
  hkdfWith_eq_some_rfc5869_HKDF Standards.Fips180.SHA512.bytes
    Cslib.Crypto.HMAC.hmacSHA512Bytes (macAgrees_hmacSHA512Bytes sha512Bytes_hashAgrees)
    salt ikm info L hL (by simpa [length_toStdBytes] using h)

/-! ## Section 6: Non-Vacuity Witnesses and Concrete Boundary Counterexamples -/

/-- A concrete toy hash (`B = 8`, `L = 4`, `max = 32`) witnessing simultaneous satisfiability of
every generic HMAC and HKDF equivalence precondition. -/
private def toyStdHash : Standards.Hash where
  B := 8
  L := 4
  max := 32
  hash := fun _ _ => Vector.replicate 4 (0 : Standards.Byte)
  sizes := by decide

private def toyCslibHash : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte :=
  fun _ => List.replicate 4 0

/-- Non-vacuity: `HashAgrees`, `MacAgrees`, and all generic RFC 2104 / FIPS 198-1 / RFC 5869
preconditions are simultaneously satisfiable on concrete short, exact-block, and long keys. -/
example :
    HashAgrees toyCslibHash toyStdHash ∧
    MacAgrees (fun k m => toyCslibHash (Cslib.Crypto.HMAC.Internal.hmacOuterInput toyCslibHash 8 k m))
      toyStdHash ∧
    (let key : List Cslib.Crypto.Byte := List.replicate 10 0xaa
     let text : List Cslib.Crypto.Byte := [0x01, 0x02, 0x03]
     (toStdBytes key).length < toyStdHash.max ∧
       toyStdHash.B + (toStdBytes text).length < toyStdHash.max ∧
       (4 ≤ 8 ∧ (bitsOfBytesOrder Standards.bitsMsb (toStdBytes key)).length < 2 ^ 8) ∧
       ((bitsOfBytesOrder Standards.bitsMsb (toStdBytes text)).length < 2 ^ 8 - 8 * 8 ∧
         8 * 4 < 2 ^ 8 - 8 * 8)) ∧
    (let prk : List Cslib.Crypto.Byte := List.replicate 4 0x07
     let info : List Cslib.Crypto.Byte := [0xf0, 0xf1]
     (toyStdHash.L ≤ (toStdBytes prk).length ∧ 10 ≤ 255 * toyStdHash.L) ∧
       ((toStdBytes prk).length < toyStdHash.max ∧
         toyStdHash.B + toyStdHash.L + (toStdBytes info).length + 1 < toyStdHash.max)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _
    simp [toyCslibHash, toyStdHash]
  · intro k m h
    exact hmacOuterInput_eq_rfc2104_HMAC toyStdHash toyCslibHash
      (fun M _ => by simp [toyCslibHash, toyStdHash]) k m h
  · refine ⟨by decide, by decide, ⟨by decide, by simp⟩, ⟨by simp, by decide⟩⟩
  · exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Non-vacuity of the concrete SHA-256 and SHA-512 domain preconditions on RFC 4231 / RFC 5869
boundary lengths (short key 20, exact block 64/128, long key 131, `L = 42`, `L = 255 * HashLen`). -/
example :
    (let k20 : List Cslib.Crypto.Byte := List.replicate 20 0x0b
     let k64 : List Cslib.Crypto.Byte := List.replicate 64 0x0b
     let k131 : List Cslib.Crypto.Byte := List.replicate 131 0xaa
     let text : List Cslib.Crypto.Byte := List.replicate 54 0x41
     let prk32 : List Cslib.Crypto.Byte := List.replicate 32 0x07
     let prk64 : List Cslib.Crypto.Byte := List.replicate 64 0x07
     let info : List Cslib.Crypto.Byte := List.replicate 10 0xf0
     (k20.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) ∧
     (k64.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) ∧
     (k131.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61) ∧
     (k131.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125) ∧
     (32 ≤ prk32.length ∧ 255 * 32 ≤ 255 * 32) ∧
     (prk32.length < 2 ^ 61 ∧ 64 + 32 + info.length + 1 < 2 ^ 61) ∧
     (64 ≤ prk64.length ∧ 255 * 64 ≤ 255 * 64) ∧
     (prk64.length < 2 ^ 125 ∧ 128 + 64 + info.length + 1 < 2 ^ 125)) := by
  simp

/-- Concrete end-to-end non-vacuity instantiations of the unconditional SHA-256 and SHA-512
RFC 2104, FIPS 198-1, and RFC 5869 equivalence theorems on RFC 4231 / RFC 5869 input sizes. -/
example :
    toStdBytes (Cslib.Crypto.HMAC.hmacSHA256 (List.replicate 20 0x0b) [0x48, 0x69]).toList =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes
        (toStdBytes (List.replicate 20 0x0b)) (toStdBytes [0x48, 0x69]) (by decide)).toList :=
  hmacSHA256_eq_rfc2104_HMAC (List.replicate 20 0x0b) [0x48, 0x69] (by decide)

example :
    Cslib.Crypto.bytesToBitsBE
        (Cslib.Crypto.HMAC.hmacSHA512 (List.replicate 131 0xaa) [0x54, 0x65]).toList =
      (Standards.Fips198.HMAC (B := 128) (L := 64) Standards.bitsMsb (@Standards.Fips180.SHA512)
        (Cslib.Crypto.bytesToBitsBE (List.replicate 131 0xaa))
        (Cslib.Crypto.bytesToBitsBE [0x54, 0x65]) (by simp) (by simp)).toList :=
  hmacSHA512_eq_fips198_HMAC (List.replicate 131 0xaa) [0x54, 0x65] (by simp)

example :
    (Cslib.Crypto.HKDF.hkdfSHA256 (List.replicate 13 0x00) (List.replicate 22 0x0b)
        (List.replicate 10 0xf0) 42).map toStdBytes =
      some (Standards.Rfc5869.HKDF Standards.Fips180.SHA256.bytes
        (toStdBytes (List.replicate 13 0x00)) (toStdBytes (List.replicate 22 0x0b))
        (toStdBytes (List.replicate 10 0xf0)) 42 (by decide) (by simp)).toList :=
  hkdfSHA256_eq_rfc5869 (List.replicate 13 0x00) (List.replicate 22 0x0b)
    (List.replicate 10 0xf0) 42 (by decide) (by simp)

example :
    (Cslib.Crypto.HKDF.hkdfSHA512 [] (List.replicate 22 0x0b) [] 42).map toStdBytes =
      some (Standards.Rfc5869.HKDF Standards.Fips180.SHA512.bytes
        (toStdBytes []) (toStdBytes (List.replicate 22 0x0b))
        (toStdBytes []) 42 (by decide) (by simp)).toList :=
  hkdfSHA512_eq_rfc5869 [] (List.replicate 22 0x0b) [] 42 (by decide) (by simp)

/-- Design-difference witness 1 (`L > 255 * HashLen`): at `L = 8161 = 255 * 32 + 1`,
`Cslib.Crypto.HKDF.hkdfExpandSHA256` explicitly returns `none`, whereas
`Standards.Rfc5869.HKDF_Expand` excludes `L = 8161` via its proof obligation `L ≤ 255 * Hash.L`. -/
theorem boundary_witness_overlong_L :
    Cslib.Crypto.HKDF.hkdfExpandSHA256 (List.replicate 32 0) [] (255 * 32 + 1) = none ∧
    ¬ (255 * 32 + 1 ≤ 255 * Standards.Fips180.SHA256.bytes.L) := by
  refine ⟨?_, by decide⟩
  unfold Cslib.Crypto.HKDF.hkdfExpandSHA256
  rw [Cslib.Crypto.HKDF.hkdfExpandWith_eq_none_iff]
  unfold Cslib.Crypto.HKDF.ValidHKDFExpandLen
  omega

/-- Design-difference witness 2 (`PRK.length < HashLen`): at `prk = []` (length `0 < 32`),
`Cslib.Crypto.HKDF.hkdfExpandSHA256` succeeds (`isSome = true`, returning a 1-byte output computed
via RFC 2104 HMAC with a zero-padded key), whereas `Standards.Rfc5869.HKDF_Expand` requires
`32 ≤ PRK.length` (`Hash.L ≤ PRK.length`) from RFC 5869 §2.3 and rejects `prk = []` statically. -/
theorem boundary_witness_short_PRK :
    (Cslib.Crypto.HKDF.hkdfExpandSHA256 [] [] 1).isSome = true ∧
    ¬ (Standards.Fips180.SHA256.bytes.L ≤ ([] : Standards.Bytes).length) := by
  refine ⟨?_, by decide⟩
  simp [Cslib.Crypto.HKDF.ValidHKDFExpandLen]

/-- Boundary witness for the public helper `hkdfExpandStep`: for `n = 256 > 255`,
`hkdfExpandStep` wraps the counter octet `(255 + 1) % 256 = 0` (`0x00`), which is unreachable
through `hkdfExpandWith` because `ValidHKDFExpandLen` rejects `L > 255 * hashLen`. -/
theorem boundary_witness_hkdfExpandStep_wrap :
    (Cslib.Crypto.HKDF.hkdfExpandStep (fun _ m => [m.getLastD 0]) [] [] 256).1 = [0] ∧
    Cslib.Crypto.HKDF.hkdfExpandWith (fun _ m => [m.getLastD 0]) 1 [] [] 256 = none := by
  refine ⟨?_, ?_⟩
  · have hstep (k : Nat) :
        (Cslib.Crypto.HKDF.hkdfExpandStep (fun _ m => [m.getLastD 0]) [] [] (k + 1)).1 =
          [⟨(k + 1) % 256, Nat.mod_lt _ (by decide)⟩] := by
      simp [Cslib.Crypto.HKDF.hkdfExpandStep]
    exact hstep 255
  · rw [Cslib.Crypto.HKDF.hkdfExpandWith_eq_none_iff]
    unfold Cslib.Crypto.HKDF.ValidHKDFExpandLen
    omega

end SpecEquiv.HmacHkdf
