import CslibFrontier.Crypto.Primitives.Hash.SHA2
import Standards.Basic.Lemmas
import Standards.Fips180
import Standards.Fips180.Lemmas

/-!
# Specification Equivalence: FIPS 180-4 (SHA-256 and SHA-512)

Formal equivalence proofs between `Cslib.Crypto.SHA2`
(`CslibFrontier/Crypto/Primitives/Hash/SHA2.lean`) and the normative FIPS 180-4
reference specification `Standards.Fips180` (`SHA256`, `SHA256.bytes`, `SHA512`,
`SHA512.bytes`, and one-block compression `SHA256.processBlock`, `SHA512.processBlock`).

Scope covered:
* Constants and initial hash values (`sha256Constants`, `sha512Constants`,
  `sha256InitialState`, `sha512InitialState`).
* Byte-aligned padding (`sha256Pad` vs `pad512`, `sha512Pad` vs `pad1024`) on the
  FIPS 180-4 length domains (`ValidSHA256Input`, `ValidSHA512Input`).
* Unconditional one-block compression (`sha256Compress` vs `SHA256.processBlock`,
  `sha512Compress` vs `SHA512.processBlock`).
* Full byte-level and bit-level digest equivalence for `sha256`/`sha256Bytes` and
  `sha512`/`sha512Bytes` against `Standards.Fips180.SHA256(.bytes)` and
  `Standards.Fips180.SHA512(.bytes)`.

Upstream reference attribution:
`Standards.Basic`, `Standards.Fips180` from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed `MIT OR CC0-1.0`).
-/

namespace SpecEquiv.Fips180SHA2

open Cslib.Crypto
open Cslib.Crypto.SHA2
open Standards
open Standards.Fips180

/-! ## Representation bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- `toStdByte` preserves the numeric byte value. -/
@[simp] theorem toNat_toStdByte (b : Cslib.Crypto.Byte) : (toStdByte b).toNat = b.val := by
  simp [toStdByte]

/-- `ofStdByte` preserves the numeric byte value. -/
@[simp] theorem val_ofStdByte (b : Standards.Byte) : (ofStdByte b).val = b.toNat := by
  simp [ofStdByte]

/-- `ofStdByte` is a left inverse to `toStdByte`. -/
@[simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) : ofStdByte (toStdByte b) = b := by
  ext; simp

/-- `toStdByte` is a left inverse to `ofStdByte`. -/
@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) : toStdByte (ofStdByte b) = b := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Convert a byte list from `Cslib.Crypto` to `Standards`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert a byte list from `Standards` to `Cslib.Crypto`. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- `toStdBytes` preserves list length. -/
@[simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

/-- `ofStdBytes` preserves list length. -/
@[simp] theorem length_ofStdBytes (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length := by
  simp [ofStdBytes]

/-- `toStdBytes` maps the empty list to the empty list. -/
@[simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl

/-- `toStdBytes` distributes over `List.cons`. -/
@[simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

/-- `toStdBytes` distributes over `List.append`. -/
@[simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := by
  simp [toStdBytes]

/-- `ofStdBytes` is a left inverse to `toStdBytes`. -/
@[simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

/-- `toStdBytes` is a left inverse to `ofStdBytes`. -/
@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

/-- Convert a `Cslib.Crypto.FixedBytes n` to a `Vector Standards.Byte n`. -/
def toStdFixedBytes {n : Nat} (bs : FixedBytes n) : Vector Standards.Byte n :=
  Vector.ofFn fun i => toStdByte (bs i)

/-- Convert a `Vector Standards.Byte n` to a `Cslib.Crypto.FixedBytes n`. -/
def ofStdFixedBytes {n : Nat} (bs : Vector Standards.Byte n) : FixedBytes n :=
  fun i => ofStdByte bs[i]

/-- Converting `FixedBytes n` to `Vector Standards.Byte n` commutes with `.toList`. -/
@[simp] theorem toList_toStdFixedBytes {n : Nat} (bs : FixedBytes n) :
    (toStdFixedBytes bs).toList = toStdBytes bs.toList := by
  simp [toStdFixedBytes, FixedBytes.toList, toStdBytes, Vector.toList_ofFn, Function.comp_def]

/-- `ofStdFixedBytes` is a left inverse to `toStdFixedBytes`. -/
@[simp] theorem ofStdFixedBytes_toStdFixedBytes {n : Nat} (bs : FixedBytes n) :
    ofStdFixedBytes (toStdFixedBytes bs) = bs := by
  funext i; simp [ofStdFixedBytes, toStdFixedBytes]

/-- `toStdFixedBytes` is a left inverse to `ofStdFixedBytes`. -/
@[simp] theorem toStdFixedBytes_ofStdFixedBytes {n : Nat} (bs : Vector Standards.Byte n) :
    toStdFixedBytes (ofStdFixedBytes bs) = bs := by
  ext i hi; simp [ofStdFixedBytes, toStdFixedBytes]

/-- `Cslib.Crypto.byteBitsBE` agrees with `Standards.bitsMsb ∘ toStdByte`. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    byteBitsBE b = (bitsMsb (toStdByte b)).toList := by
  have hrev : (byteBitsBE b).reverse = (bitsLsb (toStdByte b)).toList := by
    rw [byteBitsBE, Cslib.BitString.binaryWord_reverse_eq_lowBits b.isLt]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [Cslib.BitString.length_lowBits] at hi
    simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range, Vector.getElem_toList,
      getElem_bitsLsb]
    rw [← toNat_toStdByte, BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem]
  rw [← List.reverse_reverse (byteBitsBE b), hrev]
  simp [bitsMsb]

/-- `Cslib.Crypto.bytesToBitsBE` agrees with `Standards.bitsOfBytesMsb ∘ toStdBytes`. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (bs : List Cslib.Crypto.Byte) :
    bytesToBitsBE bs = bitsOfBytesMsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [bytesToBitsBE, bitsOfBytesMsb_cons, byteBitsBE_eq_bitsMsb, ih]

/-- Parse a 64-byte `FixedBytes 64` block into a FIPS 180-4 16-word 32-bit block. -/
def toBlock32 (blk : FixedBytes 64) : Block 32 :=
  (parse512 (bitsOfBytesMsb (toStdBytes blk.toList)))[0]'(by simp)

/-- Parse a 128-byte `FixedBytes 128` block into a FIPS 180-4 16-word 64-bit block. -/
def toBlock64 (blk : FixedBytes 128) : Block 64 :=
  (parse1024 (bitsOfBytesMsb (toStdBytes blk.toList)))[0]'(by simp)

/-! ## Domain predicate equivalence -/

/-- `ValidSHA256Input` matches `Standards.Fips180.SHA256.bytes.max` (`< 2 ^ 61` bytes). -/
theorem validSHA256Input_iff (input : List Cslib.Crypto.Byte) :
    ValidSHA256Input input ↔ (toStdBytes input).length < SHA256.bytes.max := by
  simp [ValidSHA256Input]

/-- `ValidSHA512Input` matches `Standards.Fips180.SHA512.bytes.max` (`< 2 ^ 125` bytes). -/
theorem validSHA512Input_iff (input : List Cslib.Crypto.Byte) :
    ValidSHA512Input input ↔ (toStdBytes input).length < SHA512.bytes.max := by
  simp [ValidSHA512Input]

/-! ## Constants and initial hash values -/

/-- The 64 SHA-256 round constants match FIPS 180-4 Section 4.2.2 (`SHA256.K`). -/
theorem sha256Constants_eq : sha256Constants = SHA256.K.toList := by
  decide +kernel

/-- The 80 SHA-512 round constants match FIPS 180-4 Section 4.2.3 (`SHA512.K`). -/
theorem sha512Constants_eq : sha512Constants = SHA512.K.toList := by
  decide +kernel

/-- The 8 SHA-256 initial hash words match FIPS 180-4 Section 5.3.3 (`SHA256.H0`). -/
theorem sha256InitialState_eq : sha256InitialState = SHA256.H0 := by
  decide +kernel

/-- The 8 SHA-512 initial hash words match FIPS 180-4 Section 5.3.5 (`SHA512.H0`). -/
theorem sha512InitialState_eq : sha512InitialState = SHA512.H0 := by
  decide +kernel

private theorem sha256KNat_eq : Internal.sha256KNat = SHA256.K.toList.map BitVec.toNat := by
  decide +kernel

private theorem sha512KNat_eq : Internal.sha512KNat = SHA512.K.toList.map BitVec.toNat := by
  decide +kernel

private theorem sha256InitNat_eq : Internal.sha256InitNat = SHA256.H0.toList.map BitVec.toNat := by
  decide +kernel

private theorem sha512InitNat_eq : Internal.sha512InitNat = SHA512.H0.toList.map BitVec.toNat := by
  decide +kernel

/-! ## Bitwise `Nat` ↔ `BitVec` bridge lemmas -/

private theorem nat_and_mask_eq_mod (w x : Nat) : x &&& (2 ^ w - 1) = x % 2 ^ w :=
  Nat.and_two_pow_sub_one_eq_mod x w

private theorem toNat_ROTR_eq {w : Nat} (k : Nat) (hk : k < w) (x : BitVec w) :
    (((x.toNat >>> k) ||| (x.toNat <<< (w - k))) &&& (2 ^ w - 1)) = (ROTR k x hk).toNat := by
  rw [nat_and_mask_eq_mod]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [ROTR, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hge : w - k ≤ i
    · simp only [hge, decide_true, Bool.true_and, Nat.not_lt.mpr hge, decide_false, Bool.not_false]
    · simp only [hge, decide_false, Bool.false_and, Nat.lt_of_not_ge hge, decide_true,
        Bool.not_true]
  · simp [hi, BitVec.getLsbD_of_ge _ _ (by omega : w ≤ k + i)]

private theorem toNat_Ch_eq {w : Nat} (e f g : BitVec w) :
    (e.toNat &&& f.toNat) ^^^ ((e.toNat ^^^ (2 ^ w - 1)) &&& g.toNat) = (Ch e f g).toNat := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Ch, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    BitVec.testBit_toNat, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < w
  · simp [hi]
  · have hge : w ≤ i := Nat.le_of_not_lt hi
    simp [hi, BitVec.getLsbD_of_ge _ _ hge]

private theorem toNat_Ch_32 (e f g : Word 32) :
    (e.toNat &&& f.toNat) ^^^ ((e.toNat ^^^ 0xffffffff) &&& g.toNat) = (Ch e f g).toNat :=
  toNat_Ch_eq (w := 32) e f g

private theorem toNat_Ch_64 (e f g : Word 64) :
    (e.toNat &&& f.toNat) ^^^ ((e.toNat ^^^ 0xffffffffffffffff) &&& g.toNat) = (Ch e f g).toNat :=
  toNat_Ch_eq (w := 64) e f g

private theorem toNat_Maj_eq {w : Nat} (a b c : BitVec w) :
    (a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat) =
      (Maj a b c).toNat := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp [Maj, Nat.testBit_xor, Nat.testBit_and, BitVec.testBit_toNat]

private theorem toNat_add2_eq {w : Nat} (x y : BitVec w) :
    (x.toNat + y.toNat) &&& (2 ^ w - 1) = (x + y).toNat := by
  rw [nat_and_mask_eq_mod, BitVec.toNat_add]

private theorem toNat_add2_32 (x y : Word 32) :
    (x.toNat + y.toNat) &&& 0xffffffff = (x + y).toNat :=
  toNat_add2_eq (w := 32) x y

private theorem toNat_add2_64 (x y : Word 64) :
    (x.toNat + y.toNat) &&& 0xffffffffffffffff = (x + y).toNat :=
  toNat_add2_eq (w := 64) x y

private theorem toNat_add4_eq {w : Nat} (x1 x2 x3 x4 : BitVec w) :
    (x1.toNat + x2.toNat + x3.toNat + x4.toNat) &&& (2 ^ w - 1) = (x1 + x2 + x3 + x4).toNat := by
  rw [nat_and_mask_eq_mod]
  simp only [BitVec.toNat_add, Nat.mod_add_mod]

private theorem toNat_add5_eq {w : Nat} (x1 x2 x3 x4 x5 : BitVec w) :
    (x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat) &&& (2 ^ w - 1) =
      (x1 + x2 + x3 + x4 + x5).toNat := by
  rw [nat_and_mask_eq_mod]
  simp only [BitVec.toNat_add, Nat.mod_add_mod]

private theorem toNat_add5_32 (x1 x2 x3 x4 x5 : Word 32) :
    (x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat) &&& 0xffffffff =
      (x1 + x2 + x3 + x4 + x5).toNat :=
  toNat_add5_eq (w := 32) x1 x2 x3 x4 x5

private theorem toNat_add5_64 (x1 x2 x3 x4 x5 : Word 64) :
    (x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat) &&& 0xffffffffffffffff =
      (x1 + x2 + x3 + x4 + x5).toNat :=
  toNat_add5_eq (w := 64) x1 x2 x3 x4 x5

private theorem toNat_sha256_sigma0 (x : Word 32) :
    (((x.toNat >>> 7) ||| (x.toNat <<< 25)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 18) ||| (x.toNat <<< 14)) &&& 0xffffffff) ^^^ (x.toNat >>> 3) =
      (SHA256.σ0 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 32) 7 (by decide) x
  have h2 := toNat_ROTR_eq (w := 32) 18 (by decide) x
  have h3 : x.toNat >>> 3 = (SHR 3 x).toNat := by simp [SHR, BitVec.toNat_ushiftRight]
  change (((x.toNat >>> 7) ||| (x.toNat <<< (32 - 7))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 18) ||| (x.toNat <<< (32 - 18))) &&& (2 ^ 32 - 1)) ^^^ (x.toNat >>> 3) = _
  rw [h1, h2, h3]
  simp [SHA256.σ0, BitVec.toNat_xor]

private theorem toNat_sha256_sigma1 (x : Word 32) :
    (((x.toNat >>> 17) ||| (x.toNat <<< 15)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 19) ||| (x.toNat <<< 13)) &&& 0xffffffff) ^^^ (x.toNat >>> 10) =
      (SHA256.σ1 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 32) 17 (by decide) x
  have h2 := toNat_ROTR_eq (w := 32) 19 (by decide) x
  have h3 : x.toNat >>> 10 = (SHR 10 x).toNat := by simp [SHR, BitVec.toNat_ushiftRight]
  change (((x.toNat >>> 17) ||| (x.toNat <<< (32 - 17))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 19) ||| (x.toNat <<< (32 - 19))) &&& (2 ^ 32 - 1)) ^^^ (x.toNat >>> 10) = _
  rw [h1, h2, h3]
  simp [SHA256.σ1, BitVec.toNat_xor]

private theorem toNat_sha256_Sigma0 (x : Word 32) :
    (((x.toNat >>> 2) ||| (x.toNat <<< 30)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 13) ||| (x.toNat <<< 19)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 22) ||| (x.toNat <<< 10)) &&& 0xffffffff) =
      (SHA256.Sigma0 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 32) 2 (by decide) x
  have h2 := toNat_ROTR_eq (w := 32) 13 (by decide) x
  have h3 := toNat_ROTR_eq (w := 32) 22 (by decide) x
  change (((x.toNat >>> 2) ||| (x.toNat <<< (32 - 2))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 13) ||| (x.toNat <<< (32 - 13))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 22) ||| (x.toNat <<< (32 - 22))) &&& (2 ^ 32 - 1)) = _
  rw [h1, h2, h3]
  simp [SHA256.Sigma0, BitVec.toNat_xor]

private theorem toNat_sha256_Sigma1 (x : Word 32) :
    (((x.toNat >>> 6) ||| (x.toNat <<< 26)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 11) ||| (x.toNat <<< 21)) &&& 0xffffffff) ^^^
      (((x.toNat >>> 25) ||| (x.toNat <<< 7)) &&& 0xffffffff) =
      (SHA256.Sigma1 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 32) 6 (by decide) x
  have h2 := toNat_ROTR_eq (w := 32) 11 (by decide) x
  have h3 := toNat_ROTR_eq (w := 32) 25 (by decide) x
  change (((x.toNat >>> 6) ||| (x.toNat <<< (32 - 6))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 11) ||| (x.toNat <<< (32 - 11))) &&& (2 ^ 32 - 1)) ^^^
    (((x.toNat >>> 25) ||| (x.toNat <<< (32 - 25))) &&& (2 ^ 32 - 1)) = _
  rw [h1, h2, h3]
  simp [SHA256.Sigma1, BitVec.toNat_xor]

private theorem toNat_sha512_sigma0 (x : Word 64) :
    (((x.toNat >>> 1) ||| (x.toNat <<< 63)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 8) ||| (x.toNat <<< 56)) &&& 0xffffffffffffffff) ^^^ (x.toNat >>> 7) =
      (SHA512.σ0 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 64) 1 (by decide) x
  have h2 := toNat_ROTR_eq (w := 64) 8 (by decide) x
  have h3 : x.toNat >>> 7 = (SHR 7 x).toNat := by simp [SHR, BitVec.toNat_ushiftRight]
  change (((x.toNat >>> 1) ||| (x.toNat <<< (64 - 1))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 8) ||| (x.toNat <<< (64 - 8))) &&& (2 ^ 64 - 1)) ^^^ (x.toNat >>> 7) = _
  rw [h1, h2, h3]
  simp [SHA512.σ0, BitVec.toNat_xor]

private theorem toNat_sha512_sigma1 (x : Word 64) :
    (((x.toNat >>> 19) ||| (x.toNat <<< 45)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 61) ||| (x.toNat <<< 3)) &&& 0xffffffffffffffff) ^^^ (x.toNat >>> 6) =
      (SHA512.σ1 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 64) 19 (by decide) x
  have h2 := toNat_ROTR_eq (w := 64) 61 (by decide) x
  have h3 : x.toNat >>> 6 = (SHR 6 x).toNat := by simp [SHR, BitVec.toNat_ushiftRight]
  change (((x.toNat >>> 19) ||| (x.toNat <<< (64 - 19))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 61) ||| (x.toNat <<< (64 - 61))) &&& (2 ^ 64 - 1)) ^^^ (x.toNat >>> 6) = _
  rw [h1, h2, h3]
  simp [SHA512.σ1, BitVec.toNat_xor]

private theorem toNat_sha512_Sigma0 (x : Word 64) :
    (((x.toNat >>> 28) ||| (x.toNat <<< 36)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 34) ||| (x.toNat <<< 30)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 39) ||| (x.toNat <<< 25)) &&& 0xffffffffffffffff) =
      (SHA512.Sigma0 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 64) 28 (by decide) x
  have h2 := toNat_ROTR_eq (w := 64) 34 (by decide) x
  have h3 := toNat_ROTR_eq (w := 64) 39 (by decide) x
  change (((x.toNat >>> 28) ||| (x.toNat <<< (64 - 28))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 34) ||| (x.toNat <<< (64 - 34))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 39) ||| (x.toNat <<< (64 - 39))) &&& (2 ^ 64 - 1)) = _
  rw [h1, h2, h3]
  simp [SHA512.Sigma0, BitVec.toNat_xor]

private theorem toNat_sha512_Sigma1 (x : Word 64) :
    (((x.toNat >>> 14) ||| (x.toNat <<< 50)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 18) ||| (x.toNat <<< 46)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 41) ||| (x.toNat <<< 23)) &&& 0xffffffffffffffff) =
      (SHA512.Sigma1 x).toNat := by
  have h1 := toNat_ROTR_eq (w := 64) 14 (by decide) x
  have h2 := toNat_ROTR_eq (w := 64) 18 (by decide) x
  have h3 := toNat_ROTR_eq (w := 64) 41 (by decide) x
  change (((x.toNat >>> 14) ||| (x.toNat <<< (64 - 14))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 18) ||| (x.toNat <<< (64 - 18))) &&& (2 ^ 64 - 1)) ^^^
    (((x.toNat >>> 41) ||| (x.toNat <<< (64 - 41))) &&& (2 ^ 64 - 1)) = _
  rw [h1, h2, h3]
  simp [SHA512.Sigma1, BitVec.toNat_xor]

/-! ## Message schedule equivalence -/

private theorem list_decomp_16 {α : Type} (l : List α) (h : 16 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
          a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest := by
  rcases l with _ | ⟨a0, l⟩; · simp at h
  rcases l with _ | ⟨a1, l⟩; · simp at h
  rcases l with _ | ⟨a2, l⟩; · simp at h
  rcases l with _ | ⟨a3, l⟩; · simp at h
  rcases l with _ | ⟨a4, l⟩; · simp at h
  rcases l with _ | ⟨a5, l⟩; · simp at h
  rcases l with _ | ⟨a6, l⟩; · simp at h
  rcases l with _ | ⟨a7, l⟩; · simp at h
  rcases l with _ | ⟨a8, l⟩; · simp at h
  rcases l with _ | ⟨a9, l⟩; · simp at h
  rcases l with _ | ⟨a10, l⟩; · simp at h
  rcases l with _ | ⟨a11, l⟩; · simp at h
  rcases l with _ | ⟨a12, l⟩; · simp at h
  rcases l with _ | ⟨a13, l⟩; · simp at h
  rcases l with _ | ⟨a14, l⟩; · simp at h
  rcases l with _ | ⟨a15, rest⟩; · simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rest, rfl⟩

private theorem sha256_schedule_16 (M : Block 32) : SHA256.schedule M 16 = M := by
  ext i hi
  rw [SHA256.getElem_schedule M hi]
  simp [show i ≤ 15 by omega]

private theorem sha512_schedule_16 (M : Block 64) : SHA512.schedule M 16 = M := by
  ext i hi
  rw [SHA512.getElem_schedule M hi]
  simp [show i ≤ 15 by omega]

private theorem sha256ScheduleRev_eq_aux (M : Block 32) (n t : Nat) (ht : 16 ≤ t) :
    Internal.sha256ScheduleRev n ((SHA256.schedule M t).toList.map BitVec.toNat).reverse =
      (SHA256.schedule M (t + n)).toList.map BitVec.toNat := by
  induction n generalizing t with
  | zero => simp [Internal.sha256ScheduleRev]
  | succ n ih =>
    set rev := ((SHA256.schedule M t).toList.map BitVec.toNat).reverse with hrev_def
    have hlen : rev.length = t := by simp [hrev_def]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, rest, hcons⟩ :=
      list_decomp_16 rev (by omega)
    have hget (k : Nat) (hk : k < t) :
        rev[k]'(by omega) = ((SHA256.schedule M t)[t - 1 - k]'(by omega)).toNat := by
      simp [hrev_def, List.getElem_reverse]
    have hw2 : w2 = ((SHA256.schedule M t)[t - 2]'(by omega)).toNat := by
      have := hget 1 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw7 : w7 = ((SHA256.schedule M t)[t - 7]'(by omega)).toNat := by
      have := hget 6 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw15 : w15 = ((SHA256.schedule M t)[t - 15]'(by omega)).toNat := by
      have := hget 14 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw16 : w16 = ((SHA256.schedule M t)[t - 16]'(by omega)).toNat := by
      have := hget 15 (by omega); simpa [hcons, Nat.sub_sub] using this
    rw [hcons, Internal.sha256ScheduleRev]
    dsimp only
    have hw_eq :
        ((((w2 >>> 17 ||| w2 <<< 15) &&& 0xffffffff ^^^
            (w2 >>> 19 ||| w2 <<< 13) &&& 0xffffffff ^^^ w2 >>> 10) +
          w7 +
          ((w15 >>> 7 ||| w15 <<< 25) &&& 0xffffffff ^^^
            (w15 >>> 18 ||| w15 <<< 14) &&& 0xffffffff ^^^ w15 >>> 3) +
          w16) &&& 0xffffffff) =
        (SHA256.σ1 (SHA256.schedule M t)[t - 2] + (SHA256.schedule M t)[t - 7] +
          SHA256.σ0 (SHA256.schedule M t)[t - 15] + (SHA256.schedule M t)[t - 16]).toNat := by
      rw [hw2, hw7, hw15, hw16, toNat_sha256_sigma0, toNat_sha256_sigma1]
      exact toNat_add4_eq (w := 32) ..
    rw [hw_eq, ← hcons]
    have hstep :
        (SHA256.σ1 (SHA256.schedule M t)[t - 2] + (SHA256.schedule M t)[t - 7] +
          SHA256.σ0 (SHA256.schedule M t)[t - 15] + (SHA256.schedule M t)[t - 16]).toNat :: rev =
        ((SHA256.schedule M (t + 1)).toList.map BitVec.toNat).reverse := by
      rw [hrev_def, SHA256.schedule]
      simp [show ¬ t ≤ 15 by omega, Vector.toList_push]
    rw [hstep, ih (t + 1) (by omega), show t + 1 + n = t + (n + 1) by omega]

private theorem sha256ScheduleRev_eq (M : Block 32) :
    Internal.sha256ScheduleRev 48 (M.toList.map BitVec.toNat).reverse =
      (SHA256.schedule M 64).toList.map BitVec.toNat := by
  simpa [sha256_schedule_16] using sha256ScheduleRev_eq_aux M 48 16 (by omega)

private theorem sha512ScheduleRev_eq_aux (M : Block 64) (n t : Nat) (ht : 16 ≤ t) :
    Internal.sha512ScheduleRev n ((SHA512.schedule M t).toList.map BitVec.toNat).reverse =
      (SHA512.schedule M (t + n)).toList.map BitVec.toNat := by
  induction n generalizing t with
  | zero => simp [Internal.sha512ScheduleRev]
  | succ n ih =>
    set rev := ((SHA512.schedule M t).toList.map BitVec.toNat).reverse with hrev_def
    have hlen : rev.length = t := by simp [hrev_def]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, rest, hcons⟩ :=
      list_decomp_16 rev (by omega)
    have hget (k : Nat) (hk : k < t) :
        rev[k]'(by omega) = ((SHA512.schedule M t)[t - 1 - k]'(by omega)).toNat := by
      simp [hrev_def, List.getElem_reverse]
    have hw2 : w2 = ((SHA512.schedule M t)[t - 2]'(by omega)).toNat := by
      have := hget 1 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw7 : w7 = ((SHA512.schedule M t)[t - 7]'(by omega)).toNat := by
      have := hget 6 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw15 : w15 = ((SHA512.schedule M t)[t - 15]'(by omega)).toNat := by
      have := hget 14 (by omega); simpa [hcons, Nat.sub_sub] using this
    have hw16 : w16 = ((SHA512.schedule M t)[t - 16]'(by omega)).toNat := by
      have := hget 15 (by omega); simpa [hcons, Nat.sub_sub] using this
    rw [hcons, Internal.sha512ScheduleRev]
    dsimp only
    have hw_eq :
        ((((w2 >>> 19 ||| w2 <<< 45) &&& 0xffffffffffffffff ^^^
            (w2 >>> 61 ||| w2 <<< 3) &&& 0xffffffffffffffff ^^^ w2 >>> 6) +
          w7 +
          ((w15 >>> 1 ||| w15 <<< 63) &&& 0xffffffffffffffff ^^^
            (w15 >>> 8 ||| w15 <<< 56) &&& 0xffffffffffffffff ^^^ w15 >>> 7) +
          w16) &&& 0xffffffffffffffff) =
        (SHA512.σ1 (SHA512.schedule M t)[t - 2] + (SHA512.schedule M t)[t - 7] +
          SHA512.σ0 (SHA512.schedule M t)[t - 15] + (SHA512.schedule M t)[t - 16]).toNat := by
      rw [hw2, hw7, hw15, hw16, toNat_sha512_sigma0, toNat_sha512_sigma1]
      exact toNat_add4_eq (w := 64) ..
    rw [hw_eq, ← hcons]
    have hstep :
        (SHA512.σ1 (SHA512.schedule M t)[t - 2] + (SHA512.schedule M t)[t - 7] +
          SHA512.σ0 (SHA512.schedule M t)[t - 15] + (SHA512.schedule M t)[t - 16]).toNat :: rev =
        ((SHA512.schedule M (t + 1)).toList.map BitVec.toNat).reverse := by
      rw [hrev_def, SHA512.schedule]
      simp [show ¬ t ≤ 15 by omega, Vector.toList_push]
    rw [hstep, ih (t + 1) (by omega), show t + 1 + n = t + (n + 1) by omega]

private theorem sha512ScheduleRev_eq (M : Block 64) :
    Internal.sha512ScheduleRev 64 (M.toList.map BitVec.toNat).reverse =
      (SHA512.schedule M 80).toList.map BitVec.toNat := by
  simpa [sha512_schedule_16] using sha512ScheduleRev_eq_aux M 64 16 (by omega)

/-! ## Compression rounds and one-block compression equivalence -/

private theorem foldl_finRange_zip {α β γ : Type} {n : Nat}
    (f : γ → α → β → γ) (s0 : γ) (xs : Vector α n) (ys : Vector β n) :
    (List.finRange n).foldl (fun s i => f s xs[i] ys[i]) s0 =
      (xs.toList.zip ys.toList).foldl (fun s p => f s p.1 p.2) s0 := by
  have hmap : ((List.finRange n).map fun i : Fin n => (xs[i], ys[i])) =
      xs.toList.zip ys.toList := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp at hi
    simp
  rw [← hmap, List.foldl_map]

private theorem sha256Rounds_eq (a b c d e f g h : Word 32)
    (ks ws : List (Word 32)) (hlen : ks.length = ws.length) :
    Internal.sha256Rounds a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      (ks.map BitVec.toNat) (ws.map BitVec.toNat) =
      let s := (ks.zip ws).foldl (fun s p => SHA256.round p.1 p.2 s) (a, b, c, d, e, f, g, h)
      [s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat,
       s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat] := by
  induction ks generalizing a b c d e f g h ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, Internal.sha256Rounds, List.zip_cons_cons, List.foldl_cons,
        SHA256.round]
      rw [toNat_sha256_Sigma1, toNat_Ch_32, toNat_add5_32, toNat_sha256_Sigma0,
        toNat_Maj_eq (w := 32), toNat_add2_32, toNat_add2_32, toNat_add2_32]
      exact ih _ _ _ _ _ _ _ _ ws hlen

private theorem sha512Rounds_eq (a b c d e f g h : Word 64)
    (ks ws : List (Word 64)) (hlen : ks.length = ws.length) :
    Internal.sha512Rounds a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      (ks.map BitVec.toNat) (ws.map BitVec.toNat) =
      let s := (ks.zip ws).foldl (fun s p => SHA512.round p.1 p.2 s) (a, b, c, d, e, f, g, h)
      [s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat,
       s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat] := by
  induction ks generalizing a b c d e f g h ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, Internal.sha512Rounds, List.zip_cons_cons, List.foldl_cons,
        SHA512.round]
      rw [toNat_sha512_Sigma1, toNat_Ch_64, toNat_add5_64, toNat_sha512_Sigma0,
        toNat_Maj_eq (w := 64), toNat_add2_64, toNat_add2_64, toNat_add2_64]
      exact ih _ _ _ _ _ _ _ _ ws hlen

private theorem vector8_toList {α : Type} (v : Vector α 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem sha256CompressNat_eq (H : Vector (Word 32) 8) (M : Block 32) :
    Internal.sha256CompressNat (H.toList.map BitVec.toNat) (M.toList.map BitVec.toNat).reverse =
      (SHA256.processBlock H M).toList.map BitVec.toNat := by
  rw [vector8_toList H]
  simp only [List.map_cons, List.map_nil, Internal.sha256CompressNat]
  rw [sha256ScheduleRev_eq, sha256KNat_eq,
    sha256Rounds_eq H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]
      SHA256.K.toList (SHA256.schedule M 64).toList (by simp)]
  dsimp only
  rw [SHA256.processBlock_eq]
  have hfold : (SHA256.K.toList.zip (SHA256.schedule M 64).toList).foldl
      (fun s p => SHA256.round p.1 p.2 s)
      (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) =
      (List.finRange 64).foldl (fun s t => SHA256.round SHA256.K[t] (SHA256.schedule M 64)[t] s)
        (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) :=
    (foldl_finRange_zip (fun s k w => SHA256.round k w s) _ SHA256.K (SHA256.schedule M 64)).symm
  rw [hfold]
  generalize (List.finRange 64).foldl
    (fun s t => SHA256.round SHA256.K[t] (SHA256.schedule M 64)[t] s)
    (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) = s
  simp only [toNat_add2_32, BitVec.add_comm]
  rfl

private theorem sha512CompressNat_eq (H : Vector (Word 64) 8) (M : Block 64) :
    Internal.sha512CompressNat (H.toList.map BitVec.toNat) (M.toList.map BitVec.toNat).reverse =
      (SHA512.processBlock H M).toList.map BitVec.toNat := by
  rw [vector8_toList H]
  simp only [List.map_cons, List.map_nil, Internal.sha512CompressNat]
  rw [sha512ScheduleRev_eq, sha512KNat_eq,
    sha512Rounds_eq H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]
      SHA512.K.toList (SHA512.schedule M 80).toList (by simp)]
  dsimp only
  rw [SHA512.processBlock_eq]
  have hfold : (SHA512.K.toList.zip (SHA512.schedule M 80).toList).foldl
      (fun s p => SHA512.round p.1 p.2 s)
      (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) =
      (List.finRange 80).foldl (fun s t => SHA512.round SHA512.K[t] (SHA512.schedule M 80)[t] s)
        (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) :=
    (foldl_finRange_zip (fun s k w => SHA512.round k w s) _ SHA512.K (SHA512.schedule M 80)).symm
  rw [hfold]
  generalize (List.finRange 80).foldl
    (fun s t => SHA512.round SHA512.K[t] (SHA512.schedule M 80)[t] s)
    (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) = s
  simp only [toNat_add2_64, BitVec.add_comm]
  rfl

/-! ## Word parsing and block loop equivalence -/

private theorem pack_step (x : Nat) (b : Cslib.Crypto.Byte) (k : Nat) :
    (x <<< (k + 8)) ||| (b.val <<< k) = (x * 256 + b.val) <<< k := by
  have hlt : (x <<< 8) ||| b.val = x * 256 + b.val := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
  rw [Nat.add_comm k 8, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, hlt]

private theorem pack_last (x : Nat) (b : Cslib.Crypto.Byte) :
    (x <<< 8) ||| b.val = x * 256 + b.val := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem pack4_eq_natOfBytesBE (b0 b1 b2 b3 : Cslib.Crypto.Byte) :
    ((b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val) =
      natOfBytesBE [toStdByte b0, toStdByte b1, toStdByte b2, toStdByte b3] := by
  rw [pack_step b0.val b1 16, pack_step _ b2 8, pack_last _ b3]
  simp only [natOfBytesBE, natOfBytesLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, toNat_toStdByte]
  omega

private theorem pack8_eq_natOfBytesBE (b0 b1 b2 b3 b4 b5 b6 b7 : Cslib.Crypto.Byte) :
    ((b0.val <<< 56) ||| (b1.val <<< 48) ||| (b2.val <<< 40) ||| (b3.val <<< 32) |||
      (b4.val <<< 24) ||| (b5.val <<< 16) ||| (b6.val <<< 8) ||| b7.val) =
      natOfBytesBE [toStdByte b0, toStdByte b1, toStdByte b2, toStdByte b3,
        toStdByte b4, toStdByte b5, toStdByte b6, toStdByte b7] := by
  rw [pack_step b0.val b1 48, pack_step _ b2 40, pack_step _ b3 32, pack_step _ b4 24,
    pack_step _ b5 16, pack_step _ b6 8, pack_last _ b7]
  simp only [natOfBytesBE, natOfBytesLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, toNat_toStdByte]
  omega

private theorem pack4_lt_2_32 (b0 b1 b2 b3 : Cslib.Crypto.Byte) :
    ((b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val) < 2 ^ 32 := by
  rw [pack4_eq_natOfBytesBE]
  simp only [natOfBytesBE, natOfBytesLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, toNat_toStdByte]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  omega

private theorem pack8_lt_2_64 (b0 b1 b2 b3 b4 b5 b6 b7 : Cslib.Crypto.Byte) :
    ((b0.val <<< 56) ||| (b1.val <<< 48) ||| (b2.val <<< 40) ||| (b3.val <<< 32) |||
      (b4.val <<< 24) ||| (b5.val <<< 16) ||| (b6.val <<< 8) ||| b7.val) < 2 ^ 64 := by
  rw [pack8_eq_natOfBytesBE]
  simp only [natOfBytesBE, natOfBytesLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, toNat_toStdByte]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  omega

private theorem toBlock32_getElem (blk : FixedBytes 64) (j : Nat) (hj : j < 16) :
    ((toBlock32 blk)[j]'hj).toNat =
      (((blk ⟨4 * j, by omega⟩).val <<< 24) |||
       ((blk ⟨4 * j + 1, by omega⟩).val <<< 16) |||
       ((blk ⟨4 * j + 2, by omega⟩).val <<< 8) |||
       (blk ⟨4 * j + 3, by omega⟩).val) := by
  unfold toBlock32
  rw [getElem_parse512 (bitsOfBytesMsb (toStdBytes blk.toList)) 0 j (by simp) hj]
  simp only [Nat.mul_zero, Nat.zero_add]
  have hslice : ((bitsOfBytesMsb (toStdBytes blk.toList)).drop (32 * j)).take 32 =
      bitsOfBytesMsb [toStdByte (blk ⟨4 * j, by omega⟩), toStdByte (blk ⟨4 * j + 1, by omega⟩),
        toStdByte (blk ⟨4 * j + 2, by omega⟩), toStdByte (blk ⟨4 * j + 3, by omega⟩)] := by
    rw [show 32 * j = 8 * (4 * j) by omega, ← bitsOfBytesMsb_drop,
      show (32 : Nat) = 8 * 4 by decide, ← bitsOfBytesMsb_take]
    congr 1
    refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
    simp at hk
    simp only [List.getElem_take, List.getElem_drop, toStdBytes, List.getElem_map,
      FixedBytes.toList, List.getElem_ofFn]
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  rw [hslice, natOfBitsMsb_bitsOfBytesMsb, ← pack4_eq_natOfBytesBE, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (pack4_lt_2_32 ..)]

private theorem toBlock64_getElem (blk : FixedBytes 128) (j : Nat) (hj : j < 16) :
    ((toBlock64 blk)[j]'hj).toNat =
      (((blk ⟨8 * j, by omega⟩).val <<< 56) |||
       ((blk ⟨8 * j + 1, by omega⟩).val <<< 48) |||
       ((blk ⟨8 * j + 2, by omega⟩).val <<< 40) |||
       ((blk ⟨8 * j + 3, by omega⟩).val <<< 32) |||
       ((blk ⟨8 * j + 4, by omega⟩).val <<< 24) |||
       ((blk ⟨8 * j + 5, by omega⟩).val <<< 16) |||
       ((blk ⟨8 * j + 6, by omega⟩).val <<< 8) |||
       (blk ⟨8 * j + 7, by omega⟩).val) := by
  unfold toBlock64
  rw [getElem_parse1024 (bitsOfBytesMsb (toStdBytes blk.toList)) 0 j (by simp) hj]
  simp only [Nat.mul_zero, Nat.zero_add]
  have hslice : ((bitsOfBytesMsb (toStdBytes blk.toList)).drop (64 * j)).take 64 =
      bitsOfBytesMsb [toStdByte (blk ⟨8 * j, by omega⟩), toStdByte (blk ⟨8 * j + 1, by omega⟩),
        toStdByte (blk ⟨8 * j + 2, by omega⟩), toStdByte (blk ⟨8 * j + 3, by omega⟩),
        toStdByte (blk ⟨8 * j + 4, by omega⟩), toStdByte (blk ⟨8 * j + 5, by omega⟩),
        toStdByte (blk ⟨8 * j + 6, by omega⟩), toStdByte (blk ⟨8 * j + 7, by omega⟩)] := by
    rw [show 64 * j = 8 * (8 * j) by omega, ← bitsOfBytesMsb_drop,
      show (64 : Nat) = 8 * 8 by decide, ← bitsOfBytesMsb_take]
    congr 1
    refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
    simp at hk
    simp only [List.getElem_take, List.getElem_drop, toStdBytes, List.getElem_map,
      FixedBytes.toList, List.getElem_ofFn]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  rw [hslice, natOfBitsMsb_bitsOfBytesMsb, ← pack8_eq_natOfBytesBE, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (pack8_lt_2_64 ..)]

/-! ## Unconditional one-block compression equivalence -/

/-- `Cslib.Crypto.SHA2.sha256Compress` is unconditionally equivalent to
`Standards.Fips180.SHA256.processBlock` (FIPS 180-4 Section 6.2.2). -/
theorem sha256Compress_equiv (state : SHA256State) (blk : FixedBytes 64) :
    sha256Compress state blk = SHA256.processBlock state (toBlock32 blk) := by
  unfold sha256Compress
  dsimp only
  have hst : ([state.get 0, state.get 1, state.get 2, state.get 3,
      state.get 4, state.get 5, state.get 6, state.get 7].map BitVec.toNat) =
      state.toList.map BitVec.toNat := by
    rw [vector8_toList state]; rfl
  have hw : (List.ofFn fun i : Fin 16 =>
      ((blk ⟨4 * i, by omega⟩).val <<< 24) |||
      ((blk ⟨4 * i + 1, by omega⟩).val <<< 16) |||
      ((blk ⟨4 * i + 2, by omega⟩).val <<< 8) |||
      (blk ⟨4 * i + 3, by omega⟩).val) =
      (toBlock32 blk).toList.map BitVec.toNat := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
      toBlock32_getElem blk i hi]
  rw [hst, hw, sha256CompressNat_eq]
  ext i hi
  simp [List.getD_eq_getElem?_getD]

/-- `Cslib.Crypto.SHA2.sha512Compress` is unconditionally equivalent to
`Standards.Fips180.SHA512.processBlock` (FIPS 180-4 Section 6.4.2). -/
theorem sha512Compress_equiv (state : SHA512State) (blk : FixedBytes 128) :
    sha512Compress state blk = SHA512.processBlock state (toBlock64 blk) := by
  unfold sha512Compress
  dsimp only
  have hst : ([state.get 0, state.get 1, state.get 2, state.get 3,
      state.get 4, state.get 5, state.get 6, state.get 7].map BitVec.toNat) =
      state.toList.map BitVec.toNat := by
    rw [vector8_toList state]; rfl
  have hw : (List.ofFn fun i : Fin 16 =>
      ((blk ⟨8 * i, by omega⟩).val <<< 56) |||
      ((blk ⟨8 * i + 1, by omega⟩).val <<< 48) |||
      ((blk ⟨8 * i + 2, by omega⟩).val <<< 40) |||
      ((blk ⟨8 * i + 3, by omega⟩).val <<< 32) |||
      ((blk ⟨8 * i + 4, by omega⟩).val <<< 24) |||
      ((blk ⟨8 * i + 5, by omega⟩).val <<< 16) |||
      ((blk ⟨8 * i + 6, by omega⟩).val <<< 8) |||
      (blk ⟨8 * i + 7, by omega⟩).val) =
      (toBlock64 blk).toList.map BitVec.toNat := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
      toBlock64_getElem blk i hi]
  rw [hst, hw, sha512CompressNat_eq]
  ext i hi
  simp [List.getD_eq_getElem?_getD]

/-! ## Multi-block parsing and loop equivalence -/

private theorem takeWords32Rev_eq (k : Nat) (bs : List Cslib.Crypto.Byte) (acc : List Nat)
    (hlen : 4 * k ≤ bs.length) :
    Internal.takeWords32Rev k bs acc =
      (((List.ofFn fun i : Fin k =>
          natOfBytesBE (toStdBytes ((bs.drop (4 * i.val)).take 4))).reverse ++ acc),
       bs.drop (4 * k)) := by
  induction k generalizing bs acc with
  | zero => simp [Internal.takeWords32Rev]
  | succ k ih =>
    rcases bs with _ | ⟨b0, bs⟩; · simp at hlen
    rcases bs with _ | ⟨b1, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b2, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b3, rest⟩; · simp at hlen; omega
    simp only [Internal.takeWords32Rev]
    rw [ih rest _ (by simp at hlen; omega)]
    refine Prod.ext ?_ ?_
    · rw [List.ofFn_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      refine congrArg₂ (· ++ ·) (congrArg List.reverse ?_) ?_
      · refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_ofFn, Fin.val_succ]
        rw [show 4 * (i + 1) = 4 + 4 * i by omega, ← List.drop_drop]
        rfl
      · simp [pack4_eq_natOfBytesBE]
    · rw [show 4 * (k + 1) = 4 + 4 * k by omega, ← List.drop_drop]
      rfl

private theorem takeWords64Rev_eq (k : Nat) (bs : List Cslib.Crypto.Byte) (acc : List Nat)
    (hlen : 8 * k ≤ bs.length) :
    Internal.takeWords64Rev k bs acc =
      (((List.ofFn fun i : Fin k =>
          natOfBytesBE (toStdBytes ((bs.drop (8 * i.val)).take 8))).reverse ++ acc),
       bs.drop (8 * k)) := by
  induction k generalizing bs acc with
  | zero => simp [Internal.takeWords64Rev]
  | succ k ih =>
    rcases bs with _ | ⟨b0, bs⟩; · simp at hlen
    rcases bs with _ | ⟨b1, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b2, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b3, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b4, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b5, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b6, bs⟩; · simp at hlen; omega
    rcases bs with _ | ⟨b7, rest⟩; · simp at hlen; omega
    simp only [Internal.takeWords64Rev]
    rw [ih rest _ (by simp at hlen; omega)]
    refine Prod.ext ?_ ?_
    · rw [List.ofFn_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      refine congrArg₂ (· ++ ·) (congrArg List.reverse ?_) ?_
      · refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_ofFn, Fin.val_succ]
        rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← List.drop_drop]
        rfl
      · simp [pack8_eq_natOfBytesBE]
    · rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← List.drop_drop]
      rfl

private theorem takeWords32Rev_16_eq (bs : List Cslib.Crypto.Byte) (hlen : 64 ≤ bs.length) :
    Internal.takeWords32Rev 16 bs [] =
      ((((parse512 (bitsOfBytesMsb (toStdBytes (bs.take 64))))[0]'(by simp [hlen])).toList.map
          BitVec.toNat).reverse,
       bs.drop 64) := by
  rw [takeWords32Rev_eq 16 bs [] (by omega), List.append_nil]
  refine Prod.ext (congrArg List.reverse ?_) rfl
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
  rw [getElem_parse512 (bitsOfBytesMsb (toStdBytes (bs.take 64))) 0 j (by simp [hlen]) hj]
  simp only [Nat.mul_zero, Nat.zero_add]
  have hslice : ((bitsOfBytesMsb (toStdBytes (bs.take 64))).drop (32 * j)).take 32 =
      bitsOfBytesMsb (toStdBytes ((bs.drop (4 * j)).take 4)) := by
    rw [show 32 * j = 8 * (4 * j) by omega, ← bitsOfBytesMsb_drop,
      show (32 : Nat) = 8 * 4 by decide, ← bitsOfBytesMsb_take]
    congr 1
    simp only [toStdBytes, ← List.map_drop, ← List.map_take]
    congr 1
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hslice, natOfBitsMsb_bitsOfBytesMsb, BitVec.toNat_ofNat]
  have hlt : natOfBytesBE (toStdBytes ((bs.drop (4 * j)).take 4)) < 2 ^ 32 := by
    have h4 : ((bs.drop (4 * j)).take 4).length = 4 := by simp; omega
    rcases htake : (bs.drop (4 * j)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    all_goals simp [htake] at h4
    rw [toStdBytes, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      ← pack4_eq_natOfBytesBE]
    exact pack4_lt_2_32 b0 b1 b2 b3
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem takeWords64Rev_16_eq (bs : List Cslib.Crypto.Byte) (hlen : 128 ≤ bs.length) :
    Internal.takeWords64Rev 16 bs [] =
      ((((parse1024 (bitsOfBytesMsb (toStdBytes (bs.take 128))))[0]'(by simp [hlen])).toList.map
          BitVec.toNat).reverse,
       bs.drop 128) := by
  rw [takeWords64Rev_eq 16 bs [] (by omega), List.append_nil]
  refine Prod.ext (congrArg List.reverse ?_) rfl
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
  rw [getElem_parse1024 (bitsOfBytesMsb (toStdBytes (bs.take 128))) 0 j (by simp [hlen]) hj]
  simp only [Nat.mul_zero, Nat.zero_add]
  have hslice : ((bitsOfBytesMsb (toStdBytes (bs.take 128))).drop (64 * j)).take 64 =
      bitsOfBytesMsb (toStdBytes ((bs.drop (8 * j)).take 8)) := by
    rw [show 64 * j = 8 * (8 * j) by omega, ← bitsOfBytesMsb_drop,
      show (64 : Nat) = 8 * 8 by decide, ← bitsOfBytesMsb_take]
    congr 1
    simp only [toStdBytes, ← List.map_drop, ← List.map_take]
    congr 1
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hslice, natOfBitsMsb_bitsOfBytesMsb, BitVec.toNat_ofNat]
  have hlt : natOfBytesBE (toStdBytes ((bs.drop (8 * j)).take 8)) < 2 ^ 64 := by
    have h8 : ((bs.drop (8 * j)).take 8).length = 8 := by simp; omega
    rcases htake : (bs.drop (8 * j)).take 8 with
      _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp [htake] at h8
    simp only [toStdBytes, List.map_cons, List.map_nil]
    rw [← pack8_eq_natOfBytesBE]
    exact pack8_lt_2_64 b0 b1 b2 b3 b4 b5 b6 b7
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem sha256BlocksLoop_eq (n : Nat) (H : Vector (Word 32) 8)
    (bs : List Cslib.Crypto.Byte) (hlen : bs.length = 64 * n) :
    Internal.sha256BlocksLoop n (H.toList.map BitVec.toNat) bs =
      (SHA256.hashComputation H (parse512 (bitsOfBytesMsb (toStdBytes bs)))).toList.map
        BitVec.toNat := by
  induction n generalizing H bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [Internal.sha256BlocksLoop, SHA256.hashComputation_eq]
    have h0 : (parse512 (bitsOfBytesMsb (toStdBytes []))).toList = [] :=
      List.eq_nil_of_length_eq_zero (by simp)
    rw [h0, List.foldl_nil]
  | succ n ih =>
    have h64 : 64 ≤ bs.length := by omega
    simp only [Internal.sha256BlocksLoop, takeWords32Rev_16_eq bs h64, sha256CompressNat_eq]
    rw [ih _ (bs.drop 64) (by simp; omega)]
    congr 1
    rw [SHA256.hashComputation_eq, SHA256.hashComputation_eq]
    have hsplit : bitsOfBytesMsb (toStdBytes bs) =
        bitsOfBytesMsb (toStdBytes (bs.take 64)) ++ bitsOfBytesMsb (toStdBytes (bs.drop 64)) := by
      rw [← bitsOfBytesMsb_append, ← toStdBytes_append, List.take_append_drop]
    rw [hsplit, parse512_append _ _ (by simp [h64]), List.foldl_append]
    have h1 : (parse512 (bitsOfBytesMsb (toStdBytes (bs.take 64)))).toList =
        [(parse512 (bitsOfBytesMsb (toStdBytes (bs.take 64))))[0]'(by simp [h64])] := by
      refine List.ext_getElem (by simp [h64]) fun i hi _ => ?_
      simp [h64] at hi
      obtain rfl : i = 0 := by omega
      rfl
    rw [h1, List.foldl_cons, List.foldl_nil]

private theorem sha512BlocksLoop_eq (n : Nat) (H : Vector (Word 64) 8)
    (bs : List Cslib.Crypto.Byte) (hlen : bs.length = 128 * n) :
    Internal.sha512BlocksLoop n (H.toList.map BitVec.toNat) bs =
      (SHA512.hashComputation H (parse1024 (bitsOfBytesMsb (toStdBytes bs)))).toList.map
        BitVec.toNat := by
  induction n generalizing H bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [Internal.sha512BlocksLoop, SHA512.hashComputation_eq]
    have h0 : (parse1024 (bitsOfBytesMsb (toStdBytes []))).toList = [] :=
      List.eq_nil_of_length_eq_zero (by simp)
    rw [h0, List.foldl_nil]
  | succ n ih =>
    have h128 : 128 ≤ bs.length := by omega
    simp only [Internal.sha512BlocksLoop, takeWords64Rev_16_eq bs h128, sha512CompressNat_eq]
    rw [ih _ (bs.drop 128) (by simp; omega)]
    congr 1
    rw [SHA512.hashComputation_eq, SHA512.hashComputation_eq]
    have hsplit : bitsOfBytesMsb (toStdBytes bs) =
        bitsOfBytesMsb (toStdBytes (bs.take 128)) ++
          bitsOfBytesMsb (toStdBytes (bs.drop 128)) := by
      rw [← bitsOfBytesMsb_append, ← toStdBytes_append, List.take_append_drop]
    rw [hsplit, parse1024_append _ _ (by simp [h128]), List.foldl_append]
    have h1 : (parse1024 (bitsOfBytesMsb (toStdBytes (bs.take 128)))).toList =
        [(parse1024 (bitsOfBytesMsb (toStdBytes (bs.take 128))))[0]'(by simp [h128])] := by
      refine List.ext_getElem (by simp [h128]) fun i hi _ => ?_
      simp [h128] at hi
      obtain rfl : i = 0 := by omega
      rfl
    rw [h1, List.foldl_cons, List.foldl_nil]

/-! ## Padding equivalence -/

private theorem toStdByte_toByte (n : Nat) : toStdByte (Internal.toByte n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Internal.toByte, Nat.and_two_pow_sub_one_eq_mod n 8]

private theorem bitsOfBytesMsb_natBytesBEAux (k v : Nat) (acc : List Cslib.Crypto.Byte) :
    bitsOfBytesMsb (toStdBytes (Internal.natBytesBEAux k v acc)) =
      (bitsMsb (BitVec.ofNat (8 * k) v)).toList ++ bitsOfBytesMsb (toStdBytes acc) := by
  induction k generalizing v acc with
  | zero => simp [Internal.natBytesBEAux, bitsMsb, bitsLsb]
  | succ k ih =>
    rw [Internal.natBytesBEAux, ih, toStdBytes_cons, bitsOfBytesMsb_cons, toStdByte_toByte,
      ← List.append_assoc]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_append, Vector.length_toList] at hi
    rw [List.getElem_append]
    split
    · next hlt =>
      simp only [Vector.length_toList] at hlt
      simp only [Vector.getElem_toList, getElem_bitsMsb, ← BitVec.getLsbD_eq_getElem,
        BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
      have h1 : 8 * k - 1 - i < 8 * k := by omega
      have h2 : 8 * (k + 1) - 1 - i < 8 * (k + 1) := by omega
      simp only [h1, h2, decide_true, Bool.true_and]
      congr 1; omega
    · next hge =>
      simp only [Vector.length_toList] at hge
      simp only [Vector.length_toList, Vector.getElem_toList, getElem_bitsMsb,
        ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
      have h1 : 8 - 1 - (i - 8 * k) < 8 := by omega
      have h2 : 8 * (k + 1) - 1 - i < 8 * (k + 1) := by omega
      simp only [h1, h2, decide_true, Bool.true_and]
      congr 1; omega

private theorem bitsOfBytesMsb_natBytesBE (k v : Nat) :
    bitsOfBytesMsb (toStdBytes (Internal.natBytesBE k v)) =
      (bitsMsb (BitVec.ofNat (8 * k) v)).toList := by
  simp [Internal.natBytesBE, bitsOfBytesMsb_natBytesBEAux]

private theorem bitsMsb_zero_byte :
    (bitsMsb (toStdByte (0 : Cslib.Crypto.Byte))).toList = List.replicate 8 false := by
  decide +kernel

private theorem bitsMsb_0x80_byte :
    (bitsMsb (toStdByte (0x80 : Cslib.Crypto.Byte))).toList = [true] ++ List.replicate 7 false := by
  decide +kernel

private theorem bitsOfBytesMsb_replicate_zero (n : Nat) :
    bitsOfBytesMsb (toStdBytes (List.replicate n (0 : Cslib.Crypto.Byte))) =
      List.replicate (8 * n) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, toStdBytes_cons, bitsOfBytesMsb_cons, ih, bitsMsb_zero_byte,
      ← List.replicate_add, show 8 + 8 * n = 8 * (n + 1) by omega]

private theorem sha256_zero_bits_eq (n : Nat) :
    7 + 8 * ((56 + 64 - (n + 1) % 64) % 64) = (((448 : Int) - ((8 * n : Nat) + 1)) mod 512).val := by
  rw [val_mod]
  omega

private theorem sha512_zero_bits_eq (n : Nat) :
    7 + 8 * ((112 + 128 - (n + 1) % 128) % 128) = (((896 : Int) - ((8 * n : Nat) + 1)) mod 1024).val := by
  rw [val_mod]
  omega

/-- `Cslib.Crypto.SHA2.sha256Pad` agrees with `Standards.Fips180.pad512` on the FIPS 180-4
byte-aligned domain `ValidSHA256Input` (Section 5.1.1). -/
theorem sha256Pad_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA256Input input) :
    bitsOfBytesMsb (toStdBytes (sha256Pad input)) =
      pad512 (bitsOfBytesMsb (toStdBytes input))
        (by rw [length_bitsOfBytesMsb, length_toStdBytes]; unfold ValidSHA256Input at h; omega) := by
  unfold sha256Pad pad512
  dsimp only
  simp only [toStdBytes_append, bitsOfBytesMsb_append, toStdBytes_cons, toStdBytes_nil,
    bitsOfBytesMsb_cons, bitsOfBytesMsb_nil, List.append_nil, bitsOfBytesMsb_replicate_zero,
    bitsOfBytesMsb_natBytesBE, length_bitsOfBytesMsb, length_toStdBytes,
    BitVec.ofNatLT_eq_ofNat, bitsMsb_0x80_byte, zeros, Vector.toList_replicate, bit_zero, bit_one]
  have hrep : List.replicate 7 false ++ List.replicate (8 * ((56 + 64 - (input.length + 1) % 64) % 64)) false =
      List.replicate (((448 : Int) - ((8 * input.length : Nat) + 1)) mod 512).val false := by
    rw [← List.replicate_add, sha256_zero_bits_eq]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.replicate 7 false), hrep]

/-- `Cslib.Crypto.SHA2.sha512Pad` agrees with `Standards.Fips180.pad1024` on the FIPS 180-4
byte-aligned domain `ValidSHA512Input` (Section 5.1.2). -/
theorem sha512Pad_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA512Input input) :
    bitsOfBytesMsb (toStdBytes (sha512Pad input)) =
      pad1024 (bitsOfBytesMsb (toStdBytes input))
        (by rw [length_bitsOfBytesMsb, length_toStdBytes]; unfold ValidSHA512Input at h; omega) := by
  unfold sha512Pad pad1024
  dsimp only
  simp only [toStdBytes_append, bitsOfBytesMsb_append, toStdBytes_cons, toStdBytes_nil,
    bitsOfBytesMsb_cons, bitsOfBytesMsb_nil, List.append_nil, bitsOfBytesMsb_replicate_zero,
    bitsOfBytesMsb_natBytesBE, length_bitsOfBytesMsb, length_toStdBytes,
    BitVec.ofNatLT_eq_ofNat, bitsMsb_0x80_byte, zeros, Vector.toList_replicate, bit_zero, bit_one]
  have hrep : List.replicate 7 false ++ List.replicate (8 * ((112 + 128 - (input.length + 1) % 128) % 128)) false =
      List.replicate (((896 : Int) - ((8 * input.length : Nat) + 1)) mod 1024).val false := by
    rw [← List.replicate_add, sha512_zero_bits_eq]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.replicate 7 false), hrep]

/-! ## Output word serialization equivalence -/

private theorem word32ToBytes_eq_natBytesBE (w : Nat) :
    Internal.word32ToBytes w = Internal.natBytesBE 4 w := by
  simp only [Internal.word32ToBytes, Internal.natBytesBE, Internal.natBytesBEAux,
    ← Nat.shiftRight_add]

private theorem word64ToBytes_eq_natBytesBE (w : Nat) :
    Internal.word64ToBytes w = Internal.natBytesBE 8 w := by
  simp only [Internal.word64ToBytes, Internal.natBytesBE, Internal.natBytesBEAux,
    ← Nat.shiftRight_add]

private theorem bitsOfBytesMsb_word32ToBytes (w : Word 32) :
    bitsOfBytesMsb (toStdBytes (Internal.word32ToBytes w.toNat)) = (bitsMsb w).toList := by
  rw [word32ToBytes_eq_natBytesBE, bitsOfBytesMsb_natBytesBE]
  simp

private theorem bitsOfBytesMsb_word64ToBytes (w : Word 64) :
    bitsOfBytesMsb (toStdBytes (Internal.word64ToBytes w.toNat)) = (bitsMsb w).toList := by
  rw [word64ToBytes_eq_natBytesBE, bitsOfBytesMsb_natBytesBE]
  simp

private theorem bitsOfBytesMsb_flatMap_word32ToBytes (H : Vector (Word 32) 8) :
    bitsOfBytesMsb (toStdBytes ((H.toList.map BitVec.toNat).flatMap Internal.word32ToBytes)) =
      (bitsMsb H[0] ++ bitsMsb H[1] ++ bitsMsb H[2] ++ bitsMsb H[3] ++
        bitsMsb H[4] ++ bitsMsb H[5] ++ bitsMsb H[6] ++ bitsMsb H[7]).toList := by
  rw [toList_append8, vector8_toList H]
  simp [bitsOfBytesMsb_word32ToBytes]

private theorem bitsOfBytesMsb_flatMap_word64ToBytes (H : Vector (Word 64) 8) :
    bitsOfBytesMsb (toStdBytes ((H.toList.map BitVec.toNat).flatMap Internal.word64ToBytes)) =
      (SHA512.digest H).toList := by
  unfold SHA512.digest
  rw [toList_append8, vector8_toList H]
  simp [bitsOfBytesMsb_word64ToBytes]

/-! ## Main full-digest equivalence theorems (FIPS 180-4 Sections 6.2 & 6.4) -/

/-- Bit-level equivalence of `Cslib.Crypto.SHA2.sha256Bytes` and `Standards.Fips180.SHA256`
for every byte-aligned message satisfying `ValidSHA256Input` (`input.length < 2 ^ 61`). -/
theorem sha256_bits_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA256Input input) :
    bitsOfBytesMsb (toStdBytes (sha256Bytes input)) =
      (SHA256 (bitsOfBytesMsb (toStdBytes input))
        (by rw [length_bitsOfBytesMsb, length_toStdBytes]; unfold ValidSHA256Input at h; omega)).toList := by
  unfold sha256Bytes SHA256
  dsimp only
  have hmod := sha256Pad_length_mod input
  have hlen : (sha256Pad input).length = 64 * ((sha256Pad input).length / 64) := by omega
  rw [sha256InitNat_eq, sha256BlocksLoop_eq _ _ _ hlen, bitsOfBytesMsb_flatMap_word32ToBytes,
    sha256Pad_equiv input h]

/-- Byte-list equivalence of `Cslib.Crypto.SHA2.sha256Bytes` and `Standards.Fips180.SHA256.bytes`
for every byte-aligned message satisfying `ValidSHA256Input`. -/
theorem sha256Bytes_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA256Input input) :
    toStdBytes (sha256Bytes input) =
      (SHA256.bytes.hash (toStdBytes input) (by rw [length_toStdBytes]; exact h)).toList := by
  apply bitsOfBytesMsb_inj
  rw [sha256_bits_equiv input h]
  simp [SHA256.bytes, bitsOfBytesMsb_bytesOfBitsMsb]

/-- Typed digest equivalence of `Cslib.Crypto.SHA2.sha256` and `Standards.Fips180.SHA256.bytes`
for every byte-aligned message satisfying `ValidSHA256Input`. -/
theorem sha256_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA256Input input) :
    toStdFixedBytes (sha256 input) =
      SHA256.bytes.hash (toStdBytes input) (by rw [length_toStdBytes]; exact h) := by
  apply Vector.toList_inj.mp
  rw [toList_toStdFixedBytes, ← sha256Bytes_eq_toList, sha256Bytes_equiv input h]

/-- Equivalence of `Cslib.Crypto.SHA2.sha256` and `Standards.Fips180.SHA256.bytes`
stated directly over `Standards.Bytes` inputs. -/
theorem sha256_ofStdBytes_equiv (M : Standards.Bytes) (h : M.length < 2 ^ 61) :
    toStdFixedBytes (sha256 (ofStdBytes M)) = SHA256.bytes.hash M h := by
  have hvalid : ValidSHA256Input (ofStdBytes M) := by simpa [ValidSHA256Input] using h
  simpa using sha256_equiv (ofStdBytes M) hvalid

/-- Bit-level equivalence of `Cslib.Crypto.SHA2.sha512Bytes` and `Standards.Fips180.SHA512`
for every byte-aligned message satisfying `ValidSHA512Input` (`input.length < 2 ^ 125`). -/
theorem sha512_bits_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA512Input input) :
    bitsOfBytesMsb (toStdBytes (sha512Bytes input)) =
      (SHA512 (bitsOfBytesMsb (toStdBytes input))
        (by rw [length_bitsOfBytesMsb, length_toStdBytes]; unfold ValidSHA512Input at h; omega)).toList := by
  unfold sha512Bytes SHA512
  dsimp only
  have hmod := sha512Pad_length_mod input
  have hlen : (sha512Pad input).length = 128 * ((sha512Pad input).length / 128) := by omega
  rw [sha512InitNat_eq, sha512BlocksLoop_eq _ _ _ hlen, bitsOfBytesMsb_flatMap_word64ToBytes,
    sha512Pad_equiv input h]

/-- Byte-list equivalence of `Cslib.Crypto.SHA2.sha512Bytes` and `Standards.Fips180.SHA512.bytes`
for every byte-aligned message satisfying `ValidSHA512Input`. -/
theorem sha512Bytes_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA512Input input) :
    toStdBytes (sha512Bytes input) =
      (SHA512.bytes.hash (toStdBytes input) (by rw [length_toStdBytes]; exact h)).toList := by
  apply bitsOfBytesMsb_inj
  rw [sha512_bits_equiv input h]
  simp [SHA512.bytes, bitsOfBytesMsb_bytesOfBitsMsb]

/-- Typed digest equivalence of `Cslib.Crypto.SHA2.sha512` and `Standards.Fips180.SHA512.bytes`
for every byte-aligned message satisfying `ValidSHA512Input`. -/
theorem sha512_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA512Input input) :
    toStdFixedBytes (sha512 input) =
      SHA512.bytes.hash (toStdBytes input) (by rw [length_toStdBytes]; exact h) := by
  apply Vector.toList_inj.mp
  rw [toList_toStdFixedBytes, ← sha512Bytes_eq_toList, sha512Bytes_equiv input h]

/-- Equivalence of `Cslib.Crypto.SHA2.sha512` and `Standards.Fips180.SHA512.bytes`
stated directly over `Standards.Bytes` inputs. -/
theorem sha512_ofStdBytes_equiv (M : Standards.Bytes) (h : M.length < 2 ^ 125) :
    toStdFixedBytes (sha512 (ofStdBytes M)) = SHA512.bytes.hash M h := by
  have hvalid : ValidSHA512Input (ofStdBytes M) := by simpa [ValidSHA512Input] using h
  simpa using sha512_equiv (ofStdBytes M) hvalid

/-- Bit-level equivalence of `Cslib.Crypto.SHA2.sha256` and `Standards.Fips180.SHA256`
expressed directly through `Cslib.Crypto.bytesToBitsBE`. -/
theorem sha256_bytesToBitsBE_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA256Input input) :
    bytesToBitsBE (sha256 input).toList =
      (SHA256 (bytesToBitsBE input)
        (by rw [length_bytesToBitsBE]; unfold ValidSHA256Input at h; omega)).toList := by
  rw [← sha256Bytes_eq_toList, bytesToBitsBE_eq_bitsOfBytesMsb]
  simpa only [bytesToBitsBE_eq_bitsOfBytesMsb] using sha256_bits_equiv input h

/-- Bit-level equivalence of `Cslib.Crypto.SHA2.sha512` and `Standards.Fips180.SHA512`
expressed directly through `Cslib.Crypto.bytesToBitsBE`. -/
theorem sha512_bytesToBitsBE_equiv (input : List Cslib.Crypto.Byte) (h : ValidSHA512Input input) :
    bytesToBitsBE (sha512 input).toList =
      (SHA512 (bytesToBitsBE input)
        (by rw [length_bytesToBitsBE]; unfold ValidSHA512Input at h; omega)).toList := by
  rw [← sha512Bytes_eq_toList, bytesToBitsBE_eq_bitsOfBytesMsb]
  simpa only [bytesToBitsBE_eq_bitsOfBytesMsb] using sha512_bits_equiv input h

/-! ## Non-vacuity witnesses -/

/-- Non-vacuity: empty, short (`"abc"`), and 56-byte (2-block padding boundary) messages
satisfy `ValidSHA256Input`. -/
example : ValidSHA256Input [] ∧ ValidSHA256Input [0x61, 0x62, 0x63] ∧
    ValidSHA256Input (List.replicate 56 0x61) := by
  refine ⟨by decide, by decide, by simp [ValidSHA256Input]⟩

/-- Non-vacuity: empty, short (`"abc"`), and 112-byte (2-block padding boundary) messages
satisfy `ValidSHA512Input`. -/
example : ValidSHA512Input [] ∧ ValidSHA512Input [0x61, 0x62, 0x63] ∧
    ValidSHA512Input (List.replicate 112 0x61) := by
  refine ⟨by decide, by decide, by simp [ValidSHA512Input]⟩

/-- Non-vacuity instantiation of `sha256_equiv` on `"abc"`. -/
example :
    toStdFixedBytes (sha256 [0x61, 0x62, 0x63]) =
      SHA256.bytes.hash (toStdBytes [0x61, 0x62, 0x63]) (by decide) :=
  sha256_equiv [0x61, 0x62, 0x63] (by decide)

/-- Non-vacuity instantiation of `sha512_equiv` on `"abc"`. -/
example :
    toStdFixedBytes (sha512 [0x61, 0x62, 0x63]) =
      SHA512.bytes.hash (toStdBytes [0x61, 0x62, 0x63]) (by decide) :=
  sha512_equiv [0x61, 0x62, 0x63] (by decide)

/-- Non-vacuity instantiation of `sha256Compress_equiv` on the initial state and all-zero block. -/
example :
    sha256Compress sha256InitialState (fun _ => 0) =
      SHA256.processBlock sha256InitialState (toBlock32 (fun _ => 0)) :=
  sha256Compress_equiv sha256InitialState (fun _ => 0)

/-- Non-vacuity instantiation of `sha512Compress_equiv` on the initial state and all-zero block. -/
example :
    sha512Compress sha512InitialState (fun _ => 0) =
      SHA512.processBlock sha512InitialState (toBlock64 (fun _ => 0)) :=
  sha512Compress_equiv sha512InitialState (fun _ => 0)

end SpecEquiv.Fips180SHA2
