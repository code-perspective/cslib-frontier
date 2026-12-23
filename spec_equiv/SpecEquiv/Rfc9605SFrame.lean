import CslibFrontier.Crypto.Protocols.SFrame.Spec
import Standards.Basic.Lemmas
import Standards.Modes.Lemmas
import Standards.Sp80038a.Lemmas
import Standards.Rfc9605

/-!
# Specification Equivalence: RFC 9605 Secure Frame (SFrame)

Formal equivalence proofs between `Cslib.Crypto.Protocols.SFrame`
(`CslibFrontier/Crypto/Protocols/SFrame/Spec.lean`) and the normative RFC 9605
reference specification `Standards.Rfc9605` (with verified errata 8321, 8565, 8703).

Scope covered:
* Cipher suites and IANA registry (`CipherSuite`, `suiteId`, `fromId`, `hashLen`,
  `keyLen`, `nonceLen`, `tagLen` vs `Standards.Rfc9605.registry` and Table 1 suites).
* Variable-length SFrame header codec (`compactByteLen` vs `minimum`,
  `encodeHeaderField` vs `compact`, `encodeHeader` vs `encode_sframe_header`,
  `parseHeader` vs `parse_ciphertext` on canonical headers, plus explicit
  witnesses for non-minimal extended-header rejection vs lenient acceptance).
* Key derivation and domain-separated labels (`sframeKeyLabel`, `sframeSaltLabel`,
  `sframeRatchetLabel`, `deriveSecret`, `deriveKeySalt` vs `Standards.Rfc9605.derive_key_salt`).
* Salt-XOR counter nonce and AAD framing (`deriveNonce`, `frameAAD` vs Section 4.4.3/4.4.4,
  incorporating Erratum 8321).
* Compound AEAD (`AES-128-CTR + HMAC-SHA-256` with truncated tags: `deriveCtrHmacSubkeys`,
  `ctrHmacAuthData`, `computeCtrHmacTag`, `aes128CtrKeystream`, `aes128CtrCrypt`,
  `ctrHmacEncrypt`, `ctrHmacDecrypt` vs `Standards.Rfc9605.Compound.*`).
* End-to-end SFrame encryption and decryption: concrete CTR+HMAC suites (`0x0001`, `0x0002`,
  `0x0003`) via `sframeCtrHmacEncrypt`/`sframeCtrHmacDecrypt`, and parameterized generic/GCM
  suites (`0x0004`, `0x0005`) via `sframeEncryptWith`/`sframeDecryptWith`, plus `Client.encrypt`
  and `Client.decrypt`.
* Key management (`ratchetBaseKey`, `ratchetBaseKeyIter` vs `Standards.Rfc9605.ratchet`;
  `senderKeysKid` vs `SenderKeys.KID`; `mlsKid` vs `MLS.KID`).
* Explicit formal counterexample theorems witnessing:
  1. Unguarded 32-bit block-counter overflow in `aes128CtrKeystream` / `ctrHmacEncrypt` /
     `sframeCtrHmacEncrypt` above `2^36` bytes (cross-nonce keystream collision and
     `some` vs `none` divergence against `Compound.AES_CTR.Length`).
  2. Strict canonical rejection vs lenient acceptance on non-minimal header encodings
     (RFC 9605 Section 4.3 design difference).
  3. SHA-256 input-length boundary (`2^61` bytes) in `ctrHmacEncrypt` vs `Compound.TagLengths`.

Upstream reference attribution:
`Standards.Basic`, `Standards.Modes`, `Standards.Sp80038a`, `Standards.Rfc9605` from
`anthropics/crypto-notes` (`notes/000014-standards`, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC,
dual-licensed `MIT OR CC0-1.0`).
-/

namespace SpecEquiv.Rfc9605SFrame

open Cslib.Crypto
open Cslib.Crypto.AES
open Cslib.Crypto.HMAC
open Cslib.Crypto.HKDF
open Cslib.Crypto.Protocols.SFrame
open Standards
open Standards.Rfc9605

/-! ## 1. Representation bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- Convert a `Cslib.Crypto.FixedBytes n` to `Vector Standards.Byte n`. -/
def toStdFixedBytes {n : ℕ} (x : FixedBytes n) : Vector Standards.Byte n :=
  Vector.ofFn fun i => toStdByte (x i)

/-- Convert a `Vector Standards.Byte n` to `Cslib.Crypto.FixedBytes n`. -/
def ofStdFixedBytes {n : ℕ} (v : Vector Standards.Byte n) : FixedBytes n :=
  fun i => ofStdByte v[i]

@[simp] theorem toStdByte_toNat (b : Cslib.Crypto.Byte) : (toStdByte b).toNat = b.val := rfl

@[simp] theorem ofStdByte_val (b : Standards.Byte) : (ofStdByte b).val = b.toNat := rfl

@[simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) : ofStdByte (toStdByte b) = b :=
  Fin.ext rfl

@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) : toStdByte (ofStdByte b) = b :=
  BitVec.eq_of_toNat_eq rfl

theorem toStdByte_injective : Function.Injective toStdByte :=
  Function.LeftInverse.injective ofStdByte_toStdByte

theorem ofStdByte_injective : Function.Injective ofStdByte :=
  Function.LeftInverse.injective toStdByte_ofStdByte

@[simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl

@[simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[simp] theorem ofStdBytes_nil : ofStdBytes [] = [] := rfl

@[simp] theorem ofStdBytes_cons (b : Standards.Byte) (bs : Standards.Bytes) :
    ofStdBytes (b :: bs) = ofStdByte b :: ofStdBytes bs := rfl

@[simp] theorem toStdBytes_length (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem ofStdBytes_length (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length := by
  simp [ofStdBytes]

@[simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem toStdBytes_injective : Function.Injective toStdBytes :=
  Function.LeftInverse.injective ofStdBytes_toStdBytes

@[simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := by
  simp [toStdBytes]

@[simp] theorem ofStdBytes_append (xs ys : Standards.Bytes) :
    ofStdBytes (xs ++ ys) = ofStdBytes xs ++ ofStdBytes ys := by
  simp [ofStdBytes]

@[simp] theorem toStdBytes_take (n : ℕ) (xs : List Cslib.Crypto.Byte) :
    toStdBytes (xs.take n) = (toStdBytes xs).take n := by
  simp [toStdBytes, List.map_take]

@[simp] theorem toStdBytes_drop (n : ℕ) (xs : List Cslib.Crypto.Byte) :
    toStdBytes (xs.drop n) = (toStdBytes xs).drop n := by
  simp [toStdBytes, List.map_drop]

@[simp] theorem ofStdBytes_take (n : ℕ) (xs : Standards.Bytes) :
    ofStdBytes (xs.take n) = (ofStdBytes xs).take n := by
  simp [ofStdBytes, List.map_take]

@[simp] theorem ofStdBytes_drop (n : ℕ) (xs : Standards.Bytes) :
    ofStdBytes (xs.drop n) = (ofStdBytes xs).drop n := by
  simp [ofStdBytes, List.map_drop]

@[simp] theorem toStdBytes_replicate (n : ℕ) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) := by
  simp [toStdBytes]

@[simp] theorem toStdFixedBytes_getElem {n : ℕ} (x : FixedBytes n) (i : ℕ) (hi : i < n) :
    (toStdFixedBytes x)[i] = toStdByte (x ⟨i, hi⟩) := by
  simp [toStdFixedBytes]

@[simp] theorem toStdFixedBytes_toList {n : ℕ} (x : FixedBytes n) :
    (toStdFixedBytes x).toList = toStdBytes x.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [toStdFixedBytes, toStdBytes, FixedBytes.toList]

@[simp] theorem ofStdFixedBytes_toList {n : ℕ} (v : Vector Standards.Byte n) :
    (ofStdFixedBytes v).toList = ofStdBytes v.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [ofStdFixedBytes, ofStdBytes, FixedBytes.toList]

@[simp] theorem toStdFixedBytes_ofStdFixedBytes {n : ℕ} (v : Vector Standards.Byte n) :
    toStdFixedBytes (ofStdFixedBytes v) = v := by
  ext i hi : 1
  simp [toStdFixedBytes, ofStdFixedBytes]

@[simp] theorem ofStdFixedBytes_toStdFixedBytes {n : ℕ} (x : FixedBytes n) :
    ofStdFixedBytes (toStdFixedBytes x) = x := by
  funext i
  simp [toStdFixedBytes, ofStdFixedBytes]

@[simp] theorem toStdByte_xorByte (a b : Cslib.Crypto.Byte) :
    toStdByte (xorByte a b) = toStdByte a ^^^ toStdByte b := by
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte, xorByte, BitVec.toNat_xor]

theorem toStdBytes_xorBytes_vec {n : ℕ} (a b : Vector Standards.Byte n) :
    toStdBytes (xorBytes (ofStdBytes a.toList) (ofStdBytes b.toList)) = (a ^^^ b).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < n := by simpa using hi
  simp only [toStdBytes, ofStdBytes, xorBytes, List.getElem_map, List.getElem_zipWith,
    toStdByte_xorByte, toStdByte_ofStdByte, Vector.getElem_toList]
  change a[i]'hi' ^^^ b[i]'hi' = (Vector.zipWith (· ^^^ ·) a b)[i]'hi'
  simp [Vector.getElem_zipWith]

/-- `Cslib.Crypto.asciiBytes` agrees identically with `Standards.Rfc8032.ascii`. -/
theorem toStdBytes_asciiBytes (s : String) :
    toStdBytes (asciiBytes s) = Standards.Rfc8032.ascii s := by
  simp only [toStdBytes, asciiBytes, Standards.Rfc8032.ascii, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte]

/-- `natToFixedBytesBE` agrees identically with `Standards.bytesBE` on `BitVec.ofNat (8 * n)`. -/
theorem toStdFixedBytes_natToFixedBytesBE (n x : ℕ) :
    toStdFixedBytes (natToFixedBytesBE n x) = Standards.bytesBE (BitVec.ofNat (8 * n) x) := by
  ext i hi : 1
  apply BitVec.eq_of_toNat_eq
  simp only [toStdFixedBytes, Vector.getElem_ofFn, toStdByte_toNat, natToFixedBytesBE,
    Standards.bytesBE, Vector.getElem_reverse, Standards.bytesLE,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  have hle : 8 * (n - 1 - i) + 8 ≤ 8 * n := by omega
  have hpow : 2 ^ (8 * n) = 2 ^ (8 * (n - 1 - i)) * 2 ^ (8 * n - 8 * (n - 1 - i)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hshift : (x % 2 ^ (8 * n)) >>> (8 * (n - 1 - i)) =
      (x / 2 ^ (8 * (n - 1 - i))) % 2 ^ (8 * n - 8 * (n - 1 - i)) := by
    rw [Nat.shiftRight_eq_div_pow, hpow, Nat.mod_mul_right_div_self]
  have hrem : 2 ^ (8 * n - 8 * (n - 1 - i)) = 2 ^ 8 * 2 ^ (8 * n - 8 * (n - 1 - i) - 8) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [hshift, hrem, Nat.mod_mul_right_mod]
  rfl

/-- On inputs fitting in `n` bytes, `natToFixedBytesBE` matches `Standards.Rfc9605.encode_big_endian`. -/
theorem toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian (x n : ℕ) (h : x < 2 ^ (8 * n)) :
    toStdFixedBytes (natToFixedBytesBE n x) = Standards.Rfc9605.encode_big_endian x n h := by
  rw [toStdFixedBytes_natToFixedBytesBE, Standards.Rfc9605.encode_big_endian]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h])

/-- On inputs fitting in `n` bytes, `i2osp n x` matches `Standards.Rfc9605.encode_big_endian`. -/
theorem i2osp_map_toStdBytes_eq_encode_big_endian (x n : ℕ) (h : x < 2 ^ (8 * n)) :
    (i2osp n x).map toStdBytes = some (Standards.Rfc9605.encode_big_endian x n h).toList := by
  have hx : x < 256 ^ n := by
    rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact h
  rw [i2osp_eq_natToFixedBytesBE hx, Option.map_some, ← toStdFixedBytes_toList,
    toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian x n h]

private theorem natOfBytesLE_append_singleton (xs : Standards.Bytes) (b : Standards.Byte) :
    Standards.natOfBytesLE (xs ++ [b]) = Standards.natOfBytesLE xs + b.toNat * 256 ^ xs.length := by
  induction xs with
  | nil => simp [Standards.natOfBytesLE]
  | cons a xs ih =>
    simp only [List.cons_append, Standards.natOfBytesLE, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]
    ring

/-- `Cslib.Crypto.os2ip` agrees identically with `Standards.natOfBytesBE`. -/
theorem os2ip_eq_natOfBytesBE (bs : List Cslib.Crypto.Byte) :
    os2ip bs = Standards.natOfBytesBE (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [os2ip_cons, toStdBytes_cons, Standards.natOfBytesBE, List.reverse_cons,
      natOfBytesLE_append_singleton, List.length_reverse, toStdBytes_length, toStdByte_toNat]
    rw [← Standards.natOfBytesBE, ← ih, Nat.add_comm]

private theorem natOfBitsMsb_eq_binaryValue (X : List Bool) :
    Standards.natOfBitsMsb X = Cslib.BitString.binaryValue X := by
  unfold Standards.natOfBitsMsb Standards.natOfBitsLsb Cslib.BitString.binaryValue
  rw [List.foldr_reverse]
  have hfn : (fun n (b : Bool) => b.toNat + 2 * n) = (fun value (bit : Bool) => 2 * value + bit.toNat) := by
    funext n b; omega
  rw [hfn]

/-- Single-byte MSB-first bit serialization agrees identically. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    byteBitsBE b = (Standards.bitsMsb (toStdByte b)).toList := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · simp [byteBitsBE, Cslib.BitString.length_binaryWord b.isLt]
  · rw [← natOfBitsMsb_eq_binaryValue (Standards.bitsMsb (toStdByte b)).toList]
    simp only [byteBitsBE, Cslib.BitString.binaryValue_binaryWord, Standards.natOfBitsMsb,
      Standards.bitsMsb, Vector.toList_reverse, List.reverse_reverse,
      Standards.natOfBitsLsb_bitsLsb, toStdByte_toNat]

/-- Byte-list MSB-first bit serialization agrees identically. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (bs : List Cslib.Crypto.Byte) :
    bytesToBitsBE bs = Standards.bitsOfBytesMsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToBitsBE, toStdBytes_cons, Standards.bitsOfBytesMsb_cons,
      byteBitsBE_eq_bitsMsb, ih]

/-! ## 2. Cipher suites and IANA registry (RFC 9605 Sections 4.5 and 8.1) -/

/-- Canonical mapping from `Cslib.Crypto.Protocols.SFrame.CipherSuite` to
`Standards.Rfc9605.CipherSuite`. -/
def toStdSuite : Cslib.Crypto.Protocols.SFrame.CipherSuite → Standards.Rfc9605.CipherSuite
  | .aes128CtrHmacSha256_80 => Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80
  | .aes128CtrHmacSha256_64 => Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_64
  | .aes128CtrHmacSha256_32 => Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_32
  | .aes128GcmSha256_128 => Standards.Rfc9605.AES_128_GCM_SHA256_128
  | .aes256GcmSha512_128 => Standards.Rfc9605.AES_256_GCM_SHA512_128

theorem toStdSuite_cipher_suite_toNat (s : Cslib.Crypto.Protocols.SFrame.CipherSuite) :
    (toStdSuite s).cipher_suite.toNat = s.suiteId := by
  cases s <;> rfl

theorem toStdSuite_Nh (s : Cslib.Crypto.Protocols.SFrame.CipherSuite) :
    (toStdSuite s).Nh = s.hashLen := by
  cases s <;> rfl

theorem toStdSuite_Nk (s : Cslib.Crypto.Protocols.SFrame.CipherSuite) :
    (toStdSuite s).AEAD.Nk = s.keyLen := by
  cases s <;> rfl

theorem toStdSuite_Nn (s : Cslib.Crypto.Protocols.SFrame.CipherSuite) :
    (toStdSuite s).AEAD.Nn = s.nonceLen := by
  cases s <;> rfl

theorem toStdSuite_Nt (s : Cslib.Crypto.Protocols.SFrame.CipherSuite) :
    (toStdSuite s).AEAD.Nt = s.tagLen := by
  cases s <;> rfl

/-- Exact equivalence of the RFC 9605 Section 8.1 Table 2 IANA cipher-suite registry. -/
theorem registry_eq_fromId (v : BitVec 16) :
    Standards.Rfc9605.registry v = (CipherSuite.fromId v.toNat).map toStdSuite := by
  unfold Standards.Rfc9605.registry
  by_cases h1 : v = 0x0001#16
  · subst h1; rfl
  by_cases h2 : v = 0x0002#16
  · subst h2; rfl
  by_cases h3 : v = 0x0003#16
  · subst h3; rfl
  by_cases h4 : v = 0x0004#16
  · subst h4; rfl
  by_cases h5 : v = 0x0005#16
  · subst h5; rfl
  have hv1 : v.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hv2 : v.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  have hv3 : v.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
  have hv4 : v.toNat ≠ 4 := fun h => h4 (BitVec.eq_of_toNat_eq h)
  have hv5 : v.toNat ≠ 5 := fun h => h5 (BitVec.eq_of_toNat_eq h)
  have hlhs : ([AES_128_CTR_HMAC_SHA256_80, AES_128_CTR_HMAC_SHA256_64, AES_128_CTR_HMAC_SHA256_32,
      AES_128_GCM_SHA256_128, AES_256_GCM_SHA512_128].find? (·.cipher_suite = v)) = none := by
    simp only [List.find?_eq_none, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Ne.symm h1
    · exact Ne.symm h2
    · exact Ne.symm h3
    · exact Ne.symm h4
    · exact Ne.symm h5
  have hrhs : CipherSuite.fromId v.toNat = none := by
    unfold CipherSuite.fromId
    split <;> first | contradiction | rfl
  rw [hlhs, hrhs]
  rfl

/-! ## 3. Variable-length SFrame header codec (RFC 9605 Sections 4.2 and 4.3) -/

/-- `compactByteLen` agrees identically with `Standards.Rfc9605.minimum` on every 64-bit integer. -/
theorem compactByteLen_eq_minimum (x : BitVec 64) :
    compactByteLen x.toNat = Standards.Rfc9605.minimum x := by
  by_cases h0 : x.toNat = 0
  · simp [h0, compactByteLen, Standards.Rfc9605.minimum]
  · have hb := Standards.Rfc9605.minimum_bounds x
    have hm1 : 1 ≤ Standards.Rfc9605.minimum x := by
      unfold Standards.Rfc9605.minimum; omega
    have hhi : x.toNat < 256 ^ Standards.Rfc9605.minimum x := by
      rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact hb.1
    have hlo : 256 ^ (Standards.Rfc9605.minimum x - 1) ≤ x.toNat := by
      have h1 : 8 * (Standards.Rfc9605.minimum x - 1) ≤ x.toNat.log2 := by
        unfold Standards.Rfc9605.minimum; omega
      have h2 : 2 ^ (8 * (Standards.Rfc9605.minimum x - 1)) ≤ 2 ^ x.toNat.log2 :=
        Nat.pow_le_pow_right (by decide) h1
      have h3 : 2 ^ x.toNat.log2 ≤ x.toNat := Nat.log2_self_le h0
      have h4 : 256 ^ (Standards.Rfc9605.minimum x - 1) =
          2 ^ (8 * (Standards.Rfc9605.minimum x - 1)) := by
        rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]
      omega
    exact compactByteLen_eq_of_bounds hm1 hb.2 hlo hhi

/-- Exact equivalence of single-field compact header encoding (`encodeHeaderField` vs `compact`). -/
theorem encodeHeaderField_eq_compact (x : BitVec 64) :
    let (flag, val, bytes) := encodeHeaderField x.toNat
    let (sFlag, sField, sBytes) := Standards.Rfc9605.compact x
    (sFlag = 1#1 ↔ flag = true) ∧
      sField.toNat = val % 8 ∧
      toStdBytes bytes = sBytes := by
  simp only [encodeHeaderField, Standards.Rfc9605.compact]
  by_cases hx : x.toNat < 8
  · have hx7 : x.toNat ≤ 7 := by omega
    simp only [hx, hx7, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, iff_false]
    refine ⟨by decide, by simp [Nat.mod_eq_of_lt hx], rfl⟩
  · have hx7 : ¬ x.toNat ≤ 7 := by omega
    have hmin := compactByteLen_eq_minimum x
    have hmb := Standards.Rfc9605.minimum_bounds x
    have hm1 : 1 ≤ Standards.Rfc9605.minimum x := by unfold Standards.Rfc9605.minimum; omega
    simp only [hx, hx7, ↓reduceIte, ↓reduceDIte, iff_true]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [BitVec.toNat_ofNatLT, hmin]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [hmin, ← toStdFixedBytes_toList,
        toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian x.toNat _ hmb.1]

private theorem mul_two_pow_or_eq_add {a b n : ℕ} (hb : b < 2 ^ n) :
    (a * 2 ^ n) ||| b = a * 2 ^ n + b := by
  induction n generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ n ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_mod_right, Nat.mul_add_mod]
      simp
    | succ k =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_add_div (by decide : 0 < 2), ← Nat.testBit_or,
        ih (by rw [Nat.pow_succ] at hb; omega)]

private theorem configByte_toNat (X : BitVec 1) (K : BitVec 3) (Y : BitVec 1) (C : BitVec 3) :
    (X ++ K ++ Y ++ C).toNat = X.toNat * 128 + K.toNat * 16 + Y.toNat * 8 + C.toNat := by
  have h1 : X.toNat * 2 ^ 3 ||| K.toNat = X.toNat * 2 ^ 3 + K.toNat :=
    mul_two_pow_or_eq_add K.isLt
  have h2 : (X.toNat * 2 ^ 3 + K.toNat) * 2 ^ 1 ||| Y.toNat =
      (X.toNat * 2 ^ 3 + K.toNat) * 2 ^ 1 + Y.toNat :=
    mul_two_pow_or_eq_add Y.isLt
  have h3 : ((X.toNat * 2 ^ 3 + K.toNat) * 2 ^ 1 + Y.toNat) * 2 ^ 3 ||| C.toNat =
      ((X.toNat * 2 ^ 3 + K.toNat) * 2 ^ 1 + Y.toNat) * 2 ^ 3 + C.toNat :=
    mul_two_pow_or_eq_add C.isLt
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  rw [h1, h2, h3]
  omega

/-- Exact unconditional equivalence of RFC 9605 Section 4.3 SFrame header encoding. -/
theorem encodeHeader_eq_encode_sframe_header (CTR KID : BitVec 64) :
    toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩) =
      Standards.Rfc9605.encode_sframe_header CTR KID := by
  have hk := encodeHeaderField_eq_compact KID
  have hc := encodeHeaderField_eq_compact CTR
  unfold encodeHeader Standards.Rfc9605.encode_sframe_header
  rcases h1 : encodeHeaderField KID.toNat with ⟨xFlag, kVal, kBytes⟩
  rcases h2 : encodeHeaderField CTR.toNat with ⟨yFlag, cVal, cBytes⟩
  rcases h3 : Standards.Rfc9605.compact KID with ⟨X, K, sKID⟩
  rcases h4 : Standards.Rfc9605.compact CTR with ⟨Y, C, sCTR⟩
  simp only [h1, h3] at hk
  simp only [h2, h4] at hc
  simp only [toStdBytes_cons, toStdBytes_append, hk.2.2, hc.2.2, List.cons_append]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toStdByte_toNat, configByte_toNat, hk.2.1, hc.2.1]
  have hX : X.toNat = if xFlag then 1 else 0 := by
    cases xFlag
    · have : X ≠ 1#1 := by simpa using hk.1
      have hlt : X.toNat < 2 := X.isLt
      have hne : X.toNat ≠ 1 := fun h => this (BitVec.eq_of_toNat_eq h)
      simp; omega
    · have : X = 1#1 := hk.1.mpr rfl
      simp [this]
  have hY : Y.toNat = if yFlag then 1 else 0 := by
    cases yFlag
    · have : Y ≠ 1#1 := by simpa using hc.1
      have hlt : Y.toNat < 2 := Y.isLt
      have hne : Y.toNat ≠ 1 := fun h => this (BitVec.eq_of_toNat_eq h)
      simp; omega
    · have : Y = 1#1 := hc.1.mpr rfl
      simp [this]
  rw [hX, hY]
  cases xFlag <;> cases yFlag <;> simp <;> omega

/-- Header encoding equivalence phrased over `Cslib.Crypto.Protocols.SFrame.Header.Valid`. -/
theorem encodeHeader_eq_encode_sframe_header_of_valid {h : Header} (hv : h.Valid) :
    toStdBytes (encodeHeader h) =
      Standards.Rfc9605.encode_sframe_header (.ofNatLT h.ctr hv.2) (.ofNatLT h.kid hv.1) := by
  simpa using encodeHeader_eq_encode_sframe_header (.ofNatLT h.ctr hv.2) (.ofNatLT h.kid hv.1)

private theorem parse_compact_compact (x : BitVec 64) (tail : Standards.Bytes) :
    let (flag, field, bytes) := Standards.Rfc9605.compact x
    Standards.Rfc9605.parse_compact flag field (bytes ++ tail) = some (x, tail) := by
  dsimp only
  by_cases hx : x.toNat ≤ 7
  · have hc : Standards.Rfc9605.compact x = (0#1, .ofNatLT x.toNat (by omega), []) := by
      simp [Standards.Rfc9605.compact, hx]
    rw [hc]
    dsimp only
    unfold Standards.Rfc9605.parse_compact
    have h0 : (0#1 : BitVec 1) = 0 := rfl
    simp only [h0, ↓reduceIte, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]
  · have hmb := Standards.Rfc9605.minimum_bounds x
    have hm1 : 1 ≤ Standards.Rfc9605.minimum x := by unfold Standards.Rfc9605.minimum; omega
    have hc : Standards.Rfc9605.compact x =
        (1#1, .ofNatLT (Standards.Rfc9605.minimum x - 1) (by omega),
          (Standards.Rfc9605.encode_big_endian x.toNat (Standards.Rfc9605.minimum x) hmb.1).toList) := by
      simp [Standards.Rfc9605.compact, hx]
    rw [hc]
    dsimp only
    unfold Standards.Rfc9605.parse_compact
    have hne : (1#1 : BitVec 1) ≠ 0 := by decide
    have hlen : (BitVec.ofNatLT (Standards.Rfc9605.minimum x - 1) (by omega) : BitVec 3).toNat + 1 =
        Standards.Rfc9605.minimum x := by simp; omega
    have hle : (BitVec.ofNatLT (Standards.Rfc9605.minimum x - 1) (by omega) : BitVec 3).toNat + 1 ≤
        ((Standards.Rfc9605.encode_big_endian x.toNat (Standards.Rfc9605.minimum x) hmb.1).toList ++
          tail).length := by
      rw [hlen]
      simp
    simp only [hne, ↓reduceIte]
    rw [dite_eq_left hle]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have htake : (Standards.first ((BitVec.ofNatLT (Standards.Rfc9605.minimum x - 1) (by omega) : BitVec 3).toNat + 1)
          ((Standards.Rfc9605.encode_big_endian x.toNat (Standards.Rfc9605.minimum x) hmb.1).toList ++
            tail) hle).toList =
          (Standards.Rfc9605.encode_big_endian x.toNat (Standards.Rfc9605.minimum x) hmb.1).toList := by
        rw [Standards.toList_first, hlen]
        exact List.take_left' (by simp)
      rw [htake, ← toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian x.toNat _ hmb.1,
        toStdFixedBytes_toList, ← os2ip_eq_natOfBytesBE, os2ip_natToFixedBytesBE]
      have hpow : x.toNat < 256 ^ Standards.Rfc9605.minimum x := by
        rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact hmb.1
      rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt x.isLt]
    · rw [hlen]
      exact List.drop_left' (by simp)

private theorem configByte_extract (X : BitVec 1) (K : BitVec 3) (Y : BitVec 1) (C : BitVec 3) :
    (X ++ K ++ Y ++ C).extractLsb' 7 1 = X ∧
    (X ++ K ++ Y ++ C).extractLsb' 4 3 = K ∧
    (X ++ K ++ Y ++ C).extractLsb' 3 1 = Y ∧
    (X ++ K ++ Y ++ C).extractLsb' 0 3 = C := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    have := X.isLt; have := K.isLt; have := Y.isLt; have := C.isLt
    simp only [BitVec.extractLsb'_toNat, configByte_toNat, Nat.shiftRight_eq_div_pow]
    omega

/-- On any canonically encoded RFC 9605 header followed by ciphertext `rest`, `parse_ciphertext`
recovers the exact `(KID, CTR, header, ciphertext)` tuple. -/
theorem parse_ciphertext_encode_sframe_header_append (CTR KID : BitVec 64)
    (rest : Standards.Bytes) :
    Standards.Rfc9605.parse_ciphertext
      (Standards.Rfc9605.encode_sframe_header CTR KID ++ rest) =
      some (KID, CTR, Standards.Rfc9605.encode_sframe_header CTR KID, rest) := by
  unfold Standards.Rfc9605.encode_sframe_header
  have hk := parse_compact_compact KID
  have hc := parse_compact_compact CTR
  rcases h1 : Standards.Rfc9605.compact KID with ⟨X, K, sKID⟩
  rcases h2 : Standards.Rfc9605.compact CTR with ⟨Y, C, sCTR⟩
  simp only [h1] at hk
  simp only [h2] at hc
  simp only [List.cons_append, List.append_assoc, Standards.Rfc9605.parse_ciphertext]
  obtain ⟨hX, hK, hY, hC⟩ := configByte_extract X K Y C
  simp only [hX, hK, hY, hC, hk (sCTR ++ rest), hc rest, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  congr 1
  simp only [Standards.toList_first, List.length_append]
  have hsub : sKID.length + (sCTR.length + rest.length) - rest.length = (sKID ++ sCTR).length := by
    simp; omega
  rw [hsub, ← List.append_assoc, List.take_left]

/-- Exact equivalence of `parseHeader` and `Standards.Rfc9605.parse_ciphertext` on every valid
canonical SFrame header prefix. -/
theorem parseHeader_equiv_parse_ciphertext_on_canonical {h : Header} (hv : h.Valid)
    (rest : List Cslib.Crypto.Byte) :
    parseHeader (encodeHeader h ++ rest) = some (h, rest) ∧
      Standards.Rfc9605.parse_ciphertext (toStdBytes (encodeHeader h ++ rest)) =
        some (.ofNatLT h.kid hv.1, .ofNatLT h.ctr hv.2,
          toStdBytes (encodeHeader h), toStdBytes rest) := by
  refine ⟨parseHeader_encodeHeader_append hv rest, ?_⟩
  rw [toStdBytes_append, encodeHeader_eq_encode_sframe_header_of_valid hv]
  exact parse_ciphertext_encode_sframe_header_append _ _ (toStdBytes rest)

/-- Whenever `parseHeader bs = some (h, rest)`, `Standards.Rfc9605.parse_ciphertext` produces the
exact matching `(KID, CTR, encodeHeader h, rest)` tuple. -/
theorem parseHeader_eq_some_imp_parse_ciphertext {bs rest : List Cslib.Crypto.Byte} {h : Header}
    (hp : parseHeader bs = some (h, rest)) :
    ∃ hv : h.Valid,
      Standards.Rfc9605.parse_ciphertext (toStdBytes bs) =
        some (.ofNatLT h.kid hv.1, .ofNatLT h.ctr hv.2,
          toStdBytes (encodeHeader h), toStdBytes rest) := by
  obtain ⟨hv, hbs⟩ := parseHeader_eq_some_imp hp
  exact ⟨hv, by rw [hbs]; exact (parseHeader_equiv_parse_ciphertext_on_canonical hv rest).2⟩

/-! ## 4. Key derivation and HKDF labels (RFC 9605 Section 4.4.2) -/

/-- Exact equivalence of RFC 9605 Section 4.4.2 key derivation labels. -/
theorem sframeKeyLabel_eq_std (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite) (KID : BitVec 64) :
    (sframeKeyLabel suite KID.toNat).map toStdBytes =
      some (Standards.Rfc8032.ascii "SFrame 1.0 Secret key " ++
        (Standards.bytesBE (n := 8) KID).toList ++
        (Standards.bytesBE (n := 2) (toStdSuite suite).cipher_suite).toList) := by
  unfold sframeKeyLabel
  have hkid : KID.toNat < 256 ^ 8 := by
    have := KID.isLt; omega
  have hsid : suite.suiteId < 256 ^ 2 := suite.suiteId_lt
  rw [i2osp_eq_natToFixedBytesBE hkid, i2osp_eq_natToFixedBytesBE hsid]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    toStdBytes_append, toStdBytes_asciiBytes, ← toStdFixedBytes_toList,
    toStdFixedBytes_natToFixedBytesBE]
  have hk_bv : BitVec.ofNat (8 * 8) KID.toNat = KID :=
    BitVec.eq_of_toNat_eq (by simp)
  have hs_bv : BitVec.ofNat (8 * 2) suite.suiteId = (toStdSuite suite).cipher_suite :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, toStdSuite_cipher_suite_toNat]
      exact Nat.mod_eq_of_lt suite.suiteId_lt)
  rw [hk_bv, hs_bv]

/-- Exact equivalence of RFC 9605 Section 4.4.2 salt derivation labels. -/
theorem sframeSaltLabel_eq_std (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite)
    (KID : BitVec 64) :
    (sframeSaltLabel suite KID.toNat).map toStdBytes =
      some (Standards.Rfc8032.ascii "SFrame 1.0 Secret salt " ++
        (Standards.bytesBE (n := 8) KID).toList ++
        (Standards.bytesBE (n := 2) (toStdSuite suite).cipher_suite).toList) := by
  unfold sframeSaltLabel
  have hkid : KID.toNat < 256 ^ 8 := by
    have := KID.isLt; omega
  have hsid : suite.suiteId < 256 ^ 2 := suite.suiteId_lt
  rw [i2osp_eq_natToFixedBytesBE hkid, i2osp_eq_natToFixedBytesBE hsid]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    toStdBytes_append, toStdBytes_asciiBytes, ← toStdFixedBytes_toList,
    toStdFixedBytes_natToFixedBytesBE]
  have hk_bv : BitVec.ofNat (8 * 8) KID.toNat = KID :=
    BitVec.eq_of_toNat_eq (by simp)
  have hs_bv : BitVec.ofNat (8 * 2) suite.suiteId = (toStdSuite suite).cipher_suite :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, toStdSuite_cipher_suite_toNat]
      exact Nat.mod_eq_of_lt suite.suiteId_lt)
  rw [hk_bv, hs_bv]

/-- Exact equivalence of the RFC 9605 Section 5.1 ratchet label. -/
theorem sframeRatchetLabel_eq_std :
    toStdBytes sframeRatchetLabel = Standards.Rfc8032.ascii "SFrame 1.0 Ratchet" :=
  toStdBytes_asciiBytes "SFrame 1.0 Ratchet"

/-! ### Primitive equivalence interfaces (compositional parameterization) -/

/-- Agreement hypothesis for RFC 5869 `HKDF-Extract` and `HKDF-Expand` on a given SFrame suite's
hash function (`SHA-256` for suites `0x0001..0x0004`, `SHA-512` for suite `0x0005`). -/
structure HkdfSuiteAgrees (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite) : Prop where
  extract_eq :
    ∀ (salt ikm : List Cslib.Crypto.Byte)
      (h : salt.length < (toStdSuite suite).Hash.max ∧
        (toStdSuite suite).Hash.B + ikm.length < (toStdSuite suite).Hash.max),
      toStdBytes (suiteHkdfExtract suite salt ikm) =
        (Standards.Rfc5869.HKDF_Extract (toStdSuite suite).Hash
          (toStdBytes salt) (toStdBytes ikm) (by simpa using h)).toList
  expand_eq :
    ∀ (prk info : List Cslib.Crypto.Byte) (L : ℕ)
      (hL : (toStdSuite suite).Hash.L ≤ prk.length ∧ L ≤ 255 * (toStdSuite suite).Hash.L)
      (h : prk.length < (toStdSuite suite).Hash.max ∧
        (toStdSuite suite).Hash.B + (toStdSuite suite).Hash.L + info.length + 1 <
          (toStdSuite suite).Hash.max),
      (suiteHkdfExpand suite prk info L).map toStdBytes =
        some (Standards.Rfc5869.HKDF_Expand (toStdSuite suite).Hash
          (toStdBytes prk) (toStdBytes info) L (by simpa using hL) (by simpa using h)).toList

/-- Agreement hypothesis for RFC 2104 `HMAC-SHA-256`. -/
def HmacSha256Agrees : Prop :=
  ∀ (key msg : List Cslib.Crypto.Byte)
    (h : key.length < Standards.Fips180.SHA256.bytes.max ∧
      Standards.Fips180.SHA256.bytes.B + msg.length < Standards.Fips180.SHA256.bytes.max),
    toStdBytes (hmacSHA256Bytes key msg) =
      (Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes
        (toStdBytes key) (toStdBytes msg) (by simpa using h)).toList

/-- Agreement hypothesis for FIPS 197 `AES-128` block encryption. -/
def Aes128Agrees : Prop :=
  ∀ (key block : FixedBytes 16),
    toStdFixedBytes (aes128Encrypt key block) =
      Standards.Fips197.AES_128 (toStdFixedBytes block) (toStdFixedBytes key)

/-- Build `HkdfSuiteAgrees` for any SHA-256 SFrame suite (`0x0001..0x0004`) from concrete
SHA-256 HKDF-Extract and HKDF-Expand equivalence theorems. -/
theorem hkdfSuiteAgrees_of_sha256 {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hsha : suite.usesSHA512 = false)
    (hext : ∀ (salt ikm : List Cslib.Crypto.Byte)
      (h : salt.length < Standards.Fips180.SHA256.bytes.max ∧
        Standards.Fips180.SHA256.bytes.B + ikm.length < Standards.Fips180.SHA256.bytes.max),
      toStdBytes (hkdfExtractSHA256 salt ikm) =
        (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA256.bytes
          (toStdBytes salt) (toStdBytes ikm) (by simpa using h)).toList)
    (hexp : ∀ (prk info : List Cslib.Crypto.Byte) (L : ℕ)
      (hL : Standards.Fips180.SHA256.bytes.L ≤ prk.length ∧
        L ≤ 255 * Standards.Fips180.SHA256.bytes.L)
      (h : prk.length < Standards.Fips180.SHA256.bytes.max ∧
        Standards.Fips180.SHA256.bytes.B + Standards.Fips180.SHA256.bytes.L + info.length + 1 <
          Standards.Fips180.SHA256.bytes.max),
      (hkdfExpandSHA256 prk info L).map toStdBytes =
        some (Standards.Rfc5869.HKDF_Expand Standards.Fips180.SHA256.bytes
          (toStdBytes prk) (toStdBytes info) L (by simpa using hL) (by simpa using h)).toList) :
    HkdfSuiteAgrees suite := by
  cases suite with
  | aes128CtrHmacSha256_80 | aes128CtrHmacSha256_64 | aes128CtrHmacSha256_32 | aes128GcmSha256_128 =>
    exact ⟨fun salt ikm h => hext salt ikm h, fun prk info L hL h => hexp prk info L hL h⟩
  | aes256GcmSha512_128 => simp [CipherSuite.usesSHA512] at hsha

/-- Build `HkdfSuiteAgrees` for `AES_256_GCM_SHA512_128` (`0x0005`) from concrete SHA-512
HKDF-Extract and HKDF-Expand equivalence theorems. -/
theorem hkdfSuiteAgrees_of_sha512
    (hext : ∀ (salt ikm : List Cslib.Crypto.Byte)
      (h : salt.length < Standards.Fips180.SHA512.bytes.max ∧
        Standards.Fips180.SHA512.bytes.B + ikm.length < Standards.Fips180.SHA512.bytes.max),
      toStdBytes (hkdfExtractSHA512 salt ikm) =
        (Standards.Rfc5869.HKDF_Extract Standards.Fips180.SHA512.bytes
          (toStdBytes salt) (toStdBytes ikm) (by simpa using h)).toList)
    (hexp : ∀ (prk info : List Cslib.Crypto.Byte) (L : ℕ)
      (hL : Standards.Fips180.SHA512.bytes.L ≤ prk.length ∧
        L ≤ 255 * Standards.Fips180.SHA512.bytes.L)
      (h : prk.length < Standards.Fips180.SHA512.bytes.max ∧
        Standards.Fips180.SHA512.bytes.B + Standards.Fips180.SHA512.bytes.L + info.length + 1 <
          Standards.Fips180.SHA512.bytes.max),
      (hkdfExpandSHA512 prk info L).map toStdBytes =
        some (Standards.Rfc5869.HKDF_Expand Standards.Fips180.SHA512.bytes
          (toStdBytes prk) (toStdBytes info) L (by simpa using hL) (by simpa using h)).toList) :
    HkdfSuiteAgrees .aes256GcmSha512_128 :=
  ⟨fun salt ikm h => hext salt ikm h, fun prk info L hL h => hexp prk info L hL h⟩

private theorem hkdfExpand_toList_congr (H : Standards.Hash)
    {prk₁ prk₂ info₁ info₂ : Standards.Bytes} {L₁ L₂ : ℕ}
    (hprk : prk₁ = prk₂) (hinfo : info₁ = info₂) (hL : L₁ = L₂)
    (h1 : H.L ≤ prk₁.length ∧ L₁ ≤ 255 * H.L)
    (h2 : prk₁.length < H.max ∧ H.B + H.L + info₁.length + 1 < H.max)
    (h1' : H.L ≤ prk₂.length ∧ L₂ ≤ 255 * H.L)
    (h2' : prk₂.length < H.max ∧ H.B + H.L + info₂.length + 1 < H.max) :
    (Standards.Rfc5869.HKDF_Expand H prk₁ info₁ L₁ h1 h2).toList =
      (Standards.Rfc5869.HKDF_Expand H prk₂ info₂ L₂ h1' h2').toList := by
  subst hprk; subst hinfo; subst hL; rfl

/-- Equivalence of `deriveSecret` (`HKDF-Extract("", base_key)`). -/
theorem deriveSecret_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hHkdf : HkdfSuiteAgrees suite) (baseKey : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max) :
    toStdBytes (deriveSecret suite baseKey) =
      (Standards.Rfc5869.HKDF_Extract (toStdSuite suite).Hash [] (toStdBytes baseKey)
        (by have := (toStdSuite suite).Hash.sizes; simp; omega)).toList := by
  have h0 : (0 : ℕ) < (toStdSuite suite).Hash.max := by
    have := (toStdSuite suite).Hash.sizes; omega
  exact hHkdf.extract_eq [] baseKey ⟨h0, hBase⟩

/-- Exact equivalence of RFC 9605 Section 4.4.2 `deriveKeySalt` vs
`Standards.Rfc9605.derive_key_salt` across all five cipher suites. -/
theorem deriveKeySalt_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hHkdf : HkdfSuiteAgrees suite) (KID : BitVec 64) (baseKey : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max) :
    let stdBase : Standards.Rfc9605.BaseKey (toStdSuite suite) :=
      ⟨toStdBytes baseKey, by simpa using hBase⟩
    let (stdKey, stdSalt) := Standards.Rfc9605.derive_key_salt (toStdSuite suite) KID stdBase
    deriveKeySalt suite KID.toNat baseKey =
      some { key := ofStdBytes stdKey.toList, salt := ofStdBytes stdSalt.toList } := by
  intro stdBase
  have hkl_opt := sframeKeyLabel_eq_std suite KID
  have hsl_opt := sframeSaltLabel_eq_std suite KID
  obtain ⟨kl, hkl, hkl_std⟩ := Option.map_eq_some_iff.mp hkl_opt
  obtain ⟨sl, hsl, hsl_std⟩ := Option.map_eq_some_iff.mp hsl_opt
  have hsec := deriveSecret_eq_std hHkdf baseKey hBase
  have hsz := (toStdSuite suite).sizes
  have hhs := (toStdSuite suite).Hash.sizes
  have hsec_len : (deriveSecret suite baseKey).length = (toStdSuite suite).Hash.L := by
    rw [length_deriveSecret, ← toStdSuite_Nh]
  have hkl_len : kl.length = 32 := length_sframeKeyLabel hkl
  have hsl_len : sl.length = 33 := length_sframeSaltLabel hsl
  have hexp_k := hHkdf.expand_eq (deriveSecret suite baseKey) kl suite.keyLen
    ⟨by omega, by rw [← toStdSuite_Nk]; exact hsz.2.1⟩
    ⟨by omega, by omega⟩
  have hexp_s := hHkdf.expand_eq (deriveSecret suite baseKey) sl suite.nonceLen
    ⟨by omega, by rw [← toStdSuite_Nn]; exact hsz.2.2.1⟩
    ⟨by omega, by omega⟩
  obtain ⟨key, hkey, hkey_std⟩ := Option.map_eq_some_iff.mp hexp_k
  obtain ⟨salt, hsalt, hsalt_std⟩ := Option.map_eq_some_iff.mp hexp_s
  simp only [deriveKeySalt, Option.bind_eq_bind, hkl, hsl, hkey, hsalt, Option.bind_some,
    Option.pure_def, Option.some.injEq, KeyMaterial.mk.injEq]
  constructor
  · apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, hkey_std]
    unfold Standards.Rfc9605.derive_key_salt
    dsimp only
    exact hkdfExpand_toList_congr _ hsec hkl_std (toStdSuite_Nk suite).symm _ _ _ _
  · apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, hsalt_std]
    unfold Standards.Rfc9605.derive_key_salt
    dsimp only
    exact hkdfExpand_toList_congr _ hsec hsl_std (toStdSuite_Nn suite).symm _ _ _ _

/-! ## 5. Salt-XOR counter nonce and AAD framing (RFC 9605 Sections 4.4.3–4.4.4, Erratum 8321) -/

/-- Exact equivalence of RFC 9605 Section 4.4.3 (with Erratum 8321) nonce derivation
`xor(sframe_salt, encode_big_endian(CTR, Nn))`. -/
theorem deriveNonce_eq_std (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite)
    (salt : Vector Standards.Byte (toStdSuite suite).AEAD.Nn) (CTR : BitVec 64) :
    (deriveNonce suite.nonceLen (ofStdBytes salt.toList) CTR.toNat).map toStdBytes =
      some (salt ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat (toStdSuite suite).AEAD.Nn
        (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR)).toList := by
  have hNn : suite.nonceLen = (toStdSuite suite).AEAD.Nn := (toStdSuite_Nn suite).symm
  have hctr := Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR
  have hctr256 : CTR.toNat < 256 ^ suite.nonceLen := by
    rw [hNn, show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact hctr
  unfold deriveNonce
  rw [i2osp_eq_natToFixedBytesBE hctr256, Option.map_some, Option.map_some]
  congr 1
  set ctrVec := Standards.Rfc9605.encode_big_endian CTR.toNat (toStdSuite suite).AEAD.Nn hctr
  have hbytes : (natToFixedBytesBE suite.nonceLen CTR.toNat).toList = ofStdBytes ctrVec.toList := by
    apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, ← toStdFixedBytes_toList]
    have hnat : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (h : CTR.toNat < 2 ^ (8 * n₂)),
        (toStdFixedBytes (natToFixedBytesBE n₁ CTR.toNat)).toList =
          (Standards.Rfc9605.encode_big_endian CTR.toNat n₂ h).toList := by
      rintro n _ rfl h
      exact congrArg Vector.toList (toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian CTR.toNat n h)
    exact hnat suite.nonceLen (toStdSuite suite).AEAD.Nn hNn hctr
  rw [hbytes]
  exact toStdBytes_xorBytes_vec salt ctrVec

/-- Exact equivalence of RFC 9605 Section 4.4.3 AAD framing `header ++ metadata`. -/
theorem frameAAD_eq_std (header metadata : List Cslib.Crypto.Byte) :
    toStdBytes (frameAAD header metadata) = toStdBytes header ++ toStdBytes metadata :=
  toStdBytes_append header metadata

/-! ## 6. Compound AEAD: AES-128-CTR + HMAC-SHA-256 (RFC 9605 Section 4.5.1, Erratum 8565) -/

/-- Exact equivalence of `deriveCtrHmacSubkeys` vs `Standards.Rfc9605.Compound.derive_subkeys`. -/
theorem deriveCtrHmacSubkeys_eq_std (sframeKey : Vector Standards.Byte (16 + 32)) :
    deriveCtrHmacSubkeys (ofStdBytes sframeKey.toList) =
      (ofStdBytes (Standards.Rfc9605.Compound.derive_subkeys Standards.Fips180.SHA256.bytes sframeKey).1.toList,
       ofStdBytes (Standards.Rfc9605.Compound.derive_subkeys Standards.Fips180.SHA256.bytes sframeKey).2.toList) := by
  simp only [deriveCtrHmacSubkeys, Standards.Rfc9605.Compound.derive_subkeys, Standards.toList_first,
    ofStdBytes_take, ofStdBytes_drop, Prod.mk.injEq, true_and]
  rw [List.take_of_length_le (by simp)]

/-- Exact equivalence of `ctrHmacAuthData` vs the `auth_data` construction in
`Standards.Rfc9605.Compound.compute_tag`. -/
theorem ctrHmacAuthData_eq_std (tagLen : ℕ) (nonce : Vector Standards.Byte 12)
    (aad ct : List Cslib.Crypto.Byte)
    (ha : aad.length < 2 ^ 64) (hc : ct.length < 2 ^ 64) (ht : tagLen < 2 ^ 64) :
    (ctrHmacAuthData tagLen (ofStdBytes nonce.toList) aad ct).map toStdBytes =
      some ((Standards.Rfc9605.encode_big_endian aad.length 8 ha ++
        Standards.Rfc9605.encode_big_endian ct.length 8 hc ++
        Standards.Rfc9605.encode_big_endian tagLen 8 ht ++ nonce).toList ++
        toStdBytes aad ++ toStdBytes ct) := by
  have ha256 : aad.length < 256 ^ 8 := by omega
  have hc256 : ct.length < 256 ^ 8 := by omega
  have ht256 : tagLen < 256 ^ 8 := by omega
  unfold ctrHmacAuthData
  rw [i2osp_eq_natToFixedBytesBE ha256, i2osp_eq_natToFixedBytesBE hc256,
    i2osp_eq_natToFixedBytesBE ht256]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    toStdBytes_append, toStdBytes_ofStdBytes, ← toStdFixedBytes_toList, Vector.toList_append,
    List.append_assoc]
  rw [toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian aad.length 8 ha,
    toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian ct.length 8 hc,
    toStdFixedBytes_natToFixedBytesBE_eq_encode_big_endian tagLen 8 ht]

/-- Exact equivalence of `computeCtrHmacTag` vs `Standards.Rfc9605.Compound.compute_tag`. -/
theorem computeCtrHmacTag_eq_std (hHmac : HmacSha256Agrees) (tagLen : ℕ)
    (authKey : Vector Standards.Byte 32) (nonce : Vector Standards.Byte 12)
    (aad ct : List Cslib.Crypto.Byte)
    (hLen : Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
      tagLen aad.length ct.length) :
    (computeCtrHmacTag tagLen (ofStdBytes authKey.toList) (ofStdBytes nonce.toList) aad ct).map
        toStdBytes =
      some (Standards.Rfc9605.Compound.compute_tag Standards.Fips180.SHA256.bytes tagLen
        authKey nonce (toStdBytes aad) (toStdBytes ct) (by simpa using hLen)).toList := by
  unfold computeCtrHmacTag
  have had_opt := ctrHmacAuthData_eq_std tagLen nonce aad ct hLen.1 hLen.2.1 hLen.2.2.1
  obtain ⟨ad, had, had_std⟩ := Option.map_eq_some_iff.mp had_opt
  rw [had, Option.map_some, Option.map_some]
  congr 1
  have had_len : ad.length = 8 + 8 + 8 + 12 + aad.length + ct.length := by
    have := congrArg List.length had_std
    simp only [toStdBytes_length, List.length_append, Vector.length_toList] at this
    omega
  have hkey_max : (ofStdBytes authKey.toList).length < Standards.Fips180.SHA256.bytes.max := by
    simp
  have had_max : Standards.Fips180.SHA256.bytes.B + ad.length <
      Standards.Fips180.SHA256.bytes.max := by
    rw [had_len]
    exact hLen.2.2.2.1
  rw [toStdBytes_take, hHmac (ofStdBytes authKey.toList) ad ⟨hkey_max, had_max⟩]
  simp only [Standards.Rfc9605.Compound.compute_tag, Standards.Rfc9605.Compound.truncate,
    Standards.toList_first, toStdBytes_length]
  have hhmac_congr : ∀ {k₁ k₂ m₁ m₂ : Standards.Bytes} (hk : k₁ = k₂) (hm : m₁ = m₂) h₁ h₂,
      Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes k₁ m₁ h₁ =
        Standards.Rfc2104.HMAC Standards.Fips180.SHA256.bytes k₂ m₂ h₂ := by
    rintro k _ m _ rfl rfl _ _; rfl
  rw [hhmac_congr (toStdBytes_ofStdBytes authKey.toList) had_std]

/-! ### AES-128-CTR mode equivalence (RFC 9605 Section 4.5.1 / NIST SP 800-38A Section 6.5) -/

private theorem incrementLSB_32_nonce_ctr (nonce : Vector Standards.Byte 12) (i : ℕ) :
    Standards.Sp80038a.incrementLSB 32
      (Standards.first 128
        (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 i)).toList)
        (by simp)) =
      Standards.first 128
        (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (i + 1))).toList)
        (by simp) := by
  have hsplit (j : ℕ) :
      Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 j)).toList =
        Standards.bitsOfBytesMsb nonce.toList ++ (Standards.bitsMsb (BitVec.ofNat 32 j)).toList := by
    rw [Vector.toList_append, Standards.bitsOfBytesMsb_append, Standards.bitsOfBytesMsb_bytesBE]
  have hfirst (j : ℕ) :
      (Standards.first 128
        (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 j)).toList)
        (by simp)).toList =
        Standards.bitsOfBytesMsb nonce.toList ++ (Standards.bitsMsb (BitVec.ofNat 32 j)).toList := by
    rw [Standards.toList_first, List.take_of_length_le (by simp), hsplit j]
  have hmsb :
      (Standards.MSB 96
        (Standards.first 128
          (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 i)).toList)
          (by simp)).toList (by simp)).toList =
        Standards.bitsOfBytesMsb nonce.toList := by
    rw [Standards.MSB, Standards.toList_first, hfirst i, List.take_left' (by simp)]
  have hlsb :
      (Standards.LSB 32
        (Standards.first 128
          (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 i)).toList)
          (by simp)).toList (by simp)) =
        Standards.bitsMsb (BitVec.ofNat 32 i) := by
    apply Vector.toList_inj.1
    rw [Standards.LSB, Standards.toList_first, hfirst i]
    have hlen' : (Standards.bitsOfBytesMsb nonce.toList ++
        (Standards.bitsMsb (BitVec.ofNat 32 i)).toList).length = 128 := by simp
    rw [hlen']
    have hdrop : (Standards.bitsOfBytesMsb nonce.toList ++
        (Standards.bitsMsb (BitVec.ofNat 32 i)).toList).drop (128 - 32) =
        (Standards.bitsMsb (BitVec.ofNat 32 i)).toList :=
      List.drop_left' (by simp)
    rw [hdrop, List.take_of_length_le (by simp)]
  have hinc : Standards.Sp80038a.increment (Standards.bitsMsb (BitVec.ofNat 32 i)) =
      Standards.bitsMsb (BitVec.ofNat 32 (i + 1)) := by
    unfold Standards.Sp80038a.increment Standards.binary
    have hint : Standards.int (Standards.bitsMsb (BitVec.ofNat 32 i)).toList = i % 2 ^ 32 := by
      simp only [Standards.int, Standards.natOfBitsMsb, Standards.bitsMsb, Vector.toList_reverse,
        List.reverse_reverse, Standards.natOfBitsLsb_bitsLsb, BitVec.toNat_ofNat]
    refine congrArg Standards.bitsMsb (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNatLT, BitVec.toNat_ofNat, Standards.val_mod, hint]
    rw [← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  apply Vector.toList_inj.1
  rw [Standards.Sp80038a.incrementLSB, Vector.toList_cast, Vector.toList_append,
    hmsb, hlsb, hinc, hfirst (i + 1)]

private theorem iterate_incrementLSB_32_nonce_ctr (nonce : Vector Standards.Byte 12) (i : ℕ) :
    Nat.iterate (Standards.Sp80038a.incrementLSB 32 ·) i
      (Standards.first 128
        (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) 0x00000000).toList)
        (by simp)) =
      Standards.first 128
        (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 i)).toList)
        (by simp) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.iterate, ih]
    exact incrementLSB_32_nonce_ctr nonce i

private theorem natToFixedBytesBE_nonce_ctr (nonce : Vector Standards.Byte 12) {i : ℕ}
    (hi : i < 2 ^ 32) :
    toStdFixedBytes (natToFixedBytesBE 16 (os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + i)) =
      nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 i) := by
  have hlt256 : os2ip (ofStdBytes nonce.toList) < 256 ^ 12 := by
    have := os2ip_lt_pow (ofStdBytes nonce.toList)
    simpa only [ofStdBytes_length, Vector.length_toList] using this
  have hnonce_lt : os2ip (ofStdBytes nonce.toList) < 2 ^ 96 := by
    rw [show (2 ^ 96 : ℕ) = 256 ^ 12 by decide]; exact hlt256
  have htotal : os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + i < 2 ^ 128 := by
    have h1 : (os2ip (ofStdBytes nonce.toList) + 1) * 2 ^ 32 ≤ 2 ^ 96 * 2 ^ 32 :=
      Nat.mul_le_mul_right _ hnonce_lt
    have h2 : 2 ^ 96 * 2 ^ 32 = 2 ^ 128 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul, h2] at h1
    omega
  apply Vector.toList_inj.1
  rw [toStdFixedBytes_natToFixedBytesBE, Vector.toList_append]
  have hbits : Standards.bitsOfBytesMsb
      (Standards.bytesBE (BitVec.ofNat (8 * 16) (os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + i))).toList =
      Standards.bitsOfBytesMsb (nonce.toList ++ (Standards.bytesBE (n := 4) (BitVec.ofNat 32 i)).toList) := by
    rw [Standards.bitsOfBytesMsb_bytesBE, Standards.bitsOfBytesMsb_append,
      Standards.bitsOfBytesMsb_bytesBE]
    have hnonce_be : nonce = Standards.bytesBE (BitVec.ofNat (8 * 12) (os2ip (ofStdBytes nonce.toList))) := by
      have h1 := i2osp_os2ip (ofStdBytes nonce.toList)
      have hlen : (ofStdBytes nonce.toList).length = 12 := by simp
      rw [hlen] at h1
      have h2 := i2osp_eq_natToFixedBytesBE hlt256
      have h3 : (natToFixedBytesBE 12 (os2ip (ofStdBytes nonce.toList))).toList =
          ofStdBytes nonce.toList := Option.some.inj (h2.symm.trans h1)
      apply Vector.toList_inj.1
      rw [← toStdFixedBytes_natToFixedBytesBE, toStdFixedBytes_toList, h3, toStdBytes_ofStdBytes]
    have hnonce_bits : Standards.bitsOfBytesMsb nonce.toList =
        (Standards.bitsMsb (BitVec.ofNat (8 * 12) (os2ip (ofStdBytes nonce.toList)))).toList := by
      conv_lhs => rw [hnonce_be]
      exact Standards.bitsOfBytesMsb_bytesBE _
    rw [hnonce_bits, ← Vector.toList_append, ← Standards.bitsMsb_append]
    refine congrArg (fun v : BitVec 128 => (Standards.bitsMsb v).toList) (BitVec.eq_of_toNat_eq ?_)
    have htotal' : os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + i < 2 ^ (8 * 16) := htotal
    have hnonce_lt' : os2ip (ofStdBytes nonce.toList) < 2 ^ (8 * 12) := hnonce_lt
    rw [BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htotal', Nat.mod_eq_of_lt hnonce_lt', Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq]
    exact (mul_two_pow_or_eq_add hi).symm
  exact Standards.bitsOfBytesMsb_inj hbits

private theorem getElem_flatMap_range_fixedBytes (k : ℕ) (f : ℕ → FixedBytes 16) (idx : ℕ)
    (hidx : idx < k * 16) :
    ((List.range k).flatMap fun i => (f i).toList)[idx]'(by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, hidx]) =
    f (idx / 16) ⟨idx % 16, Nat.mod_lt _ (by decide)⟩ := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
    have heq : ((List.range (k + 1)).flatMap fun i => (f i).toList) =
        ((List.range k).flatMap fun i => (f i).toList) ++ (f k).toList := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range k).flatMap fun i => (f i).toList).length = k * 16 := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    rw [List.getElem_of_eq heq]
    rw [List.getElem_append]
    split
    next hlt =>
      rw [hlen] at hlt
      exact ih idx hlt
    next hge =>
      rw [hlen] at hge
      have hd : idx / 16 = k := by omega
      have hm : idx % 16 = idx - k * 16 := by omega
      simp only [FixedBytes.toList, List.getElem_ofFn, hd, hm]
      congr 1
      exact Fin.ext (by simp)

private theorem getElem_aes128CtrKeystream (encKey : FixedBytes 16) (nonce : List Cslib.Crypto.Byte)
    {numBytes j : ℕ} (hj : j < numBytes) :
    (aes128CtrKeystream encKey nonce numBytes)[j]'(by simp [hj]) =
      aes128Encrypt encKey (natToFixedBytesBE 16 (os2ip nonce * 2 ^ 32 + j / 16))
        ⟨j % 16, Nat.mod_lt _ (by decide)⟩ := by
  unfold aes128CtrKeystream
  simp only [List.getElem_take]
  exact getElem_flatMap_range_fixedBytes (numBytes ⌈/⌉ 16)
    (fun i => aes128Encrypt encKey (natToFixedBytesBE 16 (os2ip nonce * 2 ^ 32 + i)))
    j (by have := Nat.le_ceilDiv_mul (a := numBytes) (by decide : 0 < 16); omega)

/-- Exact equivalence of `aes128CtrCrypt` vs `Standards.Rfc9605.Compound.AES_CTR.Encrypt`
for every message up to `16 * 2^32` bytes (`2^32` counter blocks). -/
theorem aes128CtrCrypt_eq_std_encrypt (hAes : Aes128Agrees)
    (encKey : FixedBytes 16) (nonce : Vector Standards.Byte 12) (data : List Cslib.Crypto.Byte)
    (hlen : Standards.Rfc9605.Compound.AES_CTR.Length data.length) :
    toStdBytes (aes128CtrCrypt encKey (ofStdBytes nonce.toList) data) =
      (Standards.Rfc9605.Compound.AES_CTR.Encrypt Standards.Fips197.AES_128
        (toStdFixedBytes encKey) (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
        (toStdBytes data) (by simpa using hlen)).toList := by
  by_cases hnil : data = []
  · subst hnil
    simp [aes128CtrCrypt, Standards.Rfc9605.Compound.AES_CTR.Encrypt]
  · have hdata_pos : 1 ≤ data.length := List.length_pos_of_ne_nil hnil
    have hpos : 1 ≤ (Standards.bitsOfBytesMsb (toStdBytes data)).length := by
      simp only [Standards.length_bitsOfBytesMsb, toStdBytes_length]; omega
    apply Standards.bitsOfBytesMsb_inj
    unfold Standards.Rfc9605.Compound.AES_CTR.Encrypt
    dsimp only
    rw [dite_eq_left hpos, Standards.bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]
    have hlen_l : (Standards.bitsOfBytesMsb
        (toStdBytes (aes128CtrCrypt encKey (ofStdBytes nonce.toList) data))).length =
        8 * data.length := by
      simp
    have hcr := Standards.Sp80038a.count_rest 128 hpos
    have hbit_len : (Standards.bitsOfBytesMsb (toStdBytes data)).length = 8 * data.length := by
      simp
    have hlen_r : (Standards.Sp80038a.CTR_Encryption
        (Standards.onBits (Standards.Fips197.AES_128 · (toStdFixedBytes encKey)))
        (Standards.Rfc9605.Compound.counterBlocks (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
          (Standards.bitsOfBytesMsb (toStdBytes data)).length hpos)
        (Standards.Sp80038a.Blocks.ofBits 128 (Standards.bitsOfBytesMsb (toStdBytes data)) hpos)).toBits.toList.length =
        8 * data.length := by
      simp only [Vector.length_toList]
      have h1 := hcr.1
      omega
    refine List.ext_getElem (by omega) fun k hk _ => ?_
    have hk8 : k / 8 < data.length := by rw [hlen_l] at hk; omega
    have hk128 : k / 128 < 2 ^ 32 := by
      have : data.length ≤ 16 * 2 ^ 32 := hlen
      rw [hlen_l] at hk
      omega
    have hk_count : k / 128 < Standards.Sp80038a.count (Standards.bitsOfBytesMsb (toStdBytes data)).length 128 := by
      have h1 := hcr.1
      have h2 := hcr.2.2.2
      rw [hlen_l] at hk
      omega
    rw [Standards.getElem_bitsOfBytesMsb _ k hk]
    rw [Vector.getElem_toList, Standards.Sp80038a.getElem_CTR_Encryption _ _ _ k _ hk_count]
    -- LHS: bit of `data[k/8] ^^^ keystream[k/8]`
    have hlhs : ((toStdBytes (aes128CtrCrypt encKey (ofStdBytes nonce.toList) data))[k / 8]'(by simp [hk8]))[7 - k % 8] =
        (((toStdBytes data)[k / 8]'(by simp [hk8]))[7 - k % 8] ^^
        ((toStdFixedBytes (aes128Encrypt encKey
          (natToFixedBytesBE 16 (os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + k / 128))))[(k / 8) % 16]'(Nat.mod_lt _ (by decide)))[7 - k % 8]) := by
      simp only [aes128CtrCrypt, toStdBytes, xorBytes, List.getElem_map, List.getElem_zipWith,
        toStdByte_xorByte, BitVec.getElem_xor]
      have hks := getElem_aes128CtrKeystream encKey (ofStdBytes nonce.toList) hk8
      have hdiv : (k / 8) / 16 = k / 128 := by rw [Nat.div_div_eq_div_mul]
      have hbyte : toStdByte ((aes128CtrKeystream encKey (ofStdBytes nonce.toList) data.length)[k / 8]'(by simp [hk8])) =
          (toStdFixedBytes (aes128Encrypt encKey
            (natToFixedBytesBE 16 (os2ip (ofStdBytes nonce.toList) * 2 ^ 32 + k / 128))))[(k / 8) % 16]'(Nat.mod_lt _ (by decide)) := by
        rw [hks, hdiv, toStdFixedBytes_getElem]
      exact congrArg (fun b : Standards.Byte => ((toStdByte (data[k / 8]'hk8))[7 - k % 8] ^^ b[7 - k % 8])) hbyte
    rw [hlhs]
    -- RHS first term: `(Blocks.ofBits ..).toBits[k] = (bitsOfBytesMsb (toStdBytes data))[k]`
    have hrhs1 : (Standards.Sp80038a.Blocks.ofBits 128
        (Standards.bitsOfBytesMsb (toStdBytes data)) hpos).toBits[k]'(by
          have := hcr.1; rw [hlen_l] at hk; omega) =
        ((toStdBytes data)[k / 8]'(by simp [hk8]))[7 - k % 8] := by
      have hto := Standards.Sp80038a.toBits_ofBits (b := 128) (Standards.bitsOfBytesMsb (toStdBytes data)) hpos
      rw [← Vector.getElem_toList]
      exact (List.getElem_of_eq hto (i := k) (by rw [hto]; simpa [hlen_l] using hk)).trans
        (Standards.getElem_bitsOfBytesMsb (toStdBytes data) k (by simpa [hlen_l] using hk))
    rw [hrhs1]
    refine congrArg (fun b : Bool => (((toStdBytes data)[k / 8]'(by simp [hk8]))[7 - k % 8] ^^ b)) ?_
    -- RHS second term: counter block `k / 128` encrypted with AES_128
    have hT : (Standards.Rfc9605.Compound.counterBlocks
        (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
        (Standards.bitsOfBytesMsb (toStdBytes data)).length hpos)[k / 128]'hk_count =
        Standards.first 128
          (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (k / 128))).toList)
          (by simp) := by
      have htc := Standards.Sp80038a.term_counters
        (Standards.Sp80038a.incrementLSB 32 ·)
        (Standards.first 128 (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) 0x00000000).toList) (by simp))
        (hcr.2.1) (k / 128 + 1) ⟨by omega, by omega⟩
      simp only [Standards.Sp80038a.term, Nat.add_sub_cancel] at htc
      unfold Standards.Rfc9605.Compound.counterBlocks
      rw [htc]
      exact iterate_incrementLSB_32_nonce_ctr nonce (k / 128)
    rw [hT]
    have hob : (Standards.onBits (Standards.Fips197.AES_128 · (toStdFixedBytes encKey))
        (Standards.first 128
          (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (k / 128))).toList)
          (by simp))).toList =
        Standards.bitsOfBytesMsb
          (Standards.Fips197.AES_128
            (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (k / 128)))
            (toStdFixedBytes encKey)).toList := by
      apply Standards.bitsOfBytesMsb_onBits
      simp [Standards.toList_first, List.take_of_length_le]
    have hrhs2 : (Standards.onBits (Standards.Fips197.AES_128 · (toStdFixedBytes encKey))
        (Standards.first 128
          (Standards.bitsOfBytesMsb (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (k / 128))).toList)
          (by simp)))[k % 128]'(Nat.mod_lt _ (by decide)) =
        ((Standards.Fips197.AES_128
          (nonce ++ Standards.bytesBE (n := 4) (BitVec.ofNat 32 (k / 128)))
          (toStdFixedBytes encKey)).toList[(k % 128) / 8]'(by simp; omega))[7 - (k % 128) % 8] := by
      rw [← Vector.getElem_toList]
      exact (List.getElem_of_eq hob (i := k % 128) (by simp; omega)).trans
        (Standards.getElem_bitsOfBytesMsb _ (k % 128) (by simp; omega))
    rw [hrhs2, ← natToFixedBytesBE_nonce_ctr nonce hk128, ← hAes encKey]
    have hbyte_idx : (k % 128) / 8 = (k / 8) % 16 := by omega
    have hbit_idx : (k % 128) % 8 = k % 8 := by omega
    simp only [Vector.getElem_toList, hbyte_idx, hbit_idx]

/-- Exact equivalence of `aes128CtrCrypt` vs `Standards.Rfc9605.Compound.AES_CTR.Decrypt`. -/
theorem aes128CtrCrypt_eq_std_decrypt (hAes : Aes128Agrees)
    (encKey : FixedBytes 16) (nonce : Vector Standards.Byte 12) (data : List Cslib.Crypto.Byte)
    (hlen : Standards.Rfc9605.Compound.AES_CTR.Length data.length) :
    toStdBytes (aes128CtrCrypt encKey (ofStdBytes nonce.toList) data) =
      (Standards.Rfc9605.Compound.AES_CTR.Decrypt Standards.Fips197.AES_128
        (toStdFixedBytes encKey) (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
        (toStdBytes data) (by simpa using hlen)).toList := by
  rw [aes128CtrCrypt_eq_std_encrypt hAes encKey nonce data hlen]
  rfl

/-- Helper connecting the `getD` fixed-bytes extraction in `ctrHmacEncrypt`/`ctrHmacDecrypt` to
`ofStdFixedBytes` of the first 16 bytes of a 48-byte `Vector Standards.Byte`. -/
private theorem encKey_getD_eq_ofStdFixedBytes (key : Vector Standards.Byte (16 + 32)) :
    (fun i : Fin 16 => (deriveCtrHmacSubkeys (ofStdBytes key.toList)).1.getD i.val 0) =
      ofStdFixedBytes (Standards.Rfc9605.Compound.derive_subkeys Standards.Fips180.SHA256.bytes key).1 := by
  funext i
  rw [deriveCtrHmacSubkeys_eq_std key]
  simp only [List.getD_eq_getElem?_getD, ofStdFixedBytes, ofStdBytes, List.getElem?_map,
    Vector.getElem?_toList, i.isLt, getElem?_pos, Option.map_some, Option.getD_some]
  rfl

private theorem compute_tag_congr (H : Standards.Hash) (Nt : ℕ)
    (authKey : Vector Standards.Byte H.L) (nonce : Vector Standards.Byte 12)
    (aad : Standards.Bytes) {ct₁ ct₂ : Standards.Bytes} (hct : ct₁ = ct₂)
    (h₁ : Standards.Rfc9605.Compound.TagLengths H Nt aad.length ct₁.length)
    (h₂ : Standards.Rfc9605.Compound.TagLengths H Nt aad.length ct₂.length) :
    Standards.Rfc9605.Compound.compute_tag H Nt authKey nonce aad ct₁ h₁ =
      Standards.Rfc9605.Compound.compute_tag H Nt authKey nonce aad ct₂ h₂ := by
  subst hct; rfl

/-- Exact equivalence of `ctrHmacEncrypt` vs `Standards.Rfc9605.Compound.Encrypt` on the
RFC 9605 Section 4.5.1 + SP 800-38A + FIPS 180-4 domain. -/
theorem ctrHmacEncrypt_eq_std (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (tagLen : ℕ) (key : Vector Standards.Byte (16 + 32)) (nonce : Vector Standards.Byte 12)
    (aad pt : List Cslib.Crypto.Byte)
    (hCtr : Standards.Rfc9605.Compound.AES_CTR.Length pt.length)
    (hTag : Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
      tagLen aad.length pt.length) :
    (ctrHmacEncrypt tagLen (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad pt).map toStdBytes =
      (Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        tagLen key nonce (toStdBytes aad) (toStdBytes pt)).map Vector.toList := by
  have ht32 : tagLen ≤ 32 := hTag.2.2.2.2
  have hcond : Standards.Rfc9605.Compound.AES_CTR.Length (toStdBytes pt).length ∧
      Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
        tagLen (toStdBytes aad).length (toStdBytes pt).length := by
    simpa only [toStdBytes_length] using And.intro hCtr hTag
  unfold ctrHmacEncrypt Standards.Rfc9605.Compound.Encrypt
  rw [dite_eq_left hcond]
  simp only [ofStdBytes_length, Vector.length_toList, ht32, and_self, ↓reduceIte, Option.map_some]
  have hsub := deriveCtrHmacSubkeys_eq_std key
  have hek := encKey_getD_eq_ofStdFixedBytes key
  rw [hek]
  set subStd := Standards.Rfc9605.Compound.derive_subkeys Standards.Fips180.SHA256.bytes key
  set innerCt := aes128CtrCrypt (ofStdFixedBytes subStd.1) (ofStdBytes nonce.toList) pt
  have hct_eq : toStdBytes innerCt =
      (Standards.Rfc9605.Compound.AES_CTR.Encrypt Standards.Fips197.AES_128
        subStd.1 (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
        (toStdBytes pt) hcond.1).toList := by
    simpa [toStdFixedBytes_ofStdFixedBytes] using
      aes128CtrCrypt_eq_std_encrypt hAes (ofStdFixedBytes subStd.1) nonce pt hCtr
  have hct_len : innerCt.length = pt.length := length_aes128CtrCrypt ..
  have htag_eq : (computeCtrHmacTag tagLen (deriveCtrHmacSubkeys (ofStdBytes key.toList)).2
      (ofStdBytes nonce.toList) aad innerCt).map toStdBytes =
      some (Standards.Rfc9605.Compound.compute_tag Standards.Fips180.SHA256.bytes tagLen
        subStd.2 nonce (toStdBytes aad)
        (Standards.Rfc9605.Compound.AES_CTR.Encrypt Standards.Fips197.AES_128
          subStd.1 (nonce ++ Standards.bytesBE (n := 4) 0x00000000)
          (toStdBytes pt) hcond.1).toList
        (by simpa [hct_len] using hTag)).toList := by
    rw [hsub]
    dsimp only
    rw [computeCtrHmacTag_eq_std hHmac tagLen subStd.2 nonce aad innerCt (by simpa [hct_len] using hTag)]
    exact congrArg (fun v : Vector Standards.Byte tagLen => some v.toList)
      (compute_tag_congr _ _ _ _ _ hct_eq _ _)
  obtain ⟨tag, htag, htag_std⟩ := Option.map_eq_some_iff.mp htag_eq
  rw [htag, Option.map_some, Option.map_some, toStdBytes_append, hct_eq, htag_std,
    Vector.toList_append]

/-- Exact equivalence of `ctrHmacDecrypt` vs `Standards.Rfc9605.Compound.Decrypt` on the
RFC 9605 Section 4.5.1 + SP 800-38A + FIPS 180-4 domain (including both short-ciphertext rejection
and tag-verification mismatch rejection). -/
theorem ctrHmacDecrypt_eq_std (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (tagLen : ℕ) (key : Vector Standards.Byte (16 + 32)) (nonce : Vector Standards.Byte 12)
    (aad ct : List Cslib.Crypto.Byte) (ht32 : tagLen ≤ 32)
    (hDom : ct.length < tagLen ∨
      (Standards.Rfc9605.Compound.AES_CTR.Length (ct.length - tagLen) ∧
       Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
         tagLen aad.length (ct.length - tagLen))) :
    (ctrHmacDecrypt tagLen (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad ct).map toStdBytes =
      Standards.Rfc9605.Compound.Decrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        tagLen key nonce (toStdBytes aad) (toStdBytes ct) := by
  by_cases hlt : ct.length < tagLen
  · have hnot : ¬ tagLen ≤ ct.length := by omega
    unfold ctrHmacDecrypt Standards.Rfc9605.Compound.Decrypt Standards.Rfc9605.Compound.split_ct
    simp [hnot]
  · have hge : tagLen ≤ ct.length := by omega
    have hge' : tagLen ≤ (toStdBytes ct).length := by simp; omega
    have hDom' : Standards.Rfc9605.Compound.AES_CTR.Length (ct.length - tagLen) ∧
        Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
          tagLen aad.length (ct.length - tagLen) :=
      hDom.resolve_left hlt
    have hinner_len : (ct.take (ct.length - tagLen)).length = ct.length - tagLen := by
      simp
    have hcond : Standards.Rfc9605.Compound.AES_CTR.Length ((toStdBytes ct).length - tagLen) ∧
        Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes tagLen
          (toStdBytes aad).length ((toStdBytes ct).length - tagLen) := by
      simpa only [toStdBytes_length] using hDom'
    unfold ctrHmacDecrypt Standards.Rfc9605.Compound.Decrypt Standards.Rfc9605.Compound.split_ct
    simp only [ofStdBytes_length, Vector.length_toList, ht32, hge, hge', and_self, ↓reduceIte,
      ↓reduceDIte, Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left hcond]
    have hsub := deriveCtrHmacSubkeys_eq_std key
    set subStd := Standards.Rfc9605.Compound.derive_subkeys Standards.Fips180.SHA256.bytes key
    have hinner_std : toStdBytes (ct.take (ct.length - tagLen)) =
        (Standards.first ((toStdBytes ct).length - tagLen) (toStdBytes ct) (by omega)).toList := by
      simp [Standards.toList_first, toStdBytes_take]
    have htag_eq : (computeCtrHmacTag tagLen (deriveCtrHmacSubkeys (ofStdBytes key.toList)).2
        (ofStdBytes nonce.toList) aad (ct.take (ct.length - tagLen))).map toStdBytes =
        some (Standards.Rfc9605.Compound.compute_tag Standards.Fips180.SHA256.bytes tagLen
          subStd.2 nonce (toStdBytes aad)
          (Standards.first ((toStdBytes ct).length - tagLen) (toStdBytes ct) (by omega)).toList
          (by simpa [Vector.length_toList] using hcond.2)).toList := by
      rw [hsub]
      dsimp only
      rw [computeCtrHmacTag_eq_std hHmac tagLen subStd.2 nonce aad (ct.take (ct.length - tagLen))
        (by simpa [hinner_len] using hDom'.2)]
      exact congrArg (fun v : Vector Standards.Byte tagLen => some v.toList)
        (compute_tag_congr _ _ _ _ _ hinner_std _ _)
    obtain ⟨expTag, hexpTag, hexpTag_std⟩ := Option.map_eq_some_iff.mp htag_eq
    rw [hexpTag]
    dsimp only
    set tagVec := Standards.first tagLen ((toStdBytes ct).drop ((toStdBytes ct).length - tagLen)) (by simp; omega)
    set candVec := Standards.Rfc9605.Compound.compute_tag Standards.Fips180.SHA256.bytes tagLen
      subStd.2 nonce (toStdBytes aad)
      (Standards.first ((toStdBytes ct).length - tagLen) (toStdBytes ct) (by omega)).toList
      (by simpa [Vector.length_toList] using hcond.2)
    have htag_list : toStdBytes (ct.drop (ct.length - tagLen)) = tagVec.toList := by
      simp only [tagVec, Standards.toList_first, toStdBytes_drop, toStdBytes_length]
      rw [List.take_of_length_le (by simp; omega)]
    have hbeq_iff : (ct.drop (ct.length - tagLen) == expTag) = true ↔ tagVec = candVec := by
      rw [beq_iff_eq, ← Vector.toList_inj, ← htag_list, ← hexpTag_std]
      exact ⟨congrArg toStdBytes, fun h => toStdBytes_injective h⟩
    by_cases hmatch : tagVec = candVec
    · have hb : (ct.drop (ct.length - tagLen) == expTag) = true := hbeq_iff.mpr hmatch
      have hne : ¬ (tagVec ≠ candVec) := not_not.mpr hmatch
      simp only [hb, hne, ↓reduceIte, Option.map_some, Option.pure_def, Option.some.injEq]
      rw [encKey_getD_eq_ofStdFixedBytes key]
      have hdec := aes128CtrCrypt_eq_std_decrypt hAes (ofStdFixedBytes subStd.1) nonce
        (ct.take (ct.length - tagLen)) (by simpa [hinner_len] using hDom'.1)
      simp only [toStdFixedBytes_ofStdFixedBytes] at hdec
      rw [hdec]
      have hdec_congr : ∀ {c₁ c₂ : Standards.Bytes} (hc : c₁ = c₂) h₁ h₂,
          (Standards.Rfc9605.Compound.AES_CTR.Decrypt Standards.Fips197.AES_128 subStd.1
            (nonce ++ Standards.bytesBE (n := 4) 0x00000000) c₁ h₁).toList =
          (Standards.Rfc9605.Compound.AES_CTR.Decrypt Standards.Fips197.AES_128 subStd.1
            (nonce ++ Standards.bytesBE (n := 4) 0x00000000) c₂ h₂).toList := by
        rintro c _ rfl _ _; rfl
      exact hdec_congr hinner_std _ _
    · have hb : (ct.drop (ct.length - tagLen) == expTag) = false := by
        cases h : (ct.drop (ct.length - tagLen) == expTag)
        · rfl
        · exact absurd (hbeq_iff.mp h) hmatch
      simp only [hb, hmatch, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
      rfl

/-! ## 7. End-to-end SFrame encryption and decryption (RFC 9605 Sections 4.4.3–4.4.4, 4.5) -/

private theorem sframeCtrHmacEncrypt_aux {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hCtrSuite : suite.isCtrHmac = true)
    (hHkdf : HkdfSuiteAgrees suite) (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (hNk : (toStdSuite suite).AEAD.Nk = 16 + 32)
    (hNn : (toStdSuite suite).AEAD.Nn = 12)
    (hEnc : ∀ (k : Vector Standards.Byte (toStdSuite suite).AEAD.Nk)
        (n : Vector Standards.Byte (toStdSuite suite).AEAD.Nn)
        (aad pt : Standards.Bytes),
        ((toStdSuite suite).AEAD.Encrypt k n aad pt).map Vector.toList =
        (Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
          suite.tagLen (k.cast hNk) (n.cast hNn) aad pt).map Vector.toList)
    (baseKey : List Cslib.Crypto.Byte) (CTR KID : BitVec 64)
    (metadata pt : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max)
    (hCtr : Standards.Rfc9605.Compound.AES_CTR.Length pt.length)
    (hTag : Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
      suite.tagLen ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) pt.length) :
    let stdBase : Standards.Rfc9605.BaseKey (toStdSuite suite) :=
      ⟨toStdBytes baseKey, by simpa using hBase⟩
    let stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite) :=
      fun k => some (Standards.Rfc9605.derive_key_salt (toStdSuite suite) k stdBase)
    (sframeCtrHmacEncrypt suite baseKey ⟨KID.toNat, CTR.toNat⟩ metadata pt).map toStdBytes =
      Standards.Rfc9605.encrypt stdKeyStore CTR KID (toStdBytes metadata) (toStdBytes pt) := by
  intro stdBase stdKeyStore
  have hv : (⟨KID.toNat, CTR.toNat⟩ : Header).Valid := ⟨KID.isLt, CTR.isLt⟩
  have hhdr : toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩) =
      Standards.Rfc9605.encode_sframe_header CTR KID :=
    encodeHeader_eq_encode_sframe_header CTR KID
  have haad : toStdBytes (frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata) =
      Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata := by
    rw [frameAAD_eq_std, hhdr]
  have hdk := deriveKeySalt_eq_std hHkdf KID baseKey hBase
  dsimp only at hdk
  set ks := Standards.Rfc9605.derive_key_salt (toStdSuite suite) KID stdBase
  have hnonce := deriveNonce_eq_std suite ks.2 CTR
  obtain ⟨nonce, hnonce_eq, hnonce_std⟩ := Option.map_eq_some_iff.mp hnonce
  set stdNonce := ks.2 ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat
    (toStdSuite suite).AEAD.Nn (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR)
  have hnonce_vec : nonce = ofStdBytes (stdNonce.cast hNn).toList := by
    apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, Vector.toList_cast, hnonce_std]
  have hkey_vec : ofStdBytes ks.1.toList = ofStdBytes (ks.1.cast hNk).toList := by
    rw [Vector.toList_cast]
  have hct := ctrHmacEncrypt_eq_std hAes hHmac suite.tagLen (ks.1.cast hNk) (stdNonce.cast hNn)
    (frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata) pt hCtr
    (by simpa [frameAAD, List.length_append] using hTag)
  rw [haad, ← hEnc ks.1 stdNonce] at hct
  unfold sframeCtrHmacEncrypt Standards.Rfc9605.encrypt
  simp only [hCtrSuite, hv, decide_true, Bool.and_self, ↓reduceIte,
    Option.bind_eq_bind, hdk, Option.bind_some, hnonce_eq, Option.pure_def, stdKeyStore]
  rw [hkey_vec, hnonce_vec]
  cases henc : ctrHmacEncrypt suite.tagLen (ofStdBytes (ks.1.cast hNk).toList)
      (ofStdBytes (stdNonce.cast hNn).toList)
      (frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata) pt with
  | none =>
    rw [henc, Option.map_none] at hct
    cases hstd : (toStdSuite suite).AEAD.Encrypt ks.1 stdNonce
        (Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata)
        (toStdBytes pt) with
    | none => rfl
    | some _ => simp [hstd] at hct
  | some ct =>
    rw [henc, Option.map_some] at hct
    cases hstd : (toStdSuite suite).AEAD.Encrypt ks.1 stdNonce
        (Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata)
        (toStdBytes pt) with
    | none => simp [hstd] at hct
    | some ctStd =>
      rw [hstd, Option.map_some, Option.some.injEq] at hct
      simp [toStdBytes_append, hhdr, hct]

/-- Exact end-to-end equivalence of concrete CTR+HMAC SFrame encryption (`sframeCtrHmacEncrypt`)
against `Standards.Rfc9605.encrypt` for all three Section 4.5.1 suites (`0x0001`, `0x0002`,
`0x0003`). -/
theorem sframeCtrHmacEncrypt_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hCtrSuite : suite.isCtrHmac = true)
    (hHkdf : HkdfSuiteAgrees suite) (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (baseKey : List Cslib.Crypto.Byte) (CTR KID : BitVec 64)
    (metadata pt : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max)
    (hCtr : Standards.Rfc9605.Compound.AES_CTR.Length pt.length)
    (hTag : Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
      suite.tagLen ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) pt.length) :
    let stdBase : Standards.Rfc9605.BaseKey (toStdSuite suite) :=
      ⟨toStdBytes baseKey, by simpa using hBase⟩
    let stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite) :=
      fun k => some (Standards.Rfc9605.derive_key_salt (toStdSuite suite) k stdBase)
    (sframeCtrHmacEncrypt suite baseKey ⟨KID.toNat, CTR.toNat⟩ metadata pt).map toStdBytes =
      Standards.Rfc9605.encrypt stdKeyStore CTR KID (toStdBytes metadata) (toStdBytes pt) := by
  cases suite with
  | aes128CtrHmacSha256_80 | aes128CtrHmacSha256_64 | aes128CtrHmacSha256_32 =>
    exact sframeCtrHmacEncrypt_aux hCtrSuite hHkdf hAes hHmac rfl rfl (fun _ _ _ _ => rfl)
      baseKey CTR KID metadata pt hBase hCtr hTag
  | aes128GcmSha256_128 | aes256GcmSha512_128 =>
    simp [CipherSuite.isCtrHmac] at hCtrSuite

/-- Equivalence of `sframeCtrHmacEncrypt` with the stateful RFC 9605 Section 4.4.1
`Client.encrypt` entrypoint whenever `client KID = some (.encryption stdBase CTR.toNat)`. -/
theorem sframeCtrHmacEncrypt_eq_client_encrypt {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hCtrSuite : suite.isCtrHmac = true)
    (hHkdf : HkdfSuiteAgrees suite) (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (baseKey : List Cslib.Crypto.Byte) (CTR KID : BitVec 64)
    (metadata pt : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max)
    (hCtr : Standards.Rfc9605.Compound.AES_CTR.Length pt.length)
    (hTag : Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
      suite.tagLen ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) pt.length)
    (client : Standards.Rfc9605.Client (toStdSuite suite))
    (hClient : client KID = some (.encryption ⟨toStdBytes baseKey, by simpa using hBase⟩ CTR.toNat)) :
    (sframeCtrHmacEncrypt suite baseKey ⟨KID.toNat, CTR.toNat⟩ metadata pt).map toStdBytes =
      (Standards.Rfc9605.Client.encrypt client KID (toStdBytes metadata) (toStdBytes pt)).map Prod.fst := by
  rw [sframeCtrHmacEncrypt_eq_std hCtrSuite hHkdf hAes hHmac baseKey CTR KID metadata pt hBase hCtr hTag]
  unfold Standards.Rfc9605.Client.encrypt
  simp only [hClient, Option.bind_eq_bind, Option.bind_some, CTR.isLt, ↓reduceDIte,
    BitVec.ofNatLT_toNat]
  cases Standards.Rfc9605.encrypt
      (fun k => some (Standards.Rfc9605.derive_key_salt (toStdSuite suite) k
        ⟨toStdBytes baseKey, by simpa using hBase⟩))
      CTR KID (toStdBytes metadata) (toStdBytes pt) <;> rfl

private theorem sframeCtrHmacDecrypt_aux {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hCtrSuite : suite.isCtrHmac = true)
    (hHkdf : HkdfSuiteAgrees suite) (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (ht32 : suite.tagLen ≤ 32)
    (hNk : (toStdSuite suite).AEAD.Nk = 16 + 32)
    (hNn : (toStdSuite suite).AEAD.Nn = 12)
    (hDec : ∀ (k : Vector Standards.Byte (toStdSuite suite).AEAD.Nk)
        (n : Vector Standards.Byte (toStdSuite suite).AEAD.Nn)
        (aad ct : Standards.Bytes),
        (toStdSuite suite).AEAD.Decrypt k n aad ct =
        Standards.Rfc9605.Compound.Decrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
          suite.tagLen (k.cast hNk) (n.cast hNn) aad ct)
    (baseKeys : ℕ → Option (List Cslib.Crypto.Byte))
    (stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite))
    (KID CTR : BitVec 64) (metadata ct : List Cslib.Crypto.Byte)
    (hStore : match baseKeys KID.toNat with
      | none => stdKeyStore KID = none
      | some bk =>
        ∃ hBase : (toStdSuite suite).Hash.B + bk.length < (toStdSuite suite).Hash.max,
          stdKeyStore KID =
            some (Standards.Rfc9605.derive_key_salt (toStdSuite suite) KID
              ⟨toStdBytes bk, by simpa using hBase⟩))
    (hDom : ct.length < suite.tagLen ∨
      (Standards.Rfc9605.Compound.AES_CTR.Length (ct.length - suite.tagLen) ∧
       Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
         suite.tagLen ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length)
         (ct.length - suite.tagLen))) :
    (sframeCtrHmacDecrypt suite baseKeys metadata
        (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)).map toStdBytes =
      Standards.Rfc9605.decrypt stdKeyStore (toStdBytes metadata)
        (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)) := by
  have hv : (⟨KID.toNat, CTR.toNat⟩ : Header).Valid := ⟨KID.isLt, CTR.isLt⟩
  have hparse := parseHeader_equiv_parse_ciphertext_on_canonical hv ct
  unfold sframeCtrHmacDecrypt Standards.Rfc9605.decrypt
  simp only [hCtrSuite, ↓reduceIte, Option.bind_eq_bind, hparse.1, hparse.2,
    BitVec.ofNatLT_toNat, Option.bind_some]
  cases hbk : baseKeys KID.toNat with
  | none =>
    simp only [hbk] at hStore
    simp [hStore]
  | some bk =>
    simp only [hbk] at hStore
    obtain ⟨hBase, hstd⟩ := hStore
    rw [hstd]
    have hdk := deriveKeySalt_eq_std hHkdf KID bk hBase
    dsimp only at hdk
    set ks := Standards.Rfc9605.derive_key_salt (toStdSuite suite) KID
      ⟨toStdBytes bk, by simpa using hBase⟩
    have hnonce := deriveNonce_eq_std suite ks.2 CTR
    obtain ⟨nonce, hnonce_eq, hnonce_std⟩ := Option.map_eq_some_iff.mp hnonce
    simp only [hdk, Option.bind_some, hnonce_eq]
    set stdNonce := ks.2 ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat
      (toStdSuite suite).AEAD.Nn (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR)
    have hnonce_vec : nonce = ofStdBytes (stdNonce.cast hNn).toList := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, Vector.toList_cast, hnonce_std]
    have hkey_vec : ofStdBytes ks.1.toList = ofStdBytes (ks.1.cast hNk).toList := by
      rw [Vector.toList_cast]
    rw [hkey_vec, hnonce_vec, hDec ks.1 stdNonce]
    have hdec := ctrHmacDecrypt_eq_std hAes hHmac suite.tagLen (ks.1.cast hNk) (stdNonce.cast hNn)
      (frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata) ct ht32
      (by simpa [frameAAD, List.length_append] using hDom)
    rw [frameAAD_eq_std] at hdec
    exact hdec

/-- Exact end-to-end equivalence of concrete CTR+HMAC SFrame decryption (`sframeCtrHmacDecrypt`)
against `Standards.Rfc9605.decrypt` on every canonical-headed SFrame ciphertext
`encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct` (covering provisioned keys, missing KIDs, short
ciphertexts, valid tags, and tampered tags). -/
theorem sframeCtrHmacDecrypt_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hCtrSuite : suite.isCtrHmac = true)
    (hHkdf : HkdfSuiteAgrees suite) (hAes : Aes128Agrees) (hHmac : HmacSha256Agrees)
    (baseKeys : ℕ → Option (List Cslib.Crypto.Byte))
    (stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite))
    (KID CTR : BitVec 64) (metadata ct : List Cslib.Crypto.Byte)
    (hStore : match baseKeys KID.toNat with
      | none => stdKeyStore KID = none
      | some bk =>
        ∃ hBase : (toStdSuite suite).Hash.B + bk.length < (toStdSuite suite).Hash.max,
          stdKeyStore KID =
            some (Standards.Rfc9605.derive_key_salt (toStdSuite suite) KID
              ⟨toStdBytes bk, by simpa using hBase⟩))
    (hDom : ct.length < suite.tagLen ∨
      (Standards.Rfc9605.Compound.AES_CTR.Length (ct.length - suite.tagLen) ∧
       Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes
         suite.tagLen ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length)
         (ct.length - suite.tagLen))) :
    (sframeCtrHmacDecrypt suite baseKeys metadata
        (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)).map toStdBytes =
      Standards.Rfc9605.decrypt stdKeyStore (toStdBytes metadata)
        (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)) := by
  cases suite with
  | aes128CtrHmacSha256_80 | aes128CtrHmacSha256_64 | aes128CtrHmacSha256_32 =>
    exact sframeCtrHmacDecrypt_aux hCtrSuite hHkdf hAes hHmac (by decide) rfl rfl
      (fun _ _ _ _ => rfl) baseKeys stdKeyStore KID CTR metadata ct hStore hDom
  | aes128GcmSha256_128 | aes256GcmSha512_128 =>
    simp [CipherSuite.isCtrHmac] at hCtrSuite

/-! ### Parameterized generic AEAD and GCM suites (`0x0004`, `0x0005`) -/

/-- Agreement relation between a `Cslib.Crypto.NonceCipher` (total `encrypt`, `Option` `decrypt`)
and a normative `Standards.Rfc9605.AEAD` (such as `AES_128_GCM_SHA256_128.AEAD` or
`AES_256_GCM_SHA512_128.AEAD`). -/
structure AeadAgrees
    (E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte))
    (A : Standards.Rfc9605.AEAD) (DecDom : ℕ → ℕ → Prop) : Prop where
  encrypt_eq :
    ∀ (k : Vector Standards.Byte A.Nk) (n : Vector Standards.Byte A.Nn)
      (aad pt : Standards.Bytes) (ct : Vector Standards.Byte (pt.length + A.Nt)),
      A.Encrypt k n aad pt = some ct →
        toStdBytes (E.encrypt (ofStdBytes k.toList) (ofStdBytes pt) (ofStdBytes aad)
          (ofStdBytes n.toList)) = ct.toList
  decrypt_eq :
    ∀ (k : Vector Standards.Byte A.Nk) (n : Vector Standards.Byte A.Nn)
      (aad ct : Standards.Bytes),
      DecDom aad.length ct.length →
        (E.decrypt (ofStdBytes k.toList) (ofStdBytes ct) (ofStdBytes aad)
          (ofStdBytes n.toList)).map toStdBytes = A.Decrypt k n aad ct

/-- Agreement relation between a `Cslib` `KeyMaterial` store and a `Standards.Rfc9605.KeyStore`. -/
def KeyStoreAgrees (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite)
    (keyStore : ℕ → Option KeyMaterial)
    (stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite)) : Prop :=
  ∀ KID : BitVec 64,
    keyStore KID.toNat =
      (stdKeyStore KID).map fun (k, s) =>
        { key := ofStdBytes k.toList, salt := ofStdBytes s.toList }

/-- Generic SFrame encryption equivalence for `sframeEncryptWith` against `Standards.Rfc9605.encrypt`
across all five cipher suites (including parameterized GCM suites `0x0004` and `0x0005`). -/
theorem sframeEncryptWith_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite)
    (hE : AeadAgrees E (toStdSuite suite).AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite)}
    (hKS : KeyStoreAgrees suite keyStore stdKeyStore)
    (CTR KID : BitVec 64) (metadata pt : List Cslib.Crypto.Byte)
    (hEncOk : ∀ k s, stdKeyStore KID = some (k, s) →
      ((toStdSuite suite).AEAD.Encrypt k
        (s ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat (toStdSuite suite).AEAD.Nn
          (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR))
        (Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata)
        (toStdBytes pt)).isSome) :
    (sframeEncryptWith E suite keyStore ⟨KID.toNat, CTR.toNat⟩ metadata pt).map toStdBytes =
      Standards.Rfc9605.encrypt stdKeyStore CTR KID (toStdBytes metadata) (toStdBytes pt) := by
  have hv : (⟨KID.toNat, CTR.toNat⟩ : Header).Valid := ⟨KID.isLt, CTR.isLt⟩
  have hhdr : toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩) =
      Standards.Rfc9605.encode_sframe_header CTR KID :=
    encodeHeader_eq_encode_sframe_header CTR KID
  unfold sframeEncryptWith Standards.Rfc9605.encrypt
  simp only [hv, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hKS KID]
  cases hstd : stdKeyStore KID with
  | none => simp
  | some ks =>
    rcases ks with ⟨k, s⟩
    simp only [Option.map_some, Option.bind_some]
    have hnonce := deriveNonce_eq_std suite s CTR
    obtain ⟨nonce, hnonce_eq, hnonce_std⟩ := Option.map_eq_some_iff.mp hnonce
    rw [hnonce_eq]
    simp only [Option.bind_some, Option.map_some]
    obtain ⟨ctStd, hctStd⟩ := Option.isSome_iff_exists.mp (hEncOk k s hstd)
    rw [hctStd]
    simp only [Option.bind_some, Option.some.injEq, toStdBytes_append, hhdr]
    congr 1
    have hnonce_vec : nonce = ofStdBytes (s ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat
        (toStdSuite suite).AEAD.Nn (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR)).toList := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, hnonce_std]
    have haad_vec : frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata =
        ofStdBytes (Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata) := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, frameAAD_eq_std, hhdr]
    have hmain := hE.encrypt_eq k
      (s ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat (toStdSuite suite).AEAD.Nn
        (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR))
      (Standards.Rfc9605.encode_sframe_header CTR KID ++ toStdBytes metadata)
      (toStdBytes pt) ctStd hctStd
    rwa [ofStdBytes_toStdBytes, ← hnonce_vec, ← haad_vec] at hmain

/-- Generic SFrame decryption equivalence for `sframeDecryptWith` against `Standards.Rfc9605.decrypt`
on canonical-headed ciphertexts across all five cipher suites (including parameterized GCM suites
`0x0004` and `0x0005`). -/
theorem sframeDecryptWith_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (suite : Cslib.Crypto.Protocols.SFrame.CipherSuite)
    (hE : AeadAgrees E (toStdSuite suite).AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore (toStdSuite suite)}
    (hKS : KeyStoreAgrees suite keyStore stdKeyStore)
    (CTR KID : BitVec 64) (metadata ct : List Cslib.Crypto.Byte)
    (hDom : DecDom ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) ct.length) :
    (sframeDecryptWith E suite keyStore metadata
        (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)).map toStdBytes =
      Standards.Rfc9605.decrypt stdKeyStore (toStdBytes metadata)
        (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)) := by
  have hv : (⟨KID.toNat, CTR.toNat⟩ : Header).Valid := ⟨KID.isLt, CTR.isLt⟩
  have hparse := parseHeader_equiv_parse_ciphertext_on_canonical hv ct
  unfold sframeDecryptWith Standards.Rfc9605.decrypt
  simp only [Option.bind_eq_bind, hparse.1, hparse.2, BitVec.ofNatLT_toNat, Option.bind_some,
    hKS KID]
  cases hstd : stdKeyStore KID with
  | none => simp
  | some ks =>
    rcases ks with ⟨k, s⟩
    simp only [Option.map_some, Option.bind_some]
    have hnonce := deriveNonce_eq_std suite s CTR
    obtain ⟨nonce, hnonce_eq, hnonce_std⟩ := Option.map_eq_some_iff.mp hnonce
    rw [hnonce_eq]
    simp only [Option.bind_some]
    have hnonce_vec : nonce = ofStdBytes (s ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat
        (toStdSuite suite).AEAD.Nn (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR)).toList := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, hnonce_std]
    have haad_vec : frameAAD (encodeHeader ⟨KID.toNat, CTR.toNat⟩) metadata =
        ofStdBytes (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩) ++ toStdBytes metadata) := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, frameAAD_eq_std]
    have hmain := hE.decrypt_eq k
      (s ^^^ Standards.Rfc9605.encode_big_endian CTR.toNat (toStdSuite suite).AEAD.Nn
        (Standards.Rfc9605.CTR_fits (toStdSuite suite) CTR))
      (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩) ++ toStdBytes metadata)
      (toStdBytes ct)
      (by simpa [List.length_append] using hDom)
    rwa [ofStdBytes_toStdBytes, ← hnonce_vec, ← haad_vec] at hmain

private theorem aes128Gcm_encrypt_isSome
    (k : Vector Standards.Byte 16) (n : Vector Standards.Byte 12) (aad pt : Standards.Bytes)
    (hPt : pt.length ≤ 2 ^ 36 - 32) (hAad : aad.length ≤ 2 ^ 61 - 1) :
    (Standards.Rfc9605.AES_128_GCM_SHA256_128.AEAD.Encrypt k n aad pt).isSome = true := by
  unfold Standards.Rfc9605.AES_128_GCM_SHA256_128 Standards.Rfc9605.AEAD.ofRfc5116
    Standards.Rfc5116.AEAD.tryEncrypt
  have hcond : 12 ≤ n.toList.length ∧ n.toList.length ≤ 12 ∧
      pt.length ≤ 2 ^ 36 - 32 ∧ aad.length ≤ 2 ^ 61 - 1 :=
    ⟨by simp, by simp, hPt, hAad⟩
  dsimp only
  rw [dite_eq_left hcond]
  rfl

private theorem aes256Gcm_encrypt_isSome
    (k : Vector Standards.Byte 32) (n : Vector Standards.Byte 12) (aad pt : Standards.Bytes)
    (hPt : pt.length ≤ 2 ^ 36 - 32) (hAad : aad.length ≤ 2 ^ 61 - 1) :
    (Standards.Rfc9605.AES_256_GCM_SHA512_128.AEAD.Encrypt k n aad pt).isSome = true := by
  unfold Standards.Rfc9605.AES_256_GCM_SHA512_128 Standards.Rfc9605.AEAD.ofRfc5116
    Standards.Rfc5116.AEAD.tryEncrypt
  have hcond : 12 ≤ n.toList.length ∧ n.toList.length ≤ 12 ∧
      pt.length ≤ 2 ^ 36 - 32 ∧ aad.length ≤ 2 ^ 61 - 1 :=
    ⟨by simp, by simp, hPt, hAad⟩
  dsimp only
  rw [dite_eq_left hcond]
  rfl

/-- Parameterized RFC 9605 `AES_128_GCM_SHA256_128` (`0x0004`) encryption equivalence under exact
RFC 5116 Section 5.1 (Erratum 5219) plaintext and AAD length bounds (`pt.length ≤ 2^36 - 32`,
`aad.length ≤ 2^61 - 1`). -/
theorem sframeEncryptWith_aes128Gcm_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (hE : AeadAgrees E Standards.Rfc9605.AES_128_GCM_SHA256_128.AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_128_GCM_SHA256_128}
    (hKS : KeyStoreAgrees .aes128GcmSha256_128 keyStore stdKeyStore)
    (CTR KID : BitVec 64) (metadata pt : List Cslib.Crypto.Byte)
    (hPt : pt.length ≤ 2 ^ 36 - 32)
    (hAad : (encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length ≤ 2 ^ 61 - 1) :
    (sframeEncryptWith E .aes128GcmSha256_128 keyStore ⟨KID.toNat, CTR.toNat⟩ metadata pt).map
        toStdBytes =
      Standards.Rfc9605.encrypt stdKeyStore CTR KID (toStdBytes metadata) (toStdBytes pt) := by
  refine sframeEncryptWith_eq_std .aes128GcmSha256_128 hE hKS CTR KID metadata pt fun k s _ => ?_
  have hhdr_len : (Standards.Rfc9605.encode_sframe_header CTR KID).length =
      (encodeHeader ⟨KID.toNat, CTR.toNat⟩).length := by
    rw [← encodeHeader_eq_encode_sframe_header, toStdBytes_length]
  exact aes128Gcm_encrypt_isSome k _ _ _ (by simpa using hPt)
    (by simpa [List.length_append, hhdr_len] using hAad)

/-- Parameterized RFC 9605 `AES_128_GCM_SHA256_128` (`0x0004`) decryption equivalence on canonical
SFrame ciphertexts. -/
theorem sframeDecryptWith_aes128Gcm_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (hE : AeadAgrees E Standards.Rfc9605.AES_128_GCM_SHA256_128.AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_128_GCM_SHA256_128}
    (hKS : KeyStoreAgrees .aes128GcmSha256_128 keyStore stdKeyStore)
    (KID CTR : BitVec 64) (metadata ct : List Cslib.Crypto.Byte)
    (hDom : DecDom ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) ct.length) :
    (sframeDecryptWith E .aes128GcmSha256_128 keyStore metadata
        (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)).map toStdBytes =
      Standards.Rfc9605.decrypt stdKeyStore (toStdBytes metadata)
        (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)) :=
  sframeDecryptWith_eq_std .aes128GcmSha256_128 hE hKS CTR KID metadata ct hDom

/-- Parameterized RFC 9605 `AES_256_GCM_SHA512_128` (`0x0005`) encryption equivalence under exact
RFC 5116 Section 5.2 (Erratum 5219) plaintext and AAD length bounds (`pt.length ≤ 2^36 - 32`,
`aad.length ≤ 2^61 - 1`). -/
theorem sframeEncryptWith_aes256Gcm_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (hE : AeadAgrees E Standards.Rfc9605.AES_256_GCM_SHA512_128.AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_256_GCM_SHA512_128}
    (hKS : KeyStoreAgrees .aes256GcmSha512_128 keyStore stdKeyStore)
    (CTR KID : BitVec 64) (metadata pt : List Cslib.Crypto.Byte)
    (hPt : pt.length ≤ 2 ^ 36 - 32)
    (hAad : (encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length ≤ 2 ^ 61 - 1) :
    (sframeEncryptWith E .aes256GcmSha512_128 keyStore ⟨KID.toNat, CTR.toNat⟩ metadata pt).map
        toStdBytes =
      Standards.Rfc9605.encrypt stdKeyStore CTR KID (toStdBytes metadata) (toStdBytes pt) := by
  refine sframeEncryptWith_eq_std .aes256GcmSha512_128 hE hKS CTR KID metadata pt fun k s _ => ?_
  have hhdr_len : (Standards.Rfc9605.encode_sframe_header CTR KID).length =
      (encodeHeader ⟨KID.toNat, CTR.toNat⟩).length := by
    rw [← encodeHeader_eq_encode_sframe_header, toStdBytes_length]
  exact aes256Gcm_encrypt_isSome k _ _ _ (by simpa using hPt)
    (by simpa [List.length_append, hhdr_len] using hAad)

/-- Parameterized RFC 9605 `AES_256_GCM_SHA512_128` (`0x0005`) decryption equivalence on canonical
SFrame ciphertexts. -/
theorem sframeDecryptWith_aes256Gcm_eq_std
    {E : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)}
    {DecDom : ℕ → ℕ → Prop}
    (hE : AeadAgrees E Standards.Rfc9605.AES_256_GCM_SHA512_128.AEAD DecDom)
    {keyStore : ℕ → Option KeyMaterial}
    {stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_256_GCM_SHA512_128}
    (hKS : KeyStoreAgrees .aes256GcmSha512_128 keyStore stdKeyStore)
    (KID CTR : BitVec 64) (metadata ct : List Cslib.Crypto.Byte)
    (hDom : DecDom ((encodeHeader ⟨KID.toNat, CTR.toNat⟩).length + metadata.length) ct.length) :
    (sframeDecryptWith E .aes256GcmSha512_128 keyStore metadata
        (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)).map toStdBytes =
      Standards.Rfc9605.decrypt stdKeyStore (toStdBytes metadata)
        (toStdBytes (encodeHeader ⟨KID.toNat, CTR.toNat⟩ ++ ct)) :=
  sframeDecryptWith_eq_std .aes256GcmSha512_128 hE hKS CTR KID metadata ct hDom

/-! ## 8. Key management: ratchet and Sender Keys / MLS KID packing (RFC 9605 Sections 5.1–5.2) -/

/-- Exact equivalence of single-step forward key ratcheting (`ratchetBaseKey` vs
`Standards.Rfc9605.ratchet`) across all five cipher suites. -/
theorem ratchetBaseKey_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hHkdf : HkdfSuiteAgrees suite) (baseKey : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max) :
    toStdBytes (ratchetBaseKey suite baseKey) =
      (Standards.Rfc9605.ratchet (suite := toStdSuite suite)
        ⟨toStdBytes baseKey, by simpa using hBase⟩).val := by
  have hsec := deriveSecret_eq_std hHkdf baseKey hBase
  have hsz := (toStdSuite suite).sizes
  have hhs := (toStdSuite suite).Hash.sizes
  have hsec_len : (deriveSecret suite baseKey).length = (toStdSuite suite).Hash.L := by
    rw [length_deriveSecret, ← toStdSuite_Nh]
  have hNh : suite.hashLen = (toStdSuite suite).Nh := (toStdSuite_Nh suite).symm
  have hexp := hHkdf.expand_eq (deriveSecret suite baseKey) sframeRatchetLabel suite.hashLen
    ⟨by omega, by rw [hNh]; change (toStdSuite suite).Hash.L ≤ 255 * (toStdSuite suite).Hash.L; omega⟩
    ⟨by omega, by rw [length_sframeRatchetLabel]; omega⟩
  unfold ratchetBaseKey Standards.Rfc9605.ratchet
  generalize_proofs hpf
  obtain ⟨out, hout, hout_std⟩ := Option.map_eq_some_iff.mp hexp
  have hget : (suiteHkdfExpand suite (deriveSecret suite baseKey) sframeRatchetLabel suite.hashLen).get hpf =
      out := by
    simp [hout]
  rw [hget, hout_std]
  dsimp only
  exact hkdfExpand_toList_congr _ hsec sframeRatchetLabel_eq_std hNh _ _ _ _

/-- Exact equivalence of `n`-step iterated key ratcheting (`ratchetBaseKeyIter` vs
`Nat.iterate Standards.Rfc9605.ratchet`). -/
theorem ratchetBaseKeyIter_eq_std {suite : Cslib.Crypto.Protocols.SFrame.CipherSuite}
    (hHkdf : HkdfSuiteAgrees suite) (baseKey : List Cslib.Crypto.Byte)
    (hBase : (toStdSuite suite).Hash.B + baseKey.length < (toStdSuite suite).Hash.max)
    (steps : ℕ) :
    toStdBytes (ratchetBaseKeyIter suite baseKey steps) =
      (Nat.iterate (Standards.Rfc9605.ratchet (suite := toStdSuite suite)) steps
        ⟨toStdBytes baseKey, by simpa using hBase⟩).val := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    rw [ratchetBaseKeyIter_succ, Nat.iterate]
    set prev := Nat.iterate (Standards.Rfc9605.ratchet (suite := toStdSuite suite)) n
      ⟨toStdBytes baseKey, by simpa using hBase⟩
    have hprev_len : (ratchetBaseKeyIter suite baseKey n).length = prev.val.length := by
      have := congrArg List.length ih
      simpa using this
    have hprev_bound : (toStdSuite suite).Hash.B + (ratchetBaseKeyIter suite baseKey n).length <
        (toStdSuite suite).Hash.max := by
      rw [hprev_len]; exact prev.2
    rw [ratchetBaseKey_eq_std hHkdf _ hprev_bound]
    congr 2
    exact Subtype.ext ih

/-- Exact equivalence of RFC 9605 Section 5.1 Figure 7 Sender Keys KID bit packing. -/
theorem senderKeysKid_eq_std (R keyGen ratchetStep : ℕ)
    (h : R ≤ 64 ∧ keyGen < 2 ^ (64 - R)) :
    (Standards.Rfc9605.SenderKeys.KID R keyGen ratchetStep h).toNat =
      senderKeysKid R keyGen ratchetStep := by
  rfl

/-- Exact equivalence of RFC 9605 Section 5.2 Figure 8 MLS KID bit packing. -/
theorem mlsKid_eq_std (S E context senderIndex epoch : ℕ)
    (h : S + E ≤ 64 ∧ context < 2 ^ (64 - S - E) ∧ senderIndex < 2 ^ S) :
    (Standards.Rfc9605.MLS.KID S E context senderIndex epoch h).toNat =
      mlsKid S E context senderIndex epoch := by
  rfl

/-! ## 9. Formal divergence and boundary witness theorems -/

private theorem ctrHmacEncrypt_isSome_of_lengths (tagLen : ℕ) (key nonce aad pt : List Cslib.Crypto.Byte)
    (hk : key.length = 48) (hn : nonce.length = 12) (ht : tagLen ≤ 32)
    (ha : aad.length < 256 ^ 8) (hp : pt.length < 256 ^ 8) :
    (ctrHmacEncrypt tagLen key nonce aad pt).isSome = true := by
  unfold ctrHmacEncrypt computeCtrHmacTag ctrHmacAuthData
  have hc : (aes128CtrCrypt (fun i => (deriveCtrHmacSubkeys key).1.getD i.val 0) nonce pt).length <
      256 ^ 8 := by rw [length_aes128CtrCrypt]; exact hp
  have htl : tagLen < 256 ^ 8 := by omega
  simp only [hk, hn, ht, and_self, ↓reduceIte, Option.isSome_map, Option.bind_eq_bind,
    Option.pure_def]
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr ha)
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hc)
  obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr htl)
  rw [ha', Option.bind_some, hc', Option.bind_some, ht', Option.bind_some]
  rfl

private theorem ctrHmacEncrypt_overlong_of_len (key : Vector Standards.Byte (16 + 32))
    (nonce : Vector Standards.Byte 12) (aad pt : List Cslib.Crypto.Byte)
    (ha : aad.length < 256 ^ 8) (hgt : 16 * 2 ^ 32 < pt.length) (hlt : pt.length < 256 ^ 8) :
    (ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad pt).isSome = true ∧
      Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce (toStdBytes aad) (toStdBytes pt) = none := by
  constructor
  · exact ctrHmacEncrypt_isSome_of_lengths 10 _ _ aad pt (by simp) (by simp) (by decide) ha hlt
  · unfold Standards.Rfc9605.Compound.Encrypt
    have hnot : ¬ (Standards.Rfc9605.Compound.AES_CTR.Length (toStdBytes pt).length ∧
        Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes 10
          (toStdBytes aad).length (toStdBytes pt).length) := by
      intro h
      have h1 := h.1
      rw [toStdBytes_length] at h1
      unfold Standards.Rfc9605.Compound.AES_CTR.Length at h1
      omega
    rw [dite_eq_right hnot]

/-- **Divergence (`DIVERGENT_OURS_WRONG`)**:
On a plaintext of length `2^36 + 16` (`2^32 + 1` AES-128 blocks, strictly above the
SP 800-38A / RFC 9605 Section 4.5.1 32-bit counter limit `16 * 2^32 = 2^36`),
`Cslib.Crypto.Protocols.SFrame.ctrHmacEncrypt` returns `some`, whereas
`Standards.Rfc9605.Compound.Encrypt` enforces `AES_CTR.Length` and returns `none`. -/
theorem ctrHmacEncrypt_overlong_divergence :
    let key : Vector Standards.Byte (16 + 32) := Vector.replicate 48 0x00#8
    let nonce : Vector Standards.Byte 12 := Vector.replicate 12 0x00#8
    let pt : List Cslib.Crypto.Byte := List.replicate (2 ^ 36 + 16) 0
    (ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) [] pt).isSome = true ∧
      Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce [] (toStdBytes pt) = none := by
  exact ctrHmacEncrypt_overlong_of_len (Vector.replicate 48 0x00#8) (Vector.replicate 12 0x00#8)
    [] (List.replicate (2 ^ 36 + 16) 0) (by decide)
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)

private theorem ctrHmacDecrypt_overlong_of_len (key : Vector Standards.Byte (16 + 32))
    (nonce : Vector Standards.Byte 12) (aad pt : List Cslib.Crypto.Byte)
    (ha : aad.length < 256 ^ 8) (hgt : 16 * 2 ^ 32 < pt.length) (hlt : pt.length < 256 ^ 8) :
    ∃ ct : List Cslib.Crypto.Byte,
      ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad pt = some ct ∧
      ctrHmacDecrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad ct = some pt ∧
      Standards.Rfc9605.Compound.Decrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce (toStdBytes aad) (toStdBytes ct) = none := by
  have hsome := (ctrHmacEncrypt_overlong_of_len key nonce aad pt ha hgt hlt).1
  obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hsome
  have hdec := ctrHmacDecrypt_ctrHmacEncrypt hct
  have hct_len : ct.length = pt.length + 10 := by
    unfold ctrHmacEncrypt at hct
    have hkey : (ofStdBytes key.toList).length = 48 := by simp
    have hnonce : (ofStdBytes nonce.toList).length = 12 := by simp
    simp only [hkey, hnonce, show (10 : ℕ) ≤ 32 by decide, and_self, ↓reduceIte] at hct
    obtain ⟨tag, htag, rfl⟩ := Option.map_eq_some_iff.mp hct
    have htlen := length_computeCtrHmacTag (by decide : 10 ≤ 32) htag
    rw [List.length_append, length_aes128CtrCrypt, htlen]
  refine ⟨ct, hct, hdec, ?_⟩
  unfold Standards.Rfc9605.Compound.Decrypt Standards.Rfc9605.Compound.split_ct
  have hge : 10 ≤ (toStdBytes ct).length := by rw [toStdBytes_length, hct_len]; omega
  rw [dite_eq_left hge]
  simp only [Option.bind_eq_bind, Option.bind_some, Vector.length_toList]
  have hnot : ¬ (Standards.Rfc9605.Compound.AES_CTR.Length ((toStdBytes ct).length - 10) ∧
      Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes 10
        (toStdBytes aad).length ((toStdBytes ct).length - 10)) := by
    intro h
    have h1 := h.1
    rw [toStdBytes_length, hct_len] at h1
    unfold Standards.Rfc9605.Compound.AES_CTR.Length at h1
    omega
  rw [dite_eq_right hnot]

/-- **Decrypt-side overlong divergence (`DIVERGENT_OURS_WRONG`)**:
The overlong ciphertext produced by `ctrHmacEncrypt` on `pt.length = 2^36 + 16` is accepted back by
`ctrHmacDecrypt` (`some pt`), whereas `Standards.Rfc9605.Compound.Decrypt` enforces
`AES_CTR.Length` on `ct.length - tagLen` and returns `none`. -/
theorem ctrHmacDecrypt_overlong_divergence :
    let key : Vector Standards.Byte (16 + 32) := Vector.replicate 48 0x00#8
    let nonce : Vector Standards.Byte 12 := Vector.replicate 12 0x00#8
    let pt : List Cslib.Crypto.Byte := List.replicate (2 ^ 36 + 16) 0
    ∃ ct : List Cslib.Crypto.Byte,
      ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) [] pt = some ct ∧
      ctrHmacDecrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) [] ct = some pt ∧
      Standards.Rfc9605.Compound.Decrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce [] (toStdBytes ct) = none := by
  exact ctrHmacDecrypt_overlong_of_len (Vector.replicate 48 0x00#8) (Vector.replicate 12 0x00#8)
    [] (List.replicate (2 ^ 36 + 16) 0) (by decide)
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)

/-- **Counter-overflow collision witness**:
In `aes128CtrKeystream`, block index `i = 2^32` carries out of the 32-bit block counter into
the 96-bit nonce, producing the exact same AES-128 counter block as block `0` of `nonce + 1`
(and wrapping modulo `2^128` to block `0` of the all-zero nonce when `nonce = 0xff..ff`). -/
theorem aes128CtrKeystream_nonce_carry_collision (nonce : List Cslib.Crypto.Byte) :
    natToFixedBytesBE 16 (os2ip nonce * 2 ^ 32 + 2 ^ 32) =
      natToFixedBytesBE 16 ((os2ip nonce + 1) * 2 ^ 32 + 0) ∧
    natToFixedBytesBE 16 (os2ip (List.replicate 12 (0xff : Cslib.Crypto.Byte)) * 2 ^ 32 + 2 ^ 32) =
      natToFixedBytesBE 16 (os2ip (List.replicate 12 (0x00 : Cslib.Crypto.Byte)) * 2 ^ 32 + 0) := by
  constructor
  · exact congrArg (natToFixedBytesBE 16) (by ring)
  · funext i
    apply Fin.ext
    have hff : os2ip (List.replicate 12 (0xff : Cslib.Crypto.Byte)) = 2 ^ 96 - 1 := by decide
    have h00 : os2ip (List.replicate 12 (0x00 : Cslib.Crypto.Byte)) = 0 := by decide
    rw [hff, h00]
    simp only [natToFixedBytesBE, Nat.zero_mul, Nat.add_zero, Nat.zero_div, Nat.zero_mod]
    have hpow : (2 ^ 96 - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ 128 := by decide
    rw [hpow]
    have hi : 8 * (16 - 1 - i.val) + 8 ≤ 128 := by omega
    have hsplit : 2 ^ 128 = 2 ^ (8 * (16 - 1 - i.val)) * (256 * 2 ^ (128 - 8 * (16 - 1 - i.val) - 8)) := by
      rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right]

private theorem sframeCtrHmacEncrypt_overlong_of_len (baseKey pt : List Cslib.Crypto.Byte)
    (hBase : Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80.Hash.B + (toStdBytes baseKey).length <
      Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80.Hash.max)
    (hgt : 16 * 2 ^ 32 < pt.length) (hlt : pt.length < 256 ^ 8) :
    let stdBase : Standards.Rfc9605.BaseKey Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80 :=
      ⟨toStdBytes baseKey, hBase⟩
    let stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80 :=
      fun k => some (Standards.Rfc9605.derive_key_salt _ k stdBase)
    (sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 baseKey ⟨0, 0⟩ [] pt).isSome = true ∧
      Standards.Rfc9605.encrypt stdKeyStore 0#64 0#64 [] (toStdBytes pt) = none := by
  intro stdBase stdKeyStore
  constructor
  · unfold sframeCtrHmacEncrypt
    have hv : (⟨0, 0⟩ : Header).Valid := by decide
    have hdk : (deriveKeySalt .aes128CtrHmacSha256_80 0 baseKey).isSome :=
      (deriveKeySalt_isSome_iff ..).mpr (by decide)
    obtain ⟨km, hkm⟩ := Option.isSome_iff_exists.mp hdk
    have hkmLen := deriveKeySalt_lengths hkm
    have hdn : (deriveNonce 12 km.salt 0).isSome := (deriveNonce_isSome_iff ..).mpr (by decide)
    obtain ⟨nonce, hnonce⟩ := Option.isSome_iff_exists.mp hdn
    have hnonceLen : nonce.length = 12 := deriveNonce_length hkmLen.2 hnonce
    simp only [CipherSuite.isCtrHmac, hv, decide_true, Bool.and_self, ↓reduceIte,
      Option.bind_eq_bind, hkm, Option.bind_some, CipherSuite.nonceLen, hnonce,
      CipherSuite.tagLen, Option.pure_def]
    have hctSome : (ctrHmacEncrypt 10 km.key nonce (frameAAD (encodeHeader ⟨0, 0⟩) []) pt).isSome = true :=
      ctrHmacEncrypt_isSome_of_lengths 10 km.key nonce _ pt hkmLen.1 hnonceLen (by decide)
        (by decide) hlt
    obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hctSome
    rw [hct, Option.bind_some]
    rfl
  · unfold Standards.Rfc9605.encrypt
    simp only [stdKeyStore, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hnot : ¬ (Standards.Rfc9605.Compound.AES_CTR.Length (toStdBytes pt).length ∧
        Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes 10
          (Standards.Rfc9605.encode_sframe_header 0#64 0#64 ++ []).length
          (toStdBytes pt).length) := by
      intro h
      have h1 := h.1
      rw [toStdBytes_length] at h1
      unfold Standards.Rfc9605.Compound.AES_CTR.Length at h1
      omega
    simp only [Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80, Standards.Rfc9605.Compound.toAEAD,
      Standards.Rfc9605.Compound.Encrypt]
    rw [dite_eq_right hnot]
    rfl

/-- **End-to-end SFrame overlong divergence (`DIVERGENT_OURS_WRONG`)**:
`sframeCtrHmacEncrypt` returns `some` on `pt.length = 2^36 + 16`, whereas
`Standards.Rfc9605.encrypt` returns `none`. -/
theorem sframeCtrHmacEncrypt_overlong_divergence :
    let baseKey : List Cslib.Crypto.Byte := List.replicate 16 0
    let pt : List Cslib.Crypto.Byte := List.replicate (2 ^ 36 + 16) 0
    let stdBase : Standards.Rfc9605.BaseKey Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80 :=
      ⟨toStdBytes baseKey, by decide⟩
    let stdKeyStore : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_128_CTR_HMAC_SHA256_80 :=
      fun k => some (Standards.Rfc9605.derive_key_salt _ k stdBase)
    (sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 baseKey ⟨0, 0⟩ [] pt).isSome = true ∧
      Standards.Rfc9605.encrypt stdKeyStore 0#64 0#64 [] (toStdBytes pt) = none := by
  exact sframeCtrHmacEncrypt_overlong_of_len (List.replicate 16 0) (List.replicate (2 ^ 36 + 16) 0)
    (by decide) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)

/-- **Design difference (`DIVERGENT_BOTH_VALID_DESIGN`, RFC 9605 Section 4.3)**:
For a non-minimal extended field carrying a value `< 8` (`[0x80, 0x05]`: `X=1, K=0 (len=1), KID=5`),
`Cslib.Crypto.Protocols.SFrame.parseHeader` strictly rejects (`none`), while
`Standards.Rfc9605.parse_ciphertext` accepts leniently and authenticates the received header bytes. -/
theorem parseHeader_nonminimal_small_value_diff :
    let bs : List Cslib.Crypto.Byte := [⟨0x80, by decide⟩, ⟨0x05, by decide⟩]
    parseHeader bs = none ∧
      Standards.Rfc9605.parse_ciphertext (toStdBytes bs) =
        some (5#64, 0#64, [0x80#8, 0x05#8], []) := by
  decide

/-- **Design difference (`DIVERGENT_BOTH_VALID_DESIGN`, RFC 9605 Section 4.3)**:
For a non-minimal extended field with a leading zero byte (`[0x90, 0x00, 0x08]`: `X=1, K=1 (len=2),
KID=8`), `Cslib.Crypto.Protocols.SFrame.parseHeader` strictly rejects (`none`), while
`Standards.Rfc9605.parse_ciphertext` accepts leniently and authenticates the received header bytes. -/
theorem parseHeader_nonminimal_leading_zero_diff :
    let bs : List Cslib.Crypto.Byte := [⟨0x90, by decide⟩, ⟨0x00, by decide⟩, ⟨0x08, by decide⟩]
    parseHeader bs = none ∧
      Standards.Rfc9605.parse_ciphertext (toStdBytes bs) =
        some (8#64, 0#64, [0x90#8, 0x00#8, 0x08#8], []) := by
  decide

private theorem ctrHmacEncrypt_sha256_domain_of_len (key : Vector Standards.Byte (16 + 32))
    (nonce : Vector Standards.Byte 12) (aad : List Cslib.Crypto.Byte)
    (hge : 2 ^ 61 ≤ aad.length) (hlt : aad.length < 256 ^ 8) :
    (ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad []).isSome = true ∧
      Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce (toStdBytes aad) [] = none := by
  constructor
  · exact ctrHmacEncrypt_isSome_of_lengths 10 _ _ aad [] (by simp) (by simp) (by decide) hlt (by decide)
  · unfold Standards.Rfc9605.Compound.Encrypt
    simp only [List.length_nil]
    have hnot : ¬ (Standards.Rfc9605.Compound.AES_CTR.Length 0 ∧
        Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes 10
          (toStdBytes aad).length 0) := by
      intro h
      have hmax := h.2.2.2.2.1
      rw [toStdBytes_length] at hmax
      dsimp only [Standards.Fips180.SHA256.bytes] at hmax
      omega
    rw [dite_eq_right hnot]

/-- **Boundary difference (`DIVERGENT_BOTH_VALID_DESIGN`, FIPS 180-4 SHA-256 input bound)**:
When `aad.length = 2^61` (below `2^64` so `i2osp 8` succeeds, but above FIPS 180-4's `< 2^61`-byte
SHA-256 domain), `ctrHmacEncrypt` returns `some` (extending SHA-256 totally modulo `2^64` bits),
whereas `Standards.Rfc9605.Compound.Encrypt` enforces `TagLengths` and returns `none`. -/
theorem ctrHmacEncrypt_sha256_domain_diff :
    let key : Vector Standards.Byte (16 + 32) := Vector.replicate 48 0x00#8
    let nonce : Vector Standards.Byte 12 := Vector.replicate 12 0x00#8
    let aad : List Cslib.Crypto.Byte := List.replicate (2 ^ 61) 0
    (ctrHmacEncrypt 10 (ofStdBytes key.toList) (ofStdBytes nonce.toList) aad []).isSome = true ∧
      Standards.Rfc9605.Compound.Encrypt Standards.Fips197.AES_128 Standards.Fips180.SHA256.bytes
        10 key nonce (toStdBytes aad) [] = none := by
  exact ctrHmacEncrypt_sha256_domain_of_len (Vector.replicate 48 0x00#8) (Vector.replicate 12 0x00#8)
    (List.replicate (2 ^ 61) 0) (by rw [List.length_replicate])
    (by rw [List.length_replicate]; omega)

/-! ## 10. Concrete non-vacuity witnesses -/

/-- Wrap any `Standards.Rfc9605.AEAD` as a `Cslib.Crypto.NonceCipher` to witness non-vacuity of
`AeadAgrees` for both concrete GCM cipher suites (`0x0004` and `0x0005`). -/
def stdAeadToNonceCipher (A : Standards.Rfc9605.AEAD) :
    NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) where
  encrypt k pt aad n :=
    if hk : k.length = A.Nk then
      if hn : n.length = A.Nn then
        ((A.Encrypt (Vector.mk (toStdBytes k).toArray (by simp [hk]))
            (Vector.mk (toStdBytes n).toArray (by simp [hn]))
            (toStdBytes aad) (toStdBytes pt)).map fun ct => ofStdBytes ct.toList).getD []
      else []
    else []
  decrypt k ct aad n :=
    if hk : k.length = A.Nk then
      if hn : n.length = A.Nn then
        (A.Decrypt (Vector.mk (toStdBytes k).toArray (by simp [hk]))
          (Vector.mk (toStdBytes n).toArray (by simp [hn]))
          (toStdBytes aad) (toStdBytes ct)).map ofStdBytes
      else none
    else none

private theorem match_aead_encrypt_congr (A : Standards.Rfc9605.AEAD)
    (k : Vector Standards.Byte A.Nk) (n : Vector Standards.Byte A.Nn)
    (aad : Standards.Bytes) {pt₁ pt₂ : Standards.Bytes} (hpt : pt₁ = pt₂)
    (ct : Vector Standards.Byte (pt₂.length + A.Nt))
    (hct : A.Encrypt k n aad pt₂ = some ct) :
    toStdBytes (((A.Encrypt k n aad pt₁).map fun c => ofStdBytes c.toList).getD []) = ct.toList := by
  subst hpt
  rw [hct]
  simp

/-- Non-vacuity witness: `stdAeadToNonceCipher A` satisfies `AeadAgrees A (fun _ _ => True)`
unconditionally for every `Standards.Rfc9605.AEAD` (including `AES_128_GCM_SHA256_128.AEAD` and
`AES_256_GCM_SHA512_128.AEAD`). -/
theorem aeadAgrees_stdAeadToNonceCipher (A : Standards.Rfc9605.AEAD) :
    AeadAgrees (stdAeadToNonceCipher A) A (fun _ _ => True) := by
  constructor
  · intro k n aad pt ct hct
    have hkv : Vector.mk k.toList.toArray (by simp) = k := by
      apply Vector.toList_inj.1; simp
    have hnv : Vector.mk n.toList.toArray (by simp) = n := by
      apply Vector.toList_inj.1; simp
    simp only [stdAeadToNonceCipher, ofStdBytes_length, Vector.length_toList, ↓reduceDIte,
      toStdBytes_ofStdBytes]
    rw [hkv, hnv]
    exact match_aead_encrypt_congr A k n aad (toStdBytes_ofStdBytes pt) ct hct
  · intro k n aad ct _
    have hkv : Vector.mk k.toList.toArray (by simp) = k := by
      apply Vector.toList_inj.1; simp
    have hnv : Vector.mk n.toList.toArray (by simp) = n := by
      apply Vector.toList_inj.1; simp
    simp only [stdAeadToNonceCipher, ofStdBytes_length, Vector.length_toList, ↓reduceDIte,
      toStdBytes_ofStdBytes, Option.map_map]
    rw [hkv, hnv]
    cases A.Decrypt k n aad ct <;> simp

/-- Non-vacuity witness: `Header.Valid` and header encoding/parsing equivalence on RFC 9605
Appendix C.1 vectors (`(0,0)`, `(1,0)`, `(0, 0xff)`, `(0xff, 0x0100)`, `(0, 0xffffffffffffffff)`). -/
example :
    toStdBytes (encodeHeader ⟨0, 0⟩) = Standards.Rfc9605.encode_sframe_header 0#64 0#64 ∧
    toStdBytes (encodeHeader ⟨1, 0⟩) = Standards.Rfc9605.encode_sframe_header 0#64 1#64 ∧
    toStdBytes (encodeHeader ⟨0, 0xff⟩) = Standards.Rfc9605.encode_sframe_header 0xff#64 0#64 ∧
    toStdBytes (encodeHeader ⟨0xff, 0x0100⟩) =
      Standards.Rfc9605.encode_sframe_header 0x0100#64 0xff#64 ∧
    toStdBytes (encodeHeader ⟨0, 0xffffffffffffffff⟩) =
      Standards.Rfc9605.encode_sframe_header 0xffffffffffffffff#64 0#64 := by
  exact ⟨encodeHeader_eq_encode_sframe_header 0#64 0#64,
    encodeHeader_eq_encode_sframe_header 0#64 1#64,
    encodeHeader_eq_encode_sframe_header 0xff#64 0#64,
    encodeHeader_eq_encode_sframe_header 0x0100#64 0xff#64,
    encodeHeader_eq_encode_sframe_header 0xffffffffffffffff#64 0#64⟩

/-- Non-vacuity witness: `BaseKey`, `AES_CTR.Length`, `TagLengths`, and `SenderKeys.KID` /
`MLS.KID` (RFC 9605 Figure 9 examples) preconditions are all concretely satisfiable. -/
example :
    (toStdSuite .aes128CtrHmacSha256_80).Hash.B + (List.replicate 16 (0 : Cslib.Crypto.Byte)).length <
      (toStdSuite .aes128CtrHmacSha256_80).Hash.max ∧
    Standards.Rfc9605.Compound.AES_CTR.Length 16 ∧
    Standards.Rfc9605.Compound.TagLengths Standards.Fips180.SHA256.bytes 10 1 16 ∧
    (Standards.Rfc9605.SenderKeys.KID 4 3 1 (by decide)).toNat = senderKeysKid 4 3 1 ∧
    (Standards.Rfc9605.MLS.KID 6 4 0 3 14 (by decide)).toNat = 0x3e ∧
    (Standards.Rfc9605.MLS.KID 6 4 2 2 16 (by decide)).toNat = 0x820 := by
  refine ⟨by decide, by decide, by decide, senderKeysKid_eq_std 4 3 1 (by decide), ?_, ?_⟩
  · rw [mlsKid_eq_std]; decide
  · rw [mlsKid_eq_std]; decide

/-- Non-vacuity witness: concrete instantiation of `sframeEncryptWith_aes128Gcm_eq_std` and
`sframeEncryptWith_aes256Gcm_eq_std` with `stdAeadToNonceCipher` and a concrete keystore. -/
example :
    let stdKs128 : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_128_GCM_SHA256_128 :=
      fun _ => some (Vector.replicate 16 0x00#8, Vector.replicate 12 0x00#8)
    let ks128 : ℕ → Option KeyMaterial :=
      fun _ => some { key := List.replicate 16 0, salt := List.replicate 12 0 }
    (sframeEncryptWith (stdAeadToNonceCipher Standards.Rfc9605.AES_128_GCM_SHA256_128.AEAD)
      .aes128GcmSha256_128 ks128 ⟨0, 0⟩ [] []).map toStdBytes =
      Standards.Rfc9605.encrypt stdKs128 0#64 0#64 [] [] := by
  intro stdKs128 ks128
  refine sframeEncryptWith_aes128Gcm_eq_std
    (aeadAgrees_stdAeadToNonceCipher Standards.Rfc9605.AES_128_GCM_SHA256_128.AEAD)
    (fun _ => by decide)
    0#64 0#64 [] [] (by decide) (by decide)

example :
    let stdKs256 : Standards.Rfc9605.KeyStore Standards.Rfc9605.AES_256_GCM_SHA512_128 :=
      fun _ => some (Vector.replicate 32 0x00#8, Vector.replicate 12 0x00#8)
    let ks256 : ℕ → Option KeyMaterial :=
      fun _ => some { key := List.replicate 32 0, salt := List.replicate 12 0 }
    (sframeEncryptWith (stdAeadToNonceCipher Standards.Rfc9605.AES_256_GCM_SHA512_128.AEAD)
      .aes256GcmSha512_128 ks256 ⟨0, 0⟩ [] []).map toStdBytes =
      Standards.Rfc9605.encrypt stdKs256 0#64 0#64 [] [] := by
  intro stdKs256 ks256
  refine sframeEncryptWith_aes256Gcm_eq_std
    (aeadAgrees_stdAeadToNonceCipher Standards.Rfc9605.AES_256_GCM_SHA512_128.AEAD)
    (fun _ => by decide)
    0#64 0#64 [] [] (by decide) (by decide)

end SpecEquiv.Rfc9605SFrame
