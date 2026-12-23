import Standards.Fips197.Fast
import Standards.Sp80038c.Fast
import Standards.Sp80038d.Fast

/-!
# RFC 5116, An Interface and Algorithms for Authenticated Encryption (January 2008)

Octet strings are `Bytes`. A mode of operation on bit strings reads each octet from its most significant bit.
-/
namespace Standards.Rfc5116
open Fips197 (AES_128 AES_256)

/-! ## 2 AEAD interface, 4 requirements on AEAD algorithm specifications -/

/-- 2, 4: an AEAD algorithm. `C_LEN` relates the length of the plaintext to that of the ciphertext, and FAIL is
`none`. An algorithm without a maximum gives an `AEAD` for every value of that maximum. -/
structure AEAD where
  K_LEN : Nat
  P_MAX : Nat
  A_MAX : Nat
  N_MIN : Nat
  N_MAX : Nat
  C_MAX : Nat
  C_LEN : Nat → Nat
  encrypt : (K : Vector Byte K_LEN) → (N P A : Bytes) →
    (h : N_MIN ≤ N.length ∧ N.length ≤ N_MAX ∧ P.length ≤ P_MAX ∧ A.length ≤ A_MAX := by bound) →
    Vector Byte (C_LEN P.length)
  decrypt : (K : Vector Byte K_LEN) → (N A C : Bytes) →
    (h : N_MIN ≤ N.length ∧ N.length ≤ N_MAX ∧ A.length ≤ A_MAX ∧ C.length ≤ C_MAX := by bound) → Option Bytes
  sizes : 1 ≤ K_LEN ∧ K_LEN ≤ 255 ∧ 0 < P_MAX ∧ 0 < A_MAX ∧ N_MIN ≤ N_MAX := by decide
  le_C_LEN : ∀ p, p ≤ C_LEN p := by omega
  le_C_MAX : ∀ p ≤ P_MAX, C_LEN p ≤ C_MAX := by omega
  eq_C_MAX : ∃ p ≤ P_MAX, C_LEN p = C_MAX := by exact ⟨_, Nat.le_refl _, by decide⟩

/-- 4: the recommended limits. -/
def AEAD.Recommended (X : AEAD) : Prop := 2 ^ 16 ≤ X.P_MAX ∧ 2 ^ 16 ≤ X.A_MAX ∧ X.N_MIN ≤ 12 ∧ 12 ≤ X.N_MAX

/-- 4: the same for a randomized or stateful algorithm, which may take no nonce but the empty one. -/
def AEAD.RecommendedStateful (X : AEAD) : Prop := X.Recommended ∨ 2 ^ 16 ≤ X.P_MAX ∧ 2 ^ 16 ≤ X.A_MAX ∧ X.N_MAX = 0

/-- 2.1: encryption of inputs of any length, where `none` is the error code. -/
def AEAD.tryEncrypt (X : AEAD) (K : Vector Byte X.K_LEN) (N P A : Bytes) : Option (Vector Byte (X.C_LEN P.length)) :=
  if h : X.N_MIN ≤ N.length ∧ N.length ≤ X.N_MAX ∧ P.length ≤ X.P_MAX ∧ A.length ≤ X.A_MAX then
    some (X.encrypt K N P A h)
  else none

/-- 2.1, 2.2: decryption of inputs of any length, where `none` is the error code or FAIL. -/
def AEAD.tryDecrypt (X : AEAD) (K : Vector Byte X.K_LEN) (N A C : Bytes) : Option Bytes :=
  if h : X.N_MIN ≤ N.length ∧ N.length ≤ X.N_MAX ∧ A.length ≤ X.A_MAX ∧ C.length ≤ X.C_MAX then
    X.decrypt K N A C h
  else none

/-- 2.1: the nonces of all invocations of encryption under a key. -/
def PermittedNonces (nonces : List Bytes) : Prop :=
  (nonces.Nodup ∨ ∀ N ∈ nonces, N.length = 0) ∧ ([] ∈ nonces → ∀ N ∈ nonces, N.length = 0)

/-- 2.1, 3: the number of octets in a nonce. -/
def RecommendedLength (octets : Nat) : Prop := octets ≠ 0 → octets = 12

/-- 2.2. -/
def AEAD.Authentic (X : AEAD) (K : Vector Byte X.K_LEN) (N A C : Bytes) : Prop :=
  ∃ P h, C = X.encrypt K N P A h

/-- 2.2, 7: decryption returns the plaintext that was encrypted. -/
class AEAD.Correct (X : AEAD) : Prop where
  decrypt_encrypt : ∀ K N P A h h', X.decrypt K N A (X.encrypt K N P A h) h' = some P

/-- 2.3: the position of the ciphertext in the application's data, and those of the other data that decryption
needs. -/
def RecommendedPosition (C : Nat) (others : List Nat) : Prop := ∀ i ∈ others, i < C

/-! ## 3 Guidance on the use of AEAD algorithms -/

/-- 3: the nonces of an application, where `unique` says that it can meet the requirement of uniqueness. -/
def PermittedEmpty (unique : Bool) (nonces : List Bytes) : Prop := ¬unique → ∀ N ∈ nonces, N.length = 0

/-- 3.1: the nonce value that is stored, and those that are used until another is stored. -/
def RecommendedCheckpoint (stored : Nat) (used : List Nat) : Prop := ∀ N ∈ used, N < stored

/-- Figure 1. -/
def nonce {F C : Nat} (Fixed : Vector Byte F) (Counter : BitVec (8 * C)) : Vector Byte (F + C) :=
  Fixed ++ bytesBE Counter

/-- 3.2: the numbers of octets in the Fixed and Counter fields that an implementation supports. -/
def RecommendedSupport (supported : (F C : Nat) → Prop) : Prop := supported 8 4

/-- 3.2: the Counter fields of the successive nonces of a device. -/
def PermittedCounters {C : Nat} (Counters : List (BitVec (8 * C))) : Prop := Counters.Pairwise (· < ·)

def RecommendedCounters {C : Nat} (Counters : List (BitVec (8 * C))) : Prop :=
  ∀ i : Fin Counters.length, Counters[i].toNat = i

/-- 3.2, 3.2.1: the Fixed fields, or the Fixed-Distinct fields, of the devices that share a key. -/
def PermittedFixed {F : Nat} (Fixed : List (Vector Byte F)) : Prop := Fixed.Nodup

/-- 3.2.1: the Fixed-Common fields of all nonces under a key. -/
def PermittedCommon {I : Nat} (FixedCommon : List (Vector Byte I)) : Prop :=
  ∀ x ∈ FixedCommon, ∀ y ∈ FixedCommon, x = y

/-- Figure 2: the explicit part, and the nonce from its two parts. -/
def explicit {D C : Nat} (FixedDistinct : Vector Byte D) (Counter : BitVec (8 * C)) : Vector Byte (D + C) :=
  FixedDistinct ++ bytesBE Counter

def reconstruct {I E : Nat} (FixedCommon : Vector Byte I) (explicit : Vector Byte E) : Vector Byte (I + E) :=
  FixedCommon ++ explicit

/-- 3.3: the AD input as a function of its data elements. -/
def PermittedAD {α : Type} (A : α → Bytes) : Prop := ∀ x y, A x = A y → x = y

/-- 3.3: the plaintext as a function of its data elements, with the AD input that may be used to parse it. -/
def PermittedPlaintext {α : Type} (P A : α → Bytes) : Prop := ∀ x y, P x = P y → A x = A y → x = y

/-- 3.4: the ESP packet, from its fields. -/
def ESP (X : AEAD) (K : Vector Byte X.K_LEN)
    (SPI SequenceNumber Salt IV RestOfPayloadData TFCpadding Padding PadLength NextHeader : Bytes) : Option Bytes := do
  let P := RestOfPayloadData ++ TFCpadding ++ Padding ++ PadLength ++ NextHeader
  let N := Salt ++ IV
  let A := SPI ++ SequenceNumber
  let C ← X.tryEncrypt K N P A
  return SPI ++ SequenceNumber ++ IV ++ C

/-! ## 5 AEAD algorithms -/

/-- 5.1: the lengths in bits that are passed to GCM. -/
def lengthsGCM : Sp80038d.Supported where
  P len := len ≤ 8 * (2 ^ 36 - 32) ∧ 8 ∣ len
  A len := len ≤ 8 * (2 ^ 61 - 1) ∧ 8 ∣ len
  IV len := len = 8 * 12
  permittedP _ h := by simp [Sp80038d.PermittedP] at *; omega
  permittedA _ h := by simp [Sp80038d.PermittedA] at *; omega
  permittedIV _ h := by simp [Sp80038d.PermittedIV] at *; omega

/-- 5.1: GCM on octets, with the tag appended to the ciphertext. -/
def encryptGCM (CIPH_K : Fips197.Block → Fips197.Block) (N P A : Bytes)
    (h : N.length = 12 ∧ P.length ≤ 2 ^ 36 - 32 ∧ A.length ≤ 2 ^ 61 - 1 := by bound) : Vector Byte (P.length + 16) :=
  let (C, T) := Sp80038d.GCM_AE (onBits CIPH_K) lengthsGCM 128 (bitsOfBytesMsb N) (bitsOfBytesMsb P) (bitsOfBytesMsb A)
    (by simp [lengthsGCM]; omega)
  bytesOfBitsMsb ((C ++ T).cast (by simp; omega))

def decryptGCM (CIPH_K : Fips197.Block → Fips197.Block) (N A C : Bytes) : Option Bytes :=
  if _ : C.length < 16 then none else do
    let C' := bitsOfBytesMsb (first (C.length - 16) C)
    let T := bitsOfBytesMsb (C.drop (C.length - 16))
    let P ← Sp80038d.GCM_AD (onBits CIPH_K) lengthsGCM 128 (bitsOfBytesMsb N) C' (bitsOfBytesMsb A) T
    return bytesOfBitsMsb (n := C.length - 16) (P.cast (by bound))

/-- 5.1, with `P_MAX` of erratum 5219 and `C_MAX` to match. -/
abbrev AEAD_AES_128_GCM : AEAD where
  K_LEN := 16
  P_MAX := 2 ^ 36 - 32
  A_MAX := 2 ^ 61 - 1
  N_MIN := 12
  N_MAX := 12
  C_MAX := 2 ^ 36 - 16
  C_LEN p := p + 16
  encrypt K N P A _ := encryptGCM (AES_128 · K) N P A
  decrypt K N A C _ := decryptGCM (AES_128 · K) N A C

/-- 5.2. -/
abbrev AEAD_AES_256_GCM : AEAD :=
  { AEAD_AES_128_GCM with
    K_LEN := 32
    encrypt K N P A _ := encryptGCM (AES_256 · K) N P A
    decrypt K N A C _ := decryptGCM (AES_256 · K) N A C
    sizes := by decide }

open Sp80038c in
/-- Octet strings are valid inputs of CCM if their lengths meet A.1 of SP 800-38C. -/
theorem valid_octets {t q : Nat} [Parameters t q] {N A P : Bytes}
    (h : N.length + q = 15 ∧ P.length < 2 ^ (8 * q) ∧ A.length < 2 ^ 64) :
    (appendixA t q).validN (bitsOfBytesMsb N) ∧ (appendixA t q).validA (bitsOfBytesMsb A) ∧
      (appendixA t q).validP (bitsOfBytesMsb P) := by
  have := Parameters.bounds t q
  simp [appendixA, validNlen, validAlen, validPlen, h, Nat.dvd_mul_right]; omega

/-- 5.3: CCM on octets, with the functions of its Appendix A. -/
def encryptCCM (CIPH_K : Fips197.Block → Fips197.Block) (t q : Nat) [Sp80038c.Parameters t q] (N P A : Bytes)
    (h : N.length + q = 15 ∧ P.length < 2 ^ (8 * q) ∧ A.length < 2 ^ 64 := by bound) : Vector Byte (P.length + t) :=
  let C := Sp80038c.generationEncryption (onBits CIPH_K) (Sp80038c.appendixA t q)
    (bitsOfBytesMsb N) (bitsOfBytesMsb P) (bitsOfBytesMsb A) (valid_octets h)
  bytesOfBitsMsb (C.cast (by simp; omega))

def decryptCCM (CIPH_K : Fips197.Block → Fips197.Block) (t q : Nat) [Sp80038c.Parameters t q] (N A C : Bytes) :
    Option Bytes := do
  let P ← Sp80038c.decryptionVerification (onBits CIPH_K) (Sp80038c.appendixA t q)
    (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb C)
  return bytesOfBitsMsb (n := C.length - t) (P.cast (by simp; omega))

instance : Sp80038c.Parameters 16 3 := ⟨by decide, by decide⟩

/-- 5.3. -/
abbrev AEAD_AES_128_CCM : AEAD where
  K_LEN := 16
  P_MAX := 2 ^ 24 - 1
  A_MAX := 2 ^ 64 - 1
  N_MIN := 12
  N_MAX := 12
  C_MAX := 2 ^ 24 + 15
  C_LEN p := p + 16
  encrypt K N P A _ := encryptCCM (AES_128 · K) 16 3 N P A
  decrypt K N A C _ := decryptCCM (AES_128 · K) 16 3 N A C

/-- 5.4. -/
abbrev AEAD_AES_256_CCM : AEAD :=
  { AEAD_AES_128_CCM with
    K_LEN := 32
    encrypt K N P A _ := encryptCCM (AES_256 · K) 16 3 N P A
    decrypt K N A C _ := decryptCCM (AES_256 · K) 16 3 N A C
    sizes := by decide }

/-! ## 6 IANA considerations -/

/-- 6: the entries of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 1 => AEAD_AES_128_GCM
  | 2 => AEAD_AES_256_GCM
  | 3 => AEAD_AES_128_CCM
  | 4 => AEAD_AES_256_CCM
  | _ => none

/-- 6: the numbers that are reserved for private use. -/
def PrivateUse (number : Nat) : Prop := 32768 ≤ number ∧ number ≤ 65535

/-- 6: the name and the number of an entry. -/
def PermittedEntry (name : String) (number : Nat) : Prop :=
  "AEAD".toList <+: name.toList ∧ 0 < number ∧ ¬PrivateUse number

/-- 6: the number of a new entry is the smallest positive number that is available. -/
def RecommendedNumber (assigned : Nat → Prop) (number : Nat) : Prop :=
  let available n := 0 < n ∧ ¬assigned n ∧ ¬PrivateUse n
  available number ∧ ∀ n < number, ¬available n

end Standards.Rfc5116
