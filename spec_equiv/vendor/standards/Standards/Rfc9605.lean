import Standards.Rfc5116
import Standards.Rfc5869
import Standards.Rfc9420
import Standards.Sp80038a

/-!
# RFC 9605, Secure Frame (SFrame) (August 2024), with the verified errata 8321, 8565 and 8703

`+` on byte strings is `++`, `xor` is `^^^`, `<<` is `<<<`, and the string `""` is `[]`. A KID or a CTR has 64 bits.
Every failure is `none`. A clause stands before the first clause that uses it, so 4.4.1 follows 4.4.4 and Table 1
follows 4.5.1.
-/
namespace Standards.Rfc9605
open Rfc2104 (HMAC)
open Rfc5869 (HKDF_Extract HKDF_Expand)
open Rfc8032 (ascii)

/-! ## 4 SFrame -/

/-- 4.4.3: for a number that fits. -/
def encode_big_endian (x n : Nat) (h : x < 2 ^ (8 * n) := by bound) : Vector Byte n := bytesBE (.ofNatLT x h)

/-- 4.3: the minimum number of bytes required for a value that is not zero. -/
def minimum (x : BitVec 64) : Nat := x.toNat.log2 / 8 + 1

theorem minimum_bounds (x : BitVec 64) : x.toNat < 2 ^ (8 * minimum x) ∧ minimum x ≤ 8 := by
  have : x.toNat.log2 < 64 := if h : x.toNat = 0 then by simp [h] else (Nat.log2_lt h).2 x.isLt
  exact ⟨Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold minimum; omega)),
    by unfold minimum; omega⟩

/-- 4.3: a compact unsigned integer as its flag, its field in the config byte and the bytes after that byte. -/
def compact (x : BitVec 64) : BitVec 1 × BitVec 3 × Bytes :=
  have := minimum_bounds x
  if h : x.toNat ≤ 7 then (0, .ofNatLT x.toNat (by omega), [])
  else (1, .ofNatLT (minimum x - 1) (by omega), encode_big_endian x.toNat (minimum x))

/-- Figure 3. -/
def encode_sframe_header (CTR KID : BitVec 64) : Bytes :=
  let (X, K, KID) := compact KID
  let (Y, C, CTR) := compact CTR
  let config : Byte := X ++ K ++ Y ++ C
  config :: KID ++ CTR

/-- 4.3: the integer that a flag and a field give at the start of `rest`, and what follows it. -/
def parse_compact (flag : BitVec 1) (field : BitVec 3) (rest : Bytes) : Option (BitVec 64 × Bytes) :=
  if flag = 0 then some (field.setWidth 64, rest) else
  let length := field.toNat + 1
  if _ : length ≤ rest.length then some (.ofNat 64 (natOfBytesBE (first length rest)), rest.drop length) else none

/-- Figure 2: KID, CTR, the header and the output of the AEAD. -/
def parse_ciphertext : (sframe_ciphertext : Bytes) → Option (BitVec 64 × BitVec 64 × Bytes × Bytes)
  | [] => none
  | config :: rest => do
    let (X, K, Y, C) := (config.extractLsb' 7 1, config.extractLsb' 4 3, config.extractLsb' 3 1, config.extractLsb' 0 3)
    let (KID, rest') ← parse_compact X K rest
    let (CTR, ciphertext) ← parse_compact Y C rest'
    let header := config :: first (rest.length - ciphertext.length) rest
    return (KID, CTR, header, ciphertext)

/-- 4.3: the combinations (KID, CTR) of all encryption operations. -/
def PermittedHeaders (used : List (BitVec 64 × BitVec 64)) : Bool := used.Nodup

/-- 4.4: an AEAD algorithm, which refuses inputs that are too long. -/
structure AEAD where
  (Nk Nn Nt : Nat)
  Encrypt : (key : Vector Byte Nk) → (nonce : Vector Byte Nn) → (aad pt : Bytes) → Option (Vector Byte (pt.length + Nt))
  Decrypt : (key : Vector Byte Nk) → (nonce : Vector Byte Nn) → (aad ct : Bytes) → Option Bytes

/-- 4.4, 4.5: a cipher suite. A nonce has room for a CTR, and HKDF admits the labels and the lengths of output. -/
structure CipherSuite where
  cipher_suite : BitVec 16
  Hash : Hash
  AEAD : AEAD
  sizes : 8 ≤ AEAD.Nn ∧ AEAD.Nk ≤ 255 * Hash.L ∧ AEAD.Nn ≤ 255 * Hash.L ∧
    Hash.B + Hash.L + (23 + 8 + 2) + 1 < Hash.max := by decide

variable (suite : CipherSuite)

/-- 4.4. -/
abbrev CipherSuite.Nh : Nat := suite.Hash.L

/-- 4.4.1: a `base_key`, of a length that HKDF admits. -/
abbrev BaseKey := {base_key : Bytes // suite.Hash.B + base_key.length < suite.Hash.max}

/-- 4.4.2. -/
def derive_key_salt (KID : BitVec 64) (base_key : BaseKey suite) :
    Vector Byte suite.AEAD.Nk × Vector Byte suite.AEAD.Nn :=
  have := suite.sizes
  have := base_key.2
  let KID := bytesBE (n := 8) KID
  let cipher_suite := bytesBE (n := 2) suite.cipher_suite
  let sframe_secret := HKDF_Extract suite.Hash [] base_key
  let sframe_key_label := ascii "SFrame 1.0 Secret key " ++ KID ++ cipher_suite
  let sframe_key := HKDF_Expand suite.Hash sframe_secret sframe_key_label suite.AEAD.Nk
    (h := by simp +zetaDelta [ascii]; omega)
  let sframe_salt_label := ascii "SFrame 1.0 Secret salt " ++ KID ++ cipher_suite
  let sframe_salt := HKDF_Expand suite.Hash sframe_secret sframe_salt_label suite.AEAD.Nn
    (h := by simp +zetaDelta [ascii]; omega)
  (sframe_key, sframe_salt)

/-- 4.4.3: `key_store`, which may have no entry for a KID. -/
abbrev KeyStore := BitVec 64 → Option (Vector Byte suite.AEAD.Nk × Vector Byte suite.AEAD.Nn)

theorem CTR_fits (CTR : BitVec 64) : CTR.toNat < 2 ^ (8 * suite.AEAD.Nn) :=
  Nat.lt_of_lt_of_le CTR.isLt (Nat.pow_le_pow_right (by decide) (by have := suite.sizes; omega))

variable {suite}

/-- 4.4.3. -/
def encrypt (key_store : KeyStore suite) (CTR KID : BitVec 64) (metadata plaintext : Bytes) : Option Bytes := do
  let (sframe_key, sframe_salt) ← key_store KID
  let ctr := encode_big_endian CTR.toNat suite.AEAD.Nn (CTR_fits suite CTR)
  let nonce := sframe_salt ^^^ ctr
  let header := encode_sframe_header CTR KID
  let aad := header ++ metadata
  let ciphertext ← suite.AEAD.Encrypt sframe_key nonce aad plaintext
  return header ++ ciphertext

/-- 4.4.4. -/
def decrypt (key_store : KeyStore suite) (metadata sframe_ciphertext : Bytes) : Option Bytes := do
  let (KID, CTR, header, ciphertext) ← parse_ciphertext sframe_ciphertext
  let (sframe_key, sframe_salt) ← key_store KID -- no key available for the KID
  let ctr := encode_big_endian CTR.toNat suite.AEAD.Nn (CTR_fits suite CTR)
  let nonce := sframe_salt ^^^ ctr
  let aad := header ++ metadata
  suite.AEAD.Decrypt sframe_key nonce aad ciphertext

/-- 4.4.1: what a client stores for a KID. A key is marked for encryption, with the next CTR, or for decryption. -/
inductive Stored (suite : CipherSuite)
  | encryption (base_key : BaseKey suite) (next : Nat := 0)
  | decryption (base_key : BaseKey suite)

abbrev Client (suite : CipherSuite) := BitVec 64 → Option (Stored suite)

/-- 4.4.1: encryption also returns the client with the CTR incremented. It is refused once all CTR values are used. -/
def Client.encrypt (client : Client suite) (KID : BitVec 64) (metadata plaintext : Bytes) :
    Option (Bytes × Client suite) := do
  let .encryption base_key next ← client KID | none
  if _ : next < 2 ^ 64 then
    let key_store : KeyStore suite := fun KID => derive_key_salt suite KID base_key
    let ciphertext ← Rfc9605.encrypt key_store (.ofNatLT next (by bound)) KID metadata plaintext
    return (ciphertext, fun k => if k = KID then some (.encryption base_key (next + 1)) else client k)
  else none

def Client.decrypt (client : Client suite) (metadata sframe_ciphertext : Bytes) : Option Bytes :=
  let key_store : KeyStore suite := fun KID => do
    let .decryption base_key ← client KID | none
    derive_key_salt suite KID base_key
  Rfc9605.decrypt key_store metadata sframe_ciphertext

/-- 4.1, 4.4.1: the keys of all encryption operations, each with a number for its sender. -/
def PermittedSenders (uses : List (BaseKey suite × Nat)) : Bool := ∀ x ∈ uses, ∀ y ∈ uses, x.1 = y.1 → x.2 = y.2

/-- 4.4.1: the keys that a client has marked for encryption and for decryption. -/
def PermittedMarks (encryption decryption : List (BaseKey suite)) : Bool := ∀ x ∈ encryption, x ∉ decryption

/-- 4.5: an algorithm of RFC 5116 whose ciphertext is `Nt` bytes longer than the plaintext. -/
abbrev AEAD.ofRfc5116 (X : Rfc5116.AEAD) (Nn Nt : Nat) (h : ∀ p, X.C_LEN p = p + Nt := by intro; rfl) : AEAD where
  Nk := X.K_LEN
  Nn := Nn
  Nt := Nt
  Encrypt key nonce aad pt := (X.tryEncrypt key nonce pt aad).map (·.cast (h _))
  Decrypt key nonce aad ct := X.tryDecrypt key nonce aad ct

/-! The compound AEAD. `AES` has keys of `Nka` bytes, and `Nh` is `Hash.L`. -/
namespace Compound
open Sp80038a
variable {Nka : Nat} (AES : Fips197.Block → Vector Byte Nka → Fips197.Block) (Hash : Hash) (Nt : Nat)

/-- 4.5.1: the counter blocks of CTR mode for a string of `l` bits. The last four bytes are incremented. -/
def counterBlocks (initial_counter : Vector Byte 16) (l : Nat) (h : 1 ≤ l) : Vector (Block 128) (count l 128) :=
  counters (incrementLSB 32 ·) (first 128 (bitsOfBytesMsb initial_counter)) _ (count_rest 128 h).2.1

/-- 4.5.1: at most `2^32` blocks. -/
abbrev AES_CTR.Length (l : Nat) : Prop := l ≤ 16 * 2 ^ 32

/-- 4.5.1: CTR mode on bytes. -/
def AES_CTR.Encrypt (enc_key : Vector Byte Nka) (initial_counter : Vector Byte 16) (pt : Bytes)
    (_h : Length pt.length := by bound) : Vector Byte pt.length :=
  let P := bitsOfBytesMsb pt
  if h : 1 ≤ len(P) then
    let C := CTR_Encryption (onBits (AES · enc_key)) (counterBlocks initial_counter _ h) (.ofBits 128 P)
    bytesOfBitsMsb (C.toBits.cast (by have := count_rest 128 h; bound))
  else #v[].cast (by bound)

def AES_CTR.Decrypt (enc_key : Vector Byte Nka) (initial_counter : Vector Byte 16) (ct : Bytes)
    (_h : Length ct.length := by bound) : Vector Byte ct.length :=
  let C := bitsOfBytesMsb ct
  if h : 1 ≤ len(C) then
    let P := CTR_Decryption (onBits (AES · enc_key)) (counterBlocks initial_counter _ h) (.ofBits 128 C)
    bytesOfBitsMsb (P.toBits.cast (by have := count_rest 128 h; bound))
  else #v[].cast (by bound)

/-- 4.5.1. -/
def derive_subkeys (sframe_key : Vector Byte (Nka + Hash.L)) : Vector Byte Nka × Vector Byte Hash.L :=
  let enc_key := first Nka sframe_key
  let auth_key := first Hash.L (sframe_key.toList.drop Nka)
  (enc_key, auth_key)

def truncate (tag : Bytes) (n : Nat) (h : n ≤ tag.length := by bound) : Vector Byte n := first n tag

/-- 4.5.1: the lengths of `aad` and `ct`, and the value of `Nt`, that the encodings and HMAC admit. -/
abbrev TagLengths (aad ct : Nat) : Prop :=
  aad < 2 ^ 64 ∧ ct < 2 ^ 64 ∧ Nt < 2 ^ 64 ∧ Hash.B + (8 + 8 + 8 + 12 + aad + ct) < Hash.max ∧ Nt ≤ Hash.L

def compute_tag (auth_key : Vector Byte Hash.L) (nonce : Vector Byte 12) (aad ct : Bytes)
    (h : TagLengths Hash Nt aad.length ct.length := by bound) : Vector Byte Nt :=
  have := Hash.sizes
  let aad_len := encode_big_endian aad.length 8
  let ct_len := encode_big_endian ct.length 8
  let tag_len := encode_big_endian Nt 8
  let auth_data := (aad_len ++ ct_len ++ tag_len ++ nonce).toList ++ aad ++ ct
  let tag := HMAC Hash auth_key auth_data
  truncate tag Nt

/-- 4.5.1: the last `tag_len` bytes are the tag. -/
def split_ct (ct : Bytes) (tag_len : Nat) : Option (Bytes × Vector Byte tag_len) :=
  if _ : tag_len ≤ ct.length then some (first (ct.length - tag_len) ct, first tag_len (ct.drop (ct.length - tag_len)))
  else none

def Encrypt (key : Vector Byte (Nka + Hash.L)) (nonce : Vector Byte 12) (aad pt : Bytes) :
    Option (Vector Byte (pt.length + Nt)) :=
  if _ : AES_CTR.Length pt.length ∧ TagLengths Hash Nt aad.length pt.length then
    let (enc_key, auth_key) := derive_subkeys Hash key
    let initial_counter := nonce ++ bytesBE (n := 4) 0x00000000
    let ct := AES_CTR.Encrypt AES enc_key initial_counter pt
    let tag := compute_tag Hash Nt auth_key nonce aad ct
    some (ct ++ tag)
  else none

def Decrypt (key : Vector Byte (Nka + Hash.L)) (nonce : Vector Byte 12) (aad ct : Bytes) : Option Bytes := do
  let (inner_ct, tag) ← split_ct ct Nt
  if _ : AES_CTR.Length inner_ct.length ∧ TagLengths Hash Nt aad.length inner_ct.length then
    let (enc_key, auth_key) := derive_subkeys Hash key
    let candidate_tag := compute_tag Hash Nt auth_key nonce aad inner_ct
    if tag ≠ candidate_tag then none -- Authentication Failure
    let initial_counter := nonce ++ bytesBE (n := 4) 0x00000000
    return AES_CTR.Decrypt AES enc_key initial_counter inner_ct
  else none

/-- 4.5.1: the AEAD. -/
abbrev toAEAD : AEAD where
  Nk := Nka + Hash.L
  Nn := 12
  Nt := Nt
  Encrypt := Encrypt AES Hash Nt
  Decrypt := Decrypt AES Hash Nt

end Compound

section
open Fips180 Fips197 Rfc5116

/-- Table 1, with the values of Table 2. -/
abbrev AES_128_CTR_HMAC_SHA256_80 : CipherSuite :=
  { cipher_suite := 0x0001, Hash := SHA256.bytes, AEAD := Compound.toAEAD AES_128 SHA256.bytes 10 }
abbrev AES_128_CTR_HMAC_SHA256_64 : CipherSuite :=
  { cipher_suite := 0x0002, Hash := SHA256.bytes, AEAD := Compound.toAEAD AES_128 SHA256.bytes 8 }
abbrev AES_128_CTR_HMAC_SHA256_32 : CipherSuite :=
  { cipher_suite := 0x0003, Hash := SHA256.bytes, AEAD := Compound.toAEAD AES_128 SHA256.bytes 4 }
abbrev AES_128_GCM_SHA256_128 : CipherSuite :=
  { cipher_suite := 0x0004, Hash := SHA256.bytes, AEAD := .ofRfc5116 AEAD_AES_128_GCM 12 16 }
abbrev AES_256_GCM_SHA512_128 : CipherSuite :=
  { cipher_suite := 0x0005, Hash := SHA512.bytes, AEAD := .ofRfc5116 AEAD_AES_256_GCM 12 16 }

end

/-! ## 5 Key management -/

/-- 5.1: `base_key[i+1]` from `base_key[i]`. -/
def ratchet (base_key : BaseKey suite) : BaseKey suite :=
  have := suite.sizes
  have := base_key.2
  ⟨HKDF_Expand suite.Hash (HKDF_Extract suite.Hash [] base_key) (ascii "SFrame 1.0 Ratchet") suite.Nh
    (h := by simp [ascii]; omega), by simp [CipherSuite.Nh]; omega⟩

theorem shift_add_lt {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) : a <<< n + b < 2 ^ (m + n) := by
  have := Nat.mul_le_mul_right (2 ^ n) (show a + 1 ≤ 2 ^ m from ha)
  rw [Nat.shiftLeft_eq, Nat.pow_add]; rw [Nat.succ_mul] at this; omega

theorem mod_shift_lt (a n : Nat) : a % 1 <<< n < 2 ^ n := by
  rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos n)

/-- Figure 7. -/
def SenderKeys.KID (R key_generation ratchet_step : Nat) (h : R ≤ 64 ∧ key_generation < 2 ^ (64 - R) := by bound) :
    BitVec 64 :=
  .ofNatLT ((key_generation <<< R) + (ratchet_step % (1 <<< R)))
    (by simpa [Nat.sub_add_cancel h.1] using shift_add_lt h.2 (mod_shift_lt ratchet_step R))

/-- 5.1: the current key of a sender, with the two parts of its KID. -/
structure SenderKeys.Sender (suite : CipherSuite) where
  base_key : BaseKey suite
  key_generation : Nat := 0
  ratchet_step : Nat := 0

namespace SenderKeys

/-- 5.1: the two updates of a sender key. -/
def Sender.distribute (s : Sender suite) (base_key : BaseKey suite) : Sender suite :=
  { s with base_key := base_key, key_generation := s.key_generation + 1 }

def Sender.ratchet (s : Sender suite) : Sender suite :=
  { s with base_key := Rfc9605.ratchet s.base_key, ratchet_step := s.ratchet_step + 1 }

/-- 5.1: the keys that clients generate, each of them fresh. -/
def FreshKeys (generated : List (BaseKey suite)) : Bool := generated.Nodup

/-- 5.1: the number of ratchet steps that are active at a given time. -/
def InWindow (R active : Nat) : Bool := active ≤ 1 <<< R

/-- 5.1: the key for a new KID in which the ratchet step has been incremented, from the key for `KID`. -/
def receive (R : Nat) (KID : BitVec 64) (base_key : BaseKey suite) (new : BitVec 64) : Option (BaseKey suite) :=
  if new ≠ KID ∧ new >>> R = KID >>> R ∧ new.toNat % (1 <<< R) = (KID.toNat + 1) % (1 <<< R) then
    some (ratchet base_key)
  else none

end SenderKeys

namespace MLS

/-- 5.2: from the `exporter_secret` of an epoch, in a group with the MLS cipher suite `C`. -/
def base_key (suite : CipherSuite) (C : Rfc9420.Suite) (exporter_secret : C.Secret) :
    Option (Vector Byte suite.AEAD.Nk) :=
  Rfc9420.MLS_Exporter C exporter_secret (ascii "SFrame 1.0 Base Key") [] suite.AEAD.Nk

/-- 5.2: the epochs of a receiver, each with its `base_key`. -/
abbrev Epochs (suite : CipherSuite) := List (Nat × BaseKey suite)

/-- 5.2: a new epoch removes an old one with the same low-order `E` bits. -/
def Epochs.introduce (epochs : Epochs suite) (E epoch : Nat) (base_key : BaseKey suite) : Epochs suite :=
  (epoch, base_key) :: epochs.filter fun (old, _) => old % (1 <<< E) ≠ epoch % (1 <<< E)

/-- 5.2: the epoch whose low-order `E` bits a KID has. -/
def Epochs.select (epochs : Epochs suite) (E : Nat) (KID : BitVec 64) : Option (Nat × BaseKey suite) :=
  epochs.find? fun (epoch, _) => epoch % (1 <<< E) = KID.toNat % (1 <<< E)

/-- 5.2: the keys and salts, computed on demand from the `base_key` of the epoch and the KID. -/
def Epochs.key_store (epochs : Epochs suite) (E : Nat) : KeyStore suite := fun KID => do
  let (_, base_key) ← epochs.select E KID
  derive_key_salt suite KID base_key

/-- 5.2: the smallest value from `s` on such that `group_size <= (1 << S)`. -/
def S (group_size : Nat) (s : Nat := 0) : Nat :=
  if group_size ≤ 1 <<< s then s else S group_size (s + 1)
termination_by group_size - s
decreasing_by have := @Nat.lt_two_pow_self s; simp only [Nat.one_shiftLeft] at *; omega

/-- Figure 8. -/
def KID (S E context sender_index epoch : Nat)
    (h : S + E ≤ 64 ∧ context < 2 ^ (64 - S - E) ∧ sender_index < 2 ^ S := by bound) : BitVec 64 :=
  .ofNatLT ((context <<< (S + E)) + (sender_index <<< E) + (epoch % (1 <<< E))) (by
    have := shift_add_lt h.2.1 (shift_add_lt h.2.2 (mod_shift_lt epoch E))
    rwa [show 64 - S - E + (S + E) = 64 by omega, ← Nat.add_assoc] at this)

/-- 5.2: the set of KID values assigned to a member in an epoch, among which it chooses. -/
def PermittedKID (group_size E sender_index epoch : Nat) (KID : BitVec 64) : Bool :=
  (KID.toNat >>> E) % (1 <<< S group_size) = sender_index ∧ KID.toNat % (1 <<< E) = epoch % (1 <<< E)

end MLS

/-! ## 7 Security considerations -/

/-- 7.3: the keys with which a client encrypts, before and after clients join or leave. -/
def RecommendedKeys (before after : List (BaseKey suite)) : Bool := ∀ x ∈ after, x ∉ before

/-- 7.4, 9.3: the keys and nonces of all encryption operations of a sender. -/
def PermittedNonces (used : List (Vector Byte suite.AEAD.Nk × Vector Byte suite.AEAD.Nn)) : Bool := used.Nodup

/-- 7.5, 9.3: the CTR values of the ciphertexts that a receiver with anti-replay controls accepts. -/
def NoReplay (accepted : List (BitVec 64)) : Bool := accepted.Nodup

/-! ## 8 IANA considerations -/

/-- Table 2: the entries of the registry. -/
def registry (value : BitVec 16) : Option CipherSuite :=
  [AES_128_CTR_HMAC_SHA256_80, AES_128_CTR_HMAC_SHA256_64, AES_128_CTR_HMAC_SHA256_32, AES_128_GCM_SHA256_128,
    AES_256_GCM_SHA512_128].find? (·.cipher_suite = value)

/-- Table 2: the reserved value, and the values for private use. -/
def Reserved (value : BitVec 16) : Bool := value = 0x0000
def PrivateUse (value : BitVec 16) : Bool := 0xF000 ≤ value

/-! ## 9 Application responsibilities -/

/-- 9.1: the combinations (base_key, KID, CTR) of all encryption operations. -/
def PermittedCombinations (used : List (BaseKey suite × BitVec 64 × BitVec 64)) : Bool := used.Nodup

/-- 9.1: the typical assignment. The KIDs of all encryption operations, each with a number for its sender. -/
def SeparateKIDs (uses : List (BitVec 64 × Nat)) : Bool := ∀ x ∈ uses, ∀ y ∈ uses, x.1 = y.1 → x.2 = y.2

/-! ## A Example API -/

/-- A: the operations that create a context and add keys to it. -/
def Client.create (suite : CipherSuite) : Client suite := fun _ => none

def Client.add_send_key (client : Client suite) (KID : BitVec 64) (base_key : BaseKey suite) : Client suite :=
  fun k => if k = KID then some (.encryption base_key 0) else client k

def Client.add_recv_key (client : Client suite) (KID : BitVec 64) (base_key : BaseKey suite) : Client suite :=
  fun k => if k = KID then some (.decryption base_key) else client k

end Standards.Rfc9605
