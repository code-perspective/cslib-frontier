import Standards.X690
import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Fips198
import Standards.Rfc2104

/-!
# SP 800-135 Revision 1, Existing Application-Specific Key Derivation Functions (December 2011)

Where the recommendation leaves a function to an RFC, the function is taken from there, and the
docstring names the section. Where both define it, the second definition is in a namespace after the RFC.
`||`, `|` and TLS's `+` are `++`. IKE and TPM use the HMAC of FIPS 198-1 on bits, and TLS that of RFC 2104 on bytes.
-/
namespace Standards.Sp800135

/-! ## 3 Terms and symbols -/

/-- 3.1: a hash function on bits, with blocks of `B` bytes and outputs of `L` bytes. -/
structure ApprovedHash where
  B : Nat
  L : Nat
  HASH : Fips198.HashFunction B L
  sizes : 0 < L ∧ L ≤ B ∧ 8 * B + 8 * L < 2 ^ B

abbrev SHA1 : ApprovedHash := ⟨64, 20, @Fips180.SHA1, by decide⟩
abbrev SHA224 : ApprovedHash := ⟨64, 28, @Fips180.SHA224, by decide⟩
abbrev SHA256 : ApprovedHash := ⟨64, 32, @Fips180.SHA256, by decide⟩
abbrev SHA384 : ApprovedHash := ⟨128, 48, @Fips180.SHA384, by decide⟩
abbrev SHA512 : ApprovedHash := ⟨128, 64, @Fips180.SHA512, by decide⟩

/-- 3.3: `AES(k, input)`. -/
def AES (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (k : Vector Byte (4 * Nk)) (input : BitVec 128) :
    Vector Bool 128 :=
  first 128 (bitsOfBytesMsb (Fips197.CIPHER (bytesBE (n := 16) input) Nr (Fips197.KEYEXPANSION Nk k)))

/-- 3.3: `0x0X`, and any other octet. -/
def octet (x : Byte) : Bits := bitsMsb x

@[simp] theorem length_octet (x : Byte) : (octet x).length = 8 := Vector.length_toList

/-- 3.3: `HMAC-HASH`. -/
def HMAC (H : ApprovedHash) (K text : Bits) (h : K.length < 2 ^ H.B ∧ 8 * H.B + text.length < 2 ^ H.B := by bound) :
    Vector Bool (8 * H.L) :=
  have := H.sizes
  Fips198.HMAC bitsMsb (@H.HASH) K text

/-- 3.3: the first `k` of `n` terms, where `f i` computes a term from the `i` terms before it. -/
def termsTo {α : Type} {n : Nat} (f : (i : Fin n) → Vector α i → α) : (k : Nat) → k ≤ n → Vector α k
  | 0, _ => #v[]
  | k + 1, h =>
    let before := termsTo f k (by omega)
    before.push (f ⟨k, h⟩ before)

/-- 3.3: all `n` terms. -/
def terms {α : Type} {n : Nat} (f : (i : Fin n) → Vector α i → α) : Vector α n := termsTo f n (by omega)

/-- 3.3: the leftmost `L` elements of `K₁ || K₂ || … || K_N`, for `N = ⌈L / r⌉` strings of length `r`. -/
def leftmost {α : Type} (L : Nat) {r : Nat} [NeZero r] (K : Vector (Vector α r) (ceilDiv L r)) : Vector α L :=
  first L K.flatten (by simpa using le_ceilDiv_mul L r)

theorem mul_lt_of_lt_ceilDiv {i L r : Nat} [NeZero r] (h : i < ceilDiv L r) : i * r < L :=
  Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h (ceilDiv_le h')

instance (H : ApprovedHash) : NeZero H.L := ⟨by have := H.sizes; omega⟩
instance (H : Hash) : NeZero H.L := ⟨by have := H.sizes; omega⟩

/-! ## 4 Extraction then expansion -/

/-- 4.1, condition (3) of 4.1.1, and 4.1.2: the hash function of IKE is one of FIPS 180-3. -/
def IKE.PermittedHash (H : ApprovedHash) : Prop := H ∈ [SHA1, SHA224, SHA256, SHA384, SHA512]

namespace IKEv1
variable (H : ApprovedHash)

/-- 4.1.1, from RFC 2409, 5: the length of `Ni_b` and `Nr_b`. -/
def PermittedNonce (N_b : Bits) : Prop := 8 * 8 ≤ N_b.length ∧ N_b.length ≤ 8 * 256

/-- 4.1.1, 1): `SKEYID` for digital signatures. -/
def SKEYID_signature (Ni_b Nr_b gxy : Bits)
    (h : Ni_b.length + Nr_b.length < 2 ^ H.B ∧ 8 * H.B + gxy.length < 2 ^ H.B := by bound) :
    Vector Bool (8 * H.L) :=
  HMAC H (Ni_b ++ Nr_b) gxy

/-- 4.1.1, 2): `SKEYID` for public key encryption. -/
def SKEYID_encryption (Ni_b Nr_b CKY_I CKY_R : Bits)
    (h : Ni_b.length + Nr_b.length < 2 ^ H.B ∧ 8 * H.B + CKY_I.length + CKY_R.length < 2 ^ H.B := by bound) :
    Vector Bool (8 * H.L) :=
  have := H.sizes
  HMAC H (H.HASH (Ni_b ++ Nr_b)) (CKY_I ++ CKY_R)

/-- 4.1.1, 3): `SKEYID` for a pre-shared key. -/
def SKEYID_preshared (pre_shared_key Ni_b Nr_b : Bits)
    (h : pre_shared_key.length < 2 ^ H.B ∧ 8 * H.B + Ni_b.length + Nr_b.length < 2 ^ H.B := by bound) :
    Vector Bool (8 * H.L) :=
  HMAC H pre_shared_key (Ni_b ++ Nr_b)

/-- 4.1.1: `SKEYID_d`, `SKEYID_a` and `SKEYID_e`. -/
def SKEYID_dae (SKEYID : Vector Bool (8 * H.L)) (gxy CKY_I CKY_R : Bits)
    (h : 8 * H.B + 8 * H.L + gxy.length + CKY_I.length + CKY_R.length + 8 < 2 ^ H.B := by bound) :
    Vector Bool (8 * H.L) × Vector Bool (8 * H.L) × Vector Bool (8 * H.L) :=
  let SKEYID_d := HMAC H SKEYID (gxy ++ CKY_I ++ CKY_R ++ octet 0)
  let SKEYID_a := HMAC H SKEYID (SKEYID_d.toList ++ gxy ++ CKY_I ++ CKY_R ++ octet 1)
  let SKEYID_e := HMAC H SKEYID (SKEYID_a.toList ++ gxy ++ CKY_I ++ CKY_R ++ octet 2)
  (SKEYID_d, SKEYID_a, SKEYID_e)

/-- 4.1.1, from RFC 2409, 5.5: `n` bits of `KEYMAT`. Without PFS, `gqmxy` is empty. -/
def KEYMAT (SKEYID_d : Vector Bool (8 * H.L)) (gqmxy : Bits) (protocol : Byte) (SPI Ni_b Nr_b : Bits) (n : Nat)
    (h : 8 * H.B + 8 * H.L + gqmxy.length + 8 + SPI.length + Ni_b.length + Nr_b.length < 2 ^ H.B := by bound) :
    Vector Bool n :=
  leftmost n (terms fun i K =>
    if h0 : i.val = 0 then HMAC H SKEYID_d (gqmxy ++ octet protocol ++ SPI ++ Ni_b ++ Nr_b)
    else HMAC H SKEYID_d (K[i.val - 1].toList ++ gqmxy ++ octet protocol ++ SPI ++ Ni_b ++ Nr_b))

/-- 4.1.1, from RFC 2409, Appendix B: `n` bits of `Ka`. -/
def Ka (SKEYID_e : Vector Bool (8 * H.L)) (n : Nat) : Vector Bool n :=
  have := H.sizes
  leftmost n (terms fun i K => if h0 : i.val = 0 then HMAC H SKEYID_e (octet 0) else HMAC H SKEYID_e K[i.val - 1])

/-- 4.1.1, from RFC 2409, Appendix B: an encryption key of `n` bits. -/
def encryption_key (SKEYID_e : Vector Bool (8 * H.L)) (n : Nat) : Vector Bool n :=
  if h : n ≤ 8 * H.L then first n SKEYID_e else Ka H SKEYID_e n

/-- 4.1.1, from RFC 2409, 5.3: `Ke_i` from `Ni_b` and `CKY-I`, and `Ke_r` from `Nr_b` and `CKY-R`. -/
def Ke (N_b CKY : Bits) (n : Nat) (h : N_b.length < 2 ^ H.B ∧ 8 * H.B + CKY.length < 2 ^ H.B := by bound) :
    Vector Bool n :=
  let Ne := HMAC H N_b CKY
  encryption_key H Ne n

end IKEv1

namespace IKEv2
variable (H : ApprovedHash)

/-- 4.1.2, from RFC 7296, 2.10 and 3.9: the nonces that a party generates. The key size of HMAC is in 2.13. -/
def PermittedNonces (nonces : List Bits) : Prop :=
  nonces.Nodup ∧ ∀ N ∈ nonces, 8 * 16 ≤ N.length ∧ N.length ≤ 8 * 256 ∧ 8 * H.L ≤ 2 * N.length

/-- 4.1.2, from RFC 7296, 2.10: the nonce of the initiator, for the hash functions of the PRFs that it proposes. -/
def PermittedProposal (proposed : List ApprovedHash) (Ni : Bits) : Prop := ∀ H ∈ proposed, PermittedNonces H [Ni]

/-- 4.1.2, from RFC 7296, 2.13: the length of a key for integrity protection with HMAC on `H`. -/
def PermittedIntegrityKey (a : Nat) : Prop := a = 8 * H.L

/-- 4.1.2, from RFC 7296, 3.1: the SPI of the initiator. -/
def PermittedSPI (SPIi : Vector Bool 64) : Prop := SPIi ≠ zeros 64

/-- 4.1.2, from RFC 7296, 2.14: the shared secret `x` in as many octets as the modulus has. -/
def shared_secret (modulus x : Nat) (h : x < modulus := by bound) : Vector Byte (ceilDiv (modulus.log2 + 1) 8) :=
  bytesBE (.ofNatLT x (Nat.lt_trans h (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by omega) (Nat.mul_comm .. ▸ le_ceilDiv_mul ..)))))

/-- 4.1.2. -/
def SKEYSEED (Ni Nr gir : Bits)
    (h : Ni.length + Nr.length < 2 ^ H.B ∧ 8 * H.B + gir.length < 2 ^ H.B := by bound) : Vector Bool (8 * H.L) :=
  HMAC H (Ni ++ Nr) gir

/-- 4.1.2, from RFC 7296, 2.13: `n` bits of `prf+(K, S)`. -/
def prf_plus (K S : Bits) (n : Nat) (hn : n ≤ 255 * (8 * H.L) := by bound)
    (h : K.length < 2 ^ H.B ∧ 8 * H.B + 8 * H.L + S.length + 8 < 2 ^ H.B := by bound) : Vector Bool n :=
  have := ceilDiv_le hn
  leftmost n (terms fun i T =>
    let constant := octet (.ofNatLT (i + 1) (by omega))
    if h0 : i.val = 0 then HMAC H K (S ++ constant) else HMAC H K (T[i.val - 1].toList ++ S ++ constant))

/-- 4.1.2, from RFC 7296, 2.14: the keys of an IKE SA whose integrity keys have `a` bits and whose encryption
keys have `e` bits. -/
structure Keys (H : ApprovedHash) (a e : Nat) where
  SK_d : Vector Bool (8 * H.L)
  SK_ai : Vector Bool a
  SK_ar : Vector Bool a
  SK_ei : Vector Bool e
  SK_er : Vector Bool e
  SK_pi : Vector Bool (8 * H.L)
  SK_pr : Vector Bool (8 * H.L)

/-- 4.1.2, from RFC 7296, 2.14. After a rekeying, `SKEYSEED` has the length of the old SA's function. -/
def keys (SKEYSEED Ni Nr : Bits) (SPIi SPIr : Vector Bool 64) (a e : Nat)
    (hn : 3 * (8 * H.L) + 2 * a + 2 * e ≤ 255 * (8 * H.L) := by bound)
    (h : SKEYSEED.length < 2 ^ H.B ∧ 8 * H.B + 8 * H.L + Ni.length + Nr.length + 128 + 8 < 2 ^ H.B := by bound) :
    Keys H a e :=
  let p := 8 * H.L
  let S : Bits := prf_plus H SKEYSEED (Ni ++ Nr ++ SPIi ++ SPIr) (3 * p + 2 * a + 2 * e)
  { SK_d := first p S
    SK_ai := first a (S.drop p)
    SK_ar := first a (S.drop (p + a))
    SK_ei := first e (S.drop (p + a + a))
    SK_er := first e (S.drop (p + a + a + e))
    SK_pi := first p (S.drop (p + a + a + e + e))
    SK_pr := first p (S.drop (p + a + a + e + e + p)) }

/-- 4.1.2, from RFC 7296, 2.17: `n` bits of `KEYMAT`. Without a Diffie-Hellman exchange, `gir_new` is empty. -/
def KEYMAT (SK_d : Vector Bool (8 * H.L)) (gir_new Ni Nr : Bits) (n : Nat) (hn : n ≤ 255 * (8 * H.L) := by bound)
    (h : 8 * H.B + 8 * H.L + gir_new.length + Ni.length + Nr.length + 8 < 2 ^ H.B := by bound) : Vector Bool n :=
  prf_plus H SK_d (gir_new ++ Ni ++ Nr) n

/-- 4.1.2, from RFC 7296, 2.17: the keys of a pair of SAs for ESP or AH, with `e` bits for encryption and `a` for
integrity. The first two protect data from the initiator to the responder. -/
structure ChildKeys (e a : Nat) where
  encryption_i : Vector Bool e
  integrity_i : Vector Bool a
  encryption_r : Vector Bool e
  integrity_r : Vector Bool a

/-- 4.1.2, from RFC 7296, 2.17. -/
def childKeys (e a : Nat) (KEYMAT : Bits) (h : 2 * e + 2 * a ≤ KEYMAT.length := by bound) : ChildKeys e a :=
  { encryption_i := first e KEYMAT
    integrity_i := first a (KEYMAT.drop e)
    encryption_r := first e (KEYMAT.drop (e + a))
    integrity_r := first a (KEYMAT.drop (e + a + e)) }

/-- 4.1.2, from RFC 7296, 2.18: `SKEYSEED` for a new IKE SA, with the function of the old one. In RFC 4306,
`gir_new` may be empty. -/
def SKEYSEED_rekey (SK_d_old : Vector Bool (8 * H.L)) (gir_new Ni Nr : Bits)
    (h : 8 * H.B + gir_new.length + Ni.length + Nr.length < 2 ^ H.B := by bound) : Vector Bool (8 * H.L) :=
  have := H.sizes
  HMAC H SK_d_old (gir_new ++ Ni ++ Nr)

/-- 4.1.2, from RFC 7296, 2.18: a rekeying has a new Diffie-Hellman exchange. -/
def PermittedRekey (gir_new : Bits) : Prop := gir_new ≠ []

end IKEv2

namespace TLS
open Rfc2104 renaming HMAC → HMAC_hash

/-- 4.2, from 8.1.2 of RFC 4346 and RFC 5246: the pre-master secret for the shared secret `Z`. -/
def pre_master_secret (Z : Bytes) : Bytes := Z.dropWhile (· = 0)

/-- 4.2, from 7.4.7.1 of RFC 2246, RFC 4346 and RFC 5246: the pre-master secret for RSA key transport. -/
def PreMasterSecret (client_version : Vector Byte 2) (random : Vector Byte 46) : Vector Byte 48 :=
  client_version ++ random

/-- 4.2.1, from 5 of RFC 2246, RFC 4346 and RFC 5246: `A(1), …, A(n)`. -/
def A (hash : Hash) (secret seed : Bytes) (n : Nat)
    (h : secret.length < hash.max ∧ hash.B + seed.length < hash.max := by bound) : Vector (Vector Byte hash.L) n :=
  have := hash.sizes
  terms fun i A => if h0 : i.val = 0 then HMAC_hash hash secret seed else HMAC_hash hash secret A[i.val - 1]

/-- 4.2.1, from the same sections: `n` bytes of `P_hash(secret, seed)`. -/
def P_hash (hash : Hash) (secret seed : Bytes) (n : Nat)
    (h : secret.length < hash.max ∧ hash.B + hash.L + seed.length < hash.max := by bound) : Vector Byte n :=
  leftmost n ((A hash secret seed _).map fun Ai => HMAC_hash hash secret (Ai.toList ++ seed))

/-- 4.2.1, from the same sections: a label. -/
def ascii (label : String) (h : ∀ c ∈ label.toList, c.toNat < 2 ^ 7 := by decide) : Bytes :=
  label.toList.attach.map fun ⟨c, hc⟩ => .ofNatLT c.toNat (by have := h c hc; omega)

@[simp] theorem length_ascii (label : String) (h) : (ascii label h).length = label.toList.length := by simp [ascii]

/-- 4.2.1: `n` bytes of `PRF(secret, label, seed)`, for secrets of fewer than `s` bytes, and fewer than `t`
bytes of label and seed. -/
abbrev PRF (s t : Nat) := (secret label seed : Bytes) → (n : Nat) →
  (h : secret.length < s ∧ label.length + seed.length < t := by bound) → Vector Byte n

/-- 4.2.1: MD5 is an argument. It has no limit, and is used with that of SHA-1. -/
abbrev limited (MD5 : Bytes → Vector Byte 16) : Hash := ⟨64, 16, 2 ^ 61, fun M _ => MD5 M, by decide⟩

/-- 4.2.1, from 5 of RFC 2246 and RFC 4346: the halves of the secret. -/
def S1 (secret : Bytes) : Vector Byte (ceilDiv secret.length 2) := first _ secret (ceilDiv_le (by omega))
def S2 (secret : Bytes) : Vector Byte (ceilDiv secret.length 2) :=
  first _ (secret.drop (secret.length - ceilDiv secret.length 2)) (by simp [ceilDiv]; omega)

/-- 4.2.1, from the same sections. -/
def PRF_10 (MD5 : Bytes → Vector Byte 16) : PRF (2 ^ 62 - 1) (2 ^ 61 - 84) := fun secret label seed n h =>
  P_hash (limited MD5) (S1 secret) (label ++ seed) n (by rw [Vector.length_toList]; simp [ceilDiv]; omega) ^^^
  P_hash Fips180.SHA1.bytes (S2 secret) (label ++ seed) n (by rw [Vector.length_toList]; simp [ceilDiv]; omega)

/-- 4.2.2, from RFC 5246, 5. -/
def PRF_12 (hash : Hash) : PRF hash.max (hash.max - (hash.B + hash.L)) := fun secret label seed n h =>
  P_hash hash secret (label ++ seed) n

/-- 4.2.2, (3). -/
abbrev PRF_SHA256 := @PRF_12 Fips180.SHA256.bytes
abbrev PRF_SHA384 := @PRF_12 Fips180.SHA384.bytes
abbrev PRF_SHA512 := @PRF_12 Fips180.SHA512.bytes

/-- 4.2.2, (3). -/
def PermittedHash (hash : Hash) : Prop := hash ∈ [Fips180.SHA256.bytes, Fips180.SHA384.bytes, Fips180.SHA512.bytes]

variable {s t : Nat} (PRF : PRF s t)

/-- 4.2.1 and 4.2.2, from 8.1 of the three RFCs. -/
def master_secret (pre_master_secret : Bytes) (ClientHello_random ServerHello_random : Vector Byte 32)
    (h : pre_master_secret.length < s ∧ 13 + 64 < t := by bound) : Vector Byte 48 :=
  PRF pre_master_secret (ascii "master secret") (ClientHello_random ++ ServerHello_random) 48
    (by simpa using h)

/-- 4.2.1 and 4.2.2, from 6.3 of the three RFCs: `n` bytes of `key_block`. -/
def key_block (master_secret : Vector Byte 48) (server_random client_random : Vector Byte 32) (n : Nat)
    (h : 48 < s ∧ 13 + 64 < t := by bound) : Vector Byte n :=
  PRF master_secret (ascii "key expansion") (server_random ++ client_random) n (by simpa using h)

/-- 4.2.1 and 4.2.2, from the same sections, with the names of RFC 5246. -/
structure Keys (mac_key_length enc_key_length fixed_iv_length : Nat) where
  client_write_MAC_key : Vector Byte mac_key_length
  server_write_MAC_key : Vector Byte mac_key_length
  client_write_key : Vector Byte enc_key_length
  server_write_key : Vector Byte enc_key_length
  client_write_IV : Vector Byte fixed_iv_length
  server_write_IV : Vector Byte fixed_iv_length

/-- 4.2.1 and 4.2.2, from the same sections. -/
def partition (m e v : Nat) (key_block : Bytes) (h : 2 * m + 2 * e + 2 * v ≤ key_block.length := by bound) :
    Keys m e v :=
  { client_write_MAC_key := first m key_block
    server_write_MAC_key := first m (key_block.drop m)
    client_write_key := first e (key_block.drop (m + m))
    server_write_key := first e (key_block.drop (m + m + e))
    client_write_IV := first v (key_block.drop (m + m + e + e))
    server_write_IV := first v (key_block.drop (m + m + e + e + v)) }

/-- 4.2.1, from RFC 7627, 3. -/
def session_hash_10 (MD5 : Bytes → Vector Byte 16) (handshake_messages : Bytes)
    (h : handshake_messages.length < 2 ^ 61 := by bound) : Vector Byte (16 + 20) :=
  MD5 handshake_messages ++ Fips180.SHA1.bytes handshake_messages h

/-- 4.2.2, from RFC 7627, 3. -/
def session_hash_12 (Hash : Hash) (handshake_messages : Bytes)
    (h : handshake_messages.length < Hash.max := by bound) : Vector Byte Hash.L :=
  Hash handshake_messages h

/-- 4.2.1 and 4.2.2, from RFC 7627, 4. -/
def extended_master_secret (pre_master_secret session_hash : Bytes)
    (h : pre_master_secret.length < s ∧ 22 + session_hash.length < t := by bound) : Vector Byte 48 :=
  PRF pre_master_secret (ascii "extended master secret") session_hash 48 (by simpa using h)

end TLS

/-! ## 5 Other functions -/

/-- 5.1 and 5.2, condition (2): the hash function is one of FIPS 180-3. -/
def PermittedHash (H : Hash) : Prop :=
  H ∈ [Fips180.SHA1.bytes, Fips180.SHA224.bytes, Fips180.SHA256.bytes, Fips180.SHA384.bytes, Fips180.SHA512.bytes]

/-- 5.1 and 5.2, condition (3): the security strength of the hash function, and those that the cryptographic
functions require for which the keying material is generated. -/
def PermittedStrength (hash : Nat) (required : List Nat) : Prop := ∀ s ∈ required, s ≤ hash

namespace Rfc2631
open X690

/-- 5.1, from RFC 2631, 2.1.2. -/
def KeySpecificInfo (algorithm : OID) (counter : BitVec 32) : Value :=
  .sequence [.oid algorithm, .octetString (bytesBE (n := 4) counter)]

/-- 5.1, from RFC 2631, 2.1.2. -/
def OtherInfo (keyInfo : Value) (partyAInfo : Option (Vector Byte 64)) (suppPubInfo : BitVec 32) : Value :=
  .sequence ([keyInfo] ++ (partyAInfo.toList.map fun x => .tagged 0 (.octetString x)) ++
    [.tagged 2 (.octetString (bytesBE (n := 4) suppPubInfo))])

/-- 5.1, from RFC 2631, 2.1.2: `n` bytes of `KM(counter=1) || KM(counter=2) …`, given the encoding of `OtherInfo`
for each value of the counter. -/
def KM (H : Hash) (ZZ : Bytes) (OtherInfo : (counter : BitVec 32) → Option Bytes) (n : Nat)
    (hn : n ≤ (2 ^ 32 - 1) * H.L := by bound) : Option (Vector Byte n) := do
  have := ceilDiv_le hn
  let KM ← Vector.ofFnM fun i : Fin (ceilDiv n H.L) => do
    let OtherInfo ← OtherInfo (.ofNatLT (i + 1) (by omega))
    if h : (ZZ ++ OtherInfo).length < H.max then some (H (ZZ ++ OtherInfo) h) else none
  return leftmost n KM

/-- 5.1, from RFC 2631, 2.1.3: a key of `n` bytes. -/
def KEK (H : Hash) (ZZ : Bytes) (algorithm : OID) (partyAInfo : Option (Vector Byte 64)) (n : Nat)
    (hn : 8 * n < 2 ^ 32 := by bound) : Option (Vector Byte n) :=
  KM H ZZ (fun counter => (OtherInfo (KeySpecificInfo algorithm counter) partyAInfo (.ofNatLT (8 * n) hn)).encode) n
    (by have := Nat.mul_le_mul_left (2 ^ 32 - 1) H.sizes.1; omega)

/-- 5.1, from RFC 2631, 2.3 and 2.4: the values of `partyAInfo` for the messages in Static-Static mode, and for
several messages with one ephemeral key. -/
def PermittedPartyAInfo (partyAInfos : List (Option (Vector Byte 64))) : Prop :=
  none ∉ partyAInfos ∧ partyAInfos.Nodup

end Rfc2631

namespace SSH

/-- 5.2. -/
def KEY (HASH : Hash) (K H : Bytes) (X : Byte) (session_id : Bytes) (L : Nat)
    (h : K.length + H.length + 1 + session_id.length < HASH.max ∧
      8 * (K.length + H.length) + L ≤ 8 * HASH.max := by bound) : Vector Bool L :=
  let HASH_Length := 8 * HASH.L
  let N := ceilDiv L HASH_Length
  let Ks : Vector (Vector Byte HASH.L) N := terms fun i Ks =>
    if i.val = 0 then HASH (K ++ H ++ [X] ++ session_id) (by bound)
    else HASH (K ++ H ++ Ks.flatten) (by
      have := Nat.mul_left_comm .. ▸ mul_lt_of_lt_ceilDiv i.isLt; bound)
  leftmost L (Ks.map fun Ki => first HASH_Length (bitsOfBytesMsb Ki.toList))

/-- 5.2, footnote 7: from the values of `H` in the key exchanges of a connection, in their order. -/
def session_id (H : List Bytes) (h : 0 < H.length := by bound) : Bytes := H[0]

/-- 5.2: the values of `session_id`, one for each connection. -/
def PermittedSessions (session_id : List Bytes) : Prop := session_id.Nodup

namespace Rfc4253

/-- 5.2, from RFC 4251, 5. -/
def string (x : Bytes) (h : x.length < 2 ^ 32 := by bound) : Bytes := bytesBE (n := 4) (.ofNatLT x.length h) ++ x

/-- 5.2, from RFC 4251, 5. -/
def mpint.data (x : Int) : Bytes := if x = 0 then [] else X690.twosComplement x

/-- 5.2, from RFC 4251, 5. -/
def mpint (x : Int) (h : (mpint.data x).length < 2 ^ 32 := by bound) : Bytes := string (mpint.data x)

/-- 5.2, from RFC 4251, 5: a number that is used in computations modulo `n`. -/
def RecommendedResidue (x : Int) (n : Nat) : Prop := 0 ≤ x ∧ x < n

/-- 5.2, from RFC 4253, 7.2: the key so far is extended until it has `n` bytes. `K` is encoded. -/
def extend (HASH : Hash) (K H key : Bytes) (n : Nat) (h : K.length + H.length + n ≤ HASH.max := by bound) :
    Vector Byte n :=
  if hn : n > key.length then extend HASH K H (key ++ HASH (K ++ H ++ key) (by bound)) n else first n key
termination_by n - key.length
decreasing_by have := HASH.sizes; simp; omega

/-- 5.2, from RFC 4253, 7.2. -/
def key (HASH : Hash) (K : Int) (H : Bytes) (X : Byte) (session_id : Bytes) (n : Nat)
    (hK : (mpint.data K).length < 2 ^ 32 := by bound)
    (h : (mpint K).length + H.length + 1 + session_id.length < HASH.max ∧
      (mpint K).length + H.length + n ≤ HASH.max := by bound) : Vector Byte n :=
  extend HASH (mpint K) H (HASH (mpint K ++ H ++ [X] ++ session_id) (by bound)) n

/-- 5.2, from RFC 4253, 7.2: the values of `X`. -/
def IV_client_to_server : Byte := 65
def IV_server_to_client : Byte := 66
def encryption_client_to_server : Byte := 67
def encryption_server_to_client : Byte := 68
def integrity_client_to_server : Byte := 69
def integrity_server_to_client : Byte := 70

end Rfc4253
end SSH

namespace SRTP

/-- 5.3: `kdr`. -/
abbrev Rate := {kdr : Nat // kdr ∈ 0 :: (List.range 25).map (2 ^ ·)}

/-- 5.3, and RFC 3711, 4.3.1. -/
def DIV {w : Nat} (a : BitVec w) (x : Nat) : BitVec w :=
  if x = 0 then 0 else .ofNatLT (a.toNat / x) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.isLt)

/-- 5.3: the present values of `label`. -/
def labels : List Byte := [0x00, 0x01, 0x02, 0x03, 0x04, 0x05]

variable (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (k_master : Vector Byte (4 * Nk)) (master_salt : BitVec 112)

/-- 5.3, for an index of `w` bits. -/
def input (kdr : Rate) {w : Nat} (index : BitVec w) (label : Byte) (_h : w = 48 ∨ w = 32 := by bound) : BitVec 128 :=
  let key_id := label ++ DIV index kdr
  (key_id.setWidth 112 ^^^ master_salt) ++ 0x0000#16

/-- 5.3. -/
def K (kdr : Rate) {w : Nat} (index : BitVec w) (label : Byte) (L : Nat)
    (h : (w = 48 ∨ w = 32) ∧ 1 ≤ L ∧ L ≤ 2 ^ 23 := by bound) : Vector Bool L :=
  let input := input master_salt kdr index label
  let m := ceilDiv L 128
  let Derived_keying := Vector.ofFn fun i : Fin m => AES Nk k_master (input + .ofNat 128 i)
  leftmost L Derived_keying

namespace Rfc3711

/-- 5.3, from RFC 3711, 3.2.1: the index of an SRTP packet. -/
def Context.index (ROC : BitVec 32) (SEQ : BitVec 16) : BitVec 48 :=
  .ofNatLT (2 ^ 16 * ROC.toNat + SEQ.toNat) (by omega)

/-- 5.3, from RFC 3711, 3.2.1: the master salt and the rate, which may be left out. -/
def Context.salt : Option (BitVec 112) → BitVec 112
  | none => 0
  | some salt => salt

def Context.rate : Option Rate → Rate
  | none => ⟨0, .head _⟩
  | some rate => rate

/-- 5.3, from RFC 3711, 3.2.1. -/
def RecommendedSalt (salt : Option (BitVec 112)) : Prop := salt ≠ none

/-- 5.3, from RFC 3711, 4.1.1: `n` bits of a keystream segment. -/
def keystream (k : Vector Byte (4 * Nk)) (IV : BitVec 128) (n : Nat) (_h : ceilDiv n 128 ≤ 2 ^ 16 := by bound) :
    Vector Bool n :=
  leftmost n (Vector.ofFn fun i => AES Nk k (.ofFin ((IV.toNat + i.val) mod 2 ^ 128)))

/-- 5.3, from RFC 3711, 4.3.3. -/
def PRF (n : Nat) (x : BitVec 112) (h : 1 ≤ n ∧ n ≤ 2 ^ 23 := by bound) : Vector Bool n :=
  keystream Nk k_master (.ofNatLT (x.toNat * 2 ^ 16) (by omega)) n (ceilDiv_le h.2)

/-- 5.3, from RFC 3711, 4.3.1. -/
def derive (key_derivation_rate : Rate) {w : Nat} (index : BitVec w) (label : Byte) (n : Nat)
    (h : (w = 48 ∨ w = 32) ∧ 1 ≤ n ∧ n ≤ 2 ^ 23 := by bound) : Vector Bool n :=
  let r := DIV index key_derivation_rate
  let key_id := label ++ r
  let x := key_id.setWidth 112 ^^^ master_salt
  PRF Nk k_master n x

/-- 5.3, from RFC 3711, 4.3.1: `k_e`, `k_a` and `k_s`. -/
def SRTP_keys (key_derivation_rate : Rate) (index : BitVec 48) (n_e n_a n_s : Nat)
    (h : (1 ≤ n_e ∧ n_e ≤ 2 ^ 23) ∧ (1 ≤ n_a ∧ n_a ≤ 2 ^ 23) ∧ 1 ≤ n_s ∧ n_s ≤ 2 ^ 23 := by bound) :
    Vector Bool n_e × Vector Bool n_a × Vector Bool n_s :=
  (derive Nk k_master master_salt key_derivation_rate index 0x00 n_e,
   derive Nk k_master master_salt key_derivation_rate index 0x01 n_a,
   derive Nk k_master master_salt key_derivation_rate index 0x02 n_s)

/-- 5.3, from RFC 3711, 4.3.2, where `w` is 32, and from erratum 3712, where it is 48. -/
def SRTCP_keys (w : Nat) (key_derivation_rate : Rate) (SRTCP_index : BitVec 31) (n_e n_a n_s : Nat)
    (h : (w = 48 ∨ w = 32) ∧ (1 ≤ n_e ∧ n_e ≤ 2 ^ 23) ∧ (1 ≤ n_a ∧ n_a ≤ 2 ^ 23) ∧ 1 ≤ n_s ∧ n_s ≤ 2 ^ 23 := by bound) :
    Vector Bool n_e × Vector Bool n_a × Vector Bool n_s :=
  let index := (0#1 ++ SRTCP_index).setWidth w
  (derive Nk k_master master_salt key_derivation_rate index 0x03 n_e,
   derive Nk k_master master_salt key_derivation_rate index 0x04 n_a,
   derive Nk k_master master_salt key_derivation_rate index 0x05 n_s)

/-- 5.3, from RFC 3711, 5.1 to 5.3 and 8.2: the default lengths in bits, first of the master key and the
master salt, and the default rate. -/
def Default.key_length : Nat := 128
def Default.salt_length : Nat := 112
def Default.n_e : Nat := 128
def Default.n_a : Nat := 160
def Default.n_s : Nat := 112
def Default.rate : Rate := ⟨0, .head _⟩

/-- 5.3, from RFC 3711, 5.2: the length of a key for HMAC-SHA1, in SRTCP and in SRTP. -/
def PermittedSRTCP (n_a : Nat) : Prop := ¬n_a < Default.n_a
def RecommendedSRTP (n_a : Nat) : Prop := ¬n_a < Default.n_a

/-- 5.3, from RFC 3711, 9.2: the numbers of packets that a master key has secured, if it is to be used further. -/
def PermittedUse (SRTP SRTCP : Nat) : Prop := SRTP < 2 ^ 48 ∧ SRTCP < 2 ^ 31

/-- 5.3, from RFC 3711, 9.2: the master keys that key management provides in turn. -/
def PermittedMasterKeys (k_master : List Bytes) : Prop := k_master.Nodup

end Rfc3711

/-- 5.3, from RFC 6188, 3.1: the lengths in bits of the AES keys of the cipher and of the PRF. -/
def Rfc6188.PermittedPRF (cipher PRF : Nat) : Prop :=
  (cipher = 192 → PRF ≠ 128) ∧ (cipher = 256 → PRF ≠ 128 ∧ PRF ≠ 192)
def Rfc6188.RecommendedPRF (cipher PRF : Nat) : Prop := (cipher = 192 → PRF = 192) ∧ (cipher = 256 → PRF = 256)

end SRTP

namespace SNMP
open Fips180

/-- 5.4: the values of `snmpEngineID`, one for each authoritative engine. -/
def PermittedEngineIDs (snmpEngineID : List Bytes) : Prop := snmpEngineID.Nodup

/-- 5.4. -/
def Expanded_password (password : Bytes) (h : 0 < password.length := by bound) : Vector Byte 1048576 :=
  let passwordlen := password.length
  have : NeZero passwordlen := ⟨by omega⟩
  let N := ceilDiv 1048576 passwordlen
  leftmost 1048576 (Vector.replicate N (first passwordlen password))

/-- 5.4. -/
def Derived_password (password : Bytes) (h : 0 < password.length := by bound) : Vector Byte 20 :=
  SHA1.bytes (Expanded_password password) (by bound)

/-- 5.4. -/
def Shared_key (password snmpEngineID : Bytes)
    (h : 0 < password.length ∧ 40 + snmpEngineID.length < 2 ^ 61 := by bound) : Vector Byte 20 :=
  let Derived_password := Derived_password password
  SHA1.bytes (Derived_password.toList ++ snmpEngineID ++ Derived_password) (by bound)

/-- 5.4, condition (2). -/
def PermittedHash (hash : Hash) : Prop := hash = SHA1.bytes

/-- 5.4, from RFC 3414, 2.6 and A.1. -/
def Rfc3414.Ku (hash : Hash) (password : Bytes) (h : 0 < password.length ∧ 1048576 < hash.max := by bound) :
    Vector Byte hash.L :=
  hash (Expanded_password password) (by bound)

/-- 5.4, from RFC 3414, 2.6. -/
def Rfc3414.Kul (hash : Hash) (Ku : Vector Byte hash.L) (snmpEngineID : Bytes)
    (h : hash.L + snmpEngineID.length + hash.L < hash.max := by bound) : Vector Byte hash.L :=
  hash (Ku.toList ++ snmpEngineID ++ Ku) (by bound)

/-- 5.4, from RFC 3414, 11.2. -/
def Rfc3414.PermittedPassword (password : Bytes) : Prop := password.length ≥ 8

/-- 5.4, from RFC 3414, 11.2. -/
def Rfc3414.RecommendedPasswords (authentication privacy : Bytes) : Prop := authentication ≠ privacy

end SNMP

/-- 5.5. -/
def TPM.SKEY (Auth Nonce_even Nonce_odd : Bits)
    (h : Auth.length < 2 ^ 64 ∧ 512 + Nonce_even.length + Nonce_odd.length < 2 ^ 64 := by bound) : Vector Bool 160 :=
  HMAC SHA1 Auth (Nonce_even ++ Nonce_odd)

end Standards.Sp800135
