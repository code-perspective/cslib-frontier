import Standards.Rfc5869
import Standards.Rfc8032
import Standards.Rfc8439
import Standards.Sp80056a

/-!
# RFC 9180, Hybrid Public Key Encryption (February 2022)

`concat` is `++`, `xor` is `^^^`, `random(n)` is an argument of the type `RBG n`, and the string `""` is `[]`. Every
error that a function raises is `none`, and a comment names it. What the text leaves implicit, the algorithms and
`suite_id`, is an argument. A sum such as `7 + 10 + 6 + psk.length` is the length of a string that `LabeledExtract` or
`LabeledExpand` builds, part by part. Section 5.2 has its structure before 5.1, which returns it.
-/
namespace Standards.Rfc9180
open Rfc8017 (OS2IP)
open Rfc8032 (ascii)

/-! ## 3 Notation -/

/-- 3: for a number that fits. -/
def I2OSP (n w : Nat) (h : n < 256 ^ w := by bound) : Vector Byte w :=
  (Rfc8017.I2OSP n w).get (by simp [Rfc8017.I2OSP, Nat.not_le.2 h])

@[simp] theorem length_ascii (s : String) : (ascii s).length = s.toList.length := by simp [ascii]

/-! ## 4 Cryptographic dependencies -/

/-- 4: a KEM. `KeyRandom` and `EncapRandom` are what its randomized algorithms draw. -/
structure KEM where
  kem_id : BitVec 16
  (Nsecret Nenc Npk Nsk max_ikm : Nat)
  (PrivateKey PublicKey KeyRandom EncapRandom : Type)
  pk : PrivateKey → Option PublicKey
  GenerateKeyPair : KeyRandom → Option (PrivateKey × PublicKey)
  DeriveKeyPair : (ikm : Bytes) → (h : ikm.length ≤ max_ikm := by bound) → Option (PrivateKey × PublicKey)
  SerializePublicKey : PublicKey → Vector Byte Npk
  DeserializePublicKey : Vector Byte Npk → Option PublicKey
  Encap : (pkR : PublicKey) → EncapRandom → Option (Vector Byte Nsecret × Vector Byte Nenc)
  Decap : (enc : Vector Byte Nenc) → (skR : PrivateKey) → Option (Vector Byte Nsecret)

/-- 4: the optional functions of a KEM. -/
class KEM.Auth (K : KEM) where
  AuthEncap : (pkR : K.PublicKey) → (skS : K.PrivateKey) → K.EncapRandom →
    Option (Vector Byte K.Nsecret × Vector Byte K.Nenc)
  AuthDecap : (enc : Vector Byte K.Nenc) → (skR : K.PrivateKey) → (pkS : K.PublicKey) → Option (Vector Byte K.Nsecret)

class KEM.PrivateKeys (K : KEM) where
  SerializePrivateKey : K.PrivateKey → Vector Byte K.Nsk
  DeserializePrivateKey : Vector Byte K.Nsk → Option K.PrivateKey

export KEM.Auth (AuthEncap AuthDecap)
export KEM.PrivateKeys (SerializePrivateKey DeserializePrivateKey)

/-- 4: a KDF, with the greatest lengths that it admits. -/
structure KDF where
  kdf_id : BitVec 16
  (Nh max_salt max_ikm max_info max_L : Nat)
  Extract : (salt ikm : Bytes) → (h : salt.length ≤ max_salt ∧ ikm.length ≤ max_ikm := by bound) → Vector Byte Nh
  Expand : (prk : Vector Byte Nh) → (info : Bytes) → (L : Nat) →
    (h : info.length ≤ max_info ∧ L ≤ max_L := by bound) → Vector Byte L
  max_L_lt : max_L < 256 ^ 2

/-- 4: an AEAD algorithm. -/
structure AEAD where
  aead_id : BitVec 16
  (Nk Nn Nt : Nat)
  Seal : (key : Vector Byte Nk) → (nonce : Vector Byte Nn) → (aad pt : Bytes) → Option (Vector Byte (pt.length + Nt))
  Open : (key : Vector Byte Nk) → (nonce : Vector Byte Nn) → (aad ct : Bytes) → Option Bytes

/-- 4: a ciphersuite, whose KDF admits the strings of fixed length that the key schedule gives it. -/
structure Ciphersuite where
  KEM : KEM
  KDF : KDF
  AEAD : AEAD
  sizes : KEM.Nsecret ≤ KDF.max_salt ∧ 2 + 7 + 10 + 10 + (1 + KDF.Nh + KDF.Nh) ≤ KDF.max_info ∧
    AEAD.Nk ≤ KDF.max_L ∧ AEAD.Nn ≤ KDF.max_L ∧ KDF.Nh ≤ KDF.max_L := by decide +kernel

/-- 4. -/
def LabeledExtract (K : KDF) (suite_id salt label ikm : Bytes)
    (h : salt.length ≤ K.max_salt ∧ 7 + suite_id.length + label.length + ikm.length ≤ K.max_ikm := by bound) :
    Vector Byte K.Nh :=
  let labeled_ikm := ascii "HPKE-v1" ++ suite_id ++ label ++ ikm
  K.Extract salt labeled_ikm

def LabeledExpand (K : KDF) (suite_id : Bytes) (prk : Vector Byte K.Nh) (label info : Bytes) (L : Nat)
    (h : 2 + 7 + suite_id.length + label.length + info.length ≤ K.max_info ∧ L ≤ K.max_L := by bound) :
    Vector Byte L :=
  have := K.max_L_lt
  let labeled_info := (I2OSP L 2).toList ++ ascii "HPKE-v1" ++ suite_id ++ label ++ info
  K.Expand prk labeled_info L

/-- 4.1: a Diffie-Hellman group, with the encodings of its keys. -/
structure Group where
  (Ndh Npk Nsk : Nat)
  (PrivateKey PublicKey : Type)
  pk : PrivateKey → Option PublicKey
  DH : (skX : PrivateKey) → (pkY : PublicKey) → Option (Vector Byte Ndh)
  SerializePublicKey : PublicKey → Vector Byte Npk
  DeserializePublicKey : Vector Byte Npk → Option PublicKey
  SerializePrivateKey : PrivateKey → Vector Byte Nsk
  DeserializePrivateKey : Vector Byte Nsk → Option PrivateKey

/-- 4.1: the `suite_id` of a KEM. -/
def KEM.suite_id (kem_id : BitVec 16) : Vector Byte 5 := first 3 (ascii "KEM") ++ I2OSP kem_id.toNat 2

/-- 4.1: what `DHKEM(Group, KDF)` is made from. The KDF admits the strings of fixed length that the KEM gives it. -/
structure DHKEM extends Group where
  kem_id : BitVec 16
  KDF : KDF
  Nsecret : Nat
  Random : Type
  GenerateKeyPair : Random → Option (PrivateKey × PublicKey)
  DeriveKeyPair : (ikm : Bytes) → (h : 7 + 5 + 7 + ikm.length ≤ KDF.max_ikm := by bound) →
    Option (PrivateKey × PublicKey)
  sizes : 7 + 5 + 7 + (Ndh + Ndh) ≤ KDF.max_ikm ∧ 2 + 7 + 5 + 13 + (Npk + Npk + Npk) ≤ KDF.max_info ∧
    Nsecret ≤ KDF.max_L

namespace DHKEM
variable (D : DHKEM)

/-- 4.1. -/
def ExtractAndExpand (dh kem_context : Bytes)
    (h : dh.length ≤ D.Ndh + D.Ndh ∧ kem_context.length ≤ D.Npk + D.Npk + D.Npk := by bound) : Vector Byte D.Nsecret :=
  have := D.sizes
  let suite_id := KEM.suite_id D.kem_id
  let eae_prk := LabeledExtract D.KDF suite_id [] (ascii "eae_prk") dh
  let shared_secret := LabeledExpand D.KDF suite_id eae_prk (ascii "shared_secret") kem_context D.Nsecret
  shared_secret

def Encap (pkR : D.PublicKey) (random : D.Random) : Option (Vector Byte D.Nsecret × Vector Byte D.Npk) := do
  let (skE, pkE) ← D.GenerateKeyPair random
  let dh ← D.DH skE pkR
  let enc := D.SerializePublicKey pkE
  let pkRm := D.SerializePublicKey pkR
  let kem_context := enc ++ pkRm
  let shared_secret := D.ExtractAndExpand dh kem_context
  return (shared_secret, enc)

def Decap (enc : Vector Byte D.Npk) (skR : D.PrivateKey) : Option (Vector Byte D.Nsecret) := do
  let pkE ← D.DeserializePublicKey enc
  let dh ← D.DH skR pkE
  let pkRm := D.SerializePublicKey (← D.pk skR)
  let kem_context := enc ++ pkRm
  let shared_secret := D.ExtractAndExpand dh kem_context
  return shared_secret

def AuthEncap (pkR : D.PublicKey) (skS : D.PrivateKey) (random : D.Random) :
    Option (Vector Byte D.Nsecret × Vector Byte D.Npk) := do
  let (skE, pkE) ← D.GenerateKeyPair random
  let dh := (← D.DH skE pkR) ++ (← D.DH skS pkR)
  let enc := D.SerializePublicKey pkE
  let pkRm := D.SerializePublicKey pkR
  let pkSm := D.SerializePublicKey (← D.pk skS)
  let kem_context := enc ++ pkRm ++ pkSm
  let shared_secret := D.ExtractAndExpand dh kem_context
  return (shared_secret, enc)

def AuthDecap (enc : Vector Byte D.Npk) (skR : D.PrivateKey) (pkS : D.PublicKey) : Option (Vector Byte D.Nsecret) := do
  let pkE ← D.DeserializePublicKey enc
  let dh := (← D.DH skR pkE) ++ (← D.DH skR pkS)
  let pkRm := D.SerializePublicKey (← D.pk skR)
  let pkSm := D.SerializePublicKey pkS
  let kem_context := enc ++ pkRm ++ pkSm
  let shared_secret := D.ExtractAndExpand dh kem_context
  return shared_secret

/-- 4.1: the KEM. -/
abbrev toKEM : KEM :=
  { D with
    Nenc := D.Npk
    max_ikm := D.KDF.max_ikm - (7 + 5 + 7)
    KeyRandom := D.Random
    EncapRandom := D.Random
    DeriveKeyPair ikm _ := D.DeriveKeyPair ikm (by have := D.sizes; omega)
    Encap := D.Encap
    Decap := D.Decap }

instance auth : D.toKEM.Auth := ⟨D.AuthEncap, D.AuthDecap⟩
instance privateKeys : D.toKEM.PrivateKeys := ⟨D.SerializePrivateKey, D.DeserializePrivateKey⟩

end DHKEM

/-! ## 5 Hybrid public key encryption -/

/-- Table 1. -/
def mode_base : Byte := 0x00
def mode_psk : Byte := 0x01
def mode_auth : Byte := 0x02
def mode_auth_psk : Byte := 0x03

/-- 5, 7.1.5: the modes of a KEM, where `Auth` says whether it provides `AuthEncap` and `AuthDecap`. -/
def PermittedMode (Auth : Bool) (mode : Byte) : Prop := ¬Auth → mode ∈ [mode_base, mode_psk]

variable (C : Ciphersuite)

/-- 5.1. -/
inductive Role | S | R

/-- 5.2. -/
structure Context (ROLE : Role) where
  key : Vector Byte C.AEAD.Nk
  base_nonce : Vector Byte C.AEAD.Nn
  seq : Fin (256 ^ C.AEAD.Nn)
  exporter_secret : Vector Byte C.KDF.Nh

abbrev ContextS := Context C .S
abbrev ContextR := Context C .R

/-- 5.1. -/
def Ciphersuite.suite_id : Vector Byte 10 :=
  first 4 (ascii "HPKE") ++
  I2OSP C.KEM.kem_id.toNat 2 ++
  I2OSP C.KDF.kdf_id.toNat 2 ++
  I2OSP C.AEAD.aead_id.toNat 2

abbrev default_info : Bytes := []
abbrev default_psk : Bytes := []
abbrev default_psk_id : Bytes := []

def VerifyPSKInputs (mode : Byte) (psk psk_id : Bytes) : Option Unit := do
  let got_psk : Bool := psk ≠ default_psk
  let got_psk_id : Bool := psk_id ≠ default_psk_id
  if got_psk ≠ got_psk_id then none -- Inconsistent PSK inputs
  if got_psk ∧ mode ∈ [mode_base, mode_auth] then none -- PSK input provided when not needed
  if ¬got_psk ∧ mode ∈ [mode_psk, mode_auth_psk] then none -- Missing required PSK input

/-- 5.1: the limits on the lengths of the inputs. -/
abbrev Lengths (info psk psk_id : Bytes) : Prop :=
  7 + 10 + 9 + info.length ≤ C.KDF.max_ikm ∧ 7 + 10 + 6 + psk.length ≤ C.KDF.max_ikm ∧
    7 + 10 + 11 + psk_id.length ≤ C.KDF.max_ikm

/-- 5.1. -/
def KeySchedule (ROLE : Role) (mode : Byte) (shared_secret : Vector Byte C.KEM.Nsecret) (info psk psk_id : Bytes)
    (h : Lengths C info psk psk_id := by bound) : Option (Context C ROLE) := do
  have := C.sizes
  VerifyPSKInputs mode psk psk_id
  let psk_id_hash := LabeledExtract C.KDF C.suite_id [] (ascii "psk_id_hash") psk_id
  let info_hash := LabeledExtract C.KDF C.suite_id [] (ascii "info_hash") info
  let key_schedule_context := #v[mode] ++ psk_id_hash ++ info_hash
  let secret := LabeledExtract C.KDF C.suite_id shared_secret (ascii "secret") psk
  let key := LabeledExpand C.KDF C.suite_id secret (ascii "key") key_schedule_context C.AEAD.Nk
  let base_nonce := LabeledExpand C.KDF C.suite_id secret (ascii "base_nonce") key_schedule_context C.AEAD.Nn
  let exporter_secret := LabeledExpand C.KDF C.suite_id secret (ascii "exp") key_schedule_context C.KDF.Nh
  return ⟨key, base_nonce, 0, exporter_secret⟩

/-- 5.1: the structure in the TLS presentation syntax, and its serialization. -/
structure KeyScheduleContext where
  mode : Byte
  psk_id_hash : Vector Byte C.KDF.Nh
  info_hash : Vector Byte C.KDF.Nh

def KeyScheduleContext.serialize {C : Ciphersuite} (x : KeyScheduleContext C) : Bytes :=
  x.mode :: (x.psk_id_hash ++ x.info_hash).toList

/-- 5.1: the results of the setup procedures. -/
abbrev SetupS := Option (Vector Byte C.KEM.Nenc × ContextS C)
abbrev SetupR := Option (ContextR C)

/-- 5.1.1. -/
def SetupBaseS (pkR : C.KEM.PublicKey) (info : Bytes) (random : C.KEM.EncapRandom)
    (h : Lengths C info default_psk default_psk_id := by bound) : SetupS C := do
  let (shared_secret, enc) ← C.KEM.Encap pkR random
  return (enc, ← KeySchedule C .S mode_base shared_secret info default_psk default_psk_id)

def SetupBaseR (enc : Vector Byte C.KEM.Nenc) (skR : C.KEM.PrivateKey) (info : Bytes)
    (h : Lengths C info default_psk default_psk_id := by bound) : SetupR C := do
  let shared_secret ← C.KEM.Decap enc skR
  KeySchedule C .R mode_base shared_secret info default_psk default_psk_id

/-- 5.1.2. -/
def SetupPSKS (pkR : C.KEM.PublicKey) (info psk psk_id : Bytes) (random : C.KEM.EncapRandom)
    (h : Lengths C info psk psk_id := by bound) : SetupS C := do
  let (shared_secret, enc) ← C.KEM.Encap pkR random
  return (enc, ← KeySchedule C .S mode_psk shared_secret info psk psk_id)

def SetupPSKR (enc : Vector Byte C.KEM.Nenc) (skR : C.KEM.PrivateKey) (info psk psk_id : Bytes)
    (h : Lengths C info psk psk_id := by bound) : SetupR C := do
  let shared_secret ← C.KEM.Decap enc skR
  KeySchedule C .R mode_psk shared_secret info psk psk_id

/-- 5.1.2, 5.1.4, 9.5: the length that 32 bytes of entropy need, and the recommended length. -/
def PermittedPSK (psk : Bytes) : Prop := 32 ≤ psk.length
def RecommendedPSK (psk : Bytes) : Prop := C.KDF.Nh ≤ psk.length

/-- 5.1.3. -/
def SetupAuthS [C.KEM.Auth] (pkR : C.KEM.PublicKey) (info : Bytes) (skS : C.KEM.PrivateKey)
    (random : C.KEM.EncapRandom) (h : Lengths C info default_psk default_psk_id := by bound) : SetupS C := do
  let (shared_secret, enc) ← AuthEncap pkR skS random
  return (enc, ← KeySchedule C .S mode_auth shared_secret info default_psk default_psk_id)

def SetupAuthR [C.KEM.Auth] (enc : Vector Byte C.KEM.Nenc) (skR : C.KEM.PrivateKey) (info : Bytes)
    (pkS : C.KEM.PublicKey) (h : Lengths C info default_psk default_psk_id := by bound) : SetupR C := do
  let shared_secret ← AuthDecap enc skR pkS
  KeySchedule C .R mode_auth shared_secret info default_psk default_psk_id

/-- 5.1.3: another identifier of the sender, to which the application wishes to bind the outputs. -/
def RecommendedInfo (info identifier : Bytes) : Prop := identifier <:+: info

/-- 5.1.4. -/
def SetupAuthPSKS [C.KEM.Auth] (pkR : C.KEM.PublicKey) (info psk psk_id : Bytes) (skS : C.KEM.PrivateKey)
    (random : C.KEM.EncapRandom) (h : Lengths C info psk psk_id := by bound) : SetupS C := do
  let (shared_secret, enc) ← AuthEncap pkR skS random
  return (enc, ← KeySchedule C .S mode_auth_psk shared_secret info psk psk_id)

def SetupAuthPSKR [C.KEM.Auth] (enc : Vector Byte C.KEM.Nenc) (skR : C.KEM.PrivateKey) (info psk psk_id : Bytes)
    (pkS : C.KEM.PublicKey) (h : Lengths C info psk psk_id := by bound) : SetupR C := do
  let shared_secret ← AuthDecap enc skR pkS
  KeySchedule C .R mode_auth_psk shared_secret info psk psk_id

variable {C} {ROLE : Role}

/-- 5.2. A method that changes the context also returns the new one. -/
def Context.ComputeNonce (self : Context C ROLE) (seq : Fin (256 ^ C.AEAD.Nn)) : Vector Byte C.AEAD.Nn :=
  let seq_bytes := I2OSP seq C.AEAD.Nn
  self.base_nonce ^^^ seq_bytes

def Context.IncrementSeq (self : Context C ROLE) : Option (Context C ROLE) :=
  if h : self.seq.val ≥ (1 <<< (8 * C.AEAD.Nn)) - 1 then none -- MessageLimitReachedError
  else some { self with seq := ⟨self.seq.val + 1, by simp [Nat.one_shiftLeft, Nat.pow_mul] at h; omega⟩ }

def ContextS.Seal (self : ContextS C) (aad pt : Bytes) :
    Option (Vector Byte (pt.length + C.AEAD.Nt) × ContextS C) := do
  let ct ← C.AEAD.Seal self.key (self.ComputeNonce self.seq) aad pt
  let self ← self.IncrementSeq
  return (ct, self)

def ContextR.Open (self : ContextR C) (aad ct : Bytes) : Option (Bytes × ContextR C) := do
  let pt ← C.AEAD.Open self.key (self.ComputeNonce self.seq) aad ct -- OpenError
  let self ← self.IncrementSeq
  return (pt, self)

/-- 5.3: the limits on the length of the context string and on `L`. -/
abbrev ExportLengths (C : Ciphersuite) (exporter_context : Bytes) (L : Nat) : Prop :=
  2 + 7 + 10 + 3 + exporter_context.length ≤ C.KDF.max_info ∧ L ≤ C.KDF.max_L

/-- 5.3. -/
def Context.Export (self : Context C ROLE) (exporter_context : Bytes) (L : Nat)
    (h : ExportLengths C exporter_context L := by bound) : Vector Byte L :=
  LabeledExpand C.KDF C.suite_id self.exporter_secret (ascii "sec") exporter_context L

/-! ## 6 Single-shot APIs

A template takes the result of `Setup<MODE>S` or `Setup<MODE>R` in place of the mode and the parameters of the setup. -/

/-- 6.1. -/
def Seal (setup : SetupS C) (aad pt : Bytes) :
    Option (Vector Byte C.KEM.Nenc × Vector Byte (pt.length + C.AEAD.Nt)) := do
  let (enc, ctx) ← setup
  let (ct, _) ← ctx.Seal aad pt
  return (enc, ct)

def Open (setup : SetupR C) (aad ct : Bytes) : Option Bytes := do
  let ctx ← setup
  let (pt, _) ← ctx.Open aad ct
  return pt

def SealAuthPSK (C : Ciphersuite) [C.KEM.Auth] (pkR : C.KEM.PublicKey) (info aad pt psk psk_id : Bytes)
    (skS : C.KEM.PrivateKey) (random : C.KEM.EncapRandom) (h : Lengths C info psk psk_id := by bound) :
    Option (Vector Byte C.KEM.Nenc × Vector Byte (pt.length + C.AEAD.Nt)) := do
  let (enc, ctx) ← SetupAuthPSKS C pkR info psk psk_id skS random
  let (ct, _) ← ctx.Seal aad pt
  return (enc, ct)

def OpenAuthPSK (C : Ciphersuite) [C.KEM.Auth] (enc : Vector Byte C.KEM.Nenc) (skR : C.KEM.PrivateKey)
    (info aad ct psk psk_id : Bytes) (pkS : C.KEM.PublicKey) (h : Lengths C info psk psk_id := by bound) :
    Option Bytes := do
  let ctx ← SetupAuthPSKR C enc skR info psk psk_id pkS
  let (pt, _) ← ctx.Open aad ct
  return pt

/-- 6.2. -/
def SendExport (setup : SetupS C) (exporter_context : Bytes) (L : Nat)
    (h : ExportLengths C exporter_context L := by bound) : Option (Vector Byte C.KEM.Nenc × Vector Byte L) := do
  let (enc, ctx) ← setup
  let exported := ctx.Export exporter_context L
  return (enc, exported)

def ReceiveExport (setup : SetupR C) (exporter_context : Bytes) (L : Nat)
    (h : ExportLengths C exporter_context L := by bound) : Option (Vector Byte L) := do
  let ctx ← setup
  return ctx.Export exporter_context L

/-! ## 7 Algorithm identifiers

Table 2 comes after 7.2 and the subsections of 7.1, which it uses. -/

/-- 7.2: HKDF as a KDF. `Hash.max - 1` is the greatest length that the hash function admits. -/
abbrev HKDF (kdf_id : BitVec 16) (Hash : Hash)
    (h : Hash.B + Hash.L + 1 < Hash.max ∧ 255 * Hash.L < 256 ^ 2 := by decide) : KDF where
  kdf_id := kdf_id
  Nh := Hash.L
  max_salt := Hash.max - 1
  max_ikm := Hash.max - 1 - Hash.B
  max_info := Hash.max - 1 - Hash.B - Hash.L - 1
  max_L := 255 * Hash.L
  Extract salt ikm _ := Rfc5869.HKDF_Extract Hash salt ikm
  Expand prk info L _ := Rfc5869.HKDF_Expand Hash prk info L
  max_L_lt := h.2

/-- Table 3. -/
abbrev HKDF_SHA256 := HKDF 0x0001 Fips180.SHA256.bytes
abbrev HKDF_SHA384 := HKDF 0x0002 Fips180.SHA384.bytes
abbrev HKDF_SHA512 := HKDF 0x0003 Fips180.SHA512.bytes

/-- 7.2.1: the limit on `psk`, `psk_id`, `info`, `exporter_context` and `ikm`. -/
def RecommendedLength (x : Bytes) : Prop := x.length ≤ 64

/-- 4, 7.1.3: the length of the input of `DeriveKeyPair`. -/
def KEM.RecommendedIkm (K : KEM) (ikm : Bytes) : Prop := K.Nsk ≤ ikm.length

/-! P-256, P-384 and P-521. A private key is an integer, and a public key a pair of coordinates. -/
namespace NIST
open Sec1 (mlen)
variable {p : Nat} [NeZero p] (T : Domain (.prime p))

/-- 7.1.1. -/
def SerializePublicKey (pkX : GF p × GF p) : Vector Byte (2 * mlen (.prime p) + 1) :=
  first _ (Sec1.pointToOctets (K := .prime p) false pkX) (by simp [Sec1.pointToOctets]; omega)

def DeserializePublicKey (pkXm : Vector Byte (2 * mlen (.prime p) + 1)) : Option (GF p × GF p) :=
  (Sec1.octetsToPoint T.toCurve pkXm).join -- DeserializeError

/-- 7.1.2. -/
def SerializePrivateKey (skX : Nat) : Vector Byte (mlen (.prime T.n)) :=
  Sec1.elementToOctets (K := .prime T.n) (skX mod T.n)

def DeserializePrivateKey (skXm : Vector Byte (mlen (.prime T.n))) : Option Nat := do
  let skX ← Sec1.octetsToElement (.prime T.n) skXm -- DeserializeError
  guard (skX ≠ 0)
  return skX.val

/-- 3, 4: there is no public key at infinity. -/
def pk (skX : Nat) : Option (GF p × GF p) := T.mul skX T.G

/-- 7.1.3: the loop, entered with the given `sk` and `counter`. -/
def rejectionSampling (K : KDF) (suite_id : Vector Byte 5) (order Nsk : Nat) (bitmask : Byte)
    (dkp_prk : Vector Byte K.Nh) (sk counter : Nat)
    (h : 2 + 7 + 5 + 9 + 1 ≤ K.max_info ∧ 0 < Nsk ∧ Nsk ≤ K.max_L := by bound) : Option Nat :=
  if sk = 0 ∨ sk ≥ order then
    if _ : counter > 255 then none -- DeriveKeyPairError
    else
      let bytes := LabeledExpand K suite_id dkp_prk (ascii "candidate") (I2OSP counter 1) Nsk
      let bytes := bytes.set 0 (bytes[0] &&& bitmask)
      let sk := OS2IP bytes
      let counter := counter + 1
      rejectionSampling K suite_id order Nsk bitmask dkp_prk sk counter
  else some sk
termination_by 256 - counter

/-- 7.1.3. -/
def DeriveKeyPair (K : KDF) (suite_id : Vector Byte 5) (bitmask : Byte) (ikm : Bytes)
    (h : 7 + 5 + 7 + ikm.length ≤ K.max_ikm := by bound)
    (sizes : 2 + 7 + 5 + 9 + 1 ≤ K.max_info ∧ 0 < mlen (.prime T.n) ∧ mlen (.prime T.n) ≤ K.max_L := by bound) :
    Option (Nat × (GF p × GF p)) := do
  let dkp_prk := LabeledExtract K suite_id [] (ascii "dkp_prk") ikm
  let sk ← rejectionSampling K suite_id T.n (mlen (.prime T.n)) bitmask dkp_prk (sk := 0) (counter := 0)
  return (sk, ← pk T sk)

/-- 4.1, 7.1.4. -/
def DH (skX : Nat) (pkY : GF p × GF p) : Option (Vector Byte (mlen (.prime p))) := do
  let pkY ← Sp80056a.ECC.partialValidation T (Point.val (K := .prime p) pkY) -- ValidationError
  let (x, _) ← T.mul skX pkY -- ValidationError
  return Sec1.elementToOctets x

/-- 7.1: the group. -/
abbrev group : Group where
  Ndh := mlen (.prime p)
  Npk := 2 * mlen (.prime p) + 1
  Nsk := mlen (.prime T.n)
  PrivateKey := Nat
  PublicKey := GF p × GF p
  pk := pk T
  DH := DH T
  SerializePublicKey := SerializePublicKey
  DeserializePublicKey := DeserializePublicKey T
  SerializePrivateKey := SerializePrivateKey T
  DeserializePrivateKey := DeserializePrivateKey T

end NIST

/-! X25519 and X448. Keys are strings of `n` bytes. -/
namespace XDH
variable {n : Nat}

/-- 7.1.2: clamping. -/
def clamp25519 (k : Vector Byte 32) : Vector Byte 32 :=
  let k := k.set 0 (k[0] &&& 0xf8)
  let k := k.set 31 (k[31] &&& 0x7f)
  k.set 31 (k[31] ||| 0x40)

def clamp448 (k : Vector Byte 56) : Vector Byte 56 :=
  let k := k.set 0 (k[0] &&& 0xfc)
  k.set 55 (k[55] ||| 0x80)

/-- 7.1.2. -/
def DeserializePrivateKey (clamp : Vector Byte n → Vector Byte n) (order : Nat) (skXm : Vector Byte n) :
    Option (Vector Byte n) := do
  let skX := clamp skXm
  guard (¬order ∣ natOfBytesLE skX)
  return skX

/-- 7.1.3. -/
def DeriveKeyPair (pk : Vector Byte n → Vector Byte n) (K : KDF) (suite_id : Vector Byte 5) (ikm : Bytes)
    (h : 7 + 5 + 7 + ikm.length ≤ K.max_ikm := by bound)
    (sizes : 2 + 7 + 5 + 2 ≤ K.max_info ∧ n ≤ K.max_L := by bound) : Vector Byte n × Vector Byte n :=
  let dkp_prk := LabeledExtract K suite_id [] (ascii "dkp_prk") ikm
  let sk := LabeledExpand K suite_id dkp_prk (ascii "sk") [] n
  (sk, pk sk)

/-- 7.1.1, 7.1.2, 7.1.4: the group. -/
abbrev group (pk : Vector Byte n → Vector Byte n) (DH : Vector Byte n → Vector Byte n → Option (Vector Byte n))
    (clamp : Vector Byte n → Vector Byte n) (order : Nat) : Group where
  Ndh := n
  Npk := n
  Nsk := n
  PrivateKey := Vector Byte n
  PublicKey := Vector Byte n
  pk skX := pk skX
  DH := DH
  SerializePublicKey pkX := pkX
  DeserializePublicKey pkXm := pkXm
  SerializePrivateKey skX := clamp skX
  DeserializePrivateKey := DeserializePrivateKey clamp order

end XDH

/-- 4, 4.1: a variant in this document. `GenerateKeyPair` is `DeriveKeyPair(random(Nsk))`. -/
abbrev variant (kem_id : BitVec 16) (G : Group) (K : KDF)
    (DeriveKeyPair : (suite_id : Vector Byte 5) → (ikm : Bytes) →
      (h : 7 + 5 + 7 + ikm.length ≤ K.max_ikm := by bound) → Option (G.PrivateKey × G.PublicKey))
    (sizes : 7 + 5 + 7 + G.Nsk ≤ K.max_ikm ∧ 7 + 5 + 7 + (G.Ndh + G.Ndh) ≤ K.max_ikm ∧
      2 + 7 + 5 + 13 + (G.Npk + G.Npk + G.Npk) ≤ K.max_info ∧ K.Nh ≤ K.max_L := by decide +kernel) : DHKEM :=
  { G with
    kem_id := kem_id
    KDF := K
    Nsecret := K.Nh
    Random := RBG G.Nsk
    GenerateKeyPair random := do DeriveKeyPair (KEM.suite_id kem_id) (← random)
    DeriveKeyPair ikm _ := DeriveKeyPair (KEM.suite_id kem_id) ikm
    sizes := sizes.2 }

section
open Sp800186 Rfc7748

/-- Table 2, with `bitmask` of 7.1.3. -/
abbrev DHKEM_P256 := variant 0x0010 (NIST.group P256) HKDF_SHA256
  fun suite_id ikm h => NIST.DeriveKeyPair P256 HKDF_SHA256 suite_id 0xFF ikm h (by decide +kernel)
abbrev DHKEM_P384 := variant 0x0011 (NIST.group P384) HKDF_SHA384
  fun suite_id ikm h => NIST.DeriveKeyPair P384 HKDF_SHA384 suite_id 0xFF ikm h (by decide +kernel)
abbrev DHKEM_P521 := variant 0x0012 (NIST.group P521) HKDF_SHA512
  fun suite_id ikm h => NIST.DeriveKeyPair P521 HKDF_SHA512 suite_id 0x01 ikm h (by decide +kernel)
abbrev DHKEM_X25519 := variant 0x0020
  (XDH.group publicKey25519 sharedSecret25519 XDH.clamp25519 curve25519.order) HKDF_SHA256
  fun suite_id ikm h => XDH.DeriveKeyPair publicKey25519 HKDF_SHA256 suite_id ikm h (by decide)
abbrev DHKEM_X448 := variant 0x0021
  (XDH.group publicKey448 sharedSecret448 XDH.clamp448 curve448.order) HKDF_SHA512
  fun suite_id ikm h => XDH.DeriveKeyPair publicKey448 HKDF_SHA512 suite_id ikm h (by decide)

/-- Table 2: the column Auth. -/
instance : DHKEM_P256.toKEM.Auth := DHKEM.auth _
instance : DHKEM_P384.toKEM.Auth := DHKEM.auth _
instance : DHKEM_P521.toKEM.Auth := DHKEM.auth _
instance : DHKEM_X25519.toKEM.Auth := DHKEM.auth _
instance : DHKEM_X448.toKEM.Auth := DHKEM.auth _

/-- 7.1.2. -/
instance : DHKEM_P256.toKEM.PrivateKeys := DHKEM.privateKeys _
instance : DHKEM_P384.toKEM.PrivateKeys := DHKEM.privateKeys _
instance : DHKEM_P521.toKEM.PrivateKeys := DHKEM.privateKeys _
instance : DHKEM_X25519.toKEM.PrivateKeys := DHKEM.privateKeys _
instance : DHKEM_X448.toKEM.PrivateKeys := DHKEM.privateKeys _

end

/-- 4, 10: an algorithm of RFC 5116 whose ciphertext is `Nt` bytes longer than the plaintext. -/
abbrev AEAD.ofRfc5116 (aead_id : BitVec 16) (X : Rfc5116.AEAD) (Nn Nt : Nat)
    (h : ∀ p, X.C_LEN p = p + Nt := by intro; rfl) : AEAD where
  aead_id := aead_id
  Nk := X.K_LEN
  Nn := Nn
  Nt := Nt
  Seal key nonce aad pt := (X.tryEncrypt key nonce pt aad).map (·.cast (h _)) -- MessageLimitReachedError
  Open key nonce aad ct := X.tryDecrypt key nonce aad ct -- OpenError, MessageLimitReachedError

/-- Table 5. -/
abbrev AES_128_GCM := AEAD.ofRfc5116 0x0001 Rfc5116.AEAD_AES_128_GCM 12 16
abbrev AES_256_GCM := AEAD.ofRfc5116 0x0002 Rfc5116.AEAD_AES_256_GCM 12 16
abbrev ChaCha20Poly1305 := AEAD.ofRfc5116 0x0003 Rfc8439.AEAD_CHACHA20_POLY1305 12 16
abbrev ExportOnly : AEAD where
  aead_id := 0xFFFF
  Nk := 0
  Nn := 0
  Nt := 0
  Seal _ _ _ _ := none
  Open _ _ _ _ := none

/-! ## 8 API considerations -/

/-- 8.1: an application that uses single-shot APIs alone puts nothing in `x`, which is `aad` or `exporter_context`. -/
def RecommendedAuxiliary (x : Bytes) : Prop := x = []

/-- 8.1: with single-shot APIs alone, `info` is not used together with `x`, which is `aad` or `exporter_context`. -/
def RecommendedSingleShot (info x : Bytes) : Prop := info = [] ∨ x = []

/-! ## 9 Security considerations -/

/-- 9.2.3: the inputs of `DeriveKeyPair`, each with the identifier of its KEM. -/
def PermittedIkms (uses : List (BitVec 16 × Bytes)) : Prop := ∀ a ∈ uses, ∀ b ∈ uses, a.2 = b.2 → a.1 = b.1

/-- 9.2.3: the random inputs of all calls of `Encap` and `AuthEncap`. -/
def PermittedRandomness (K : KEM) (draws : List K.EncapRandom) : Prop := draws.Nodup

/-- 9.3: the security levels of the KDF, the KEM and, if applicable, the PSK. -/
def RecommendedLevels (KDF KEM : Nat) (PSK : Option Nat) : Prop := KEM ≤ KDF ∧ ∀ level ∈ PSK, level ≤ KDF

/-- 9.7.1: the ciphertexts that `ContextS.Seal` generated, and those presented to `ContextR.Open`. -/
def PermittedOrder (generated presented : List Bytes) : Prop := presented <+: generated

/-- 9.7.1: the information that determines the place of a message in the order. -/
def RecommendedAad (aad ordering : Bytes) : Prop := ordering <:+: aad

/-- 9.8: the key and the nonce for a response. -/
def response (context : Context C ROLE) (h : 2 + 7 + 10 + 3 + 14 ≤ C.KDF.max_info := by bound) :
    Vector Byte C.AEAD.Nk × Vector Byte C.AEAD.Nn :=
  have := C.sizes
  let key := context.Export (ascii "response key") C.AEAD.Nk ⟨by bound, by bound⟩
  let nonce := context.Export (ascii "response nonce") C.AEAD.Nn ⟨by bound, by bound⟩
  (key, nonce)

/-! ## 11 IANA considerations -/

/-- 11.1: the initial contents, from Table 2. -/
def KEM.registry (value : BitVec 16) : Option KEM :=
  [DHKEM_P256.toKEM, DHKEM_P384.toKEM, DHKEM_P521.toKEM, DHKEM_X25519.toKEM, DHKEM_X448.toKEM].find? (·.kem_id = value)

/-- 11.2: from Table 3. -/
def KDF.registry (value : BitVec 16) : Option KDF := [HKDF_SHA256, HKDF_SHA384, HKDF_SHA512].find? (·.kdf_id = value)

/-- 11.3: from Table 5. -/
def AEAD.registry (value : BitVec 16) : Option AEAD :=
  [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305, ExportOnly].find? (·.aead_id = value)

end Standards.Rfc9180
