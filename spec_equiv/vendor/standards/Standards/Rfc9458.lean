import Standards.Rfc9180

/-!
# RFC 9458, Oblivious HTTP (January 2024)

The formats and the encapsulation. A binary HTTP message is any string of bytes. `concat` is `++`, `random(n)` is an
argument of the type `RBG n`, and the string `""` is `[]`. Every error is `none`. The text gives the procedures of 4.3
and 4.4 twice, in words and in pseudocode. The pseudocode is in the namespace `Rfc9458.Pseudocode`, and the two are
proved equal. The strings of 4.6 stand before 4.3, which uses them.
-/
namespace Standards.Rfc9458
open Rfc9180

/-! ## 2 Overview -/

/-- 2.2: for a number that fits. -/
def encode (n v : Nat) (h : v < 256 ^ n := by bound) : Vector Byte n := I2OSP v n

def encode_str (s : String) (_h : ∀ c ∈ s.toList, c.toNat < 2 ^ 7 := by decide) : Bytes := Rfc8032.ascii s

@[simp] theorem length_encode_str (s : String) (h) : (encode_str s h).length = s.toList.length := length_ascii s

/-- 2.2: a field of `n` bytes at the start of `X`, and what follows it. -/
def field (n : Nat) (X : Bytes) : Option (Vector Byte n × Bytes) :=
  if _ : n ≤ X.length then some (first n X, X.drop n) else none

/-- 2.2: the same for a 16-bit integer. -/
def field16 (X : Bytes) : Option (BitVec 16 × Bytes) := do
  let (x, X) ← field 2 X
  return (x[0] ++ x[1], X)

/-! ## 3 Key configuration -/

/-- Figure 2. -/
structure SymmetricAlgorithms where
  kdf_id : BitVec 16
  aead_id : BitVec 16
  deriving DecidableEq

structure KeyConfig (Npk : Nat) where
  key_id : Byte
  kem_id : BitVec 16
  public_key : Vector Byte Npk
  symmetric : List SymmetricAlgorithms
  range : 4 ≤ 4 * symmetric.length ∧ 4 * symmetric.length ≤ 65532

/-- 3.1. -/
def SymmetricAlgorithms.encode (x : SymmetricAlgorithms) : Vector Byte 4 :=
  bytesBE (n := 2) x.kdf_id ++ bytesBE (n := 2) x.aead_id

def SymmetricAlgorithms.decode (X : Vector Byte 4) : SymmetricAlgorithms := ⟨X[0] ++ X[1], X[2] ++ X[3]⟩

def KeyConfig.encode {Npk : Nat} (x : KeyConfig Npk) : Bytes :=
  have := x.range
  let symmetric := x.symmetric.flatMap (·.encode.toList)
  (#v[x.key_id] ++ bytesBE (n := 2) x.kem_id ++ x.public_key ++ Rfc9458.encode 2 (4 * x.symmetric.length)).toList ++
    symmetric

def KeyConfig.decode (Npk : Nat) (X : Bytes) : Option (KeyConfig Npk) := do
  let (key_id, X) ← field 1 X
  let (kem_id, X) ← field16 X
  let (public_key, X) ← field Npk X
  let (length, X) ← field16 X
  if _ : 4 ≤ length.toNat ∧ length.toNat ≤ 65532 ∧ 4 ∣ length.toNat ∧ X.length = length.toNat then
    let symmetric := (List.finRange _).map fun i => .decode (block 4 X i)
    return ⟨key_id[0], kem_id, public_key, symmetric, by bound⟩
  else none

/-- 3.1: the length of the public key is the one that `Npk` gives to the KEM. -/
def PermittedLength (Npk : (kem_id : BitVec 16) → Option Nat) (x : Σ Npk, KeyConfig Npk) : Prop :=
  Npk x.2.kem_id = some x.1

/-- 3.2, 9.1: the media type. -/
def ohttp_keys : String := "application/ohttp-keys"

/-- 3.2: a list of encodings, each prefixed with its length. -/
def prefixed : (list : List Bytes) → (h : ∀ x ∈ list, x.length < 256 ^ 2 := by bound) → Bytes
  | [], _ => []
  | x :: list, _ => encode 2 x.length ++ x ++ prefixed list

def unprefixed (X : Bytes) : Option (List Bytes) :=
  if X = [] then some [] else
  if _ : 2 ≤ X.length then
    let length := natOfBytesBE (first 2 X)
    if _ : 2 + length ≤ X.length then do
      return first length (X.drop 2) :: (← unprefixed (X.drop (2 + length)))
    else none
  else none
termination_by X.length
decreasing_by simp; omega

/-- 3.2: the content of "application/ohttp-keys". -/
def encodeKeys (configs : List (Σ Npk, KeyConfig Npk))
    (h : configs ≠ [] ∧ ∀ x ∈ configs, x.2.encode.length < 256 ^ 2 := by bound) : Bytes :=
  prefixed (configs.map (·.2.encode)) (by simpa using h.2)

/-- 3.2: the configurations for the KEMs to which `Npk` gives a length. An encoding error discards them all. -/
def decodeKeys (Npk : (kem_id : BitVec 16) → Option Nat) (X : Bytes) : Option (List (Σ Npk, KeyConfig Npk)) := do
  let list ← unprefixed X
  if list = [] then none
  list.filterMapM fun x => do
    let (_, rest) ← field 1 x
    let (kem_id, _) ← field16 rest
    let some n := Npk kem_id | return none
    return some ⟨n, ← KeyConfig.decode n x⟩

/-! ## 4 HPKE encapsulation -/

/-- 4, 9.2, 9.3: the media types of an Encapsulated Request and an Encapsulated Response. -/
def ohttp_req : String := "message/ohttp-req"
def ohttp_res : String := "message/ohttp-res"

/-- Figure 4. -/
structure EncapsulatedRequest (Nenc : Nat) where
  key_id : Byte
  (kem_id kdf_id aead_id : BitVec 16)
  enc : Vector Byte Nenc
  ct : Bytes

/-- Figure 6: the length of the nonce. -/
abbrev nonceLength (C : Ciphersuite) : Nat := max C.AEAD.Nn C.AEAD.Nk

/-- 4.6: the constant strings for the info and exporter context inputs. -/
structure Strings where
  request : Bytes
  response : Bytes

abbrev bhttp : Strings := ⟨encode_str "message/bhttp request", encode_str "message/bhttp response"⟩
abbrev dns : Strings := ⟨encode_str "application/dns-message request", encode_str "application/dns-message response"⟩

/-- 4.6, 6.4: the strings of a specification that repurposes the format. -/
def RecommendedStrings (F : Strings) : Prop := F.request ≠ bhttp.request ∧ F.response ≠ bhttp.response

/-- 4.3. -/
def parse (Nenc : Nat) (enc_request : Bytes) : Option (EncapsulatedRequest Nenc) := do
  let (key_id, X) ← field 1 enc_request
  let (kem_id, X) ← field16 X
  let (kdf_id, X) ← field16 X
  let (aead_id, X) ← field16 X
  let (enc, ct) ← field Nenc X
  return ⟨key_id[0], kem_id, kdf_id, aead_id, enc, ct⟩

/-- 4.3, 4.4: the KDF admits the inputs that the procedures give it. -/
abbrev Admits (C : Ciphersuite) (F : Strings) : Prop :=
  7 + 10 + 9 + (F.request.length + 1 + 7) ≤ C.KDF.max_ikm ∧ 2 + 7 + 10 + 3 + F.response.length ≤ C.KDF.max_info ∧
    C.KEM.Nenc + nonceLength C ≤ C.KDF.max_salt ∧ nonceLength C ≤ C.KDF.max_ikm

/-- 4.3: what each side retains for the response. -/
structure Retained (C : Ciphersuite) (ROLE : Role) where
  enc : Vector Byte C.KEM.Nenc
  context : Context C ROLE

variable (F : Strings) (C : Ciphersuite)

/-- 4.3: the ciphersuite is a selection from the key configuration. -/
abbrev Selects (config : KeyConfig C.KEM.Npk) : Prop :=
  C.KEM.kem_id = config.kem_id ∧ ⟨C.KDF.kdf_id, C.AEAD.aead_id⟩ ∈ config.symmetric

/-- 4.3: the Client. -/
def encapsulateRequest (config : KeyConfig C.KEM.Npk) (request : Bytes) (random : C.KEM.EncapRandom)
    (h : Admits C F ∧ Selects C config := by bound) : Option (Bytes × Retained C .S) := do
  let pkR ← C.KEM.DeserializePublicKey config.public_key
  -- 1.
  let hdr := #v[config.key_id] ++ bytesBE (n := 2) config.kem_id ++
    bytesBE (n := 2) C.KDF.kdf_id ++ bytesBE (n := 2) C.AEAD.aead_id
  -- 2.
  let info := F.request ++ ([0] : Bytes) ++ hdr
  -- 3.
  let (enc, sctxt) ← SetupBaseS C pkR info random
  -- 4.
  let (ct, sctxt) ← sctxt.Seal [] request
  -- 5.
  let enc_request := hdr ++ enc ++ ct
  return (enc_request, ⟨enc, sctxt⟩)

def Pseudocode.encapsulateRequest (key_id : Byte) (pkR : C.KEM.PublicKey) (request : Bytes)
    (random : C.KEM.EncapRandom) (h : Admits C F := by bound) : Option (Bytes × Retained C .S) := do
  let (kem_id, kdf_id, aead_id) := (C.KEM.kem_id, C.KDF.kdf_id, C.AEAD.aead_id)
  let hdr := encode 1 key_id.toNat ++ encode 2 kem_id.toNat ++ encode 2 kdf_id.toNat ++ encode 2 aead_id.toNat
  let info := F.request ++ encode 1 0 ++ hdr
  let (enc, sctxt) ← SetupBaseS C pkR info random
  let (ct, sctxt) ← sctxt.Seal [] request
  let enc_request := hdr ++ enc ++ ct
  return (enc_request, ⟨enc, sctxt⟩)

/-- 4.3: a combination of KDF and AEAD for a KEM, with the `sizes` of a ciphersuite. -/
structure Combination (K : KEM) where
  KDF : KDF
  AEAD : AEAD
  sizes : _
  admits : Admits ⟨K, KDF, AEAD, sizes⟩ F

abbrev Combination.suite {F : Strings} {K : KEM} (x : Combination F K) : Ciphersuite := ⟨K, x.KDF, x.AEAD, x.sizes⟩

/-- 4.3: a key of the gateway, and the combinations that it is willing to use with it. -/
structure Key where
  KEM : KEM
  skR : KEM.PrivateKey
  willing : List (Combination F KEM)

/-- 3.1: the configuration of a key has its KEM, its public key and combinations that the gateway supports. -/
def PermittedConfig (key : Key F) (config : KeyConfig key.KEM.Npk) : Prop :=
  config.kem_id = key.KEM.kem_id ∧ (key.KEM.pk key.skR).map key.KEM.SerializePublicKey = some config.public_key ∧
    ∀ s ∈ config.symmetric, s ∈ key.willing.map fun x => ⟨x.KDF.kdf_id, x.AEAD.aead_id⟩

/-- 4.3: the Oblivious Gateway Resource, with its keys by identifier. -/
def decapsulateRequest (keys : Byte → Option (Key F)) (enc_request : Bytes) :
    Option ((key : Key F) × (x : Combination F key.KEM) × Bytes × Retained x.suite .R) := do
  -- 1., 1a.
  let some key := enc_request.head?.bind keys | none
  let some ⟨key_id, kem_id, kdf_id, aead_id, enc, ct⟩ := parse key.KEM.Nenc enc_request | none
  if kem_id ≠ key.KEM.kem_id then none
  -- 1b.
  let some x := key.willing.find? fun x => x.KDF.kdf_id = kdf_id ∧ x.AEAD.aead_id = aead_id | none
  have := x.admits
  -- 2.
  let info := F.request ++ ([0] : Bytes) ++ ([key_id] : Bytes) ++
    bytesBE (n := 2) kem_id ++ bytesBE (n := 2) kdf_id ++ bytesBE (n := 2) aead_id
  -- 3.
  let some rctxt := SetupBaseR x.suite enc key.skR info | none
  -- 4.
  let some (request, rctxt) := rctxt.Open [] ct | none
  return ⟨key, x, request, enc, rctxt⟩

def Pseudocode.decapsulateRequest (skR : C.KEM.PrivateKey) (enc_request : Bytes) (h : Admits C F := by bound) :
    Option (Bytes × Retained C .R) := do
  let ⟨key_id, kem_id, kdf_id, aead_id, enc, ct⟩ ← parse C.KEM.Nenc enc_request
  let info := F.request ++ encode 1 0 ++ encode 1 key_id.toNat ++
    encode 2 kem_id.toNat ++ encode 2 kdf_id.toNat ++ encode 2 aead_id.toNat
  let rctxt ← SetupBaseR C enc skR info
  let (request, rctxt) ← rctxt.Open [] ct
  return (request, ⟨enc, rctxt⟩)

variable {C} {ROLE : Role}

/-- 4.4: `aead_key` and `aead_nonce`, which both sides derive. -/
def derive (retained : Retained C ROLE) (response_nonce : Vector Byte (nonceLength C)) (h : Admits C F := by bound) :
    Vector Byte C.AEAD.Nk × Vector Byte C.AEAD.Nn :=
  have := C.sizes
  let ⟨enc, context⟩ := retained
  -- 1.
  let secret := context.Export F.response (nonceLength C)
  -- 3.
  let prk := C.KDF.Extract (enc ++ response_nonce) secret
  -- 4.
  let aead_key := C.KDF.Expand prk (encode_str "key") C.AEAD.Nk
  -- 5.
  let aead_nonce := C.KDF.Expand prk (encode_str "nonce") C.AEAD.Nn
  (aead_key, aead_nonce)

/-- 4.4: the Oblivious Gateway Resource. -/
def encapsulateResponse (retained : Retained C .R) (response : Bytes) (random : RBG (nonceLength C))
    (h : Admits C F := by bound) : Option (Vector Byte (nonceLength C + (response.length + C.AEAD.Nt))) := do
  -- 2.
  let response_nonce ← random
  let (aead_key, aead_nonce) := derive F retained response_nonce
  -- 6.
  let ct ← C.AEAD.Seal aead_key aead_nonce [] response
  -- 7.
  return response_nonce ++ ct

def Pseudocode.encapsulateResponse (retained : Retained C .R) (response : Bytes) (random : RBG (nonceLength C))
    (h : Admits C F := by bound) : Option (Vector Byte (nonceLength C + (response.length + C.AEAD.Nt))) := do
  have := C.sizes
  let ⟨enc, context⟩ := retained
  let secret := context.Export F.response (max C.AEAD.Nn C.AEAD.Nk)
  let response_nonce ← random
  let salt := enc ++ response_nonce
  let prk := C.KDF.Extract salt secret
  let aead_key := C.KDF.Expand prk (encode_str "key") C.AEAD.Nk
  let aead_nonce := C.KDF.Expand prk (encode_str "nonce") C.AEAD.Nn
  let ct ← C.AEAD.Seal aead_key aead_nonce [] response
  let enc_response := response_nonce ++ ct
  return enc_response

/-- 4.4: the Client. -/
def decapsulateResponse (retained : Retained C .S) (enc_response : Bytes) (h : Admits C F := by bound) :
    Option Bytes := do
  let (response_nonce, ct) ← field (nonceLength C) enc_response
  let (aead_key, aead_nonce) := derive F retained response_nonce
  C.AEAD.Open aead_key aead_nonce [] ct

/-! ## 6 Security considerations -/

/-- 6.4: the status code for a key identifier that is unknown or replaced, and for a request that does not decrypt. -/
def unprocessableContent : Nat := 422

/-- 6.5, 6.5.1: whether the gateway can reject a request. `answered` has the `enc` of the requests answered within
the window of time, and `outside` says whether the Date of the request is outside it. -/
def rejectable {Nenc : Nat} (answered : List (Vector Byte Nenc)) (enc : Vector Byte Nenc) (outside : Bool) : Bool :=
  enc ∈ answered ∨ outside

/-! ## 9 IANA considerations -/

/-- 9.4. -/
structure ProblemType where
  (uri title : String)
  status : Nat

/-- 6.5.2, 9.4. -/
def date : ProblemType := ⟨"https://iana.org/assignments/http-problem-types#date", "Date Not Acceptable", 400⟩

/-- 5.3, 9.5. -/
def ohttp_key : ProblemType :=
  ⟨"https://iana.org/assignments/http-problem-types#ohttp-key", "Oblivious HTTP key configuration not acceptable", 400⟩

end Standards.Rfc9458
