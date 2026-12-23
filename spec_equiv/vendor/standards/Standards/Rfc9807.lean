import Standards.Rfc7914.Fast
import Standards.Rfc9106.Fast
import Standards.Rfc9497
import Standards.Rfc9846

/-!
# RFC 9807, The OPAQUE Augmented Password-Authenticated Key Exchange (aPAKE) Protocol (July 2025)

In the notation of 1.2, `concat` is `++`, `xor` is `^^^`, `ct_equal` is `=`, nil is `none`, `""` is `[]` and
`random(n)` is an argument of type `RBG n`. A function that raises an error, whatever its name, returns `none`. A
structure in TLS notation has `encode` and, if it is received, `read`. A function that writes to `state` returns it
last, and one that reads it takes it first. The interface of the group (6.4.1) and the configuration (7) stand before
the sections that use them, and so do 6.3 and 6.4 before 6.2.
-/
namespace Standards.Rfc9807
open Rfc8017 (I2OSP OS2IP)
open Rfc8032 (ascii)
open Rfc9497 (Ciphersuite PrivateInput PublicInput)
open Rfc9846 (uint16 Opaque Reader fixed)

/-! ## 1 Introduction -/

/-- 1.2. -/
abbrev zeroes (n : Nat) : Vector Byte n := .replicate n 0

/-! ## 2 Cryptographic dependencies -/

/-- 2. -/
abbrev Nn : Nat := 32
abbrev Nseed : Nat := 32

/-- 2.2: here and in 2.3, `none` is the refusal of an input that the function does not take. -/
class KeyDerivation where
  Nx : Nat
  Extract : (salt ikm : Bytes) → Option (Vector Byte Nx)
  Expand : (prk info : Bytes) → (L : Nat) → Option (Vector Byte L)

class MessageAuthentication where
  Nm : Nat
  MAC : (key msg : Bytes) → Option (Vector Byte Nm)

/-- 2.3. -/
class HashFunction where
  Nh : Nat
  Hash : (msg : Bytes) → Option (Vector Byte Nh)

class KeyStretching where
  Stretch : (msg : Bytes) → Option Bytes

/-- 6.4.1, with the validation of public keys that 10.7 requires. `Ndh` is the length of an output. -/
class Group where
  (Npk Nsk Ndh : Nat)
  PrivateKey : Type
  DeriveDiffieHellmanKeyPair : (seed : Vector Byte Nseed) → Option (PrivateKey × Vector Byte Npk)
  DiffieHellman : (k : PrivateKey) → (B : Vector Byte Npk) → Option (Vector Byte Ndh)
  valid : (B : Vector Byte Npk) → Bool

export KeyDerivation (Nx Extract Expand)
export MessageAuthentication (Nm MAC)
export HashFunction (Nh Hash)
export KeyStretching (Stretch)
export Group (Npk Nsk PrivateKey DeriveDiffieHellmanKeyPair DiffieHellman valid)

/-- 7: a public key can stand as an identity (4), and `Nx` and a digest fit into a CustomLabel (6.4.2.1). -/
class Configuration where
  OPRF : Ciphersuite
  KDF : KeyDerivation
  MAC : MessageAuthentication
  Hash : HashFunction
  KSF : KeyStretching
  Group : Group
  context : Bytes
  sizes : (1 ≤ Group.Npk ∧ Group.Npk ≤ 2 ^ 16 - 1) ∧ KDF.Nx < 2 ^ 16 ∧ Hash.Nh ≤ 255 := by decide

attribute [reducible, instance] Configuration.KDF Configuration.MAC Configuration.Hash Configuration.KSF
  Configuration.Group
export Configuration (OPRF context)

/-- 2.1: the context string of `modeOPRF`, and a string literal as the argument `info`. -/
def contextString (G : Ciphersuite) : Bytes := (Rfc9497.SetupOPRFClient G).contextString
def info (s : String) (h : (ascii s).length ≤ 2 ^ 16 - 1 := by decide) : PublicInput := ⟨ascii s, h⟩

section
variable [Configuration]

/-- 2.1. -/
abbrev Noe : Nat := OPRF.Ne
abbrev Nok : Nat := OPRF.Ns
abbrev Blind := Rfc9497.OPRF.Blind OPRF (contextString OPRF)
abbrev Finalize := Rfc9497.OPRF.Finalize OPRF
abbrev BlindEvaluate := Rfc9497.OPRF.BlindEvaluate OPRF
abbrev DeriveKeyPair (seed : Vector Byte Nok) := Rfc9497.deriveKeyPair OPRF (contextString OPRF) seed
abbrev SerializeElement := OPRF.SerializeElement
abbrev DeserializeElement := OPRF.DeserializeElement

/-! ## 3 Protocol overview -/

/-- 3.1: the credential identifier and the `oprf_seed` of each registration and login. A client has one seed. -/
def PermittedSeeds (uses : List (Bytes × Vector Byte Nh)) : Prop := uses.Pairwise fun x y => x.1 = y.1 → x.2 = y.2

/-! ## 4 Client credential storage and key recovery -/

/-- 4. -/
abbrev Identity := Opaque 1 (2 ^ 16 - 1)

structure CleartextCredentials where
  server_public_key : Vector Byte Npk
  (server_identity client_identity : Identity)

def CleartextCredentials.encode (x : CleartextCredentials) : Bytes :=
  x.server_public_key ++ x.server_identity.encode ++ x.client_identity.encode

def CreateCleartextCredentials (server_public_key client_public_key : Vector Byte Npk)
    (server_identity client_identity : Option Identity) : CleartextCredentials :=
  have := Configuration.sizes.1
  let server_identity := match server_identity with
    | none => ⟨server_public_key, by bound⟩
    | some server_identity => server_identity
  let client_identity := match client_identity with
    | none => ⟨client_public_key, by bound⟩
    | some client_identity => client_identity
  { server_public_key, server_identity, client_identity }

/-- 4.1.1. -/
structure Envelope where
  envelope_nonce : Vector Byte Nn
  auth_tag : Vector Byte Nm

def Envelope.encode (x : Envelope) : Vector Byte (Nn + Nm) := x.envelope_nonce ++ x.auth_tag
def Envelope.read : Reader Envelope := do return ⟨← fixed _, ← fixed _⟩

/-- 4.1.2. -/
def Store (randomized_password : Vector Byte Nx) (server_public_key : Vector Byte Npk)
    (server_identity client_identity : Option Identity) (envelope_nonce : RBG Nn) :
    Option (Envelope × Vector Byte Npk × Vector Byte Nh × Vector Byte Nh) := do
  let envelope_nonce ← envelope_nonce
  let masking_key ← Expand randomized_password (ascii "MaskingKey") Nh
  let auth_key ← Expand randomized_password (envelope_nonce ++ ascii "AuthKey") Nh
  let export_key ← Expand randomized_password (envelope_nonce ++ ascii "ExportKey") Nh
  let seed ← Expand randomized_password (envelope_nonce ++ ascii "PrivateKey") Nseed
  let (_, client_public_key) ← DeriveDiffieHellmanKeyPair seed
  let cleartext_credentials :=
    CreateCleartextCredentials server_public_key client_public_key server_identity client_identity
  let auth_tag ← MAC auth_key (
    envelope_nonce.toList ++
    server_public_key ++
    (← I2OSP cleartext_credentials.server_identity.val.length 2) ++
    cleartext_credentials.server_identity.val ++
    (← I2OSP cleartext_credentials.client_identity.val.length 2) ++
    cleartext_credentials.client_identity.val)
  let envelope := { envelope_nonce, auth_tag }
  return (envelope, client_public_key, masking_key, export_key)

/-- 4.1.2: `Store` from the draw `i` on, run again while `DeriveDiffieHellmanKeyPair` fails. -/
def Store.toCompletion (randomized_password : Vector Byte Nx) (server_public_key : Vector Byte Npk)
    (server_identity client_identity : Option Identity) (envelope_nonce : Nat → RBG Nn) (i : Nat := 0) :
    IfEnds (Option (Envelope × Vector Byte Npk × Vector Byte Nh × Vector Byte Nh)) :=
  let seed := do Expand randomized_password ((← envelope_nonce i) ++ ascii "PrivateKey") Nseed
  match seed.map DeriveDiffieHellmanKeyPair with
  | some none =>
    toCompletion randomized_password server_public_key server_identity client_identity envelope_nonce (i + 1)
  | _ => some (Store randomized_password server_public_key server_identity client_identity (envelope_nonce i))
partial_fixpoint

/-- 4.1.3. -/
def Recover (randomized_password : Vector Byte Nx) (server_public_key : Vector Byte Npk) (envelope : Envelope)
    (server_identity client_identity : Option Identity) :
    Option (PrivateKey × CleartextCredentials × Vector Byte Nh) := do
  let auth_key ← Expand randomized_password (envelope.envelope_nonce ++ ascii "AuthKey") Nh
  let export_key ← Expand randomized_password (envelope.envelope_nonce ++ ascii "ExportKey") Nh
  let seed ← Expand randomized_password (envelope.envelope_nonce ++ ascii "PrivateKey") Nseed
  let (client_private_key, client_public_key) ← DeriveDiffieHellmanKeyPair seed
  let cleartext_credentials :=
    CreateCleartextCredentials server_public_key client_public_key server_identity client_identity
  let expected_tag ← MAC auth_key (envelope.envelope_nonce ++ cleartext_credentials.encode)
  -- EnvelopeRecoveryError
  if envelope.auth_tag ≠ expected_tag then failure
  return (client_private_key, cleartext_credentials, export_key)

/-! ## 5 Registration -/

/-- 5.1. -/
structure RegistrationRequest where
  blinded_message : Vector Byte Noe

def RegistrationRequest.encode (x : RegistrationRequest) : Vector Byte Noe := x.blinded_message
def RegistrationRequest.read : Reader RegistrationRequest := do return ⟨← fixed _⟩

structure RegistrationResponse where
  evaluated_message : Vector Byte Noe
  server_public_key : Vector Byte Npk

def RegistrationResponse.encode (x : RegistrationResponse) : Vector Byte (Noe + Npk) :=
  x.evaluated_message ++ x.server_public_key
def RegistrationResponse.read : Reader RegistrationResponse := do return ⟨← fixed _, ← fixed _⟩

structure RegistrationRecord where
  client_public_key : Vector Byte Npk
  masking_key : Vector Byte Nh
  envelope : Envelope

def RegistrationRecord.encode (x : RegistrationRecord) : Vector Byte (Npk + Nh + (Nn + Nm)) :=
  x.client_public_key ++ x.masking_key ++ x.envelope.encode
def RegistrationRecord.read : Reader RegistrationRecord := do return ⟨← fixed _, ← fixed _, ← Envelope.read⟩

/-- 5.2.1. -/
def CreateRegistrationRequest (password : PrivateInput) (blind : OPRF.RandomScalar) :
    Option (RegistrationRequest × OPRF.RandomScalar) := do
  let (blind, blinded_element) ← Blind password blind
  let blinded_message ← SerializeElement blinded_element
  let request := { blinded_message }
  return (request, blind)

/-- 5.2.2. -/
def CreateRegistrationResponse (request : RegistrationRequest) (server_public_key : Vector Byte Npk)
    (credential_identifier : Bytes) (oprf_seed : Vector Byte Nh) : Option RegistrationResponse := do
  let seed ← Expand oprf_seed (credential_identifier ++ ascii "OprfKey") Nok
  let (oprf_key, _) ← DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")
  let blinded_element ← DeserializeElement request.blinded_message
  let evaluated_element := BlindEvaluate oprf_key blinded_element
  let evaluated_message ← SerializeElement evaluated_element
  return { evaluated_message, server_public_key }

/-- 5.2.3, with the validation of section 5. -/
def FinalizeRegistrationRequest (password : PrivateInput) (blind : OPRF.RandomScalar) (response : RegistrationResponse)
    (server_identity client_identity : Option Identity) (envelope_nonce : RBG Nn) :
    Option (RegistrationRecord × Vector Byte Nh) := do
  guard (valid response.server_public_key)
  let evaluated_element ← DeserializeElement response.evaluated_message
  let oprf_output : Bytes ← Finalize password blind evaluated_element
  let stretched_oprf_output ← Stretch oprf_output
  let randomized_password ← Extract [] (oprf_output ++ stretched_oprf_output)
  let (envelope, client_public_key, masking_key, export_key) ←
    Store randomized_password response.server_public_key server_identity client_identity envelope_nonce
  let record := { client_public_key, masking_key, envelope }
  return (record, export_key)

/-- 5: the record that the server stores. -/
def acceptRecord (record : RegistrationRecord) : Option RegistrationRecord := do
  guard (valid record.client_public_key)
  return record

/-- 5, 8: the values of `oprf_seed` for all clients, which are the same. -/
def RecommendedSeeds (oprf_seeds : List (Vector Byte Nh)) : Prop := oprf_seeds.Pairwise (· = ·)

/-! ## 6 Online authenticated key exchange -/

/-- 6.3.1. -/
structure CredentialRequest where
  blinded_message : Vector Byte Noe

def CredentialRequest.encode (x : CredentialRequest) : Vector Byte Noe := x.blinded_message
def CredentialRequest.read : Reader CredentialRequest := do return ⟨← fixed _⟩

structure CredentialResponse where
  evaluated_message : Vector Byte Noe
  masking_nonce : Vector Byte Nn
  masked_response : Vector Byte (Npk + Nn + Nm)

def CredentialResponse.encode (x : CredentialResponse) : Vector Byte (Noe + Nn + (Npk + Nn + Nm)) :=
  x.evaluated_message ++ x.masking_nonce ++ x.masked_response
def CredentialResponse.read : Reader CredentialResponse := do return ⟨← fixed _, ← fixed _, ← fixed _⟩

/-- 6.1. -/
structure AuthRequest where
  client_nonce : Vector Byte Nn
  client_public_keyshare : Vector Byte Npk

def AuthRequest.encode (x : AuthRequest) : Vector Byte (Nn + Npk) := x.client_nonce ++ x.client_public_keyshare
def AuthRequest.read : Reader AuthRequest := do return ⟨← fixed _, ← fixed _⟩

structure KE1 where
  credential_request : CredentialRequest
  auth_request : AuthRequest

def KE1.encode (x : KE1) : Vector Byte (Noe + (Nn + Npk)) := x.credential_request.encode ++ x.auth_request.encode
def KE1.read : Reader KE1 := do return ⟨← CredentialRequest.read, ← AuthRequest.read⟩

structure AuthResponse where
  server_nonce : Vector Byte Nn
  server_public_keyshare : Vector Byte Npk
  server_mac : Vector Byte Nm

def AuthResponse.encode (x : AuthResponse) : Vector Byte (Nn + Npk + Nm) :=
  x.server_nonce ++ x.server_public_keyshare ++ x.server_mac
def AuthResponse.read : Reader AuthResponse := do return ⟨← fixed _, ← fixed _, ← fixed _⟩

structure KE2 where
  credential_response : CredentialResponse
  auth_response : AuthResponse

def KE2.encode (x : KE2) : Vector Byte (Noe + Nn + (Npk + Nn + Nm) + (Nn + Npk + Nm)) :=
  x.credential_response.encode ++ x.auth_response.encode
def KE2.read : Reader KE2 := do return ⟨← CredentialResponse.read, ← AuthResponse.read⟩

structure KE3 where
  client_mac : Vector Byte Nm

def KE3.encode (x : KE3) : Vector Byte Nm := x.client_mac
def KE3.read : Reader KE3 := do return ⟨← fixed _⟩

/-- 6.1: the values of `client_nonce`, or of `server_nonce`, in the runs of one party. -/
def PermittedNonces (nonces : List (Vector Byte Nn)) : Prop := nonces.Nodup

/-- 6.3.2.1. -/
def CreateCredentialRequest (password : PrivateInput) (blind : OPRF.RandomScalar) :
    Option (CredentialRequest × OPRF.RandomScalar) := do
  let (blind, blinded_element) ← Blind password blind
  let blinded_message ← SerializeElement blinded_element
  let request := { blinded_message }
  return (request, blind)

/-- 6.3.2.2. -/
def CreateCredentialResponse (request : CredentialRequest) (server_public_key : Vector Byte Npk)
    (record : RegistrationRecord) (credential_identifier : Bytes) (oprf_seed : Vector Byte Nh)
    (masking_nonce : RBG Nn) : Option CredentialResponse := do
  let seed ← Expand oprf_seed (credential_identifier ++ ascii "OprfKey") Nok
  let (oprf_key, _) ← DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")
  let blinded_element ← DeserializeElement request.blinded_message
  let evaluated_element := BlindEvaluate oprf_key blinded_element
  let evaluated_message ← SerializeElement evaluated_element
  let masking_nonce ← masking_nonce
  let credential_response_pad ←
    Expand record.masking_key (masking_nonce ++ ascii "CredentialResponsePad") (Npk + Nn + Nm)
  let masked_response := credential_response_pad ^^^ (server_public_key ++ record.envelope.encode).cast (by omega)
  return { evaluated_message, masking_nonce, masked_response }

/-- 6.3.2.2: the fake client record, for a randomly generated public key. -/
def fakeRecord (client_public_key : Vector Byte Npk) (masking_key : RBG Nh) : Option RegistrationRecord := do
  return { client_public_key, masking_key := ← masking_key, envelope := ⟨zeroes Nn, zeroes Nm⟩ }

/-- 6.3.2.2, 8: the argument `record` of a server that prevents client enumeration, given nil if no record exists. -/
def recordOrFake (record : Option RegistrationRecord) (fake : RegistrationRecord) : RegistrationRecord :=
  match record with
  | some record => record
  | none => fake

/-- 6.3.2.2: the fake records that serve the requests, which are one record. -/
def RecommendedFakeRecords (fakes : List RegistrationRecord) : Prop := fakes.Pairwise (·.encode = ·.encode)

/-- 6.3.2.3. -/
def RecoverCredentials (password : PrivateInput) (blind : OPRF.RandomScalar) (response : CredentialResponse)
    (server_identity client_identity : Option Identity) :
    Option (PrivateKey × CleartextCredentials × Vector Byte Nh) := do
  let evaluated_element ← DeserializeElement response.evaluated_message
  let oprf_output : Bytes ← Finalize password blind evaluated_element
  let stretched_oprf_output ← Stretch oprf_output
  let randomized_password ← Extract [] (oprf_output ++ stretched_oprf_output)
  let masking_key ← Expand randomized_password (ascii "MaskingKey") Nh
  let credential_response_pad ←
    Expand masking_key (response.masking_nonce ++ ascii "CredentialResponsePad") (Npk + Nn + Nm)
  let unmasked := credential_response_pad ^^^ response.masked_response
  let server_public_key := first Npk unmasked.toList
  let envelope := ⟨first Nn (unmasked.toList.drop Npk), first Nm (unmasked.toList.drop (Npk + Nn))⟩
  Recover randomized_password server_public_key envelope server_identity client_identity

/-- 6.4. -/
structure ClientAkeState where
  client_secret : PrivateKey
  ke1 : KE1

structure ServerAkeState where
  expected_client_mac : Vector Byte Nm
  session_key : Vector Byte Nx

end

/-- 6.4.1.1 and 6.4.1.2: the functions on the group of an OPRF ciphersuite, whose `DeserializeElement` decodes
and validates. -/
abbrev primeOrderGroup (G : Ciphersuite) : Group where
  Npk := G.Ne
  Nsk := G.Ns
  Ndh := G.Ne
  PrivateKey := G.Scalar
  DeriveDiffieHellmanKeyPair seed := do
    let (k, B) ← Rfc9497.DeriveKeyPair G (contextString G) seed (info "OPAQUE-DeriveDiffieHellmanKeyPair")
    return (k, ← G.SerializeElement B)
  DiffieHellman k B := do
    let shared := k * (← G.DeserializeElement B)
    if shared == G.Identity then failure
    G.SerializeElement shared
  valid B := (G.DeserializeElement B).isSome

/-- 6.4.1.1. -/
abbrev ristretto255 : Group := primeOrderGroup Rfc9497.ristretto255.suite

/-- 6.4.1.2. -/
abbrev P256 : Group := primeOrderGroup Rfc9497.P256.suite

/-- 6.4.1.3. -/
abbrev Curve25519 : Group where
  Npk := 32
  Nsk := 32
  Ndh := 32
  PrivateKey := Vector Byte 32
  DeriveDiffieHellmanKeyPair seed := do
    let k := bytesLE (.ofNat (8 * 32) (Rfc7748.decodeScalar25519 seed))
    return (k, ← Rfc7748.sharedSecret25519 k Rfc7748.base25519)
  DiffieHellman := Rfc7748.sharedSecret25519
  valid _ := true

/-- 6.4.2.1. -/
structure CustomLabel where
  length : uint16
  label : Opaque 8 255
  context : Opaque 0 255

def CustomLabel.encode (x : CustomLabel) : Bytes := bytesBE (n := 2) x.length ++ x.label.encode ++ x.context.encode

/-- 6.4.2.1: a `Label` for which `"OPAQUE-" + Label` is a `label<8..255>`, a label given as a string, and `""`. -/
abbrev Label := Opaque 1 248
def label (s : String) (h : 1 ≤ (ascii s).length ∧ (ascii s).length ≤ 248 := by decide) : Label := ⟨ascii s, h⟩
def empty : Opaque 0 255 := ⟨[], by decide⟩

section
variable [Configuration]

/-- 6.4.2.1. -/
def Expand_Label (Secret : Bytes) (Label : Label) (Context : Opaque 0 255) (Length : Nat)
    (h : Length < 2 ^ 16 := by bound) : Option (Vector Byte Length) :=
  have : (ascii "OPAQUE-").length = 7 := by decide
  let CustomLabel : CustomLabel :=
    { length := .ofNatLT Length h, label := ⟨ascii "OPAQUE-" ++ Label.val, by have := Label.2; bound⟩, context := Context }
  Expand Secret CustomLabel.encode Length

def Derive_Secret (Secret : Bytes) (Label : Label) (Transcript_Hash : Opaque 0 255) : Option (Vector Byte Nx) :=
  Expand_Label Secret Label Transcript_Hash Nx Configuration.sizes.2.1

def Preamble (client_identity : Identity) (ke1 : KE1) (server_identity : Identity)
    (credential_response : CredentialResponse) (server_nonce : Vector Byte Nn)
    (server_public_keyshare : Vector Byte Npk) : Option Bytes := do
  return ascii "OPAQUEv1-" ++
    (← I2OSP context.length 2) ++ context ++
    (← I2OSP client_identity.val.length 2) ++ client_identity.val ++
    ke1.encode ++
    (← I2OSP server_identity.val.length 2) ++ server_identity.val ++
    credential_response.encode ++
    server_nonce ++
    server_public_keyshare

/-- 6.4.2.2. -/
def DeriveKeys (ikm preamble : Bytes) : Option (Vector Byte Nx × Vector Byte Nx × Vector Byte Nx) := do
  have := Configuration.sizes.2.2
  let prk ← Extract [] ikm
  let handshake_secret ← Derive_Secret prk (label "HandshakeSecret") ⟨(← Hash preamble), by bound⟩
  let session_key ← Derive_Secret prk (label "SessionKey") ⟨(← Hash preamble), by bound⟩
  let Km2 ← Derive_Secret handshake_secret (label "ServerMAC") empty
  let Km3 ← Derive_Secret handshake_secret (label "ClientMAC") empty
  return (Km2, Km3, session_key)

/-- 6.4.3. -/
def AuthClientStart (credential_request : CredentialRequest) (client_nonce : RBG Nn)
    (client_keyshare_seed : RBG Nseed) : Option (KE1 × ClientAkeState) := do
  let client_nonce ← client_nonce
  let client_keyshare_seed ← client_keyshare_seed
  let (client_secret, client_public_keyshare) ← DeriveDiffieHellmanKeyPair client_keyshare_seed
  let auth_request := { client_nonce, client_public_keyshare }
  let ke1 := { credential_request, auth_request }
  return (ke1, { client_secret, ke1 })

def AuthClientFinalize (state : ClientAkeState) (cleartext_credentials : CleartextCredentials)
    (client_private_key : PrivateKey) (ke2 : KE2) : Option (KE3 × Vector Byte Nx) := do
  let dh1 ← DiffieHellman state.client_secret ke2.auth_response.server_public_keyshare
  let dh2 ← DiffieHellman state.client_secret cleartext_credentials.server_public_key
  let dh3 ← DiffieHellman client_private_key ke2.auth_response.server_public_keyshare
  let ikm := dh1 ++ dh2 ++ dh3
  let preamble ← Preamble cleartext_credentials.client_identity state.ke1 cleartext_credentials.server_identity
    ke2.credential_response ke2.auth_response.server_nonce ke2.auth_response.server_public_keyshare
  let (Km2, Km3, session_key) ← DeriveKeys ikm preamble
  let expected_server_mac ← MAC Km2 (← Hash preamble)
  -- ServerAuthenticationError
  if ke2.auth_response.server_mac ≠ expected_server_mac then failure
  let client_mac ← MAC Km3 (← Hash (preamble ++ expected_server_mac))
  let ke3 := { client_mac }
  return (ke3, session_key)

/-- 6.4.4. -/
def AuthServerRespond (cleartext_credentials : CleartextCredentials) (server_private_key : PrivateKey)
    (client_public_key : Vector Byte Npk) (ke1 : KE1) (credential_response : CredentialResponse)
    (server_nonce : RBG Nn) (server_keyshare_seed : RBG Nseed) : Option (AuthResponse × ServerAkeState) := do
  let server_nonce ← server_nonce
  let server_keyshare_seed ← server_keyshare_seed
  let (server_private_keyshare, server_public_keyshare) ← DeriveDiffieHellmanKeyPair server_keyshare_seed
  let preamble ← Preamble cleartext_credentials.client_identity ke1 cleartext_credentials.server_identity
    credential_response server_nonce server_public_keyshare
  let dh1 ← DiffieHellman server_private_keyshare ke1.auth_request.client_public_keyshare
  let dh2 ← DiffieHellman server_private_key ke1.auth_request.client_public_keyshare
  let dh3 ← DiffieHellman server_private_keyshare client_public_key
  let ikm := dh1 ++ dh2 ++ dh3
  let (Km2, Km3, session_key) ← DeriveKeys ikm preamble
  let server_mac ← MAC Km2 (← Hash preamble)
  let expected_client_mac ← MAC Km3 (← Hash (preamble ++ server_mac))
  let auth_response := { server_nonce, server_public_keyshare, server_mac }
  return (auth_response, { expected_client_mac, session_key })

def AuthServerFinalize (state : ServerAkeState) (ke3 : KE3) : Option (Vector Byte Nx) := do
  -- ClientAuthenticationError
  if ke3.client_mac ≠ state.expected_client_mac then failure
  return state.session_key

/-- 6. -/
structure ClientState where
  password : PrivateInput
  blind : OPRF.RandomScalar
  client_ake_state : ClientAkeState

structure ServerState where
  server_ake_state : ServerAkeState

/-- 6.2.1. -/
def GenerateKE1 (password : PrivateInput) (blind : OPRF.RandomScalar) (client_nonce : RBG Nn)
    (client_keyshare_seed : RBG Nseed) : Option (KE1 × ClientState) := do
  let (request, blind) ← CreateCredentialRequest password blind
  let (ke1, client_ake_state) ← AuthClientStart request client_nonce client_keyshare_seed
  return (ke1, { password, blind, client_ake_state })

/-- 6.2.2. -/
def GenerateKE2 (server_identity : Option Identity) (server_private_key : PrivateKey)
    (server_public_key : Vector Byte Npk) (record : RegistrationRecord) (credential_identifier : Bytes)
    (oprf_seed : Vector Byte Nh) (ke1 : KE1) (client_identity : Option Identity)
    (masking_nonce server_nonce : RBG Nn) (server_keyshare_seed : RBG Nseed) : Option (KE2 × ServerState) := do
  let credential_response ← CreateCredentialResponse ke1.credential_request server_public_key record
    credential_identifier oprf_seed masking_nonce
  let cleartext_credentials :=
    CreateCleartextCredentials server_public_key record.client_public_key server_identity client_identity
  let (auth_response, server_ake_state) ← AuthServerRespond cleartext_credentials server_private_key
    record.client_public_key ke1 credential_response server_nonce server_keyshare_seed
  let ke2 := { credential_response, auth_response }
  return (ke2, { server_ake_state })

/-- 6.2.3. -/
def GenerateKE3 (state : ClientState) (client_identity server_identity : Option Identity) (ke2 : KE2) :
    Option (KE3 × Vector Byte Nx × Vector Byte Nh) := do
  let (client_private_key, cleartext_credentials, export_key) ←
    RecoverCredentials state.password state.blind ke2.credential_response server_identity client_identity
  let (ke3, session_key) ← AuthClientFinalize state.client_ake_state cleartext_credentials client_private_key ke2
  return (ke3, session_key, export_key)

/-- 6.2.4. -/
def ServerFinish (state : ServerState) (ke3 : KE3) : Option (Vector Byte Nx) :=
  AuthServerFinalize state.server_ake_state ke3

end

/-! ## 7 Configurations -/

section
open Fips180

/-- 7. -/
abbrev HKDF (H : Standards.Hash) : KeyDerivation where
  Nx := H.L
  Extract salt ikm := if h : _ then some (Rfc5869.HKDF_Extract H salt ikm h) else none
  Expand prk info L := if h : _ ∧ _ then some (Rfc5869.HKDF_Expand H prk info L h.1 h.2) else none

abbrev HMAC (H : Standards.Hash) : MessageAuthentication where
  Nm := H.L
  MAC key msg := if h : _ then some (Rfc2104.HMAC H key msg h) else none

abbrev hashFunction (H : Standards.Hash) : HashFunction where
  Nh := H.L
  Hash := Sec1.hash H

abbrev Argon2id.inputs (Nh : Nat) (msg : Bytes) (h : (4 ≤ Nh ∧ Nh < 2 ^ 32) ∧ msg.length < 2 ^ 32 := by bound) :
    Rfc9106.Inputs :=
  { P := msg, S := zeroes 16, p := 4, T := Nh, m := 2 ^ 21, t := 1, v := 0x13, K := [], X := [], y := 2 }

abbrev Argon2id (Nh : Nat) : KeyStretching where
  Stretch msg := if h : _ then some (Rfc9106.Argon2 (Argon2id.inputs Nh msg h)) else none

abbrev scrypt : KeyStretching where
  Stretch msg :=
    if h : _ then some (Rfc7914.scrypt msg (S := zeroes 16) (N := 32768) (r := 8) (p := 1) (dkLen := 32)
      (by decide +kernel) h) else none

/-- 7: the output length for a security level of 128 bits. -/
def RecommendedNh [HashFunction] : Prop := 32 ≤ Nh

/-- 7: the recommended configurations. -/
abbrev ristretto255_SHA512_Argon2id (context : Bytes) : Configuration :=
  { OPRF := Rfc9497.ristretto255.suite, KDF := HKDF SHA512.bytes, MAC := HMAC SHA512.bytes,
    Hash := hashFunction SHA512.bytes, KSF := Argon2id SHA512.bytes.L, Group := ristretto255, context }

abbrev P256_SHA256_Argon2id (context : Bytes) : Configuration :=
  { OPRF := Rfc9497.P256.suite, KDF := HKDF SHA256.bytes, MAC := HMAC SHA256.bytes,
    Hash := hashFunction SHA256.bytes, KSF := Argon2id SHA256.bytes.L, Group := P256, context }

abbrev P256_SHA256_scrypt (context : Bytes) : Configuration :=
  { OPRF := Rfc9497.P256.suite, KDF := HKDF SHA256.bytes, MAC := HMAC SHA256.bytes,
    Hash := hashFunction SHA256.bytes, KSF := scrypt, Group := P256, context }

end

/-- 7: the first consideration for future configurations that use HKDF. -/
def SizesFit [Configuration] : Prop := Npk ≤ 255 * Nx ∧ Nsk ≤ 255 * Nx

/-- 7: the second consideration, for HMAC with `H`. -/
def RecommendedKeyLength [HashFunction] (H : Standards.Hash) : Prop := H.L ≤ Nh

/-! ## 8 Application considerations -/

/-- 8: the credential identifiers of all clients. -/
def PermittedIdentifiers (credential_identifiers : List Bytes) : Prop := credential_identifiers.Nodup

/-- 8: the identities of an application that has no other notion of identity. -/
def RecommendedIdentities (server_identity client_identity : Option Identity) : Prop :=
  server_identity = none ∧ client_identity = none

/-! ## 9 Implementation considerations -/

/-- 9.2: whether the server counts a login as successful, where `ke3` is nil if none was received. -/
def authenticated [Configuration] (state : ServerState) (ke3 : Option KE3) : Bool :=
  (ke3.bind (ServerFinish state)).isSome

/-! ## 10 Security considerations -/

section
variable [Configuration]

/-- 10.13: the value of `randomized_password` in 5.2.3, which the client backs up. -/
def randomize (password : PrivateInput) (blind : OPRF.RandomScalar) (evaluated_message : Vector Byte Noe) :
    Option (Vector Byte Nx) := do
  let evaluated_element ← DeserializeElement evaluated_message
  let oprf_output : Bytes ← Finalize password blind evaluated_element
  let stretched_oprf_output ← Stretch oprf_output
  Extract [] (oprf_output ++ stretched_oprf_output)

/-- 10.13: `RecoverCredentials` and `GenerateKE3` with `randomized_password` from the backup. -/
def RecoverCredentials.fromBackup (randomized_password : Vector Byte Nx) (response : CredentialResponse)
    (server_identity client_identity : Option Identity) :
    Option (PrivateKey × CleartextCredentials × Vector Byte Nh) := do
  let masking_key ← Expand randomized_password (ascii "MaskingKey") Nh
  let credential_response_pad ←
    Expand masking_key (response.masking_nonce ++ ascii "CredentialResponsePad") (Npk + Nn + Nm)
  let unmasked := credential_response_pad ^^^ response.masked_response
  let server_public_key := first Npk unmasked.toList
  let envelope := ⟨first Nn (unmasked.toList.drop Npk), first Nm (unmasked.toList.drop (Npk + Nn))⟩
  Recover randomized_password server_public_key envelope server_identity client_identity

def GenerateKE3.fromBackup (state : ClientState) (randomized_password : Vector Byte Nx)
    (client_identity server_identity : Option Identity) (ke2 : KE2) :
    Option (KE3 × Vector Byte Nx × Vector Byte Nh) := do
  let (client_private_key, cleartext_credentials, export_key) ←
    RecoverCredentials.fromBackup randomized_password ke2.credential_response server_identity client_identity
  let (ke3, session_key) ← AuthClientFinalize state.client_ake_state cleartext_credentials client_private_key ke2
  return (ke3, session_key, export_key)

end

/-! ## B Alternate AKE instantiations -/

namespace HMQV

/-- B.1. -/
def preamble [Configuration] (client_identity : Identity) (KE1 : KE1) (server_identity : Identity) (KE2 : KE2) :
    Option Bytes := do
  return ascii "HMQV" ++
    (← I2OSP client_identity.val.length 2) ++ client_identity.val ++
    KE1.encode ++
    (← I2OSP server_identity.val.length 2) ++ server_identity.val ++
    KE2.credential_response.encode ++
    KE2.auth_response.server_nonce ++
    KE2.auth_response.server_public_keyshare

variable (G : Rfc9497.Group)

/-- B.1: the group is written additively, and `p` is `G.Order`. -/
abbrev L : Nat := G.Order.log2 + 1

def clientIKM (u s eskU skU : G.Scalar) (epkS pkS : G.Element) : G.Element :=
  let u' := eskU + u * skU
  u' * (epkS + s * pkS)

def serverIKM (u s eskS skS : G.Scalar) (epkU pkU : G.Element) : G.Element :=
  let s' := eskS + s * skS
  s' * (epkU + u * pkU)

/-- B.1, 10.7: the validation of the two public keys of the other party, as they are received, and of the secret. -/
def RecommendedKeys (epk pk : Vector Byte G.Ne) : Prop :=
  (G.DeserializeElement epk).isSome ∧ (G.DeserializeElement pk).isSome

def PermittedIKM (IKM : G.Element) : Prop := IKM != G.Identity

variable [HashFunction]

def u (epkU info : Bytes) (_h : L G ≤ 8 * Nh := by bound) : Option G.Scalar := do
  let hashInput :=
    (← I2OSP epkU.length 2).toList ++ epkU ++
    (← I2OSP info.length 2) ++ info ++
    (← I2OSP (ascii "client").length 2) ++ ascii "client"
  return .ofNat G.Order (OS2IP (← Hash hashInput) mod L G)

def s (epkS info : Bytes) (_h : L G ≤ 8 * Nh := by bound) : Option G.Scalar := do
  let hashInput :=
    (← I2OSP epkS.length 2).toList ++ epkS ++
    (← I2OSP info.length 2) ++ info ++
    (← I2OSP (ascii "server").length 2) ++ ascii "server"
  return .ofNat G.Order (OS2IP (← Hash hashInput) mod L G)

end HMQV

/-! ## C Test vectors -/

/-- C: the KSF that is denoted Identity. -/
abbrev identity : KeyStretching where
  Stretch msg := some msg

end Standards.Rfc9807
