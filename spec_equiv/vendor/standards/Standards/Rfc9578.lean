import Standards.Pkix
import Standards.Rfc4648
import Standards.Rfc9474
import Standards.Rfc9497
import Standards.Rfc9846

/-!
# RFC 9578, Privacy Pass Issuance Protocols (June 2024)

The messages and the computations, without HTTP and JSON. `concat` is `++`, and `random(n)` is an argument of type
`RBG n`. An abort of the Client and the error 422 of the Issuer are `none`. A structure in TLS notation has `encode` and
`read`, and the token type, which is a constant in it, is a parameter. The token types (8.2) and the structures of
RFC 9577 stand before the sections that use them.
-/
namespace Standards.Rfc9578
open Fips180 (SHA256.bytes)
open Rfc8032 (ascii)
open Rfc9846 (uint8 uint16 Opaque Reader fixed number)

/-- 5.1. -/
def SHA256 (x : Bytes) : Option (Vector Byte 32) := Sec1.hash SHA256.bytes x

/-! ## 8.2 Token types -/

/-- 8.2: the fields of an entry that enter computations. -/
structure TokenType where
  Value : uint16
  (Nk Nid : Nat)

/-- 8.2.1. -/
abbrev VOPRF.tokenType : TokenType := { Value := 0x0001, Nk := 48, Nid := 32 }

/-- 8.2.2. -/
abbrev BlindRSA.tokenType : TokenType := { Value := 0x0002, Nk := 256, Nid := 32 }

/-- 8.2: an entry with the fields that describe the type. -/
structure Entry extends TokenType where
  Name : String
  (PubliclyVerifiable PublicMetadata PrivateMetadata : Bool)

/-- 8.2.1, 8.2.2. -/
def registry : List Entry := [
  ⟨VOPRF.tokenType, "VOPRF(P-384, SHA-384)", false, false, false⟩,
  ⟨BlindRSA.tokenType, "Blind RSA (2048-bit)", true, false, false⟩]

variable (T : TokenType)

/-- 5.1, 5.3, 6.1, 6.3: the field `token_type`, which has a fixed value. -/
def token_type : Vector Byte 2 := bytesBE T.Value

def token_type.read : Reader Unit := do guard ((← number 2) = T.Value)

/-! ## The structures of RFC 9577 -/

/-- 8.2.1, 8.2.2: RFC 9577, 2.1.1. -/
structure TokenChallenge (T : TokenType) where
  issuer_name : Opaque 1 (2 ^ 16 - 1)
  redemption_context : Opaque 0 32
  origin_info : Opaque 0 (2 ^ 16 - 1)
  valid : redemption_context.val.length = 0 ∨ redemption_context.val.length = 32

def TokenChallenge.encode {T : TokenType} (x : TokenChallenge T) : Bytes :=
  token_type T ++ x.issuer_name.encode ++ x.redemption_context.encode ++ x.origin_info.encode

def TokenChallenge.read : Reader (TokenChallenge T) := do
  token_type.read T
  let (issuer_name, redemption_context, origin_info) := (← Opaque.read _ _, ← Opaque.read _ _, ← Opaque.read _ _)
  if h : _ then return ⟨issuer_name, redemption_context, origin_info, h⟩ else failure

/-- 8.2.1, 8.2.2: RFC 9577, 2.1.3 compares names without regard to case. -/
def lowercase (name : Bytes) : Bytes := name.map fun c => if 0x41 ≤ c ∧ c ≤ 0x5a then c + 0x20 else c

/-- 8.2.1, 8.2.2: RFC 9577, 2.1.1 and 2.1.1.1, for the Origin with the name `origin`. The names are in ASCII and have no
userinfo, and a list of them has no whitespace and includes `origin`. -/
def TokenChallenge.PermittedNames {T : TokenType} (x : TokenChallenge T) (origin : Bytes) : Prop :=
  (∀ c ∈ x.issuer_name.val ++ x.origin_info.val, c < 0x80 ∧ c ∉ ascii "@") ∧
  (∀ c ∈ x.origin_info.val, c ∉ ascii " \t\r\n") ∧
  (x.origin_info.val ≠ [] → lowercase origin ∈ (lowercase x.origin_info.val).splitOn 0x2c)

/-- 8.2.1, 8.2.2: RFC 9577, 2.2.3. Its encoding is `token_input` and `token_authenticator_input`. -/
structure AuthenticatorInput (T : TokenType) where
  (nonce challenge_digest : Vector Byte 32)
  token_key_id : Vector Byte T.Nid

def AuthenticatorInput.encode {T : TokenType} (x : AuthenticatorInput T) : Vector Byte (2 + 32 + 32 + T.Nid) :=
  token_type T ++ x.nonce ++ x.challenge_digest ++ x.token_key_id

/-- 8.2.1, 8.2.2: RFC 9577, 2.2.1. -/
structure Token (T : TokenType) extends AuthenticatorInput T where
  authenticator : Vector Byte T.Nk

def Token.encode {T : TokenType} (x : Token T) : Vector Byte (2 + 32 + 32 + T.Nid + T.Nk) :=
  x.toAuthenticatorInput.encode ++ x.authenticator

def Token.read : Reader (Token T) := do
  token_type.read T
  return ⟨⟨← fixed 32, ← fixed 32, ← fixed T.Nid⟩, ← fixed T.Nk⟩

/-! ## 4 Configuration -/

/-- Table 2, with the optional field. -/
structure TokenKey where
  token_type : uint16
  token_key : Bytes
  not_before : Option Nat

def TokenKey.base64url (x : TokenKey) : String := Rfc4648.base64url.encode x.token_key

/-- 4: a Client does not use a key before its time. -/
def TokenKey.RecommendedUse (x : TokenKey) (now : Nat) : Prop := ∀ t ∈ x.not_before, t ≤ now

/-- 4: the key that a Client uses at the time `now`. -/
def preferredKey (token_keys : List TokenKey) (now : Nat) : Option TokenKey :=
  token_keys.find? fun key => key.token_type = T.Value ∧ ∀ t ∈ key.not_before, t ≤ now

/-- 4, Table 3: the location of the directory. -/
def directoryLocation : String := "/.well-known/private-token-issuer-directory"

/-! ## What sections 5 and 6 share -/

/-- 5.1, 6.1: the two structures differ in the token type and the length `N` of the blinded message. -/
structure TokenRequest (T : TokenType) (N : Nat) where
  truncated_token_key_id : uint8
  blinded_msg : Vector Byte N

def TokenRequest.encode {T : TokenType} {N : Nat} (x : TokenRequest T N) : Vector Byte (2 + 1 + N) :=
  token_type T ++ #v[x.truncated_token_key_id] ++ x.blinded_msg

def TokenRequest.read (N : Nat) : Reader (TokenRequest T N) := do
  token_type.read T
  return ⟨← number 1, ← fixed N⟩

/-- 5.1, 6.1: `token_type` matches the type in the challenge. -/
abbrev Matches (challenge : Bytes) : Prop := (token_type T).toList <+: challenge

/-- 5.1, 6.1. -/
def truncate (token_key_id : Vector Byte 32) : Byte := token_key_id[31]

section
variable {SK PK : Type} (token_key_id : PK → Option (Vector Byte 32)) (keys : List (SK × PK))

/-- 5.2, 6.2: the second condition, for an Issuer with these keys. -/
def findKey (truncated_token_key_id : Byte) : Option (SK × PK) :=
  keys.find? fun (_, pkI) => (token_key_id pkI).map truncate = some truncated_token_key_id

/-- 5.5, 6.5: the truncated forms of the key identifiers do not collide. -/
abbrev NoCollision : Prop := (keys.map fun (_, pkI) => (token_key_id pkI).map truncate).Nodup

end

/-! ## 5 Issuance protocol for privately verifiable tokens -/

namespace VOPRF
open Rfc9497 Rfc9497.VOPRF
open Rfc9846 (decode)

/-- 5. -/
abbrev G : Ciphersuite := P384.suite

/-- 5.5. -/
def generateKeys (random : RBG G.Ns) : Option (G.Scalar × G.Element) := do
  let seed ← random
  deriveKeyPair G (CreateContextString modeVOPRF G.identifier) seed ⟨ascii "PrivacyPass", by decide⟩

def token_key_id (pkI : G.Element) : Option (Vector Byte 32) := do SHA256 (← G.SerializeElement pkI)

/-- 5.1: the encoding as an input of the VOPRF. -/
def input (x : AuthenticatorInput tokenType) : PrivateInput := ⟨x.encode, by simp⟩

/-- 5.1: what the Client stores. -/
structure Stored where
  token_input : AuthenticatorInput tokenType
  blind : G.RandomScalar
  blinded_element : G.Element

def request (pkI : G.Element) (challenge : Bytes) (random : RBG 32) (blind : G.RandomScalar) :
    Option (TokenRequest tokenType G.Ne × Stored) := do
  let token_key_id ← token_key_id pkI
  let client_context := SetupVOPRFClient G pkI
  let nonce ← random
  let challenge_digest ← SHA256 challenge
  let token_input := ⟨nonce, challenge_digest, token_key_id⟩
  let (blind, blinded_element) ← Blind G client_context.contextString (input token_input) blind
  let blinded_msg ← G.SerializeElement blinded_element
  return (⟨truncate token_key_id, blinded_msg⟩, ⟨token_input, blind, blinded_element⟩)

/-- 5.2. -/
structure TokenResponse where
  evaluate_msg : Vector Byte G.Ne
  evaluate_proof : Vector Byte (G.Ns + G.Ns)

def TokenResponse.encode (x : TokenResponse) : Vector Byte (G.Ne + (G.Ns + G.Ns)) := x.evaluate_msg ++ x.evaluate_proof

def TokenResponse.read : Reader TokenResponse := do return ⟨← fixed G.Ne, ← fixed (G.Ns + G.Ns)⟩

def respond (keys : List (G.Scalar × G.Element)) (request : Bytes) (r : G.RandomScalar) : Option TokenResponse := do
  let request ← decode (TokenRequest.read tokenType G.Ne) request
  let (skI, pkI) ← findKey token_key_id keys request.truncated_token_key_id
  let blinded_element ← G.DeserializeElement request.blinded_msg
  let server_context := SetupVOPRFServer G skI
  let (evaluate_element, proof) ← BlindEvaluate G server_context.contextString skI pkI blinded_element r
  return ⟨← G.SerializeElement evaluate_element, SerializeProof G proof⟩

/-- 5.3. -/
def finalize (pkI : G.Element) (stored : Stored) (response : Bytes) : Option (Token tokenType) := do
  let client_context := SetupVOPRFClient G pkI
  let response ← decode TokenResponse.read response
  let evaluated_element ← G.DeserializeElement response.evaluate_msg
  let proof ← DeserializeProof G response.evaluate_proof
  let authenticator ← Finalize G client_context.contextString (input stored.token_input) stored.blind
    evaluated_element stored.blinded_element client_context.key proof
  return { stored.token_input with authenticator }

/-- 5.4. -/
def verify (skI : G.Scalar) (token : Token tokenType) : Option Bool := do
  let server_context := SetupVOPRFServer G skI
  let token_authenticator_input := token.toAuthenticatorInput
  let token_authenticator : Vector Byte tokenType.Nk ←
    Evaluate G server_context.contextString server_context.key (input token_authenticator_input)
  let valid := token_authenticator == token.authenticator
  return valid

end VOPRF

/-! ## 6 Issuance protocol for publicly verifiable tokens -/

namespace BlindRSA
open Rfc8017 Rfc9474 X690 Pkix

/-- 6: the two variants. -/
inductive Variant | PSS | PSSZERO

def Variant.parameters : Variant → Parameters
  | PSS => RSABSSA_SHA384_PSS_Deterministic.toParameters
  | PSSZERO => RSABSSA_SHA384_PSSZERO_Deterministic.toParameters

/-- 6.5, 8.2.2: the key, and whether its encoding has NULL as the parameters of id-sha384 in `hashAlgorithm` and in
`maskGenAlgorithm`. -/
structure IssuerPublicKey extends key : Rfc8017.PublicKey where
  bits : bit_len n = 2048
  null : Bool × Bool

instance : Coe IssuerPublicKey Rfc8017.PublicKey := ⟨(·.key)⟩

theorem modulus_len_eq (pkI : IssuerPublicKey) : modulus_len pkI = tokenType.Nk := by
  have := pkI.bits; simp only [modulus_len, k, ceilDiv, bit_len] at *; omega

/-- 6.5. -/
def sha384 (null : Bool) : AlgorithmIdentifier := ⟨id_sha384, if null then some .null else none⟩

def algorithm (null : Bool × Bool) : AlgorithmIdentifier := ⟨id_RSASSA_PSS, some (value (α := RSASSA_PSS_params) {
  hashAlgorithm := sha384 null.1, maskGenAlgorithm := ⟨id_mgf1, some (value (sha384 null.2))⟩, saltLength := 48})⟩

def encoded_key (pkI : IssuerPublicKey) : Option Bytes := do
  encode (α := SubjectPublicKeyInfo) ⟨algorithm pkI.null, bitsOfBytesMsb (← encode pkI.key)⟩

def decodeKey (X : Bytes) : Option IssuerPublicKey := do
  let spki : SubjectPublicKeyInfo ← decode X
  let null ← [(false, false), (false, true), (true, false), (true, true)].find? (spki.algorithm = algorithm ·)
  let pkI ← decode (← Pkix.octets (spki.subjectPublicKey.length / 8) spki.subjectPublicKey).toList
  if h : _ then some ⟨pkI, h, null⟩ else none

def token_key_id (pkI : IssuerPublicKey) : Option (Vector Byte 32) := do SHA256 (← encoded_key pkI)

variable (V : Variant)

/-- 6.1: what the Client stores. -/
structure Stored where
  token_input : AuthenticatorInput tokenType
  blind_inv : Nat

def request (pkI : IssuerPublicKey) (challenge : Bytes) (random : RBG 32) (salt : RBG V.parameters.salt_len)
    (r : random_integer_uniform 1 pkI.n) : Option (TokenRequest tokenType tokenType.Nk × Stored) := do
  let token_key_id ← token_key_id pkI
  let nonce ← random
  let challenge_digest ← SHA256 challenge
  let token_input : AuthenticatorInput tokenType := ⟨nonce, challenge_digest, token_key_id⟩
  let (blinded_msg, blind_inv) ← Blind V.parameters pkI (PrepareIdentity token_input.encode) salt r
  return (⟨truncate token_key_id, blinded_msg.cast (modulus_len_eq pkI)⟩, ⟨token_input, blind_inv⟩)

/-- 6.2. -/
abbrev TokenResponse := Vector Byte tokenType.Nk

def respond (keys : List (PrivateKey × IssuerPublicKey)) (request : Bytes) : Option TokenResponse := do
  let request ← Rfc9846.decode (TokenRequest.read tokenType tokenType.Nk) request
  let (skI, pkI) ← findKey token_key_id keys request.truncated_token_key_id
  let blind_sig ← BlindSign pkI skI request.blinded_msg
  return blind_sig.cast (modulus_len_eq pkI)

/-- 6.3. -/
def finalize (pkI : IssuerPublicKey) (stored : Stored) (blind_sig : Bytes) : Option (Token tokenType) := do
  let authenticator ← Finalize V.parameters pkI (PrepareIdentity stored.token_input.encode) blind_sig stored.blind_inv
  return { stored.token_input with authenticator := authenticator.cast (modulus_len_eq pkI) }

/-- 6.4. -/
def verify (pkI : IssuerPublicKey) (token : Token tokenType) : Bool :=
  let token_authenticator_input := token.toAuthenticatorInput.encode
  let valid := RSASSA_PSS_VERIFY Fips180.SHA384.bytes (MGF1 Fips180.SHA384.bytes) 48 pkI
    token_authenticator_input token.authenticator (by decide)
  valid

end BlindRSA

/-- Table 2, 8.2.1, 8.2.2: the key has the encoding of its token type. -/
def TokenKey.PermittedEncoding (x : TokenKey) : Prop :=
  (x.token_type = VOPRF.tokenType.Value →
    (Rfc9846.decode (fixed VOPRF.G.Ne) x.token_key >>= VOPRF.G.DeserializeElement).isSome) ∧
  (x.token_type = BlindRSA.tokenType.Value → (BlindRSA.decodeKey x.token_key).isSome)

/-! ## 8.3 Media types -/

/-- 8.3.1, 8.3.2, 8.3.3. -/
def directoryMediaType : String := "application/private-token-issuer-directory"
def requestMediaType : String := "application/private-token-request"
def responseMediaType : String := "application/private-token-response"

end Standards.Rfc9578
