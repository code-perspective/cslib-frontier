import Standards.Fips186
import Standards.Pkix
import Standards.Rfc5869
import Standards.Rfc8439
import Standards.Sp80056a

/-!
# RFC 9846, The Transport Layer Security (TLS) Protocol Version 1.3 (July 2026)

The cryptographic computations, and the structures that they read or produce. `||` and `+` on strings are `++`, and
`Hash.length` is `Hash.L`. Every alert is `none`, and a comment names it. A clause stands before the first clause
that uses it, so the order is 3, 4 to 4.3.8 with 7.4, B.4, 7, 4.4 to 4.7, 4.3.9 to 4.3.11 with 2.2, 5, 6, 8, 9, 11
and C to F.
-/
namespace Standards.Rfc9846
open Rfc2104 (HMAC)
open Rfc5116 (AEAD)
open Rfc5869 (HKDF_Extract HKDF_Expand)
open Rfc8032 (ascii)

/-! ## 3 Presentation language -/

/-- 3.3: a number is written by `bytesBE`. -/
abbrev uint8 := BitVec 8
abbrev uint16 := BitVec 16
abbrev uint32 := BitVec 32
abbrev uint64 := BitVec 64

/-- 3.4: the number of bytes required to hold `ceiling`. -/
def width (ceiling : Nat) : Nat := ceilDiv (ceiling.log2 + 1) 8

theorem lt_width {x ceiling : Nat} (h : x ≤ ceiling) : x < 2 ^ (8 * width ceiling) :=
  have := le_ceilDiv_mul (ceiling.log2 + 1) 8
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

/-- 3.4: the contents of a vector `T'<floor..ceiling>`. -/
abbrev Opaque (floor ceiling : Nat) := {x : Bytes // floor ≤ x.length ∧ x.length ≤ ceiling}

def Opaque.encode {floor ceiling : Nat} (x : Opaque floor ceiling) : Bytes :=
  bytesBE (n := width ceiling) (.ofNatLT x.val.length (lt_width x.2.2)) ++ x.val

/-- 3.4: the encoding of a vector `T T'<floor..ceiling>`, where `T` encodes an element. -/
def encodeVector {α : Type} (T : α → Bytes) (floor ceiling : Nat) (l : List α)
    (h : floor ≤ (l.flatMap T).length ∧ (l.flatMap T).length ≤ ceiling := by bound) : Bytes :=
  Opaque.encode ⟨l.flatMap T, h⟩

/-- 3.1: a reader takes a data item from the left of the byte stream. Its failure is decode_error. -/
abbrev Reader := StateT Bytes Option

/-- 3.4: `T'[n]`. -/
def fixed (n : Nat) : Reader (Vector Byte n) := fun X =>
  if _ : n ≤ X.length then some (first n X, X.drop n) else none

/-- 3.3: a number of `n` bytes. -/
def number (n : Nat) : Reader (BitVec (8 * n)) := do return .ofNat (8 * n) (natOfBytesBE (← fixed n))

/-- 3.4: `opaque T'<floor..ceiling>`. -/
def Opaque.read (floor ceiling : Nat) : Reader (Opaque floor ceiling) := do
  let length := natOfBytesBE (← fixed (width ceiling))
  let x ← fixed length
  if _ : floor ≤ length ∧ length ≤ ceiling then return ⟨x, by bound⟩ else failure

variable {α : Type}

/-- 3.4: the elements of which `X` is the stream. -/
def elements (T : Reader α) (X : Bytes) : Option (List α) :=
  if X = [] then some [] else do
    let (a, rest) ← T X
    if rest.length < X.length then return a :: (← elements T rest) else none
termination_by X.length

/-- 3.4: `T T'[n]`. -/
def fixedVector (T : Reader α) (n : Nat) : Reader (List α) := do elements T (← fixed n)

/-- 3.4: `T T'<floor..ceiling>`. -/
def vector (T : Reader α) (floor ceiling : Nat) : Reader (List α) := do
  elements T (← Opaque.read floor ceiling)

/-- 3.6: the value that fills `X`. -/
def decode (T : Reader α) (X : Bytes) : Option α := do
  let (a, rest) ← T X
  if rest = [] then some a else none

/-- 3.7: a number of `n` bytes with a fixed value. -/
def constant (n : Nat) (value : BitVec (8 * n)) : Reader (BitVec (8 * n)) := do
  if (← number n) = value then return value else failure

/-! ## 4 Handshake protocol -/

/-- 4. -/
abbrev HandshakeType := uint8

namespace HandshakeType
def client_hello : HandshakeType := 1
def server_hello : HandshakeType := 2
def new_session_ticket : HandshakeType := 4
def end_of_early_data : HandshakeType := 5
def encrypted_extensions : HandshakeType := 8
def certificate : HandshakeType := 11
def certificate_request : HandshakeType := 13
def certificate_verify : HandshakeType := 15
def finished : HandshakeType := 20
def key_update : HandshakeType := 24
def message_hash : HandshakeType := 254
end HandshakeType

/-- 4: `body` is the encoding of the selected structure, and `length` is its length field. -/
structure Handshake where
  msg_type : HandshakeType
  body : Opaque 0 (2 ^ 24 - 1)

def Handshake.encode (m : Handshake) : Bytes := [m.msg_type] ++ m.body.encode
def Handshake.read : Reader Handshake := do return ⟨← number 1, ← Opaque.read _ _⟩

/-- 4: the structure in a message of the type `msg_type`. -/
def Handshake.select (msg_type : HandshakeType) (T : Reader α) (M : Bytes) : Option α := do
  let m ← decode read M
  if m.msg_type = msg_type then decode T m.body else none

/-- 4: the types for which `Handshake` selects a structure. -/
def selectedTypes : List HandshakeType := [
  .client_hello, .server_hello, .end_of_early_data, .encrypted_extensions, .certificate_request, .certificate,
  .certificate_verify, .finished, .new_session_ticket, .key_update]

/-- B.3: the values that are listed as "_RESERVED". -/
def reservedTypes : List HandshakeType := [0, 3, 6, 12, 14, 16, 21, 22, 23]

/-- B: a message that is sent. -/
def PermittedType (m : Handshake) : Prop := m.msg_type ∉ reservedTypes

/-- 4.3. -/
abbrev ExtensionType := uint16

namespace ExtensionType
def server_name : ExtensionType := 0
def status_request : ExtensionType := 5
def supported_groups : ExtensionType := 10
def signature_algorithms : ExtensionType := 13
def use_srtp : ExtensionType := 14
def heartbeat : ExtensionType := 15
def application_layer_protocol_negotiation : ExtensionType := 16
def client_certificate_type : ExtensionType := 19
def server_certificate_type : ExtensionType := 20
def padding : ExtensionType := 21
def compress_certificate : ExtensionType := 27
def record_size_limit : ExtensionType := 28
def delegated_credential : ExtensionType := 34
def supported_ekt_ciphers : ExtensionType := 39
def pre_shared_key : ExtensionType := 41
def early_data : ExtensionType := 42
def supported_versions : ExtensionType := 43
def cookie : ExtensionType := 44
def psk_key_exchange_modes : ExtensionType := 45
def certificate_authorities : ExtensionType := 47
def oid_filters : ExtensionType := 48
def post_handshake_auth : ExtensionType := 49
def signature_algorithms_cert : ExtensionType := 50
def key_share : ExtensionType := 51
def transparency_info : ExtensionType := 52
def external_id_hash : ExtensionType := 55
def external_session_id : ExtensionType := 56
def quic_transport_parameters : ExtensionType := 57
def ticket_request : ExtensionType := 58
def ech_outer_extensions : ExtensionType := 64768
def encrypted_client_hello : ExtensionType := 65037
end ExtensionType

structure Extension where
  extension_type : ExtensionType
  extension_data : Opaque 0 (2 ^ 16 - 1)

def Extension.encode (e : Extension) : Bytes := bytesBE (n := 2) e.extension_type ++ e.extension_data.encode
def Extension.read : Reader Extension := do return ⟨← number 2, ← Opaque.read _ _⟩

/-- 4.3: the block has an extension of this type, and the data of that extension. -/
abbrev Has (extensions : List Extension) (type : ExtensionType) : Prop := type ∈ extensions.map (·.extension_type)

def dataOf (extensions : List Extension) (type : ExtensionType) : Option Bytes :=
  (extensions.find? (·.extension_type = type)).map (·.extension_data)

/-- Table 1. -/
inductive Carrier
  | CH | SH | EE | CT | CR | NST | HRR
  deriving DecidableEq

def table1 : List (ExtensionType × List Carrier) := [
  (.server_name, [.CH, .EE, .CR]), (.status_request, [.CH, .CR, .CT]), (.supported_groups, [.CH, .EE]),
  (.signature_algorithms, [.CH, .CR]), (.use_srtp, [.CH, .EE]), (.heartbeat, [.CH, .EE]),
  (.application_layer_protocol_negotiation, [.CH, .EE]), (.client_certificate_type, [.CH, .EE]),
  (.server_certificate_type, [.CH, .EE]), (.padding, [.CH]), (.compress_certificate, [.CH, .CR]),
  (.record_size_limit, [.CH, .EE]), (.delegated_credential, [.CH, .CR, .CT]), (.supported_ekt_ciphers, [.CH, .EE]),
  (.pre_shared_key, [.CH, .SH]), (.early_data, [.CH, .EE, .NST]), (.supported_versions, [.CH, .SH, .HRR]),
  (.cookie, [.CH, .HRR]), (.psk_key_exchange_modes, [.CH]), (.certificate_authorities, [.CH, .CR]),
  (.oid_filters, [.CR]), (.post_handshake_auth, [.CH]), (.signature_algorithms_cert, [.CH, .CR]),
  (.key_share, [.CH, .SH, .HRR]), (.transparency_info, [.CH, .CR, .CT]), (.external_id_hash, [.CH, .EE]),
  (.external_session_id, [.CH, .EE]), (.quic_transport_parameters, [.CH, .EE]), (.ticket_request, [.CH, .EE]),
  (.ech_outer_extensions, [.CH]), (.encrypted_client_hello, [.CH, .HRR, .EE])]

/-- 4.3: the responses in a message, and the requests of the remote endpoint (unsupported_extension). -/
def PermittedResponses (message : Carrier) (responses requests : List Extension) : Prop :=
  ∀ e ∈ responses, Has requests e.extension_type ∨ (e.extension_type = .cookie ∧ message = .HRR)

/-- 4.3: each extension of Table 1 is specified for the message in which it appears (illegal_parameter). -/
def PermittedIn (message : Carrier) (extensions : List Extension) : Prop :=
  ∀ row ∈ table1, Has extensions row.1 → message ∈ row.2

/-- 4.3: the block has no more than one extension of any type. -/
def distinctTypes (extensions : List Extension) : Bool := (extensions.map (·.extension_type)).Nodup

/-- 4.2.2. -/
abbrev ProtocolVersion := uint16
abbrev Random := Vector Byte 32

structure ClientHello where
  legacy_version : ProtocolVersion
  random : Random
  legacy_session_id : Opaque 0 32
  cipher_suites : List (Vector Byte 2)
  legacy_compression_methods : Opaque 1 (2 ^ 8 - 1)
  extensions : List Extension

def ClientHello.read : Reader ClientHello := do
  return ⟨← constant 2 0x0303, ← fixed 32, ← Opaque.read _ _, ← vector (fixed 2) 2 (2 ^ 16 - 2), ← Opaque.read _ _,
    ← vector Extension.read 7 (2 ^ 16 - 1)⟩

/-- 4.2.2: the check of a server on a TLS 1.3 ClientHello (illegal_parameter). -/
def ClientHello.nullCompression (m : ClientHello) : Bool := m.legacy_compression_methods.val = [0]

/-- 4.2.2, 4.3.10: the ClientHello that follows a HelloRetryRequest with the extensions `retry`, and the first. -/
def PermittedRetry (m ClientHello1 : ClientHello) (retry : List Extension) : Prop :=
  let modified : List ExtensionType :=
    (retry.map (·.extension_type)).filter (· ≠ .supported_versions) ++ [.early_data, .pre_shared_key, .padding]
  let rest (m : ClientHello) := { m with extensions := m.extensions.filter (·.extension_type ∉ modified) }
  rest m = rest ClientHello1 ∧ ¬Has m.extensions .early_data ∧
    (Has m.extensions .pre_shared_key → Has ClientHello1.extensions .pre_shared_key)

/-- 4.2.2: the version that a renegotiation with a TLS 1.3 ClientHello gives, and the version of the connection. -/
def PermittedRenegotiation (version previous : ProtocolVersion) : Prop := previous < 0x0304 ∧ version = previous

/-- 4.2.3. -/
structure ServerHello where
  legacy_version : ProtocolVersion
  random : Random
  legacy_session_id_echo : Opaque 0 32
  cipher_suite : Vector Byte 2
  legacy_compression_method : uint8
  extensions : List Extension

def ServerHello.read : Reader ServerHello := do
  return ⟨← constant 2 0x0303, ← fixed 32, ← Opaque.read _ _, ← fixed 2, ← constant 1 0,
    ← vector Extension.read 6 (2 ^ 16 - 1)⟩

/-- 4.2.3: the special value of `Random`. -/
def HelloRetryRequest.random : Random :=
  bytesBE (n := 16) 0xCF21AD74_E59A6111_BE1D8C02_1E65B891 ++ bytesBE (n := 16) 0xC2A21116_7ABB8C5E_079E09E2_C8A8339C

/-- 4.2.3: the Random value, which follows `legacy_version`, is examined first. -/
def isHelloRetryRequest (M : Bytes) : Bool :=
  (decode Handshake.read M).any fun m =>
    m.msg_type = .server_hello ∧ ((number 2 *> fixed 32) m.body).any (·.1 = HelloRetryRequest.random)

/-- 4.2.3: the last 8 bytes of the server's random value for TLS 1.2, and for the versions below. -/
def downgrade12 : Vector Byte 8 := bytesBE (n := 8) 0x444F574E_47524401
def downgrade11 : Vector Byte 8 := bytesBE (n := 8) 0x444F574E_47524400

def overwrite (random : Random) (last : Vector Byte 8) : Random := first 24 random.toList ++ last

/-- 4.2.3: the random value of a TLS 1.3 server that negotiates `version`. -/
def serverRandom (random : Random) (version : ProtocolVersion) : Random :=
  if version = 0x0303 then overwrite random downgrade12
  else if version < 0x0303 then overwrite random downgrade11
  else random

/-- 4.2.3: the check of a TLS 1.3 client on a ServerHello that indicates TLS 1.2 or below (illegal_parameter). -/
def notDowngraded (random : Random) : Bool :=
  let last := first 8 (random.toList.drop 24)
  last ≠ downgrade12 ∧ last ≠ downgrade11

/-- 4.2.3: the check of a TLS 1.2 client on a ServerHello that indicates `version` (illegal_parameter). -/
def RecommendedRandom (random : Random) (version : ProtocolVersion) : Prop :=
  version ≤ 0x0302 → first 8 (random.toList.drop 24) ≠ downgrade11

/-- 4.2.1, 9.2: a ServerHello, and whether the server authenticates via a certificate. -/
def PermittedSelection (m : ServerHello) (certificate : Bool) : Prop :=
  (¬Has m.extensions .pre_shared_key → Has m.extensions .key_share ∧ certificate) ∧
    ¬(Has m.extensions .pre_shared_key ∧ certificate)

/-- 4.2.3, 4.2.4: a ServerHello or HelloRetryRequest, and the ClientHello that it answers. -/
def PermittedServerHello (m : ServerHello) (hello : ClientHello) : Prop :=
  m.legacy_session_id_echo = hello.legacy_session_id ∧ m.cipher_suite ∈ hello.cipher_suites ∧
    Has m.extensions .supported_versions

/-- 4.2.4: the ServerHello that follows a HelloRetryRequest (illegal_parameter). -/
def PermittedAfterRetry (m retry : ServerHello) : Prop :=
  m.cipher_suite = retry.cipher_suite ∧
    dataOf m.extensions .supported_versions = dataOf retry.extensions .supported_versions

/-- 4.3.1: the extension in a ClientHello, and in a ServerHello or HelloRetryRequest. -/
def SupportedVersions.read : Reader (List ProtocolVersion) := vector (number 2) 2 254
def ClientHello.versions (m : ClientHello) : Option (List ProtocolVersion) := do
  decode SupportedVersions.read (← dataOf m.extensions .supported_versions)
def selected_version (m : ServerHello) : Option ProtocolVersion := do
  decode (number 2) (← dataOf m.extensions .supported_versions)

/-- 4.2.2: the highest version indicated identifies a TLS 1.3 ClientHello. -/
def ClientHello.isTLS13 (m : ClientHello) : Bool :=
  m.versions.any fun versions => 0x0304 ∈ versions ∧ ∀ x ∈ versions, x ≤ 0x0304

/-- 4.3.1, 9.2: the ClientHello that an implementation of this specification sends. -/
def PermittedOffer (m : ClientHello) : Prop := m.versions.any (0x0304 ∈ ·)

/-- 4.3.1: the version that a server negotiates, and the list in the ClientHello, where `none` is its absence. -/
def PermittedNegotiation (version : ProtocolVersion) : Option (List ProtocolVersion) → Prop
  | none => version ≤ 0x0303
  | some versions => version ∈ versions

/-- 4.3.1: the versions that an implementation of TLS 1.3 supports. -/
def RecommendedVersions (supported : List ProtocolVersion) : Prop := (∃ x ∈ supported, x < 0x0304) → 0x0303 ∈ supported

/-- 4.3.1: the ServerHello of a server that negotiates `version`. -/
def PermittedIndication (m : ServerHello) (version : ProtocolVersion) : Prop :=
  (version < 0x0304 → m.legacy_version = version ∧ ¬Has m.extensions .supported_versions) ∧
    (version = 0x0304 → selected_version m = some 0x0304 ∧ m.legacy_version = 0x0303)

/-- 4.3.1: the version in a ServerHello, and those that the client offered (illegal_parameter). -/
def PermittedVersion (selected_version : ProtocolVersion) (versions : List ProtocolVersion) : Prop :=
  selected_version ∈ versions ∧ ¬selected_version < 0x0304

/-- 4.3.2. -/
def Cookie.read : Reader (Opaque 1 (2 ^ 16 - 1)) := Opaque.read _ _

/-- 4.3.2: the extensions of a ClientHello, and those of the HelloRetryRequest before it, if any. -/
def PermittedCookie (extensions retry : List Extension) : Prop := dataOf extensions .cookie = dataOf retry .cookie

/-- B.4: what the computations need of a hash algorithm. Its output is a `context<0..255>`, and it takes the inputs
of HMAC in HKDF-Expand-Label. -/
class SuiteHash (Hash : Hash) : Prop where
  sizes : Hash.L ≤ 255 ∧ Hash.B + Hash.L + 515 < Hash.max

section
variable (Hash : Hash)

/-- 4.1: `Hash` takes these messages, also after a replacement. -/
abbrev Fits (Messages : List Bytes) : Prop := Messages.flatten.length + 259 < Hash.max

variable [SuiteHash Hash]

/-- 4.1: the synthetic handshake message. -/
def message_hash (ClientHello1 : Bytes) (h : ClientHello1.length < Hash.max := by bound) : Bytes :=
  have := SuiteHash.sizes (Hash := Hash)
  [HandshakeType.message_hash] ++ [0x00, 0x00, .ofNatLT Hash.L (by omega)] ++ (Hash ClientHello1 h).toList

/-- 4.1: the string that is hashed. -/
def transcript (Messages : List Bytes) (h : Fits Hash Messages := by bound) : Bytes :=
  match Messages with
  | ClientHello1 :: HelloRetryRequest :: rest =>
    if isHelloRetryRequest HelloRetryRequest then
      message_hash Hash ClientHello1 ++ HelloRetryRequest ++ rest.flatten
    else Messages.flatten
  | _ => Messages.flatten

theorem length_transcript (Messages : List Bytes) (h) :
    (transcript Hash Messages h).length ≤ Messages.flatten.length + 259 := by
  have := SuiteHash.sizes (Hash := Hash)
  fun_cases transcript <;> simp [message_hash] <;> omega

/-- 4.1. -/
def Transcript_Hash (Messages : List Bytes) (h : Fits Hash Messages := by bound) : Vector Byte Hash.L :=
  have := length_transcript Hash Messages h
  Hash (transcript Hash Messages) (by bound)

end

/-- 4.1: the places in the sequence of handshake messages. -/
inductive Place
  | ClientHello1 | HelloRetryRequest | ClientHello2 | ServerHello | EncryptedExtensions | server_CertificateRequest
  | server_Certificate | server_CertificateVerify | server_Finished | EndOfEarlyData | client_Certificate
  | client_CertificateVerify | client_Finished
  deriving DecidableEq

def sequence : List Place := [
  .ClientHello1, .HelloRetryRequest, .ClientHello2, .ServerHello, .EncryptedExtensions, .server_CertificateRequest,
  .server_Certificate, .server_CertificateVerify, .server_Finished, .EndOfEarlyData, .client_Certificate,
  .client_CertificateVerify, .client_Finished]

/-- 4.1: the messages of the main handshake, where `none` is one that is omitted. -/
abbrev MainHandshake := Place → Option Bytes

/-- 4.1: the range `ClientHello...last`. -/
def MainHandshake.upTo (M : MainHandshake) (last : Place) : List Bytes :=
  (sequence.takeWhile (· ≠ last) ++ [last]).filterMap M

/-- 4.1: the type of the message at a place. -/
def Place.msg_type : Place → HandshakeType
  | .ClientHello1 | .ClientHello2 => .client_hello
  | .HelloRetryRequest | .ServerHello => .server_hello
  | .EncryptedExtensions => .encrypted_extensions
  | .server_CertificateRequest => .certificate_request
  | .server_Certificate | .client_Certificate => .certificate
  | .server_CertificateVerify | .client_CertificateVerify => .certificate_verify
  | .server_Finished | .client_Finished => .finished
  | .EndOfEarlyData => .end_of_early_data

/-- 4.1: each message is of the kind that its place names. -/
def PermittedPlaces (M : MainHandshake) : Prop :=
  ∀ place ∈ sequence, ∀ x ∈ M place,
    (decode Handshake.read x).any (·.msg_type = place.msg_type) ∧ (isHelloRetryRequest x ↔ place = .HelloRetryRequest)

/-- Figure 1, Figure 2: the messages that are always sent, and the ClientHello that answers a HelloRetryRequest. -/
def PermittedPresence (M : MainHandshake) : Prop :=
  (∀ place ∈ [Place.ClientHello1, .ServerHello, .EncryptedExtensions, .server_Finished, .client_Finished],
    (M place).isSome) ∧ (M .ClientHello2).isSome = (M .HelloRetryRequest).isSome

/-- 2, 2.2, 4.2.1: the messages that are omitted. `psk` says that the server authenticates via a PSK, and `empty`
that the Certificate message of the client is empty. -/
def PermittedOmissions (M : MainHandshake) (psk empty : Bool) : Prop :=
  (psk ↔ M .server_Certificate = none) ∧ (M .server_Certificate = none → M .server_CertificateVerify = none) ∧
    (M .server_CertificateRequest = none → M .client_Certificate = none) ∧
    (M .client_Certificate = none ∨ empty → M .client_CertificateVerify = none)

/-! ## 4.3.3 Signature algorithms -/

/-- 4.3.3, 9.2: a ClientHello, and whether the server authenticates via a certificate (missing_extension). -/
def PermittedAuthentication (m : ClientHello) (certificate : Bool) : Prop :=
  certificate → Has m.extensions .signature_algorithms

/-- 4.3.3: a code point with its algorithm. `handshake` says whether it is defined for use in signed handshake
messages. -/
structure SignatureScheme where
  value : uint16
  handshake : Bool
  (PrivateKey PublicKey Randomness : Type)
  sign : PrivateKey → Randomness → (M : Bytes) → (h : M.length < 2 ^ 61 := by bound) → IfEnds (Option Bytes)
  verify : PublicKey → (M signature : Bytes) → (h : M.length < 2 ^ 61 := by bound) → Bool

section
open Rfc8017

/-- 4.3.3: RSASSA-PKCS1-v1_5 algorithms. -/
abbrev rsa_pkcs1 (value : uint16) (Hash : Hash) (id : X690.OID) : SignatureScheme where
  value := value
  handshake := false
  PrivateKey := PrivateKey
  PublicKey := PublicKey
  Randomness := Unit
  sign K _ M _ := some ((·.toList) <$> RSASSA_PKCS1_V1_5_SIGN Hash id K M)
  verify P M S _ := RSASSA_PKCS1_V1_5_VERIFY Hash id P M S = some true

/-- 4.3.3: RSASSA-PSS algorithms. -/
abbrev rsa_pss (value : uint16) (Hash : Hash) (h : 8 + Hash.L + Hash.L < Hash.max := by decide) : SignatureScheme where
  value := value
  handshake := true
  PrivateKey := PrivateKey
  PublicKey := PublicKey
  Randomness := RBG Hash.L
  sign K salt M _ := some ((·.toList) <$> RSASSA_PSS_SIGN Hash (MGF1 Hash) Hash.L K M salt)
  verify P M S _ := RSASSA_PSS_VERIFY Hash (MGF1 Hash) Hash.L P M S

end

/-- 4.3.3, from 5.4 of RFC 4492. -/
def ECDSA_Sig_Value (r s : Int) : X690.Value := .sequence [.integer r, .integer s]

open Fips186 in
/-- 4.3.3: ECDSA algorithms. -/
abbrev ecdsa (value : uint16) (handshake : Bool) {K : Fq} (D : Domain K) (Hash : HashFunction)
    (h : 2 ^ 64 ≤ 2 ^ Hash.B := by decide) : SignatureScheme where
  value := value
  handshake := handshake
  PrivateKey := Interval D.n
  PublicKey := Point K
  Randomness := Nat → Interval D.n
  sign d k M _ := do
    let some (r, s) ← ECDSA.sign D Hash (bitsOfBytesMsb M) d k | return none
    return (ECDSA_Sig_Value r s).encode
  verify Q M S _ :=
    match X690.Value.decode S with
    | some (.sequence [.integer r, .integer s]) => ECDSA.verify D Hash (bitsOfBytesMsb M) r s Q
    | _ => false

section
open Fips180 Rfc8017 Rfc8032 Sp800186

/-- 4.3.3. -/
abbrev rsa_pkcs1_sha256 := rsa_pkcs1 0x0401 SHA256.bytes id_sha256
abbrev rsa_pkcs1_sha384 := rsa_pkcs1 0x0501 SHA384.bytes id_sha384
abbrev rsa_pkcs1_sha512 := rsa_pkcs1 0x0601 SHA512.bytes id_sha512
abbrev ecdsa_secp256r1_sha256 := ecdsa 0x0403 true P256 Fips186.SHA256
abbrev ecdsa_secp384r1_sha384 := ecdsa 0x0503 true P384 Fips186.SHA384
abbrev ecdsa_secp521r1_sha512 := ecdsa 0x0603 true P521 Fips186.SHA512
abbrev rsa_pss_rsae_sha256 := rsa_pss 0x0804 SHA256.bytes
abbrev rsa_pss_rsae_sha384 := rsa_pss 0x0805 SHA384.bytes
abbrev rsa_pss_rsae_sha512 := rsa_pss 0x0806 SHA512.bytes

/-- 4.3.3: EdDSA algorithms, with either equation that RFC 8032 allows for verification. -/
abbrev ed25519 (e : Equation) : SignatureScheme where
  value := 0x0807
  handshake := true
  PrivateKey := Vector Byte 32
  PublicKey := Vector Byte 32
  Randomness := Unit
  sign k _ M _ := some (some (Ed25519.sign .Ed25519 k M))
  verify A M S _ := if _ : S.length = 64 then Ed25519.verify e .Ed25519 A M (first 64 S) else false

abbrev ed448 (e : Equation) : SignatureScheme where
  value := 0x0808
  handshake := true
  PrivateKey := Vector Byte 57
  PublicKey := Vector Byte 57
  Randomness := Unit
  sign k _ M _ := some (some (Ed448.sign (.Ed448 ⟨[], by decide⟩) k M))
  verify A M S _ := if _ : S.length = 114 then Ed448.verify e (.Ed448 ⟨[], by decide⟩) A M (first 114 S) else false

abbrev rsa_pss_pss_sha256 := rsa_pss 0x0809 SHA256.bytes
abbrev rsa_pss_pss_sha384 := rsa_pss 0x080a SHA384.bytes
abbrev rsa_pss_pss_sha512 := rsa_pss 0x080b SHA512.bytes
abbrev rsa_pkcs1_sha1 := rsa_pkcs1 0x0201 SHA1.bytes id_sha1
abbrev ecdsa_sha1 {K : Fq} (D : Domain K) := ecdsa 0x0203 false D { B := 64, L := 20, Hash := @SHA1 }

/-- 4.3.3: the enumeration, with a curve for `ecdsa_sha1`. -/
def signatureSchemes (e : Equation) {K : Fq} (D : Domain K) : List SignatureScheme := [
  rsa_pkcs1_sha256, rsa_pkcs1_sha384, rsa_pkcs1_sha512, ecdsa_secp256r1_sha256, ecdsa_secp384r1_sha384,
  ecdsa_secp521r1_sha512, rsa_pss_rsae_sha256, rsa_pss_rsae_sha384, rsa_pss_rsae_sha512, ed25519 e, ed448 e,
  rsa_pss_pss_sha256, rsa_pss_pss_sha384, rsa_pss_pss_sha512, rsa_pkcs1_sha1, ecdsa_sha1 D]

/-- 4.3.3: the first and the last value of the range. -/
def private_use : uint16 × uint16 := (0xFE00, 0xFFFF)

/-- 4.3.3. -/
def SignatureSchemeList.read : Reader (List uint16) := vector (number 2) 2 (2 ^ 16 - 2)

/-- 4.3.3: the list that applies to signatures in certificates. -/
def certificateSchemes (extensions : List Extension) : Option (List uint16) := do
  decode SignatureSchemeList.read
    (← dataOf extensions .signature_algorithms_cert <|> dataOf extensions .signature_algorithms)

/-- B.3.1.3: the ranges that are listed as "_RESERVED". -/
def reservedSchemes : List (uint16 × uint16) := [
  (0x0000, 0x0200), (0x0202, 0x0202), (0x0204, 0x0400), (0x0402, 0x0402), (0x0404, 0x0500), (0x0502, 0x0502),
  (0x0504, 0x0600), (0x0602, 0x0602), (0x0604, 0x06FF)]

/-- 4.3.3, B: a client offers no reserved value, and lists the legacy algorithms after all others. -/
def PermittedSchemes (supported_signature_algorithms : List uint16) : Prop :=
  let legacy := [rsa_pkcs1_sha1.value, (ecdsa_sha1 P256).value]
  (∀ x ∈ supported_signature_algorithms, ∀ range ∈ reservedSchemes, ¬(range.1 ≤ x ∧ x ≤ range.2)) ∧
    supported_signature_algorithms.Pairwise fun x y => x ∈ legacy → y ∈ legacy

/-- 4.3.3: the algorithm that is negotiated is not a reserved value. -/
def PermittedScheme (negotiated : uint16) : Prop :=
  ∀ range ∈ reservedSchemes, ¬(range.1 ≤ negotiated ∧ negotiated ≤ range.2)

/-- 4.3.3: the algorithm that is negotiated is not a legacy algorithm. -/
def RecommendedScheme (negotiated : uint16) : Prop := negotiated ∉ [rsa_pkcs1_sha1.value, (ecdsa_sha1 P256).value]

/-- 4.3.3: the hash functions in the signatures of the certificates that a server offers. `unavoidable` says that no
valid certificate chain can be produced without SHA-1. -/
def PermittedSha1 (hashes : List X690.OID) (unavoidable : Bool) : Prop := id_sha1 ∉ hashes ∨ unavoidable

end

/-! ## 4.3.4 to 4.3.6 Extensions for certificates -/

/-- 4.3.4. -/
abbrev DistinguishedName := Opaque 1 (2 ^ 16 - 1)

def CertificateAuthoritiesExtension.read : Reader (List DistinguishedName) := vector (Opaque.read _ _) 3 (2 ^ 16 - 1)

/-- 4.3.5. -/
structure OIDFilter where
  certificate_extension_oid : Opaque 1 (2 ^ 8 - 1)
  certificate_extension_values : Opaque 0 (2 ^ 16 - 1)

def OIDFilter.read : Reader OIDFilter := do return ⟨← Opaque.read _ _, ← Opaque.read _ _⟩
def OIDFilterExtension.read : Reader (List OIDFilter) := vector OIDFilter.read 0 (2 ^ 16 - 1)

/-- 4.3.5: the extensions of the client certificate, each with its encoded OID and value. `recognized` tells the OIDs
that the client recognizes, and `present` whether the values of a filter are present in the value of an extension. -/
def PermittedMatch (filters : List OIDFilter) (certificate : List (Bytes × Bytes)) (recognized : Bytes → Bool)
    (present : OIDFilter → Bytes → Bool) : Prop :=
  ∀ f ∈ filters, recognized f.certificate_extension_oid →
    ∃ e ∈ certificate, e.1 = f.certificate_extension_oid.val ∧ present f e.2

/-- 4.3.5. -/
def PermittedFilters (filters : List OIDFilter) : Prop := (filters.map (·.certificate_extension_oid)).Nodup

/-- 4.3.5: the matching rules. -/
def matchesKeyUsage (request certificate : Pkix.KeyUsage) : Bool := ∀ b, request.has b → certificate.has b
def matchesExtendedKeyUsage (request certificate : List X690.OID) : Bool := ∀ x ∈ request, x ∈ certificate

/-- 4.3.5, from 4.2.1.12 of RFC 5280. -/
def anyExtendedKeyUsage : X690.OID := [2, 5, 29, 37, 0]

/-- 4.3.5: the key purpose OIDs in a request. -/
def PermittedPurposes (request : List X690.OID) : Prop := anyExtendedKeyUsage ∉ request

/-- 4.3.6: a ClientHello, and whether the server sends a post-handshake CertificateRequest. -/
def PermittedPostHandshakeRequest (m : ClientHello) (request : Bool) : Prop :=
  request → Has m.extensions .post_handshake_auth

/-- 4.3.6. -/
def PostHandshakeAuth.read : Reader Unit := pure ()

/-! ## 4.3.7, 4.3.8, 7.4 Groups, key shares and shared secrets -/

/-- 4.3.7. -/
abbrev NamedGroup := uint16

/-- 4.3.7: the first and the last value of each range. -/
def ffdhe_private_use : NamedGroup × NamedGroup := (0x01FC, 0x01FF)
def ecdhe_private_use : NamedGroup × NamedGroup := (0xFE00, 0xFEFF)

def NamedGroupList.read : Reader (List NamedGroup) := vector (number 2) 2 (2 ^ 16 - 1)

/-- B.3.1.4: the ranges that are listed as "_RESERVED". -/
def reservedGroups : List (NamedGroup × NamedGroup) :=
  [(0x0000, 0x0000), (0x0001, 0x0016), (0x001A, 0x001C), (0xFF01, 0xFF02)]

/-- 4.3.7, B. -/
def PermittedGroups (named_group_list : List NamedGroup) : Prop :=
  named_group_list.Nodup ∧ ∀ x ∈ named_group_list, ∀ range ∈ reservedGroups, ¬(range.1 ≤ x ∧ x ≤ range.2)

/-- B, B.3.1.4: the group that is negotiated is not a reserved value. -/
def PermittedGroup (negotiated : NamedGroup) : Prop :=
  ∀ range ∈ reservedGroups, ¬(range.1 ≤ negotiated ∧ negotiated ≤ range.2)

/-- 4.2.1: a server that supports `suites` and `groups` goes on (handshake_failure or insufficient_security).
`psk_ke` says that it can use a PSK without asymmetric key exchange. -/
def PermittedOverlap (cipher_suites suites : List (Vector Byte 2)) (named_group_list groups : List NamedGroup)
    (psk_ke : Bool) : Prop :=
  (∃ x ∈ cipher_suites, x ∈ suites) ∧ ((∃ x ∈ named_group_list, x ∈ groups) ∨ psk_ke)

/-- 4.2.2, 4.3.8: the cipher suite and the group, if any, that a server selects, and those that it supports. -/
def PermittedChoice (cipher_suite : Vector Byte 2) (suites : List (Vector Byte 2)) (group : Option NamedGroup)
    (groups : List NamedGroup) : Prop :=
  cipher_suite ∈ suites ∧ ∀ x ∈ group, x ∈ groups

/-- 4.3.8. -/
structure KeyShareEntry where
  group : NamedGroup
  key_exchange : Opaque 1 (2 ^ 16 - 1)

def KeyShareEntry.encode (e : KeyShareEntry) : Bytes := bytesBE (n := 2) e.group ++ e.key_exchange.encode
def KeyShareEntry.read : Reader KeyShareEntry := do return ⟨← number 2, ← Opaque.read _ _⟩
def KeyShareClientHello.read : Reader (List KeyShareEntry) := vector KeyShareEntry.read 0 (2 ^ 16 - 1)
def KeyShareHelloRetryRequest.read : Reader NamedGroup := number 2

section
variable (named_group_list : List NamedGroup) (client_shares : List KeyShareEntry)

/-- 4.3.8: the shares of a client, with the group that a HelloRetryRequest selected, if any. -/
def PermittedClientShares (selected_group : Option NamedGroup) : Prop :=
  let groups := client_shares.map (·.group)
  groups.Sublist named_group_list ∧ groups.Nodup ∧ ∀ x ∈ selected_group, groups = [x]

/-- 4.2.1: the shares in the initial ClientHello, the group that the server selects, and whether it responds with a
HelloRetryRequest. -/
def PermittedRetryRequest (group : NamedGroup) (retry : Bool) : Prop := group ∉ client_shares.map (·.group) → retry

/-- 4.3.8: the checks of a client on a HelloRetryRequest (illegal_parameter). -/
def PermittedSelectedGroup (selected_group : NamedGroup) : Prop :=
  selected_group ∈ named_group_list ∧ selected_group ∉ client_shares.map (·.group)

/-- 4.3.8: the share of a server, with the group that a HelloRetryRequest selected, if any (illegal_parameter). -/
def PermittedServerShare (selected_group : Option NamedGroup) (server_share : KeyShareEntry) : Prop :=
  server_share.group ∈ client_shares.map (·.group) ∧ server_share.group ∈ named_group_list ∧
    ∀ x ∈ selected_group, server_share.group = x

end

/-- 4.3.8: the shares that an endpoint sends, in one list for each connection. -/
def PermittedReuse (sent : List (List KeyShareEntry)) : Prop :=
  sent.Pairwise fun a b => ∀ e ∈ a, e.encode ∉ b.map (·.encode)

/-- 4.3.8, 7.4: a group, with what a peer keeps, what it sends and what it computes from the share of the other. -/
structure Group where
  value : NamedGroup
  Key : Type
  (shareLength secretLength : Nat)
  key_exchange : Key → Vector Byte shareLength
  sharedSecret : Key → (peer : Vector Byte shareLength) → Option (Vector Byte secretLength)

/-- 4.3.8: the shared secret from a received `key_exchange` field. -/
def Group.receive (G : Group) (key : G.Key) (peer : Bytes) : Option (Vector Byte G.secretLength) :=
  if _ : peer.length = G.shareLength then G.sharedSecret key (first G.shareLength peer) else none

/-- 4.3.8: the entry for a key, and the shared secret from a received entry, which has to be in the same group. -/
def Group.entry (G : Group) (key : G.Key) (h : 1 ≤ G.shareLength ∧ G.shareLength ≤ 2 ^ 16 - 1 := by bound) :
    KeyShareEntry :=
  ⟨G.value, G.key_exchange key, by bound⟩

def Group.receiveEntry (G : Group) (key : G.Key) (peer : KeyShareEntry) : Option (Vector Byte G.secretLength) :=
  if peer.group = G.value then G.receive key peer.key_exchange else none

section
open Sp80056a

/-- 4.3.8.1: a group of RFC 7919 as domain parameters of SP 800-56A. -/
def parameters (G : Rfc7919.Group) (h : G.p.toNat ≠ 0 ∧ G.q.toNat ≠ 0) : FFC :=
  have : NeZero G.p.toNat := ⟨h.1⟩
  have : NeZero G.q.toNat := ⟨h.2⟩
  { p := G.p.toNat, q := G.q.toNat, g := .ofNat G.p.toNat G.g }

/-- 4.3.8.1, 7.4.1. -/
abbrev ffdhe (value : NamedGroup) (D : FFC) : Group where
  value := value
  Key := Sec1.Interval D.q
  shareLength := byteLength D.p
  secretLength := byteLength D.p
  key_exchange X := D.byteString (D.g ^ X.val)
  sharedSecret X peer :=
    let Y := natOfBytesBE peer
    if Rfc7919.validate D.p Y then D.DH X (.ofNat D.p Y) else none

variable {K : Fq}

/-- 4.3.8.2. -/
abbrev coordinate_length (K : Fq) : Nat := byteLength K.q

def UncompressedPointRepresentation (Q : K × K) : Vector Byte (1 + coordinate_length K + coordinate_length K) :=
  #v[(4 : Byte)] ++ fieldElementToByteString Q.1 ++ fieldElementToByteString Q.2

/-- 4.3.8.2: the validated public value. -/
def validatePoint (D : Domain K) (peer : Vector Byte (1 + coordinate_length K + coordinate_length K)) :
    Option (K × K) :=
  let legacy_form := peer[0]
  let X := first (coordinate_length K) (peer.toList.drop 1)
  let Y := first (coordinate_length K) (peer.toList.drop (1 + coordinate_length K))
  if legacy_form = 4 then ECC.partialValidation D (some (natOfBytesBE X, natOfBytesBE Y)) else none

/-- 4.3.8.2, 7.4.2. -/
abbrev ecdhe (value : NamedGroup) (D : Domain K) : Group where
  value := value
  Key := ECC.KeyPair D
  shareLength := 1 + coordinate_length K + coordinate_length K
  secretLength := byteLength K.q
  key_exchange key := UncompressedPointRepresentation key.Q
  sharedSecret key peer := do ECC.CDH D key.d (← validatePoint D peer)

end

section
open Rfc7748 Sp800186

/-- 4.3.7. -/
abbrev secp256r1 := ecdhe 0x0017 P256
abbrev secp384r1 := ecdhe 0x0018 P384
abbrev secp521r1 := ecdhe 0x0019 P521

/-- 4.3.8.2, 7.4.2. -/
abbrev x25519 : Group := ⟨0x001D, Vector Byte 32, 32, 32, publicKey25519, sharedSecret25519⟩
abbrev x448 : Group := ⟨0x001E, Vector Byte 56, 56, 56, publicKey448, sharedSecret448⟩

/-- 4.3.7. -/
abbrev ffdhe2048 := ffdhe 0x0100 (parameters Rfc7919.ffdhe2048 (by decide +kernel))
abbrev ffdhe3072 := ffdhe 0x0101 (parameters Rfc7919.ffdhe3072 (by decide +kernel))
abbrev ffdhe4096 := ffdhe 0x0102 (parameters Rfc7919.ffdhe4096 (by decide +kernel))
abbrev ffdhe6144 := ffdhe 0x0103 (parameters Rfc7919.ffdhe6144 (by decide +kernel))
abbrev ffdhe8192 := ffdhe 0x0104 (parameters Rfc7919.ffdhe8192 (by decide +kernel))

def namedGroups : List Group :=
  [secp256r1, secp384r1, secp521r1, x25519, x448, ffdhe2048, ffdhe3072, ffdhe4096, ffdhe6144, ffdhe8192]

end

/-! ## B.4 Cipher suites -/

/-- 5.3. -/
def iv_length (X : AEAD) : Nat := max 8 X.N_MIN

/-- 5.2, 5.3: what the record protocol needs of an AEAD algorithm. -/
class SuiteAEAD (X : AEAD) : Prop where
  nonce : ¬X.N_MAX < 8
  expansion : ∀ p, ¬X.C_LEN p > p + 255
  sizes : 2 ^ 14 + 1 ≤ X.P_MAX ∧ 5 ≤ X.A_MAX ∧ X.N_MIN ≤ 255

/-- Table 4. -/
structure CipherSuite where
  AEAD : AEAD
  HASH : Hash
  VALUE : Vector Byte 2
  [suiteAEAD : SuiteAEAD AEAD]
  [suiteHash : SuiteHash HASH]

attribute [instance] CipherSuite.suiteAEAD CipherSuite.suiteHash

instance : Sp80038c.Parameters 8 3 := ⟨by decide, by decide⟩

open Rfc5116 Fips197 in
/-- B.4, from 6.1 of RFC 6655. -/
abbrev AEAD_AES_128_CCM_8 : AEAD :=
  { AEAD_AES_128_CCM with
    C_MAX := 2 ^ 24 + 7
    C_LEN p := p + 8
    encrypt K N P A _ := encryptCCM (AES_128 · K) 8 3 N P A (by bound)
    decrypt K N A C _ := decryptCCM (AES_128 · K) 8 3 N A C
    sizes := by decide
    le_C_LEN := by omega
    le_C_MAX := by bound
    eq_C_MAX := ⟨_, Nat.le_refl _, by decide⟩ }

section
open Rfc5116 Rfc8439 Fips180

instance : SuiteHash SHA256.bytes := ⟨by decide⟩
instance : SuiteHash SHA384.bytes := ⟨by decide⟩
instance : SuiteAEAD AEAD_AES_128_GCM := ⟨by decide, by bound, by decide⟩
instance : SuiteAEAD AEAD_AES_256_GCM := ⟨by decide, by bound, by decide⟩
instance : SuiteAEAD AEAD_CHACHA20_POLY1305 := ⟨by decide, by bound, by decide⟩
instance : SuiteAEAD AEAD_AES_128_CCM := ⟨by decide, by bound, by decide⟩
instance : SuiteAEAD AEAD_AES_128_CCM_8 := ⟨by decide, by bound, by decide⟩

/-- Table 5. -/
abbrev TLS_AES_128_GCM_SHA256 : CipherSuite := ⟨AEAD_AES_128_GCM, SHA256.bytes, #v[0x13, 0x01]⟩
abbrev TLS_AES_256_GCM_SHA384 : CipherSuite := ⟨AEAD_AES_256_GCM, SHA384.bytes, #v[0x13, 0x02]⟩
abbrev TLS_CHACHA20_POLY1305_SHA256 : CipherSuite := ⟨AEAD_CHACHA20_POLY1305, SHA256.bytes, #v[0x13, 0x03]⟩
abbrev TLS_AES_128_CCM_SHA256 : CipherSuite := ⟨AEAD_AES_128_CCM, SHA256.bytes, #v[0x13, 0x04]⟩
abbrev TLS_AES_128_CCM_8_SHA256 : CipherSuite := ⟨AEAD_AES_128_CCM_8, SHA256.bytes, #v[0x13, 0x05]⟩

def cipherSuites : List CipherSuite := [TLS_AES_128_GCM_SHA256, TLS_AES_256_GCM_SHA384, TLS_CHACHA20_POLY1305_SHA256,
  TLS_AES_128_CCM_SHA256, TLS_AES_128_CCM_8_SHA256]

/-- 4.1, 4.2.3: the selected cipher suite, whose `HASH` is the negotiated hash. -/
def ServerHello.suite (m : ServerHello) : Option CipherSuite := cipherSuites.find? (·.VALUE = m.cipher_suite)

end

/-- B.4: a cipher suite and the version with which it is used. `earlier` has the suites for TLS 1.2 and lower. -/
def PermittedSuite (cipher_suite : Vector Byte 2) (version : ProtocolVersion) (earlier : List (Vector Byte 2)) : Prop :=
  (version = 0x0303 → cipher_suite ∉ cipherSuites.map (·.VALUE)) ∧ (version = 0x0304 → cipher_suite ∉ earlier)

/-! ## 7 Cryptographic computations -/

/-- 7.1. -/
structure HkdfLabel where
  length : uint16
  label : Opaque 7 255
  context : Opaque 0 255

def HkdfLabel.encode (l : HkdfLabel) : Bytes := bytesBE (n := 2) l.length ++ l.label.encode ++ l.context.encode

/-- 7.1: a `Label` for which `"tls13 " + Label` is a `label<7..255>`, a label given as a string, and `""`. -/
abbrev Label := Opaque 1 249
def label (s : String) (h : 1 ≤ (ascii s).length ∧ (ascii s).length ≤ 249 := by decide) : Label := ⟨ascii s, h⟩
def empty : Opaque 0 255 := ⟨[], by decide⟩

def hkdfLabel (Label : Label) (Context : Opaque 0 255) (Length : Nat) (h : Length < 2 ^ 16 := by bound) : HkdfLabel :=
  have : (ascii "tls13 ").length = 6 := by decide
  { length := .ofNatLT Length h, label := ⟨ascii "tls13 " ++ Label.val, by have := Label.2; bound⟩, context := Context }

theorem HkdfLabel.length_encode (l : HkdfLabel) : l.encode.length ≤ 514 := by
  have := l.label.2; have := l.context.2; have : width 255 = 1 := by decide
  simp [encode, Opaque.encode]; omega

section
variable (Hash : Hash)

/-- 7.1: a secret, and “0”. -/
abbrev Secret := Vector Byte Hash.L
def zero : Secret Hash := .replicate Hash.L 0

variable [SuiteHash Hash]

/-- 7.1. -/
def HKDF_Expand_Label (Secret : Secret Hash) (Label : Label) (Context : Opaque 0 255) (Length : Nat)
    (h : Length ≤ 255 * Hash.L := by bound) : Vector Byte Length :=
  have := SuiteHash.sizes (Hash := Hash)
  let HkdfLabel := hkdfLabel Label Context Length
  have := HkdfLabel.length_encode
  HKDF_Expand Hash Secret HkdfLabel.encode Length

/-- 7.1: an output of `Hash` as a `Context`. -/
def context (digest : Vector Byte Hash.L) : Opaque 0 255 := ⟨digest, by have := SuiteHash.sizes (Hash := Hash); bound⟩

def Derive_Secret (Secret : Secret Hash) (Label : Label) (Messages : List Bytes)
    (h : Fits Hash Messages := by bound) : Rfc9846.Secret Hash :=
  HKDF_Expand_Label Hash Secret Label (context Hash (Transcript_Hash Hash Messages)) Hash.L

theorem fits_nil : Fits Hash [] := by have := SuiteHash.sizes (Hash := Hash); bound

variable (M : MainHandshake)

/-- Figure 5. -/
def Early_Secret (PSK : Bytes := zero Hash) (h : Hash.B + PSK.length < Hash.max := by bound) : Secret Hash :=
  have := Hash.sizes
  HKDF_Extract Hash (zero Hash) PSK

/-- 7.1: the PSK that the server selects among those offered, or “0”. -/
def selectedPSK (offered : List Bytes) : (selected_identity : Option uint16) → Option Bytes
  | some i => offered[i.toNat]?
  | none => zero Hash

/-- Figure 5. -/
inductive PskKind
  | external | resumption

def binder_key (Early_Secret : Secret Hash) : PskKind → Secret Hash
  | .external => Derive_Secret Hash Early_Secret (label "ext binder") [] (fits_nil Hash)
  | .resumption => Derive_Secret Hash Early_Secret (label "res binder") [] (fits_nil Hash)

def client_early_traffic_secret (Early_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .ClientHello1) := by bound) : Secret Hash :=
  Derive_Secret Hash Early_Secret (label "c e traffic") (M.upTo .ClientHello1)

def early_exporter_secret (Early_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .ClientHello1) := by bound) : Secret Hash :=
  Derive_Secret Hash Early_Secret (label "e exp master") (M.upTo .ClientHello1)

def Handshake_Secret (Early_Secret : Secret Hash) (shared_secret : Bytes := zero Hash)
    (h : Hash.B + shared_secret.length < Hash.max := by bound) : Secret Hash :=
  have := Hash.sizes
  HKDF_Extract Hash (Derive_Secret Hash Early_Secret (label "derived") [] (fits_nil Hash)) shared_secret

def client_handshake_traffic_secret (Handshake_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .ServerHello) := by bound) : Secret Hash :=
  Derive_Secret Hash Handshake_Secret (label "c hs traffic") (M.upTo .ServerHello)

def server_handshake_traffic_secret (Handshake_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .ServerHello) := by bound) : Secret Hash :=
  Derive_Secret Hash Handshake_Secret (label "s hs traffic") (M.upTo .ServerHello)

def Main_Secret (Handshake_Secret : Secret Hash) : Secret Hash :=
  have := Hash.sizes
  HKDF_Extract Hash (Derive_Secret Hash Handshake_Secret (label "derived") [] (fits_nil Hash)) (zero Hash)

def client_application_traffic_secret_0 (Main_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .server_Finished) := by bound) : Secret Hash :=
  Derive_Secret Hash Main_Secret (label "c ap traffic") (M.upTo .server_Finished)

def server_application_traffic_secret_0 (Main_Secret : Secret Hash)
    (h : Fits Hash (M.upTo .server_Finished) := by bound) : Secret Hash :=
  Derive_Secret Hash Main_Secret (label "s ap traffic") (M.upTo .server_Finished)

def exporter_secret (Main_Secret : Secret Hash) (h : Fits Hash (M.upTo .server_Finished) := by bound) : Secret Hash :=
  Derive_Secret Hash Main_Secret (label "exp master") (M.upTo .server_Finished)

def resumption_secret (Main_Secret : Secret Hash) (h : Fits Hash (M.upTo .client_Finished) := by bound) : Secret Hash :=
  Derive_Secret Hash Main_Secret (label "res master") (M.upTo .client_Finished)

/-- 7.2: `application_traffic_secret_N`. -/
def application_traffic_secret (application_traffic_secret_0 : Secret Hash) : (N : Nat) → Secret Hash
  | 0 => application_traffic_secret_0
  | N + 1 =>
    HKDF_Expand_Label Hash (application_traffic_secret application_traffic_secret_0 N) (label "traffic upd") empty Hash.L

/-- 7.3. -/
inductive Sender
  | client | server

structure TrafficSecrets where
  client_early_traffic_secret : Secret Hash
  handshake_traffic_secret : Sender → Secret Hash
  application_traffic_secret_0 : Sender → Secret Hash

/-- Table 3, where `N` is the number of key updates of the sender. -/
inductive DataType
  | early | initialHandshake (sender : Sender) | application (sender : Sender) (N : Nat)

def TrafficSecrets.secret (T : TrafficSecrets Hash) : DataType → Secret Hash
  | .early => T.client_early_traffic_secret
  | .initialHandshake sender => T.handshake_traffic_secret sender
  | .application sender N => application_traffic_secret Hash (T.application_traffic_secret_0 sender) N

/-- Figure 1, Figure 4, 4.3.10: the keys that protect a message, where `none` is no protection. -/
def Place.protection : Place → Option DataType
  | .ClientHello1 | .HelloRetryRequest | .ClientHello2 | .ServerHello => none
  | .EncryptedExtensions | .server_CertificateRequest | .server_Certificate | .server_CertificateVerify
  | .server_Finished => some (.initialHandshake .server)
  | .EndOfEarlyData => some .early
  | .client_Certificate | .client_CertificateVerify | .client_Finished => some (.initialHandshake .client)

/-- 7.5. -/
def TLS_Exporter (Secret : Secret Hash) (label : Label) (context_value : Bytes := []) (key_length : Nat)
    (h : context_value.length < Hash.max ∧ key_length ≤ 255 * Hash.L := by bound) : Vector Byte key_length :=
  HKDF_Expand_Label Hash (Derive_Secret Hash Secret label [] (fits_nil Hash))
    (Rfc9846.label "exporter") (context Hash (Hash context_value h.1)) key_length

end

/-- 7.3. -/
def write_key (S : CipherSuite) (Secret : Secret S.HASH) : Vector Byte S.AEAD.K_LEN :=
  HKDF_Expand_Label S.HASH Secret (label "key") empty S.AEAD.K_LEN (by
    have := S.AEAD.sizes; have := S.HASH.sizes; omega)

def write_iv (S : CipherSuite) (Secret : Secret S.HASH) : Vector Byte (iv_length S.AEAD) :=
  HKDF_Expand_Label S.HASH Secret (label "iv") empty (iv_length S.AEAD) (by
    have := S.suiteAEAD.sizes; have := S.HASH.sizes; unfold iv_length; omega)

/-! ## 4.4 to 4.7 Authentication and post-handshake messages -/

/-- 4.4.1. -/
def EncryptedExtensions.read : Reader (List Extension) := vector Extension.read 0 (2 ^ 16 - 1)

/-- 4.4.2. -/
structure CertificateRequest where
  certificate_request_context : Opaque 0 (2 ^ 8 - 1)
  extensions : List Extension

def CertificateRequest.read : Reader CertificateRequest := do
  return ⟨← Opaque.read _ _, ← vector Extension.read 0 (2 ^ 16 - 1)⟩

/-- 4.4.2, 4.5.1.1. -/
def PermittedRequestExtensions (m : CertificateRequest) : Prop :=
  Has m.extensions .signature_algorithms ∧ ∀ x ∈ dataOf m.extensions .status_request, x = []

/-- 4.4.2, F.1: a server sends a CertificateRequest, with the kind of PSK that authenticates it, if any. -/
def PermittedRequest (postHandshake : Bool) : Option PskKind → Prop
  | none => True
  | some .resumption => postHandshake
  | some .external => False

/-- 4.4.2: the values of `certificate_request_context` on a connection. -/
def PermittedRequestContexts (main : Option (Opaque 0 (2 ^ 8 - 1))) (postHandshake : List (Opaque 0 (2 ^ 8 - 1))) :
    Prop :=
  (main.toList ++ postHandshake).Nodup ∧ ∀ x ∈ main, x.val.length = 0

/-- 4.5.1: the Certificate messages that are sent, where `certificate` says that the key exchange method uses
certificates for authentication. -/
def PermittedCertificates (M : MainHandshake) (certificate : Bool) : Prop :=
  (certificate → (M .server_Certificate).isSome) ∧
    ((M .client_Certificate).isSome ↔ (M .server_CertificateRequest).isSome)

/-- 4.5.1, B.3.3. -/
abbrev CertificateType := uint8

namespace CertificateType
def X509 : CertificateType := 0
def OpenPGP_RESERVED : CertificateType := 1
def RawPublicKey : CertificateType := 2
end CertificateType

/-- 4.5.1: `data` is `ASN1_subjectPublicKeyInfo` or `cert_data`. -/
structure CertificateEntry where
  data : Opaque 1 (2 ^ 24 - 1)
  extensions : List Extension

def CertificateEntry.read (certificate_type : CertificateType) : Reader CertificateEntry := do
  if certificate_type ≠ .RawPublicKey ∧ certificate_type ≠ .X509 then failure else
  return ⟨← Opaque.read _ _, ← vector Extension.read 0 (2 ^ 16 - 1)⟩

structure Certificate where
  certificate_request_context : Opaque 0 (2 ^ 8 - 1)
  certificate_list : List CertificateEntry

def Certificate.read (certificate_type : CertificateType := .X509) : Reader Certificate := do
  return ⟨← Opaque.read _ _, ← vector (CertificateEntry.read certificate_type) 0 (2 ^ 24 - 1)⟩

/-- 4.5.1, 4.5.1.3: a message of the server, or one in response to a CertificateRequest. -/
def PermittedCertificate (m : Certificate) : Option CertificateRequest → Prop
  | none => m.certificate_request_context.val.length = 0 ∧ m.certificate_list ≠ [] -- decode_error
  | some request => m.certificate_request_context = request.certificate_request_context

/-- 4.5.1: the certificate type that was negotiated. -/
def PermittedCertificateType (m : Certificate) (certificate_type : CertificateType) : Prop :=
  (certificate_type = .RawPublicKey → ¬m.certificate_list.length > 1) ∧ certificate_type ≠ .OpenPGP_RESERVED

/-- 4.5.1: the type of an extension that is sent and applies to the entire chain. -/
def RecommendedChainExtension (m : Certificate) (type : ExtensionType) : Prop :=
  m.certificate_list.head?.any (Has ·.extensions type)

/-- 4.5.1.2: the Key Usage extension of the end-entity certificate, if present. `compatible` tells the schemes with
which its public key is compatible. -/
def PermittedEndEntity (usage : Option Pkix.KeyUsage) (supported_signature_algorithms : List uint16)
    (compatible : uint16 → Bool) : Prop :=
  (∀ u ∈ usage, u.has Pkix.digitalSignature) ∧ supported_signature_algorithms.any compatible

/-- 4.5.1.2: the issuers of the certificates in a chain that is not empty, and the CAs that the peer listed, if it did. -/
def RecommendedIssuers (issuers : List Bytes) (authorities : Option (List Bytes)) : Prop :=
  ∀ listed ∈ authorities, ∃ x ∈ issuers, x ∈ listed

/-- 4.5.1.2: the algorithms that sign the certificates of a chain, other than self-signed ones and trust anchors.
`able` says that the sender can provide a chain with advertised algorithms only. -/
def PermittedChain (signatures advertised : List uint16) (able : Bool) : Prop :=
  able → ∀ x ∈ signatures, x ∈ advertised

/-- 4.5.1.2: the hash functions in the signatures of a fallback chain, and the algorithms that the peer advertised. -/
def PermittedFallback (hashes : List X690.OID) (advertised : List uint16) : Prop :=
  Rfc8017.id_sha1 ∈ hashes → rsa_pkcs1_sha1.value ∈ advertised ∨ (ecdsa_sha1 Sp800186.P256).value ∈ advertised

/-- 4.5.1.3: the hash functions in the signatures that a receiver needs to validate (bad_certificate). -/
def PermittedChainHashes (hashes : List X690.OID) : Prop := Rfc8017.id_md5 ∉ hashes
def RecommendedChainHashes (hashes : List X690.OID) : Prop := Rfc8017.id_sha1 ∉ hashes

/-- Table 2, with the encoded CertificateRequest and the number of key updates of the client. -/
inductive Mode
  | Server | Client | Post_Handshake (CertificateRequest : Bytes) (N : Nat)

def Handshake_Context (M : MainHandshake) : Mode → List Bytes
  | .Server => M.upTo .server_CertificateRequest
  | .Client => M.upTo .EndOfEarlyData
  | .Post_Handshake CertificateRequest _ => M.upTo .client_Finished ++ [CertificateRequest]

section
variable (Hash : Hash) [SuiteHash Hash]

def Base_Key (T : TrafficSecrets Hash) : Mode → Secret Hash
  | .Server => T.handshake_traffic_secret .server
  | .Client => T.handshake_traffic_secret .client
  | .Post_Handshake _ N => application_traffic_secret Hash (T.application_traffic_secret_0 .client) N

/-- 4.5.2. -/
def contextString : Sender → Bytes
  | .server => ascii "TLS 1.3, server CertificateVerify"
  | .client => ascii "TLS 1.3, client CertificateVerify"

/-- 4.5.2: the content covered by the digital signature. -/
def covered (sender : Sender) (content : Vector Byte Hash.L) : Bytes :=
  .replicate 64 0x20 ++ contextString sender ++ [0] ++ content.toList

omit [SuiteHash Hash] in
theorem length_covered (sender : Sender) (content) : (covered Hash sender content).length = 98 + Hash.L := by
  have : (contextString sender).length = 33 := by cases sender <;> decide
  simp [covered]; omega

/-- 4.5.2. -/
structure CertificateVerify where
  algorithm : uint16
  signature : Opaque 0 (2 ^ 16 - 1)

/-- 4.5.2: the message is sent when authenticating via a certificate. `empty` says that the Certificate message is
empty. -/
def PermittedCertificateVerify (Certificate CertificateVerify : Option Bytes) (empty : Bool) : Sender → Prop
  | .server => Certificate.isSome → CertificateVerify.isSome
  | .client => Certificate.isSome ∧ ¬empty → CertificateVerify.isSome

/-- 4.5.2: the algorithm is one that the peer offered. `unavoidable` says that no valid certificate chain can be
produced without unsupported algorithms. -/
def PermittedAlgorithm (m : CertificateVerify) (supported_signature_algorithms : List uint16) (unavoidable : Bool) :
    Sender → Prop
  | .server => m.algorithm ∈ supported_signature_algorithms ∨ unavoidable
  | .client => m.algorithm ∈ supported_signature_algorithms

namespace CertificateVerify

def encode (m : CertificateVerify) : Bytes := bytesBE (n := 2) m.algorithm ++ m.signature.encode
def read : Reader CertificateVerify := do return ⟨← number 2, ← Opaque.read _ _⟩

variable (A : SignatureScheme) (sender : Sender) (Handshake_Context : List Bytes) (Certificate : Bytes)

def sign (key : A.PrivateKey) (random : A.Randomness)
    (h : Fits Hash (Handshake_Context ++ [Certificate]) ∧ A.handshake := by bound) :
    IfEnds (Option CertificateVerify) := do
  let content := Transcript_Hash Hash (Handshake_Context ++ [Certificate]) h.1
  have := length_covered Hash sender content
  have := SuiteHash.sizes (Hash := Hash)
  let some signature ← A.sign key random (covered Hash sender content) | return none
  return if h : signature.length ≤ 2 ^ 16 - 1 then some ⟨A.value, signature, by omega⟩ else none

/-- 4.5.2: `false` is decrypt_error, or the refusal of the algorithm. -/
def verify (key : A.PublicKey) (m : CertificateVerify)
    (h : Fits Hash (Handshake_Context ++ [Certificate]) := by bound) : Bool :=
  let content := Transcript_Hash Hash (Handshake_Context ++ [Certificate])
  have := length_covered Hash sender content
  have := SuiteHash.sizes (Hash := Hash)
  m.algorithm = A.value ∧ A.handshake ∧ A.verify key (covered Hash sender content) m.signature

end CertificateVerify

/-- 4.5.3. -/
def finished_key (BaseKey : Secret Hash) : Secret Hash := HKDF_Expand_Label Hash BaseKey (label "finished") empty Hash.L

def verify_data (BaseKey : Secret Hash) (Handshake_Context : List Bytes) (Certificate CertificateVerify : Option Bytes)
    (h : Fits Hash (Handshake_Context ++ Certificate.toList ++ CertificateVerify.toList) := by bound) :
    Vector Byte Hash.L :=
  have := Hash.sizes
  HMAC Hash (finished_key Hash BaseKey)
    (Transcript_Hash Hash (Handshake_Context ++ Certificate.toList ++ CertificateVerify.toList))

/-- 4.5.3: the message. -/
def Finished (verify_data : Vector Byte Hash.L) : Handshake :=
  ⟨.finished, verify_data, by have := SuiteHash.sizes (Hash := Hash); bound⟩

/-- 4.5.3: the check of the recipient on the encoded message, where `false` is decrypt_error. -/
def Finished.verify (BaseKey : Secret Hash) (Handshake_Context : List Bytes)
    (Certificate CertificateVerify : Option Bytes) (M : Bytes)
    (h : Fits Hash (Handshake_Context ++ Certificate.toList ++ CertificateVerify.toList) := by bound) : Bool :=
  Handshake.select .finished (fixed Hash.L) M = verify_data Hash BaseKey Handshake_Context Certificate CertificateVerify

/-- 4.7.1: the PSK associated with the ticket. -/
def ticketPSK (resumption_secret : Secret Hash) (ticket_nonce : Opaque 0 255) : Secret Hash :=
  HKDF_Expand_Label Hash resumption_secret (label "resumption") ticket_nonce Hash.L

end

/-- 4.6. -/
def EndOfEarlyData.read : Reader Unit := pure ()

/-- 4.6: `encrypted` has the server's EncryptedExtensions. -/
def PermittedEndOfEarlyData (M : MainHandshake) (encrypted : List Extension) : Prop :=
  Has encrypted .early_data ↔ (M .EndOfEarlyData).isSome

/-- 4.7.1. -/
structure NewSessionTicket where
  ticket_lifetime : uint32
  ticket_age_add : uint32
  ticket_nonce : Opaque 0 255
  ticket : Opaque 1 (2 ^ 16 - 1)
  extensions : List Extension

def NewSessionTicket.read : Reader NewSessionTicket := do
  return ⟨← number 4, ← number 4, ← Opaque.read _ _, ← Opaque.read _ _, ← vector Extension.read 0 (2 ^ 16 - 1)⟩

/-- 4.7.1: the ClientHello of a connection on which the server sends tickets. -/
def PermittedTicketHello (m : ClientHello) : Prop := Has m.extensions .psk_key_exchange_modes

/-- 4.7.1: a ClientHello that resumes, and that of the original session. -/
def RecommendedServerName (m original : ClientHello) : Prop :=
  dataOf m.extensions .server_name = dataOf original.extensions .server_name

/-- 4.7.1: the tickets that a server issues on a connection. -/
def PermittedTickets (tickets : List NewSessionTicket) : Prop :=
  (∀ m ∈ tickets, ¬m.ticket_lifetime > 604800) ∧ (tickets.map (·.ticket_nonce)).Nodup

/-- 4.7.1: the number of bytes of 0-RTT data that a client sends with a ticket. -/
def PermittedEarlyData (max_early_data_size : uint32) (bytes : Nat) : Prop := bytes ≤ max_early_data_size.toNat

/-- 4.7.2: the response of a client to a CertificateRequest. -/
def PermittedResponse (m : Option Certificate) (CertificateVerify Finished : Option Bytes) : Prop :=
  (∃ c ∈ m, (c.certificate_list ≠ [] ↔ CertificateVerify.isSome)) ∧ Finished.isSome

/-- 4.7.3. -/
abbrev KeyUpdateRequest := uint8

namespace KeyUpdateRequest
def update_not_requested : KeyUpdateRequest := 0
def update_requested : KeyUpdateRequest := 1
end KeyUpdateRequest

def KeyUpdate.read : Reader KeyUpdateRequest := number 1

/-- 4.7.3: the check of a receiver on a KeyUpdate (illegal_parameter). -/
def PermittedRequestUpdate (request_update : KeyUpdateRequest) : Prop :=
  request_update = .update_not_requested ∨ request_update = .update_requested

/-- 4.7.3: a sender that has updated its keys `N` times may do so again. -/
def mayUpdate (N : Nat) : Bool := ¬N + 1 > 2 ^ 48 - 1

/-- 4.7.3: the KeyUpdates that a receiver with `N` updates of its own sends before its next Application Data record. -/
def PermittedUpdateReply (request_update : KeyUpdateRequest) (N : Nat) (sent : List KeyUpdateRequest) : Prop :=
  request_update = .update_requested ∧ mayUpdate N → .update_not_requested ∈ sent

/-- 4.7.3: the KeyUpdates that a sender sends until it receives the next one from the peer. -/
def PermittedUpdateRequests (sent : List KeyUpdateRequest) : Prop := sent.count .update_requested ≤ 1

/-! ## 4.3.9 to 4.3.11 Pre-shared keys -/

/-- 2.2: a ClientHello, and whether it offers resumption via a PSK. -/
def RecommendedKeyShare (m : ClientHello) (resumption : Bool) : Prop := resumption → Has m.extensions .key_share

/-- 4.2.2: `indicates` tells the cipher suites that indicate a Hash associated with the PSK. -/
def RecommendedPskSuites (m : ClientHello) (indicates : Vector Byte 2 → Bool) : Prop :=
  Has m.extensions .pre_shared_key → m.cipher_suites.any indicates

/-- 4.3.9. -/
abbrev PskKeyExchangeMode := uint8

namespace PskKeyExchangeMode
def psk_ke : PskKeyExchangeMode := 0
def psk_dhe_ke : PskKeyExchangeMode := 1
end PskKeyExchangeMode

def PskKeyExchangeModes.read : Reader (List PskKeyExchangeMode) := vector (number 1) 1 255

/-- 4.3.9, 4.3.11: the mode of a ServerHello that accepts a PSK is one that the client listed (illegal_parameter). -/
def PermittedMode (m : ServerHello) (ke_modes : List PskKeyExchangeMode) : Prop :=
  (if Has m.extensions .key_share then .psk_dhe_ke else .psk_ke) ∈ ke_modes

/-- 4.3.9, 4.3.10. -/
def PermittedPskExtensions (m : ClientHello) : Prop :=
  (Has m.extensions .pre_shared_key → Has m.extensions .psk_key_exchange_modes) ∧
    (Has m.extensions .early_data → Has m.extensions .pre_shared_key)

/-- 4.3.10: `max_early_data_size`, where `none` is `Empty`. -/
def EarlyDataIndication.read : Carrier → Reader (Option uint32)
  | .NST => some <$> number 4
  | .CH | .EE => pure none
  | _ => failure

/-- 4.3.10: a ClientHello, and whether early data is allowed for the PSK in use. -/
def PermittedEarlyOffer (m : ClientHello) (allowed : Bool) : Prop := Has m.extensions .early_data → allowed

/-- 4.3.10: the values that a server compares, where `none` is no ALPN protocol. -/
structure EarlyParameters where
  version : ProtocolVersion
  cipher_suite : Vector Byte 2
  protocol : Option Bytes

/-- 4.3.10: early data that an implementation resends automatically, with the ALPN protocol of the negotiated
connection and that of the early data. -/
def PermittedResend (negotiated early : Option Bytes) : Prop := negotiated = early

/-- 4.3.11. -/
structure PskIdentity where
  identity : Opaque 1 (2 ^ 16 - 1)
  obfuscated_ticket_age : uint32

def PskIdentity.read : Reader PskIdentity := do return ⟨← Opaque.read _ _, ← number 4⟩

/-- 4.3.11. -/
def RecommendedTicketAge (i : PskIdentity) : PskKind → Prop
  | .external => i.obfuscated_ticket_age = 0
  | .resumption => True

structure OfferedPsks where
  identities : List PskIdentity
  binders : List (Opaque 32 255)

def OfferedPsks.read : Reader OfferedPsks := do
  return ⟨← vector PskIdentity.read 7 (2 ^ 16 - 1), ← vector (Opaque.read 32 255) 33 (2 ^ 16 - 1)⟩

/-- 4.3.11: the extension in an encoded ClientHello, in which it has to be the last (illegal_parameter). -/
def offeredPsks (M : Bytes) : Option OfferedPsks := do
  let last ← (← Handshake.select .client_hello ClientHello.read M).extensions.getLast?
  if last.extension_type = .pre_shared_key then decode OfferedPsks.read last.extension_data else none

/-- 4.3, 4.3.11: the place of the extension (illegal_parameter). -/
def PermittedPskPlace (m : ClientHello) : Prop := ¬Has m.extensions.dropLast .pre_shared_key

/-- 4.3.11: one binder for each identity. -/
def PermittedBinders (psks : OfferedPsks) : Prop := psks.binders.length = psks.identities.length

/-- 4.3.11: `entry` gives `PskBinderEntry` for the PSK with an identity. -/
def PermittedBinderValues (psks : OfferedPsks) (entry : Bytes → Bytes) : Prop :=
  psks.binders.map (·.val) = psks.identities.map (entry ·.identity)

section
variable (offered earlier : List PskIdentity) (compatible : Bytes → Bool)

/-- 4.2.2: the identities in the ClientHello after a HelloRetryRequest, and those in the first. `compatible` tells the
PSKs that are associated with the hash of the indicated cipher suite. -/
def PermittedRetryPsks : Prop :=
  (offered.map (·.identity)).Sublist (earlier.map (·.identity)) ∧
    ∀ i ∈ earlier, compatible i.identity → i.identity ∈ offered.map (·.identity)

/-- 4.2.4. -/
def RecommendedRetryPsks : Prop := ∀ i ∈ offered, compatible i.identity

end

/-- 4.3.10, 4.3.11: the identity of the PSK that is used to encrypt the early data. -/
def PermittedEarlyIdentity (psks : OfferedPsks) (identity : Opaque 1 (2 ^ 16 - 1)) : Prop :=
  psks.identities.head?.map (·.identity) = some identity

/-- 4.3.11: the extension in a ServerHello. -/
def selected_identity (m : ServerHello) : Option uint16 := do decode (number 2) (← dataOf m.extensions .pre_shared_key)

/-- 4.3.10, 4.3.11: the checks of a client on the selected identity, where `encrypted` has the server's
EncryptedExtensions (illegal_parameter). -/
def PermittedIdentity (psks : OfferedPsks) (selected_identity : uint16) (encrypted : List Extension) : Prop :=
  selected_identity.toNat < psks.identities.length ∧ (Has encrypted .early_data → selected_identity = 0)

/-- 4.3.10: a server accepts early data in `encrypted`, its EncryptedExtensions, with the values that it has selected
and those associated with the PSK. -/
def PermittedAcceptance (m : ServerHello) (encrypted : List Extension) (selected associated : EarlyParameters) : Prop :=
  Has encrypted .early_data → selected_identity m = some 0 ∧ selected = associated

/-- 4.3.10: for a PSK provisioned via NewSessionTicket, `clients_ticket_age` for the selected identity and the time
since the ticket was issued, in milliseconds. -/
def RecommendedFreshness (encrypted : List Extension) (age : uint32) (elapsed tolerance : Nat) : Prop :=
  Has encrypted .early_data → age.toNat ≤ elapsed + tolerance ∧ elapsed ≤ age.toNat + tolerance

/-- 4.3.11, 4.7.1: `indicates` tells the cipher suites that indicate a Hash associated with the selected PSK
(illegal_parameter). -/
def PermittedPskSuite (m : ServerHello) (indicates : Vector Byte 2 → Bool) : Prop :=
  Has m.extensions .pre_shared_key → indicates m.cipher_suite

/-- 4.3.11.1, 4.7.1: a client may use a ticket with this lifetime in seconds at this age in milliseconds. -/
def usable (ticket_lifetime : uint32) (age : Nat) : Bool :=
  ticket_lifetime ≠ 0 ∧ ¬age > 1000 * ticket_lifetime.toNat ∧ ¬age > 1000 * 604800

/-- 4.3.11.1, for the age in milliseconds. -/
def obfuscated_ticket_age (age ticket_age_add : uint32) : uint32 := age + ticket_age_add

/-- 4.3.11, 4.3.11.1: the identity for a ticket of this age. -/
def NewSessionTicket.identity (m : NewSessionTicket) (age : uint32) : PskIdentity :=
  ⟨m.ticket, obfuscated_ticket_age age m.ticket_age_add⟩

/-- 4.3.11.2: the binders list takes its length field, and a length field and the contents for each binder. -/
def Truncate (ClientHello : Bytes) : Option Bytes := do
  let binders := 2 + ((← offeredPsks ClientHello).binders.map (1 + ·.val.length)).sum
  return first (ClientHello.length - binders) ClientHello

/-- 4.3.11.2: `Hash` is associated with the PSK, and `Negotiated` hashes ClientHello1 after a HelloRetryRequest.
`earlier` is empty or has these two messages. -/
def PskBinderEntry (Hash Negotiated : Standards.Hash) [SuiteHash Hash] [SuiteHash Negotiated] (binder_key : Secret Hash)
    (earlier : List Bytes) (truncated : Bytes)
    (h : Fits Hash (earlier ++ [truncated]) ∧ Fits Negotiated (earlier ++ [truncated]) := by bound) :
    Vector Byte Hash.L :=
  have := Hash.sizes
  have := length_transcript Negotiated (earlier ++ [truncated]) h.2
  HMAC Hash (finished_key Hash binder_key) (Hash (transcript Negotiated (earlier ++ [truncated]) h.2) (by omega))

theorem length_Truncate {ClientHello truncated : Bytes} (h : Truncate ClientHello = some truncated) :
    truncated.length ≤ ClientHello.length := by
  simp only [Truncate, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h; simp

/-- 4.3.11: the server validates the binder of the selected PSK, whose hash function is that of the cipher suite.
`false` aborts the handshake. -/
def validBinder (Hash : Standards.Hash) [SuiteHash Hash] (binder_key : Secret Hash) (earlier : List Bytes)
    (ClientHello : Bytes) (selected_identity : uint16) (h : Fits Hash (earlier ++ [ClientHello]) := by bound) : Bool :=
  match e : Truncate ClientHello, offeredPsks ClientHello with
  | some truncated, some psks =>
    have := length_Truncate e
    let expected := PskBinderEntry Hash Hash binder_key earlier truncated (by simp [Fits] at *; omega)
    psks.binders[selected_identity.toNat]?.any (·.val = expected.toList)
  | _, _ => false

/-! ## 5 Record protocol -/

/-- 5.1. -/
abbrev ContentType := uint8

namespace ContentType
def invalid : ContentType := 0
def change_cipher_spec : ContentType := 20
def alert : ContentType := 21
def handshake : ContentType := 22
def application_data : ContentType := 23
end ContentType

/-- 5: the type of a record that is sent, and the types that extensions have negotiated. -/
def PermittedContentType (type : ContentType) (negotiated : List ContentType) : Prop :=
  type ∈ [.handshake, .application_data, .alert, .change_cipher_spec] ∨ type ∈ negotiated

/-- 5.1: `length` is the length field of `fragment`. A longer fragment is record_overflow. -/
structure TLSPlaintext where
  type : ContentType
  legacy_record_version : ProtocolVersion := 0x0303
  fragment : Opaque 0 (2 ^ 14)

def TLSPlaintext.encode (P : TLSPlaintext) : Bytes :=
  [P.type] ++ (bytesBE (n := 2) P.legacy_record_version).toList ++ P.fragment.encode
def TLSPlaintext.read : Reader TLSPlaintext := do return ⟨← number 1, ← number 2, ← Opaque.read _ _⟩

/-- 5.1: the version of a record that is sent, where `initial` says that it has an initial ClientHello. -/
def PermittedRecordVersion (P : TLSPlaintext) (initial : Bool) : Prop :=
  P.legacy_record_version = 0x0303 ∨ (initial ∧ P.legacy_record_version = 0x0301)

def RecommendedRecordVersion (P : TLSPlaintext) (initial : Bool) : Prop := initial → P.legacy_record_version = 0x0301

/-- 5, 5.1: the fragment of a record. One Alert (6) has two bytes. -/
def PermittedFragment (P : TLSPlaintext) : Prop :=
  (P.type = .change_cipher_spec → P.fragment.val = [0x01]) ∧ (P.type = .handshake → P.fragment.val.length ≠ 0) ∧
    (P.type = .alert → P.fragment.val.length = 2)

/-- 5.1: before a record of another type, the handshake records have whole messages. -/
def PermittedInterleaving (records : List TLSPlaintext) : Prop :=
  ∀ j : Fin records.length, records[j].type ≠ .handshake →
    (elements Handshake.read (((first j records).toList.filter (·.type = .handshake)).flatMap (·.fragment))).isSome

/-- 5.1: the messages that can immediately precede a key change. -/
def beforeKeyChange : List HandshakeType := [.client_hello, .end_of_early_data, .server_hello, .finished, .key_update]

/-- 5.1: such a message ends where one of the fragments that carry the messages ends (unexpected_message). -/
def PermittedAlignment (messages : List Handshake) (fragments : List Bytes) : Prop :=
  ∀ i : Fin messages.length, messages[i].msg_type ∈ beforeKeyChange → ∃ j : Fin fragments.length,
    (first (j + 1) fragments).toList.flatten = (first (i + 1) messages).toList.flatMap (·.encode)

/-- 5.1: a record that is written to the wire unprotected. -/
def PermittedUnprotected (P : TLSPlaintext) : Prop := P.type ≠ .application_data

/-- 5.2. -/
structure TLSInnerPlaintext where
  content : Bytes
  type : ContentType
  length_of_padding : Nat

def TLSInnerPlaintext.encode (I : TLSInnerPlaintext) : Bytes :=
  I.content ++ [I.type] ++ .replicate I.length_of_padding 0

/-- 4.7.1: the bytes that count towards `max_early_data_size`. -/
def earlyDataBytes (records : List TLSInnerPlaintext) : Nat :=
  ((records.filter (·.type = .application_data)).map (·.content.length)).sum

/-- 5.4: the scan from the end. -/
def TLSInnerPlaintext.scan (cleartext : Bytes) : Option TLSInnerPlaintext :=
  match cleartext.reverse.dropWhile (· = 0) with
  | type :: content => some ⟨content.reverse, type, (cleartext.reverse.takeWhile (· = 0)).length⟩
  | [] => none -- unexpected_message

/-- 5.2: `length` is the length field of `encrypted_record`. A longer record is record_overflow. -/
structure TLSCiphertext where
  opaque_type : ContentType := .application_data
  legacy_record_version : ProtocolVersion := 0x0303
  encrypted_record : Opaque 0 (2 ^ 14 + 256)

def TLSCiphertext.encode (C : TLSCiphertext) : Bytes :=
  [C.opaque_type] ++ (bytesBE (n := 2) C.legacy_record_version).toList ++ C.encrypted_record.encode
def TLSCiphertext.read : Reader TLSCiphertext := do return ⟨← number 1, ← number 2, ← Opaque.read _ _⟩

/-- 5.2. -/
def additional_data (opaque_type : ContentType) (legacy_record_version : ProtocolVersion) (length : Nat)
    (h : length ≤ 2 ^ 14 + 256 := by bound) : Vector Byte 5 :=
  #v[opaque_type] ++ bytesBE (n := 2) legacy_record_version ++ bytesBE (n := 2) (.ofNatLT length (by omega))

/-- 5, 5.4: a record of this type may be protected with content of this length. -/
abbrev Protectable (type : ContentType) (length : Nat) : Prop :=
  type ≠ .change_cipher_spec ∧ (type = .handshake ∨ type = .alert → length ≠ 0)

/-- 5.3: the sequence number of the next record under the same key, where `none` is a wrap. -/
def successor (sequence_number : uint64) : Option uint64 :=
  if h : sequence_number.toNat + 1 < 2 ^ 64 then some (.ofNatLT _ h) else none

/-- 5.3: the sequence numbers of the records under one key, in order. -/
def PermittedSequenceNumbers (sequence_numbers : List uint64) : Prop :=
  sequence_numbers.map (·.toNat) = List.range sequence_numbers.length

section
variable (X : AEAD) [SuiteAEAD X]

/-- 5.3. -/
def nonce (write_iv : Vector Byte (iv_length X)) (sequence_number : uint64) : Vector Byte (iv_length X) :=
  -- 1.
  let padded := Vector.replicate (iv_length X - 8) (0 : Byte) ++ bytesBE (n := 8) sequence_number
  -- 2.
  padded.cast (by unfold iv_length; omega) ^^^ write_iv

theorem iv_length_admissible : X.N_MIN ≤ iv_length X ∧ iv_length X ≤ X.N_MAX := by
  have := X.sizes; have := SuiteAEAD.nonce (X := X); unfold iv_length; omega

/-- 5.2, 5.4. -/
def protect (write_key : Vector Byte X.K_LEN) (write_iv : Vector Byte (iv_length X)) (sequence_number : uint64)
    (P : TLSPlaintext) (length_of_padding : Nat := 0)
    (h : P.type ≠ .invalid ∧ Protectable P.type P.fragment.val.length ∧
      P.fragment.val.length + 1 + length_of_padding ≤ 2 ^ 14 + 1 := by bound) : TLSCiphertext :=
  let plaintext := TLSInnerPlaintext.encode ⟨P.fragment, P.type, length_of_padding⟩
  have : plaintext.length ≤ 2 ^ 14 + 1 := by simp [plaintext, TLSInnerPlaintext.encode]; omega
  have := SuiteAEAD.expansion (X := X) plaintext.length
  have := SuiteAEAD.sizes (X := X)
  have := iv_length_admissible X
  let additional_data := additional_data .application_data 0x0303 (X.C_LEN plaintext.length)
  let AEADEncrypted := X.encrypt write_key (nonce X write_iv sequence_number) plaintext additional_data
  { encrypted_record := ⟨AEADEncrypted, by bound⟩ }

/-- 5.2, 5.4. -/
def deprotect (peer_write_key : Vector Byte X.K_LEN) (peer_write_iv : Vector Byte (iv_length X))
    (sequence_number : uint64) (C : TLSCiphertext) : Option TLSPlaintext := do
  if C.opaque_type ≠ .application_data then none else -- unexpected_message
  let additional_data :=
    additional_data C.opaque_type C.legacy_record_version C.encrypted_record.val.length C.encrypted_record.2.2
  -- bad_record_mac
  let plaintext ← X.tryDecrypt peer_write_key (nonce X peer_write_iv sequence_number) additional_data C.encrypted_record
  let I ← TLSInnerPlaintext.scan plaintext
  if ¬Protectable I.type I.content.length then none else -- unexpected_message
  if h : I.content.length > 2 ^ 14 then none else -- record_overflow
  return ⟨I.type, C.legacy_record_version, I.content, by omega⟩

end

/-- 5.5: at most 2^24.5 full-size records. -/
def withinLimitGCM (records : Nat) : Bool := records ^ 2 ≤ 2 ^ 49

/-! ## 6 Alert protocol -/

/-- 6. -/
abbrev AlertLevel := uint8

namespace AlertLevel
def warning : AlertLevel := 1
def fatal : AlertLevel := 2
end AlertLevel

abbrev AlertDescription := uint8

namespace AlertDescription
def close_notify : AlertDescription := 0
def unexpected_message : AlertDescription := 10
def bad_record_mac : AlertDescription := 20
def record_overflow : AlertDescription := 22
def handshake_failure : AlertDescription := 40
def bad_certificate : AlertDescription := 42
def unsupported_certificate : AlertDescription := 43
def certificate_revoked : AlertDescription := 44
def certificate_expired : AlertDescription := 45
def certificate_unknown : AlertDescription := 46
def illegal_parameter : AlertDescription := 47
def unknown_ca : AlertDescription := 48
def access_denied : AlertDescription := 49
def decode_error : AlertDescription := 50
def decrypt_error : AlertDescription := 51
def protocol_version : AlertDescription := 70
def insufficient_security : AlertDescription := 71
def internal_error : AlertDescription := 80
def inappropriate_fallback : AlertDescription := 86
def user_canceled : AlertDescription := 90
def missing_extension : AlertDescription := 109
def unsupported_extension : AlertDescription := 110
def unrecognized_name : AlertDescription := 112
def bad_certificate_status_response : AlertDescription := 113
def unknown_psk_identity : AlertDescription := 115
def certificate_required : AlertDescription := 116
def general_error : AlertDescription := 117
def no_application_protocol : AlertDescription := 120
end AlertDescription

structure Alert where
  level : AlertLevel
  description : AlertDescription

def Alert.encode (a : Alert) : Bytes := [a.level, a.description]
def Alert.read : Reader Alert := do return ⟨← number 1, ← number 1⟩

/-- 6: every alert but the closure alerts of 6.1, regardless of its level. -/
def Alert.isError (a : Alert) : Bool := a.description ∉ [.close_notify, .user_canceled]

/-- 6, 6.1: the level of an alert that is sent. -/
def PermittedLevel (a : Alert) : Prop :=
  (a.isError → a.level = .fatal) ∧ (a.description = .close_notify → a.level = .warning)

/-- 6.1: the alerts that a party has sent, in order, when it closes its write side. -/
def PermittedClosure (sent : List Alert) : Prop :=
  .user_canceled ∉ (sent.map (·.description)).reverse.takeWhile (· ≠ .close_notify) ∧
    ∃ a ∈ sent, a.description = .close_notify ∨ a.isError

/-- 6.2: the messages whose extensions have to be offered first (unsupported_extension). -/
def responseMessages : List Carrier := [.SH, .HRR, .EE, .CT]

/-- B.2: the values that are listed as "_RESERVED". -/
def reservedAlerts : List AlertDescription := [21, 30, 41, 60, 100, 111, 114]

/-- B: an alert that is sent. -/
def PermittedAlert (a : Alert) : Prop := a.description ∉ reservedAlerts

/-! ## 8 0-RTT and anti-replay -/

/-- 8: the ClientHello messages for which an instance of a server accepts 0-RTT. -/
def PermittedReplays (accepted : List Bytes) : Prop := accepted.Nodup

/-- 8: the same, in one list for each instance. -/
def RecommendedReplays (accepted : List (List Bytes)) : Prop := accepted.flatten.Nodup

/-- 8.1: the outstanding tickets after `ticket` is provided, where `none` is a full handshake. -/
def useTicket (outstanding : List (Opaque 1 (2 ^ 16 - 1))) (ticket : Opaque 1 (2 ^ 16 - 1)) :
    Option (List (Opaque 1 (2 ^ 16 - 1))) :=
  if ticket ∈ outstanding then some (outstanding.filter (· ≠ ticket)) else none

/-- 8.2: the first and the last time in the recording window. -/
abbrev Window := Nat × Nat

/-- 8.2: whether 0-RTT is accepted, and the storage keys after it. `abort` is the choice of the server for a match. -/
def recordClientHello (binder : Bool) (expected_arrival_time : Nat) (window : Window) (recorded : List Bytes)
    (key : Bytes) (abort : Bool) : Option (Bool × List Bytes) :=
  if ¬binder then none
  else if expected_arrival_time < window.1 ∨ expected_arrival_time > window.2 then some (false, recorded)
  else if key ∈ recorded then if abort then none else some (false, recorded) -- illegal_parameter
  else some (true, key :: recorded)

/-- 8.2: the sections of a ClientHello that the selected binder validates, from which the storage key is derived. -/
def validatedSections (ClientHello : Bytes) (selected_identity : uint16) : Option (Bytes × Opaque 32 255) := do
  return (← Truncate ClientHello, ← (← offeredPsks ClientHello).binders[selected_identity.toNat]?)

/-- 8.2: the window of a server that accepts 0-RTT. -/
def RecommendedWindow (window : Window) (startup : Nat) : Prop := startup < window.1

/-- 4.3.10, 8.3. -/
def clients_ticket_age (obfuscated_ticket_age ticket_age_add : uint32) : uint32 := obfuscated_ticket_age - ticket_age_add

/-- 8.3, in milliseconds. -/
def adjusted_creation_time (creation_time estimated_RTT : Nat) : Nat := creation_time + estimated_RTT
def expected_arrival_time (adjusted_creation_time : Nat) (clients_ticket_age : uint32) : Nat :=
  adjusted_creation_time + clients_ticket_age.toNat

/-- 8.3: 0-RTT is not rejected, where the clock may be behind by `early` and ahead by `late`. -/
def timely (expected_arrival_time clock early late : Nat) : Bool :=
  ¬expected_arrival_time > clock + early ∧ ¬clock > expected_arrival_time + late

/-! ## 9 Compliance requirements -/

/-- 9.1: the cipher suites, signature schemes and groups that an application implements. -/
def PermittedSupport (suites : List (Vector Byte 2)) (schemes : List uint16) (groups : List NamedGroup) : Prop :=
  TLS_AES_128_GCM_SHA256.VALUE ∈ suites ∧
    (∀ x ∈ [rsa_pkcs1_sha256.value, rsa_pss_rsae_sha256.value, ecdsa_secp256r1_sha256.value], x ∈ schemes) ∧
    secp256r1.value ∈ groups

def RecommendedSupport (suites : List (Vector Byte 2)) (groups : List NamedGroup) : Prop :=
  (∀ x ∈ [TLS_AES_256_GCM_SHA384.VALUE, TLS_CHACHA20_POLY1305_SHA256.VALUE], x ∈ suites) ∧ x25519.value ∈ groups

/-- 9.2: the extensions that an application implements. -/
def PermittedExtensionSupport (implemented : List ExtensionType) : Prop :=
  ∀ x ∈ [ExtensionType.supported_versions, .cookie, .signature_algorithms, .signature_algorithms_cert,
    .supported_groups, .key_share, .server_name], x ∈ implemented

/-- 9.2: a ClientHello that has 0x0304 in "supported_versions" (missing_extension). -/
def PermittedClientHello (m : ClientHello) : Prop :=
  (¬Has m.extensions .pre_shared_key → Has m.extensions .signature_algorithms ∧ Has m.extensions .supported_groups) ∧
    (Has m.extensions .supported_groups ↔ Has m.extensions .key_share)

/-- 9.3: the parameters of one kind that a ClientHello advertises. -/
def PermittedAdvertisement {α : Type} (advertised supported GREASE : List α) : Prop :=
  ∀ x ∈ advertised, x ∉ GREASE → x ∈ supported

/-! ## 11 IANA considerations -/

/-- 11: the values that are reserved for Private Use. -/
def privateSuite (x : Vector Byte 2) : Bool := x[0] = 255
def privateExtension (x : ExtensionType) : Bool := x >>> 8 = 255
def privateScheme (x : uint16) : Bool := x >>> 8 = 254 ∨ x >>> 8 = 255
def privateMode (x : PskKeyExchangeMode) : Bool := x = 254 ∨ x = 255

/-- 11: the signature schemes that are reserved for backward compatibility. -/
def reservedForCompatibility (allocated : List uint16) (x : uint16) : Bool :=
  (x >>> 8 ≤ 6 ∨ x &&& 0xFF ≤ 3) ∧ x ∉ allocated

/-- 11: the values that the registries mark as "Recommended". -/
def markedExtensions : List ExtensionType := [.key_share, .pre_shared_key, .psk_key_exchange_modes, .early_data,
  .cookie, .supported_versions, .certificate_authorities, .oid_filters, .post_handshake_auth,
  .signature_algorithms_cert]

def markedSchemes : List uint16 := [ecdsa_secp256r1_sha256.value, ecdsa_secp384r1_sha384.value,
  rsa_pss_rsae_sha256.value, rsa_pss_rsae_sha384.value, rsa_pss_rsae_sha512.value, rsa_pss_pss_sha256.value,
  rsa_pss_pss_sha384.value, rsa_pss_pss_sha512.value, (ed25519 .multiplied).value]

/-! ## C, E, F Implementation notes, backward compatibility and security properties -/

/-- C.2: the sizes in bits of the keys in a certification path. -/
def RecommendedKeySizes (RSA ECDSA : List Nat) : Prop := (∀ n ∈ RSA, ¬n < 2048) ∧ ∀ n ∈ ECDSA, ¬n < 224

/-- C.3: a signature that is verified after it is made. -/
def SignatureScheme.signVerified (A : SignatureScheme) (key : A.PrivateKey) (publicKey : A.PublicKey)
    (random : A.Randomness) (M : Bytes) (h : M.length < 2 ^ 61 := by bound) : IfEnds (Option Bytes) := do
  let some signature ← A.sign key random M h | return none
  return if A.verify publicKey M signature h then some signature else none

/-- C.4: the tickets that a client offers, in one list for each connection. -/
def RecommendedTicketUse (offered : List (List (Opaque 1 (2 ^ 16 - 1)))) : Prop :=
  offered.Pairwise fun a b => ∀ ticket ∈ a, ticket ∉ b

/-- C.4: the tickets that a server offers for the connections that a client might use, and the new tickets that it
issues with a connection. -/
def RecommendedTicketIssue (offered : List NewSessionTicket) (connections : Nat) (issued : List NewSessionTicket) :
    Prop :=
  connections ≤ offered.length ∧ issued ≠ []

/-- E: the check that a receiver may make. -/
def TLSCiphertext.fixedVersion (C : TLSCiphertext) : Bool := C.legacy_record_version = 0x0303

/-- E: the ServerHello or a later record, under a version from TLS 1.0 to 1.2. -/
def RecommendedEarlierVersion (P : TLSPlaintext) (negotiated : ProtocolVersion) : Prop :=
  0x0301 ≤ negotiated ∧ negotiated ≤ 0x0303 → P.legacy_record_version = negotiated

/-- E.2: the version for a ClientHello without "supported_versions". -/
def earlierVersion (legacy_version : ProtocolVersion) : Option ProtocolVersion :=
  if legacy_version = 0x0303 then some 0x0303 else none -- protocol_version

/-- E.3: a ClientHello, and the version of the ServerHello with which the client goes on. -/
def PermittedEarlyVersion (m : ClientHello) (version : ProtocolVersion) : Prop :=
  Has m.extensions .early_data → ¬version ≤ 0x0303

/-- E.4: a ClientHello, and whether the server sends change_cipher_spec. -/
def PermittedCompatibility (m : ClientHello) (sent : Bool) : Prop := m.legacy_session_id.val ≠ [] → sent

/-- E.5: the strength in bits of a cipher that is offered or negotiated. -/
def PermittedStrength (bits : Nat) : Prop := ¬bits < 112

/-- E.5: the version that is negotiated is none of SSL 2.0, SSL 3.0, TLS 1.0 and TLS 1.1. -/
def PermittedNegotiatedVersion (version : ProtocolVersion) : Prop := ¬version < 0x0303

/-- E.5: the version of a record that is sent, and of one that is accepted. -/
def PermittedLeastVersion (version : ProtocolVersion) : Prop := ¬version < 0x0300
def RecommendedLeastVersion (version : ProtocolVersion) : Prop := ¬version < 0x0300

/-- F.1.1: the length in bytes of an output of HKDF-Expand that has to be collision resistant. -/
def RecommendedOutputLength (Length : Nat) : Prop := 256 ≤ 8 * Length

end Standards.Rfc9846
