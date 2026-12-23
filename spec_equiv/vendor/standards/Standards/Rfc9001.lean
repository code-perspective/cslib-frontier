import Standards.Rfc9846

/-!
# RFC 9001, Using TLS to Secure QUIC (May 2021)

Packet protection and key update. [TLS13] is read as RFC 9846, which obsoletes RFC 8446. `^` and `&` are `^^^` and
`&&&`, a packet is a string of bytes, and a packet that is discarded is `none`.
-/
namespace Standards.Rfc9001
open Fips180 (SHA256.bytes)
open Rfc5116 (AEAD_AES_128_GCM)
open Rfc5869 (HKDF_Extract)
open Rfc9846

/-! ## 2 Notational conventions -/

/-- 2.1, Table 1: the keys of the four encryption levels, and those for Retry packets. -/
inductive Keys
  | Initial | zeroRTT | Handshake | oneRTT | Retry
  deriving DecidableEq

/-- 2.1: the keys that protect application data. -/
def PermittedApplicationData (keys : Keys) : Prop := keys = .zeroRTT ∨ keys = .oneRTT

/-! ## 4 Carrying TLS messages -/

/-- Table 1. -/
inductive PacketType
  | Initial | zeroRTT | Handshake | Retry | VersionNegotiation | ShortHeader

inductive Space
  | Initial | Handshake | ApplicationData

def table1 : PacketType → Option Keys × Option Space
  | .Initial => (some .Initial, some .Initial)
  | .zeroRTT => (some .zeroRTT, some .ApplicationData)
  | .Handshake => (some .Handshake, some .Handshake)
  | .Retry => (some .Retry, none)
  | .VersionNegotiation => (none, none)
  | .ShortHeader => (some .oneRTT, some .ApplicationData)

/-- 4.1.3, 8.3: the keys of a packet with a CRYPTO frame, and the type of what the frame carries. -/
def PermittedCrypto (keys : Keys) (type : ContentType) : Prop :=
  (keys = .Initial ∨ keys = .Handshake ∨ keys = .oneRTT) ∧ type = .handshake

/-- 4.1.3: a CRYPTO frame from a previously installed encryption level, where the data received before in that flow
ends at `received` (PROTOCOL_VIOLATION). -/
def PermittedPreviousLevel (received offset length : Nat) : Prop := ¬offset + length > received

/-- 4.2: the versions of TLS that a client offers, or the one that is negotiated. -/
def PermittedVersions (versions : List ProtocolVersion) : Prop := ∀ x ∈ versions, ¬x < 0x0304

/-- 4.4: a TLS message that a server sends after the handshake (PROTOCOL_VIOLATION). -/
def PermittedPostHandshake (m : Handshake) : Prop := m.msg_type ≠ .certificate_request

/-- 4.6.1, 4.6.2: by the extensions of a NewSessionTicket, a ClientHello or EncryptedExtensions, whether the server is
willing to accept 0-RTT, the client attempts it, or the server accepts it. -/
def indicates0RTT (extensions : List Extension) : Bool := Has extensions .early_data

/-- 4.6.1: the value in the early_data extension of a NewSessionTicket (PROTOCOL_VIOLATION). -/
def PermittedMaxEarlyDataSize (max_early_data_size : uint32) : Prop := max_early_data_size = 0xffffffff

/-- 4.6.2: the EncryptedExtensions of a server, and whether it sent a HelloRetryRequest. -/
def Permitted0RTT (encrypted : List Extension) (retry : Bool) : Prop := retry → ¬indicates0RTT encrypted

/-- 4.8: the QUIC error code of a TLS alert. -/
def cryptoError (AlertDescription : uint8) : Nat := AlertDescription.toNat + 0x0100

/-- 4.8: the type of the frame that has the code. -/
def CONNECTION_CLOSE : Nat := 0x1c

/-- 4.8, 6, 8.1, 8.2: the codes that the text gives, with the names of the alerts. -/
def handshake_failure : Nat := 0x0128
def unexpected_message : Nat := 0x010a
def no_application_protocol : Nat := 0x0178
def missing_extension : Nat := 0x016d

/-! ## 5.4.3, 5.4.4 Header protection algorithms -/

/-- 5.4.1, 5.4.2. -/
structure HeaderProtection where
  key_length : Nat
  sample_length : Nat
  header_protection : (hp_key : Vector Byte key_length) → (sample : Vector Byte sample_length) → Vector Byte 5
  size : key_length ≤ 255 := by decide

/-- 5.4.3. -/
abbrev AES_128_ECB : HeaderProtection where
  key_length := 16
  sample_length := 16
  header_protection hp_key sample := first 5 (Fips197.AES_128 sample hp_key)

abbrev AES_256_ECB : HeaderProtection where
  key_length := 32
  sample_length := 16
  header_protection hp_key sample := first 5 (Fips197.AES_256 sample hp_key)

/-- 5.4.4. -/
abbrev ChaCha20 : HeaderProtection where
  key_length := 32
  sample_length := 16
  header_protection hp_key sample :=
    let counter := (Rfc8439.words (n := 1) (first 4 sample.toList))[0]
    let nonce := first 12 (sample.toList.drop 4)
    Rfc8439.ChaCha20 hp_key counter nonce [0, 0, 0, 0, 0] (by have := counter.isLt; bound)

/-- 5.3: a cipher suite with its header protection scheme. -/
structure Suite extends CipherSuite where
  HP : HeaderProtection
  sizes : 2 ^ 16 ≤ AEAD.P_MAX ∧ 2 ^ 16 ≤ AEAD.A_MAX := by decide

abbrev AES_128_GCM : Suite := { TLS_AES_128_GCM_SHA256 with HP := AES_128_ECB }
abbrev AES_256_GCM : Suite := { TLS_AES_256_GCM_SHA384 with HP := AES_256_ECB }
abbrev CHACHA20_POLY1305 : Suite := { TLS_CHACHA20_POLY1305_SHA256 with HP := ChaCha20 }
abbrev AES_128_CCM : Suite := { TLS_AES_128_CCM_SHA256 with HP := AES_128_ECB }

def suites : List Suite := [AES_128_GCM, AES_256_GCM, CHACHA20_POLY1305, AES_128_CCM]

/-- 5.3: the cipher suite that is negotiated has a header protection scheme. -/
def PermittedCipherSuite (cipher_suite : Vector Byte 2) : Prop := cipher_suite ∈ suites.map (·.VALUE)

/-! ## 5.1, 5.2 Keys -/

section
variable (S : Suite)

/-- 5.1. -/
def key (secret : Secret S.HASH) : Vector Byte S.AEAD.K_LEN :=
  HKDF_Expand_Label S.HASH secret (label "quic key") empty S.AEAD.K_LEN (by
    have := S.AEAD.sizes; have := S.HASH.sizes; omega)

def iv (secret : Secret S.HASH) : Vector Byte (iv_length S.AEAD) :=
  HKDF_Expand_Label S.HASH secret (label "quic iv") empty (iv_length S.AEAD) (by
    have := S.suiteAEAD.sizes; have := S.HASH.sizes; unfold iv_length; omega)

def hp (secret : Secret S.HASH) : Vector Byte S.HP.key_length :=
  HKDF_Expand_Label S.HASH secret (label "quic hp") empty S.HP.key_length (by
    have := S.HP.size; have := S.HASH.sizes; omega)

end

/-- 5.1: the secret that TLS derives for the packets of a sender. -/
def trafficSecret {Hash : Hash} (T : TrafficSecrets Hash) : Keys → Sender → Option (Secret Hash)
  | .zeroRTT, .client => T.client_early_traffic_secret
  | .Handshake, sender => T.handshake_traffic_secret sender
  | .oneRTT, sender => T.application_traffic_secret_0 sender
  | _, _ => none

/-- 5.2. -/
abbrev ConnectionID := Opaque 0 20

def initial_salt : Vector Byte 20 := bytesBE (n := 20) 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a

def initial_secret (client_dst_connection_id : ConnectionID) : Secret SHA256.bytes :=
  HKDF_Extract SHA256.bytes initial_salt client_dst_connection_id (by have := client_dst_connection_id.2; bound)

def client_initial_secret (initial_secret : Secret SHA256.bytes) : Secret SHA256.bytes :=
  HKDF_Expand_Label SHA256.bytes initial_secret (label "client in") empty SHA256.bytes.L

def server_initial_secret (initial_secret : Secret SHA256.bytes) : Secret SHA256.bytes :=
  HKDF_Expand_Label SHA256.bytes initial_secret (label "server in") empty SHA256.bytes.L

/-- 5.2: the Destination Connection ID of the client's first Initial packet, and the one that the server selects in a
Retry packet. -/
def initialConnectionID (first : ConnectionID) : (retry : Option ConnectionID) → ConnectionID
  | none => first
  | some selected => selected

/-- 5, 5.4.1: the algorithms that protect Initial packets. -/
abbrev initialSuite : Suite := AES_128_GCM

/-! ## 5.3 AEAD usage -/

/-- 5.3. -/
abbrev PacketNumber := BitVec 62

section
variable (S : Suite)

def nonce (iv : Vector Byte (iv_length S.AEAD)) (pn : PacketNumber) : Vector Byte (iv_length S.AEAD) :=
  let padded : BitVec (8 * iv_length S.AEAD) := pn.setWidth' (by unfold iv_length; omega)
  bytesBE padded ^^^ iv

/-- 5.3: `header` ends with the unprotected packet number. -/
def encrypt (key : Vector Byte S.AEAD.K_LEN) (iv : Vector Byte (iv_length S.AEAD)) (pn : PacketNumber)
    (header payload : Bytes) (h : header.length + payload.length ≤ 2 ^ 16 := by bound) :
    Vector Byte (S.AEAD.C_LEN payload.length) :=
  have := S.sizes
  have := iv_length_admissible S.AEAD
  S.AEAD.encrypt key (nonce S iv pn) payload header

def decrypt (key : Vector Byte S.AEAD.K_LEN) (iv : Vector Byte (iv_length S.AEAD)) (pn : PacketNumber)
    (header ciphertext : Bytes) : Option Bytes :=
  S.AEAD.tryDecrypt key (nonce S iv pn) header ciphertext

end

/-! ## 5.4 Header protection -/

/-- 5.4.2. -/
def pn_offset.short (connection_id : Bytes) : Nat := 1 + connection_id.length

/-- 5.4.2: the lengths are given as they are encoded, and only an Initial packet has a token. -/
def pn_offset.long (destination_connection_id source_connection_id payload_length : Bytes)
    (initial : Option (Bytes × Bytes)) : Nat := Id.run do
  let mut pn_offset := 7 + destination_connection_id.length + source_connection_id.length + payload_length.length
  if let some (token_length, token) := initial then
    pn_offset := pn_offset + (token_length.length + token.length)
  return pn_offset

variable {n : Nat}

/-- 5.4.2: the packet is long enough to contain a complete sample. -/
abbrev Sampled (n pn_offset sample_length : Nat) : Prop := pn_offset + 4 + sample_length ≤ n

def sample (packet : Vector Byte n) (pn_offset sample_length : Nat)
    (h : Sampled n pn_offset sample_length := by bound) : Vector Byte sample_length :=
  let sample_offset := pn_offset + 4
  first sample_length (packet.toList.drop sample_offset)

/-- Figure 6. -/
def pn_length (firstByte : Byte) : Nat := (firstByte &&& 0x03).toNat + 1

theorem pn_length_le (firstByte : Byte) : pn_length firstByte ≤ 4 := by
  have : (firstByte &&& 0x03).toNat ≤ 3 := Nat.and_le_right
  unfold pn_length; omega

def maskFirstByte (firstByte mask0 : Byte) : Byte :=
  if firstByte &&& 0x80 = 0x80 then firstByte ^^^ (mask0 &&& 0x0f) else firstByte ^^^ (mask0 &&& 0x1f)

def maskPacketNumber (packet : Vector Byte n) (mask : Vector Byte 5) (pn_offset pn_length : Nat)
    (h : pn_length ≤ 4 ∧ pn_offset + pn_length ≤ n := by bound) : Vector Byte n := Id.run do
  let mut packet := packet
  for i in List.finRange pn_length do
    packet := packet.set (pn_offset + i) (packet[pn_offset + i.val] ^^^ mask[1 + i.val])
  return packet

section
variable (HP : HeaderProtection) (hp_key : Vector Byte HP.key_length) (packet : Vector Byte n) (pn_offset : Nat)

def applyHeaderProtection (h : Sampled n pn_offset HP.sample_length := by bound) : Vector Byte n :=
  let mask := HP.header_protection hp_key (sample packet pn_offset HP.sample_length)
  have := pn_length_le packet[0]
  let pn_length := pn_length packet[0]
  let packet := packet.set 0 (maskFirstByte packet[0] mask[0])
  maskPacketNumber packet mask pn_offset pn_length

/-- 5.4.1: `pn_length` is determined after the first byte is unmasked. -/
def removeHeaderProtection (h : Sampled n pn_offset HP.sample_length := by bound) : Vector Byte n :=
  let mask := HP.header_protection hp_key (sample packet pn_offset HP.sample_length)
  let packet := packet.set 0 (maskFirstByte packet[0] mask[0])
  have := pn_length_le packet[0]
  let pn_length := pn_length packet[0]
  maskPacketNumber packet mask pn_offset pn_length

end

/-- 5.3, from A.3 of RFC 9000: the reconstructed packet number. `expected_pn` is one more than the largest number
that has been processed, and 0 if there is none. -/
def DecodePacketNumber (expected_pn truncated_pn pn_nbits : Nat) : Nat :=
  let pn_win : Nat := 1 <<< pn_nbits
  let pn_hwin : Nat := pn_win / 2
  let pn_mask := pn_win - 1
  let candidate_pn := (expected_pn - (expected_pn &&& pn_mask)) ||| truncated_pn
  if (candidate_pn : Int) ≤ expected_pn - pn_hwin ∧ (candidate_pn : Int) < (1 <<< 62 : Nat) - pn_win then
    candidate_pn + pn_win
  else if candidate_pn > expected_pn + pn_hwin ∧ candidate_pn ≥ pn_win then candidate_pn - pn_win
  else candidate_pn

section
variable (S : Suite) (key : Vector Byte S.AEAD.K_LEN) (iv : Vector Byte (iv_length S.AEAD))
  (hp_key : Vector Byte S.HP.key_length)

/-- 5.3, 5.4.1, 5.4.2: `header` ends with the Packet Number field, which starts at `pn_offset` and has the least
significant bits of `pn`. -/
def protect (pn : PacketNumber) (header payload : Bytes) (pn_offset : Nat)
    (h : header.length + payload.length ≤ 2 ^ 16 ∧
      Sampled (header.length + S.AEAD.C_LEN payload.length) pn_offset S.HP.sample_length ∧
      header.head?.any (header.length = pn_offset + pn_length ·) ∧
      natOfBytesBE (header.drop pn_offset) = pn.toNat % 2 ^ (8 * (header.length - pn_offset)) := by bound) :
    Vector Byte (header.length + S.AEAD.C_LEN payload.length) :=
  let packet := first header.length header ++ encrypt S key iv pn header payload h.1
  applyHeaderProtection S.HP hp_key packet pn_offset h.2.1

/-- 5.3, 5.4.1, 5.4.2: the packet number, the header and the payload. -/
def unprotect (expected_pn : Nat) (packet : Bytes) (pn_offset : Nat) : Option (PacketNumber × Bytes × Bytes) := do
  if h : ¬Sampled packet.length pn_offset S.HP.sample_length then none else
  let packet := removeHeaderProtection S.HP hp_key (first packet.length packet) pn_offset
  have := pn_length_le packet[0]
  let pn_length := pn_length packet[0]
  let header := first (pn_offset + pn_length) packet.toList
  let truncated_pn := natOfBytesBE (header.toList.drop pn_offset)
  let pn := DecodePacketNumber expected_pn truncated_pn (8 * pn_length)
  if h : ¬pn < 2 ^ 62 then none else
  let pn := .ofNatLT pn (by omega)
  return (pn, header, ← decrypt S key iv pn header (packet.toList.drop (pn_offset + pn_length)))

end

/-! ## 5.6, 5.7 Use of keys -/

/-- 5.6: the keys with which an endpoint protects a packet. `installed` says whether it has installed 1-RTT keys. -/
def PermittedSending (keys : Keys) (installed : Bool) : Sender → Prop
  | .client => installed → keys ≠ .zeroRTT
  | .server => keys ≠ .zeroRTT

/-- 5.6: the same for a client, and whether it has an indication that 0-RTT data has been rejected. -/
def RecommendedSending (keys : Keys) (rejected : Bool) : Prop := rejected → keys ≠ .zeroRTT

/-- 4.6.2, 5.6, 5.7: the keys of a packet that an endpoint decrypts and processes, whether 0-RTT is rejected, and
whether the handshake is complete. -/
def PermittedReceiving (keys : Keys) (rejected complete : Bool) : (receiver : Sender) → Prop
  | .client => keys ≠ .zeroRTT ∧ (keys = .oneRTT → complete)
  | .server => (rejected → keys ≠ .zeroRTT) ∧ (keys = .oneRTT → complete)

/-! ## 5.8 Retry packet integrity -/

/-- 5.8. -/
def retryKey : Vector Byte 16 := bytesBE (n := 16) 0xbe0c690b9f66575a1d766b54e368c84e
def retryNonce : Vector Byte 12 := bytesBE (n := 12) 0x461599d35d632bf2239825bb
def retrySecret : Secret SHA256.bytes :=
  bytesBE (n := 32) 0xd9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e

/-- Figure 8: `retry` is the Retry packet without its tag. -/
def retryPseudoPacket (ODCID : ConnectionID) (retry : Bytes) : Bytes :=
  [.ofNatLT ODCID.val.length (by have := ODCID.2; omega)] ++ ODCID.val ++ retry

/-- 5.8. -/
def retryIntegrityTag (ODCID : ConnectionID) (retry : Bytes) (h : retry.length ≤ 2 ^ 16 := by bound) : Vector Byte 16 :=
  AEAD_AES_128_GCM.encrypt retryKey retryNonce [] (retryPseudoPacket ODCID retry) (by
    have := ODCID.2; simp [retryPseudoPacket]; omega)

/-- 5.8: the transmitted packet ends with its tag. -/
def validRetry (ODCID : ConnectionID) (packet : Bytes) (h : packet.length ≤ 2 ^ 16 := by bound) : Bool :=
  if _ : packet.length < 16 then false else
  let retry := first (packet.length - 16) packet
  packet.drop (packet.length - 16) = retryIntegrityTag ODCID retry

/-! ## 6 Key update -/

/-- 6: the Key Phase bit after `n` key updates. -/
def keyPhase : Nat → Bool
  | 0 => 0
  | n + 1 => !keyPhase n

/-- 6, Figure 7: the unprotected first byte of a short header after `n` key updates. -/
def PermittedKeyPhase (firstByte : Byte) (n : Nat) : Prop := firstByte[2] = keyPhase n

/-- 6, 8.3: a TLS message that is sent. -/
def PermittedMessage (m : Handshake) : Prop := m.msg_type ≠ .key_update ∧ m.msg_type ≠ .end_of_early_data

/-- 6.1: `secret_<n>`. -/
def secret (Hash : Hash) [SuiteHash Hash] (secret_0 : Secret Hash) : (n : Nat) → Secret Hash
  | 0 => secret_0
  | n + 1 => HKDF_Expand_Label Hash (secret Hash secret_0 n) (label "quic ku") empty Hash.L

/-- 5.4, 6.1: the key, the IV and the header protection key after `n` key updates. -/
def keys (S : Suite) (secret_0 : Secret S.HASH) (n : Nat) :
    Vector Byte S.AEAD.K_LEN × Vector Byte (iv_length S.AEAD) × Vector Byte S.HP.key_length :=
  (key S (secret S.HASH secret_0 n), iv S (secret S.HASH secret_0 n), hp S secret_0)

/-- 6.1: an update of `keys` after `n` updates, with the numbers of the packets that were sent in the current key phase
and of those that are acknowledged. -/
def PermittedUpdate (keys : Keys) (confirmed : Bool) (n : Nat) (sent acknowledged : List PacketNumber) : Prop :=
  keys = .oneRTT ∧ confirmed ∧ (n ≠ 0 → sent.any (· ∈ acknowledged))

/-- 4.1.2, 6.1: the comparison of the lowest packet number that was sent with 1-RTT keys, or in the current key phase,
with the Largest Acknowledged fields of the 1-RTT ACK frames that were received. -/
def reached (lowest : PacketNumber) (Largest_Acknowledged : List PacketNumber) : Bool :=
  Largest_Acknowledged.any (· ≥ lowest)

/-- 6.2: the number of key updates before the keys of a packet with an acknowledgment, and the same for each packet that
it acknowledges (KEY_UPDATE_ERROR). -/
def PermittedAcknowledgment (n : Nat) (acknowledged : List Nat) : Prop := ∀ m ∈ acknowledged, ¬m > n

/-- 6.4: packets with the number of key updates before the keys that protect them (KEY_UPDATE_ERROR). -/
def PermittedKeyOrder (packets : List (PacketNumber × Nat)) : Prop :=
  ∀ lower ∈ packets, ∀ higher ∈ packets, lower.1 < higher.1 → lower.2 ≤ higher.2

/-- 6.5. -/
inductive ReadKeys
  | previous | current | next

/-- 6.5: the keys for a packet after `n` key updates, where `current` has the packet numbers from the current key
phase. -/
def readKeys (n : Nat) (Key_Phase : Bool) (pn : PacketNumber) (current : List PacketNumber)
    (_h : Key_Phase = keyPhase n ∨ current ≠ [] := by bound) : Option ReadKeys :=
  if Key_Phase = keyPhase n then some .current
  else if current.all (pn < ·) then some .previous
  else if current.all (pn > ·) then some .next
  else none

/-- 6.6: the number of packets does not exceed the limit. The limits for CCM are 2^21.5. -/
def confidentialityGCM (packets : Nat) : Bool := packets ≤ 2 ^ 23
def confidentialityCCM (packets : Nat) : Bool := packets ^ 2 ≤ 2 ^ 43
def integrityGCM (packets : Nat) : Bool := packets ≤ 2 ^ 52
def integrityChaCha20 (packets : Nat) : Bool := packets ≤ 2 ^ 36
def integrityCCM (packets : Nat) : Bool := packets ^ 2 ≤ 2 ^ 43

/-- 6.7. -/
def KEY_UPDATE_ERROR : Nat := 0x0e

/-! ## 8 QUIC-specific adjustments to the TLS handshake -/

/-- 8.1: the extensions of a ClientHello or EncryptedExtensions message, and whether another mechanism is used. -/
def PermittedALPN (extensions : List Extension) (other : Bool) : Prop :=
  ¬other → Has extensions .application_layer_protocol_negotiation

/-- 8.1: the application protocol that is selected, if any. `compatible` tells those that are compatible with the QUIC
version (no_application_protocol). -/
def PermittedProtocol (selected : Option Bytes) (compatible : Bytes → Bool) : Prop := selected.any compatible

/-- 8.2: the extensions of a ClientHello or EncryptedExtensions message, and whether the transport is QUIC. -/
def PermittedTransportParameters (extensions : List Extension) (quic : Bool) : Prop :=
  Has extensions .quic_transport_parameters ↔ quic

/-- 8.4: the client does not request the compatibility mode. -/
def PermittedSessionId (m : ClientHello) : Prop := m.legacy_session_id.val.length = 0

/-! ## B Analysis of limits on AEAD usage -/

/-- B.1.1, B.1.2, B.2: the higher limits for an endpoint that sends (confidentiality) or attempts to remove protection
from (integrity) packets of at most `size` bytes. The limits for CCM are 2^26.5. -/
def higherConfidentialityGCM (size packets : Nat) : Bool := size ≤ 2 ^ 11 ∧ packets ≤ 2 ^ 28
def higherIntegrityGCM (size packets : Nat) : Bool := size ≤ 2 ^ 11 ∧ packets ≤ 2 ^ 57
def higherLimitCCM (size packets : Nat) : Bool := size ≤ 2 ^ 11 ∧ packets ^ 2 ≤ 2 ^ 53

end Standards.Rfc9001
