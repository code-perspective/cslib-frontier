import Standards.Rfc9380
import Standards.Sec1

/-!
# RFC 9591, The FROST Protocol for Two-Round Schnorr Signatures (June 2024)

In the notation of section 2, `random_bytes(n)` is an argument of type `RBG n`, `count(i, L)` is `L.count i`, `len(l)`
is `l.length`, `reverse(l)` is `l.reverse`, `range(0, b)` is `List.finRange b`, `pow(a, b)` is `a ^ b`, `||` is `++` and
nil is `[]`. An output of `G.RandomScalar()` is an argument too. A function that raises an error returns `none`.
-/
namespace Standards.Rfc9591
open Rfc7748
open Fips180 (SHA256.bytes SHA512.bytes)
open Rfc8032 (ascii SHAKE256)
open Sec1 (hash)

/-! ## 3 Cryptographic dependencies -/

/-- 3.1: a value of type `Element` represents an element of the group, and `equal` compares what is represented. -/
structure Group where
  Order : Nat
  [nonzero : NeZero Order]
  Element : Type
  add : Element → Element → Element
  neg : Element → Element
  equal : Element → Element → Bool
  Identity : Element
  B : Element
  ScalarMult : Element → GF Order → Element
  (Ne Ns : Nat)
  SerializeElement : Element → Option (Vector Byte Ne)
  DeserializeElement : Vector Byte Ne → Option Element
  SerializeScalar : GF Order → Vector Byte Ns
  DeserializeScalar : Vector Byte Ns → Option (GF Order)

attribute [instance] Group.nonzero

namespace Group
variable (G : Group)

instance : Add G.Element := ⟨G.add⟩
instance : Neg G.Element := ⟨G.neg⟩
instance : Sub G.Element := ⟨fun A B => A + -B⟩
instance : BEq G.Element := ⟨G.equal⟩

abbrev Scalar := GF G.Order
abbrev NonZeroScalar := {x : G.Scalar // x ≠ 0}

def ScalarBaseMult (k : G.Scalar) : G.Element := G.ScalarMult G.B k

end Group

/-- 3.2: `none` is the refusal of an input that is too long for `H`. -/
structure Ciphersuite extends Group where
  (H1 H2 H3 : Bytes → Option toGroup.Scalar)
  digestLength : Nat
  (H4 H5 : Bytes → Option (Vector Byte digestLength))

variable (G : Ciphersuite)

/-! ## 4 Helper functions -/

/-- 4.1. -/
def nonce_generate (secret : G.Scalar) (random : RBG 32) : Option G.Scalar := do
  let random_bytes ← random
  let secret_enc := G.SerializeScalar secret
  G.H3 (random_bytes ++ secret_enc)

/-- 4.1: the number of signatures by one participant up to which the text bounds the probability of nonce reuse. -/
def WithinBound (signatures : Nat) : Prop := signatures ≤ 2 ^ 64

/-- 4.2. -/
def derive_interpolating_value (L : List G.NonZeroScalar) (x_i : G.NonZeroScalar) : Option G.Scalar := do
  if x_i ∉ L then failure
  for x_j in L do
    if L.count x_j > 1 then failure
  let mut numerator : G.Scalar := 1
  let mut denominator : G.Scalar := 1
  for x_j in L do
    if x_j = x_i then continue
    numerator := numerator * x_j
    denominator := denominator * (x_j - x_i)
  let value := numerator / denominator
  return value

/-- 4.3: a list of commitments in ascending order by identifier. -/
abbrev Commitment := G.NonZeroScalar × G.Element × G.Element
abbrev Ascending (L : List (Commitment G)) : Prop := L.Pairwise fun a b => a.1.val.val ≤ b.1.val.val
abbrev CommitmentList := {L : List (Commitment G) // Ascending G L}
abbrev BindingFactorList := List (G.NonZeroScalar × G.Scalar)

def encode_group_commitment_list (commitment_list : CommitmentList G) : Option Bytes := do
  let mut encoded_group_commitment : Bytes := []
  for (identifier, hiding_nonce_commitment, binding_nonce_commitment) in commitment_list.val do
    let encoded_commitment :=
      G.SerializeScalar identifier ++
      (← G.SerializeElement hiding_nonce_commitment) ++
      (← G.SerializeElement binding_nonce_commitment)
    encoded_group_commitment := encoded_group_commitment ++ encoded_commitment
  return encoded_group_commitment

def participants_from_commitment_list (commitment_list : CommitmentList G) : List G.NonZeroScalar := Id.run do
  let mut identifiers := []
  for (identifier, _, _) in commitment_list.val do
    identifiers := identifiers ++ [identifier]
  return identifiers

def binding_factor_for_participant (binding_factor_list : BindingFactorList G) (identifier : G.NonZeroScalar) :
    Option G.Scalar := do
  for (i, binding_factor) in binding_factor_list do
    if identifier = i then return binding_factor
  failure

/-- 4.4. -/
def compute_binding_factors (group_public_key : G.Element) (commitment_list : CommitmentList G) (msg : Bytes) :
    Option (BindingFactorList G) := do
  let group_public_key_enc ← G.SerializeElement group_public_key
  let msg_hash ← G.H4 msg
  let encoded_commitment_hash ← G.H5 (← encode_group_commitment_list G commitment_list)
  let rho_input_prefix := group_public_key_enc ++ msg_hash ++ encoded_commitment_hash
  let mut binding_factor_list := []
  for (identifier, _, _) in commitment_list.val do
    let rho_input := rho_input_prefix ++ G.SerializeScalar identifier
    let binding_factor ← G.H1 rho_input
    binding_factor_list := binding_factor_list ++ [(identifier, binding_factor)]
  return binding_factor_list

/-- 4.5. -/
def compute_group_commitment (commitment_list : CommitmentList G) (binding_factor_list : BindingFactorList G) :
    Option G.Element := do
  let mut group_commitment := G.Identity
  for (identifier, hiding_nonce_commitment, binding_nonce_commitment) in commitment_list.val do
    let binding_factor ← binding_factor_for_participant G binding_factor_list identifier
    let binding_nonce := G.ScalarMult binding_nonce_commitment binding_factor
    group_commitment := group_commitment + hiding_nonce_commitment + binding_nonce
  return group_commitment

/-- 4.6. -/
def compute_challenge (group_commitment group_public_key : G.Element) (msg : Bytes) : Option G.Scalar := do
  let group_comm_enc ← G.SerializeElement group_commitment
  let group_public_key_enc ← G.SerializeElement group_public_key
  let challenge_input := group_comm_enc.toList ++ group_public_key_enc ++ msg
  let challenge ← G.H2 challenge_input
  return challenge

/-! ## 5 Two-round FROST signing protocol -/

/-- 5: the conditions on the numbers of participants. -/
abbrev Threshold (MIN_PARTICIPANTS MAX_PARTICIPANTS : Nat) : Prop :=
  0 < MIN_PARTICIPANTS ∧ MIN_PARTICIPANTS ≤ MAX_PARTICIPANTS ∧ MAX_PARTICIPANTS < G.Order
abbrev Selection (MIN_PARTICIPANTS NUM_PARTICIPANTS MAX_PARTICIPANTS : Nat) : Prop :=
  MIN_PARTICIPANTS ≤ NUM_PARTICIPANTS ∧ NUM_PARTICIPANTS ≤ MAX_PARTICIPANTS

/-- 5: the identifiers of the participants. -/
def PermittedIdentifiers (MAX_PARTICIPANTS : Nat) (identifiers : List G.NonZeroScalar) : Prop :=
  (∀ i ∈ identifiers, i.val.val ≤ MAX_PARTICIPANTS) ∧ identifiers.Nodup

/-- 5: a commitment as it is sent, and its validation when it is received. -/
def encodeCommitment (comm : G.Element × G.Element) : Option (Vector Byte G.Ne × Vector Byte G.Ne) := do
  return (← G.SerializeElement comm.1, ← G.SerializeElement comm.2)

def validateCommitment (received : Vector Byte G.Ne × Vector Byte G.Ne) : Option (G.Element × G.Element) := do
  return (← G.DeserializeElement received.1, ← G.DeserializeElement received.2)

/-- 5.1. -/
def commit (sk_i : G.Scalar) (hiding_random binding_random : RBG 32) :
    Option ((G.Scalar × G.Scalar) × (G.Element × G.Element)) := do
  let hiding_nonce ← nonce_generate G sk_i hiding_random
  let binding_nonce ← nonce_generate G sk_i binding_random
  let hiding_nonce_commitment := G.ScalarBaseMult hiding_nonce
  let binding_nonce_commitment := G.ScalarBaseMult binding_nonce
  let nonces := (hiding_nonce, binding_nonce)
  let comms := (hiding_nonce_commitment, binding_nonce_commitment)
  return (nonces, comms)

/-- 5, 5.2: the list has the commitments of the chosen participants. -/
def PermittedList (MIN_PARTICIPANTS MAX_PARTICIPANTS : Nat) (commitment_list : CommitmentList G) : Prop :=
  Selection MIN_PARTICIPANTS commitment_list.val.length MAX_PARTICIPANTS ∧
    PermittedIdentifiers G MAX_PARTICIPANTS (participants_from_commitment_list G commitment_list)

/-- 5.2, 5.3: `comm_i` is the commitment that the list has for the participant. -/
def PermittedCommitment (identifier : G.NonZeroScalar) (comm_i : G.Element × G.Element)
    (commitment_list : CommitmentList G) : Prop :=
  ∃ c ∈ commitment_list.val, c.1 = identifier ∧ c.2.1 == comm_i.1 ∧ c.2.2 == comm_i.2

/-- 5.2: the nonces correspond to that commitment. -/
def PermittedNonce (identifier : G.NonZeroScalar) (nonce_i : G.Scalar × G.Scalar)
    (commitment_list : CommitmentList G) : Prop :=
  PermittedCommitment G identifier (G.ScalarBaseMult nonce_i.1, G.ScalarBaseMult nonce_i.2) commitment_list

/-- 5.2: the validation of the list that the Coordinator sends. -/
def validateCommitmentList (identifier : G.NonZeroScalar) (comm_i : G.Element × G.Element)
    (received : List (Vector Byte G.Ns × Vector Byte G.Ne × Vector Byte G.Ne)) : Option (CommitmentList G) := do
  let L ← received.mapM fun (i, hiding_enc, binding_enc) => do
    let i ← G.DeserializeScalar i
    if h : i = 0 then none else
    return (⟨i, h⟩, ← G.DeserializeElement hiding_enc, ← G.DeserializeElement binding_enc)
  guard (L.any fun (i, comm) => i = identifier && comm.1 == comm_i.1 && comm.2 == comm_i.2)
  if h : Ascending G L then some ⟨L, h⟩ else none

/-- 5.2. -/
def sign (identifier : G.NonZeroScalar) (sk_i : G.Scalar) (group_public_key : G.Element)
    (nonce_i : G.Scalar × G.Scalar) (msg : Bytes) (commitment_list : CommitmentList G) : Option G.Scalar := do
  let binding_factor_list ← compute_binding_factors G group_public_key commitment_list msg
  let binding_factor ← binding_factor_for_participant G binding_factor_list identifier
  let group_commitment ← compute_group_commitment G commitment_list binding_factor_list
  let participant_list := participants_from_commitment_list G commitment_list
  let lambda_i ← derive_interpolating_value G participant_list identifier
  let challenge ← compute_challenge G group_commitment group_public_key msg
  let (hiding_nonce, binding_nonce) := nonce_i
  let sig_share := hiding_nonce + (binding_nonce * binding_factor) + (lambda_i * sk_i * challenge)
  return sig_share

/-- 5.1, 5.2: the nonces of all invocations of `sign`, of which no two have a value in common. -/
def PermittedNonces (nonces : List (G.Scalar × G.Scalar)) : Prop :=
  nonces.Pairwise fun a b => ∀ x ∈ [a.1, a.2], x ∉ [b.1, b.2]

/-- 5.3: the validation of the signature shares. -/
def validateShares {NUM_PARTICIPANTS : Nat} (received : Vector (Vector Byte G.Ns) NUM_PARTICIPANTS) :
    Option (Vector G.Scalar NUM_PARTICIPANTS) :=
  received.mapM G.DeserializeScalar

/-- 5.3. -/
def aggregate {NUM_PARTICIPANTS : Nat} (commitment_list : CommitmentList G) (msg : Bytes)
    (group_public_key : G.Element) (sig_shares : Vector G.Scalar NUM_PARTICIPANTS) : Option (G.Element × G.Scalar) := do
  let binding_factor_list ← compute_binding_factors G group_public_key commitment_list msg
  let group_commitment ← compute_group_commitment G commitment_list binding_factor_list
  let mut z : G.Scalar := 0
  for z_i in sig_shares.toList do
    z := z + z_i
  return (group_commitment, z)

/-- 5, 5.3, 5.4: the Coordinator verifies the signature before releasing it, and aborts if it is invalid. -/
def recommendedRelease {NUM_PARTICIPANTS : Nat} (verify : Bytes → G.Element × G.Scalar → G.Element → Option Bool)
    (commitment_list : CommitmentList G) (msg : Bytes) (group_public_key : G.Element)
    (sig_shares : Vector G.Scalar NUM_PARTICIPANTS) : Option (G.Element × G.Scalar) := do
  let sig ← aggregate G commitment_list msg group_public_key sig_shares
  guard (← verify msg sig group_public_key)
  return sig

/-- 5.3. -/
def verify_signature_share (identifier : G.NonZeroScalar) (PK_i : G.Element) (comm_i : G.Element × G.Element)
    (sig_share_i : G.Scalar) (commitment_list : CommitmentList G) (group_public_key : G.Element) (msg : Bytes) :
    Option Bool := do
  let binding_factor_list ← compute_binding_factors G group_public_key commitment_list msg
  let binding_factor ← binding_factor_for_participant G binding_factor_list identifier
  let group_commitment ← compute_group_commitment G commitment_list binding_factor_list
  let (hiding_nonce_commitment, binding_nonce_commitment) := comm_i
  let comm_share := hiding_nonce_commitment + G.ScalarMult binding_nonce_commitment binding_factor
  let challenge ← compute_challenge G group_commitment group_public_key msg
  let participant_list := participants_from_commitment_list G commitment_list
  let lambda_i ← derive_interpolating_value G participant_list identifier
  let l := G.ScalarBaseMult sig_share_i
  let r := comm_share + G.ScalarMult PK_i (challenge * lambda_i)
  return l == r

/-- 5.3: the keys with which a share is verified are those of the group info. -/
def PermittedKeys {MAX_PARTICIPANTS : Nat} (group_info : G.Element × Vector G.Element MAX_PARTICIPANTS)
    (identifier : G.NonZeroScalar) (PK_i group_public_key : G.Element) : Prop :=
  group_public_key == group_info.1 ∧ ∃ k : Fin MAX_PARTICIPANTS, identifier.val.val = k.val + 1 ∧ PK_i == group_info.2[k]

/-- 5.3, 5.4: the participants whose shares do not pass, with the keys and the shares given by identifier. -/
def misbehaving (PK : G.NonZeroScalar → G.Element) (sig_share : G.NonZeroScalar → G.Scalar)
    (commitment_list : CommitmentList G) (group_public_key : G.Element) (msg : Bytes) :
    Option (List G.NonZeroScalar) := do
  let L ← commitment_list.val.filterM fun (i, comm_i) => do
    return !(← verify_signature_share G i (PK i) comm_i (sig_share i) commitment_list group_public_key msg)
  return L.map (·.1)

/-! ## 6 Ciphersuites -/

/-- 6: an ASCII string with no terminating NUL character. -/
def PermittedContextString (contextString : Bytes) : Prop :=
  (∀ b ∈ contextString, b.toNat < 128) ∧ contextString.getLast? ≠ some 0

namespace Ed25519

/-- 6.1. -/
def contextString : Bytes := ascii "FROST-ED25519-SHA512-v1"
def Order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

instance : NeZero Order := ⟨by decide +kernel⟩

def group : Group where
  Order := Order
  Element := F25519 × F25519
  add := edwards25519.add
  neg := Edwards.neg
  equal A B := A = B
  Identity := (0, 1)
  B := Rfc8032.Ed25519.B
  ScalarMult A k := Rfc8032.Ed25519.mul k.val A
  Ne := 32
  Ns := 32
  SerializeElement A := if A = (0, 1) then none else Rfc8032.Ed25519.encode A
  DeserializeElement buf := do
    let A ← Rfc8032.Ed25519.decode buf
    guard (A ≠ (0, 1) ∧ Rfc8032.Ed25519.mul Order A = (0, 1))
    return A
  SerializeScalar s := s.bytesLE 32
  DeserializeScalar buf := GF.ofNat? Order (natOfBytesLE buf)

def H (m : Bytes) : Option (Vector Byte 64) := hash SHA512.bytes m
def reduce (digest : Vector Byte 64) : group.Scalar := .ofNat group.Order (natOfBytesLE digest)

def suite : Ciphersuite where
  toGroup := group
  H1 m := (H (contextString ++ ascii "rho" ++ m)).map reduce
  H2 m := (H m).map reduce
  H3 m := (H (contextString ++ ascii "nonce" ++ m)).map reduce
  digestLength := 64
  H4 m := H (contextString ++ ascii "msg" ++ m)
  H5 m := H (contextString ++ ascii "com" ++ m)

def verify (msg : Bytes) (signature : Vector Byte 64) (PK : Vector Byte 32)
    (h : Rfc8032.Ed25519.Short msg := by bound) : Bool :=
  Rfc8032.Ed25519.verify .multiplied .Ed25519 PK msg signature h

end Ed25519

namespace ristretto255
open Rfc9496.ristretto255

/-- 6.2. -/
def contextString : Bytes := ascii "FROST-RISTRETTO255-SHA512-v1"
def Order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

instance : NeZero Order := ⟨by decide +kernel⟩

def group : Group where
  Order := Order
  Element := Element
  add := add
  neg := neg
  equal := Equals
  Identity := identity
  B := generator
  ScalarMult A k := mul k A
  Ne := 32
  Ns := 32
  SerializeElement A := if Equals A identity then none else Encode A
  DeserializeElement buf := do
    let A ← Decode buf
    guard (¬Equals A identity)
    return A
  SerializeScalar s := s.bytesLE 32
  DeserializeScalar buf := GF.ofNat? Order (natOfBytesLE buf)

def H (m : Bytes) : Option (Vector Byte 64) := hash SHA512.bytes m

def suite : Ciphersuite where
  toGroup := group
  H1 m := (H (contextString ++ ascii "rho" ++ m)).map scalarOfUniform
  H2 m := (H (contextString ++ ascii "chal" ++ m)).map scalarOfUniform
  H3 m := (H (contextString ++ ascii "nonce" ++ m)).map scalarOfUniform
  digestLength := 64
  H4 m := H (contextString ++ ascii "msg" ++ m)
  H5 m := H (contextString ++ ascii "com" ++ m)

end ristretto255

/-- 6. -/
def recommendedSuite : Ciphersuite := ristretto255.suite

namespace Ed448

/-- 6.3. -/
def contextString : Bytes := ascii "FROST-ED448-SHAKE256-v1"
def Order : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

instance : NeZero Order := ⟨by decide +kernel⟩

def group : Group where
  Order := Order
  Element := F448 × F448
  add := edwards448.add
  neg := Edwards.neg
  equal A B := A = B
  Identity := (0, 1)
  B := Rfc8032.Ed448.B
  ScalarMult A k := Rfc8032.Ed448.mul k.val A
  Ne := 57
  Ns := 57
  SerializeElement A := if A = (0, 1) then none else Rfc8032.Ed448.encode A
  DeserializeElement buf := do
    let A ← Rfc8032.Ed448.decode buf
    guard (A ≠ (0, 1) ∧ Rfc8032.Ed448.mul Order A = (0, 1))
    return A
  SerializeScalar s := s.bytesLE 57
  DeserializeScalar buf := GF.ofNat? Order (natOfBytesLE buf)

def H (m : Bytes) : Vector Byte 114 := SHAKE256 m 114
def reduce (digest : Vector Byte 114) : group.Scalar := .ofNat group.Order (natOfBytesLE digest)

def suite : Ciphersuite where
  toGroup := group
  H1 m := some (reduce (H (contextString ++ ascii "rho" ++ m)))
  H2 m := some (reduce (H (ascii "SigEd448" ++ [0] ++ [0] ++ m)))
  H3 m := some (reduce (H (contextString ++ ascii "nonce" ++ m)))
  digestLength := 114
  H4 m := H (contextString ++ ascii "msg" ++ m)
  H5 m := H (contextString ++ ascii "com" ++ m)

def verify (msg : Bytes) (signature : Vector Byte 114) (PK : Vector Byte 57) : Bool :=
  Rfc8032.Ed448.verify .multiplied (.Ed448 ⟨[], by decide⟩) PK msg signature

end Ed448

section
open Sec1 Rfc9380
variable {p : Nat} [NeZero p] (T : Domain (.prime p)) (Order : Nat) [NeZero Order] (contextString : Bytes)

/-- 6.4 and 6.5, which differ only in the curve, its order and the context string. -/
def weierstrassGroup (h : mlen (.prime p) = 32 ∧ mlen (.prime Order) = 32 := by decide +kernel) : Group where
  Order := Order
  Element := Point (.prime p)
  add := T.add
  neg := Curve.neg
  equal A B := A = B
  Identity := none
  B := T.G
  ScalarMult A k := T.mul k.val A
  Ne := 33
  Ns := 32
  SerializeElement
    | none => none
    | some A => first 33 (pointToOctets true (some A)) (by simp [pointToOctets, h])
  DeserializeElement buf := do
    let A ← octetsToPoint T.toCurve buf
    guard (validatePublicKey T A.val)
    return A
  SerializeScalar s := (elementToOctets (K := .prime Order) s).cast h.2
  DeserializeScalar buf := octetsToElement (.prime Order) (buf.cast h.2.symm)

def weierstrassSuite (h : mlen (.prime p) = 32 ∧ mlen (.prime Order) = 32 := by decide +kernel) : Ciphersuite :=
  let H := hash SHA256.bytes
  let hash_to_field DST m := (hash_to_field (GF Order) DST 48 (expand_message_xmd SHA256.bytes) m 1).map (·[0])
  { toGroup := weierstrassGroup T Order h
    H1 m := hash_to_field (contextString ++ ascii "rho") m
    H2 m := hash_to_field (contextString ++ ascii "chal") m
    H3 m := hash_to_field (contextString ++ ascii "nonce") m
    digestLength := 32
    H4 m := H (contextString ++ ascii "msg" ++ m)
    H5 m := H (contextString ++ ascii "com" ++ m) }

end

namespace P256

/-- 6.4. -/
def contextString : Bytes := ascii "FROST-P256-SHA256-v1"
def Order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

instance : NeZero Order := ⟨by decide +kernel⟩

def suite : Ciphersuite := weierstrassSuite Sp800186.P256 Order contextString

end P256

namespace secp256k1

/-- 6.5. -/
def contextString : Bytes := ascii "FROST-secp256k1-SHA256-v1"
def Order : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

instance : NeZero Order := ⟨by decide +kernel⟩

def suite : Ciphersuite := weierstrassSuite Sp800186.secp256k1 Order contextString

end secp256k1

/-! ## 7 Security considerations -/

/-- 7.6: the recommended pre-hashing, with the `H` and the context string of the ciphersuite. -/
def recommendedPreHash {α : Type} (H : Bytes → α) (contextString pre m : Bytes) : α := H (contextString ++ pre ++ m)

/-- 7.6: the prefix differs from that of `H4`. -/
def RecommendedPrefix (pre : Bytes) : Prop := pre ≠ ascii "msg"

/-! ## A Schnorr signature encoding -/

/-- A. -/
def encodeSignature : G.Element × G.Scalar → Option (Vector Byte (G.Ne + G.Ns))
  | (R, z) => do return (← G.SerializeElement R) ++ G.SerializeScalar z

/-- A, read with the validation that section 5 requires. -/
def decodeSignature (signature : Vector Byte (G.Ne + G.Ns)) : Option (G.Element × G.Scalar) := do
  let R_encoded := first G.Ne signature.toList
  let z_encoded := first G.Ns (signature.toList.drop G.Ne)
  return (← G.DeserializeElement R_encoded, ← G.DeserializeScalar z_encoded)

/-! ## B Schnorr signature generation and verification for prime-order groups -/

/-- B. -/
def prime_order_sign (msg : Bytes) (sk : G.Scalar) (r : G.Scalar) : Option (G.Element × G.Scalar) := do
  let R := G.ScalarBaseMult r
  let PK := G.ScalarBaseMult sk
  let comm_enc ← G.SerializeElement R
  let pk_enc ← G.SerializeElement PK
  let challenge_input := comm_enc.toList ++ pk_enc ++ msg
  let c ← G.H2 challenge_input
  let z := r + (c * sk)
  return (R, z)

def prime_order_verify (msg : Bytes) (sig : G.Element × G.Scalar) (PK : G.Element) : Option Bool := do
  let (R, z) := sig
  let comm_enc ← G.SerializeElement R
  let pk_enc ← G.SerializeElement PK
  let challenge_input := comm_enc.toList ++ pk_enc ++ msg
  let c ← G.H2 challenge_input
  let l := G.ScalarBaseMult z
  let r := R + G.ScalarMult PK c
  return l == r

/-! ## C Trusted dealer key generation -/

abbrev Share := G.NonZeroScalar × G.Scalar

/-- C.1: the integers from 1 to `MAX_PARTICIPANTS` as scalars. -/
def identifiers (MAX_PARTICIPANTS : Nat) (h : MAX_PARTICIPANTS < G.Order := by bound) :
    Vector G.NonZeroScalar MAX_PARTICIPANTS :=
  .ofFn fun i => ⟨⟨i + 1, by omega⟩, fun e => by simpa using (show i.val + 1 = 0 % G.Order from congrArg GF.val e)⟩

/-- C.1.1. -/
def polynomial_evaluate (x : G.Scalar) (coeffs : List G.Scalar) : G.Scalar := Id.run do
  let mut value : G.Scalar := 0
  for coeff in coeffs.reverse do
    value := value * x
    value := value + coeff
  return value

def polynomial_interpolate_constant (points : List (Share G)) : Option G.Scalar := do
  let mut x_coords := []
  for (x, _) in points do
    x_coords := x_coords ++ [x]
  let mut f_zero : G.Scalar := 0
  for (x, y) in points do
    let delta := y * (← derive_interpolating_value G x_coords x)
    f_zero := f_zero + delta
  return f_zero

section
variable (MAX_PARTICIPANTS MIN_PARTICIPANTS : Nat)

/-- C.1. -/
def secret_share_shard (s : G.Scalar) (coefficients : Vector G.Scalar (MIN_PARTICIPANTS - 1))
    (h : Threshold G MIN_PARTICIPANTS MAX_PARTICIPANTS := by bound) :
    Vector (Share G) MAX_PARTICIPANTS × Vector G.Scalar MIN_PARTICIPANTS :=
  let coefficients := (#v[s] ++ coefficients).cast (by omega)
  let secret_key_shares := (identifiers G MAX_PARTICIPANTS).map fun x_i =>
    let y_i := polynomial_evaluate G x_i.val coefficients
    (x_i, y_i)
  (secret_key_shares, coefficients)

def secret_share_combine (shares : List (Share G)) : Option G.Scalar := do
  if shares.length < MIN_PARTICIPANTS then failure
  let s ← polynomial_interpolate_constant G shares
  return s

/-- 4.2, 5, C.1, C.1.1: each share is a point `(i, f(i))` of one polynomial. -/
def PermittedPoints (f : Vector G.Scalar MIN_PARTICIPANTS) (shares : List (Share G)) : Prop :=
  ∀ share ∈ shares, share.2 = polynomial_evaluate G share.1 f

/-- 5: the group info has the public keys of `s = f(0)` and of each `sk_i = f(i)`. -/
def PermittedGroupInfo (f : Vector G.Scalar MIN_PARTICIPANTS)
    (group_info : G.Element × Vector G.Element MAX_PARTICIPANTS) : Prop :=
  group_info.1 == G.ScalarBaseMult (polynomial_evaluate G 0 f) ∧
    ∀ k : Fin MAX_PARTICIPANTS, group_info.2[k] == G.ScalarBaseMult (polynomial_evaluate G (.ofNat _ (k + 1)) f)

/-- C.2. -/
def vss_commit (coeffs : Vector G.Scalar MIN_PARTICIPANTS) : Vector G.Element MIN_PARTICIPANTS :=
  coeffs.map G.ScalarBaseMult

def vss_verify (share_i : Share G) (vss_commitment : Vector G.Element MIN_PARTICIPANTS) : Bool := Id.run do
  let (i, sk_i) := share_i
  let S_i := G.ScalarBaseMult sk_i
  let mut S_i' := G.Identity
  for j in List.finRange MIN_PARTICIPANTS do
    S_i' := S_i' + G.ScalarMult vss_commitment[j] (i.val ^ j.val)
  return S_i == S_i'

def derive_group_info (vss_commitment : Vector G.Element MIN_PARTICIPANTS)
    (h : Threshold G MIN_PARTICIPANTS MAX_PARTICIPANTS := by bound) :
    G.Element × Vector G.Element MAX_PARTICIPANTS :=
  let PK := vss_commitment[0]
  let participant_public_keys := (identifiers G MAX_PARTICIPANTS).map fun i => Id.run do
    let mut PK_i := G.Identity
    for j in List.finRange MIN_PARTICIPANTS do
      PK_i := PK_i + G.ScalarMult vss_commitment[j] (i.val ^ j.val)
    return PK_i
  (PK, participant_public_keys)

/-- C. -/
def trusted_dealer_keygen (secret_key : G.Scalar) (coefficients : Vector G.Scalar (MIN_PARTICIPANTS - 1))
    (h : Threshold G MIN_PARTICIPANTS MAX_PARTICIPANTS := by bound) :
    Vector (Share G) MAX_PARTICIPANTS × G.Element × Vector G.Element MIN_PARTICIPANTS :=
  let (participant_private_keys, coefficients) :=
    secret_share_shard G MAX_PARTICIPANTS MIN_PARTICIPANTS secret_key coefficients
  let vss_commitment := vss_commit G MIN_PARTICIPANTS coefficients
  (participant_private_keys, vss_commitment[0], vss_commitment)

/-- C: the checks of a participant, where `views` are the commitments as the other participants see them. -/
def PermittedShare (share_i : Share G) (vss_commitment : Vector G.Element MIN_PARTICIPANTS)
    (views : List (Vector G.Element MIN_PARTICIPANTS)) : Prop :=
  (∀ view ∈ views, view == vss_commitment) ∧ vss_verify G MIN_PARTICIPANTS share_i vss_commitment

end

/-! ## D Random scalar generation -/

/-- D.1, from the draw `i` on. -/
def rejectionSampling (random : Nat → RBG G.Ns) (i : Nat := 0) : IfEnds (Option G.Scalar) :=
  match random i with
  | none => some none
  | some buf =>
    match G.DeserializeScalar buf with
    | some s => some (some s)
    | none => rejectionSampling random (i + 1)
partial_fixpoint

/-- D.1: the condition `|p - 2^b| < 2^(b/2)`, squared, and the scalar without the rejection test. -/
abbrev CloseToPower (p b : Nat) : Prop := ((p : Int) - 2 ^ b) ^ 2 < 2 ^ b

def withoutRejection (b : Nat) (random : BitVec b) (_h : CloseToPower G.Order b := by decide +kernel) : G.Scalar :=
  .ofNat G.Order random.toNat

/-- D.2. -/
def l : Nat := ceilDiv (3 * Rfc9380.ceilLog2 G.Order) (2 * 8)

def wideReduction (random : RBG (l G)) : Option G.Scalar := do
  return .ofNat G.Order (Rfc8017.OS2IP (← random))

end Standards.Rfc9591
