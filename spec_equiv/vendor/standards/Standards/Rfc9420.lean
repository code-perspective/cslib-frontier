import Standards.Pkix
import Standards.Rfc9180
import Standards.Rfc9846

/-!
# RFC 9420, The Messaging Layer Security (MLS) Protocol (July 2023)

The structures and the cryptographic computations. A `struct` is a structure with an instance of `Syntax`, or, if it is
only hashed, signed or authenticated, the function that gives its encoding. A `select` is a type that depends on the
selector. `||` and `+` on strings are `++`, and every error is `none`. What RFC 8446 defined is taken from RFC 9846.
A clause stands before the first clause that uses it, so the structures of 7, 8, 10 and 12 come early.
-/
namespace Standards.Rfc9420
open Rfc8032 (ascii)
open Rfc9846 (uint8 uint16 uint32 uint64 Reader fixed number elements SignatureScheme)

local instance : Coe String Bytes := ⟨ascii⟩

/-! ## 2.1 Presentation language -/

/-- 2.1: a type with its encoding. Writing fails where a vector overflows. -/
class Syntax (T : Type) where
  write : T → Option Bytes
  read : Reader T

export Syntax (write read)

/-- 2.1: the value of which `X` is the encoding. -/
def decode (T : Type) [Syntax T] (X : Bytes) : Option T := Rfc9846.decode read X

/-- 2.1: the fields of a structure, in order. -/
def struct (fields : List (Option Bytes)) : Option Bytes := List.flatten <$> fields.mapM id

/-- 2.1: the encoding of a structure with these fields, in this order. -/
local macro "fields " names:ident* : term => do
  let written ← names.mapM fun name => `(write x.$name:ident)
  `({ write x := struct [$written,*], read := return { $[$names:ident := ← read],* } })

/-- 2.1: a number as a field of `w` bits. -/
def uint (w n : Nat) : Option (BitVec w) := if h : n < 2 ^ w then some (.ofNatLT n h) else none

instance : Syntax uint8 := ⟨fun x => bytesBE (n := 1) x, number 1⟩
instance : Syntax uint16 := ⟨fun x => bytesBE (n := 2) x, number 2⟩
instance : Syntax uint32 := ⟨fun x => bytesBE (n := 4) x, number 4⟩
instance : Syntax uint64 := ⟨fun x => bytesBE (n := 8) x, number 8⟩
instance {n : Nat} : Syntax (Vector Byte n) := ⟨fun x => x.toList, fixed n⟩
instance : Syntax Unit := ⟨fun _ => struct [], pure ()⟩

/-- 2.1: an enumerated type, from its elements and their values. Other values are refused. -/
abbrev enum (V : Type) {T : Type} [Syntax V] [BEq V] [BEq T] (elements : List (T × V)) : Syntax T where
  write x := do write (← elements.lookup x)
  read := do (elements.map Prod.swap).lookup (← read)

variable {T : Type} [Syntax T]

/-- 2.1.1: `optional<T>`. -/
instance optional : Syntax (Option T) where
  write
    | none => struct [write (0 : uint8)]
    | some value => struct [write (1 : uint8), write value]
  read := do
    match ← (read : Reader uint8) with
    | 0 => return none
    | 1 => return some (← read)
    | _ => failure

/-- Table 1. -/
def WriteVarint (v : Nat) : Option Bytes :=
  if h : v ≤ 63 then write (T := uint8) (0b00#2 ++ BitVec.ofNatLT (w := 6) v (by omega))
  else if h : v ≤ 16383 then write (T := uint16) (0b01#2 ++ BitVec.ofNatLT (w := 14) v (by omega))
  else if h : v ≤ 1073741823 then write (T := uint32) (0b10#2 ++ BitVec.ofNatLT (w := 30) v (by omega))
  else none

/-- 2.1.2. -/
def next_byte : Reader Nat := do return (← number 1).toNat

def ReadVarint : Reader Nat := do
  let mut v ← next_byte
  let «prefix» := v >>> 6
  if «prefix» = 3 then failure -- invalid variable length integer prefix
  let length := 1 <<< «prefix»
  v := v &&& 0x3f
  for _ in List.finRange (length - 1) do
    v := (v <<< 8) + (← next_byte)
  if «prefix» ≥ 1 ∧ v < 1 <<< (8 * (length / 2) - 2) then failure -- minimum encoding was not used
  return v

/-- 2.1.2: `T x<V>`. -/
instance vector : Syntax (List T) where
  write x := do
    let contents ← struct (x.map write)
    struct [WriteVarint contents.length, contents]
  read := do elements read (← fixed (← ReadVarint))

/-- 2.1.2: `opaque x<V>`. -/
instance opaqueVector : Syntax Bytes where
  write x := struct [WriteVarint x.length, x]
  read := do return (← fixed (← ReadVarint)).toList

/-! ## 5 Cryptographic objects -/

/-- 5.1: a cipher suite, with the format of 5.1.1 for signature public keys. -/
structure Suite where
  value : uint16
  HPKE : Rfc9180.Ciphersuite
  hash : Hash
  MAC : (key text : Bytes) → Option Bytes
  Signature : SignatureScheme
  signaturePublicKey : Bytes → Option Signature.PublicKey

/-- 17.1. -/
abbrev CipherSuite := uint16

/-- 5.1.1. -/
abbrev HPKEPublicKey := Bytes
abbrev SignaturePublicKey := Bytes

namespace Suite
variable (C : Suite)

/-- 5.1. -/
abbrev KEM := C.HPKE.KEM
abbrev KDF := C.HPKE.KDF
abbrev AEAD := C.HPKE.AEAD
abbrev Secret := Vector Byte C.KDF.Nh

/-- 5.1: the primitives on strings of any length. They refuse those that the algorithm does not admit. -/
def Hash (M : Bytes) : Option (Vector Byte C.hash.L) := if h : _ then C.hash M h else none

def Extract (salt ikm : Bytes) : Option C.Secret := if h : _ then C.KDF.Extract salt ikm h else none

def Expand (prk info : Bytes) (L : Nat) : Option (Vector Byte L) := do
  let prk ← decode C.Secret prk
  if h : _ then C.KDF.Expand prk info L h else none

def DeriveKeyPair (ikm : Bytes) : Option (C.KEM.PrivateKey × HPKEPublicKey) := do
  let (sk, pk) ← if h : _ then C.KEM.DeriveKeyPair ikm h else none
  return (sk, C.KEM.SerializePublicKey pk)

def SetupBaseS (pkR : HPKEPublicKey) (info : Bytes) (random : C.KEM.EncapRandom) : Rfc9180.SetupS C.HPKE := do
  let pkR ← C.KEM.DeserializePublicKey (← decode _ pkR)
  if h : _ then Rfc9180.SetupBaseS C.HPKE pkR info random h else none

def SetupBaseR (enc : Bytes) (skR : C.KEM.PrivateKey) (info : Bytes) : Rfc9180.SetupR C.HPKE := do
  let enc ← decode _ enc
  if h : _ then Rfc9180.SetupBaseR C.HPKE enc skR info h else none

end Suite

/-- 5.1.2: the result of a procedure that signs, since the loop of ECDSA has no bound. An error is `some none`. -/
structure Signing (α : Type) where
  run : IfEnds (Option α)

instance : Monad Signing where
  pure a := ⟨some (some a)⟩
  bind x f := ⟨x.run.bind fun a => a.elim (some none) fun a => (f a).run⟩

instance : MonadLift Option Signing := ⟨fun a => ⟨some a⟩⟩

variable (C : Suite)

/-- 5.1.2. -/
def SignContent (Label Content : Bytes) : Option Bytes :=
  let label := "MLS 1.0 " ++ Label
  let content := Content
  struct [write label, write content]

def SignWithLabel (SignatureKey : C.Signature.PrivateKey) (Label Content : Bytes) (random : C.Signature.Randomness) :
    Signing Bytes := do
  let SignContent ← SignContent Label Content
  if h : _ then ⟨C.Signature.sign SignatureKey random SignContent h⟩ else (none : Option Bytes)

def VerifyWithLabel (VerificationKey : SignaturePublicKey) (Label Content SignatureValue : Bytes) : Option Unit := do
  let SignContent ← SignContent Label Content
  let key ← C.signaturePublicKey VerificationKey
  if h : _ then guard (C.Signature.verify key SignContent SignatureValue h) else none

/-- 7.6. -/
structure HPKECiphertext where
  kem_output : Bytes
  ciphertext : Bytes

instance : Syntax HPKECiphertext := fields kem_output ciphertext

/-- 5.1.3. -/
def EncryptContext (Label Context : Bytes) : Option Bytes :=
  let label := "MLS 1.0 " ++ Label
  let context := Context
  struct [write label, write context]

def EncryptWithLabel (PublicKey : HPKEPublicKey) (Label Context Plaintext : Bytes) (random : C.KEM.EncapRandom) :
    Option HPKECiphertext := do
  let info ← EncryptContext Label Context
  let (kem_output, ciphertext) ← Rfc9180.Seal (C.SetupBaseS PublicKey info random) "" Plaintext
  return ⟨kem_output, ciphertext⟩

def DecryptWithLabel (PrivateKey : C.KEM.PrivateKey) (Label Context KEMOutput Ciphertext : Bytes) : Option Bytes := do
  let info ← EncryptContext Label Context
  Rfc9180.Open (C.SetupBaseR KEMOutput PrivateKey info) "" Ciphertext

/-- 5.2. -/
abbrev HashReference := Bytes
abbrev KeyPackageRef := HashReference
abbrev ProposalRef := HashReference

def RefHashInput (label value : Bytes) : Option Bytes := struct [write label, write value]

def RefHash (label value : Bytes) : Option (Vector Byte C.hash.L) := do C.Hash (← RefHashInput label value)

def MakeKeyPackageRef (value : Bytes) := RefHash C "MLS 1.0 KeyPackage Reference" value
def MakeProposalRef (value : Bytes) := RefHash C "MLS 1.0 Proposal Reference" value

/-- Table 11. -/
inductive CredentialType
  | basic | x509
  deriving DecidableEq

def CredentialType.value : CredentialType → uint16
  | basic => 0x0001
  | x509 => 0x0002

instance : Syntax CredentialType := enum uint16 ([.basic, .x509].map fun t => (t, t.value))

/-- 5.3. -/
structure Certificate where
  cert_data : Bytes

instance : Syntax Certificate := fields cert_data

/-- 5.3: the field `subjectPublicKeyInfo`, by its place in `TBSCertificate` (RFC 5280, 4.1). -/
def Certificate.subjectPublicKeyInfo (x : Certificate) : Option Pkix.SubjectPublicKeyInfo := do
  match (← X690.decode x.cert_data : Pkix.SIGNED).toBeSigned with
  | .sequence (.tagged 0 _ :: _ :: _ :: _ :: _ :: _ :: info :: _) => X690.ofValue info
  | .sequence (.integer _ :: _ :: _ :: _ :: _ :: info :: _) => X690.ofValue info
  | _ => none

abbrev Credential.Select : CredentialType → Type
  | .basic => Bytes -- identity
  | .x509 => List Certificate -- certificates

instance : ∀ t, Syntax (Credential.Select t)
  | .basic | .x509 => inferInstance

structure Credential where
  credential_type : CredentialType
  select : Credential.Select credential_type

instance : Syntax Credential := fields credential_type select

/-- 5.3: each entry of an X.509 credential is a single DER-encoded certificate. -/
def Credential.PermittedCertificates : Credential → Bool
  | ⟨.x509, certificates⟩ => ∀ x ∈ certificates, (X690.decode x.cert_data : Option Pkix.SIGNED).isSome
  | ⟨.basic, _⟩ => true

/-- 5.3.1: the Authentication Service. -/
structure AS where
  validated : Credential → SignaturePublicKey → Bool
  successor : (old new : Credential) → Bool

/-- 5.3.3. -/
abbrev application_id := Bytes

/-! ## 7.1, 7.2 Contents of nodes -/

/-- 7.1. -/
structure ParentNode where
  encryption_key : HPKEPublicKey
  parent_hash : Bytes
  unmerged_leaves : List uint32

instance : Syntax ParentNode := fields encryption_key parent_hash unmerged_leaves

/-- 7.1: the entries are sorted in increasing order. -/
def ParentNode.PermittedUnmerged (P : ParentNode) : Bool := P.unmerged_leaves.Pairwise (· < ·)

/-- 6. -/
abbrev ProtocolVersion := uint16
def mls10 : ProtocolVersion := 1

/-- Table 9. -/
abbrev ExtensionType := uint16

namespace ExtensionType
def application_id : ExtensionType := 0x0001
def ratchet_tree : ExtensionType := 0x0002
def required_capabilities : ExtensionType := 0x0003
def external_pub : ExtensionType := 0x0004
def external_senders : ExtensionType := 0x0005
end ExtensionType

/-- 7.2. -/
inductive LeafNodeSource
  | key_package | update | commit
  deriving DecidableEq

instance : Syntax LeafNodeSource := enum uint8 [(.key_package, 1), (.update, 2), (.commit, 3)]

structure Capabilities where
  versions : List ProtocolVersion
  cipher_suites : List CipherSuite
  extensions : List ExtensionType
  proposals : List uint16
  credentials : List uint16

instance : Syntax Capabilities := fields versions cipher_suites extensions proposals credentials

structure Lifetime where
  not_before : uint64
  not_after : uint64

instance : Syntax Lifetime := fields not_before not_after

structure Extension where
  extension_type : ExtensionType
  extension_data : Bytes
  deriving DecidableEq

instance : Syntax Extension := fields extension_type extension_data

abbrev LeafNode.Select : LeafNodeSource → Type
  | .key_package => Lifetime
  | .update => Unit
  | .commit => Bytes -- parent_hash

instance : ∀ s, Syntax (LeafNode.Select s)
  | .key_package | .update | .commit => inferInstance

structure LeafNode where
  encryption_key : HPKEPublicKey
  signature_key : SignaturePublicKey
  credential : Credential
  capabilities : Capabilities
  leaf_node_source : LeafNodeSource
  select : LeafNode.Select leaf_node_source
  extensions : List Extension
  signature : Bytes

instance : Syntax LeafNode :=
  fields encryption_key signature_key credential capabilities leaf_node_source select extensions signature

def LeafNodeTBS (x : LeafNode) (group_id : Bytes) (leaf_index : Nat) : Option Bytes :=
  struct [write x.encryption_key, write x.signature_key, write x.credential, write x.capabilities,
    write x.leaf_node_source, write x.select, write x.extensions,
    match x.leaf_node_source with
    | .key_package => struct []
    | .update | .commit => struct [write group_id, uint 32 leaf_index >>= write]]

def LeafNode.sign (x : LeafNode) (group_id : Bytes) (leaf_index : Nat) (key : C.Signature.PrivateKey)
    (random : C.Signature.Randomness) : Signing LeafNode := do
  return { x with signature := ← SignWithLabel C key "LeafNodeTBS" (← LeafNodeTBS x group_id leaf_index) random }

/-- 5.3: the public key in the end-entity certificate is `signature_key`. -/
def LeafNode.PermittedCredential : LeafNode → Bool
  | { credential := ⟨.x509, certificates⟩, signature_key, .. } =>
    ∃ info ∈ certificates.head? >>= (·.subjectPublicKeyInfo), info.subjectPublicKey = bitsOfBytesMsb signature_key
  | { credential := ⟨.basic, _⟩, .. } => true

/-- 5.1.2: the algorithm of the key in the end-entity certificate is that of the cipher suite, which `algorithm`
identifies. -/
def LeafNode.PermittedAlgorithm (algorithm : Rfc8017.AlgorithmIdentifier) : LeafNode → Bool
  | { credential := ⟨.x509, certificates⟩, .. } =>
    ∃ info ∈ certificates.head? >>= (·.subjectPublicKeyInfo), info.algorithm = algorithm
  | { credential := ⟨.basic, _⟩, .. } => true

/-- 5.3.1: a new credential is validated, also as a successor where the leaf node replaces `old`. -/
def LeafNode.PermittedIdentity (x : LeafNode) (old : Option LeafNode) (service : AS) : Bool :=
  (∀ y ∈ old, write y.credential ≠ write x.credential) →
    service.validated x.credential x.signature_key ∧ ∀ y ∈ old, service.successor y.credential x.credential

/-- 7.2: a modification of the content is reflected by a change in the signature. -/
def LeafNode.PermittedModification (old new : LeafNode) : Bool := old.signature = new.signature → write old = write new

/-- 13.4: the data of the extension of a type, if the list has it. -/
def extension (extensions : List Extension) (extension_type : ExtensionType) : Option Bytes :=
  (·.extension_data) <$> extensions.find? (·.extension_type = extension_type)

/-- 13.4: the list has no more than one extension of any type. -/
def distinctTypes (extensions : List Extension) : Bool := (extensions.map (·.extension_type)).Nodup

/-- 13.5. -/
def GREASE : List uint16 := [0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A, 0x8A8A, 0x9A9A, 0xAAAA,
  0xBABA, 0xCACA, 0xDADA, 0xEAEA]

def omitsGREASE (values : List uint16) : Bool := ∀ v ∈ values, v ∉ GREASE

/-- 7.2: the creator includes some GREASE values, in the fields that 13.5 lists. -/
def Capabilities.RecommendedGREASE (x : Capabilities) : Bool :=
  ¬omitsGREASE (x.cipher_suites ++ x.extensions ++ x.proposals ++ x.credentials)

/-- 10, 12.4.3: the creator of a KeyPackage or a GroupInfo includes some GREASE extensions. -/
def RecommendedGREASE (extensions : List Extension) : Bool := ¬omitsGREASE (extensions.map (·.extension_type))

/-- 13.5: the representation of a client's own capabilities. -/
def Capabilities.PermittedOwn (x : Capabilities) : Bool :=
  [x.versions, x.cipher_suites, x.extensions, x.proposals, x.credentials].all omitsGREASE

/-- 13.5: `versions` is not among the fields in which GREASE values appear. -/
def LeafNode.PermittedValues (x : LeafNode) : Bool := omitsGREASE x.capabilities.versions

/-- 17.3: the objects in which extensions appear. -/
inductive ExtensionPlace
  | KP | LN | GC | GI
  deriving DecidableEq

/-- Table 9: the column Message(s), for the registered types. -/
def ExtensionType.messages (t : ExtensionType) : Option (List ExtensionPlace) :=
  if t ∈ GREASE then some [.KP, .GI, .LN]
  else [(application_id, [.LN]), (ratchet_tree, [.GI]), (required_capabilities, [.GC]), (external_pub, [.GI]),
    (external_senders, [.GC])].lookup t

/-- 13.5, 17.3: each extension of a registered type may appear in an object of this kind. -/
def PermittedExtensions (place : ExtensionPlace) (extensions : List Extension) : Bool :=
  ∀ e ∈ extensions, ∀ places ∈ ExtensionType.messages e.extension_type, place ∈ places

/-! ## 4 Ratchet tree concepts -/

/-- 4.1: the nodes `k` levels above the leaves in the perfect binary tree of depth `d`. -/
inductive Place (d : Nat) : Nat → Type
  | root : Place d d
  | left {k : Nat} (parent : Place d (k + 1)) : Place d k
  | right {k : Nat} (parent : Place d (k + 1)) : Place d k
  deriving DecidableEq

abbrev Leaf (d : Nat) := Place d 0

/-- 4.1: a node on any level. -/
structure AnyPlace (d : Nat) where
  {k : Nat}
  place : Place d k
  deriving DecidableEq

/-- 4.1.2: a node on a direct path, and its child on the copath. -/
structure Step (d : Nat) where
  {k : Nat}
  node : Place d (k + 1)
  copathChild : Place d k

variable {d k : Nat}

namespace Place

/-- 4.1: the nodes that the subtree with this head contains, from left to right. -/
def subtree : {k : Nat} → Place d k → List (AnyPlace d)
  | 0, L => [⟨L⟩]
  | _ + 1, P => subtree P.left ++ [⟨P⟩] ++ subtree P.right

def leaves : {k : Nat} → Place d k → List (Leaf d)
  | 0, L => [L]
  | _ + 1, P => leaves P.left ++ leaves P.right

/-- 4.1.1: the number of nodes to the left on the same level. -/
def index : {k : Nat} → Place d k → Nat
  | _, root => 0
  | _, left P => 2 * P.index
  | _, right P => 2 * P.index + 1

/-- 4.1.1: the leaf with an index. -/
def leaf (d : Nat) (index : uint32) : Option (Leaf d) := (leaves root)[index.toNat]?

/-- 4.1.2. -/
def steps : {k : Nat} → Place d k → List (Step d)
  | _, root => []
  | _, left P => ⟨P, right P⟩ :: steps P
  | _, right P => ⟨P, left P⟩ :: steps P

def directPath (x : Place d k) : List (AnyPlace d) := x.steps.map fun s => ⟨s.node⟩
def copath (x : Place d k) : List (AnyPlace d) := x.steps.map fun s => ⟨s.copathChild⟩

end Place

/-- 4.1.1: the contents of a ratchet tree of depth `d`, where `none` is a blank node. -/
inductive Tree : Nat → Type
  | leaf (node : Option LeafNode) : Tree 0
  | parent {k : Nat} (node : Option ParentNode) (left right : Tree k) : Tree (k + 1)

structure RatchetTree where
  {d : Nat}
  tree : Tree d

namespace Tree

def left : Tree (k + 1) → Tree k | parent _ left _ => left
def right : Tree (k + 1) → Tree k | parent _ _ right => right

variable (t : Tree d)

/-- 4.1. -/
def subtree : {k : Nat} → Place d k → Tree k
  | _, .root => t
  | _, .left P => (subtree P).left
  | _, .right P => (subtree P).right

/-- 4.1.1: the value of a node. -/
def leafNode (L : Leaf d) : Option LeafNode := match t.subtree L with | leaf node => node
def parentNode (P : Place d (k + 1)) : Option ParentNode := match t.subtree P with | parent node .. => node

def encryption_key : AnyPlace d → Option HPKEPublicKey
  | @AnyPlace.mk _ 0 L => (·.encryption_key) <$> t.leafNode L
  | @AnyPlace.mk _ (_ + 1) P => (·.encryption_key) <$> t.parentNode P

/-- 4.1.1: the tree with another subtree or another value at a node. -/
def replace : {k : Nat} → Place d k → Tree k → Tree d
  | _, .root, s => s
  | _, .left P, s => replace P (parent (t.parentNode P) s (t.subtree P).right)
  | _, .right P, s => replace P (parent (t.parentNode P) (t.subtree P).left s)

def setLeaf (L : Leaf d) (node : Option LeafNode) : Tree d := t.replace L (leaf node)
def setParent (P : Place d (k + 1)) (node : Option ParentNode) : Tree d :=
  t.replace P (parent node (t.subtree P).left (t.subtree P).right)

/-- 4.1.1. -/
def resolution : {k : Nat} → Place d k → List (AnyPlace d)
  | 0, L => if (t.leafNode L).isSome then [⟨L⟩] else []
  | _ + 1, P =>
    match t.parentNode P with
    | some node => ⟨P⟩ :: (node.unmerged_leaves.filterMap (Place.leaf d)).map (⟨·⟩)
    | none => resolution P.left ++ resolution P.right

/-- 4.1.2. -/
def filteredDirectPath (L : Leaf d) : List (Step d) := L.steps.filter (t.resolution ·.copathChild ≠ [])

/-- 4.2: the leaves that members occupy. -/
def members : List (Leaf d × LeafNode) := (Place.leaves .root).filterMap fun L => (L, ·) <$> t.leafNode L

def member (leaf_index : uint32) : Option (Leaf d × LeafNode) := do
  let L ← Place.leaf d leaf_index
  return (L, ← t.leafNode L)

/-- 4.1.1: the key in each non-blank node is a public key for the HPKE scheme in use. -/
def PermittedPublicKeys : Bool :=
  ∀ x ∈ Place.subtree .root, ∀ key ∈ t.encryption_key x, (decode _ key >>= C.KEM.DeserializePublicKey).isSome

/-- 16.12: the members who have acknowledged a Commit include one from each subtree rooted in a copath node of the
UpdatePath. -/
def acknowledged (sender : Leaf d) (members : List (Leaf d)) : Bool :=
  ∀ x ∈ t.filteredDirectPath sender, ∃ L ∈ members, L ∈ x.copathChild.leaves

/-- 16.7: the encryption and signature keys in the nodes are distinct from one another. -/
def PermittedKeys : Bool :=
  ((Place.subtree .root).filterMap t.encryption_key ++ t.members.map (·.2.signature_key)).Nodup

end Tree

/-- 4.2: the private keys that a member knows, each with its public key. -/
abbrev PrivateKeys := List (HPKEPublicKey × C.KEM.PrivateKey)

/-! ## 8, 8.1 Key derivation functions and the group context -/

/-- 8. -/
def KDFLabel (Label Context : Bytes) (Length : Nat) : Option Bytes := do
  let length ← uint 16 Length
  let label := "MLS 1.0 " ++ Label
  let context := Context
  struct [write length, write label, write context]

def ExpandWithLabel (Secret Label Context : Bytes) (Length : Nat) : Option (Vector Byte Length) := do
  C.Expand Secret (← KDFLabel Label Context Length) Length

def DeriveSecret (Secret Label : Bytes) : Option C.Secret := ExpandWithLabel C Secret Label "" C.KDF.Nh

def zero : C.Secret := .replicate _ 0

/-- 6: the field `ProtocolVersion version = mls10`. -/
structure Version where

instance : Syntax Version where
  write _ := write mls10
  read := do if (← read) = mls10 then return {} else failure

/-- 8.1. -/
structure GroupContext where
  version : Version := {}
  cipher_suite : CipherSuite
  group_id : Bytes
  epoch : uint64
  tree_hash : Bytes
  confirmed_transcript_hash : Bytes
  extensions : List Extension

instance : Syntax GroupContext :=
  fields version cipher_suite group_id epoch tree_hash confirmed_transcript_hash extensions

/-- 13.5. -/
def GroupContext.PermittedValues (x : GroupContext) : Bool :=
  omitsGREASE (x.cipher_suite :: x.extensions.map (·.extension_type))

/-! ## 7.3 Leaf node validation -/

/-- Table 10. -/
inductive ProposalType
  | add | update | remove | psk | reinit | external_init | group_context_extensions
  deriving DecidableEq

instance : Syntax ProposalType := enum uint16 [(.add, 0x0001), (.update, 0x0002), (.remove, 0x0003), (.psk, 0x0004),
  (.reinit, 0x0005), (.external_init, 0x0006), (.group_context_extensions, 0x0007)]

/-- 7.2: the default types. -/
def defaultProposals : List uint16 := [0x0001, 0x0002, 0x0003, 0x0004, 0x0005, 0x0006, 0x0007]
def defaultExtensions : List ExtensionType :=
  [.application_id, .ratchet_tree, .required_capabilities, .external_pub, .external_senders]

def Capabilities.omitsDefaults (x : Capabilities) : Bool :=
  x.proposals.all (· ∉ defaultProposals) ∧ x.extensions.all (· ∉ defaultExtensions)

/-- 7.2, 13.4: `x` has all values of `y`, where the default types count as listed. -/
def Capabilities.includes (x y : Capabilities) : Bool :=
  y.versions ⊆ x.versions ∧ y.cipher_suites ⊆ x.cipher_suites ∧ y.extensions ⊆ defaultExtensions ++ x.extensions ∧
  y.proposals ⊆ defaultProposals ++ x.proposals ∧ y.credentials ⊆ x.credentials

/-- 7.2: the client lists all values that it supports. -/
def Capabilities.PermittedListing (x own : Capabilities) : Bool := x.includes own

/-- 7.2: `capabilities` includes the types of the non-default extensions and of the credential of the node. -/
def LeafNode.PermittedCapabilities (x : LeafNode) : Bool :=
  (∀ e ∈ x.extensions, e.extension_type ∈ defaultExtensions ++ x.capabilities.extensions) ∧
  x.credential.credential_type.value ∈ x.capabilities.credentials

/-- 13.3: a type of credential that is used in the group is supported by all members. -/
def Tree.PermittedCredentialType (t : Tree d) (x : CredentialType) : Bool :=
  ∀ y ∈ t.members, x.value ∈ y.2.capabilities.credentials

/-- 13.4: a member supports each extension in use by the group. -/
def PermittedGroupExtensions (extensions : List Extension) (member : Capabilities) : Bool :=
  ∀ e ∈ extensions, e.extension_type ∈ defaultExtensions ++ member.extensions

/-- 12.2, 13.2: a type of proposal in a Commit, with the capabilities of the members that will process it. -/
def PermittedProposalType (proposal_type : uint16) (processing : List Capabilities) : Bool :=
  proposal_type ∈ defaultProposals ∨ ∀ x ∈ processing, proposal_type ∈ x.proposals

/-- 11.1. -/
structure RequiredCapabilities where
  extension_types : List ExtensionType
  proposal_types : List uint16
  credential_types : List uint16

instance : Syntax RequiredCapabilities := fields extension_types proposal_types credential_types

/-- 7.3: the validity of the node `x` at the leaf `L` of the tree of a group, but for the steps on the credential,
the lifetime and `leaf_node_source`. -/
def LeafNode.validate (context : GroupContext) (t : Tree d) (L : Leaf d) (x : LeafNode) : Option Unit := do
  let others := (t.members.filter (·.1 ≠ L)).map (·.2)
  let supported := defaultExtensions ++ x.capabilities.extensions
  -- the signature
  VerifyWithLabel C x.signature_key "LeafNodeTBS" (← LeafNodeTBS x context.group_id L.index) x.signature
  -- the parameters of the group
  guard (mls10 ∈ x.capabilities.versions ∧ context.cipher_suite ∈ x.capabilities.cipher_suites)
  guard (∀ e ∈ context.extensions, e.extension_type ∈ supported)
  if let some data := extension context.extensions .required_capabilities then
    let required ← decode RequiredCapabilities data
    guard (required.extension_types ⊆ supported)
    guard (required.proposal_types ⊆ defaultProposals ++ x.capabilities.proposals)
    guard (required.credential_types ⊆ x.capabilities.credentials)
  -- the credential types
  guard (∀ y ∈ x :: others, x.credential.credential_type.value ∈ y.capabilities.credentials)
  guard (∀ y ∈ others, y.credential.credential_type.value ∈ x.capabilities.credentials)
  -- the extensions
  guard (∀ e ∈ x.extensions, e.extension_type ∈ supported)
  -- the unique fields
  guard (∀ y ∈ others, y.signature_key ≠ x.signature_key ∧ y.encryption_key ≠ x.encryption_key)

def Tree.validateLeaves (context : GroupContext) (t : Tree d) : Option Unit :=
  t.members.forM fun (L, x) => x.validate C context t L

/-- 7.3: the current time is within the range. -/
def Lifetime.covers (x : Lifetime) (now : uint64) : Bool := x.not_before ≤ now ∧ now ≤ x.not_after

def LeafNode.current (now : uint64) : LeafNode → Bool
  | { leaf_node_source := .key_package, select := lifetime, .. } => lifetime.covers now
  | _ => true

/-- 7.3: the lifetimes in the ratchet tree of a group that the client is joining. -/
def Tree.RecommendedCurrent (t : Tree d) (now : uint64) : Bool := ∀ x ∈ t.members, x.2.current now

/-- 7.2: the total lifetime is not longer than the maximum. -/
def Lifetime.atMost (x : Lifetime) (maximum : Nat) : Bool := x.not_after.toNat ≤ x.not_before.toNat + maximum

/-! ## 7.7 to 7.9 Adding and removing leaves, tree hashes, parent hashes -/

/-- 7.7. -/
def Tree.blank : (d : Nat) → Tree d
  | 0 => leaf none
  | d + 1 => parent none (blank d) (blank d)

def Tree.extend (t : Tree d) : Tree (d + 1) := parent none t (blank d)
def Tree.truncate (t : Tree (d + 1)) : Tree d := t.left

/-- 7.7: the right subtree can be removed when it has no non-blank nodes. -/
def Tree.PermittedTruncation (t : Tree (d + 1)) : Bool :=
  ∀ x ∈ (Place.right .root).subtree, t.encryption_key x = none

/-- 7.8. -/
inductive NodeType
  | leaf | parent
  deriving DecidableEq

instance : Syntax NodeType := enum uint8 [(.leaf, 1), (.parent, 2)]

def LeafNodeHashInput (leaf_index : Nat) (leaf_node : Option LeafNode) : Option Bytes :=
  struct [uint 32 leaf_index >>= write, write leaf_node]

def ParentNodeHashInput (parent_node : Option ParentNode) (left_hash right_hash : Bytes) : Option Bytes :=
  struct [write parent_node, write left_hash, write right_hash]

def TreeHashInput (node_type : NodeType) (select : Option Bytes) : Option Bytes := struct [write node_type, select]

def treeHash (t : Tree d) : {k : Nat} → Place d k → Option (Vector Byte C.hash.L)
  | 0, L => do C.Hash (← TreeHashInput .leaf (LeafNodeHashInput L.index (t.leafNode L)))
  | _ + 1, P => do
    let (left_hash, right_hash) := (← treeHash t P.left, ← treeHash t P.right)
    C.Hash (← TreeHashInput .parent (ParentNodeHashInput (t.parentNode P) left_hash right_hash))

/-- 7.9: the tree without these entries in `unmerged_leaves`. -/
def Tree.removeUnmerged (leaves : List uint32) : {k : Nat} → Tree k → Tree k
  | _, leaf node => leaf node
  | _, parent node left right =>
    parent (node.map fun P => { P with unmerged_leaves := P.unmerged_leaves.filter (· ∉ leaves) })
      (left.removeUnmerged leaves) (right.removeUnmerged leaves)

def original_sibling_tree_hash (t : Tree d) (P : ParentNode) (S : Place d k) : Option (Vector Byte C.hash.L) :=
  let blanked := (P.unmerged_leaves.filterMap (Place.leaf d)).foldl (·.setLeaf · none) t
  treeHash C (blanked.removeUnmerged P.unmerged_leaves) S

def ParentHashInput (encryption_key : HPKEPublicKey) (parent_hash original_sibling_tree_hash : Bytes) : Option Bytes :=
  struct [write encryption_key, write parent_hash, write original_sibling_tree_hash]

/-- 7.9: the parent hash of `P` with copath child `S`. -/
def parentHash (t : Tree d) (P : ParentNode) (S : Place d k) : Option (Vector Byte C.hash.L) := do
  C.Hash (← ParentHashInput P.encryption_key P.parent_hash (← original_sibling_tree_hash C t P S))

/-- 7.9: the value of `P` for its parent hash, in which `parent_hash` is zero-length if `P` is the root. -/
def Tree.hashedNode (t : Tree d) (P : Place d (k + 1)) : Option ParentNode :=
  (t.parentNode P).map fun node => if k + 1 = d then { node with parent_hash := "" } else node

/-- 7.9.1: the field, in the nodes that have it. -/
def LeafNode.parent_hash : LeafNode → Option Bytes
  | { leaf_node_source := .commit, select := parent_hash, .. } => parent_hash
  | _ => none

def Tree.parent_hash (t : Tree d) : AnyPlace d → Option Bytes
  | @AnyPlace.mk _ 0 L => t.leafNode L >>= (·.parent_hash)
  | @AnyPlace.mk _ (_ + 1) P => (·.parent_hash) <$> t.parentNode P

/-- 7.5, 7.9: the field `parent_hash` of the root is empty. -/
def Tree.PermittedRoot : {d : Nat} → Tree d → Bool
  | _, leaf _ => true
  | _, parent root _ _ => ∀ P ∈ root, P.parent_hash = []

/-- 7.9.2: the parent hash in `D` is valid with respect to `P`, which has the children `C'` and `S`. -/
def validLink (t : Tree d) (D : AnyPlace d) (P : ParentNode) (C' S : Place d k) : Option Unit := do
  let unmerged := (P.unmerged_leaves.filterMap (Place.leaf d)).map AnyPlace.mk
  let intersection := unmerged.filter (· ∈ C'.subtree)
  let rest := (t.resolution C').filter (· ≠ D)
  guard (D ∈ t.resolution C' ∧ D ∈ C'.subtree)
  guard (intersection ⊆ rest ∧ rest ⊆ intersection)
  guard ((← t.parent_hash D) = (← parentHash C t P S))

def validWithRespectTo (t : Tree d) (D : AnyPlace d) (P : Place d (k + 1)) : Option Unit := do
  let node ← t.hashedNode P
  validLink C t D node P.left P.right <|> validLink C t D node P.right P.left

/-- 7.9.2: the node can be chained back to a leaf. -/
inductive ParentHashValid (t : Tree d) : AnyPlace d → Prop
  | leaf (L : Leaf d) : ParentHashValid t ⟨L⟩
  | link {k : Nat} {D : AnyPlace d} {P : Place d (k + 1)} :
    ParentHashValid t D → (validWithRespectTo C t D P).isSome → ParentHashValid t ⟨P⟩

/-- 7.9.2: the check "top down" of all parent nodes in a subtree. -/
def verifyParentHashes (t : Tree d) : {k : Nat} → Place d k → Option Unit
  | 0, _ => pure ()
  | _ + 1, P => do
    if (t.parentNode P).isSome then guard (P.subtree.countP (validWithRespectTo C t · P |>.isSome) = 1)
    verifyParentHashes t P.left
    verifyParentHashes t P.right

namespace BottomUp

/-- 7.9.2: the parent nodes in the chain that goes up from `D` through these ancestors. -/
def chain (t : Tree d) (D : AnyPlace d) : List (Step d) → List (AnyPlace d)
  | [] => []
  | x :: above =>
    if (validWithRespectTo C t D x.node).isSome then ⟨x.node⟩ :: chain t ⟨x.node⟩ above else chain t D above

/-- 7.9.2: the check "bottom up". -/
def verifyParentHashes (t : Tree d) : Option Unit :=
  guard (∀ P ∈ Place.subtree .root, P.k ≠ 0 → (t.encryption_key P).isSome →
    (Place.leaves .root).countP (fun L => P ∈ chain C t ⟨L⟩ L.steps) = 1)

end BottomUp

/-! ## 7.4 to 7.6 Update paths -/

/-- 7.6. -/
structure UpdatePathNode where
  encryption_key : HPKEPublicKey
  encrypted_path_secret : List HPKECiphertext

instance : Syntax UpdatePathNode := fields encryption_key encrypted_path_secret

structure UpdatePath where
  leaf_node : LeafNode
  nodes : List UpdatePathNode

instance : Syntax UpdatePath := fields leaf_node nodes

/-- 7.4. -/
def path_secret (path_secret_0 : Bytes) : (n : Nat) → Option Bytes
  | 0 => path_secret_0
  | n + 1 => do return ← DeriveSecret C (← path_secret path_secret_0 n) "path"

def nodeKeyPair (path_secret : Bytes) : Option (C.KEM.PrivateKey × HPKEPublicKey) := do
  let node_secret ← DeriveSecret C path_secret "node"
  C.DeriveKeyPair node_secret

def Tree.blankDirectPath (t : Tree d) (L : Leaf d) : Tree d := L.steps.foldl (·.setParent ·.node none) t

/-- 7.5: steps 1 to 3 of both the sender and the recipient. The result has the parent hash for the leaf. -/
def setDirectPath (t : Tree d) (sender : Leaf d) (keys : List HPKEPublicKey) : Option (Tree d × Bytes) := do
  let path := t.filteredDirectPath sender
  guard (keys.length = path.length)
  -- 1.
  let mut t := t.blankDirectPath sender
  -- 2., 3.
  let mut parent_hash : Bytes := ""
  for (x, key) in (path.zip keys).reverse do
    let P : ParentNode := { encryption_key := key, parent_hash, unmerged_leaves := [] }
    t := t.setParent x.node P
    parent_hash ← parentHash C t P x.copathChild
  return (t, parent_hash)

/-- 7.5: the sender updates its direct path. `leaf_node` has the changes that the application specifies. -/
def updateDirectPath (t : Tree d) (sender : Leaf d) (leaf_node : LeafNode) (group_id : Bytes)
    (signature_priv : C.Signature.PrivateKey) (path_secret_0 : C.Secret) (leafRandom : C.KEM.KeyRandom)
    (signRandom : C.Signature.Randomness) : Signing (Tree d × LeafNode × PrivateKeys C) := do
  -- 1., 2., 3.
  let pairs ← (List.range (t.filteredDirectPath sender).length).mapM fun n => do
    nodeKeyPair C (← path_secret C path_secret_0 n)
  let (t, parent_hash) ← setDirectPath C t sender (pairs.map (·.2))
  -- 4.
  let (leaf_priv, leaf_pub) ← C.KEM.GenerateKeyPair leafRandom
  let encryption_key := C.KEM.SerializePublicKey leaf_pub
  let leaf_node := { leaf_node with leaf_node_source := .commit, encryption_key, select := parent_hash }
  let leaf_node : LeafNode ← leaf_node.sign C group_id sender.index signature_priv signRandom
  return (t.setLeaf sender leaf_node, leaf_node, (encryption_key, leaf_priv) :: pairs.map Prod.swap)

/-- 7.5, 7.6: the public keys in the resolution of a copath node, without the new members. -/
def recipients (t : Tree d) (added : List (Leaf d)) (x : Step d) : Option (List HPKEPublicKey) :=
  ((t.resolution x.copathChild).filter (· ∉ added.map AnyPlace.mk)).mapM t.encryption_key

/-- 7.5: the sender encrypts path secrets to the group, with `random n m` for node `n` and recipient `m`. -/
def encryptPathSecrets (t : Tree d) (sender : Leaf d) (added : List (Leaf d)) (group_context : GroupContext)
    (path_secret_0 : C.Secret) (random : Nat → Nat → C.KEM.EncapRandom) : Option (List UpdatePathNode) :=
  (t.filteredDirectPath sender).zipIdx.mapM fun (x, n) => do
    -- 1.
    let resolution ← recipients t added x
    -- 2.
    let encrypted_path_secret ← resolution.zipIdx.mapM fun (node_public_key, m) => do
      EncryptWithLabel C node_public_key "UpdatePathNode" (← write group_context) (← path_secret C path_secret_0 n)
        (random n m)
    return ⟨← t.encryption_key ⟨x.node⟩, encrypted_path_secret⟩

/-- 7.5: the recipient merges the UpdatePath into the tree. -/
def mergeUpdatePath (t : Tree d) (sender : Leaf d) (path : UpdatePath) : Option (Tree d) := do
  -- 1., 2., 3.
  let (t, parent_hash) ← setDirectPath C t sender (path.nodes.map (·.encryption_key))
  guard (path.leaf_node.parent_hash = some parent_hash)
  return t.setLeaf sender path.leaf_node

/-- 7.5: steps 4 to 7 of decryption, for the nodes from the first that has a known path secret. The result has the
next path secret. -/
def derivePrivateKeys (t : Tree d) (path : List (Step d)) (secret : Bytes) : Option (PrivateKeys C × Bytes) := do
  let keys ← path.zipIdx.mapM fun (x, n) => do
    -- 4., 5.
    let (node_priv, node_pub) ← nodeKeyPair C (← path_secret C secret n)
    -- 6.
    guard (t.encryption_key ⟨x.node⟩ = some node_pub)
    -- 7.
    return (node_pub, node_priv)
  return (keys, ← path_secret C secret path.length)

/-- 7.5: the recipient decrypts the path secrets, in the tree after the merge. -/
def decryptPathSecrets (t : Tree d) (sender recipient : Leaf d) (added : List (Leaf d)) (group_context : GroupContext)
    (path : UpdatePath) (keys : PrivateKeys C) : Option (PrivateKeys C × Bytes) := do
  let nodes := (t.filteredDirectPath sender).zip path.nodes
  for (x, node) in nodes do
    guard (node.encrypted_path_secret.length = (← recipients t added x).length)
  -- 1.
  let nodes := nodes.dropWhile (recipient ∉ ·.1.copathChild.leaves)
  let (x, node) ← nodes.head?
  -- 2.
  let (node_private_key, c) ← ((← recipients t added x).zip node.encrypted_path_secret).findSome? fun (key, c) =>
    (·, c) <$> keys.lookup key
  -- 3.
  let secret ← DecryptWithLabel C node_private_key "UpdatePathNode" (← write group_context) c.kem_output c.ciphertext
  -- 4., 5., 6., 7.
  derivePrivateKeys C t (nodes.map (·.1)) secret

/-- 7.5: outdated key pairs are deleted. -/
def deleteOutdated (t : Tree d) (keys : PrivateKeys C) : PrivateKeys C :=
  keys.filter fun (key, _) => ∃ x ∈ Place.subtree .root, t.encryption_key x = some key

/-! ## 8 Key schedule -/

/-- Figure 22. -/
def joiner_secret (init_secret commit_secret : Bytes) (context : GroupContext) : Option C.Secret := do
  ExpandWithLabel C (← C.Extract init_secret commit_secret) "joiner" (← write context) C.KDF.Nh

def welcome_secret (joiner_secret psk_secret : Bytes) : Option C.Secret := do
  DeriveSecret C (← C.Extract joiner_secret psk_secret) "welcome"

def epoch_secret (joiner_secret psk_secret : Bytes) (context : GroupContext) : Option C.Secret := do
  ExpandWithLabel C (← C.Extract joiner_secret psk_secret) "epoch" (← write context) C.KDF.Nh

/-- Table 4, and the init secret of Figure 22. -/
structure EpochSecrets where
  (sender_data_secret encryption_secret exporter_secret external_secret confirmation_key membership_key : C.Secret)
  (resumption_psk epoch_authenticator init_secret : C.Secret)

def deriveSecrets (epoch_secret : C.Secret) : Option (EpochSecrets C) := do
  return {
    sender_data_secret := ← DeriveSecret C epoch_secret "sender data"
    encryption_secret := ← DeriveSecret C epoch_secret "encryption"
    exporter_secret := ← DeriveSecret C epoch_secret "exporter"
    external_secret := ← DeriveSecret C epoch_secret "external"
    confirmation_key := ← DeriveSecret C epoch_secret "confirm"
    membership_key := ← DeriveSecret C epoch_secret "membership"
    resumption_psk := ← DeriveSecret C epoch_secret "resumption"
    epoch_authenticator := ← DeriveSecret C epoch_secret "authentication"
    init_secret := ← DeriveSecret C epoch_secret "init" }

/-- 8: `external_priv` and `external_pub`. -/
def externalKeyPair (external_secret : C.Secret) := C.DeriveKeyPair external_secret

/-- 8.3. -/
def exportInitSecret {ROLE : Rfc9180.Role} (context : Rfc9180.Context C.HPKE ROLE) : Option C.Secret :=
  if h : _ then context.Export "MLS 1.0 external init secret" C.KDF.Nh h else none

def externalInitS (external_pub : HPKEPublicKey) (random : C.KEM.EncapRandom) : Option (Bytes × C.Secret) := do
  let (kem_output, context) ← C.SetupBaseS external_pub "" random
  return (kem_output, ← exportInitSecret C context)

def externalInitR (kem_output : Bytes) (external_priv : C.KEM.PrivateKey) : Option C.Secret := do
  let context ← C.SetupBaseR kem_output external_priv ""
  exportInitSecret C context

/-- 8.4. -/
inductive PSKType
  | external | resumption
  deriving DecidableEq

instance : Syntax PSKType := enum uint8 [(.external, 1), (.resumption, 2)]

abbrev ResumptionPSKUsage := uint8

namespace ResumptionPSKUsage
def application : ResumptionPSKUsage := 1
def reinit : ResumptionPSKUsage := 2
def branch : ResumptionPSKUsage := 3
end ResumptionPSKUsage

structure PreSharedKeyID.Resumption where
  usage : ResumptionPSKUsage
  psk_group_id : Bytes
  psk_epoch : uint64

instance : Syntax PreSharedKeyID.Resumption := fields usage psk_group_id psk_epoch

abbrev PreSharedKeyID.Select : PSKType → Type
  | .external => Bytes -- psk_id
  | .resumption => Resumption

instance : ∀ t, Syntax (PreSharedKeyID.Select t)
  | .external | .resumption => inferInstance

structure PreSharedKeyID where
  psktype : PSKType
  select : PreSharedKeyID.Select psktype
  psk_nonce : Bytes

instance : Syntax PreSharedKeyID := fields psktype select psk_nonce

def PSKLabel (id : PreSharedKeyID) (index count : Nat) : Option Bytes :=
  struct [write id, uint 16 index >>= write, uint 16 count >>= write]

def psk_secret (psks : List (PreSharedKeyID × Bytes)) : Option C.Secret :=
  psks.zipIdx.foldlM (init := zero C) fun psk_secret ((id, psk), i) => do
    let psk_extracted ← C.Extract (zero C) psk
    let psk_input ← ExpandWithLabel C psk_extracted "derived psk" (← PSKLabel id i psks.length) C.KDF.Nh
    C.Extract psk_input psk_secret

/-- 8.4: the PSKs that a client possesses, and the secret from a list of identifiers. -/
abbrev PSKs := PreSharedKeyID → Option Bytes

def PSKs.secret (available : PSKs) (ids : List PreSharedKeyID) : Option C.Secret := do
  psk_secret C (← ids.mapM fun id => (id, ·) <$> available id)

/-- 8.4: external PSKs under their `psk_id`, and the `resumption_psk` of epochs. -/
def PSKs.of (external : Bytes → Option Bytes) (epochs : List (GroupContext × Bytes)) : PSKs
  | ⟨.external, psk_id, _⟩ => external psk_id
  | ⟨.resumption, id, _⟩ => (·.2) <$> epochs.find? fun (x, _) => x.group_id = id.psk_group_id ∧ x.epoch = id.psk_epoch

/-- 8.4, 11.2, 11.3, 12.4.1: the identifier of the resumption PSK of an epoch. -/
def resumptionID (context : GroupContext) (usage : ResumptionPSKUsage) (psk_nonce : RBG C.KDF.Nh) :
    Option PreSharedKeyID := do
  return ⟨.resumption, ⟨usage, context.group_id, context.epoch⟩, ← psk_nonce⟩

/-- 8.4: a usage that a sender chooses. -/
def ResumptionPSKUsage.Permitted (usage : ResumptionPSKUsage) : Bool := usage ∈ [application, reinit, branch]

/-- 8.4: the identifiers from all the times that a client has injected a PSK. -/
def PermittedNonces (injected : List PreSharedKeyID) : Bool := (injected.map (·.psk_nonce)).Nodup

/-- 8.5. -/
def MLS_Exporter (exporter_secret : C.Secret) (Label Context : Bytes) (Length : Nat) : Option (Vector Byte Length) := do
  ExpandWithLabel C (← DeriveSecret C exporter_secret Label) "exported" (← C.Hash Context) Length

/-- 8.5: the labels for the different purposes of exported secrets. -/
def RecommendedLabels (labels : List Bytes) : Bool := labels.Nodup

/-- 8.6: the `resumption_psk` is stored for no more past epochs of the group than the upper limit. -/
def RecommendedEpochs (epochs : List (GroupContext × Bytes)) (current : GroupContext) (maximum : Nat) : Bool :=
  epochs.countP (fun (x, _) => x.group_id = current.group_id ∧ x.epoch < current.epoch) ≤ maximum

/-! ## 9 Secret tree -/

/-- Figure 25. -/
def tree_node_secret (encryption_secret : C.Secret) : {k : Nat} → Place d k → Option C.Secret
  | _, .root => encryption_secret
  | _, .left N => do ExpandWithLabel C (← tree_node_secret encryption_secret N) "tree" "left" C.KDF.Nh
  | _, .right N => do ExpandWithLabel C (← tree_node_secret encryption_secret N) "tree" "right" C.KDF.Nh

/-- Figure 26. -/
def handshake_ratchet_secret_0 (tree_node_secret : C.Secret) :=
  ExpandWithLabel C tree_node_secret "handshake" "" C.KDF.Nh
def application_ratchet_secret_0 (tree_node_secret : C.Secret) :=
  ExpandWithLabel C tree_node_secret "application" "" C.KDF.Nh

/-- 9.1. -/
def DeriveTreeSecret (Secret Label : Bytes) (Generation : uint32) (Length : Nat) : Option (Vector Byte Length) := do
  ExpandWithLabel C Secret Label (← write Generation) Length

def ratchet_secret (ratchet_secret_0 : C.Secret) : (j : Nat) → Option C.Secret
  | 0 => ratchet_secret_0
  | j + 1 => do DeriveTreeSecret C (← ratchet_secret ratchet_secret_0 j) "secret" (← uint 32 j) C.KDF.Nh

def ratchet_nonce (ratchet_secret : C.Secret) (j : uint32) := DeriveTreeSecret C ratchet_secret "nonce" j C.AEAD.Nn
def ratchet_key (ratchet_secret : C.Secret) (j : uint32) := DeriveTreeSecret C ratchet_secret "key" j C.AEAD.Nk

/-- 9.1: the generations of all messages that are encrypted with one ratchet. -/
def PermittedGenerations (generations : List uint32) : Bool := generations.Nodup

/-- 15.3: a new message moves the ratchet forward from its current generation by no more than the maximum. -/
def RecommendedSteps (current generation : uint32) (maximum : Nat) : Bool := generation.toNat ≤ current.toNat + maximum

/-- 9.1: the generations of the messages that a sender encrypts with one ratchet, in the order of sending. -/
def PermittedSequence (generations : List uint32) : Bool := generations.map (·.toNat) = List.range generations.length

/-- 9.2: the secrets of the secret tree and the values in a ratchet. -/
inductive TreeValue (d : Nat)
  | node (x : AnyPlace d)
  | secret (j : Nat) | nonce (j : Nat) | key (j : Nat)

/-- 9.2: the values that a message consumes which uses the key and nonce `j` in a ratchet of the leaf `L`. -/
def consumed (L : Leaf d) (j : Nat) : List (TreeValue d) :=
  (⟨L⟩ :: L.directPath).map .node ++ (List.range (j + 1)).map .secret ++ [.nonce j, .key j]

/-! ## 10 Key packages -/

/-- 10. -/
structure KeyPackage where
  version : ProtocolVersion
  cipher_suite : CipherSuite
  init_key : HPKEPublicKey
  leaf_node : LeafNode
  extensions : List Extension
  signature : Bytes

instance : Syntax KeyPackage := fields version cipher_suite init_key leaf_node extensions signature

def KeyPackageTBS (x : KeyPackage) : Option Bytes :=
  struct [write x.version, write x.cipher_suite, write x.init_key, write x.leaf_node, write x.extensions]

def KeyPackage.sign (x : KeyPackage) (key : C.Signature.PrivateKey) (random : C.Signature.Randomness) :
    Signing KeyPackage := do
  return { x with signature := ← SignWithLabel C key "KeyPackageTBS" (← KeyPackageTBS x) random }

/-- 10: what the creator has to list in `capabilities`. -/
def KeyPackage.listsExtensions (x : KeyPackage) : Bool :=
  ∀ e ∈ x.extensions ++ x.leaf_node.extensions,
    e.extension_type ∈ defaultExtensions ++ x.leaf_node.capabilities.extensions

/-- 10: the three public keys are keys for the cipher suite that the KeyPackage names. -/
def KeyPackage.PermittedKeys (x : KeyPackage) : Bool :=
  x.cipher_suite = C.value ∧
  (∀ key ∈ [x.init_key, x.leaf_node.encryption_key], (decode _ key >>= C.KEM.DeserializePublicKey).isSome) ∧
  (C.signaturePublicKey x.leaf_node.signature_key).isSome

/-- 10, 13.4: the client supports all parameters that it advertises, but for GREASE values. -/
def KeyPackage.PermittedSupport (x : KeyPackage) (own : Capabilities) : Bool :=
  let { versions, cipher_suites, extensions, proposals, credentials } := x.leaf_node.capabilities
  let real := List.filter (· ∉ GREASE)
  own.includes ⟨x.version :: versions, x.cipher_suite :: real cipher_suites, real extensions, real proposals,
    real credentials⟩

/-- 13.5. -/
def KeyPackage.PermittedValues (x : KeyPackage) : Bool :=
  omitsGREASE [x.version, x.cipher_suite] ∧ x.leaf_node.PermittedValues

/-- 10: the KeyPackages that a client has created. -/
def PermittedInitKeys (created : List KeyPackage) : Bool := (created.map (·.init_key)).Nodup

/-- 10: the KeyPackages from all the times that a client has been added to a group. -/
def RecommendedUses (used lastResort : List KeyPackageRef) : Bool := (used.filter (· ∉ lastResort)).Nodup

/-- 5.2. -/
def KeyPackage.ref (x : KeyPackage) : Option KeyPackageRef := do return ← MakeKeyPackageRef C (← write x)

/-- 10.1, where the rest of 7.3 is checked in the tree to which the leaf node is added. -/
def KeyPackage.validate (x : KeyPackage) (context : GroupContext) : Option Unit := do
  guard (x.cipher_suite = context.cipher_suite ∧ x.version = mls10)
  guard (x.leaf_node.leaf_node_source = .key_package)
  VerifyWithLabel C x.leaf_node.signature_key "KeyPackageTBS" (← KeyPackageTBS x) x.signature
  guard (x.leaf_node.encryption_key ≠ x.init_key)

/-! ## 12.1, 12.4 The structures of proposals, Commits and Welcome messages -/

/-- 12.1.1. -/
structure Add where
  key_package : KeyPackage

instance : Syntax Add := fields key_package

/-- 12.1.2. -/
structure Update where
  leaf_node : LeafNode

instance : Syntax Update := fields leaf_node

/-- 12.1.3. -/
structure Remove where
  removed : uint32

instance : Syntax Remove := fields removed

/-- 12.1.4. -/
structure PreSharedKey where
  psk : PreSharedKeyID

instance : Syntax PreSharedKey := fields psk

/-- 12.1.5. -/
structure ReInit where
  group_id : Bytes
  version : ProtocolVersion
  cipher_suite : CipherSuite
  extensions : List Extension

instance : Syntax ReInit := fields group_id version cipher_suite extensions

/-- 13.5: `version` is not among the fields in which GREASE values appear. -/
def ReInit.PermittedVersion (x : ReInit) : Bool := omitsGREASE [x.version]

/-- 12.1.6. -/
structure ExternalInit where
  kem_output : Bytes

instance : Syntax ExternalInit := fields kem_output

/-- 12.1.7. -/
structure GroupContextExtensions where
  extensions : List Extension

instance : Syntax GroupContextExtensions := fields extensions

/-- 12.1. -/
abbrev Proposal.Select : ProposalType → Type
  | .add => Add
  | .update => Update
  | .remove => Remove
  | .psk => PreSharedKey
  | .reinit => ReInit
  | .external_init => ExternalInit
  | .group_context_extensions => GroupContextExtensions

instance : ∀ t, Syntax (Proposal.Select t)
  | .add | .update | .remove | .psk | .reinit | .external_init | .group_context_extensions => inferInstance

structure Proposal where
  proposal_type : ProposalType
  select : Proposal.Select proposal_type

instance : Syntax Proposal := fields proposal_type select

/-- 13.5: a proposal has no GREASE value for a cipher suite or among the extensions of a group. -/
def Proposal.PermittedValues : Proposal → Bool
  | ⟨.add, x⟩ => omitsGREASE [x.key_package.cipher_suite]
  | ⟨.reinit, x⟩ => omitsGREASE (x.cipher_suite :: x.extensions.map (·.extension_type))
  | ⟨.group_context_extensions, x⟩ => omitsGREASE (x.extensions.map (·.extension_type))
  | _ => true

/-- 12.1.8. -/
def externalSenderTypes : List ProposalType := [.add, .remove, .psk, .reinit, .group_context_extensions]

/-- 12.1.8.1. -/
structure ExternalSender where
  signature_key : SignaturePublicKey
  credential : Credential

instance : Syntax ExternalSender := fields signature_key credential

abbrev external_senders := List ExternalSender

/-- 5.3.1: the credentials in an extension that is added or updated are validated. -/
def PermittedExternalSenders (senders : external_senders) (service : AS) : Bool :=
  ∀ x ∈ senders, service.validated x.credential x.signature_key

/-- 12.4. -/
inductive ProposalOrRefType
  | proposal | reference
  deriving DecidableEq

instance : Syntax ProposalOrRefType := enum uint8 [(.proposal, 1), (.reference, 2)]

abbrev ProposalOrRef.Select : ProposalOrRefType → Type
  | .proposal => Proposal
  | .reference => ProposalRef

instance : ∀ t, Syntax (ProposalOrRef.Select t)
  | .proposal | .reference => inferInstance

structure ProposalOrRef where
  type : ProposalOrRefType
  select : ProposalOrRef.Select type

instance : Syntax ProposalOrRef := fields type select

structure Commit where
  proposals : List ProposalOrRef
  path : Option UpdatePath

instance : Syntax Commit := fields proposals path

/-- 6.1. -/
abbrev MAC := Bytes

/-- 12.4.3. -/
structure GroupInfo where
  group_context : GroupContext
  extensions : List Extension
  confirmation_tag : MAC
  signer : uint32
  signature : Bytes

instance : Syntax GroupInfo := fields group_context extensions confirmation_tag signer signature

def GroupInfoTBS (x : GroupInfo) : Option Bytes :=
  struct [write x.group_context, write x.extensions, write x.confirmation_tag, write x.signer]

/-- 12.4.3, 13.4: the checks of a new member with these capabilities, who participates in the groups `current`. -/
def GroupInfo.PermittedJoin (x : GroupInfo) (own : Capabilities) (current : List Bytes) : Bool :=
  (∀ e ∈ x.group_context.extensions, e.extension_type ∈ defaultExtensions ++ own.extensions) ∧
  x.group_context.group_id ∉ current

/-- 12.4.3.1. -/
structure PathSecret where
  path_secret : Bytes

instance : Syntax PathSecret := fields path_secret

structure GroupSecrets where
  joiner_secret : Bytes
  path_secret : Option PathSecret
  psks : List PreSharedKeyID

instance : Syntax GroupSecrets := fields joiner_secret path_secret psks

/-- Figure 22, 8.4, 12.4.1: the secrets and the nonces have `KDF.Nh` bytes. -/
def GroupSecrets.PermittedLengths (x : GroupSecrets) : Bool :=
  x.joiner_secret.length = C.KDF.Nh ∧ (∀ y ∈ x.path_secret, y.path_secret.length = C.KDF.Nh) ∧
  ∀ id ∈ x.psks, id.psk_nonce.length = C.KDF.Nh

structure EncryptedGroupSecrets where
  new_member : KeyPackageRef
  encrypted_group_secrets : HPKECiphertext

instance : Syntax EncryptedGroupSecrets := fields new_member encrypted_group_secrets

structure Welcome where
  cipher_suite : CipherSuite
  secrets : List EncryptedGroupSecrets
  encrypted_group_info : Bytes

instance : Syntax Welcome := fields cipher_suite secrets encrypted_group_info

/-- 12.4.3.2. -/
structure ExternalPub where
  external_pub : HPKEPublicKey

instance : Syntax ExternalPub := fields external_pub

/-- 12.4.3.3. -/
abbrev Node.Select : NodeType → Type
  | .leaf => LeafNode
  | .parent => ParentNode

instance : ∀ t, Syntax (Node.Select t)
  | .leaf | .parent => inferInstance

structure Node where
  node_type : NodeType
  select : Node.Select node_type

instance : Syntax Node := fields node_type select

/-- 12.4.3.3: the left-to-right in-order traversal. -/
def Tree.nodes : {k : Nat} → Tree k → List (Option Node)
  | _, leaf node => [node.map (⟨.leaf, ·⟩)]
  | _, parent node left right => left.nodes ++ [node.map (⟨.parent, ·⟩)] ++ right.nodes

/-- 12.4.3.3: the position of a node in the array. -/
def Place.position (x : Place d k) : Nat := 2 ^ (k + 1) * x.index + (2 ^ k - 1)

/-- 12.4.3.3: the subtree in an array that is extended virtually. -/
def Tree.ofNodes (nodes : List (Option Node)) : {k : Nat} → Place d k → Option (Tree k)
  | 0, L =>
    match nodes[L.position]?.join with
    | none => leaf none
    | some ⟨.leaf, leaf_node⟩ => leaf leaf_node
    | some ⟨.parent, _⟩ => none
  | _ + 1, P => do
    let (left, right) := (← ofNodes nodes P.left, ← ofNodes nodes P.right)
    match nodes[P.position]?.join with
    | none => parent none left right
    | some ⟨.parent, parent_node⟩ => parent parent_node left right
    | some ⟨.leaf, _⟩ => none

/-- 12.4.3.3: `optional<Node> ratchet_tree<V>`. -/
instance ratchet_tree : Syntax RatchetTree where
  write t := write (t.tree.nodes.reverse.dropWhile (·.isNone)).reverse
  read := do
    let nodes : List (Option Node) ← read
    guard nodes.getLast?.join.isSome
    return ⟨← Tree.ofNodes (d := nodes.length.log2) nodes .root⟩

/-- 5.3.3, 11.1, 12.1.8.1, 12.4.3.2, 12.4.3.3: the data of an extension of a named type is an encoding of the structure
for this type. -/
def Extension.PermittedData (x : Extension) : Bool :=
  let encodes (T : Type) [Syntax T] := (decode T x.extension_data).isSome
  ∀ valid ∈ [(.application_id, encodes application_id), (.ratchet_tree, encodes RatchetTree),
    (.required_capabilities, encodes RequiredCapabilities), (.external_pub, encodes ExternalPub),
    (.external_senders, encodes external_senders)].lookup x.extension_type, valid

/-! ## 6 Message framing -/

/-- 6. -/
inductive ContentType
  | application | proposal | commit
  deriving DecidableEq

instance : Syntax ContentType := enum uint8 [(.application, 1), (.proposal, 2), (.commit, 3)]

inductive SenderType
  | member | external | new_member_proposal | new_member_commit
  deriving DecidableEq

instance : Syntax SenderType :=
  enum uint8 [(.member, 1), (.external, 2), (.new_member_proposal, 3), (.new_member_commit, 4)]

abbrev Sender.Select : SenderType → Type
  | .member => uint32 -- leaf_index
  | .external => uint32 -- sender_index
  | .new_member_commit | .new_member_proposal => Unit

instance : ∀ t, Syntax (Sender.Select t)
  | .member | .external | .new_member_commit | .new_member_proposal => inferInstance

structure Sender where
  sender_type : SenderType
  select : Sender.Select sender_type

instance : Syntax Sender := fields sender_type select

def Sender.leaf_index : Sender → Option uint32
  | ⟨.member, leaf_index⟩ => leaf_index
  | _ => none

/-- Table 8. -/
inductive WireFormat
  | mls_public_message | mls_private_message | mls_welcome | mls_group_info | mls_key_package
  deriving DecidableEq

instance : Syntax WireFormat := enum uint16 [(.mls_public_message, 0x0001), (.mls_private_message, 0x0002),
  (.mls_welcome, 0x0003), (.mls_group_info, 0x0004), (.mls_key_package, 0x0005)]

/-- 6: the format of a handshake message, which the Delivery Service may need to examine. -/
def RecommendedHandshakeFormat (wire_format : WireFormat) (examined : Bool) : Bool :=
  wire_format = .mls_private_message ∨ examined ∧ wire_format = .mls_public_message

/-- 6. -/
abbrev FramedContent.Select : ContentType → Type
  | .application => Bytes -- application_data
  | .proposal => Proposal
  | .commit => Commit

instance : ∀ t, Syntax (FramedContent.Select t)
  | .application | .proposal | .commit => inferInstance

structure FramedContent where
  group_id : Bytes
  epoch : uint64
  sender : Sender
  authenticated_data : Bytes
  content_type : ContentType
  select : FramedContent.Select content_type

instance : Syntax FramedContent := fields group_id epoch sender authenticated_data content_type select

/-- 5.1, 6.1, 15: the cipher suite and the GroupContext for a message are those of its group and epoch. -/
def FramedContent.PermittedContext (content : FramedContent) (context : GroupContext) : Bool :=
  context.cipher_suite = C.value ∧ content.group_id = context.group_id ∧ content.epoch = context.epoch

/-- 6.1. -/
def FramedContentTBS (wire_format : WireFormat) (content : FramedContent) (context : GroupContext) : Option Bytes :=
  struct [write mls10, write wire_format, write content,
    match content.sender.sender_type with
    | .member | .new_member_commit => write context
    | .external | .new_member_proposal => struct []]

abbrev FramedContentAuthData.Select : ContentType → Type
  | .commit => MAC -- confirmation_tag
  | .application | .proposal => Unit

instance : ∀ t, Syntax (FramedContentAuthData.Select t)
  | .commit | .application | .proposal => inferInstance

structure FramedContentAuthData (content_type : ContentType) where
  signature : Bytes
  select : FramedContentAuthData.Select content_type

instance {t : ContentType} : Syntax (FramedContentAuthData t) := fields signature select

/-- 6. -/
structure AuthenticatedContent where
  wire_format : WireFormat
  content : FramedContent
  auth : FramedContentAuthData content.content_type

instance : Syntax AuthenticatedContent := fields wire_format content auth

/-- 5.2. -/
def AuthenticatedContent.ref (x : AuthenticatedContent) : Option ProposalRef := do
  return ← MakeProposalRef C (← write x)

/-- 6.1. -/
def FramedContent.sign (content : FramedContent) (wire_format : WireFormat) (context : GroupContext)
    (key : C.Signature.PrivateKey) (random : C.Signature.Randomness) : Signing Bytes := do
  SignWithLabel C key "FramedContentTBS" (← FramedContentTBS wire_format content context) random

/-- 6.1: the signature key that depends on the type of the sender. -/
def FramedContent.signatureKey (context : GroupContext) (t : Tree d) : FramedContent → Option SignaturePublicKey
  | { sender := ⟨.member, leaf_index⟩, .. } => (·.2.signature_key) <$> t.member leaf_index
  | { sender := ⟨.external, sender_index⟩, content_type := .proposal, select := proposal, .. } => do
    guard (proposal.proposal_type ∈ externalSenderTypes)
    let senders ← decode external_senders (← extension context.extensions .external_senders)
    (·.signature_key) <$> senders[sender_index.toNat]?
  | { sender := ⟨.new_member_commit, _⟩, content_type := .commit, select := commit, .. } =>
    (·.leaf_node.signature_key) <$> commit.path
  | { sender := ⟨.new_member_proposal, _⟩, content_type := .proposal, select := ⟨.add, add⟩, .. } =>
    add.key_package.leaf_node.signature_key
  | _ => none

def AuthenticatedContent.verifySignature (x : AuthenticatedContent) (context : GroupContext) (t : Tree d) :
    Option Unit := do
  VerifyWithLabel C (← x.content.signatureKey context t) "FramedContentTBS"
    (← FramedContentTBS x.wire_format x.content context) x.auth.signature

def confirmation_tag (confirmation_key : C.Secret) (context : GroupContext) : Option MAC :=
  C.MAC confirmation_key context.confirmed_transcript_hash

/-- 6.2. -/
abbrev PublicMessage.Select : SenderType → Type
  | .member => MAC -- membership_tag
  | .external | .new_member_commit | .new_member_proposal => Unit

instance : ∀ t, Syntax (PublicMessage.Select t)
  | .member | .external | .new_member_commit | .new_member_proposal => inferInstance

structure PublicMessage where
  content : FramedContent
  auth : FramedContentAuthData content.content_type
  select : PublicMessage.Select content.sender.sender_type

instance : Syntax PublicMessage := fields content auth select

def AuthenticatedContentTBM (x : AuthenticatedContent) (context : GroupContext) : Option Bytes :=
  struct [FramedContentTBS x.wire_format x.content context, write x.auth]

/-- 6.2: the last field, for a sender of this type. -/
def membership_tag (membership_key : C.Secret) (x : AuthenticatedContent) (context : GroupContext) :
    (t : SenderType) → Option (PublicMessage.Select t)
  | .member => do C.MAC membership_key (← AuthenticatedContentTBM x context)
  | .external | .new_member_commit | .new_member_proposal => some ()

def PublicMessage.protect (x : AuthenticatedContent) (context : GroupContext) (membership_key : C.Secret) :
    Option PublicMessage := do
  guard (x.wire_format = .mls_public_message ∧ x.content.content_type ≠ .application)
  return ⟨x.content, x.auth, ← membership_tag C membership_key x context _⟩

def PublicMessage.unprotect (m : PublicMessage) (context : GroupContext) (t : Tree d) (membership_key : C.Secret) :
    Option AuthenticatedContent := do
  let x : AuthenticatedContent := ⟨.mls_public_message, m.content, m.auth⟩
  guard ((← write m.select) = (← write (← membership_tag C membership_key x context m.content.sender.sender_type)))
  x.verifySignature C context t
  return x

/-- 6.3. -/
structure PrivateMessage where
  group_id : Bytes
  epoch : uint64
  content_type : ContentType
  authenticated_data : Bytes
  encrypted_sender_data : Bytes
  ciphertext : Bytes

instance : Syntax PrivateMessage :=
  fields group_id epoch content_type authenticated_data encrypted_sender_data ciphertext

/-- 6.3.1: the field `padding`, which comprises all remaining octets. -/
structure Padding where
  length_of_padding : Nat

instance : Syntax Padding where
  write x := some (.replicate x.length_of_padding 0)
  read padding := if ∀ b ∈ padding, b = 0 then some (⟨padding.length⟩, []) else none

structure PrivateMessageContent (content_type : ContentType) where
  select : FramedContent.Select content_type
  auth : FramedContentAuthData content_type
  padding : Padding

instance {t : ContentType} : Syntax (PrivateMessageContent t) := fields select auth padding

def PrivateContentAAD (group_id : Bytes) (epoch : uint64) (content_type : ContentType) (authenticated_data : Bytes) :
    Option Bytes :=
  struct [write group_id, write epoch, write content_type, write authenticated_data]

/-- 6.3.2. -/
structure SenderData where
  leaf_index : uint32
  generation : uint32
  reuse_guard : Vector Byte 4

instance : Syntax SenderData := fields leaf_index generation reuse_guard

/-- 6.3.1: the key and the nonce for the content. -/
def contentKeys (encryption_secret : C.Secret) (L : Leaf d) (content_type : ContentType) (s : SenderData) :
    Option (Vector Byte C.AEAD.Nk × Vector Byte C.AEAD.Nn) := do
  let leaf_secret ← tree_node_secret C encryption_secret L
  let ratchet_secret_0 ← match content_type with
    | .application => application_ratchet_secret_0 C leaf_secret
    | .proposal | .commit => handshake_ratchet_secret_0 C leaf_secret
  let secret ← ratchet_secret C ratchet_secret_0 s.generation.toNat
  let padded := first C.AEAD.Nn (s.reuse_guard ++ Vector.replicate C.AEAD.Nn (0 : Byte)).toList
  return (← ratchet_key C secret s.generation, (← ratchet_nonce C secret s.generation) ^^^ padded)

/-- 6.3.2. -/
def ciphertext_sample (ciphertext : Bytes) : Bytes :=
  if _ : ciphertext.length < C.KDF.Nh then ciphertext else first C.KDF.Nh ciphertext

def sender_data_key (sender_data_secret : C.Secret) (ciphertext : Bytes) :=
  ExpandWithLabel C sender_data_secret "key" (ciphertext_sample C ciphertext) C.AEAD.Nk
def sender_data_nonce (sender_data_secret : C.Secret) (ciphertext : Bytes) :=
  ExpandWithLabel C sender_data_secret "nonce" (ciphertext_sample C ciphertext) C.AEAD.Nn

def SenderDataAAD (group_id : Bytes) (epoch : uint64) (content_type : ContentType) : Option Bytes :=
  struct [write group_id, write epoch, write content_type]

/-- 6.3: encoding in a group whose tree has the depth `d`. -/
def PrivateMessage.protect (x : AuthenticatedContent) (d : Nat) (encryption_secret sender_data_secret : C.Secret)
    (generation : uint32) (length_of_padding : Nat) (reuse_guard : RBG 4) : Option PrivateMessage := do
  let { group_id, epoch, content_type, authenticated_data, .. } := x.content
  guard (x.wire_format = .mls_private_message)
  let sender_data : SenderData := ⟨← x.content.sender.leaf_index, generation, ← reuse_guard⟩
  -- 6.3.1
  let content : PrivateMessageContent _ := ⟨x.content.select, x.auth, ⟨length_of_padding⟩⟩
  let (key, nonce) ← contentKeys C encryption_secret (← Place.leaf d sender_data.leaf_index) content_type sender_data
  let aad ← PrivateContentAAD group_id epoch content_type authenticated_data
  let ciphertext : Bytes := (← C.AEAD.Seal key nonce aad (← write content))
  -- 6.3.2
  let encrypted_sender_data ← C.AEAD.Seal (← sender_data_key C sender_data_secret ciphertext)
    (← sender_data_nonce C sender_data_secret ciphertext) (← SenderDataAAD group_id epoch content_type)
    (← write sender_data)
  return { group_id, epoch, content_type, authenticated_data, encrypted_sender_data, ciphertext }

def PrivateMessage.unprotect (m : PrivateMessage) (context : GroupContext) (t : Tree d)
    (encryption_secret sender_data_secret : C.Secret) : Option AuthenticatedContent := do
  -- 6.3.2
  let sender_data ← decode SenderData (← C.AEAD.Open (← sender_data_key C sender_data_secret m.ciphertext)
    (← sender_data_nonce C sender_data_secret m.ciphertext) (← SenderDataAAD m.group_id m.epoch m.content_type)
    m.encrypted_sender_data)
  let (L, _) ← t.member sender_data.leaf_index
  -- 6.3.1
  let (key, nonce) ← contentKeys C encryption_secret L m.content_type sender_data
  let aad ← PrivateContentAAD m.group_id m.epoch m.content_type m.authenticated_data
  let content ← decode (PrivateMessageContent m.content_type) (← C.AEAD.Open key nonce aad m.ciphertext)
  let x : AuthenticatedContent := ⟨.mls_private_message,
    { m with sender := ⟨.member, sender_data.leaf_index⟩, select := content.select }, content.auth⟩
  x.verifySignature C context t
  return x

/-- 6. -/
abbrev MLSMessage.Select : WireFormat → Type
  | .mls_public_message => PublicMessage
  | .mls_private_message => PrivateMessage
  | .mls_welcome => Welcome
  | .mls_group_info => GroupInfo
  | .mls_key_package => KeyPackage

instance : ∀ t, Syntax (MLSMessage.Select t)
  | .mls_public_message | .mls_private_message | .mls_welcome | .mls_group_info | .mls_key_package => inferInstance

structure MLSMessage where
  version : Version := {}
  wire_format : WireFormat
  select : MLSMessage.Select wire_format

instance : Syntax MLSMessage := fields version wire_format select

/-- 2: a handshake message. -/
def MLSMessage.handshake : MLSMessage → Bool
  | ⟨_, .mls_public_message, m⟩ => m.content.content_type ≠ .application
  | ⟨_, .mls_private_message, m⟩ => m.content_type ≠ .application
  | _ => false

/-- 2: an application message. -/
def MLSMessage.application : MLSMessage → Bool
  | ⟨_, .mls_private_message, m⟩ => m.content_type = .application
  | _ => false

/-- 15.1: padding does not increase the size of the message beyond the maximum of the transport. -/
def MLSMessage.RecommendedPadding (m : MLSMessage) (length_of_padding maximum : Nat) : Bool :=
  length_of_padding = 0 ∨ ∃ x ∈ write m, x.length ≤ maximum

/-- 10: the KeyPackage in a message. -/
def MLSMessage.key_package : MLSMessage → Option KeyPackage
  | ⟨_, .mls_key_package, key_package⟩ => if key_package.version = mls10 then key_package else none
  | _ => none

/-! ## 8.2 Transcript hashes -/

/-- 8.2. -/
def ConfirmedTranscriptHashInput (wire_format : WireFormat) (content : FramedContent) (signature : Bytes) :
    Option Bytes :=
  struct [write wire_format, write content, write signature]

def InterimTranscriptHashInput (confirmation_tag : MAC) : Option Bytes := struct [write confirmation_tag]

def confirmed_transcript_hash (interim_transcript_hash : Bytes) (wire_format : WireFormat) (content : FramedContent)
    (signature : Bytes) : Option (Vector Byte C.hash.L) := do
  C.Hash (interim_transcript_hash ++ (← ConfirmedTranscriptHashInput wire_format content signature))

def interim_transcript_hash (confirmed_transcript_hash : Bytes) (confirmation_tag : MAC) :
    Option (Vector Byte C.hash.L) := do
  C.Hash (confirmed_transcript_hash ++ (← InterimTranscriptHashInput confirmation_tag))

/-! ## 11 Group creation -/

/-- 11: the state of a group that needs no secrets. -/
structure Group where
  context : GroupContext
  ratchet_tree : RatchetTree
  interim_transcript_hash : Bytes

/-- 8.1: `tree_hash` represents the current tree. -/
def Group.PermittedTreeHash (x : Group) : Bool :=
  ∃ hash ∈ treeHash C x.ratchet_tree.tree .root, x.context.tree_hash = hash.toList

/-- 11: the state of a member. -/
structure Member extends Group where
  leaf_index : uint32
  keys : PrivateKeys C
  secrets : EpochSecrets C

def createGroup (leaf_node : LeafNode) (leaf_priv : C.KEM.PrivateKey) (group_id : Bytes) (extensions : List Extension)
    (epoch_secret : RBG C.KDF.Nh) : Option (Member C) := do
  let tree := Tree.leaf leaf_node
  let context : GroupContext := {
    cipher_suite := C.value, group_id, epoch := 0, tree_hash := ← treeHash C tree .root
    confirmed_transcript_hash := "", extensions }
  let secrets ← deriveSecrets C (← epoch_secret)
  let confirmation_tag ← confirmation_tag C secrets.confirmation_key context
  let interim_transcript_hash ← interim_transcript_hash C context.confirmed_transcript_hash confirmation_tag
  return { context, ratchet_tree := ⟨tree⟩, interim_transcript_hash, leaf_index := 0
           keys := [(leaf_node.encryption_key, leaf_priv)], secrets }

/-- 11: all members to be added support the chosen version and cipher suite. -/
def GroupContext.PermittedChoice (x : GroupContext) (key_packages : List KeyPackage) : Bool :=
  ∀ y ∈ key_packages, mls10 ∈ y.leaf_node.capabilities.versions ∧ x.cipher_suite ∈ y.leaf_node.capabilities.cipher_suites

/-- 11: the extensions are selected according to the capabilities of the members to be added. -/
def GroupContext.RecommendedChoice (x : GroupContext) (key_packages : List KeyPackage) : Bool :=
  ∀ y ∈ key_packages, PermittedGroupExtensions x.extensions y.leaf_node.capabilities

/-- 11.2, 11.3: a reinitialization or a branching is the initial Commit of the new group. -/
def PermittedOperation (operation : ResumptionPSKUsage) (context : GroupContext) : Bool :=
  operation ∈ [.reinit, .branch] → context.epoch = 0

/-! ## 12.1 to 12.3 Proposals -/

/-- 12.1.1: the leaf for a new member, in the tree that is extended if it has no empty leaf. -/
def RatchetTree.freeLeaf (t : RatchetTree) : (t : RatchetTree) × Leaf t.d :=
  match (Place.leaves .root).find? (t.tree.leafNode · |>.isNone) with
  | some L => ⟨t, L⟩
  | none => ⟨⟨t.tree.extend⟩, leftmost (.right .root)⟩
where
  leftmost {d : Nat} : {k : Nat} → Place d k → Leaf d
    | 0, L => L
    | _ + 1, P => leftmost P.left

/-- 7.1: the vector stays sorted in increasing order. -/
def ParentNode.addUnmerged (P : ParentNode) (L : uint32) : ParentNode :=
  { P with unmerged_leaves := P.unmerged_leaves.takeWhile (· < L) ++ L :: P.unmerged_leaves.dropWhile (· < L) }

/-- 12.1.1. The result has the index of the new leaf. -/
def Add.apply (x : Add) (t : RatchetTree) : Option (RatchetTree × uint32) := do
  let ⟨⟨t⟩, L⟩ := t.freeLeaf
  let index ← uint 32 L.index
  let t := L.steps.foldl (fun t x => t.setParent x.node ((t.parentNode x.node).map (·.addUnmerged index))) t
  return (⟨t.setLeaf L x.key_package.leaf_node⟩, index)

/-- 12.1.2. -/
def Update.apply (x : Update) (sender : uint32) (t : RatchetTree) : Option RatchetTree := do
  let (L, _) ← t.tree.member sender
  return ⟨(t.tree.setLeaf L x.leaf_node).blankDirectPath L⟩

/-- 12.1.3. -/
def Tree.truncateAll : {d : Nat} → Tree d → RatchetTree
  | 0, t => ⟨t⟩
  | _ + 1, t => if t.right.members ≠ [] then ⟨t⟩ else t.truncate.truncateAll

def Remove.apply (x : Remove) (t : RatchetTree) : Option RatchetTree := do
  let (L, _) ← t.tree.member x.removed
  return ((t.tree.setLeaf L none).blankDirectPath L).truncateAll

/-- 8.4: the usage of a resumption PSK. -/
def PreSharedKeyID.usage : PreSharedKeyID → Option ResumptionPSKUsage
  | ⟨.resumption, resumption, _⟩ => resumption.usage
  | ⟨.external, _, _⟩ => none

/-- 12.1: the validity of a proposal. `operation` is `reinit` or `branch` in these operations, and otherwise
`application`. The rest of 7.3 and 12.1.7 are checked in the new tree. -/
def Proposal.validate (group : Group) (operation : ResumptionPSKUsage) (sender : Sender) : Proposal → Option Unit
  | ⟨.add, x⟩ => x.key_package.validate C group.context
  | ⟨.update, x⟩ => do
    let (_, old) ← group.ratchet_tree.tree.member (← sender.leaf_index)
    guard (x.leaf_node.leaf_node_source = .update ∧ x.leaf_node.encryption_key ≠ old.encryption_key)
  | ⟨.remove, x⟩ => guard (group.ratchet_tree.tree.member x.removed).isSome
  | ⟨.psk, x⟩ => do
    guard (x.psk.usage ∈ [some .reinit, some .branch] → x.psk.usage = some operation)
    guard (x.psk.psk_nonce.length = C.KDF.Nh)
  | ⟨.reinit, x⟩ => guard (¬x.version < mls10)
  | ⟨.external_init, _⟩ | ⟨.group_context_extensions, _⟩ => pure ()

/-- 7.3: the lifetime in a proposal that the client sends. -/
def Proposal.current (now : uint64) : Proposal → Bool
  | ⟨.add, x⟩ => x.key_package.leaf_node.current now
  | _ => true

/-- 12.2: the proposals that a Commit covers, each with its sender. -/
abbrev Proposals := List (Sender × Proposal)

namespace Proposals
variable (list : Proposals)

/-- 12.2: the proposals of one type. -/
def ofType (t : ProposalType) : List (Sender × Proposal.Select t) :=
  list.filterMap fun (sender, x) => if h : x.proposal_type = t then some (sender, h ▸ x.select) else none

def psks : List PreSharedKeyID := (list.ofType .psk).map (·.2.psk)

/-- 12.2. -/
def validate (group : Group) (operation : ResumptionPSKUsage) (committer : Sender) : Option Unit := do
  let count (t : ProposalType) := (list.ofType t).length
  list.forM fun (sender, x) => x.validate C group operation sender
  if let some committer := committer.leaf_index then
    let updated := (list.ofType .update).filterMap (·.1.leaf_index)
    let removed := (list.ofType .remove).map (·.2.removed)
    guard (committer ∉ updated)
    guard (committer ∉ removed)
    guard (updated ++ removed).Nodup
    guard (← list.psks.mapM write).Nodup
    guard (count .group_context_extensions ≤ 1)
    guard (count .reinit = 0 ∨ list.length = 1)
    guard (count .external_init = 0)
  else
    guard (count .external_init = 1)
    guard (count .remove ≤ 1)
    guard (count .external_init + count .remove + count .psk = list.length)

/-- 12.2: the capabilities of the members of the old tree that will process the Commit. -/
def processing (t : Tree d) : List Capabilities :=
  (t.members.filter fun (L, _) => ∀ x ∈ list.ofType .remove, x.2.removed.toNat ≠ L.index).map (·.2.capabilities)

/-- 12.2: the preferences among the valid proposals that the committer has received, in the order of arrival. -/
def RecommendedChoice (received : Proposals) : Bool :=
  let removed := (received.ofType .remove).map (some ·.2.removed)
  let latest (sender : Sender) := (received.ofType .update).reverse.find? (·.1.leaf_index = sender.leaf_index)
  (∀ x ∈ list.ofType .update, x.1.leaf_index ∉ removed ∧ ∀ y ∈ latest x.1, write x.2 = write y.2) ∧
  ((list.ofType .reinit).isEmpty ∨ ∀ y ∈ received, y.2.proposal_type = .reinit)

/-- 12.3: the new tree and extensions, and the leaves of the new members. -/
def apply (group : Group) : Option (RatchetTree × List Extension × List (uint32 × KeyPackage)) := do
  let mut extensions := group.context.extensions
  let mut t := group.ratchet_tree
  let mut added := []
  for (_, x) in list.ofType .group_context_extensions do
    extensions := x.extensions
  for (sender, x) in list.ofType .update do
    t ← x.apply (← sender.leaf_index) t
  for (_, x) in list.ofType .remove do
    t ← x.apply t
  for (_, x) in list.ofType .add do
    let (t', L) ← x.apply t
    (t, added) := (t', added ++ [(L, x.key_package)])
  return (t, extensions, added)

/-- 12.4. -/
def pathRequiredTypes : List ProposalType := [.update, .remove, .external_init, .group_context_extensions]

def pathRequired : Bool := Id.run do
  let mut pathRequired := false
  for (_, proposal) in list do
    pathRequired := pathRequired || proposal.proposal_type ∈ pathRequiredTypes
  return list.length = 0 || pathRequired

/-- 12.4: no valid proposal that was received and is omitted can be included in a list that stays valid. -/
def RecommendedComplete (omitted : Proposals) (valid : Proposals → Bool) : Bool := ∀ x ∈ omitted, ¬valid (list ++ [x])

/-- 8.4, 12.4.1: the GroupSecrets indicate the same PSKs as the Commit, in the same order. -/
def PermittedPSKs (x : GroupSecrets) : Bool := write x.psks = write list.psks

/-- 12.4.2: a member may send messages in the group after a Commit that covers the list. -/
def PermittedSending (leaf_index : uint32) : Bool :=
  (list.ofType .reinit).isEmpty ∧ ∀ x ∈ list.ofType .remove, x.2.removed ≠ leaf_index

end Proposals

/-- 12.4: application data may follow, with the valid proposals that the member has observed within the epoch and the
types of the messages that it has sent since. -/
def PermittedApplicationData (observed : Proposals) (sent : List ContentType) : Bool :=
  observed.isEmpty ∨ .commit ∈ sent

/-! ## 12.4 Commit -/

/-- 12.1, 12.4: the proposals by value, and those by reference among the messages that `unprotect` has returned. -/
def resolve (epoch : uint64) (committer : Sender) (received : List AuthenticatedContent)
    (proposals : List ProposalOrRef) : Option Proposals :=
  proposals.mapM fun
    | ⟨.proposal, proposal⟩ => some (committer, proposal)
    | ⟨.reference, reference⟩ => do
      guard (committer.sender_type = .member)
      let message ← received.find? (·.ref C = some reference)
      guard (message.content.epoch = epoch)
      match message.content with
      | { sender, content_type := .proposal, select := proposal, .. } => some (sender, proposal)
      | _ => none

/-- 7.3: the lifetimes in a Commit that the client sends. -/
def ProposalOrRef.current (now : uint64) : ProposalOrRef → Bool
  | ⟨.proposal, proposal⟩ => proposal.current now
  | ⟨.reference, _⟩ => true

/-- 12.4.1, 12.4.2: the leaf of the sender of a Commit. -/
def committerLeaf (t : RatchetTree) : Sender → Option ((t : RatchetTree) × Leaf t.d)
  | ⟨.member, leaf_index⟩ => do return ⟨t, (← t.tree.member leaf_index).1⟩
  | ⟨.new_member_commit, _⟩ => t.freeLeaf
  | _ => none

def provisionalContext (old : GroupContext) (t : Tree d) (extensions : List Extension) : Option GroupContext := do
  return { old with epoch := ← uint 64 (old.epoch.toNat + 1), tree_hash := ← treeHash C t .root, extensions }

/-- 12.2: the leaf node in an external Commit differs from the one that it replaces. -/
def replacesKey (old : RatchetTree) (list : Proposals) (leaf_node : LeafNode) : Option Unit :=
  (list.ofType .remove).forM fun (_, x) => do
    guard ((← old.tree.member x.removed).2.encryption_key ≠ leaf_node.encryption_key)

/-- 12.4.1: the random inputs. -/
structure CommitRandom where
  path_secret_0 : RBG C.KDF.Nh
  leaf : C.KEM.KeyRandom
  encap : Nat → Nat → C.KEM.EncapRandom
  (leafSignature contentSignature : C.Signature.Randomness)

/-- 12.4.1: the steps for the path field, which is populated if a leaf node is given, with the private key for its
signature key. The result has the new tree, the path, the new private keys and `path_secret[0]`. -/
def createPath (old : GroupContext) (list : Proposals) (t : Tree d) (extensions : List Extension) (sender : Leaf d)
    (added : List (Leaf d)) (random : CommitRandom C) : Option (LeafNode × C.Signature.PrivateKey) →
    Signing (Tree d × Option UpdatePath × PrivateKeys C × Option C.Secret)
  | some (leaf_node, signature_priv) => do
    let path_secret_0 : C.Secret ← random.path_secret_0
    let (t, leaf_node, keys) ← updateDirectPath C t sender leaf_node old.group_id signature_priv path_secret_0
      random.leaf random.leafSignature
    let provisional ← provisionalContext C old t extensions
    let nodes ← encryptPathSecrets C t sender added provisional path_secret_0 random.encap
    return (t, some ⟨leaf_node, nodes⟩, keys, path_secret_0)
  | none => do
    (guard ¬list.pathRequired : Option Unit)
    return (t, none, [], none)

def commit_secret (t : Tree d) (sender : Leaf d) : (path_secret_0 : Option C.Secret) → Option Bytes
  | some path_secret_0 => path_secret C path_secret_0 (t.filteredDirectPath sender).length
  | none => zero C

/-- 12.4.1: the path secret of the lowest common ancestor of the sender and a new member. -/
def commonPathSecret (t : Tree d) (sender member : Leaf d) (path_secret_0 : C.Secret) : Option PathSecret := do
  let n ← (t.filteredDirectPath sender).findIdx? (member ∈ ·.copathChild.leaves)
  return ⟨← path_secret C path_secret_0 n⟩

/-- 12.4.1, 12.4.2: the new GroupContext, the joiner secret, the derived secrets and the confirmation tag. -/
def nextEpoch (old : Group) (t : Tree d) (extensions : List Extension) (wire_format : WireFormat)
    (content : FramedContent) (signature init_secret commit_secret psk_secret : Bytes) :
    Option (GroupContext × C.Secret × EpochSecrets C × MAC) := do
  let provisional ← provisionalContext C old.context t extensions
  t.validateLeaves C provisional
  let confirmed ← confirmed_transcript_hash C old.interim_transcript_hash wire_format content signature
  let context := { provisional with confirmed_transcript_hash := confirmed }
  let joiner_secret ← joiner_secret C init_secret commit_secret context
  let secrets ← deriveSecrets C (← epoch_secret C joiner_secret psk_secret context)
  return (context, joiner_secret, secrets, ← confirmation_tag C secrets.confirmation_key context)

/-- 12.4.1, up to the GroupInfo. `init_secret` is that of the last epoch or of 8.3. The result has the message, the new
state and the secrets for each new member. -/
def createCommit (old : Group) (keys : PrivateKeys C) (init_secret : C.Secret) (sender : Sender)
    (signature_priv : C.Signature.PrivateKey) (proposals : List ProposalOrRef) (received : List AuthenticatedContent)
    (operation : ResumptionPSKUsage) (psks : PSKs) (leaf_node : Option (LeafNode × C.Signature.PrivateKey))
    (wire_format : WireFormat) (authenticated_data : Bytes) (now : uint64) (random : CommitRandom C) :
    Signing (AuthenticatedContent × Member C × List (KeyPackage × GroupSecrets)) := do
  -- the list of proposals
  (guard (∀ x ∈ proposals, x.current now) : Option Unit)
  let list ← resolve C old.context.epoch sender received proposals
  list.validate C old operation sender
  let (t, extensions, added) ← list.apply old
  -- the path
  let ⟨⟨t⟩, L⟩ ← committerLeaf t sender
  let replaced := t.encryption_key ⟨L⟩
  let (t, path, fresh, path_secret_0) ←
    createPath C old.context list t extensions L (added.filterMap (Place.leaf _ ·.1)) random leaf_node
  (guard (∀ x ∈ path, replaced ≠ some x.leaf_node.encryption_key ∧
    (sender.sender_type = .new_member_commit → (replacesKey old.ratchet_tree list x.leaf_node).isSome)) : Option Unit)
  let commit_secret ← commit_secret C t L path_secret_0
  -- the PSKs
  let psk_secret ← psks.secret C list.psks
  -- the FramedContent and the new epoch
  let content : FramedContent := {
    old.context with sender, authenticated_data, content_type := .commit, select := ⟨proposals, path⟩ }
  let signature ← content.sign C wire_format old.context signature_priv random.contentSignature
  let (context, joiner_secret, secrets, confirmation_tag) ←
    nextEpoch C old t extensions wire_format content signature init_secret commit_secret psk_secret
  let interim_transcript_hash ← interim_transcript_hash C context.confirmed_transcript_hash confirmation_tag
  -- the new members
  let group_secrets ← (added.mapM fun (index, key_package) => do
    let path_secret ← path_secret_0.mapM (commonPathSecret C t L (← Place.leaf _ index))
    return (key_package, { joiner_secret, path_secret, psks := list.psks }) : Option _)
  let leaf_index ← uint 32 L.index
  let keys := deleteOutdated C t (fresh ++ keys)
  return (⟨wire_format, content, signature, confirmation_tag⟩,
    { context, ratchet_tree := ⟨t⟩, interim_transcript_hash, leaf_index, keys, secrets }, group_secrets)

/-- 12.4.2: the steps for the path field. The result has the new tree, the new private keys and the commit secret. -/
def processPath (old : Member C) (list : Proposals) (t : Tree d) (extensions : List Extension) (sender : Leaf d)
    (added : List (Leaf d)) : Option UpdatePath → Option (Tree d × PrivateKeys C × Bytes)
  | some path => do
    guard (path.leaf_node.leaf_node_source = .commit)
    let public_keys := path.leaf_node.encryption_key :: path.nodes.map (·.encryption_key)
    guard (∀ x ∈ Place.subtree .root, ∀ key ∈ t.encryption_key x, key ∉ public_keys)
    let t ← mergeUpdatePath C t sender path
    let provisional ← provisionalContext C old.context t extensions
    let (me, _) ← t.member old.leaf_index
    let (keys, commit_secret) ← decryptPathSecrets C t sender me added provisional path old.keys
    return (t, keys, commit_secret)
  | none => do
    guard ¬list.pathRequired
    return (t, [], zero C)

/-- 12.3: the init secret for the next epoch. -/
def initSecret (old : EpochSecrets C) (list : Proposals) : Option C.Secret :=
  match list.ofType .external_init with
  | [] => old.init_secret
  | (_, x) :: _ => do externalInitR C x.kem_output (← externalKeyPair C old.external_secret).1

/-- 12.4.2, for a message that `unprotect` has returned. -/
def processCommit (old : Member C) (message : AuthenticatedContent) (received : List AuthenticatedContent)
    (operation : ResumptionPSKUsage) (psks : PSKs) : Option (Member C) := do
  let ⟨wire_format, content@{ content_type := .commit, select := commit, .. }, signature, tag⟩ := message | none
  -- the epoch
  guard (content.epoch = old.context.epoch)
  -- the list of proposals
  let list ← resolve C old.context.epoch content.sender received commit.proposals
  list.validate C old.toGroup operation content.sender
  guard (∀ x ∈ list.ofType .remove, x.2.removed ≠ old.leaf_index)
  let (t, extensions, added) ← list.apply old.toGroup
  -- the path
  let ⟨⟨t⟩, L⟩ ← committerLeaf t content.sender
  guard (content.sender.sender_type = .new_member_commit →
    ∀ path ∈ commit.path, (replacesKey old.ratchet_tree list path.leaf_node).isSome)
  let (t, fresh, commit_secret) ← processPath C old list t extensions L (added.filterMap (Place.leaf _ ·.1)) commit.path
  -- the new epoch
  let psk_secret ← psks.secret C list.psks
  let init_secret ← initSecret C old.secrets list
  let (context, _, secrets, confirmation_tag) ←
    nextEpoch C old.toGroup t extensions wire_format content signature init_secret commit_secret psk_secret
  -- the confirmation tag
  guard (confirmation_tag = tag)
  let interim_transcript_hash ← interim_transcript_hash C context.confirmed_transcript_hash tag
  let keys := deleteOutdated C t (fresh ++ old.keys)
  return { old with context, ratchet_tree := ⟨t⟩, interim_transcript_hash, keys, secrets }

/-! ## 12.4.3 Adding members to the group -/

/-- 12.4.3. -/
def createGroupInfo (member : Member C) (extensions : List Extension) (key : C.Signature.PrivateKey)
    (random : C.Signature.Randomness) : Signing GroupInfo := do
  let confirmation_tag ← confirmation_tag C member.secrets.confirmation_key member.context
  let x : GroupInfo := ⟨member.context, extensions, confirmation_tag, member.leaf_index, ""⟩
  return { x with signature := ← SignWithLabel C key "GroupInfoTBS" (← GroupInfoTBS x) random }

/-- 8, 12.4.3.3: the extensions for a GroupInfo have the external public key of the epoch and the tree of the group. -/
def Member.PermittedExtensions (member : Member C) (extensions : List Extension) : Bool :=
  (∀ data ∈ extension extensions .external_pub,
    ∃ pair ∈ externalKeyPair C member.secrets.external_secret, write (ExternalPub.mk pair.2) = some data) ∧
  ∀ data ∈ extension extensions .ratchet_tree, write member.ratchet_tree = some data

/-- 12.4.3.1. -/
def welcome_nonce (welcome_secret : C.Secret) := ExpandWithLabel C welcome_secret "nonce" "" C.AEAD.Nn
def welcome_key (welcome_secret : C.Secret) := ExpandWithLabel C welcome_secret "key" "" C.AEAD.Nk

/-- 12.4.1: one Welcome message for new members, with `random m` for member `m`. -/
def createWelcome (group_info : GroupInfo) (welcome_secret : C.Secret) (new : List (KeyPackage × GroupSecrets))
    (random : Nat → C.KEM.EncapRandom) : Option Welcome := do
  let encrypted_group_info : Bytes :=
    (← C.AEAD.Seal (← welcome_key C welcome_secret) (← welcome_nonce C welcome_secret) "" (← write group_info))
  let secrets ← new.zipIdx.mapM fun ((key_package, group_secrets), m) => do
    return ⟨← key_package.ref C,
      ← EncryptWithLabel C key_package.init_key "Welcome" encrypted_group_info (← write group_secrets) (random m)⟩
  return ⟨C.value, secrets, encrypted_group_info⟩

/-- 12.4.1: the Welcome messages for a Commit cover every new member. -/
def PermittedWelcomes (welcomes : List Welcome) (new : List KeyPackage) : Bool :=
  ∀ x ∈ new, ∃ w ∈ welcomes, ∃ s ∈ w.secrets, x.ref C = some s.new_member

/-- 12.4.3.1: the checks on `unmerged_leaves` and `encryption_key` of all parent nodes in a subtree. -/
def verifyParentNodes (t : Tree d) : {k : Nat} → Place d k → Option Unit
  | 0, _ => pure ()
  | _ + 1, P => do
    if let some node := t.parentNode P then
      for index in node.unmerged_leaves do
        let (L, _) ← t.member index
        guard (L ∈ P.leaves)
        let between := L.steps.takeWhile fun x => AnyPlace.mk x.node ≠ ⟨P⟩
        guard (∀ x ∈ between, ∀ Q ∈ t.parentNode x.node, index ∈ Q.unmerged_leaves)
      guard (∀ x ∈ Place.subtree .root, x ≠ ⟨P⟩ → t.encryption_key x ≠ some node.encryption_key)
    verifyParentNodes t P.left
    verifyParentNodes t P.right

/-- 12.4.3.1: the integrity of the ratchet tree. -/
def verifyTree (context : GroupContext) (t : Tree d) : Option Unit := do
  guard ((← treeHash C t .root) = context.tree_hash)
  verifyParentHashes C t .root
  t.validateLeaves C context
  verifyParentNodes t .root

/-- 12.4.3, 12.4.3.3: what both kinds of joiner take from a GroupInfo. `fetched` is a tree from another source. -/
def GroupInfo.verify (x : GroupInfo) (fetched : Option RatchetTree) : Option Group := do
  let ⟨t⟩ ← (extension x.extensions .ratchet_tree).elim fetched (decode RatchetTree)
  let (_, signer) ← t.member x.signer
  VerifyWithLabel C signer.signature_key "GroupInfoTBS" (← GroupInfoTBS x) x.signature
  guard (x.group_context.cipher_suite = C.value)
  verifyTree C x.group_context t
  let interim ← interim_transcript_hash C x.group_context.confirmed_transcript_hash x.confirmation_tag
  return ⟨x.group_context, ⟨t⟩, interim⟩

/-- 12.4.3.1: the decryption of the GroupSecrets and the GroupInfo. -/
def Welcome.decrypt (x : Welcome) (key_package : KeyPackage) (init_key_priv : C.KEM.PrivateKey) (psks : PSKs) :
    Option (GroupSecrets × GroupInfo) := do
  let ref ← key_package.ref C
  let ⟨_, kem_output, ciphertext⟩ ← x.secrets.find? (·.new_member = ref)
  guard (x.cipher_suite = C.value ∧ key_package.cipher_suite = x.cipher_suite)
  let group_secrets ← decode GroupSecrets
    (← DecryptWithLabel C init_key_priv "Welcome" x.encrypted_group_info kem_output ciphertext)
  let welcome_secret ← welcome_secret C group_secrets.joiner_secret (← psks.secret C group_secrets.psks)
  let group_info ←
    C.AEAD.Open (← welcome_key C welcome_secret) (← welcome_nonce C welcome_secret) "" x.encrypted_group_info
  return (group_secrets, ← decode GroupInfo group_info)

/-- 12.4.3.1: the private keys from the common ancestor on. -/
def pathKeys (t : Tree d) (signer : uint32) (my_leaf : Leaf d) : Option PathSecret → Option (PrivateKeys C)
  | some ⟨path_secret⟩ => do
    let (signer, _) ← t.member signer
    let path := (t.filteredDirectPath signer).dropWhile (my_leaf ∉ ·.copathChild.leaves)
    guard (path ≠ [])
    return (← derivePrivateKeys C t path path_secret).1
  | none => some []

/-- 12.4.3.1: a group to which a resumption PSK can refer, with the ReInit proposal in its last Commit. -/
structure Referenced where
  context : GroupContext
  reinit : Option ReInit

/-- 11.2, 11.3, 12.4.3.1: the new group continues the group to which a PSK with the usage `reinit` or `branch` refers. -/
def verifyContinuation (groups : List Referenced) (new : GroupContext) (id : PreSharedKeyID.Resumption) :
    Option Unit := do
  guard (new.epoch = 1)
  let old ← groups.find? (·.context.group_id = id.psk_group_id)
  if id.usage = .reinit then
    let x ← old.reinit
    guard (id.psk_epoch = old.context.epoch)
    guard (new.group_id = x.group_id ∧ mls10 = x.version ∧ new.cipher_suite = x.cipher_suite ∧
      new.extensions = x.extensions)
  else
    guard (new.cipher_suite = old.context.cipher_suite)

/-- 12.4.3.1: the PSKs of type `resumption` with the usage `reinit` or `branch`. -/
def continued (psks : List PreSharedKeyID) : List PreSharedKeyID.Resumption :=
  psks.filterMap fun
    | ⟨.resumption, id, _⟩ => if id.usage ∈ [.reinit, .branch] then id else none
    | ⟨.external, _, _⟩ => none

/-- 11.2, 11.3, 12.4.1: the GroupContext and the PSKs in the Welcome message of a reinitialization or a branching. -/
def PermittedContinuation (operation : ResumptionPSKUsage) (old : Referenced) (new : GroupContext)
    (psks : List PreSharedKeyID) : Bool :=
  ∃ id ∈ continued psks, id.usage = operation ∧ (verifyContinuation [old] new id).isSome

/-- 12.4.3.1. -/
def processWelcome (x : Welcome) (key_package : KeyPackage) (init_key_priv leaf_priv : C.KEM.PrivateKey) (psks : PSKs)
    (fetched : Option RatchetTree) (groups : List Referenced) : Option (Member C) := do
  -- the secrets and the GroupInfo
  let (group_secrets, group_info) ← x.decrypt C key_package init_key_priv psks
  guard ((continued group_secrets.psks).length ≤ 1)
  let group ← group_info.verify C fetched
  -- the new group state
  let t := group.ratchet_tree.tree
  let mine ← write key_package.leaf_node
  let (my_leaf, _) ← t.members.find? (write ·.2 = some mine)
  let keys ← pathKeys C t group_info.signer my_leaf group_secrets.path_secret
  let psk_secret ← psks.secret C group_secrets.psks
  let secrets ← deriveSecrets C (← epoch_secret C group_secrets.joiner_secret psk_secret group.context)
  -- the confirmation tag
  guard ((← confirmation_tag C secrets.confirmation_key group.context) = group_info.confirmation_tag)
  -- the old group
  (continued group_secrets.psks).forM (verifyContinuation groups group.context)
  return { group with leaf_index := ← uint 32 my_leaf.index, secrets
                      keys := (key_package.leaf_node.encryption_key, leaf_priv) :: keys }

/-- 12.4.3.2: what an external joiner needs for `createCommit`. -/
def prepareExternalCommit (x : GroupInfo) (fetched : Option RatchetTree) (random : C.KEM.EncapRandom) :
    Option (Group × ExternalInit × C.Secret) := do
  let group ← x.verify C fetched
  let ⟨external_pub⟩ ← decode ExternalPub (← extension x.extensions .external_pub)
  let (kem_output, init_secret) ← externalInitS C external_pub random
  return (group, ⟨kem_output⟩, init_secret)

/-! ## 17.1 Cipher suites -/

/-- 17.1. -/
def HMAC (H : Hash) (key text : Bytes) : Option Bytes := if h : _ then Rfc2104.HMAC H key text h else none

/-- 5.1.1: the formats of signature public keys. -/
def eddsaKey (n : Nat) (key : SignaturePublicKey) : Option (Vector Byte n) := decode _ key
def ecdsaKey {K : Fq} (D : Domain K) (key : SignaturePublicKey) : Option (Point K) := do
  return some (← Rfc9846.validatePoint D (← decode _ key))

section
open Fips180 Rfc8032 Rfc9180 Rfc9846 Sp800186

abbrev suite (value : uint16) (HPKE : Ciphersuite) (Hash : Hash) (Signature : SignatureScheme)
    (key : Bytes → Option Signature.PublicKey) : Suite :=
  ⟨value, HPKE, Hash, HMAC Hash, Signature, key⟩

/-- Table 7, with either equation that RFC 8032 allows for verification. -/
abbrev MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 (e : Equation) :=
  suite 0x0001 { KEM := DHKEM_X25519.toKEM, KDF := HKDF_SHA256, AEAD := AES_128_GCM } SHA256.bytes
    (ed25519 e) (eddsaKey 32)
abbrev MLS_128_DHKEMP256_AES128GCM_SHA256_P256 :=
  suite 0x0002 { KEM := DHKEM_P256.toKEM, KDF := HKDF_SHA256, AEAD := AES_128_GCM } SHA256.bytes
    ecdsa_secp256r1_sha256 (ecdsaKey P256)
abbrev MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 (e : Equation) :=
  suite 0x0003 { KEM := DHKEM_X25519.toKEM, KDF := HKDF_SHA256, AEAD := ChaCha20Poly1305 } SHA256.bytes
    (ed25519 e) (eddsaKey 32)
abbrev MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 (e : Equation) :=
  suite 0x0004 { KEM := DHKEM_X448.toKEM, KDF := HKDF_SHA512, AEAD := AES_256_GCM } SHA512.bytes
    (ed448 e) (eddsaKey 57)
abbrev MLS_256_DHKEMP521_AES256GCM_SHA512_P521 :=
  suite 0x0005 { KEM := DHKEM_P521.toKEM, KDF := HKDF_SHA512, AEAD := AES_256_GCM } SHA512.bytes
    ecdsa_secp521r1_sha512 (ecdsaKey P521)
abbrev MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 (e : Equation) :=
  suite 0x0006 { KEM := DHKEM_X448.toKEM, KDF := HKDF_SHA512, AEAD := ChaCha20Poly1305 } SHA512.bytes
    (ed448 e) (eddsaKey 57)
abbrev MLS_256_DHKEMP384_AES256GCM_SHA384_P384 :=
  suite 0x0007 { KEM := DHKEM_P384.toKEM, KDF := HKDF_SHA384, AEAD := AES_256_GCM } SHA384.bytes
    ecdsa_secp384r1_sha384 (ecdsaKey P384)

end

/-- 17.1: the cipher suites of a client include the one that is mandatory to implement. -/
def PermittedSuites (implemented : List CipherSuite) : Bool :=
  (MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain).value ∈ implemented

/-! ## 17.1 to 17.10 Registries -/

/-- 17.1: the kinds of values in a registry of code points. -/
inductive Entry
  | reserved | named | GREASE | privateUse | unassigned
  deriving DecidableEq

/-- 17.1: a registry with names for the values from 1 to `last`. -/
def registry (last : uint16) (grease : List uint16) (value : uint16) : Entry :=
  if value = 0x0000 then .reserved
  else if value ≤ last then .named
  else if value ∈ grease then .GREASE
  else if 0xF000 ≤ value then .privateUse
  else .unassigned

/-- 17.1: the column Recommended has "Y". -/
def Entry.recommended (x : Entry) : Bool := x ∈ [.named, .GREASE]

/-- Table 6. -/
def cipherSuiteRegistry := registry 0x0007 GREASE
/-- Table 8. -/
def wireFormatRegistry := registry 0x0005 []
/-- Table 9. -/
def extensionTypeRegistry := registry 0x0005 GREASE
/-- Table 10. -/
def proposalTypeRegistry := registry 0x0007 GREASE
/-- Table 11. -/
def credentialTypeRegistry := registry 0x0002 GREASE

/-- Table 12. -/
def signatureLabels : List Bytes := ["FramedContentTBS", "LeafNodeTBS", "KeyPackageTBS", "GroupInfoTBS"].map ascii

/-- 5.1.2, 17.6: the labels for the signatures that extensions add are distinct. -/
def RecommendedSignatureLabels (labels : List Bytes) : Bool := (signatureLabels ++ labels).Nodup

/-- Table 13. -/
def encryptionLabels : List Bytes := ["UpdatePathNode", "Welcome"].map ascii

/-- 5.1.3, 17.7: the labels for the encryptions that extensions add are distinct. -/
def RecommendedEncryptionLabels (labels : List Bytes) : Bool := (encryptionLabels ++ labels).Nodup

/-- 17.10: the version that the optional parameter of the media type expresses. -/
def mediaTypeVersion (version : Option Bytes) : Option ProtocolVersion :=
  if version ∈ [none, some (ascii "1.0")] then mls10 else none

end Standards.Rfc9420
