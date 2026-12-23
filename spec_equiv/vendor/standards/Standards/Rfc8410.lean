import Standards.Pkix
import Standards.Rfc8032

/-!
# RFC 8410, Algorithm Identifiers for Ed25519, Ed448, X25519, and X448 (August 2018)

With the verified errata and the update by RFC 9295. The types that the text repeats from RFC 5280 and RFC 5958 are in
`Standards.Pkix`, and so are the functions that read and write keys in a `KeyFormat`. The module of section 9 stands
before the sections that use it. A hyphen in a name is written as an underscore, and a rejection is `none` or `false`.
-/
namespace Standards.Rfc8410
open X690 Pkix Rfc8032

/-- 3. -/
def id_X25519 : OID := [1, 3, 101, 110]
def id_X448 : OID := [1, 3, 101, 111]
def id_Ed25519 : OID := [1, 3, 101, 112]
def id_Ed448 : OID := [1, 3, 101, 113]

/-- 3 and 8. -/
inductive Algorithm | X25519 | X448 | Ed25519 | Ed448

/-- 9. -/
def pk_Ed25519 : PUBLIC_KEY := ⟨id_Ed25519, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩
def sa_Ed25519 : SIGNATURE_ALGORITHM := ⟨id_Ed25519, [pk_Ed25519]⟩
def pk_Ed448 : PUBLIC_KEY := ⟨id_Ed448, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩
def sa_Ed448 : SIGNATURE_ALGORITHM := ⟨id_Ed448, [pk_Ed448]⟩
def pk_X25519 : PUBLIC_KEY := ⟨id_X25519, [keyAgreement]⟩
def kaa_X25519 : KEY_AGREE := ⟨id_X25519, [pk_X25519]⟩
def pk_X448 : PUBLIC_KEY := ⟨id_X448, [keyAgreement]⟩
def kaa_X448 : KEY_AGREE := ⟨id_X448, [pk_X448]⟩

/-- 4: the length of a key in octets, which RFC 7748 and RFC 8032 fix for public and private keys alike. -/
abbrev Algorithm.size : Algorithm → Nat
  | X25519 | Ed25519 => 32
  | X448 => 56
  | Ed448 => 57

/-- 7. -/
abbrev CurvePrivateKey (a : Algorithm) := Vector Byte a.size

/-- 4 and 7. -/
instance keyFormat : KeyFormat Algorithm where
  set := [.X25519, .X448, .Ed25519, .Ed448]
  pk | .X25519 => pk_X25519 | .X448 => pk_X448 | .Ed25519 => pk_Ed25519 | .Ed448 => pk_Ed448
  size := Algorithm.size
  PrivateKey := CurvePrivateKey
  write := encode
  read _ := decode

/-- 4: the public key of a private key. -/
def publicKey : (a : Algorithm) → CurvePrivateKey a → Vector Byte a.size
  | .X25519 => Rfc7748.publicKey25519
  | .X448 => Rfc7748.publicKey448
  | .Ed25519 => Ed25519.publicKey
  | .Ed448 => Ed448.publicKey

/-- 5: whether the bits are allowed, where `cA` tells a CA certificate from an end entity certificate. -/
def keyUsage (a : Algorithm) (cA : Bool) (u : KeyUsage) : Bool :=
  match a with
  | .X25519 | .X448 => u.has keyAgreement ∧ ¬(u.has encipherOnly ∧ u.has decipherOnly)
  | .Ed25519 | .Ed448 =>
    if cA then u.hasSome [nonRepudiation, digitalSignature, keyCertSign, cRLSign]
    else u.hasSome [nonRepudiation, digitalSignature]

/-- 5, as section 3 of RFC 9295 replaces it. -/
def Rfc9295.keyUsage (a : Algorithm) (cA cRLIssuer : Bool) (u : KeyUsage) : Bool :=
  match a with
  | .X25519 | .X448 => u.has keyAgreement ∧ ¬(u.has encipherOnly ∧ u.has decipherOnly) ∧
      u.hasNone [digitalSignature, nonRepudiation, keyEncipherment, dataEncipherment, keyCertSign, cRLSign]
  | .Ed25519 | .Ed448 =>
    u.hasNone [keyEncipherment, dataEncipherment, keyAgreement, encipherOnly, decipherOnly] ∧
    (cRLIssuer → u.has cRLSign) ∧
    if cA then u.has keyCertSign
    else u.hasSome [nonRepudiation, digitalSignature, cRLSign] ∧ ¬u.has keyCertSign

/-- 1: contexts are not used. -/
def noContext : Context := ⟨[], by decide⟩

/-- 6: the signature on the encoding of a value. -/
def sign (K : KeyPackage Algorithm) (toBeSigned : Value) : Option SIGNED := do
  let M ← toBeSigned.encode
  let signature : Bytes ← match K with
    | ⟨.Ed25519, k, _, _⟩ => if _ : Ed25519.Short M then some (Ed25519.sign .Ed25519 k M) else none
    | ⟨.Ed448, k, _, _⟩ => some (Ed448.sign (.Ed448 noContext) k M)
    | _ => none
  return ⟨toBeSigned, K.identifier, bitsOfBytesMsb signature⟩

/-- 6: the check of such a signature, with either equation of RFC 8032. -/
def verify (e : Equation) (P : PublicKey Algorithm) (S : SIGNED) : Bool := Id.run do
  if ¬takes [sa_Ed25519, sa_Ed448] S.algorithmIdentifier P.subjectPublicKeyInfo.algorithm then return false
  let some M := S.toBeSigned.encode | return false
  match P with
  | ⟨.Ed25519, A⟩ =>
    let some signature := octets 64 S.signature | return false
    if _ : Ed25519.Short M then return Ed25519.verify e .Ed25519 A M signature else return false
  | ⟨.Ed448, A⟩ =>
    let some signature := octets 114 S.signature | return false
    return Ed448.verify e (.Ed448 noContext) A M signature
  | _ => return false

/-- 8: the names where the curve is known, and where it is not known or relevant. -/
def Algorithm.name : Algorithm → String
  | X25519 => "X25519"
  | X448 => "X448"
  | Ed25519 => "Ed25519"
  | Ed448 => "Ed448"

def Algorithm.genericName : Algorithm → String
  | X25519 | X448 => "ECDH"
  | Ed25519 | Ed448 => "EdDSA"

/-- 12: the algorithms with which one public key is used. -/
def PermittedUses (used : List Algorithm) : Bool := ∀ a ∈ used, ∀ b ∈ used, a.genericName = b.genericName

/-- A: the private key matches the masking requirements, so that masking leaves it as it is. -/
def masked : (a : Algorithm) → CurvePrivateKey a → Bool
  | .X25519, k => Rfc7748.decodeScalar25519 k = natOfBytesLE k
  | .X448, k => Rfc7748.decodeScalar448 k = natOfBytesLE k
  | .Ed25519, _ | .Ed448, _ => true

/-- A: masking and reduction modulo p leave the public key as it is. -/
def reduced : PublicKey Algorithm → Bool
  | ⟨.X25519, u⟩ => (Rfc7748.decodeUCoordinate25519 u).val = natOfBytesLE u
  | ⟨.X448, u⟩ => (Rfc7748.decodeUCoordinate448 u).val = natOfBytesLE u
  | ⟨.Ed25519, _⟩ | ⟨.Ed448, _⟩ => true

/-- A: the public key is not rejected for its format. -/
def wellFormed : PublicKey Algorithm → Bool
  | ⟨.Ed25519, A⟩ => (Ed25519.decode A).isSome
  | ⟨.Ed448, A⟩ => (Ed448.decode A).isSome
  | ⟨.X25519, _⟩ | ⟨.X448, _⟩ => true

/-- A: there is no key mismatch. -/
def consistent (K : KeyPackage Algorithm) : Bool := K.publicKey.all (· = publicKey K.algorithm K.privateKey)

end Standards.Rfc8410
