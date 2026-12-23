import Standards.Pkix
import Standards.Sec1

/-!
# RFC 5480, Elliptic Curve Cryptography Subject Public Key Information (March 2009)

With the verified errata and the update by RFC 8813. The types that the text repeats from RFC 5280 are in
`Standards.Pkix`. A hyphen in a name is written as an underscore, and a rejection is `none`.
-/
namespace Standards.Rfc5480
open X690 Pkix Sp800186 Rfc8017

/-! ## 2 Subject public key information fields -/

/-- 2.1.1. -/
def id_ecPublicKey : OID := [1, 2, 840, 10045, 2, 1]

/-- 2.1.1. -/
inductive ECParameters
  | namedCurve (id : OID)

instance ECParameters.syntax : Syntax ECParameters where
  value | .namedCurve id => .oid id
  guess
    | .oid id => some (.namedCurve id)
    | _ => none

/-- 2.1.1.1. -/
def secp192r1 : OID := [1, 2, 840, 10045, 3, 1, 1]
def sect163k1 : OID := [1, 3, 132, 0, 1]
def sect163r2 : OID := [1, 3, 132, 0, 15]
def secp224r1 : OID := [1, 3, 132, 0, 33]
def sect233k1 : OID := [1, 3, 132, 0, 26]
def sect233r1 : OID := [1, 3, 132, 0, 27]
def secp256r1 : OID := [1, 2, 840, 10045, 3, 1, 7]
def sect283k1 : OID := [1, 3, 132, 0, 16]
def sect283r1 : OID := [1, 3, 132, 0, 17]
def secp384r1 : OID := [1, 3, 132, 0, 34]
def sect409k1 : OID := [1, 3, 132, 0, 36]
def sect409r1 : OID := [1, 3, 132, 0, 37]
def secp521r1 : OID := [1, 3, 132, 0, 35]
def sect571k1 : OID := [1, 3, 132, 0, 38]
def sect571r1 : OID := [1, 3, 132, 0, 39]

/-- 2.1.1.1: the curves, each with its domain parameters. -/
def namedCurves : List (OID × (K : Fq) × Domain K) := [
  (secp192r1, ⟨_, P192⟩), (sect163k1, ⟨_, K163⟩), (sect163r2, ⟨_, B163⟩), (secp224r1, ⟨_, P224⟩),
  (sect233k1, ⟨_, K233⟩), (sect233r1, ⟨_, B233⟩), (secp256r1, ⟨_, P256⟩), (sect283k1, ⟨_, K283⟩),
  (sect283r1, ⟨_, B283⟩), (secp384r1, ⟨_, P384⟩), (sect409k1, ⟨_, K409⟩), (sect409r1, ⟨_, B409⟩),
  (secp521r1, ⟨_, P521⟩), (sect571k1, ⟨_, K571⟩), (sect571r1, ⟨_, B571⟩)]

/-- 2.1.2. -/
def id_ecDH : OID := [1, 3, 132, 1, 12]
def id_ecMQV : OID := [1, 3, 132, 1, 13]

/-- 2.1. -/
inductive Algorithm | ecPublicKey | ecDH | ecMQV

def Algorithm.id : Algorithm → OID
  | ecPublicKey => id_ecPublicKey
  | ecDH => id_ecDH
  | ecMQV => id_ecMQV

/-- 2.1: the algorithms with which a key is used. -/
inductive Use | ECDSA | ECDH | ECMQV | other

def PermittedUse : Algorithm → Use → Bool
  | .ecPublicKey, _ | .ecDH, .ECDH | .ecMQV, .ECMQV => true
  | _, _ => false

/-- 2.1, 2.2: the identifiers and the first octets of keys that an implementation supports. -/
def PermittedSupport (algorithms : List OID) (forms : List Byte) : Bool :=
  id_ecPublicKey ∈ algorithms ∧ 0x04 ∈ forms ∧ (0x02 ∈ forms ↔ 0x03 ∈ forms) ∧ ∀ x ∈ forms, x ∈ [0x04, 0x02, 0x03]

/-- 2.2: an octet string in the uncompressed or the compressed form. -/
abbrev ECPoint := {X : Bytes // X.head? ∈ [some 0x04, some 0x02, some 0x03]}

/-- 2: what the fields hold. -/
structure PublicKey where
  algorithm : Algorithm
  parameters : ECParameters
  key : ECPoint

def PublicKey.subjectPublicKeyInfo (P : PublicKey) : SubjectPublicKeyInfo :=
  ⟨⟨P.algorithm.id, value P.parameters⟩, bitsOfBytesMsb P.key⟩

def publicKey (I : SubjectPublicKeyInfo) : Option PublicKey := do
  let algorithm ← [Algorithm.ecPublicKey, .ecDH, .ecMQV].find? (·.id = I.algorithm.algorithm)
  let parameters ← ofValue (← I.algorithm.parameters)
  let key ← octets (I.subjectPublicKey.length / 8) I.subjectPublicKey
  if h : _ then return ⟨algorithm, parameters, key, h⟩ else none

/-- 2.2: the curve and the point, for a curve of 2.1.1.1. -/
def PublicKey.point (P : PublicKey) : Option ((K : Fq) × Domain K × Point K) := do
  let .namedCurve id := P.parameters
  let ⟨K, T⟩ ← namedCurves.lookup id
  return ⟨K, T, ← Sec1.octetsToPoint T.toCurve P.key⟩

/-! ## 3 Key usage bits -/

/-- 3: whether the bits are allowed, where `cA` tells a CA certificate from an end entity certificate. -/
def keyUsage (a : Algorithm) (cA : Bool) (u : KeyUsage) : Bool :=
  ¬(u.has encipherOnly ∧ u.has decipherOnly) && match a with
  | .ecPublicKey => u.hasOnly ([digitalSignature, nonRepudiation, keyAgreement] ++
      (if cA then [keyCertSign, cRLSign] else []) ++ if u.has keyAgreement then [encipherOnly, decipherOnly] else [])
  | .ecDH | .ecMQV =>
    u.has keyAgreement ∧ u.hasNone [digitalSignature, nonRepudiation, keyEncipherment, keyCertSign, cRLSign]

/-- 3: the recommendation for CA certificates. -/
def recommended (u : KeyUsage) : Bool :=
  u.hasSome [keyCertSign, cRLSign] → u.hasNone [keyAgreement, encipherOnly, decipherOnly]

/-- 3, with the addition in section 3 of RFC 8813. -/
def Rfc8813.keyUsage (a : Algorithm) (cA : Bool) (u : KeyUsage) : Bool :=
  Rfc5480.keyUsage a cA u ∧ u.hasNone [keyEncipherment, dataEncipherment]

/-! ## 4 Security considerations -/

/-- 4: a row of the first table. The last row has no greatest key size. -/
structure Comparable where
  security : Nat
  least : Nat
  greatest : Option Nat
  digests : List OID
  curves : List OID

def comparable : List Comparable := [
  ⟨80, 160, some 223, [id_sha1, id_sha224, id_sha256, id_sha384, id_sha512], [sect163k1, sect163r2, secp192r1]⟩,
  ⟨112, 224, some 255, [id_sha224, id_sha256, id_sha384, id_sha512], [secp224r1, sect233k1, sect233r1]⟩,
  ⟨128, 256, some 383, [id_sha256, id_sha384, id_sha512], [secp256r1, sect283k1, sect283r1]⟩,
  ⟨192, 384, some 511, [id_sha384, id_sha512], [secp384r1, sect409k1, sect409r1]⟩,
  ⟨256, 512, none, [id_sha512], [secp521r1, sect571k1, sect571r1]⟩]

/-- 4: the three choices provide roughly the same bits of security. -/
def RecommendedChoice (size : Nat) (digest curve : OID) : Bool :=
  ∃ r ∈ comparable, r.least ≤ size ∧ r.greatest.all (size ≤ ·) ∧ digest ∈ r.digests ∧ curve ∈ r.curves

/-- 4: the second table, with bits of security, key size, digest and curve. -/
def choices : List (Nat × Nat × OID × OID) := [
  (80, 192, id_sha256, secp192r1), (112, 224, id_sha256, secp224r1), (128, 256, id_sha256, secp256r1),
  (192, 384, id_sha384, secp384r1), (256, 512, id_sha512, secp521r1)]

/-- 4: MD2 and MD5 serve only to verify existing signatures. -/
def RecommendedDigest (digest : OID) (existing : Bool) : Bool := digest ∈ [id_md2, id_md5] → existing

/-! ## A ASN.1 module

The identifiers of hash functions and all that concerns RSA are in `Standards.Rfc8017`. -/

/-- A. -/
def id_dsa : OID := [1, 2, 840, 10040, 4, 1]

structure DSAPublicKey where
  y : Int

instance DSAPublicKey.syntax : Syntax DSAPublicKey where
  value k := .integer k.y
  guess
    | .integer y => some ⟨y⟩
    | _ => none

structure DSS_Parms where
  (p q g : Int)

instance DSS_Parms.syntax : Syntax DSS_Parms where
  value P := .sequence [.integer P.p, .integer P.q, .integer P.g]
  guess
    | .sequence [.integer p, .integer q, .integer g] => some ⟨p, q, g⟩
    | _ => none

def dhpublicnumber : OID := [1, 2, 840, 10046, 2, 1]

abbrev DHPublicKey := DSAPublicKey

structure ValidationParms where
  seed : Bits
  pgenCounter : Int

instance ValidationParms.syntax : Syntax ValidationParms where
  value V := .sequence [.bitString V.seed, .integer V.pgenCounter]
  guess
    | .sequence [.bitString seed, .integer pgenCounter] => some ⟨seed, pgenCounter⟩
    | _ => none

structure DomainParameters where
  (p g q : Int)
  j : Option Int
  validationParms : Option ValidationParms

instance DomainParameters.syntax : Syntax DomainParameters where
  value D := .sequence ([.integer D.p, .integer D.g, .integer D.q] ++
    (D.j.map .integer).toList ++ (D.validationParms.map value).toList)
  guess
    | .sequence (.integer p :: .integer g :: .integer q :: rest) =>
      some ⟨p, g, q, rest.findSome? fun | .integer j => j | _ => none, rest.findSome? ofValue⟩
    | _ => none

def id_keyExchangeAlgorithm : OID := [2, 16, 840, 1, 101, 2, 1, 1, 22]

abbrev KEA_Parms_Id := Bytes

def id_dsa_with_sha1 : OID := [1, 2, 840, 10040, 4, 3]
def id_dsa_with_sha224 : OID := [2, 16, 840, 1, 101, 3, 4, 3, 1]
def id_dsa_with_sha256 : OID := [2, 16, 840, 1, 101, 3, 4, 3, 2]
def ecdsa_with_SHA1 : OID := [1, 2, 840, 10045, 4, 1]
def ecdsa_with_SHA224 : OID := [1, 2, 840, 10045, 4, 3, 1]
def ecdsa_with_SHA256 : OID := [1, 2, 840, 10045, 4, 3, 2]
def ecdsa_with_SHA384 : OID := [1, 2, 840, 10045, 4, 3, 3]
def ecdsa_with_SHA512 : OID := [1, 2, 840, 10045, 4, 3, 4]

/-- A: the remarks on the parameters of digest and signature algorithms. -/
def parametersAllowed (a : AlgorithmIdentifier) : Bool :=
  (a.algorithm ∈ [id_md2, id_md5, md2WithRSAEncryption, md5WithRSAEncryption, sha1WithRSAEncryption] →
    a.parameters = some .null) ∧
  (a.algorithm ∈ [id_sha1, id_sha224, id_sha256, id_sha384, id_sha512] →
    a.parameters = none ∨ a.parameters = some .null) ∧
  (a.algorithm ∈ [id_dsa_with_sha1, id_dsa_with_sha224, id_dsa_with_sha256, ecdsa_with_SHA1, ecdsa_with_SHA224,
    ecdsa_with_SHA256, ecdsa_with_SHA384, ecdsa_with_SHA512] → a.parameters = none)

/-- A: the parameters that are preferred absent. -/
def RecommendedParameters (a : AlgorithmIdentifier) : Bool :=
  a.algorithm ∈ [id_sha1, id_sha224, id_sha256, id_sha384, id_sha512] → a.parameters = none

/-- A. -/
structure DSA_Sig_Value where
  (r s : Int)

instance DSA_Sig_Value.syntax : Syntax DSA_Sig_Value where
  value S := .sequence [.integer S.r, .integer S.s]
  guess
    | .sequence [.integer r, .integer s] => some ⟨r, s⟩
    | _ => none

abbrev ECDSA_Sig_Value := DSA_Sig_Value

end Standards.Rfc5480
