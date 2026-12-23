import Standards.Sec1

/-! # SEC 1: requirements that no algorithm states -/
namespace Standards.Sec1

/-- 2.1.1, and 2.1.2: the size of a prime field, and the degree and reduction polynomial of a binary field. -/
def RecommendedField : Fq → Prop
  | Fq.prime p => clog2 p ∈ [192, 224, 256, 384, 521]
  | Fq.binary m r _ => (m, 2 ^ m + r.toNat) ∈ table1

/-- 2.1.2: a Koblitz curve. -/
def Koblitz {m r odd} (E : Curve (.binary m r odd)) : Prop := Fq.val E.a ∈ [0, 1] ∧ Fq.val E.b ∈ [0, 1]

/-- 3.1.3, and 3.1.1.2.1 and 3.1.2.2.1: the checks that `a` and `b`, and that `G`, derive from the seed `S`. -/
def CurveFromSeed (S : Bytes) (Hash : Hash) : {K : Fq} → Curve K → Prop
  | Fq.prime p, E => ∃ b ∈ selectCurve S (.prime p) Hash E.a, E.b = b ∨ E.b = -b
  | Fq.binary m r odd, E => selectCurve S (.binary m r odd) Hash E.a = some E.b
def PointFromSeed (S : Bytes) (Hash : Hash) {K : Fq} (T : Domain K) : Prop :=
  selectPoint S Hash T.toCurve T.h = some (some (some T.G))

/-- 3.1.1.1, and 3.1.2.1: a selection for which the seed `S` is provided. -/
def RecommendedSelection (S : Bytes) (Hash : Hash) {K : Fq} (T : Domain K) : Prop :=
  CurveFromSeed S Hash T.toCurve ∨ PointFromSeed S Hash T

/-- 3.2: the public key of a pair. -/
def PermittedKeyPair {K : Fq} (T : Domain K) (U : KeyPair T) : Prop := U.Q = T.mul U.d T.G

/-- 3.5: the security level `t` of a hash function, where collision resistance is necessary and where it is not. -/
def PermittedHash (Hash : Hash) (t : Nat) (collisionResistance : Bool) : Prop :=
  if collisionResistance then 2 * t ≤ 8 * Hash.L else t ≤ 8 * Hash.L

/-- 3.5: the length of the hash values, for the security level `t`. -/
def RecommendedHash (Hash : Hash) (t : Level) : Prop := 8 * Hash.L = 2 * t.val

/-- 3.11: the security level `t` for data that needs protection up to the end of `year`. -/
def PermittedLevel (year : Nat) (t : Level) : Prop := (year > 2010 → t.val ≥ 112) ∧ (year > 2030 → t.val ≥ 128)
def RecommendedLevel (year : Nat) (t : Level) : Prop := (year > 2040 → t.val ≥ 192) ∧ (year > 2080 → t.val ≥ 256)

/-- 4.1.1, and 5.1.1, 6.1.1 and 6.2.1: the parameters are valid at the security level `t`. -/
def PermittedDomain (isPrime : Nat → Bool) (t : Level) : {K : Fq} → Domain K → Prop
  | Fq.prime p, T => validatePrime isPrime t p T.a.val T.b.val T.G.1.val T.G.2.val T.n T.h
  | Fq.binary m r _, T => validateBinary isPrime t m (2 ^ m + r.toNat) T.a.val T.b.val T.G.1.val T.G.2.val T.n T.h

/-- 4.1.2: the key of the signer is valid. -/
def PermittedPublicKey {K : Fq} (T : Domain K) (QU : Point K) : Prop := validatePublicKey T QU.val

/-- 4.1.3: the criterion that `x_R` is uniquely recoverable from `r`. -/
def uniquelyRecoverable {K : Fq} (T : Domain K) (r : Nat) : Bool :=
  (between 0 T.h).countP (fun j => (K.ofNat? (r + j.val * T.n)).any fun x =>
    (recoverY T.toCurve x 0).any fun y => T.mul T.n (some (x, y)) = none) = 1

/-- 4.1.7: `M` contains `I` and a signature, which `extract` finds, that is valid on `M` under `Q`. -/
def SelfSigned {K : Fq} (T : Domain K) (Hash : Hash) (extract : Bytes → Option (Nat × Nat)) (I : Bytes) (Q : Point K)
    (M : Bytes) : Prop :=
  I <:+: M ∧ ∃ S ∈ extract M, verify T Hash Q M S.1 S.2

/-- 5.1.1, 8, for the validly formatted values of `SharedInfo₂`. -/
def SuffixFree (values : List Bytes) : Prop := ∀ x ∈ values, ∀ y ∈ values, x ≠ y → ¬x <:+ y

/-- 5.1.2, 2, and 6.1.2, 4 and 5: the key of the other entity, for the Diffie-Hellman primitive that is used. -/
def RecommendedPublicKey {K : Fq} (T : Domain K) (cofactor : Bool) (QV : Point K) : Prop :=
  if cofactor then partiallyValidatePublicKey T QV.val else validatePublicKey T QV.val

/-- 5.2: `Q₂,V`, with its default. -/
def secondKey {K : Fq} (Q₁V : Point K) : (indicated : Option (Point K)) → Point K
  | some Q₂V => Q₂V
  | none => Q₁V

/-- 5.2: the tags `T` and `T_i`. -/
def messageTag (S : MAC) (C : Vector Byte S.mackeylen) (M : Bytes) : Option (Vector Byte S.maclen) := S.tag C M
def recipientTag (S : MAC) (C Kᵢ : Vector Byte S.mackeylen) (M : Bytes) : Option (Vector Byte S.maclen) := do
  S.tag Kᵢ (← messageTag S C M)

/-- 6.2.2, 3, 4, 6 and 7: the two keys of the other entity. -/
def RecommendedPublicKeys {K : Fq} (T : Domain K) (Q₁V Q₂V : Point K) : Prop :=
  validatePublicKey T Q₁V.val ∧ partiallyValidatePublicKey T Q₂V.val

/-- 6.2.3: `SharedInfo` is included. -/
def RecommendedSharedInfo (SharedInfo : Bytes) : Prop := SharedInfo ≠ []

/-- Table 3: the security level, the sizes of keys for a symmetric scheme, ECC and DSA or RSA, and the year. -/
def table3 : List (Nat × Nat × Nat × Nat × Nat) := [
  (80, 80, 160, 1024, 2010),
  (112, 112, 224, 2048, 2030),
  (128, 128, 256, 3072, 2040),
  (192, 192, 384, 7680, 2080),
  (256, 256, 512, 15360, 2120)]

/-- B.2.11: the level to which a curve with `s` bits of security is assigned. -/
def assignedLevel (s : Nat) : Option Nat := [256, 192, 128, 112, 80].find? (· ≤ s)

/-- B.4.1: the backwards compatibility mode is not used. -/
def ECIES.RecommendedMode {K : Fq} (S : ECIES K) : Prop := ¬(S.ENC.isXOR ∧ S.backwards)

namespace ASN1
open X690
open Rfc8017 (AlgorithmIdentifier)

/-- C.2: the parameters that each choice denotes, given the named ones and those of the certification authority. -/
def ECDomainParameters.domain (curves : OID → Option (Σ K, Domain K)) (CA : Σ K, Domain K) :
    ECDomainParameters → Option (Σ K, Domain K)
  | specified D => D.domain
  | named id => curves id
  | implicitCA => CA

/-- C.2: the choice `named`, for the set `IOSet` of named curves. -/
def ECDomainParameters.PermittedName (IOSet : List OID) : ECDomainParameters → Prop
  | named id => id ∈ IOSet
  | _ => True

/-- C.2: the meaning of `version`, with the function that `hash` identifies. -/
def SpecifiedECDomain.PermittedVersion (D : SpecifiedECDomain) (Hash : Hash) : Prop :=
  D.version = 1 ∨ ∃ T ∈ D.domain, ∃ seed ∈ D.curve.seed,
    let S : Bytes := bitsToOctets (whole seed)
    (D.version = 2 → CurveFromSeed S Hash T.2.toCurve ∧ PointFromSeed S Hash T.2) ∧
    (D.version = 3 → ¬CurveFromSeed S Hash T.2.toCurve ∧ PointFromSeed S Hash T.2)

/-- C.2: the cofactor is included. -/
def SpecifiedECDomain.RecommendedCofactor (D : SpecifiedECDomain) : Prop := D.cofactor.isSome

/-- C.3: whether the value is of the type. -/
def Parms.holds (v : Value) : Parms → Bool
  | absent => false
  | NULL => v = .null
  | HashAlgorithm | KeyDerivationFunction => (ofValue (α := AlgorithmIdentifier) v).isSome
  | ECDomainParameters => (ofValue (α := ASN1.ECDomainParameters) v).isSome
  | ECPKRestrictions => (ofValue (α := ASN1.ECPKRestrictions) v).isSome
  | ECPKSupplements => (ofValue (α := ASN1.ECPKSupplements) v).isSome
  | ECIESParameters => (ofValue (α := ASN1.ECIESParameters) v).isSome
  | ECWKTParameters => (ofValue (α := ASN1.ECWKTParameters) v).isSome

/-- C.3, and C.2 and C.5: the constraint of `AlgorithmIdentifier {{IOSet}}`. -/
def PermittedIdentifier (IOSet : List ALGORITHM) (a : AlgorithmIdentifier) : Prop :=
  ∃ P ∈ IOSet.lookup a.algorithm, ∀ v ∈ a.parameters, P.holds v

/-- C.3, and C.2 and C.5: the set that constrains each component. -/
def SpecifiedECDomain.PermittedIdentifiers (D : SpecifiedECDomain) : Prop :=
  ∀ a ∈ D.hash, PermittedIdentifier HashFunctions a
def SubjectPublicKeyInfo.PermittedIdentifiers (I : SubjectPublicKeyInfo) : Prop :=
  PermittedIdentifier ECPKAlgorithms I.algorithm
def ECPKRestrictions.PermittedIdentifiers (R : ECPKRestrictions) : Prop :=
  ∀ a ∈ R.eccAlgorithms, PermittedIdentifier ECCAlgorithmSet a
def ECIESParameters.PermittedIdentifiers (P : ECIESParameters) : Prop :=
  (∀ a ∈ P.kdf, PermittedIdentifier KDFSet a) ∧ (∀ a ∈ P.sym, PermittedIdentifier SYMENCSet a) ∧
    ∀ a ∈ P.mac, PermittedIdentifier MACSet a
def ECWKTParameters.PermittedIdentifiers (P : ECWKTParameters) : Prop :=
  (∀ a ∈ P.kdf, PermittedIdentifier KDFSet a) ∧ ∀ a ∈ P.wrap, PermittedIdentifier KeyWrapSet a

/-- C.3, and C.2 and C.5: parameters of the type NULL are omitted, and those of another type are present. -/
def RecommendedParameters (a : AlgorithmIdentifier) : Parms → Prop
  | .absent => True
  | .NULL => a.parameters = none
  | _ => a.parameters.isSome

/-- C.3: `eccAlgorithms` identifies one or more algorithms. -/
def ECPKRestrictions.PermittedAlgorithms (R : ECPKRestrictions) : Prop := R.eccAlgorithms ≠ []

/-- C.3: the key is used with the algorithm `a`. -/
def ECPKRestrictions.PermittedUse (R : ECPKRestrictions) (a : AlgorithmIdentifier) : Prop := a ∈ R.eccAlgorithms

/-- C.3: the point that a value represents. -/
def subjectPublicKey.point {K : Fq} (E : Standards.Curve K) (B : Bits) : Option (Point K) :=
  if B.length % 8 = 0 then octetsToPoint E (bitsToOctets (whole B)) else none

/-- C.3: the specified points are the multiples of the public key `Q`. -/
def ECCSupplements.PermittedMultiples {K : Fq} (E : Standards.Curve K) (Q : Point K) : ECCSupplements → Prop
  | namedMultiples .. => True
  | specifiedMultiples multiples => ∀ x ∈ multiples,
    octetsToPoint E x.2 = some (E.mul x.1.natAbs (if x.1 < 0 then Standards.Curve.neg Q else Q))

/-- C.4: the length of `privateKey`, for the order `n`. -/
def ECPrivateKey.PermittedLength (k : ECPrivateKey) (n : Nat) : Prop := k.privateKey.length = ceilDiv (clog2 n) 8

/-- C.4: `parameters` is NULL or omitted only if the parameters are known by other means. -/
def ECPrivateKey.PermittedParameters (k : ECPrivateKey) (known : Bool) : Prop :=
  match k.parameters with
  | none | some .implicitCA => known
  | _ => True

/-- C.4: `publicKey` is associated with `privateKey`. -/
def ECPrivateKey.PermittedPublicKey {K : Fq} (k : ECPrivateKey) (T : Domain K) : Prop :=
  ∀ B ∈ k.publicKey, subjectPublicKey.point T.toCurve B = some (T.mul (octetsToInteger k.privateKey) T.G)

/-- C.4: the component `privateKeyAlgorithm` of a `PrivateKeyInfo`. -/
def PermittedPrivateKeyAlgorithm (a : AlgorithmIdentifier) : Prop := a.algorithm = id_ecPublicKey

/-- C.5: the algorithm of a signature that is generated with SHA-1. -/
def PermittedWithSHA1 (a : AlgorithmIdentifier) : Prop :=
  a.algorithm = ecdsa_with_SHA1 ∧ PermittedIdentifier ECDSAAlgorithmSet a

/-- C.5: the pair `(r, s)` that a value represents. -/
def ECDSA_Signature.pair {K : Fq} (T : Domain K) : ECDSA_Signature → Option (Int × Int)
  | two_ints_plus S => (S.r, S.s)
  | point_int R s => do
    let (xR, _) ← (octetsToPoint T.toCurve R).join
    return (elementToInteger xR % T.n, s)

end ASN1

end Standards.Sec1
