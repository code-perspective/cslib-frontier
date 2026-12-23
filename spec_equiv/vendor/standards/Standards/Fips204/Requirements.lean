import Standards.Fips204
import Standards.X690

/-! # FIPS 204: requirements that no algorithm states -/
namespace Standards.Fips204

/-- 3.4: the values `y` that a signer has used, each with the message `M'` that it signed. -/
def PermittedCommitments [ParameterSet] (used : List (Vector R ℓ × Bits)) : Prop :=
  ∀ a ∈ used, ∀ b ∈ used, a.1 = b.1 → a.2 = b.2

/-- 3.4: the variants of signing. -/
inductive Variant
  | hedged | deterministic

/-- 3.4: the default variant. -/
def Variant.default : Variant := hedged

/-- 3.4: the value of `rnd` at step 5 of Algorithms 2 and 4. -/
def Variant.rnd (drawn : RBG 32) : Variant → RBG 32
  | hedged => drawn
  | deterministic => Fips204.deterministic

/-- 3.6.1: the recommended strength of the random bit generator for `ξ`, in bits. -/
def ML_DSA_44.recommendedStrength : Nat := 192

/-- 3.6.1: the strength that the generator for `ξ` supports, against the strength that is required. -/
def PermittedGenerator (supported strength : Nat) : Prop := supported ≥ strength

/-- 3.6.1, Table 1: the security category that is claimed. -/
def ML_DSA_44.category (supported : Nat) (_ : PermittedGenerator supported ML_DSA_44.strength := by bound) : Nat :=
  if supported < recommendedStrength then 1 else 2
def ML_DSA_65.category : Nat := 3
def ML_DSA_87.category : Nat := 5

/-- 4: the parameter sets of ML-DSA. -/
def PermittedParameterSet (P : ParameterSet) : Prop := P = ML_DSA_44 ∨ P = ML_DSA_65 ∨ P = ML_DSA_87

/-- 5.2, footnote 4, and 5.4: the context unless an application specifies another. -/
def defaultContext : Bytes := []

/-- 5.4: the versions of signing. -/
inductive Version
  | pure | preHash

/-- 5.4: the versions of the signatures for which a key pair is used. -/
def RecommendedVersions (used : List Version) : Prop := ∀ x ∈ used, ∀ y ∈ used, x = y

/-- 5.4, footnote 6: the length of the digest that is signed. -/
def PermittedDigest [ParameterSet] (digest : Bytes) : Prop := 2 * lam ≤ 8 * digest.length

/-- 5.4.1: the OID of a pre-hash function is in DER, with its tag and length. -/
def PermittedOID (OID : Bytes) : Prop := X690.Value.decode OID matches some (.oid _)

/-- A, footnote 13: the ranges of the three versions of mod. -/
def modRanges : List (Int × Int) := [(0, q - 1), (-ceilDiv q 2, q / 2), (-q + 1, q - 1)]

/-- A: `r` is a Montgomery form of `a`. -/
def MontgomeryForm (a r : Int) : Prop := r mod q = (a * 2 ^ 32) mod q

/-- A: the modular product of two Montgomery forms. -/
def MontgomeryMultiply (a b : Int) (h : -2 ^ 31 * q ≤ a * b ∧ a * b ≤ 2 ^ 31 * q := by bound) : Int :=
  MontgomeryReduce (a * b) h

/-- A: a result of Algorithm 49 as an integer in `(-q, q)`. -/
def normalize (r : Int) : Int := if r ≤ -q then r + q else r

/-- C: the algorithms whose loops have no fixed number of iterations. -/
inductive Loop
  | Sign_internal | RejBoundedPoly | RejNTTPoly | SampleInBall

/-- Table 3: the least limit on the iterations. -/
def Loop.iterations : Loop → Nat
  | Sign_internal => 814
  | RejBoundedPoly => 481
  | RejNTTPoly => 298
  | SampleInBall => 121

/-- Table 3: the least limit on the bytes drawn from the XOF. -/
def Loop.bytes : Loop → Option Nat
  | Sign_internal => none
  | RejBoundedPoly => some 481
  | RejNTTPoly => some 894
  | SampleInBall => some 221

/-- C: no limit is set on the iterations or on the bytes. -/
def RecommendedLimits (iterations bytes : Option Nat) : Prop := iterations = none ∧ bytes = none

/-- C: the limits that an implementation may set. -/
def PermittedIterations (A : Loop) (limit : Nat) : Prop := ¬limit < A.iterations
def PermittedBytes (A : Loop) (limit : Nat) : Prop := ∀ least ∈ A.bytes, ¬limit < least

end Standards.Fips204
