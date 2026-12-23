import Standards.Fips186

/-! # FIPS 186-5: requirements that no algorithm states -/
namespace Standards.Fips186
open Rfc8017 (Positive)

/-- 5.1, and 6.4: the bound on the security strength of the signature process, from those of the key and of the hash
function, and the strength that the process requires. -/
def greatestStrength (key hash : Nat) : Nat := min key hash
def PermittedStrengths (key hash required : Nat) : Prop := hash ≥ required ∧ key ≥ required

/-- 5.1: the security strengths of the modulus and of the hash function. -/
def RecommendedHash (modulus hash : Nat) : Prop := hash ≥ modulus

/-- 5.1: the length of the modulus of a CA, and those of its subscribers. -/
def RecommendedCALength (nlen : Nat) (subscribers : List Nat) : Prop := ∀ length ∈ subscribers, nlen ≥ length

/-- 5.4 (d): a private key in the second form of RFC 8017 has two prime factors. -/
def PermittedPrivateKey : Rfc8017.PrivateKey → Prop
  | .first .. => True
  | .second K => K.u = 2

/-- 5.4 (e), and 5.1: the length of `n` and the range of `e` in a public key. -/
def PermittedPublicKey (P : Rfc8017.PublicKey) : Prop := validLength (len P.n) ∧ validExponent P.e

/-- 5.4 (g): the leftmost nonzero byte of `DB`. -/
def RecommendedSeparator (DB : Bytes) : Prop := DB.find? (· ≠ 0x00) = some 0x01

/-- 5.4.1: the mask generation functions, where MGF1 uses `H`. -/
def maskFunctions (H : HashFunction) : List Rfc8017.MGF := [Rfc8017.MGF1 H.bytes, MGF_SHAKE128, MGF_SHAKE256]

/-- 6.1, and the inputs of A.2.1 and A.2.2: `G` is a point of the prime order `n`, and `h` is the cofactor. -/
def ECDSA.PermittedBasePoint {K : Fq} (D : Domain K) : Prop :=
  D.OnCurve D.G ∧ IsPrime D.n ∧ D.mul D.n D.G = none ∧ D.card = D.h * D.n

/-- 6.1.1: the bit length of `n` is in one of the four ranges. -/
def ECDSA.PermittedLength (n : Nat) : Prop := (Table1 (len n)).isSome

/-- 6.1.1: the field. -/
def ECDSA.PermittedField : Fq → Prop
  | Fq.prime p => IsPrime p ∧ p % 2 = 1
  | Fq.binary .. => True

/-- 6.1.1, and 6.4: the security strengths of the length of `n` and of the hash function, where `agreed` is an
agreement on a stronger hash function. -/
def ECDSA.RecommendedHash (key hash : Nat) (agreed : Bool) : Prop := hash = key ∨ agreed ∧ hash > key

/-- 6.1.1, and input 3 of 6.4.1. -/
def ECDSA.PermittedHash (key hash : Nat) : Prop := hash ≥ key

/-- 6.1.1: the bit length of `n` for a CA, and those of its subscribers. -/
def ECDSA.RecommendedCALength (N : Nat) (subscribers : List Nat) : Prop :=
  ∀ length ∈ subscribers, ∀ theirs ∈ Table1 length, ∃ strength ∈ Table1 N, strength ≥ theirs

/-- 6.2, and A.2: a key pair. -/
def ECDSA.ValidPair {K : Fq} (D : Domain K) (d : Interval D.n) (Q : Point K) : Prop := Q = D.mul d D.G

/-- 6.4, and 5.4 (b): the approved XOFs. -/
def XOFs : List HashFunction := [SHAKE128, SHAKE256]

/-- 6.4.2: the verification key is valid. -/
def ECDSA.RecommendedKey {K : Fq} (D : Domain K) (Q : Point K) : Prop := Sp800186.fullValidation D Q.val

/-- 7.3, step 2: a square root of `u / v` by the Tonelli-Shanks algorithm. -/
def EdDSA.TonelliShanks.root (E : EdDSA) (u v : GF E.p) : Option (GF E.p) := Sp800186.sqrt (u / v)

/-- 7.6, and 7.8.1: a valid key pair. -/
def EdDSA.ValidPair (E : EdDSA) (d Q : Vector Byte E.octets) : Prop := Q = E.publicKey d

/-- 7.7, and 7.8.2: a valid verification key. -/
def EdDSA.ValidKey (E : EdDSA) (Q : Vector Byte E.octets) : Prop :=
  ∃ Q' ∈ E.decode Q, Sp800186.fullValidationEdwards E.D (Q'.1.val, Q'.2.val)

/-- A, and each step in A and B.9 that draws from a generator: its security strength. -/
def PermittedGenerator (supported security_strength : Nat) : Prop := supported ≥ security_strength

/-- A.1.1, B: the lengths of the auxiliary primes of a provable prime, and of a probable one. -/
def Auxiliary.PermittedProvable (nlen p₁ p₂ : Nat) : Prop :=
  nlen ≥ 2048 ∧ (TableA1 nlen).Provable (len p₁) (len p₂)
def Auxiliary.PermittedProbable (nlen p₁ p₂ : Nat) (c : Residue) : Prop :=
  nlen ≥ 2048 ∧ (TableA1 nlen c).Probable (len p₁) (len p₂)

/-- A.2.1, step 3: the output size `l` for a curve over `GF(p)`. -/
def PermittedOutputSize (p l : Nat) : Prop := ∀ row ∈ TableA2, row.1 = p → l ≥ row.2.1
def RecommendedOutputSize (p l : Nat) : Prop := ∀ row ∈ TableA2, row.1 = p → l ≥ row.2.2

/-- A.2.3: the second input, which bounds the generator of step 1. -/
def EdDSA.requested_security_strength : EdDSA → Nat
  | Ed25519 => 128
  | Ed448 => 224

/-- B.3: the entry of Table B.1 for `p` and `q` of `length` bits, or for their auxiliary primes, and the error
probability `2^-s`. -/
def minimumIterations (length s : Nat) (auxiliary : Bool) : Option Nat := do
  let (_, first, second) ← TableB1.find? (·.1.2 = length)
  let rounds ← [first, second].lookup s
  return if auxiliary then rounds.1 else rounds.2

def Testing.PermittedIterations (T : Testing) (length s : Nat) (auxiliary : Bool)
    (h : (minimumIterations length s auxiliary).isSome := by decide) : Prop :=
  T.iterations ≥ (minimumIterations length s auxiliary).get h

/-- Table B.1: the row for `p` and `q` of `length` bits holds for an auxiliary prime of `bitlen` bits. -/
def TableB1.Covers (length bitlen : Nat) : Prop := ∃ row ∈ TableB1, row.1.2 = length ∧ bitlen > row.1.1

/-- B.7: the integer has at most 10 digits. -/
def trialDivision.RecommendedInput (c : Nat) : Prop := c < 10 ^ 10

/-- B.8: the factor base for the limit `L`, and the difference `h` of a progression. -/
def sieve.PermittedBase (base : List Positive) (L : Nat) : Prop := base.Perm (primesUpTo L)
def sieveProgression.PermittedDifference (base : List Positive) (h : Nat) : Prop := ∀ p ∈ base, ¬p.val ∣ h

/-- B.8: the typical values of the limit. -/
def sieve.TypicalLimit (L : Nat) : Prop := 10 ^ 3 ≤ L ∧ L ≤ 10 ^ 5

/-- B.9: the conditions on `r₁` and `r₂`. -/
def probablePrimeFactor.PermittedInputs (r₁ r₂ nlen : Nat) (c : Residue) : Prop :=
  (IsPrime r₁ ∧ r₁ % 2 = 1) ∧ (IsPrime r₂ ∧ r₂ % 2 = 1) ∧
  len r₁ + len r₂ + ceilLog2 (nlen / 2) + (if c.isSome then 10 else 7) ≤ nlen / 2

/-- B.10: the two bounds on `N₁ + N₂`. -/
def Provable_Prime_Construction.PermittedLengths (L N₁ N₂ : Nat) : Prop := N₁ + N₂ + ceilDiv L 2 + 4 ≤ L
def Provable_Prime_Construction.RecommendedLengths (L N₁ N₂ : Nat) : Prop :=
  2 * (N₁ + N₂ + 7) + ceilLog2 (L ^ 2) ≤ L

/-- C.2, and B.3: the Lucas test, where `sufficient` says that `p_(k,t)` is considered conservative enough. -/
def Testing.RecommendedLucas (T : Testing) (sufficient auxiliary : Bool) : Prop := ¬sufficient ∧ ¬auxiliary → T.lucas

/-- C.2: the length of `p` and of `q`. -/
def RecommendedPrimeLength (length : Nat) : Prop := length ≥ 1024

/-- C.2: the target error probability `2^-s`. -/
def TypicalError (s security_strength : Nat) : Prop := s = security_strength ∨ s = 100

end Standards.Fips186
