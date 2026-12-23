import Standards.Field.Lemmas
import Standards.Sp800186

/-! # SP 800-186: requirements that no algorithm states -/
namespace Standards.Sp800186
variable {p : Nat} [NeZero p] {K : Fq}

/-- 2.1.1, and 2.2.1 for a binary field: the conditions on the coefficients. -/
def PermittedWeierstrass : {K : Fq} → Curve K → Prop
  | Fq.prime _, E => 4 * E.weierstrass.a ^ 3 + 27 * E.weierstrass.b ^ 2 ≠ 0
  | Fq.binary .., E => E.b ≠ 0

/-- 2.1.2. -/
def PermittedMontgomery (M : Montgomery (GF p)) : Prop := M.A ≠ 2 ∧ M.A ≠ -2 ∧ M.B ≠ 0

/-- 2.1.3. -/
def PermittedEdwards (E : Edwards (GF p)) : Prop := legendre E.a = 1 ∧ legendre E.d = -1

/-- 3: domain parameters of any Type. -/
inductive Parameters
  | weierstrass {K : Fq} (D : Domain K)
  | montgomery {p : Nat} (D : MontgomeryDomain p)
  | edwards {p : Nat} (D : EdwardsDomain p)

/-- 3.1.1. -/
def PermittedCofactor (h n : Nat) : Prop := ¬n ∣ h

/-- 3.1.2: the curves that are for legacy use only, by 3.2.1.1, 3.3.1.1 and 3.3.2.1. -/
def legacyUse : List Parameters := [.weierstrass P192, .weierstrass K163, .weierstrass B163]

/-- Table 1: each security strength with its curves, given by the order of the base point. -/
def Table1 : List (Nat × List Nat) := [
  (112, [P224.n, K233.n, B233.n]),
  (128, [P256.n, W25519.n, Curve25519.n, Edwards25519.n, K283.n, B283.n]),
  (192, [P384.n, K409.n, B409.n]),
  (224, [W448.n, Curve448.n, Edwards448.n, E448.n]),
  (256, [P521.n, K571.n, B571.n])]

/-- Table 2: the entries of the second column. -/
inductive Usage | deprecated | ecdsaAndKeyEstablishment | eddsa | alternativeRepresentation

def Table2 : List (List Parameters × Usage) := [
  ([.weierstrass K233, .weierstrass B233, .weierstrass K283, .weierstrass B283,
    .weierstrass K409, .weierstrass B409, .weierstrass K571, .weierstrass B571], .deprecated),
  ([.weierstrass P224, .weierstrass P256, .weierstrass P384, .weierstrass P521], .ecdsaAndKeyEstablishment),
  ([.edwards Edwards25519, .edwards Edwards448], .eddsa),
  ([.montgomery Curve25519, .weierstrass W25519, .montgomery Curve448, .edwards E448, .weierstrass W448],
    .alternativeRepresentation)]

/-- 3.2.1: a pseudorandom curve with the value `c`, and a special curve. -/
def PseudorandomPrime (D : Domain (.prime p)) (c : Nat) : Prop :=
  D.h = 1 ∧ D.weierstrass.a = -3 ∧ D.weierstrass.b ^ 2 * .ofNat p c = -27
def SpecialPrime (D : Domain (.prime p)) : Prop := D.h > 1

/-- 3.3: the field of a curve for a new implementation. -/
def RecommendedField : Fq → Prop
  | Fq.prime _ => True
  | Fq.binary .. => False

/-- 3.3: a pseudorandom curve and a Koblitz curve, with their cofactors. -/
def PseudorandomBinary {m r odd} (D : Domain (.binary m r odd)) : Prop :=
  D.binaryWeierstrass.a = 1 ∧ D.binaryWeierstrass.b ≠ 0 ∧ D.h = 2
def KoblitzBinary {m r odd} (D : Domain (.binary m r odd)) : Prop :=
  D.binaryWeierstrass.b = 1 ∧ (D.binaryWeierstrass.a = 1 ∧ D.h = 2 ∨ D.binaryWeierstrass.a = 0 ∧ D.h = 4)

/-- B.1: the assumptions on the parameters of the two curves. -/
def PermittedMapping (M : Montgomery (GF p)) (E : Edwards (GF p)) : Prop := E.a ≠ 0 ∧ E.d ≠ 0 ∧ PermittedMontgomery M

/-- C.1, criterion 3, for each form of curve. -/
def PermittedBasePoint (isPrime : Nat → Bool) (D : Domain K) : Prop :=
  isPrime D.n ∧ fullValidation D (Point.val (some D.G))

def MontgomeryDomain.PermittedBasePoint (isPrime : Nat → Bool) (D : MontgomeryDomain p) : Prop :=
  isPrime D.n ∧ fullValidationMontgomery D (some (D.G.1.val, D.G.2.val))

def EdwardsDomain.PermittedBasePoint (isPrime : Nat → Bool) (D : EdwardsDomain p) : Prop :=
  isPrime D.n ∧ fullValidationEdwards D (D.G.1.val, D.G.2.val)

/-- C.1, criterion 6. -/
def Disc (q : Nat) (t : Int) : Int := t ^ 2 - 4 * q

/-- C.3.1: the simplest choice in step 9. -/
def simplestChoice (c : GF p) : Option {E : Curve (.prime p) // c * E.b ^ 2 = E.a ^ 3} :=
  some ⟨{ a := c, b := c }, GF.ext (by simp [GF.val_mul, GF.val_pow, Nat.pow_succ, Nat.mul_comm])⟩

/-- E.3: the example for step 5a. The result is `m` if no smaller `i` is found. -/
def sqrt.example (t : GF p) (m : Nat) : Nat := Id.run do
  let mut e := 2
  for i in between 1 (m - 1) do
    if t ^ e = 1 then return i
    e := 2 * e
  return m

/-- G.2: `τ` in the normal basis representation. -/
def NormalBasis.τ {m : Nat} [NeZero m] : Option (Vector Bool m × Vector Bool m) → Option (Vector Bool m × Vector Bool m)
  | none => none
  | some (x, y) => some (square x, square y)

/-- H.1: the security strength of a Brainpool curve, and the numbers in the names of the curves that the text lists. -/
def PermittedBrainpool (strength : Nat) : Prop := strength ≥ 112
def brainpool : List Nat := [224, 256, 320, 384, 512]

/-- H.2. -/
def secp256k1.strength : Nat := 128

end Standards.Sp800186
