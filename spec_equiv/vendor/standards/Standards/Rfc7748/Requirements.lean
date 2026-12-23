import Standards.Rfc7748

/-! # RFC 7748: requirements that no algorithm states -/
namespace Standards.Rfc7748
variable {p : Nat} [NeZero p]

/-- 3. -/
def PermittedA (A : GF p) : Prop := A ≠ -2 ∧ A ≠ 2

/-- 3: `d` of an Edwards curve, and of a twisted Edwards curve. -/
def PermittedD (d : GF p) : Prop := d ≠ 0 ∧ d ≠ 1
def PermittedTwistedD (d : GF p) : Prop := d ≠ 0 ∧ d ≠ -1

/-- 4.1, 4.2: the prime for each security level. -/
def recommendedPrimes : List (Nat × Nat) := [(128, p25519), (224, p448)]

/-- 5: the non-canonical values. -/
def NonCanonical25519 (u : Nat) : Prop := 2 ^ 255 - 19 ≤ u ∧ u ≤ 2 ^ 255 - 1
def NonCanonical448 (u : Nat) : Prop := 2 ^ 448 - 2 ^ 224 - 1 ≤ u ∧ u ≤ 2 ^ 448 - 1

end Standards.Rfc7748
