import Standards.Rfc6979
import Standards.X690

/-!
# RFC 6979: requirements that no algorithm states

Amounts of entropy lie in `R`.
-/
namespace Standards.Rfc6979

variable {R : Type} [NatCast R] [LE R]

/-- 2.1: the conditions on the key parameters of DSA. The text names no test of primality, so it is an argument. -/
def DSA.PermittedParameters {p q : Nat} [NeZero p] (isPrime : Nat → Bool) (D : DSA p q) : Prop :=
  (isPrime p ∧ qlen p ≥ 1024) ∧ (isPrime q ∧ qlen q ≥ 160 ∧ q ∣ p - 1) ∧ D.g ≠ 1 ∧ D.g ^ q = 1

/-- 2.1: the conditions on the key parameters of ECDSA, for a curve with `order` points. -/
def ECDSA.PermittedParameters {F : Type} {q : Nat} (isPrime : Nat → Bool) (E : ECDSA F q) (order : Nat) : Prop :=
  (isPrime q ∧ qlen q ≥ 160 ∧ q ∣ order) ∧ E.mul q = none

/-- 2.4, and A.1.3: the common encoding of a signature. -/
def encode {q : Nat} : GF q × GF q → Option Bytes
  | (r, s) => (X690.Value.sequence [.integer r.val, .integer s.val]).encode

/-- 3.5, and 1: the signature from a hash value `h1` that is computed elsewhere. -/
def signHash {q : Nat} [NeZero q] (H : Hash) (R : Range q → GF q) (x : Range q) (h1 : Bits)
    (h : H.B + H.L + 1 + 2 * rolen q < H.max := by bound) : IfEnds (GF q × GF q) :=
  (kOfHash H (suitable R x h1) x h1).map (pair R x h1)

theorem signDeterministic_eq_signHash {q : Nat} [NeZero q] (H : Hash) (R : Range q → GF q) (x : Range q) (m : Bytes) (h) :
    signDeterministic H R x m h = signHash H R x (bitsOfBytesMsb (H m h.1)) h.2 := rfl

/-- 3.5: the security level `n` for the modulus `q`. -/
def PermittedLevel (q n : Nat) : Prop := qlen q ≥ 2 * n

/-- 3.5: the entropy of the seed and of `x`, and in 3.6 the preferred entropy of secret data. -/
def RecommendedEntropy (n : Nat) (entropy : R) : Prop := entropy ≥ (n + 64 : Nat)

/-- 3.6: the values of the additional data `k'`. -/
def NonRepeating (values : List Bytes) : Prop := values.Nodup

/-- 3.6: the entropy of secret data. -/
def PermittedEntropy (n : Nat) (entropy : R) : Prop := entropy ≥ n

end Standards.Rfc6979
