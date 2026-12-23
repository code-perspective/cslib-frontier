import Standards.BinaryField
import Standards.Curve

/-!
# Weierstrass curves over both kinds of field

SEC 1, SP 800-186, SP 800-56A and FIPS 186-5 state their algorithms once, for a field with `q = p` or `q = 2^m`
elements and a curve whose equation depends on the kind of field. `Fq` names the field, `Curve` the curve and
`Domain` the domain parameters. As in `Standards.Curve`, `none` is the point at infinity, the operations apply to any
pair of coordinates, and `Theorems.Domain` shows that the law is the group law of Mathlib.
-/
namespace Standards

/-- The curve `y² + x y = x³ + a x² + b` over a field of characteristic 2 (SP 800-186, 2.2.1 and A.2.1). -/
structure BinaryWeierstrass (F : Type) where
  (a b : F)

namespace BinaryWeierstrass
variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Pow F Nat] [DecidableEq F] (B : BinaryWeierstrass F)

def OnCurve : Option (F × F) → Prop
  | none => True
  | some (x, y) => y ^ 2 + x * y = x ^ 3 + B.a * x ^ 2 + B.b

def neg : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => some (x, x + y)

def add : Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ ∧ y₂ = x₁ + y₁ then none else
      let l := if x₁ = x₂ then x₁ + y₁ / x₁ else (y₂ + y₁) / (x₂ + x₁)
      let x := l ^ 2 + l + B.a - x₁ - x₂
      some (x, l * (x₁ + x) - x - y₁)

def mul (k : Nat) (P : Option (F × F)) : Option (F × F) := iterate B.add none P k

end BinaryWeierstrass

/-- A prime field, or a binary field with the reduction polynomial `z^m + r(z)`. The documents use odd `m` only. -/
inductive Fq
  | prime (p : Nat) [NeZero p]
  | binary (m : Nat) (r : BitVec m) (odd : m % 2 = 1 := by decide)

namespace Fq

def q : Fq → Nat
  | prime p => p
  | binary m .. => 2 ^ m

/-- The elements. A field stands for this type where a type is expected. -/
@[reducible] def Elem : Fq → Type
  | prime p => GF p
  | binary m r _ => GF2 m r

instance : CoeSort Fq Type := ⟨Elem⟩

variable {K : Fq}

instance : DecidableEq K := match K with | prime _ | binary .. => inferInstance
instance : OfNat K 0 := match K with | prime _ | binary .. => inferInstance

/-- The number in `[0, q - 1]` that represents the element. -/
def val : {K : Fq} → K → Nat
  | prime _, a => a.val
  | binary .., a => a.val

/-- The element that `n` represents, if `n < q`. -/
def ofNat? : (K : Fq) → Nat → Option K
  | prime p, n => GF.ofNat? p n
  | binary _ r _, n => GF2.ofNat? r n

def elements : (K : Fq) → List K
  | prime p => GF.elements p
  | binary _ r _ => GF2.elements r

instance : NeZero K.q := match K with
  | prime p => inferInstanceAs (NeZero p)
  | binary m .. => ⟨Nat.ne_of_gt (Nat.two_pow_pos m)⟩

theorem val_lt : {K : Fq} → (a : K) → val a < K.q
  | prime _, a => Fin.isLt a
  | binary .., a => BitVec.isLt a

end Fq

abbrev Point (K : Fq) := Option (K × K)

/-- The coordinates as numbers, which is the form in which a point is validated. -/
def Point.val {K : Fq} (P : Point K) : Option (Nat × Nat) := P.map fun (x, y) => (Fq.val x, Fq.val y)

structure Curve (K : Fq) where
  (a b : K)

namespace Curve
variable {K : Fq}

abbrev weierstrass {p : Nat} [NeZero p] (E : Curve (.prime p)) : Weierstrass (GF p) := ⟨E.a, E.b⟩
abbrev binaryWeierstrass {m r odd} (E : Curve (.binary m r odd)) : BinaryWeierstrass (GF2 m r) := ⟨E.a, E.b⟩

def OnCurve : {K : Fq} → Curve K → Point K → Prop
  | Fq.prime _, E => E.weierstrass.OnCurve
  | Fq.binary .., E => E.binaryWeierstrass.OnCurve

instance (E : Curve K) (P : Point K) : Decidable (E.OnCurve P) :=
  match K, P with
  | Fq.prime _, none | Fq.binary .., none => isTrue trivial
  | Fq.prime _, some _ | Fq.binary .., some _ => inferInstanceAs (Decidable (_ = _))

def neg : {K : Fq} → Point K → Point K
  | Fq.prime _ => Weierstrass.neg
  | Fq.binary .. => BinaryWeierstrass.neg

def add : {K : Fq} → Curve K → Point K → Point K → Point K
  | Fq.prime _, E => E.weierstrass.add
  | Fq.binary .., E => E.binaryWeierstrass.add

def sub (E : Curve K) (P Q : Point K) : Point K := E.add P (neg Q)

def mul (E : Curve K) (k : Nat) (P : Point K) : Point K := iterate E.add none P k

/-- The number of points, by counting them. It runs for small fields only. -/
def card (E : Curve K) : Nat :=
  1 + (K.elements.map fun x => K.elements.countP fun y => E.OnCurve (some (x, y))).sum

end Curve

/-- A curve, a base point `G`, its order `n` and the cofactor `h`. -/
structure Domain (K : Fq) extends Curve K where
  G : K × K
  (n h : Nat)
  [nonzero : NeZero n]

attribute [instance] Domain.nonzero

end Standards
