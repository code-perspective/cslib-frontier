import Standards.Field

/-!
# Elliptic curves in three forms

The equations and group laws of SP 800-186, 2.1 and A.1, and of RFC 8032, 3 and 5.1.4, over any type `F`
with the operations of a field. `Theorems.Curve` shows that each law is the group law of Mathlib. On a
Weierstrass or Montgomery curve `none` is the point at infinity. The operations apply to any pair of
coordinates, and the theorems assume `OnCurve`.
-/
namespace Standards
variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]

structure Weierstrass (F : Type) where
  (a b : F)

namespace Weierstrass
variable (W : Weierstrass F)

def OnCurve : Option (F × F) → Prop
  | none => True
  | some (x, y) => y ^ 2 = x ^ 3 + W.a * x + W.b

def neg : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => some (x, -y)

def add : Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ ∧ y₁ = -y₂ then none else
      let l := if x₁ = x₂ then (3 * x₁ ^ 2 + W.a) / (2 * y₁) else (y₂ - y₁) / (x₂ - x₁)
      let x := l ^ 2 - x₁ - x₂
      some (x, l * (x₁ - x) - y₁)

def mul (k : Nat) (P : Option (F × F)) : Option (F × F) := iterate W.add none P k

end Weierstrass

structure Montgomery (F : Type) where
  (A B : F)

namespace Montgomery
variable (M : Montgomery F)

def OnCurve : Option (F × F) → Prop
  | none => True
  | some (u, v) => M.B * v ^ 2 = u ^ 3 + M.A * u ^ 2 + u

def neg : Option (F × F) → Option (F × F)
  | none => none
  | some (u, v) => some (u, -v)

def add : Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (u₁, v₁), some (u₂, v₂) =>
    if u₁ = u₂ ∧ v₁ = -v₂ then none else
      let l := if u₁ = u₂ then (3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) / (2 * M.B * v₁) else (v₂ - v₁) / (u₂ - u₁)
      let u := M.B * l ^ 2 - M.A - u₁ - u₂
      some (u, l * (u₁ - u) - v₁)

def mul (k : Nat) (P : Option (F × F)) : Option (F × F) := iterate M.add none P k

end Montgomery

/-- A twisted Edwards curve. -/
structure Edwards (F : Type) where
  (a d : F)

/-- Extended homogeneous coordinates of the point `(x / z, y / z)`, with `t / z` the product of the two. -/
structure Extended (F : Type) where
  (x y z t : F)
  deriving DecidableEq

namespace Edwards
variable (E : Edwards F)

def OnCurve : F × F → Prop
  | (x, y) => E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

def neg : F × F → F × F
  | (x, y) => (-x, y)

def add : F × F → F × F → F × F
  | (x₁, y₁), (x₂, y₂) =>
    ((x₁ * y₂ + x₂ * y₁) / (1 + E.d * x₁ * x₂ * y₁ * y₂),
     (y₁ * y₂ - E.a * x₁ * x₂) / (1 - E.d * x₁ * x₂ * y₁ * y₂))

def mul (k : Nat) (P : F × F) : F × F := iterate E.add (0, 1) P k

/-- `add` with the denominators cleared: the sum is `(e / g, h / f)`. -/
def addExtended (P Q : Extended F) : Extended F :=
  let e := P.x * Q.y + Q.x * P.y
  let f := P.z * Q.z - E.d * P.t * Q.t
  let g := P.z * Q.z + E.d * P.t * Q.t
  let h := P.y * Q.y - E.a * P.x * Q.x
  ⟨e * f, g * h, f * g, e * h⟩

end Edwards

namespace Extended

def ofAffine : F × F → Extended F
  | (x, y) => ⟨x, y, 1, x * y⟩

def toAffine (P : Extended F) : F × F := (P.x / P.z, P.y / P.z)

def neg (P : Extended F) : Extended F := ⟨-P.x, P.y, P.z, -P.t⟩

end Extended

def Edwards.mulExtended (E : Edwards F) (k : Nat) (P : Extended F) : Extended F :=
  iterate E.addExtended (.ofAffine (0, 1)) P k

end Standards
