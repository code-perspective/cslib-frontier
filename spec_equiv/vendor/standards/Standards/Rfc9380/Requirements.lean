import Standards.Rfc9380

/-! # RFC 9380: requirements that no algorithm states -/
namespace Standards.Rfc9380
open Rfc8017 (I2OSP)

/-- 2.1, 4.1, 5.2: the characteristic and the extension degree of `F`. -/
def PermittedField (p m : Nat) : Prop := IsPrime p ∧ 3 < p ∧ 1 ≤ m

/-- Table 1: the number of points of `E`, the order of `G` and the cofactor. -/
def PermittedGroup (n r h : Nat) : Prop := n = h * r ∧ IsPrime r ∧ h ≥ 1

/-- 5.3.4: an input of `H` inside a further variant, and the encoding of `DST`. -/
def PermittedInput (encoded_DST input : Bytes) : Prop := encoded_DST <+: input ∨ encoded_DST <:+ input

def RecommendedInput (encoded_DST input : Bytes) : Prop := encoded_DST <:+ input

/-- 5.3.4: the values of `EXP_TAG` of the further variants. -/
def PermittedEXP_TAGs (further : List Bytes) : Prop :=
  (Variant.expand_message_xmd.EXP_TAG :: Variant.expand_message_xof.EXP_TAG :: further).Nodup

/-- 6.1: the form of the target curve. -/
inductive Form (F : Type)
  | montgomery | edwards | weierstrass (A B : F)

/-- 6.1: `simplicity` is true if the goal is simplicity of implementation, and false if it is best performance. -/
def Form.recommendedMethod {F : Type} [OfNat F 0] [DecidableEq F] (simplicity : Bool) : Form F → Method
  | montgomery | edwards => .elligator2
  | weierstrass A B => if A ≠ 0 ∧ B ≠ 0 then .simple_swu else if simplicity then .svdw else .simple_swu

/-- 6.6.3: the coefficients of `E` and `E'`. -/
def PermittedCurves {F : Type} [OfNat F 0] (A B A' B' : F) : Prop :=
  (A = 0 ∨ B = 0) ∧ ¬(A = 0 ∧ B = 0) ∧ A' ≠ 0 ∧ B' ≠ 0

section
variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 9] [OfNat F 27]

/-- 6.8.1: the Montgomery curve and the rational map for `E`, given the `standard` ones if there are any. -/
def recommendedMap (E : Edwards F) : (standard : Option (Montgomery F × (F × F → F × F))) →
    Montgomery F × (F × F → F × F)
  | some standard => standard                      -- 1.
  | none => (montgomeryOf E, montgomeryToEdwards)  -- 2.

/-- 6.8.1: the sign of a map from the twisted Edwards curve to the Montgomery curve, where no standard gives it. -/
def PermittedSign (map : F × F → F × F) (edwardsBase montgomeryBase : F × F) : Prop :=
  map edwardsBase = montgomeryBase

end

/-- 7, 8.9: `fast` is the scalar that is equivalent to the fast method, if the curve admits one (7) or one is
to be used (8.9). -/
def PermittedScalar (h : Nat) : (fast : Option Nat) → (h_eff : Nat) → Prop
  | none, h_eff => h_eff = h
  | some equivalent, h_eff => h_eff = equivalent

/-- 8, 10.1: `uniform` says whether the application needs uniformly random points, and is `none` if that is not
clear. -/
def PermittedEncoding (uniform : Option Bool) (type : EncodingType) : Prop :=
  uniform = some true → type = .hash_to_curve

def RecommendedEncoding (uniform : Option Bool) (type : EncodingType) : Prop :=
  uniform = none → type = .hash_to_curve

/-- 10.7: the numbers of the methods that separate `H`, or `HMAC-H` if `hmac` is true, from a variant. -/
def Variant.methods : Variant → (hmac : Bool) → List Nat
  | expand_message_xmd, false => [1, 2, 3]
  | expand_message_xof, false => [1, 2]
  | expand_message_xmd, true => [4]
  | expand_message_xof, true => []

/-- 10.7: the encodings of `DST_ext` that method 1, and methods 2 and 3, give as examples. -/
def suffixFree (DST_ext : Bytes) : Option Bytes := do return DST_ext ++ (← I2OSP DST_ext.length 1)
def prefixFree (DST_ext : Bytes) : Option Bytes := do return (← I2OSP DST_ext.length 1).toList ++ DST_ext

section
variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 9] [OfNat F 27]
  (map_to_curve : Weierstrass F → F → F × F)

/-- D, 6.6.1: a mapping to Weierstrass curves as a mapping to a Montgomery or a twisted Edwards curve. -/
def mapToMontgomery (M : Montgomery F) (u : F) : F × F :=
  weierstrassToMontgomery M (map_to_curve (weierstrassOf M) u)

def mapToEdwards (E : Edwards F) (u : F) : F × F :=
  montgomeryToEdwards (mapToMontgomery map_to_curve (montgomeryOf E) u)

end

end Standards.Rfc9380
