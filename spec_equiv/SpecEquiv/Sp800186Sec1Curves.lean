/-
Equivalence proofs for NIST SP 800-186 (P-256, P-384, short-Weierstrass prime curves)
and SEC 1 v2.0 (Sections 2.2.1, 2.3.3-2.3.9, 3.2.1, 3.2.2.1, 3.2.3.1, 3.3.1-3.3.2) between
`CslibFrontier.Crypto.Primitives.Curves.{P256, P384, ShortWeierstrassRaw, ShortWeierstrassSEC1}`,
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.{P256Group, P384Group}`,
and the reference formalizations `Standards.Sp800186` and `Standards.Sec1`
(Copyright (c) 2026 Anthropic PBC, MIT OR CC0-1.0, commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Primitives.Curves.P384
import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassSEC1
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P256Group
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P384Group
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import SpecEquiv.Basic
import Standards.Field.Lemmas
import Standards.Sp800186
import Standards.Sp800186.Requirements
import Standards.Sec1
import Standards.Sec1.Requirements

namespace SpecEquiv.Sp800186Sec1Curves

open Cslib.Crypto
open Cslib.Crypto.ShortWeierstrassRaw
open Cslib.Crypto.ShortWeierstrassSEC1
open Cslib.Crypto.Protocols.KEM.HybridCombiner
open Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
open Cslib.Encoding
open Turing.MultiTapeTM
open SpecEquiv

/-! ## Section 1: Big-Endian Integer Codec Bridge (SEC 1 §2.3.7-2.3.8) -/

/-- `Cslib.Crypto.os2ip` agrees identically with `Standards.Sec1.octetsToInteger` (SEC 1 §2.3.8). -/
theorem os2ip_eq_octetsToInteger (bs : List Cslib.Crypto.Byte) :
    os2ip bs = Standards.Sec1.octetsToInteger (cslibBytesToStd bs) :=
  os2ip_eq_natOfBytesBE bs

/-- `Cslib.Crypto.natToFixedBytesBE` agrees with `Standards.Sec1.integerToOctets` (SEC 1 §2.3.7)
for every `x < 2 ^ (8 * len)`. -/
theorem natToFixedBytesBE_eq_integerToOctets {len x : ℕ} (hx : x < 2 ^ (8 * len)) :
    cslibBytesToStd (natToFixedBytesBE len x).toList =
      (Standards.Sec1.integerToOctets x len hx).toList := by
  rw [← toList_fixedBytesToStdVec, fixedBytesToStdVec_natToFixedBytesBE]
  congr 1
  simp only [Standards.Sec1.integerToOctets]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simpa using Nat.mod_eq_of_lt hx)

/-- `Cslib.Crypto.i2osp` agrees with `Standards.Sec1.integerToOctets` (SEC 1 §2.3.7) on the
in-range domain `x < 2 ^ (8 * len)`. -/
theorem i2osp_eq_integerToOctets {len x : ℕ} (hx : x < 2 ^ (8 * len)) :
    Option.map cslibBytesToStd (i2osp len x) =
      some (Standards.Sec1.integerToOctets x len hx).toList := by
  have hx256 : x < 256 ^ len := by
    simpa only [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul] using hx
  rw [i2osp_eq_natToFixedBytesBE hx256, Option.map_some, natToFixedBytesBE_eq_integerToOctets hx]

/-! ## Section 2: Prime Field Bridge (`ZMod p` ↔ `Standards.GF p`) -/

section FieldBridge

variable {p : ℕ} [Fact p.Prime]

private instance instNeZeroOfFactPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Canonical isomorphism from `ZMod p` to `Standards.GF p` (`Fin p`). -/
def zmodToGF (x : ZMod p) : Standards.GF p :=
  ⟨x.val, ZMod.val_lt x⟩

/-- Inverse isomorphism from `Standards.GF p` to `ZMod p`. -/
def gfToZMod (x : Standards.GF p) : ZMod p :=
  (x.val : ZMod p)

@[simp] theorem zmodToGF_val (x : ZMod p) : (zmodToGF x).val = x.val := rfl

@[simp] theorem gfToZMod_zmodToGF (x : ZMod p) : gfToZMod (zmodToGF x) = x :=
  ZMod.natCast_zmod_val x

@[simp] theorem zmodToGF_gfToZMod (x : Standards.GF p) : zmodToGF (gfToZMod x) = x :=
  Standards.GF.ext (ZMod.val_natCast_of_lt x.val_lt)

theorem zmodToGF_injective : Function.Injective (zmodToGF (p := p)) :=
  Function.LeftInverse.injective gfToZMod_zmodToGF

@[simp] theorem zmodToGF_zero : zmodToGF (0 : ZMod p) = 0 :=
  Standards.GF.ext (by
    change (0 : ZMod p).val = (Standards.GF.ofNat p 0).val
    rw [ZMod.val_zero, Standards.GF.val_ofNat, Nat.zero_mod])

@[simp] theorem zmodToGF_one : zmodToGF (1 : ZMod p) = 1 :=
  Standards.GF.ext (by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    change (1 : ZMod p).val = (Standards.GF.ofNat p 1).val
    rw [ZMod.val_one, Standards.GF.val_ofNat, Nat.mod_eq_of_lt hp1])

theorem zmodToGF_natCast (n : ℕ) : zmodToGF (n : ZMod p) = Standards.GF.ofNat p n :=
  Standards.GF.ext (by rw [zmodToGF_val, ZMod.val_natCast, Standards.GF.val_ofNat])

@[simp] theorem zmodToGF_add (x y : ZMod p) :
    zmodToGF (x + y) = zmodToGF x + zmodToGF y :=
  Standards.GF.ext (by rw [zmodToGF_val, ZMod.val_add, Standards.GF.val_add, zmodToGF_val, zmodToGF_val])

@[simp] theorem zmodToGF_neg (x : ZMod p) :
    zmodToGF (-x) = -zmodToGF x :=
  Standards.GF.ext (by
    rw [zmodToGF_val, Standards.GF.val_neg, zmodToGF_val]
    exact ZMod.neg_val' x)

@[simp] theorem zmodToGF_sub (x y : ZMod p) :
    zmodToGF (x - y) = zmodToGF x - zmodToGF y :=
  Standards.GF.ext (by
    have hsub : (x - y).val = (p - y.val + x.val) % p := by
      have h1 := ZMod.val_add x (-y)
      have h2 := ZMod.neg_val' y
      rw [sub_eq_add_neg, h1, h2, Nat.add_mod_mod, Nat.add_comm]
    rw [zmodToGF_val, hsub, Standards.GF.val_sub, zmodToGF_val, zmodToGF_val])

@[simp] theorem zmodToGF_mul (x y : ZMod p) :
    zmodToGF (x * y) = zmodToGF x * zmodToGF y :=
  Standards.GF.ext (by rw [zmodToGF_val, ZMod.val_mul, Standards.GF.val_mul, zmodToGF_val, zmodToGF_val])

@[simp] theorem zmodToGF_pow (x : ZMod p) (k : ℕ) :
    zmodToGF (x ^ k) = (zmodToGF x) ^ k :=
  Standards.GF.ext (by
    rw [zmodToGF_val, Standards.GF.val_pow, zmodToGF_val]
    have h : (x ^ k : ZMod p) = ((x.val ^ k : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast])

theorem zmodToGF_inv (hp2 : 2 < p) (x : ZMod p) :
    zmodToGF (x⁻¹) = (zmodToGF x)⁻¹ := by
  change zmodToGF (x⁻¹) = (zmodToGF x) ^ (p - 2)
  rw [← zmodToGF_pow]
  congr 1
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero, zero_pow (by omega : p - 2 ≠ 0)]
  · exact (Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv hx).symm

theorem zmodToGF_div (hp2 : 2 < p) (x y : ZMod p) :
    zmodToGF (x / y) = zmodToGF x / zmodToGF y := by
  change zmodToGF (x / y) = zmodToGF x * (zmodToGF y)⁻¹
  rw [div_eq_mul_inv, zmodToGF_mul, zmodToGF_inv hp2]

/-- SEC 1 §2.3.5 `elementToOctets` matches `natToFixedBytesBE` when `coordLen = mlen (.prime p)`. -/
theorem elementToOctets_zmodToGF {coordLen : ℕ}
    (hcoord : coordLen = Standards.Sec1.mlen (.prime p)) (x : ZMod p) :
    (Standards.Sec1.elementToOctets (K := .prime p) (zmodToGF x)).toList =
      cslibBytesToStd (natToFixedBytesBE coordLen x.val).toList := by
  subst hcoord
  simp only [Standards.Sec1.elementToOctets]
  exact (natToFixedBytesBE_eq_integerToOctets _).symm

/-- SEC 1 §2.3.6 `octetsToElement` matches range-checked `os2ip` on prime fields. -/
theorem octetsToElement_eq {coordLen : ℕ}
    (hcoord : coordLen = Standards.Sec1.mlen (.prime p))
    (bs : List Cslib.Crypto.Byte) (hlen : bs.length = coordLen) :
    Standards.Sec1.octetsToElement (.prime p)
        ⟨(cslibBytesToStd bs).toArray, by simp [hlen, hcoord]⟩ =
      if os2ip bs < p then some (zmodToGF (os2ip bs : ZMod p)) else none := by
  subst hcoord
  simp only [Standards.Sec1.octetsToElement, Standards.GF.ofNat?]
  have hos : Standards.Sec1.octetsToInteger
      (⟨(cslibBytesToStd bs).toArray, by simp [hlen]⟩ :
        Vector Standards.Byte (Standards.Sec1.mlen (.prime p))).toList =
      os2ip bs := by
    simpa using (os2ip_eq_octetsToInteger bs).symm
  rw [hos]
  split_ifs with hlt
  · congr 1
    exact Standards.GF.ext (ZMod.val_natCast_of_lt hlt).symm
  · rfl

end FieldBridge

/-! ## Section 3: Short-Weierstrass Curve & Group Law Bridge (SP 800-186 §2.1.1/A.1.1, SEC 1 §2.2.1) -/

section CurveBridge

variable {p : ℕ} [Fact p.Prime]

private instance instNeZeroCurve : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Lift short-Weierstrass coefficients `(a, b)` over `ZMod p` to `Standards.Curve (.prime p)`. -/
def stdCurve (a b : ZMod p) : Standards.Curve (.prime p) :=
  ⟨zmodToGF a, zmodToGF b⟩

/-- Lift a Mathlib affine point on `y² = x³ + a x + b` to `Standards.Point (.prime p)`. -/
def pointToStd {a b : ZMod p} :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point → Standards.Point (.prime p)
  | 0 => none
  | .some x y _ => some (zmodToGF x, zmodToGF y)

@[simp] theorem pointToStd_zero {a b : ZMod p} :
    pointToStd (0 : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) = none := rfl

@[simp] theorem pointToStd_some {a b : ZMod p} (x y : ZMod p)
    (h : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular x y) :
    pointToStd (.some x y h) = some (zmodToGF x, zmodToGF y) := rfl

theorem pointToStd_injective {a b : ZMod p} :
    Function.Injective (pointToStd (a := a) (b := b)) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [pointToStd] at h
  | some x₁ y₁ _ =>
    cases Q with
    | zero => simp [pointToStd] at h
    | some x₂ y₂ _ =>
      simp only [pointToStd_some, Option.some.injEq, Prod.mk.injEq] at h
      have hx := zmodToGF_injective h.1
      have hy := zmodToGF_injective h.2
      subst hx; subst hy; rfl

theorem equation_iff_onCurve {a b : ZMod p} (x y : ZMod p) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Equation x y ↔
      (stdCurve a b).OnCurve (some (zmodToGF x, zmodToGF y)) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [zero_mul, add_zero, Standards.Curve.OnCurve,
    Standards.Weierstrass.OnCurve, stdCurve]
  constructor
  · intro h
    have := congrArg zmodToGF h
    simpa only [zmodToGF_pow, zmodToGF_add, zmodToGF_mul] using this
  · intro h
    apply zmodToGF_injective
    simpa only [zmodToGF_pow, zmodToGF_add, zmodToGF_mul] using h

theorem pointToStd_onCurve {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    (stdCurve a b).OnCurve (pointToStd P) := by
  cases P with
  | zero => trivial
  | some x y h => exact (equation_iff_onCurve x y).mp h.1

/-- Bijection between Mathlib's `WeierstrassCurve.Affine.Point` and `Standards.Curve.OnCurve`
points for any nonsingular short-Weierstrass curve (`Δ ≠ 0`). -/
noncomputable def pointEquivStd {a b : ZMod p}
    (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point ≃
      { Q : Standards.Point (.prime p) // (stdCurve a b).OnCurve Q } :=
  Equiv.ofBijective (fun P => ⟨pointToStd P, pointToStd_onCurve P⟩)
    ⟨fun _ _ h => pointToStd_injective (congrArg Subtype.val h), fun ⟨Q, hQ⟩ => by
      cases Q with
      | none => exact ⟨0, Subtype.ext rfl⟩
      | some xy =>
        rcases xy with ⟨x, y⟩
        have hEq : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Equation
            (gfToZMod x) (gfToZMod y) := by
          rw [equation_iff_onCurve, zmodToGF_gfToZMod, zmodToGF_gfToZMod]
          exact hQ
        have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
        exact ⟨.some (gfToZMod x) (gfToZMod y) hns, Subtype.ext (by simp)⟩⟩

/-- Point negation matches `Standards.Curve.neg` (`Standards.Weierstrass.neg`). -/
theorem pointToStd_neg {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd (-P) = Standards.Curve.neg (pointToStd P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [pointToStd_some, Standards.Curve.neg, Standards.Weierstrass.neg,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, zero_mul, sub_zero, zmodToGF_neg]

private theorem add_coords_bridge {a b : ZMod p} (x₁ y₁ x₂ L : ZMod p) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
    let l := zmodToGF L
    let x := l ^ 2 - zmodToGF x₁ - zmodToGF x₂
    (zmodToGF (W.toAffine.addX x₁ x₂ L), zmodToGF (W.toAffine.addY x₁ x₂ y₁ L)) =
      (x, l * (zmodToGF x₁ - x) - zmodToGF y₁) := by
  dsimp only
  refine Prod.ext ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero,
      zmodToGF_sub, zmodToGF_pow]
  · have h :
        ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } :
            WeierstrassCurve (ZMod p)).toAffine.addY x₁ x₂ y₁ L =
          L * (x₁ - (L ^ 2 - x₁ - x₂)) - y₁ := by
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        zero_mul, add_zero, sub_zero]
      ring
    rw [h]
    simp only [zmodToGF_sub, zmodToGF_mul, zmodToGF_pow]

/-- Point addition matches `Standards.Curve.add` (`Standards.Weierstrass.add`) for every odd prime
`p > 2` (SP 800-186 App. A.1.1, SEC 1 §2.2.1). -/
theorem pointToStd_add (hp2 : 2 < p) {a b : ZMod p}
    (P Q : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd (P + Q) = (stdCurve a b).add (pointToStd P) (pointToStd Q) := by
  let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
  cases P with
  | zero =>
    change pointToStd (0 + Q) = (stdCurve a b).add none (pointToStd Q)
    rw [zero_add]
    rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change pointToStd (.some x₁ y₁ h₁ + 0) = (stdCurve a b).add (pointToStd (.some x₁ y₁ h₁)) none
      rw [add_zero]
      rfl
    | some x₂ y₂ h₂ =>
      have hnegY : W.toAffine.negY x₂ y₂ = -y₂ := by
        simp [W, WeierstrassCurve.Affine.negY]
      by_cases hxeq : x₁ = x₂
      · subst hxeq
        by_cases hyeq : y₁ = -y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [hnegY]; exact hyeq),
            pointToStd_zero]
          simp [Standards.Curve.add, Standards.Weierstrass.add, hyeq]
        · rw [WeierstrassCurve.Affine.Point.add_some fun h => hyeq (hnegY ▸ h.2)]
          have hyne_gf : zmodToGF y₁ ≠ -zmodToGF y₂ := fun h =>
            hyeq (zmodToGF_injective (by rw [h, zmodToGF_neg]))
          have hslope : W.toAffine.slope x₁ x₁ y₁ y₂ = (3 * x₁ ^ 2 + a) / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rwa [hnegY])]
            simp only [W, WeierstrassCurve.Affine.negY, zero_mul, add_zero, sub_zero,
              sub_neg_eq_add, two_mul]
          have hl : ((3 : Standards.GF p) * (zmodToGF x₁) ^ 2 + (stdCurve a b).weierstrass.a) /
              ((2 : Standards.GF p) * zmodToGF y₁) =
              zmodToGF (W.toAffine.slope x₁ x₁ y₁ y₂) := by
            rw [hslope, zmodToGF_div hp2, zmodToGF_add, zmodToGF_mul, zmodToGF_pow, zmodToGF_mul]
            change ((3 : Standards.GF p) * (zmodToGF x₁) ^ 2 + zmodToGF a) /
                ((2 : Standards.GF p) * zmodToGF y₁) = _
            rw [show zmodToGF (3 : ZMod p) = (3 : Standards.GF p) from zmodToGF_natCast 3,
              show zmodToGF (2 : ZMod p) = (2 : Standards.GF p) from zmodToGF_natCast 2]
          simp only [pointToStd_some, Standards.Curve.add, Standards.Weierstrass.add,
            true_and, hyne_gf, ↓reduceIte]
          rw [hl]
          exact congrArg some (add_coords_bridge (a := a) (b := b) x₁ y₁ x₁
            (W.toAffine.slope x₁ x₁ y₁ y₂))
      · rw [WeierstrassCurve.Affine.Point.add_some fun h => hxeq h.1]
        have hxne_gf : zmodToGF x₁ ≠ zmodToGF x₂ := fun h => hxeq (zmodToGF_injective h)
        have hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
          have h1 : y₁ - y₂ = -(y₂ - y₁) := by ring
          have h2 : x₁ - x₂ = -(x₂ - x₁) := by ring
          rw [h1, h2, neg_div_neg_eq]
        have hl : (zmodToGF y₂ - zmodToGF y₁) / (zmodToGF x₂ - zmodToGF x₁) =
            zmodToGF (W.toAffine.slope x₁ x₂ y₁ y₂) := by
          rw [hslope, zmodToGF_div hp2, zmodToGF_sub, zmodToGF_sub]
        simp only [pointToStd_some, Standards.Curve.add, Standards.Weierstrass.add,
          hxne_gf, false_and, ↓reduceIte]
        rw [hl]
        exact congrArg some (add_coords_bridge (a := a) (b := b) x₁ y₁ x₂
          (W.toAffine.slope x₁ x₂ y₁ y₂))

/-- Point subtraction matches `Standards.Curve.sub`. -/
theorem pointToStd_sub (hp2 : 2 < p) {a b : ZMod p}
    (P Q : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd (P - Q) = (stdCurve a b).sub (pointToStd P) (pointToStd Q) := by
  rw [sub_eq_add_neg, pointToStd_add hp2, pointToStd_neg]
  rfl

/-- Scalar multiplication `k • P` matches `Standards.Curve.mul` (SP 800-186 App. A.1.1,
SEC 1 §2.2.1). -/
theorem pointToStd_nsmul (hp2 : 2 < p) {a b : ZMod p} (k : ℕ)
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd (k • P) = (stdCurve a b).mul k (pointToStd P) := by
  change pointToStd (k • P) = Standards.iterate (stdCurve a b).add none (pointToStd P) k
  exact (Standards.iterate_induction
    (fun m R => pointToStd (m • P) = R)
    (by simp) (by simp)
    (fun m n R₁ R₂ h₁ h₂ => by rw [add_nsmul, pointToStd_add hp2, h₁, h₂]) k)

/-- Convert raw natural-number affine coordinates (`RawAffine ℕ`) to `Standards.Point (.prime p)`. -/
def rawToStd (p : ℕ) [NeZero p] : Option (RawAffine ℕ) → Standards.Point (.prime p)
  | none => none
  | some q => some (Standards.GF.ofNat p q.x, Standards.GF.ofNat p q.y)

theorem rawToStd_toRaw {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    rawToStd p (ShortWeierstrassRaw.toRaw ZMod.val P) = pointToStd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ShortWeierstrassRaw.toRaw_some, rawToStd, pointToStd_some, Option.some.injEq,
      Prod.mk.injEq]
    exact ⟨Standards.GF.ext (Nat.mod_eq_of_lt (ZMod.val_lt x)),
      Standards.GF.ext (Nat.mod_eq_of_lt (ZMod.val_lt y))⟩

/-- Executable `ShortWeierstrassRaw.rawAdd` matches `Standards.Curve.add` on curve points. -/
theorem rawAdd_eq_std_add (hp2 : 2 < p) {aNat : ℕ} {b : ZMod p}
    (P Q : (⟨0, 0, 0, (aNat : ZMod p), b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    rawToStd p (ShortWeierstrassRaw.rawAdd (primeFieldOps p) aNat
        (ShortWeierstrassRaw.toRaw ZMod.val P) (ShortWeierstrassRaw.toRaw ZMod.val Q)) =
      (stdCurve (aNat : ZMod p) b).add (pointToStd P) (pointToStd Q) := by
  have hadd : ShortWeierstrassRaw.rawAdd (primeFieldOps p) aNat
      (ShortWeierstrassRaw.toRaw ZMod.val P) (ShortWeierstrassRaw.toRaw ZMod.val Q) =
      ShortWeierstrassRaw.toRaw ZMod.val (P + Q) :=
    ShortWeierstrassRaw.rawAdd_toRaw (primeFieldSpec p) rfl rfl rfl rfl P Q
  rw [hadd, rawToStd_toRaw, pointToStd_add hp2]

/-- Executable `ShortWeierstrassRaw.rawSmul` matches `Standards.Curve.mul` on curve points. -/
theorem rawSmul_eq_std_mul (hp2 : 2 < p) {aNat : ℕ} {b : ZMod p} (k : ℕ)
    (P : (⟨0, 0, 0, (aNat : ZMod p), b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    rawToStd p (ShortWeierstrassRaw.rawSmul (ShortWeierstrassRaw.rawAdd (primeFieldOps p) aNat)
        (rawNorm (primeFieldOps p)) none k (ShortWeierstrassRaw.toRaw ZMod.val P)) =
      (stdCurve (aNat : ZMod p) b).mul k (pointToStd P) := by
  have hsmul : ShortWeierstrassRaw.rawSmul (ShortWeierstrassRaw.rawAdd (primeFieldOps p) aNat)
      (rawNorm (primeFieldOps p)) none k (ShortWeierstrassRaw.toRaw ZMod.val P) =
      ShortWeierstrassRaw.toRaw ZMod.val (k • P) :=
    ShortWeierstrassRaw.rawSmul_toRaw rfl (rawNorm_toRaw (primeFieldSpec p))
      (fun A B => ShortWeierstrassRaw.rawAdd_toRaw (primeFieldSpec p) rfl rfl rfl rfl A B) k P
  rw [hsmul, rawToStd_toRaw, pointToStd_nsmul hp2]

/-- On finite raw points, `ShortWeierstrassRaw.isOnShortWeierstrassRaw` agrees identically with
`Standards.Sp800186.partialValidation` (SP 800-186 App. D.1.1.1). -/
theorem isOnShortWeierstrassRaw_eq_partialValidation (aNat bNat x y : ℕ) :
    isOnShortWeierstrassRaw p aNat bNat
        ((), ShortWeierstrassRaw.encRawPoint ℕ encNat (some ⟨x, y⟩)) =
      Standards.Sp800186.partialValidation (stdCurve (aNat : ZMod p) (bNat : ZMod p))
        (some (x, y)) := by
  simp only [isOnShortWeierstrassRaw, (ShortWeierstrassRaw.decRawPoint Decoder.nat).decode_enc,
    beq_self_eq_true, Bool.true_and, Standards.Sp800186.partialValidation, Id.run, pure,
    Standards.Fq.ofNat?, Standards.GF.ofNat?]
  by_cases hx : x < p
  · by_cases hy : y < p
    · simp only [hx, hy, ↓reduceDIte, true_and]
      have hOn :
          (stdCurve (aNat : ZMod p) (bNat : ZMod p)).OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩)) ↔
            y * y % p = (x * x * x + aNat * x + bNat) % p := by
        have hEq := equation_iff_onCurve (a := (aNat : ZMod p)) (b := (bNat : ZMod p))
          (x : ZMod p) (y : ZMod p)
        have hxz : zmodToGF (x : ZMod p) = ⟨x, hx⟩ :=
          Standards.GF.ext (ZMod.val_natCast_of_lt hx)
        have hyz : zmodToGF (y : ZMod p) = ⟨y, hy⟩ :=
          Standards.GF.ext (ZMod.val_natCast_of_lt hy)
        rw [hxz, hyz] at hEq
        rw [← hEq, WeierstrassCurve.Affine.equation_iff]
        simp only [zero_mul, add_zero]
        rw [← ZMod.natCast_eq_natCast_iff']
        simp only [Nat.cast_add, Nat.cast_mul, pow_two]
        constructor <;> intro h <;> linear_combination h
      by_cases hc : (stdCurve (aNat : ZMod p) (bNat : ZMod p)).OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩))
      · simp [hc, hOn.mp hc]
      · simp [hc, mt hOn.mpr hc]
    · simp [hx, hy]
  · simp [hx]

end CurveBridge

/-! ## Section 4: Square Root & SEC 1 / SP 800-186 Point Serialization Bridge -/

private theorem factorTwos_of_mod_four {p : ℕ} (hp4 : p % 4 = 3) :
    Standards.Sp800186.factorTwos (p - 1) = ((p - 1) / 2, 1) := by
  have h1 : p - 1 ≠ 0 ∧ (p - 1) % 2 = 0 := by omega
  have h2 : ¬((p - 1) / 2 ≠ 0 ∧ ((p - 1) / 2) % 2 = 0) := by omega
  rw [Standards.Sp800186.factorTwos, ite_eq_left h1, Standards.Sp800186.factorTwos, ite_eq_right h2]

private theorem std_mod_nat_two_val (n : ℕ) : (Standards.mod (n : ℤ) 2).val = n % 2 := by
  simp only [Standards.mod]
  rw [← Int.natCast_emod, Int.toNat_natCast]

section SEC1Bridge

variable {p : ℕ} [Fact p.Prime]

private instance instNeZeroSEC1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private theorem std_mod_zmodToGF_two (y : ZMod p) :
    Standards.mod (↑(zmodToGF y).val : ℤ) 2 = ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  simpa [zmodToGF_val] using std_mod_nat_two_val y.val

/-- For every prime `p ≡ 3 (mod 4)`, `Standards.Sp800186.sqrt` (Tonelli-Shanks, SP 800-186 E.3)
agrees identically with `ShortWeierstrassSEC1.sqrt3Mod4` guarded by squaring check. -/
theorem sp800186_sqrt_eq_sqrt3Mod4 (hp4 : p % 4 = 3) (a : ZMod p) :
    Standards.Sp800186.sqrt (zmodToGF a) =
      if (sqrt3Mod4 p a) ^ 2 = a then some (zmodToGF (sqrt3Mod4 p a)) else none := by
  have hge3 : 3 ≤ p := by omega
  have hexp_eq : ((p - 1) / 2 + 1) / 2 = sqrtExp3Mod4 p := by
    dsimp only [sqrtExp3Mod4]
    omega
  rcases eq_or_ne a 0 with rfl | ha
  · have hsqrt0 : sqrt3Mod4 p (0 : ZMod p) = 0 := by
      rw [sqrt3Mod4_eq_pow, zero_pow (by dsimp [sqrtExp3Mod4]; omega)]
    simp [Standards.Sp800186.sqrt, hsqrt0]
  · have hne0 : zmodToGF a ≠ 0 := fun h => ha (zmodToGF_injective (h.trans zmodToGF_zero.symm))
    have hsq_iff : (sqrt3Mod4 p a) ^ 2 = a ↔ a ^ ((p - 1) / 2) = 1 := by
      rw [sqrt3Mod4_eq_pow, ← pow_mul, show sqrtExp3Mod4 p * 2 = (p - 1) / 2 + 1 by
        dsimp [sqrtExp3Mod4]; omega, pow_succ]
      constructor
      · intro h
        exact mul_right_cancel₀ ha (by simpa using h)
      · intro h
        rw [h, one_mul]
    rw [Standards.Sp800186.sqrt]
    simp only [hne0, ↓reduceIte, factorTwos_of_mod_four hp4]
    rw [← zmodToGF_pow]
    by_cases hleg : a ^ ((p - 1) / 2) = 1
    · have hleg_gf : zmodToGF (a ^ ((p - 1) / 2)) = 1 := by rw [hleg, zmodToGF_one]
      simp only [hleg_gf, ↓reduceIte, hsq_iff.mpr hleg]
      rw [← zmodToGF_pow, hexp_eq, ← sqrt3Mod4_eq_pow]
      rfl
    · have hleg_gf : zmodToGF (a ^ ((p - 1) / 2)) ≠ 1 := fun h =>
        hleg (zmodToGF_injective (h.trans zmodToGF_one.symm))
      have hsq_false : ¬((sqrt3Mod4 p a) ^ 2 = a) := mt hsq_iff.mp hleg
      simp only [hleg_gf, ↓reduceIte, hsq_false]
      cases hnr : Standards.Sp800186.nonResidue p with
      | none => rfl
      | some z =>
        change Standards.Sp800186.sqrt.while _ (zmodToGF (a ^ ((p - 1) / 2))) _ 1 = none
        rw [Standards.Sp800186.sqrt.while, ite_eq_right hleg_gf]
        rfl

/-- `ShortWeierstrassSEC1.encodeUncompressed` matches `Standards.Sec1.pointToOctets false`
(SEC 1 §2.3.3). -/
theorem encodeUncompressed_eq_pointToOctets {coordLen : ℕ}
    (hcoord : coordLen = Standards.Sec1.mlen (.prime p)) {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    cslibBytesToStd (ShortWeierstrassSEC1.encodeUncompressed coordLen P) =
      Standards.Sec1.pointToOctets false (pointToStd P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ShortWeierstrassSEC1.encodeUncompressed, cslibBytesToStd_cons, cslibBytesToStd_append,
      pointToStd_some, Standards.Sec1.pointToOctets, Bool.false_eq_true, ↓reduceIte,
      Vector.toList_append, elementToOctets_zmodToGF hcoord]
    rfl

/-- `ShortWeierstrassSEC1.encodeCompressed` matches `Standards.Sec1.pointToOctets true`
(SEC 1 §2.3.3). -/
theorem encodeCompressed_eq_pointToOctets {coordLen : ℕ}
    (hcoord : coordLen = Standards.Sec1.mlen (.prime p)) {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    cslibBytesToStd (ShortWeierstrassSEC1.encodeCompressed coordLen P) =
      Standards.Sec1.pointToOctets true (pointToStd P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ShortWeierstrassSEC1.encodeCompressed, cslibBytesToStd_cons, pointToStd_some,
      Standards.Sec1.pointToOctets, ↓reduceIte, Standards.Sec1.compressedY,
      elementToOctets_zmodToGF hcoord]
    congr 1
    have hmod : (Standards.mod (zmodToGF y).val 2 = 0) ↔ (y.val % 2 = 0) := by
      rw [Fin.ext_iff, Fin.val_zero, zmodToGF_val, std_mod_nat_two_val]
    by_cases hev : y.val % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, hmod.mpr hev]; rfl
    · simp only [hev, beq_iff_eq, ↓reduceIte, mt hmod.mp hev]; rfl

/-- `ShortWeierstrassSEC1.encodeXCoord` matches `Standards.Sec1.elementToOctets` on the
`x`-coordinate of finite points (returning `none` for infinity). -/
theorem encodeXCoord_eq_elementToOctets {coordLen : ℕ}
    (hcoord : coordLen = Standards.Sec1.mlen (.prime p)) {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    Option.map cslibBytesToStd (ShortWeierstrassSEC1.encodeXCoord coordLen P) =
      (pointToStd P).map (fun xy => (Standards.Sec1.elementToOctets (K := .prime p) xy.1).toList) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ShortWeierstrassSEC1.encodeXCoord, Option.map_some, pointToStd_some,
      elementToOctets_zmodToGF hcoord]

/-- `Standards.Sp800186.compressPrime` agrees with the `x`-coordinate and parity bit of
`ShortWeierstrassSEC1.encodeCompressed` (SP 800-186 App. D.2.1). -/
theorem compressPrime_pointToStd {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    Standards.Sp800186.compressPrime (pointToStd P) =
      P.casesOn none fun x y _ =>
        some (zmodToGF x, ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointToStd_some, Standards.Sp800186.compressPrime, Option.some.injEq, Prod.mk.injEq,
      true_and]
    exact std_mod_zmodToGF_two y

private theorem mlen_pos_prime : 0 < Standards.Sec1.mlen (.prime p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcl : 1 ≤ Standards.Sec1.clog2 p := by
    dsimp [Standards.Sec1.clog2]
    split_ifs <;> omega
  dsimp [Standards.Sec1.mlen, Standards.ceilDiv, Standards.Fq.q]
  omega

private theorem recover_parity_eq_decompress (hp4 : p % 4 = 3) {a b : ZMod p}
    (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0)
    (x : ZMod p) (wantOdd : Bool) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
    let rhs := x ^ 3 + a * x + b
    let y0 := sqrt3Mod4 p rhs
    Option.map pointToStd
      (if y0 ^ 2 = rhs then
        let y := if (y0.val % 2 == 1) == wantOdd then y0 else -y0
        if (y.val % 2 == 1) == wantOdd then
          if hns : W.toAffine.Nonsingular x y then some (.some x y hns) else none
        else none
      else none) =
      Standards.Sp800186.decompressPrime (stdCurve a b).weierstrass
        (some (zmodToGF x, if wantOdd then 1 else 0)) := by
  dsimp only
  have hrhs_gf :
      (zmodToGF x) ^ 3 + (stdCurve a b).weierstrass.a * zmodToGF x + (stdCurve a b).weierstrass.b =
        zmodToGF (x ^ 3 + a * x + b) := by
    simp [stdCurve]
  simp only [Standards.Sp800186.decompressPrime, hrhs_gf,
    sp800186_sqrt_eq_sqrt3Mod4 hp4 (x ^ 3 + a * x + b)]
  set rhs : ZMod p := x ^ 3 + a * x + b
  set y0 : ZMod p := sqrt3Mod4 p rhs
  by_cases hsq : y0 ^ 2 = rhs
  · simp only [hsq, ↓reduceIte, bind, Option.bind, pure, std_mod_zmodToGF_two]
    have hpodd : p % 2 = 1 := by omega
    have hns_of_sq : ∀ y : ZMod p, y ^ 2 = rhs →
        ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } :
          WeierstrassCurve (ZMod p)).toAffine.Nonsingular x y := fun y hy =>
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
        ((WeierstrassCurve.Affine.equation_iff x y).mpr (by
          simpa [WeierstrassCurve.toAffine, rhs] using hy))
    rcases eq_or_ne y0 0 with hy0 | hy0
    · cases wantOdd
      · have hns := hns_of_sq 0 (hy0 ▸ hsq)
        simp [hy0, hns]
      · simp [hy0]
    · have hne0_gf : zmodToGF y0 ≠ 0 := fun h =>
        hy0 (zmodToGF_injective (h.trans zmodToGF_zero.symm))
      have hneg_par : (-y0).val % 2 ≠ y0.val % 2 := by
        have hpos : 0 < y0.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero y0).mp hy0)
        have hlt : y0.val < p := ZMod.val_lt y0
        have hneg : (-y0).val = p - y0.val := by
          rw [ZMod.neg_val' y0, Nat.mod_eq_of_lt (by omega)]
        omega
      have hpar_lt : y0.val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hneg_lt : (-y0).val % 2 < 2 := Nat.mod_lt _ (by decide)
      cases wantOdd
      · by_cases hodd : y0.val % 2 = 1
        · have hneg_ev : (-y0).val % 2 = 0 := by omega
          have hns := hns_of_sq (-y0) (by simpa using hsq)
          simp [hne0_gf, hodd, hneg_ev, hns]
        · have hev : y0.val % 2 = 0 := by omega
          have hns := hns_of_sq y0 hsq
          simp [hne0_gf, hev, hns]
      · by_cases hodd : y0.val % 2 = 1
        · have hns := hns_of_sq y0 hsq
          simp [hne0_gf, hodd, hns]
        · have hev : y0.val % 2 = 0 := by omega
          have hneg_odd : (-y0).val % 2 = 1 := by omega
          have hns := hns_of_sq (-y0) (by simpa using hsq)
          simp [hne0_gf, hev, hneg_odd, hns]
  · simp [hsq]

/-- On compressed SEC 1 inputs, `ShortWeierstrassSEC1.decodeSEC1` agrees unconditionally with
`Standards.Sp800186.decompressPrime` (SP 800-186 App. D.2.1), including rejection of `(x, 1)` when
`y = 0` (2-torsion points). -/
theorem decodeSEC1_compressed_eq_decompressPrime (hp4 : p % 4 = 3) {a b : ZMod p}
    (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0)
    {coordLen : ℕ} (hcoord : coordLen = Standards.Sec1.mlen (.prime p))
    (tag : Cslib.Crypto.Byte) (htag : tag = 0x02 ∨ tag = 0x03)
    (rest : List Cslib.Crypto.Byte) (hlen : rest.length = coordLen) (hlt : os2ip rest < p) :
    Option.map pointToStd (ShortWeierstrassSEC1.decodeSEC1 (a := a) (b := b) coordLen (tag :: rest)) =
      Standards.Sp800186.decompressPrime (stdCurve a b).weierstrass
        (some (zmodToGF (os2ip rest : ZMod p), if tag == 0x03 then 1 else 0)) := by
  subst hcoord
  have h00 : (tag == 0x00) = false := by rcases htag with rfl | rfl <;> decide
  have h04 : (tag == 0x04) = false := by rcases htag with rfl | rfl <;> decide
  have h23 : (tag == 0x02 || tag == 0x03) = true := by rcases htag with rfl | rfl <;> decide
  simp only [ShortWeierstrassSEC1.decodeSEC1, h00, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    h04, h23, hlen, beq_self_eq_true, hlt]
  exact recover_parity_eq_decompress hp4 hΔ (os2ip rest : ZMod p) (tag == 0x03)

/-- On `[0x00]`, `ShortWeierstrassSEC1.decodeSEC1` matches `Standards.Sp800186.decompressPrime none`. -/
theorem decodeSEC1_infinity_eq_decompressPrime {a b : ZMod p} (coordLen : ℕ) :
    Option.map pointToStd (ShortWeierstrassSEC1.decodeSEC1 (a := a) (b := b) coordLen [0x00]) =
      Standards.Sp800186.decompressPrime (stdCurve a b).weierstrass none := by
  simp [ShortWeierstrassSEC1.decodeSEC1, Standards.Sp800186.decompressPrime]

/-- Under `p ≡ 3 (mod 4)`, nonsingularity (`Δ ≠ 0`), canonical coordinate width
`coordLen = mlen (.prime p)`, and absence of 2-torsion points (`∀ x, x³ + a x + b ≠ 0`),
`ShortWeierstrassSEC1.decodeSEC1` agrees identically with `Standards.Sec1.octetsToPoint`
(SEC 1 §2.3.4) on every byte string `bs`. -/
theorem decodeSEC1_eq_octetsToPoint (hp4 : p % 4 = 3) {a b : ZMod p}
    (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0)
    {coordLen : ℕ} (hcoord : coordLen = Standards.Sec1.mlen (.prime p))
    (hno2 : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0)
    (bs : List Cslib.Crypto.Byte) :
    Option.map pointToStd (ShortWeierstrassSEC1.decodeSEC1 (a := a) (b := b) coordLen bs) =
      Standards.Sec1.octetsToPoint (stdCurve a b) (cslibBytesToStd bs) := by
  subst hcoord
  have hmpos : 0 < Standards.Sec1.mlen (.prime p) := mlen_pos_prime (p := p)
  cases bs with
  | nil =>
    simp [ShortWeierstrassSEC1.decodeSEC1_nil, Standards.Sec1.octetsToPoint]
  | cons tag rest =>
    by_cases h00 : tag = 0x00 ∧ rest = []
    · rcases h00 with ⟨rfl, rfl⟩
      simp [ShortWeierstrassSEC1.decodeSEC1, Standards.Sec1.octetsToPoint, cslibByteToStd]
    · have h00_std : cslibBytesToStd (tag :: rest) ≠ [0x00] := by
        intro h
        apply h00
        have hlen := congrArg List.length h
        simp only [cslibBytesToStd_cons, length_cslibBytesToStd, List.length_cons, List.length_nil,
          Nat.add_right_cancel_iff] at hlen
        have hnil : rest = [] := List.length_eq_zero_iff.mp hlen
        subst hnil
        simp only [cslibBytesToStd_cons, cslibBytesToStd_nil, List.cons.injEq, and_true] at h
        exact ⟨cslibByteToStd_injective h, rfl⟩
      have h00_bool : (tag == 0x00 && rest.isEmpty) = false := by
        cases h : (tag == 0x00 && rest.isEmpty)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          exact h00 h
      simp only [ShortWeierstrassSEC1.decodeSEC1, h00_bool, Bool.false_eq_true, ↓reduceIte,
        Standards.Sec1.octetsToPoint, h00_std, length_cslibBytesToStd, List.length_cons]
      by_cases hlen1 : rest.length = Standards.Sec1.mlen (.prime p)
      · have hlen2_ne : (Standards.Sec1.mlen (.prime p) == 2 * Standards.Sec1.mlen (.prime p)) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp only [hlen1, ↓reduceDIte, beq_self_eq_true]
        have hright : ∀ h,
            Standards.Sec1.rightmost (Standards.Sec1.mlen (.prime p))
                (cslibBytesToStd (tag :: rest)) h =
              ⟨(cslibBytesToStd rest).toArray, by simp [hlen1]⟩ := fun h =>
          Vector.toList_inj.mp (by
            simp only [Standards.Sec1.rightmost, Standards.first, Vector.toList_mk,
              cslibBytesToStd_cons, List.length_cons, length_cslibBytesToStd, hlen1]
            have hsub : Standards.Sec1.mlen (.prime p) + 1 - Standards.Sec1.mlen (.prime p) = 1 := by
              omega
            rw [hsub, List.drop_succ_cons, List.drop_zero,
              List.take_of_length_le (by simp [hlen1])])
        rw [hright, octetsToElement_eq rfl rest hlen1]
        by_cases htag02 : tag = 0x02
        · subst htag02
          have h04f : ((0x02 : Cslib.Crypto.Byte) == 0x04) = false := by decide
          have h23t : ((0x02 : Cslib.Crypto.Byte) == 0x02 || (0x02 : Cslib.Crypto.Byte) == 0x03) = true := by decide
          have h03f : ((0x02 : Cslib.Crypto.Byte) == 0x03) = false := by decide
          have hhead : (cslibBytesToStd (0x02 :: rest))[0] = 0x02 := rfl
          rw [h23t]
          simp only [h04f, Bool.false_eq_true, ↓reduceIte, h03f]
          by_cases hlt : os2ip rest < p
          · simp only [hlt, ↓reduceIte, bind, Option.bind, hhead]
            have hrec := recover_parity_eq_decompress hp4 hΔ (os2ip rest : ZMod p) false
            dsimp only at hrec
            rw [hrec]
            simp only [Bool.false_eq_true, ↓reduceIte, Standards.Sp800186.decompressPrime,
              Standards.Sec1.recoverY]
            cases hsq : Standards.Sp800186.sqrt
                ((zmodToGF (os2ip rest : ZMod p)) ^ 3 +
                  (stdCurve a b).a * zmodToGF (os2ip rest : ZMod p) + (stdCurve a b).b) with
            | none => rfl
            | some β =>
              simp only [bind, Option.bind, pure]
              have h0ne1 : ¬((0 : Fin 2) = 1) := by decide
              simp only [h0ne1, and_false, ↓reduceIte]
              by_cases hp : Standards.mod β.val 2 = 0
              · simp [hp]
              · simp [hp, Ne.symm hp]
          · simp only [hlt, ↓reduceIte, Option.map_none, bind, Option.bind]
        · by_cases htag03 : tag = 0x03
          · subst htag03
            have h04f : ((0x03 : Cslib.Crypto.Byte) == 0x04) = false := by decide
            have h23t : ((0x03 : Cslib.Crypto.Byte) == 0x02 || (0x03 : Cslib.Crypto.Byte) == 0x03) = true := by decide
            have h03t : ((0x03 : Cslib.Crypto.Byte) == 0x03) = true := by decide
            have hhead : (cslibBytesToStd (0x03 :: rest))[0] = 0x03 := rfl
            have h03ne02 : (0x03 : Standards.Byte) ≠ 0x02 := by decide
            rw [h23t]
            simp only [h04f, Bool.false_eq_true, ↓reduceIte, h03t]
            by_cases hlt : os2ip rest < p
            · simp only [hlt, ↓reduceIte, bind, Option.bind, hhead, h03ne02]
              have hrec := recover_parity_eq_decompress hp4 hΔ (os2ip rest : ZMod p) true
              dsimp only at hrec
              rw [hrec]
              simp only [↓reduceIte, Standards.Sp800186.decompressPrime, Standards.Sec1.recoverY]
              have hrhs_ne : (os2ip rest : ZMod p) ^ 3 + a * (os2ip rest : ZMod p) + b ≠ 0 :=
                hno2 (os2ip rest : ZMod p)
              have hsqrt_ne0 : ∀ β,
                  Standards.Sp800186.sqrt
                      ((zmodToGF (os2ip rest : ZMod p)) ^ 3 +
                        (stdCurve a b).a * zmodToGF (os2ip rest : ZMod p) + (stdCurve a b).b) =
                    some β → β ≠ 0 := by
                intro β hβ hβ0
                subst hβ0
                have hr :
                    (zmodToGF (os2ip rest : ZMod p)) ^ 3 +
                        (stdCurve a b).a * zmodToGF (os2ip rest : ZMod p) + (stdCurve a b).b =
                      zmodToGF ((os2ip rest : ZMod p) ^ 3 + a * (os2ip rest : ZMod p) + b) := by
                  simp [stdCurve]
                rw [hr, sp800186_sqrt_eq_sqrt3Mod4 hp4] at hβ
                split_ifs at hβ with hsq2
                · have hβ' := Option.some.inj hβ
                  have h0 : sqrt3Mod4 p ((os2ip rest : ZMod p) ^ 3 + a * (os2ip rest : ZMod p) + b) = 0 :=
                    zmodToGF_injective (hβ'.trans zmodToGF_zero.symm)
                  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq2
                  exact hrhs_ne hsq2.symm
              cases hsq : Standards.Sp800186.sqrt
                  ((zmodToGF (os2ip rest : ZMod p)) ^ 3 +
                    (stdCurve a b).a * zmodToGF (os2ip rest : ZMod p) + (stdCurve a b).b) with
              | none => rfl
              | some β =>
                have hβne : β ≠ 0 := hsqrt_ne0 β hsq
                simp only [bind, Option.bind, pure, hβne, false_and, ↓reduceIte]
                by_cases hp : Standards.mod β.val 2 = 1
                · simp [hp]
                · simp [hp, Ne.symm hp]
            · simp only [hlt, ↓reduceIte, Option.map_none, bind, Option.bind]
          · have h23f : (tag == 0x02 || tag == 0x03) = false := by
              rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              exact ⟨htag02, htag03⟩
            have htag_ne02 : cslibByteToStd tag ≠ 0x02 := fun h =>
              htag02 (cslibByteToStd_injective h)
            have htag_ne03 : cslibByteToStd tag ≠ 0x03 := fun h =>
              htag03 (cslibByteToStd_injective h)
            rw [hlen2_ne]
            simp only [Bool.false_eq_true, ↓reduceIte, h23f,
              cslibBytesToStd_cons, List.getElem_cons_zero, htag_ne02, htag_ne03, bind, Option.bind]
            split_ifs <;> rfl
      · have hlen1_std : rest.length + 1 ≠ Standards.Sec1.mlen (.prime p) + 1 := by omega
        have hlen1_bool : (rest.length == Standards.Sec1.mlen (.prime p)) = false :=
          beq_eq_false_iff_ne.mpr hlen1
        simp only [hlen1_std, ↓reduceDIte, hlen1_bool, Bool.false_eq_true, ↓reduceIte]
        by_cases hlen2 : rest.length = 2 * Standards.Sec1.mlen (.prime p)
        · simp only [hlen2, ↓reduceDIte, beq_self_eq_true]
          by_cases htag04 : tag = 0x04
          · subst htag04
            have hhead04 : (cslibBytesToStd (0x04 :: rest))[0] = 0x04 := rfl
            have hleft : ∀ h,
                Standards.Sec1.leftmost (Standards.Sec1.mlen (.prime p))
                    (cslibBytesToStd (0x04 :: rest)).tail h =
                  ⟨(cslibBytesToStd (rest.take (Standards.Sec1.mlen (.prime p)))).toArray,
                    by simp [hlen2]; omega⟩ := fun h =>
              Vector.toList_inj.mp (by
                simp [Standards.Sec1.leftmost, Standards.first])
            have hright : ∀ h,
                Standards.Sec1.rightmost (Standards.Sec1.mlen (.prime p))
                    (cslibBytesToStd (0x04 :: rest)) h =
                  ⟨(cslibBytesToStd (rest.drop (Standards.Sec1.mlen (.prime p)))).toArray,
                    by simp [hlen2]; omega⟩ := fun h =>
              Vector.toList_inj.mp (by
                simp only [Standards.Sec1.rightmost, Standards.first, Vector.toList_mk,
                  cslibBytesToStd_cons, List.length_cons, length_cslibBytesToStd, hlen2]
                have hsub : 2 * Standards.Sec1.mlen (.prime p) + 1 - Standards.Sec1.mlen (.prime p) =
                    Standards.Sec1.mlen (.prime p) + 1 := by omega
                rw [hsub, List.drop_succ_cons, ← cslibBytesToStd_drop,
                  List.take_of_length_le (by simp [hlen2]; omega)])
            simp only [beq_self_eq_true, ↓reduceIte, hhead04]
            rw [hleft, hright,
              octetsToElement_eq rfl (rest.take (Standards.Sec1.mlen (.prime p)))
                (by simp [hlen2]; omega),
              octetsToElement_eq rfl (rest.drop (Standards.Sec1.mlen (.prime p)))
                (by simp [hlen2]; omega)]
            by_cases hx : os2ip (rest.take (Standards.Sec1.mlen (.prime p))) < p
            · by_cases hy : os2ip (rest.drop (Standards.Sec1.mlen (.prime p))) < p
              · simp only [hx, hy, and_self, ↓reduceIte, guard, bind, Option.bind, pure]
                have hiff :
                    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
                        (os2ip (rest.take (Standards.Sec1.mlen (.prime p))) : ZMod p)
                        (os2ip (rest.drop (Standards.Sec1.mlen (.prime p))) : ZMod p) ↔
                      (stdCurve a b).OnCurve
                        (some (zmodToGF (os2ip (rest.take (Standards.Sec1.mlen (.prime p))) : ZMod p),
                          zmodToGF (os2ip (rest.drop (Standards.Sec1.mlen (.prime p))) : ZMod p))) :=
                  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm.trans
                    (equation_iff_onCurve _ _)
                by_cases hns :
                    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
                      (os2ip (rest.take (Standards.Sec1.mlen (.prime p))) : ZMod p)
                      (os2ip (rest.drop (Standards.Sec1.mlen (.prime p))) : ZMod p)
                · simp only [hns, hiff.mp hns, ↓reduceDIte, ↓reduceIte, Option.map_some, pointToStd_some]
                · simp only [hns, mt hiff.mpr hns, ↓reduceDIte, ↓reduceIte, Option.map_none, failure]
              · simp only [hx, hy, and_false, ↓reduceIte, Option.map_none, guard, pure, bind, Option.bind]
            · simp only [hx, false_and, ↓reduceIte, Option.map_none, guard, pure, bind, Option.bind]
          · have h04f : (tag == 0x04) = false := beq_eq_false_iff_ne.mpr htag04
            have htag_ne04 : cslibByteToStd tag ≠ 0x04 := fun h =>
              htag04 (cslibByteToStd_injective h)
            simp only [h04f, Bool.false_eq_true, ↓reduceIte, ite_self, Option.map_none,
              cslibBytesToStd_cons, List.getElem_cons_zero, htag_ne04, guard, failure,
              bind, Option.bind]
        · have hlen2_bool : (rest.length == 2 * Standards.Sec1.mlen (.prime p)) = false :=
            beq_eq_false_iff_ne.mpr hlen2
          simp [hlen2, hlen2_bool]

end SEC1Bridge

/-! ## Section 5: Generic Precondition Non-Vacuity & 2-Torsion Counterexample -/

section CounterexampleAndNonVacuity

private theorem prime_seven : Nat.Prime 7 := by decide
private instance : Fact (Nat.Prime 7) := ⟨prime_seven⟩

/-- Non-vacuity witness: `y² = x³ + 2` over `𝔽₇` satisfies every precondition of
`decodeSEC1_eq_octetsToPoint` (`7` prime, `7 % 4 = 3`, `mlen (.prime 7) = 1`, `Δ ≠ 0`,
and no 2-torsion point `y = 0`). -/
example :
    Nat.Prime 7 ∧ 7 % 4 = 3 ∧ Standards.Sec1.mlen (.prime 7) = 1 ∧
      (⟨0, 0, 0, (0 : ZMod 7), (2 : ZMod 7)⟩ : WeierstrassCurve (ZMod 7)).Δ ≠ 0 ∧
      (∀ x : ZMod 7, x ^ 3 + (0 : ZMod 7) * x + (2 : ZMod 7) ≠ 0) := by
  exact ⟨prime_seven, by decide, by decide, by decide, by decide⟩

/-- Concrete counterexample on a nonsingular curve with a 2-torsion point (`y² = x³ + x` over `𝔽₇`,
point `(0, 0)`): on compressed encoding `[0x03, 0x00]` (odd-parity tag `0x03` for `y = 0`),
`ShortWeierstrassSEC1.decodeSEC1` rejects (`none`), matching NIST SP 800-186 App. D.2.1 step 2.3
(`Standards.Sp800186.decompressPrime`), whereas `Standards.Sec1.octetsToPoint` accepts and returns
`some (some (0, 0))` (reading `p - 0` modulo `p` in SEC 1 v2.0 §2.3.4 step 2.4.1). -/
theorem counterexample_twoTorsion_decodeSEC1_vs_octetsToPoint :
    let W7 : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 1, 0⟩
    let E7 : Standards.Curve (.prime 7) := stdCurve (1 : ZMod 7) (0 : ZMod 7)
    W7.Δ ≠ 0 ∧
      Standards.Sec1.mlen (.prime 7) = 1 ∧
      ShortWeierstrassSEC1.decodeSEC1 (p := 7) (a := (1 : ZMod 7)) (b := (0 : ZMod 7)) 1 [0x03, 0x00] = none ∧
      Standards.Sp800186.decompressPrime E7.weierstrass (some (0, 1)) = none ∧
      Standards.Sec1.octetsToPoint E7 (cslibBytesToStd [0x03, 0x00]) = some (some (0, 0)) := by
  have hE7 : stdCurve (1 : ZMod 7) (0 : ZMod 7) = (⟨1, 0⟩ : Standards.Curve (.prime 7)) := by
    show (⟨zmodToGF (1 : ZMod 7), zmodToGF (0 : ZMod 7)⟩ : Standards.Curve (.prime 7)) = ⟨1, 0⟩
    rw [zmodToGF_one, zmodToGF_zero]
  have hsqrt0 : Standards.Sp800186.sqrt (0 : Standards.GF 7) = some 0 := by
    simp [Standards.Sp800186.sqrt]
  have hrhs0 : (0 : Standards.GF 7) ^ 3 + (1 : Standards.GF 7) * 0 + 0 = 0 := by
    simpa only [← zmodToGF_zero, ← zmodToGF_one, ← zmodToGF_pow, ← zmodToGF_mul, ← zmodToGF_add]
      using congrArg (zmodToGF (p := 7)) (by decide : (0 : ZMod 7) ^ 3 + 1 * 0 + 0 = 0)
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [hE7]
    simp [Standards.Sp800186.decompressPrime, hrhs0, hsqrt0]
  · rw [hE7]
    have hmlen7 : Standards.Sec1.mlen (.prime 7) = 1 := by decide
    have hrec : Standards.Sec1.recoverY (⟨1, 0⟩ : Standards.Curve (.prime 7)) 0 1 = some 0 := by
      simp [Standards.Sec1.recoverY, hrhs0, hsqrt0]
      decide
    simp only [Standards.Sec1.octetsToPoint, hmlen7, cslibBytesToStd,
      Standards.Sec1.rightmost, Standards.first, Standards.Sec1.octetsToElement,
      Standards.Sec1.octetsToInteger, Standards.natOfBytesBE, Standards.natOfBytesLE,
      Standards.GF.ofNat?]
    change (some (0 : Standards.GF 7)).bind (fun xP =>
        (Standards.Sec1.recoverY (⟨1, 0⟩ : Standards.Curve (.prime 7)) xP 1).bind
          (fun yP => some (some (xP, yP)))) = some (some (0, 0))
    simp only [Option.bind_some, hrec]

end CounterexampleAndNonVacuity

/-! ## Section 6: Modulus-Transport Helpers & NIST P-256 Unconditional Equivalence -/

private def castZModToGF {p q : ℕ} [Fact p.Prime] (hq : p = q) (x : ZMod p) : Standards.GF q :=
  ⟨x.val, hq ▸ ZMod.val_lt x⟩

private def castCurve {p q : ℕ} [Fact p.Prime] [NeZero q] (hq : p = q) (a b : ZMod p) :
    Standards.Curve (.prime q) :=
  ⟨castZModToGF hq a, castZModToGF hq b⟩

private def castPointToStd {p q : ℕ} [Fact p.Prime] [NeZero q] {a b : ZMod p} (hq : p = q) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point → Standards.Point (.prime q)
  | 0 => none
  | .some x y _ => some (castZModToGF hq x, castZModToGF hq y)

section P256Equiv

/-- Exact prime modulus equality for NIST P-256 (`Cslib.Crypto.P256.p256P = Standards.Sp800186.P256.p`). -/
theorem p256P_eq_std : P256.p256P = Standards.Sp800186.P256.p :=
  P256.p256P_eq

/-- Exact basepoint order equality for NIST P-256. -/
theorem p256N_eq_std : P256.p256N = Standards.Sp800186.P256.n := rfl

/-- Exact cofactor-1 group order equality `#P256Point = P256.h * P256.n`. -/
theorem p256H_eq_std :
    Nat.card P256.P256Point = Standards.Sp800186.P256.h * Standards.Sp800186.P256.n := by
  rw [P256.natCard_P256Point, p256N_eq_std]
  simp [Standards.Sp800186.P256]

/-- Coordinate byte length `mlen (.prime P256.p) = 32` (SEC 1 §2.3.5). -/
theorem p256_mlen_eq : Standards.Sec1.mlen (.prime Standards.Sp800186.P256.p) = 32 := by
  decide +kernel

/-- Canonical prime-field isomorphism `P256.Fp256 → Standards.GF Standards.Sp800186.P256.p`. -/
def p256FieldToStd (x : P256.Fp256) : Standards.GF Standards.Sp800186.P256.p :=
  castZModToGF p256P_eq_std x

/-- Canonical point bridge `P256.P256Point → Standards.Point (.prime Standards.Sp800186.P256.p)`. -/
def p256PointToStd (P : P256.P256Point) :
    Standards.Point (.prime Standards.Sp800186.P256.p) :=
  castPointToStd p256P_eq_std P

private theorem p256_cast_curve_eq :
    ∀ (hp : P256.p256P = Standards.Sp800186.P256.p),
      castCurve hp P256.p256A P256.p256B = Standards.Sp800186.P256.toCurve := by
  intro hp
  have ha : P256.p256A.val = Standards.Sp800186.P256.a.val := by
    rw [← P256.natCast_p256ANat, ZMod.val_natCast_of_lt (by decide : P256.p256ANat < P256.p256P)]
    decide +kernel
  have hb : P256.p256B.val = Standards.Sp800186.P256.b.val := by
    rw [P256.p256B, ZMod.val_natCast_of_lt (by decide : P256.p256BNat < P256.p256P)]
    decide +kernel
  have hmk : ∀ (C₁ C₂ : Standards.Curve (.prime Standards.Sp800186.P256.p)),
      C₁.a = C₂.a → C₁.b = C₂.b → C₁ = C₂ := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
  exact hmk (castCurve hp P256.p256A P256.p256B) Standards.Sp800186.P256.toCurve
    (Standards.GF.ext ha) (Standards.GF.ext hb)

/-- P-256 curve coefficient `a` matches `Standards.Sp800186.P256.a`. -/
theorem p256A_eq_std : p256FieldToStd P256.p256A = Standards.Sp800186.P256.a :=
  congrArg Standards.Curve.a (p256_cast_curve_eq p256P_eq_std)

/-- P-256 curve coefficient `b` matches `Standards.Sp800186.P256.b`. -/
theorem p256B_eq_std : p256FieldToStd P256.p256B = Standards.Sp800186.P256.b :=
  congrArg Standards.Curve.b (p256_cast_curve_eq p256P_eq_std)

/-- P-256 basepoint `G` matches `Standards.Sp800186.P256.G`. -/
theorem p256G_eq_std : p256PointToStd P256.G = some Standards.Sp800186.P256.G := by
  simp only [p256PointToStd, castPointToStd, P256.G, Option.some.injEq]
  refine Prod.ext (Standards.GF.ext ?_) (Standards.GF.ext ?_)
  · simp only [castZModToGF, P256.Gx, ZMod.val_natCast_of_lt (by decide : P256.p256GxNat < P256.p256P)]
    decide +kernel
  · simp only [castZModToGF, P256.Gy, ZMod.val_natCast_of_lt (by decide : P256.p256GyNat < P256.p256P)]
    decide +kernel

/-- P-256 has no 2-torsion point (`y = 0`), because its group order `p256N` is odd. -/
theorem p256_no_two_torsion : ∀ x : P256.Fp256, x ^ 3 + P256.p256A * x + P256.p256B ≠ 0 := by
  intro x hx
  have hEq : P256.P256Affine.Equation x 0 := by
    rw [P256.P256Affine_equation_iff, P256.p256Cubic, hx, zero_pow (by decide : 2 ≠ 0)]
  have hns : P256.P256Affine.Nonsingular x 0 := (P256.P256Affine_nonsingular_iff x 0).mpr hEq
  let P : P256.P256Point := .some x 0 hns
  have hP0 : P ≠ 0 := by simp [P]
  have hneg : -P = P := by
    change -WeierstrassCurve.Affine.Point.some x 0 hns = WeierstrassCurve.Affine.Point.some x 0 hns
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr
      ⟨rfl, by simp [P256.P256Affine, P256.p256Curve, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.toAffine]⟩
  have h2 : 2 • P = 0 := by
    calc 2 • P = P + P := two_nsmul P
      _ = (-P) + P := by rw [hneg]
      _ = 0 := neg_add_cancel P
  have hdvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hne1 : addOrderOf P ≠ 1 := by
    intro h1
    exact hP0 (by simpa [h1] using addOrderOf_nsmul_eq_zero P)
  have hord2 : addOrderOf P = 2 := by
    have hpos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr ⟨2, by decide, h2⟩
    have hle : addOrderOf P ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hdvdN : 2 ∣ P256.p256N := hord2 ▸ addOrderOf_dvd_of_nsmul_eq_zero (P256.p256N_smul P)
  have hodd : ¬(2 ∣ P256.p256N) := by decide
  exact hodd hdvdN

private abbrev P256TransportStmt (q : ℕ) [NeZero q] (hq : P256.p256P = q)
    (C : Standards.Curve (.prime q)) : Prop :=
  (∀ P : P256.P256Point, C.OnCurve (castPointToStd hq P)) ∧
  (∀ P : P256.P256Point, castPointToStd hq (-P) = Standards.Curve.neg (castPointToStd hq P)) ∧
  (∀ P Q : P256.P256Point, castPointToStd hq (P + Q) = C.add (castPointToStd hq P) (castPointToStd hq Q)) ∧
  (∀ P Q : P256.P256Point, castPointToStd hq (P - Q) = C.sub (castPointToStd hq P) (castPointToStd hq Q)) ∧
  (∀ (k : ℕ) (P : P256.P256Point), castPointToStd hq (k • P) = C.mul k (castPointToStd hq P)) ∧
  (∀ P : P256.P256Point, cslibBytesToStd (P256.encodeUncompressed P) = Standards.Sec1.pointToOctets false (castPointToStd hq P)) ∧
  (∀ P : P256.P256Point, cslibBytesToStd (P256.encodeCompressed P) = Standards.Sec1.pointToOctets true (castPointToStd hq P)) ∧
  (∀ P : P256.P256Point, Option.map cslibBytesToStd (P256.encodeXCoord P) =
    (castPointToStd hq P).map (fun xy => (Standards.Sec1.elementToOctets (K := .prime q) xy.1).toList)) ∧
  (∀ bs : List Cslib.Crypto.Byte,
    Option.map (castPointToStd hq) (P256.decodeSEC1 bs) = Standards.Sec1.octetsToPoint C (cslibBytesToStd bs)) ∧
  (∀ x y : ℕ, P256.isElemSubgroup ((), P256.encRawPoint (some ⟨x, y⟩)) =
    Standards.Sp800186.partialValidation C (some (x, y))) ∧
  (∀ a : P256.Fp256,
    Standards.Sp800186.sqrt (p := q) (castZModToGF hq a) =
      if (P256.sqrtFp256 a) ^ 2 = a then
        some (castZModToGF hq (P256.sqrtFp256 a))
      else none) ∧
  (∀ Q : Standards.Point (.prime q), C.OnCurve Q → ∃ P : P256.P256Point, castPointToStd hq P = Q)

private theorem p256_transport_prop (q : ℕ) [NeZero q] (hq : P256.p256P = q)
    (hmlen_q : Standards.Sec1.mlen (.prime q) = 32)
    (C : Standards.Curve (.prime q))
    (hC : castCurve hq P256.p256A P256.p256B = C) :
    P256TransportStmt q hq C := by
  subst hq
  subst hC
  have hp2 : 2 < P256.p256P := by
    have := P256.p256P_mod_four
    omega
  have hmlen : (32 : ℕ) = Standards.Sec1.mlen (.prime P256.p256P) := hmlen_q.symm
  dsimp only [P256TransportStmt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P; exact pointToStd_onCurve (p := P256.p256P) P
  · intro P; exact pointToStd_neg (p := P256.p256P) P
  · intro P Q; exact pointToStd_add (p := P256.p256P) hp2 P Q
  · intro P Q; exact pointToStd_sub (p := P256.p256P) hp2 P Q
  · intro k P; exact pointToStd_nsmul (p := P256.p256P) hp2 k P
  · intro P
    have heq : P256.encodeUncompressed P = ShortWeierstrassSEC1.encodeUncompressed 32 P := by
      cases P <;> rfl
    rw [heq]
    exact encodeUncompressed_eq_pointToOctets (p := P256.p256P) hmlen P
  · intro P
    have heq : P256.encodeCompressed P = ShortWeierstrassSEC1.encodeCompressed 32 P := by
      cases P <;> rfl
    rw [heq]
    exact encodeCompressed_eq_pointToOctets (p := P256.p256P) hmlen P
  · intro P; exact encodeXCoord_eq_elementToOctets (p := P256.p256P) hmlen P
  · intro bs
    exact decodeSEC1_eq_octetsToPoint (p := P256.p256P) P256.p256P_mod_four
      P256.p256Curve_Δ_ne_zero hmlen p256_no_two_torsion bs
  · intro x y
    have h := isOnShortWeierstrassRaw_eq_partialValidation (p := P256.p256P)
      P256.p256ANat P256.p256BNat x y
    rw [P256.natCast_p256ANat] at h
    exact h
  · intro a
    exact sp800186_sqrt_eq_sqrt3Mod4 (p := P256.p256P) P256.p256P_mod_four a
  · intro Q hQ
    obtain ⟨P, hP⟩ := (pointEquivStd (p := P256.p256P) P256.p256Curve_Δ_ne_zero).surjective ⟨Q, hQ⟩
    exact ⟨P, congrArg Subtype.val hP⟩

private theorem p256_bundle :
    P256TransportStmt Standards.Sp800186.P256.p p256P_eq_std Standards.Sp800186.P256.toCurve :=
  p256_transport_prop Standards.Sp800186.P256.p p256P_eq_std p256_mlen_eq
    Standards.Sp800186.P256.toCurve (p256_cast_curve_eq p256P_eq_std)

/-- Every `P256Point` maps onto `Standards.Sp800186.P256.toCurve.OnCurve`. -/
theorem p256_pointToStd_onCurve (P : P256.P256Point) :
    Standards.Sp800186.P256.toCurve.OnCurve (p256PointToStd P) :=
  p256_bundle.1 P

/-- P-256 point negation matches `Standards.Curve.neg`. -/
theorem p256_neg_eq_std (P : P256.P256Point) :
    p256PointToStd (-P) = Standards.Curve.neg (p256PointToStd P) :=
  p256_bundle.2.1 P

/-- P-256 group addition matches `Standards.Sp800186.P256.add`. -/
theorem p256_add_eq_std (P Q : P256.P256Point) :
    p256PointToStd (P + Q) =
      Standards.Sp800186.P256.add (p256PointToStd P) (p256PointToStd Q) :=
  p256_bundle.2.2.1 P Q

/-- P-256 group subtraction matches `Standards.Sp800186.P256.sub`. -/
theorem p256_sub_eq_std (P Q : P256.P256Point) :
    p256PointToStd (P - Q) =
      Standards.Sp800186.P256.sub (p256PointToStd P) (p256PointToStd Q) :=
  p256_bundle.2.2.2.1 P Q

/-- P-256 scalar multiplication matches `Standards.Sp800186.P256.mul`. -/
theorem p256_nsmul_eq_std (k : ℕ) (P : P256.P256Point) :
    p256PointToStd (k • P) = Standards.Sp800186.P256.mul k (p256PointToStd P) :=
  p256_bundle.2.2.2.2.1 k P

/-- P-256 uncompressed SEC 1 encoding matches `Standards.Sec1.pointToOctets false` (unconditionally). -/
theorem p256_encodeUncompressed_eq_std (P : P256.P256Point) :
    cslibBytesToStd (P256.encodeUncompressed P) =
      Standards.Sec1.pointToOctets false (p256PointToStd P) :=
  p256_bundle.2.2.2.2.2.1 P

/-- P-256 compressed SEC 1 encoding matches `Standards.Sec1.pointToOctets true` (unconditionally). -/
theorem p256_encodeCompressed_eq_std (P : P256.P256Point) :
    cslibBytesToStd (P256.encodeCompressed P) =
      Standards.Sec1.pointToOctets true (p256PointToStd P) :=
  p256_bundle.2.2.2.2.2.2.1 P

/-- P-256 `encodeXCoord` matches `Standards.Sec1.elementToOctets` on finite points. -/
theorem p256_encodeXCoord_eq_std (P : P256.P256Point) :
    Option.map cslibBytesToStd (P256.encodeXCoord P) =
      (p256PointToStd P).map
        (fun xy => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P256.p) xy.1).toList) :=
  p256_bundle.2.2.2.2.2.2.2.1 P

/-- Unconditional equivalence of `P256.decodeSEC1` and `Standards.Sec1.octetsToPoint` (SEC 1 §2.3.4)
on EVERY byte string `bs`. -/
theorem p256_decodeSEC1_eq_octetsToPoint (bs : List Cslib.Crypto.Byte) :
    Option.map p256PointToStd (P256.decodeSEC1 bs) =
      Standards.Sec1.octetsToPoint Standards.Sp800186.P256.toCurve (cslibBytesToStd bs) :=
  p256_bundle.2.2.2.2.2.2.2.2.1 bs

/-- P-256 `sqrtFp256` matches `Standards.Sp800186.sqrt` (SP 800-186 App. E.3). -/
theorem p256_sqrtFp256_eq_std (a : P256.Fp256) :
    Standards.Sp800186.sqrt (p256FieldToStd a) =
      if (P256.sqrtFp256 a) ^ 2 = a then some (p256FieldToStd (P256.sqrtFp256 a)) else none :=
  p256_bundle.2.2.2.2.2.2.2.2.2.2.1 a

/-- `p256PointToStd` is a bijection from `P256Point` onto `Standards.Sp800186.P256.toCurve.OnCurve`. -/
theorem p256_pointToStd_bijective :
    Function.Bijective (fun P : P256.P256Point =>
      (⟨p256PointToStd P, p256_pointToStd_onCurve P⟩ :
        { Q : Standards.Point (.prime Standards.Sp800186.P256.p) //
          Standards.Sp800186.P256.toCurve.OnCurve Q })) := by
  refine ⟨fun P Q h => ?_, fun ⟨Q, hQ⟩ => ?_⟩
  · have hval := congrArg Subtype.val h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [p256PointToStd, castPointToStd] at hval
    | some x₁ y₁ _ =>
      cases Q with
      | zero => simp [p256PointToStd, castPointToStd] at hval
      | some x₂ y₂ _ =>
        have hpair := Option.some.inj hval
        have hx : x₁ = x₂ := ZMod.val_injective P256.p256P (congrArg (fun q => q.1.val) hpair)
        have hy : y₁ = y₂ := ZMod.val_injective P256.p256P (congrArg (fun q => q.2.val) hpair)
        subst hx; subst hy; rfl
  · obtain ⟨P, hP⟩ := p256_bundle.2.2.2.2.2.2.2.2.2.2.2 Q hQ
    exact ⟨P, Subtype.ext hP⟩

/-- On every finite raw point `(x, y)`, `P256.isElemSubgroup` agrees identically with
`Standards.Sp800186.partialValidation`, `Standards.Sp800186.fullValidation`,
`Standards.Sec1.validatePublicKey`, and `Standards.Sec1.partiallyValidatePublicKey`. -/
theorem p256_isElemSubgroup_eq_validation (x y : ℕ) :
    P256.isElemSubgroup ((), P256.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve (some (x, y)) ∧
      P256.isElemSubgroup ((), P256.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sp800186.fullValidation Standards.Sp800186.P256 (some (x, y)) ∧
      P256.isElemSubgroup ((), P256.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sec1.validatePublicKey Standards.Sp800186.P256 (some (x, y)) ∧
      P256.isElemSubgroup ((), P256.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sec1.partiallyValidatePublicKey Standards.Sp800186.P256 (some (x, y)) := by
  have hpart := p256_bundle.2.2.2.2.2.2.2.2.2.1 x y
  have hmul_of_onCurve : ∀ (hx : x < Standards.Sp800186.P256.p) (hy : y < Standards.Sp800186.P256.p),
      Standards.Sp800186.P256.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩)) →
      Standards.Sp800186.P256.mul Standards.Sp800186.P256.n (some (⟨x, hx⟩, ⟨y, hy⟩)) = none := by
    intro hx hy hc
    obtain ⟨P, hP⟩ := p256_bundle.2.2.2.2.2.2.2.2.2.2.2 (some (⟨x, hx⟩, ⟨y, hy⟩)) hc
    change p256PointToStd P = some (⟨x, hx⟩, ⟨y, hy⟩) at hP
    rw [← hP, ← p256N_eq_std, ← p256_nsmul_eq_std, P256.p256N_smul P]
    rfl
  refine ⟨hpart, ?_, ?_, ?_⟩
  · rw [hpart]
    unfold Standards.Sp800186.fullValidation
    simp only [Id.run, pure]
    by_cases hx : x < Standards.Sp800186.P256.p
    · by_cases hy : y < Standards.Sp800186.P256.p
      · by_cases hc : Standards.Sp800186.P256.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩))
        · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve (some (x, y)) = true := by
            simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
              Standards.GF.ofNat?, hx, hy, hc]
          have hfe :
              (Standards.Sp800186.integerToFieldElement (.prime Standards.Sp800186.P256.p) x,
               Standards.Sp800186.integerToFieldElement (.prime Standards.Sp800186.P256.p) y) =
                (⟨x, hx⟩, ⟨y, hy⟩) := by
            refine Prod.ext (Standards.GF.ext ?_) (Standards.GF.ext ?_)
            · simp [Standards.Sp800186.integerToFieldElement, Standards.mod, ← Int.natCast_emod,
                Nat.mod_eq_of_lt hx]
            · simp [Standards.Sp800186.integerToFieldElement, Standards.mod, ← Int.natCast_emod,
                Nat.mod_eq_of_lt hy]
          simp only [hp, Option.map_some, hfe, hmul_of_onCurve hx hy hc]
          decide
        · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve (some (x, y)) = false := by
            simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
              Standards.GF.ofNat?, hx, hy, hc]
          simp [hp]
      · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve (some (x, y)) = false := by
          simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
            Standards.GF.ofNat?, hx, hy]
        simp [hp]
    · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve (some (x, y)) = false := by
        simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
          Standards.GF.ofNat?, hx]
      simp [hp]
  · rw [hpart]
    unfold Standards.Sec1.validatePublicKey Standards.Sp800186.partialValidation
    simp only [Id.run, pure, Standards.Fq.ofNat?, Standards.GF.ofNat?]
    by_cases hx : x < Standards.Sp800186.P256.p
    · by_cases hy : y < Standards.Sp800186.P256.p
      · by_cases hc : Standards.Sp800186.P256.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩))
        · simp [hx, hy, hc, hmul_of_onCurve hx hy hc]
        · simp [hx, hy, hc]
      · simp [hx, hy]
    · simp [hx]
  · rw [hpart]
    unfold Standards.Sp800186.partialValidation Standards.Sec1.partiallyValidatePublicKey
    simp only [Id.run, pure, Standards.Fq.ofNat?, Standards.GF.ofNat?]
    by_cases hx : x < Standards.Sp800186.P256.p
    · by_cases hy : y < Standards.Sp800186.P256.p
      · by_cases hc : Standards.Sp800186.P256.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩)) <;>
          simp [hx, hy, hc]
      · simp [hx, hy]
    · simp [hx]

/-- Intentional distinction on infinity `none`: `P256.isElemSubgroup` tests subgroup membership
(which includes the identity `0`), whereas SP 800-186 App. D.1.1 and SEC 1 §3.2.2.1/§3.2.3.1
public-key validation reject infinity `O`. -/
theorem p256_isElemSubgroup_infinity_vs_validation :
    P256.isElemSubgroup ((), P256.encRawPoint none) = true ∧
      Standards.Sp800186.partialValidation Standards.Sp800186.P256.toCurve none = false ∧
      Standards.Sp800186.fullValidation Standards.Sp800186.P256 none = false ∧
      Standards.Sec1.validatePublicKey Standards.Sp800186.P256 none = false ∧
      Standards.Sec1.partiallyValidatePublicKey Standards.Sp800186.P256 none = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [P256.isElemSubgroup, isOnShortWeierstrassRaw, P256.encRawPoint,
    (ShortWeierstrassRaw.decRawPoint Decoder.nat).decode_enc, beq_self_eq_true, Bool.and_self]

/-- Executable P-256 `rawAdd` and `rawSmul` agree with `Standards.Sp800186.P256.add` and `.mul`. -/
theorem p256_rawAdd_and_rawSmul_eq_std (k : ℕ) (P Q : P256.P256Point) :
    (P256.rawAdd (P256.toRaw P) (P256.toRaw Q)).map (fun r =>
        (Standards.GF.ofNat Standards.Sp800186.P256.p r.x,
         Standards.GF.ofNat Standards.Sp800186.P256.p r.y)) =
      Standards.Sp800186.P256.add (p256PointToStd P) (p256PointToStd Q) ∧
    (P256.rawSmul k (P256.toRaw P)).map (fun r =>
        (Standards.GF.ofNat Standards.Sp800186.P256.p r.x,
         Standards.GF.ofNat Standards.Sp800186.P256.p r.y)) =
      Standards.Sp800186.P256.mul k (p256PointToStd P) := by
  have hraw : ∀ R : P256.P256Point,
      (P256.toRaw R).map (fun r =>
          (Standards.GF.ofNat Standards.Sp800186.P256.p r.x,
           Standards.GF.ofNat Standards.Sp800186.P256.p r.y)) = p256PointToStd R := by
    intro R
    cases R with
    | zero => rfl
    | some x y h =>
      simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.map_some, p256PointToStd,
        castPointToStd, castZModToGF, Option.some.injEq]
      exact Prod.ext
        (Standards.GF.ext (Nat.mod_eq_of_lt (p256P_eq_std ▸ ZMod.val_lt x)))
        (Standards.GF.ext (Nat.mod_eq_of_lt (p256P_eq_std ▸ ZMod.val_lt y)))
  exact ⟨by rw [P256.rawAdd_toRaw, hraw, p256_add_eq_std],
         by rw [P256.rawSmul_toRaw, hraw, p256_nsmul_eq_std]⟩

end P256Equiv

/-! ## Section 7: NIST P-384 Unconditional Equivalence (SP 800-186 §3.2.1.4 & SEC 1 §2.2.1/§2.3.3-2.3.4) -/

section P384Equiv

set_option exponentiation.threshold 512

/-- Exact prime modulus equality for NIST P-384 (`Cslib.Crypto.P384.p384P = Standards.Sp800186.P384.p`). -/
theorem p384P_eq_std : P384.p384P = Standards.Sp800186.P384.p :=
  P384.p384P_eq

/-- Exact basepoint order equality for NIST P-384. -/
theorem p384N_eq_std : P384.p384N = Standards.Sp800186.P384.n := rfl

/-- Exact cofactor-1 group order equality `#P384Point = P384.h * P384.n`. -/
theorem p384H_eq_std :
    Nat.card P384.P384Point = Standards.Sp800186.P384.h * Standards.Sp800186.P384.n := by
  rw [P384.natCard_P384Point, p384N_eq_std]
  simp [Standards.Sp800186.P384]

/-- Coordinate byte length `mlen (.prime P384.p) = 48` (SEC 1 §2.3.5). -/
theorem p384_mlen_eq : Standards.Sec1.mlen (.prime Standards.Sp800186.P384.p) = 48 := by
  have hp_def : Standards.Sp800186.P384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := rfl
  have h1 : 2 ^ 32 < 2 ^ 96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h2 : 2 ^ 128 + 2 ^ 96 + 2 ≤ 2 ^ 383 := by
    have ha : 2 ^ 128 ≤ 2 ^ 381 := Nat.pow_le_pow_right (by decide) (by decide)
    have hb : 2 ^ 96 ≤ 2 ^ 381 := Nat.pow_le_pow_right (by decide) (by decide)
    have hc : 2 ≤ 2 ^ 381 := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
    have hd : 2 ^ 383 = 4 * 2 ^ 381 := by rw [show (383 : ℕ) = 381 + 2 from rfl, pow_add]; ring
    omega
  have h384 : 2 ^ 384 = 2 * 2 ^ 383 := by rw [show (384 : ℕ) = 383 + 1 from rfl, pow_add]; ring
  have hgt1 : 1 < Standards.Sp800186.P384.p := by
    have : 2 ≤ 2 ^ 383 := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
    omega
  have hne : Standards.Sp800186.P384.p - 1 ≠ 0 := by omega
  have hge383 : 2 ^ 383 ≤ Standards.Sp800186.P384.p - 1 := by omega
  have hlt384 : Standards.Sp800186.P384.p - 1 < 2 ^ 384 := by omega
  have hlog_ge : 383 ≤ (Standards.Sp800186.P384.p - 1).log2 := (Nat.le_log2 hne).mpr hge383
  have hlog_lt : (Standards.Sp800186.P384.p - 1).log2 < 384 := (Nat.log2_lt hne).mpr hlt384
  have hclog : Standards.Sec1.clog2 Standards.Sp800186.P384.p = 384 := by
    unfold Standards.Sec1.clog2
    rw [ite_eq_right (by omega : ¬Standards.Sp800186.P384.p ≤ 1)]
    omega
  dsimp [Standards.Sec1.mlen, Standards.Fq.q]
  rw [hclog]
  decide

/-- Canonical prime-field isomorphism `P384.Fp384 → Standards.GF Standards.Sp800186.P384.p`. -/
def p384FieldToStd (x : P384.Fp384) : Standards.GF Standards.Sp800186.P384.p :=
  castZModToGF p384P_eq_std x

/-- Canonical point bridge `P384.P384Point → Standards.Point (.prime Standards.Sp800186.P384.p)`. -/
def p384PointToStd (P : P384.P384Point) :
    Standards.Point (.prime Standards.Sp800186.P384.p) :=
  castPointToStd p384P_eq_std P

private theorem p384_cast_curve_eq :
    ∀ (hp : P384.p384P = Standards.Sp800186.P384.p),
      castCurve hp P384.p384A P384.p384B = Standards.Sp800186.P384.toCurve := by
  intro hp
  have ha : P384.p384A.val = Standards.Sp800186.P384.a.val := by
    rw [← P384.natCast_p384ANat, ZMod.val_natCast_of_lt (by decide : P384.p384ANat < P384.p384P)]
    decide +kernel
  have hb : P384.p384B.val = Standards.Sp800186.P384.b.val := by
    rw [P384.p384B, ZMod.val_natCast_of_lt (by decide : P384.p384BNat < P384.p384P)]
    decide +kernel
  have hmk : ∀ (C₁ C₂ : Standards.Curve (.prime Standards.Sp800186.P384.p)),
      C₁.a = C₂.a → C₁.b = C₂.b → C₁ = C₂ := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
  exact hmk (castCurve hp P384.p384A P384.p384B) Standards.Sp800186.P384.toCurve
    (Standards.GF.ext ha) (Standards.GF.ext hb)

/-- P-384 curve coefficient `a` matches `Standards.Sp800186.P384.a`. -/
theorem p384A_eq_std : p384FieldToStd P384.p384A = Standards.Sp800186.P384.a :=
  congrArg Standards.Curve.a (p384_cast_curve_eq p384P_eq_std)

/-- P-384 curve coefficient `b` matches `Standards.Sp800186.P384.b`. -/
theorem p384B_eq_std : p384FieldToStd P384.p384B = Standards.Sp800186.P384.b :=
  congrArg Standards.Curve.b (p384_cast_curve_eq p384P_eq_std)

/-- P-384 basepoint `G` matches `Standards.Sp800186.P384.G`. -/
theorem p384G_eq_std : p384PointToStd P384.G = some Standards.Sp800186.P384.G := by
  simp only [p384PointToStd, castPointToStd, P384.G, Option.some.injEq]
  refine Prod.ext (Standards.GF.ext ?_) (Standards.GF.ext ?_)
  · simp only [castZModToGF, P384.Gx, ZMod.val_natCast_of_lt (by decide : P384.p384GxNat < P384.p384P)]
    decide +kernel
  · simp only [castZModToGF, P384.Gy, ZMod.val_natCast_of_lt (by decide : P384.p384GyNat < P384.p384P)]
    decide +kernel

/-- P-384 has no 2-torsion point (`y = 0`), because its group order `p384N` is odd. -/
theorem p384_no_two_torsion : ∀ x : P384.Fp384, x ^ 3 + P384.p384A * x + P384.p384B ≠ 0 := by
  intro x hx
  have hEq : P384.P384Affine.Equation x 0 := by
    rw [P384.P384Affine_equation_iff, P384.p384Cubic, hx, zero_pow (by decide : 2 ≠ 0)]
  have hns : P384.P384Affine.Nonsingular x 0 := (P384.P384Affine_nonsingular_iff x 0).mpr hEq
  let P : P384.P384Point := .some x 0 hns
  have hP0 : P ≠ 0 := by simp [P]
  have hneg : -P = P := by
    change -WeierstrassCurve.Affine.Point.some x 0 hns = WeierstrassCurve.Affine.Point.some x 0 hns
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr
      ⟨rfl, by simp [P384.P384Affine, P384.p384Curve, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.toAffine]⟩
  have h2 : 2 • P = 0 := by
    calc 2 • P = P + P := two_nsmul P
      _ = (-P) + P := by rw [hneg]
      _ = 0 := neg_add_cancel P
  have hdvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hne1 : addOrderOf P ≠ 1 := by
    intro h1
    exact hP0 (by simpa [h1] using addOrderOf_nsmul_eq_zero P)
  have hord2 : addOrderOf P = 2 := by
    have hpos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr ⟨2, by decide, h2⟩
    have hle : addOrderOf P ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hdvdN : 2 ∣ P384.p384N := hord2 ▸ addOrderOf_dvd_of_nsmul_eq_zero (P384.p384N_smul P)
  have hodd : ¬(2 ∣ P384.p384N) := by decide
  exact hodd hdvdN

private abbrev P384TransportStmt (q : ℕ) [NeZero q] (hq : P384.p384P = q)
    (C : Standards.Curve (.prime q)) : Prop :=
  (∀ P : P384.P384Point, C.OnCurve (castPointToStd hq P)) ∧
  (∀ P : P384.P384Point, castPointToStd hq (-P) = Standards.Curve.neg (castPointToStd hq P)) ∧
  (∀ P Q : P384.P384Point, castPointToStd hq (P + Q) = C.add (castPointToStd hq P) (castPointToStd hq Q)) ∧
  (∀ P Q : P384.P384Point, castPointToStd hq (P - Q) = C.sub (castPointToStd hq P) (castPointToStd hq Q)) ∧
  (∀ (k : ℕ) (P : P384.P384Point), castPointToStd hq (k • P) = C.mul k (castPointToStd hq P)) ∧
  (∀ P : P384.P384Point, cslibBytesToStd (P384.encodeUncompressed P) = Standards.Sec1.pointToOctets false (castPointToStd hq P)) ∧
  (∀ P : P384.P384Point, cslibBytesToStd (P384.encodeCompressed P) = Standards.Sec1.pointToOctets true (castPointToStd hq P)) ∧
  (∀ P : P384.P384Point, Option.map cslibBytesToStd (P384.encodeXCoord P) =
    (castPointToStd hq P).map (fun xy => (Standards.Sec1.elementToOctets (K := .prime q) xy.1).toList)) ∧
  (∀ bs : List Cslib.Crypto.Byte,
    Option.map (castPointToStd hq) (P384.decodeSEC1 bs) = Standards.Sec1.octetsToPoint C (cslibBytesToStd bs)) ∧
  (∀ x y : ℕ, P384.isElemSubgroup ((), P384.encRawPoint (some ⟨x, y⟩)) =
    Standards.Sp800186.partialValidation C (some (x, y))) ∧
  (∀ a : P384.Fp384,
    Standards.Sp800186.sqrt (p := q) (castZModToGF hq a) =
      if (P384.sqrtFp384 a) ^ 2 = a then
        some (castZModToGF hq (P384.sqrtFp384 a))
      else none) ∧
  (∀ Q : Standards.Point (.prime q), C.OnCurve Q → ∃ P : P384.P384Point, castPointToStd hq P = Q)

private theorem p384_transport_prop (q : ℕ) [NeZero q] (hq : P384.p384P = q)
    (hmlen_q : Standards.Sec1.mlen (.prime q) = 48)
    (C : Standards.Curve (.prime q))
    (hC : castCurve hq P384.p384A P384.p384B = C) :
    P384TransportStmt q hq C := by
  subst hq
  subst hC
  have hp2 : 2 < P384.p384P := by
    have := P384.p384P_mod_four
    omega
  have hmlen : (48 : ℕ) = Standards.Sec1.mlen (.prime P384.p384P) := hmlen_q.symm
  dsimp only [P384TransportStmt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P; exact pointToStd_onCurve (p := P384.p384P) P
  · intro P; exact pointToStd_neg (p := P384.p384P) P
  · intro P Q; exact pointToStd_add (p := P384.p384P) hp2 P Q
  · intro P Q; exact pointToStd_sub (p := P384.p384P) hp2 P Q
  · intro k P; exact pointToStd_nsmul (p := P384.p384P) hp2 k P
  · intro P; exact encodeUncompressed_eq_pointToOctets (p := P384.p384P) hmlen P
  · intro P; exact encodeCompressed_eq_pointToOctets (p := P384.p384P) hmlen P
  · intro P; exact encodeXCoord_eq_elementToOctets (p := P384.p384P) hmlen P
  · intro bs
    exact decodeSEC1_eq_octetsToPoint (p := P384.p384P) P384.p384P_mod_four
      P384.p384Curve_Δ_ne_zero hmlen p384_no_two_torsion bs
  · intro x y
    have h := isOnShortWeierstrassRaw_eq_partialValidation (p := P384.p384P)
      P384.p384ANat P384.p384BNat x y
    rw [P384.natCast_p384ANat] at h
    exact h
  · intro a
    exact sp800186_sqrt_eq_sqrt3Mod4 (p := P384.p384P) P384.p384P_mod_four a
  · intro Q hQ
    obtain ⟨P, hP⟩ := (pointEquivStd (p := P384.p384P) P384.p384Curve_Δ_ne_zero).surjective ⟨Q, hQ⟩
    exact ⟨P, congrArg Subtype.val hP⟩

private theorem p384_bundle :
    P384TransportStmt Standards.Sp800186.P384.p p384P_eq_std Standards.Sp800186.P384.toCurve :=
  p384_transport_prop Standards.Sp800186.P384.p p384P_eq_std p384_mlen_eq
    Standards.Sp800186.P384.toCurve (p384_cast_curve_eq p384P_eq_std)

/-- Every `P384Point` maps onto `Standards.Sp800186.P384.toCurve.OnCurve`. -/
theorem p384_pointToStd_onCurve (P : P384.P384Point) :
    Standards.Sp800186.P384.toCurve.OnCurve (p384PointToStd P) :=
  p384_bundle.1 P

/-- P-384 point negation matches `Standards.Curve.neg`. -/
theorem p384_neg_eq_std (P : P384.P384Point) :
    p384PointToStd (-P) = Standards.Curve.neg (p384PointToStd P) :=
  p384_bundle.2.1 P

/-- P-384 group addition matches `Standards.Sp800186.P384.add`. -/
theorem p384_add_eq_std (P Q : P384.P384Point) :
    p384PointToStd (P + Q) =
      Standards.Sp800186.P384.add (p384PointToStd P) (p384PointToStd Q) :=
  p384_bundle.2.2.1 P Q

/-- P-384 group subtraction matches `Standards.Sp800186.P384.sub`. -/
theorem p384_sub_eq_std (P Q : P384.P384Point) :
    p384PointToStd (P - Q) =
      Standards.Sp800186.P384.sub (p384PointToStd P) (p384PointToStd Q) :=
  p384_bundle.2.2.2.1 P Q

/-- P-384 scalar multiplication matches `Standards.Sp800186.P384.mul`. -/
theorem p384_nsmul_eq_std (k : ℕ) (P : P384.P384Point) :
    p384PointToStd (k • P) = Standards.Sp800186.P384.mul k (p384PointToStd P) :=
  p384_bundle.2.2.2.2.1 k P

/-- P-384 uncompressed SEC 1 encoding matches `Standards.Sec1.pointToOctets false` (unconditionally). -/
theorem p384_encodeUncompressed_eq_std (P : P384.P384Point) :
    cslibBytesToStd (P384.encodeUncompressed P) =
      Standards.Sec1.pointToOctets false (p384PointToStd P) :=
  p384_bundle.2.2.2.2.2.1 P

/-- P-384 compressed SEC 1 encoding matches `Standards.Sec1.pointToOctets true` (unconditionally). -/
theorem p384_encodeCompressed_eq_std (P : P384.P384Point) :
    cslibBytesToStd (P384.encodeCompressed P) =
      Standards.Sec1.pointToOctets true (p384PointToStd P) :=
  p384_bundle.2.2.2.2.2.2.1 P

/-- P-384 `encodeXCoord` matches `Standards.Sec1.elementToOctets` on finite points. -/
theorem p384_encodeXCoord_eq_std (P : P384.P384Point) :
    Option.map cslibBytesToStd (P384.encodeXCoord P) =
      (p384PointToStd P).map
        (fun xy => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P384.p) xy.1).toList) :=
  p384_bundle.2.2.2.2.2.2.2.1 P

/-- Unconditional equivalence of `P384.decodeSEC1` and `Standards.Sec1.octetsToPoint` (SEC 1 §2.3.4)
on EVERY byte string `bs`. -/
theorem p384_decodeSEC1_eq_octetsToPoint (bs : List Cslib.Crypto.Byte) :
    Option.map p384PointToStd (P384.decodeSEC1 bs) =
      Standards.Sec1.octetsToPoint Standards.Sp800186.P384.toCurve (cslibBytesToStd bs) :=
  p384_bundle.2.2.2.2.2.2.2.2.1 bs

/-- P-384 `sqrtFp384` matches `Standards.Sp800186.sqrt` (SP 800-186 App. E.3). -/
theorem p384_sqrtFp384_eq_std (a : P384.Fp384) :
    Standards.Sp800186.sqrt (p384FieldToStd a) =
      if (P384.sqrtFp384 a) ^ 2 = a then some (p384FieldToStd (P384.sqrtFp384 a)) else none :=
  p384_bundle.2.2.2.2.2.2.2.2.2.2.1 a

/-- `p384PointToStd` is a bijection from `P384Point` onto `Standards.Sp800186.P384.toCurve.OnCurve`. -/
theorem p384_pointToStd_bijective :
    Function.Bijective (fun P : P384.P384Point =>
      (⟨p384PointToStd P, p384_pointToStd_onCurve P⟩ :
        { Q : Standards.Point (.prime Standards.Sp800186.P384.p) //
          Standards.Sp800186.P384.toCurve.OnCurve Q })) := by
  refine ⟨fun P Q h => ?_, fun ⟨Q, hQ⟩ => ?_⟩
  · have hval := congrArg Subtype.val h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [p384PointToStd, castPointToStd] at hval
    | some x₁ y₁ _ =>
      cases Q with
      | zero => simp [p384PointToStd, castPointToStd] at hval
      | some x₂ y₂ _ =>
        have hpair := Option.some.inj hval
        have hx : x₁ = x₂ := ZMod.val_injective P384.p384P (congrArg (fun q => q.1.val) hpair)
        have hy : y₁ = y₂ := ZMod.val_injective P384.p384P (congrArg (fun q => q.2.val) hpair)
        subst hx; subst hy; rfl
  · obtain ⟨P, hP⟩ := p384_bundle.2.2.2.2.2.2.2.2.2.2.2 Q hQ
    exact ⟨P, Subtype.ext hP⟩

/-- On every finite raw point `(x, y)`, `P384.isElemSubgroup` agrees identically with
`Standards.Sp800186.partialValidation`, `Standards.Sp800186.fullValidation`,
`Standards.Sec1.validatePublicKey`, and `Standards.Sec1.partiallyValidatePublicKey`. -/
theorem p384_isElemSubgroup_eq_validation (x y : ℕ) :
    P384.isElemSubgroup ((), P384.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve (some (x, y)) ∧
      P384.isElemSubgroup ((), P384.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sp800186.fullValidation Standards.Sp800186.P384 (some (x, y)) ∧
      P384.isElemSubgroup ((), P384.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sec1.validatePublicKey Standards.Sp800186.P384 (some (x, y)) ∧
      P384.isElemSubgroup ((), P384.encRawPoint (some ⟨x, y⟩)) =
        Standards.Sec1.partiallyValidatePublicKey Standards.Sp800186.P384 (some (x, y)) := by
  have hpart := p384_bundle.2.2.2.2.2.2.2.2.2.1 x y
  have hmul_of_onCurve : ∀ (hx : x < Standards.Sp800186.P384.p) (hy : y < Standards.Sp800186.P384.p),
      Standards.Sp800186.P384.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩)) →
      Standards.Sp800186.P384.mul Standards.Sp800186.P384.n (some (⟨x, hx⟩, ⟨y, hy⟩)) = none := by
    intro hx hy hc
    obtain ⟨P, hP⟩ := p384_bundle.2.2.2.2.2.2.2.2.2.2.2 (some (⟨x, hx⟩, ⟨y, hy⟩)) hc
    change p384PointToStd P = some (⟨x, hx⟩, ⟨y, hy⟩) at hP
    rw [← hP, ← p384N_eq_std, ← p384_nsmul_eq_std, P384.p384N_smul P]
    rfl
  refine ⟨hpart, ?_, ?_, ?_⟩
  · rw [hpart]
    unfold Standards.Sp800186.fullValidation
    simp only [Id.run, pure]
    by_cases hx : x < Standards.Sp800186.P384.p
    · by_cases hy : y < Standards.Sp800186.P384.p
      · by_cases hc : Standards.Sp800186.P384.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩))
        · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve (some (x, y)) = true := by
            simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
              Standards.GF.ofNat?, hx, hy, hc]
          have hfe :
              (Standards.Sp800186.integerToFieldElement (.prime Standards.Sp800186.P384.p) x,
               Standards.Sp800186.integerToFieldElement (.prime Standards.Sp800186.P384.p) y) =
                (⟨x, hx⟩, ⟨y, hy⟩) := by
            refine Prod.ext (Standards.GF.ext ?_) (Standards.GF.ext ?_)
            · simp [Standards.Sp800186.integerToFieldElement, Standards.mod, ← Int.natCast_emod,
                Nat.mod_eq_of_lt hx]
            · simp [Standards.Sp800186.integerToFieldElement, Standards.mod, ← Int.natCast_emod,
                Nat.mod_eq_of_lt hy]
          simp only [hp, Option.map_some, hfe, hmul_of_onCurve hx hy hc]
          decide
        · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve (some (x, y)) = false := by
            simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
              Standards.GF.ofNat?, hx, hy, hc]
          simp [hp]
      · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve (some (x, y)) = false := by
          simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
            Standards.GF.ofNat?, hx, hy]
        simp [hp]
    · have hp : Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve (some (x, y)) = false := by
        simp [Standards.Sp800186.partialValidation, Id.run, pure, Standards.Fq.ofNat?,
          Standards.GF.ofNat?, hx]
      simp [hp]
  · rw [hpart]
    unfold Standards.Sec1.validatePublicKey Standards.Sp800186.partialValidation
    simp only [Id.run, pure, Standards.Fq.ofNat?, Standards.GF.ofNat?]
    by_cases hx : x < Standards.Sp800186.P384.p
    · by_cases hy : y < Standards.Sp800186.P384.p
      · by_cases hc : Standards.Sp800186.P384.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩))
        · simp [hx, hy, hc, hmul_of_onCurve hx hy hc]
        · simp [hx, hy, hc]
      · simp [hx, hy]
    · simp [hx]
  · rw [hpart]
    unfold Standards.Sp800186.partialValidation Standards.Sec1.partiallyValidatePublicKey
    simp only [Id.run, pure, Standards.Fq.ofNat?, Standards.GF.ofNat?]
    by_cases hx : x < Standards.Sp800186.P384.p
    · by_cases hy : y < Standards.Sp800186.P384.p
      · by_cases hc : Standards.Sp800186.P384.toCurve.OnCurve (some (⟨x, hx⟩, ⟨y, hy⟩)) <;>
          simp [hx, hy, hc]
      · simp [hx, hy]
    · simp [hx]

/-- Intentional distinction on infinity `none` for P-384 (same as P-256). -/
theorem p384_isElemSubgroup_infinity_vs_validation :
    P384.isElemSubgroup ((), P384.encRawPoint none) = true ∧
      Standards.Sp800186.partialValidation Standards.Sp800186.P384.toCurve none = false ∧
      Standards.Sp800186.fullValidation Standards.Sp800186.P384 none = false ∧
      Standards.Sec1.validatePublicKey Standards.Sp800186.P384 none = false ∧
      Standards.Sec1.partiallyValidatePublicKey Standards.Sp800186.P384 none = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [P384.isElemSubgroup, isOnShortWeierstrassRaw, P384.encRawPoint,
    (ShortWeierstrassRaw.decRawPoint Decoder.nat).decode_enc, beq_self_eq_true, Bool.and_self]

/-- Executable P-384 `rawAdd` and `rawSmul` agree with `Standards.Sp800186.P384.add` and `.mul`. -/
theorem p384_rawAdd_and_rawSmul_eq_std (k : ℕ) (P Q : P384.P384Point) :
    (P384.rawAdd (P384.toRaw P) (P384.toRaw Q)).map (fun r =>
        (Standards.GF.ofNat Standards.Sp800186.P384.p r.x,
         Standards.GF.ofNat Standards.Sp800186.P384.p r.y)) =
      Standards.Sp800186.P384.add (p384PointToStd P) (p384PointToStd Q) ∧
    (P384.rawSmul k (P384.toRaw P)).map (fun r =>
        (Standards.GF.ofNat Standards.Sp800186.P384.p r.x,
         Standards.GF.ofNat Standards.Sp800186.P384.p r.y)) =
      Standards.Sp800186.P384.mul k (p384PointToStd P) := by
  have hraw : ∀ R : P384.P384Point,
      (P384.toRaw R).map (fun r =>
          (Standards.GF.ofNat Standards.Sp800186.P384.p r.x,
           Standards.GF.ofNat Standards.Sp800186.P384.p r.y)) = p384PointToStd R := by
    intro R
    cases R with
    | zero => rfl
    | some x y h =>
      simp only [P384.toRaw, ShortWeierstrassRaw.toRaw_some, Option.map_some, p384PointToStd,
        castPointToStd, castZModToGF, Option.some.injEq]
      exact Prod.ext
        (Standards.GF.ext (Nat.mod_eq_of_lt (p384P_eq_std ▸ ZMod.val_lt x)))
        (Standards.GF.ext (Nat.mod_eq_of_lt (p384P_eq_std ▸ ZMod.val_lt y)))
  exact ⟨by rw [P384.rawAdd_toRaw, hraw, p384_add_eq_std],
         by rw [P384.rawSmul_toRaw, hraw, p384_nsmul_eq_std]⟩

end P384Equiv

/-! ## Section 8: Nominal-Group Adapters (`P256Group`, `P384Group`) vs SEC 1 §3.2.1 / §3.3.1-3.3.2 -/

section NominalGroupSEC1Equiv

set_option exponentiation.threshold 512

/-- `p256NominalGroup.publicKey` matches uncompressed SEC 1 encoding of `Standards.Sec1.generateKeyPair`
(SEC 1 §3.2.1). -/
theorem p256NominalGroup_publicKey_eq_std
    (d : Standards.Sec1.Interval Standards.Sp800186.P256.n) :
    cslibBytesToStd (p256NominalGroup.publicKey (d.val : ZMod P256.p256N)) =
      Standards.Sec1.pointToOctets false
        (Standards.Sec1.generateKeyPair Standards.Sp800186.P256 d).Q := by
  simp only [NominalGroup.publicKey, p256NominalGroup, Standards.Sec1.generateKeyPair]
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
  change cslibBytesToStd (P256.encodeUncompressed (d.val • P256.G)) = _
  rw [p256_encodeUncompressed_eq_std, p256_nsmul_eq_std, p256G_eq_std]

/-- `deserializeP256Element` is the strict 65-byte uncompressed (`0x04`) restriction of
`Standards.Sec1.octetsToPoint` on P-256 (rejecting `[0x00]` and 33-byte compressed encodings). -/
theorem deserializeP256Element_eq_octetsToPoint (bs : List Cslib.Crypto.Byte) :
    Option.map (fun e => p256PointToStd e.val) (deserializeP256Element bs) =
      if bs.length = 65 ∧ bs.head? = some 0x04 then
        Standards.Sec1.octetsToPoint Standards.Sp800186.P256.toCurve (cslibBytesToStd bs)
      else none := by
  unfold deserializeP256Element deserializeUncompressedSubgroup
  by_cases hcond : bs.length = 65 ∧ bs.head? = some 0x04
  · have hbool : (bs.length == 2 * 32 + 1 && bs.head? == some 0x04) = true := by
      simp [hcond.1, hcond.2]
    rw [hbool]
    simp only [↓reduceIte, hcond, and_self]
    rw [← p256_decodeSEC1_eq_octetsToPoint bs]
    dsimp only [P256.decodeSEC1]
    cases hdec : ShortWeierstrassSEC1.decodeSEC1 (p := P256.p256P) (a := P256.p256A)
        (b := P256.p256B) 32 bs with
    | none => rfl
    | some P =>
      have hne0 : P ≠ 0 := by
        intro h0
        subst h0
        cases bs with
        | nil => simp at hcond
        | cons tag rest =>
          have htag : tag = 0x04 := Option.some.inj hcond.2
          subst htag
          have hlen : rest.length = 64 := by simpa using hcond.1
          simp [ShortWeierstrassSEC1.decodeSEC1, hlen] at hdec
      simp [hne0]
      rfl
  · have hbool : (bs.length == 2 * 32 + 1 && bs.head? == some 0x04) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      by_cases h1 : bs.length = 65
      · exact Or.inr fun h2 => hcond ⟨h1, h2⟩
      · exact Or.inl h1
    rw [hbool]
    simp only [Bool.false_eq_true, ↓reduceIte, hcond]
    rfl

/-- `p256NominalGroup.dhSharedSecret` on any serialized peer public key matches both
`Standards.Sec1.DH` (SEC 1 §3.3.1) and `Standards.Sec1.cofactorDH` (SEC 1 §3.3.2, cofactor `h = 1`)
encoded via `Standards.Sec1.elementToOctets` (SEC 1 §2.3.5). -/
theorem p256NominalGroup_dhSharedSecret_eq_std
    (e : P256.P256Subgroup) (he : e ≠ 0)
    (d : Standards.Sec1.Interval Standards.Sp800186.P256.n) :
    Option.map cslibBytesToStd
        (p256NominalGroup.dhSharedSecret (p256NominalGroup.serializeElement e)
          (d.val : ZMod P256.p256N)) =
      (Standards.Sec1.DH Standards.Sp800186.P256 d (p256PointToStd e.val)).map
        (fun xP => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P256.p) xP).toList) ∧
    Option.map cslibBytesToStd
        (p256NominalGroup.dhSharedSecret (p256NominalGroup.serializeElement e)
          (d.val : ZMod P256.p256N)) =
      (Standards.Sec1.cofactorDH Standards.Sp800186.P256 d (p256PointToStd e.val)).map
        (fun xP => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P256.p) xP).toList) := by
  have hdes : p256NominalGroup.deserializeElement (p256NominalGroup.serializeElement e) = some e :=
    p256NominalGroup_lawful.deserialize_serialize e he
  have hmain :
      Option.map cslibBytesToStd
          (p256NominalGroup.dhSharedSecret (p256NominalGroup.serializeElement e)
            (d.val : ZMod P256.p256N)) =
        (Standards.Sp800186.P256.mul d.val (p256PointToStd e.val)).map
          (fun xy => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P256.p) xy.1).toList) := by
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, hdes, Option.map_some,
      Option.bind_some]
    change Option.map cslibBytesToStd (P256.encodeXCoord ((d.val : ZMod P256.p256N) • e).val) = _
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul, p256_encodeXCoord_eq_std, p256_nsmul_eq_std]
  refine ⟨?_, ?_⟩
  · rw [hmain]
    simp only [Standards.Sec1.DH, bind, Option.bind, pure]
    cases Standards.Sp800186.P256.mul d.val (p256PointToStd e.val) <;> rfl
  · rw [hmain]
    simp only [Standards.Sec1.cofactorDH, bind, Option.bind, pure]
    have hh : Standards.Sp800186.P256.h * d.val = d.val := by
      simp [Standards.Sp800186.P256]
    rw [hh]
    cases Standards.Sp800186.P256.mul d.val (p256PointToStd e.val) <;> rfl

/-- `p384NominalGroup.publicKey` matches uncompressed SEC 1 encoding of `Standards.Sec1.generateKeyPair`
(SEC 1 §3.2.1). -/
theorem p384NominalGroup_publicKey_eq_std
    (d : Standards.Sec1.Interval Standards.Sp800186.P384.n) :
    cslibBytesToStd (p384NominalGroup.publicKey (d.val : ZMod P384.p384N)) =
      Standards.Sec1.pointToOctets false
        (Standards.Sec1.generateKeyPair Standards.Sp800186.P384 d).Q := by
  simp only [NominalGroup.publicKey, p384NominalGroup, Standards.Sec1.generateKeyPair]
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
  change cslibBytesToStd (P384.encodeUncompressed (d.val • P384.G)) = _
  rw [p384_encodeUncompressed_eq_std, p384_nsmul_eq_std, p384G_eq_std]

/-- `deserializeP384Element` is the strict 97-byte uncompressed (`0x04`) restriction of
`Standards.Sec1.octetsToPoint` on P-384 (rejecting `[0x00]` and 49-byte compressed encodings). -/
theorem deserializeP384Element_eq_octetsToPoint (bs : List Cslib.Crypto.Byte) :
    Option.map (fun e => p384PointToStd e.val) (deserializeP384Element bs) =
      if bs.length = 97 ∧ bs.head? = some 0x04 then
        Standards.Sec1.octetsToPoint Standards.Sp800186.P384.toCurve (cslibBytesToStd bs)
      else none := by
  unfold deserializeP384Element deserializeUncompressedSubgroup
  by_cases hcond : bs.length = 97 ∧ bs.head? = some 0x04
  · have hbool : (bs.length == 2 * 48 + 1 && bs.head? == some 0x04) = true := by
      simp [hcond.1, hcond.2]
    rw [hbool]
    simp only [↓reduceIte, hcond, and_self]
    rw [← p384_decodeSEC1_eq_octetsToPoint bs]
    dsimp only [P384.decodeSEC1]
    cases hdec : ShortWeierstrassSEC1.decodeSEC1 (p := P384.p384P) (a := P384.p384A)
        (b := P384.p384B) 48 bs with
    | none => rfl
    | some P =>
      have hne0 : P ≠ 0 := by
        intro h0
        subst h0
        cases bs with
        | nil => simp at hcond
        | cons tag rest =>
          have htag : tag = 0x04 := Option.some.inj hcond.2
          subst htag
          have hlen : rest.length = 96 := by simpa using hcond.1
          simp [ShortWeierstrassSEC1.decodeSEC1, hlen] at hdec
      simp [hne0]
      rfl
  · have hbool : (bs.length == 2 * 48 + 1 && bs.head? == some 0x04) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      by_cases h1 : bs.length = 97
      · exact Or.inr fun h2 => hcond ⟨h1, h2⟩
      · exact Or.inl h1
    rw [hbool]
    simp only [Bool.false_eq_true, ↓reduceIte, hcond]
    rfl

/-- `p384NominalGroup.dhSharedSecret` on any serialized peer public key matches both
`Standards.Sec1.DH` (SEC 1 §3.3.1) and `Standards.Sec1.cofactorDH` (SEC 1 §3.3.2, cofactor `h = 1`)
encoded via `Standards.Sec1.elementToOctets` (SEC 1 §2.3.5). -/
theorem p384NominalGroup_dhSharedSecret_eq_std
    (e : P384.P384Subgroup) (he : e ≠ 0)
    (d : Standards.Sec1.Interval Standards.Sp800186.P384.n) :
    Option.map cslibBytesToStd
        (p384NominalGroup.dhSharedSecret (p384NominalGroup.serializeElement e)
          (d.val : ZMod P384.p384N)) =
      (Standards.Sec1.DH Standards.Sp800186.P384 d (p384PointToStd e.val)).map
        (fun xP => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P384.p) xP).toList) ∧
    Option.map cslibBytesToStd
        (p384NominalGroup.dhSharedSecret (p384NominalGroup.serializeElement e)
          (d.val : ZMod P384.p384N)) =
      (Standards.Sec1.cofactorDH Standards.Sp800186.P384 d (p384PointToStd e.val)).map
        (fun xP => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P384.p) xP).toList) := by
  have hdes : p384NominalGroup.deserializeElement (p384NominalGroup.serializeElement e) = some e :=
    p384NominalGroup_lawful.deserialize_serialize e he
  have hmain :
      Option.map cslibBytesToStd
          (p384NominalGroup.dhSharedSecret (p384NominalGroup.serializeElement e)
            (d.val : ZMod P384.p384N)) =
        (Standards.Sp800186.P384.mul d.val (p384PointToStd e.val)).map
          (fun xy => (Standards.Sec1.elementToOctets (K := .prime Standards.Sp800186.P384.p) xy.1).toList) := by
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, hdes, Option.map_some,
      Option.bind_some]
    change Option.map cslibBytesToStd (P384.encodeXCoord ((d.val : ZMod P384.p384N) • e).val) = _
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul, p384_encodeXCoord_eq_std, p384_nsmul_eq_std]
  refine ⟨?_, ?_⟩
  · rw [hmain]
    simp only [Standards.Sec1.DH, bind, Option.bind, pure]
    cases Standards.Sp800186.P384.mul d.val (p384PointToStd e.val) <;> rfl
  · rw [hmain]
    simp only [Standards.Sec1.cofactorDH, bind, Option.bind, pure]
    have hh : Standards.Sp800186.P384.h * d.val = d.val := by
      simp [Standards.Sp800186.P384]
    rw [hh]
    cases Standards.Sp800186.P384.mul d.val (p384PointToStd e.val) <;> rfl

end NominalGroupSEC1Equiv

end SpecEquiv.Sp800186Sec1Curves
