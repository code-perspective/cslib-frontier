/-
Equivalence proofs for NIST FIPS 186-5 (Sections 5, 6, Appendix B.1: abstract/algebraic ECDSA,
NIST P-256 and P-384 instantiations, Lindell 2P ECDSA chaining, and RSA signing primitives) and
RFC 9474 (Sections 3 and 4: RSA Blind Signatures algebraic core) between:
  - `CslibFrontier/Crypto/Protocols/Threshold/LindellECDSA.lean`
  - `CslibFrontier/Crypto/Protocols/Threshold/ThresholdECDSA.lean`
  - `CslibFrontier/Crypto/Primitives/Curves/P256.lean`
  - `CslibFrontier/Crypto/Primitives/Curves/P384.lean`
  - `CslibFrontier/Crypto/Computational/RSASignature.lean`
  - `CslibFrontier/Crypto/Protocols/ChaumBlindRSA.lean`
  - `CslibFrontier/Crypto/Computational/ChaumBlindRSA/Scheme.lean`
and the reference formalizations `Standards.Fips186`, `Standards.Rfc8017`, `Standards.Rfc9474`
(Copyright (c) 2026 Anthropic PBC, MIT OR CC0-1.0, commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Scheme
import CslibFrontier.Crypto.Computational.RSASignature
import CslibFrontier.Crypto.Computational.RSASignatureAttacks
import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Primitives.Curves.P384
import CslibFrontier.Crypto.Protocols.ChaumBlindRSA
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import SpecEquiv.Basic
import Standards.Field.Lemmas
import Standards.Fips186
import Standards.Fips186.Requirements
import Standards.Rfc8017
import Standards.Rfc9474
import Standards.Sp800186

namespace SpecEquiv.Fips186Rfc9474Abstract

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.Threshold
open Cslib.Probability
open Turing.MultiTapeTM
open SpecEquiv
open scoped Standards

/-! ## Section 1: Modular Inversion Bridge (FIPS 186-5 Appendix B.1 & RFC 9474 Section 3) -/

section InverseBridge

private theorem coprime_mod_left_iff {r n : ℕ} : Nat.Coprime (r % n) n ↔ Nat.Coprime r n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

private theorem inverse_repeat_spec (z a : ℕ) (i j : ℕ) (y₂ y₁ : ℤ) (hj : 0 < j)
    (hgcd : Nat.gcd i j = Nat.gcd a z)
    (h2 : ∃ x₂ : ℤ, x₂ * (a : ℤ) + y₂ * (z : ℤ) = (i : ℤ))
    (h1 : ∃ x₁ : ℤ, x₁ * (a : ℤ) + y₁ * (z : ℤ) = (j : ℤ)) :
    let res := Standards.Fips186.inverse.repeat i j y₂ y₁ hj
    res.1 = Nat.gcd a z ∧ ∃ x : ℤ, x * (a : ℤ) + res.2 * (z : ℤ) = (res.1 : ℤ) := by
  unfold Standards.Fips186.inverse.repeat
  dsimp only
  have hrem_eq : i - j * (i / j) = i % j := by
    have hdiv := Nat.div_add_mod i j
    omega
  split_ifs with hrem
  · have hgcd' : Nat.gcd j (i - j * (i / j)) = Nat.gcd a z := by
      rw [hrem_eq, Nat.gcd_comm j (i % j), ← Nat.gcd_rec, Nat.gcd_comm, hgcd]
    rcases h2 with ⟨x₂, hx₂⟩
    rcases h1 with ⟨x₁, hx₁⟩
    have h1' : ∃ x : ℤ, x * (a : ℤ) + (y₂ - y₁ * ↑(i / j)) * (z : ℤ) = ↑(i - j * (i / j)) := by
      refine ⟨x₂ - x₁ * ↑(i / j), ?_⟩
      have hle : j * (i / j) ≤ i := Nat.mul_div_le i j
      have hcast : (↑(i - j * (i / j)) : ℤ) = (i : ℤ) - (j : ℤ) * ↑(i / j) := by
        rw [Nat.cast_sub hle, Nat.cast_mul]
      rw [hcast]
      calc (x₂ - x₁ * ↑(i / j)) * ↑a + (y₂ - y₁ * ↑(i / j)) * ↑z
          = (x₂ * ↑a + y₂ * ↑z) - (x₁ * ↑a + y₁ * ↑z) * ↑(i / j) := by ring
        _ = ↑i - ↑j * ↑(i / j) := by rw [hx₂, hx₁]
    exact inverse_repeat_spec z a j (i - j * (i / j)) y₁ (y₂ - y₁ * ↑(i / j)) hrem hgcd'
      ⟨x₁, hx₁⟩ h1'
  · have hmod0 : i % j = 0 := by omega
    have hj_eq : j = Nat.gcd a z := by
      have hdvd : j ∣ i := Nat.dvd_of_mod_eq_zero hmod0
      rw [← hgcd, Nat.gcd_eq_right hdvd]
    exact ⟨hj_eq, h1⟩
termination_by j
decreasing_by
  have := Nat.mod_lt i hj
  rw [Nat.mod_def] at this
  exact this

private theorem mod_val_natCast_zmod (y : ℤ) (a : ℕ) [NeZero a] :
    ((Standards.mod y a).val : ZMod a) = (y : ZMod a) := by
  have ha : 0 < (a : ℤ) := Int.natCast_pos.mpr (NeZero.pos a)
  have hnn : 0 ≤ y % (a : ℤ) := Int.emod_nonneg y ha.ne'
  rw [Standards.val_mod]
  have hcast : (((y % (a : ℤ)).toNat : ℕ) : ℤ) = y % (a : ℤ) := Int.toNat_of_nonneg hnn
  rw [← Int.cast_natCast (R := ZMod a), hcast]
  have hdiv : y % (a : ℤ) + (a : ℤ) * (y / (a : ℤ)) = y := Int.emod_add_mul_ediv y (a : ℤ)
  have h := congrArg (Int.cast (R := ZMod a)) hdiv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at h
  exact h

private theorem mod_nat_val (x n : ℕ) [NeZero n] :
    (Standards.mod (x : ℤ) n).val = x % n := by
  rw [Standards.val_mod, ← Int.natCast_emod, Int.toNat_natCast]

/-- FIPS 186-5 Appendix B.1 `inverse z a` returns `some u` matching the exact unit inverse in
`(ZMod a)ˣ` whenever `0 < z < a` and `Nat.Coprime z a`. -/
theorem fips186_inverse_eq_some {z a : ℕ} (hz0 : 0 < z) (hza : z < a)
    (hcop : Nat.Coprime z a) :
    have : NeZero a := ⟨by omega⟩
    Standards.Fips186.inverse z a =
      some (((ZMod.unitOfCoprime z hcop)⁻¹ : (ZMod a)ˣ) : ZMod a).val := by
  have ha0 : 0 < a := by omega
  have : NeZero a := ⟨ha0.ne'⟩
  have hspec := inverse_repeat_spec z a a z 0 1 hz0 rfl
    ⟨1, by ring⟩ ⟨0, by ring⟩
  set res := Standards.Fips186.inverse.repeat a z 0 1 hz0
  have hres1 : res.1 = 1 := by
    rw [hspec.1, Nat.gcd_comm]
    exact hcop
  rcases hspec.2 with ⟨x, hx⟩
  rw [hres1] at hx
  have hinv_zmod : ((Standards.mod res.2 a).val : ZMod a) =
      (((ZMod.unitOfCoprime z hcop)⁻¹ : (ZMod a)ˣ) : ZMod a) := by
    rw [mod_val_natCast_zmod]
    have hmul : (res.2 : ZMod a) * (z : ZMod a) = 1 := by
      have hcast := congrArg (Int.cast (R := ZMod a)) hx
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one] using hcast
    exact Units.eq_inv_of_mul_eq_one_right (by simpa [ZMod.coe_unitOfCoprime] using hmul)
  have hval : (Standards.mod res.2 a).val =
      (((ZMod.unitOfCoprime z hcop)⁻¹ : (ZMod a)ˣ) : ZMod a).val := by
    rw [← hinv_zmod, ZMod.val_natCast_of_lt (Standards.mod res.2 a).isLt]
  unfold Standards.Fips186.inverse
  have hcond : 0 < a ∧ 0 < z ∧ z < a := ⟨ha0, hz0, hza⟩
  rw [dite_eq_right (not_not.mpr hcond)]
  change (if res.1 ≠ 1 then none else some (Standards.mod res.2 a).val) = _
  rw [ite_eq_right (not_not.mpr hres1), hval]

/-- FIPS 186-5 Appendix B.1 `inverse z a` equals `some (BinaryGcd.modInv z a % a)` whenever
`0 < z < a` and `Nat.Coprime z a`. -/
theorem fips186_inverse_eq_modInv {z a : ℕ} (hz0 : 0 < z) (hza : z < a)
    (hcop : Nat.Coprime z a) :
    Standards.Fips186.inverse z a = some (BinaryGcd.modInv z a % a) := by
  have ha0 : 0 < a := by omega
  have : NeZero a := ⟨ha0.ne'⟩
  rw [fips186_inverse_eq_some hz0 hza hcop]
  congr 1
  have hmul_mod := BinaryGcd.mul_modInv_modEq_one ha0 hcop
  have hinv : (BinaryGcd.modInv z a : ZMod a) =
      (((ZMod.unitOfCoprime z hcop)⁻¹ : (ZMod a)ˣ) : ZMod a) := by
    have hmul : (BinaryGcd.modInv z a : ZMod a) * (z : ZMod a) = 1 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmul_mod
      simpa [mul_comm] using hcast
    exact Units.eq_inv_of_mul_eq_one_right (by simpa [ZMod.coe_unitOfCoprime] using hmul)
  rw [← hinv, ZMod.val_natCast]

/-- FIPS 186-5 Appendix B.1 `inverse z a` returns `none` whenever `¬ Nat.Coprime z a`. -/
theorem fips186_inverse_eq_none_of_not_coprime {z a : ℕ} (hncop : ¬ Nat.Coprime z a) :
    Standards.Fips186.inverse z a = none := by
  unfold Standards.Fips186.inverse
  by_cases hcond : 0 < a ∧ 0 < z ∧ z < a
  · rw [dite_eq_right (not_not.mpr hcond)]
    have hspec := inverse_repeat_spec z a a z 0 1 hcond.2.1 rfl
      ⟨1, by ring⟩ ⟨0, by ring⟩
    have hne : (Standards.Fips186.inverse.repeat a z 0 1 hcond.2.1).1 ≠ 1 := by
      rw [hspec.1, Nat.gcd_comm]
      exact hncop
    simp [hne]
  · rw [dite_eq_left hcond]

/-- RFC 9474 Section 3 `inverse_mod r n` matches the `(ZMod n)ˣ` inverse and `BinaryGcd.modInv`
for every modulus `n > 1` and coprime `r`. -/
theorem rfc9474_inverse_mod_eq_some {r : ℕ} {n : Standards.Rfc8017.Positive} (hn1 : 1 < n.val)
    (hcop : Nat.Coprime r n.val) :
    Standards.Rfc9474.inverse_mod r n =
      some (((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod n.val)ˣ) : ZMod n.val).val ∧
    Standards.Rfc9474.inverse_mod r n = some (BinaryGcd.modInv r n.val % n.val) := by
  have hmod_cop : Nat.Coprime (r % n.val) n.val := coprime_mod_left_iff.mpr hcop
  have hmod_lt : r % n.val < n.val := Nat.mod_lt r n.property
  have hmod_pos : 0 < r % n.val := by
    by_contra h0
    have hz : r % n.val = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hmod_cop
    omega
  have hunit_eq : ZMod.unitOfCoprime (r % n.val) hmod_cop = ZMod.unitOfCoprime r hcop := by
    apply Units.ext
    simp [ZMod.coe_unitOfCoprime]
  have hinv_zmod : (BinaryGcd.modInv r n.val : ZMod n.val) =
      (((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod n.val)ˣ) : ZMod n.val) := by
    have h2 := BinaryGcd.mul_modInv_modEq_one n.property hcop
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    exact Units.eq_inv_of_mul_eq_one_right (by simpa [ZMod.coe_unitOfCoprime, mul_comm] using hcast)
  have hmain : Standards.Rfc9474.inverse_mod r n =
      some (((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod n.val)ˣ) : ZMod n.val).val := by
    unfold Standards.Rfc9474.inverse_mod
    rw [ite_eq_right (by omega : n.val ≠ 1), mod_nat_val,
      fips186_inverse_eq_some hmod_pos hmod_lt hmod_cop, hunit_eq]
  refine ⟨hmain, ?_⟩
  rw [hmain, ← hinv_zmod, ZMod.val_natCast]

/-- RFC 9474 Section 3 `inverse_mod r n` returns `none` whenever `n > 1` and `¬ Nat.Coprime r n`. -/
theorem rfc9474_inverse_mod_eq_none {r : ℕ} {n : Standards.Rfc8017.Positive} (hn1 : 1 < n.val)
    (hncop : ¬ Nat.Coprime r n.val) :
    Standards.Rfc9474.inverse_mod r n = none := by
  have hmod_ncop : ¬ Nat.Coprime (r % n.val) n.val := by
    rwa [coprime_mod_left_iff]
  unfold Standards.Rfc9474.inverse_mod
  rw [ite_eq_right (by omega : n.val ≠ 1), mod_nat_val]
  exact fips186_inverse_eq_none_of_not_coprime hmod_ncop

end InverseBridge

/-! ## Section 2: Short-Weierstrass Curve & Prime-Order Subgroup Bridge -/

section CurveBridge

variable {p : ℕ} [Fact p.Prime]

private instance instNeZeroPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Canonical isomorphism `ZMod p → Standards.GF p`. -/
def zmodToGF (x : ZMod p) : Standards.GF p :=
  ⟨x.val, ZMod.val_lt x⟩

@[simp] theorem zmodToGF_val (x : ZMod p) : (zmodToGF x).val = x.val := rfl

theorem zmodToGF_injective : Function.Injective (zmodToGF (p := p)) := by
  intro x y h
  exact ZMod.val_injective p (congrArg Standards.GF.val h)

theorem zmodToGF_natCast (n : ℕ) : zmodToGF (n : ZMod p) = Standards.GF.ofNat p n :=
  Standards.GF.ext (by rw [zmodToGF_val, ZMod.val_natCast, Standards.GF.val_ofNat])

@[simp] theorem zmodToGF_add (x y : ZMod p) :
    zmodToGF (x + y) = zmodToGF x + zmodToGF y :=
  Standards.GF.ext (by rw [zmodToGF_val, ZMod.val_add, Standards.GF.val_add, zmodToGF_val, zmodToGF_val])

@[simp] theorem zmodToGF_neg (x : ZMod p) :
    zmodToGF (-x) = -zmodToGF x :=
  Standards.GF.ext (by rw [zmodToGF_val, Standards.GF.val_neg, zmodToGF_val]; exact ZMod.neg_val' x)

@[simp] theorem zmodToGF_sub (x y : ZMod p) :
    zmodToGF (x - y) = zmodToGF x - zmodToGF y :=
  Standards.GF.ext (by
    have hsub : (x - y).val = (p - y.val + x.val) % p := by
      rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', Nat.add_mod_mod, Nat.add_comm]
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

theorem pointToStd_eq_none_iff {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd P = none ↔ P = 0 := by
  cases P with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ _ _ => simp [pointToStd]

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

/-- Point addition on a Mathlib short-Weierstrass curve over `ZMod p` (`p > 2`) matches
`Standards.Curve.add`. -/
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
      have hnegY : W.toAffine.negY x₂ y₂ = -y₂ := by simp [W, WeierstrassCurve.Affine.negY]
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

/-- Natural scalar multiplication on a Mathlib short-Weierstrass curve over `ZMod p` (`p > 2`)
matches `Standards.Curve.mul`. -/
theorem pointToStd_nsmul (hp2 : 2 < p) {a b : ZMod p}
    (k : ℕ) (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    pointToStd (k • P) = (stdCurve a b).mul k (pointToStd P) := by
  have h := Standards.iterate_induction
    (op := (stdCurve a b).add) (e := none) (x := pointToStd P)
    (R := fun m Q => pointToStd (m • P) = Q)
    (by simp) (by simp)
    (fun m n A B hA hB => by rw [add_nsmul, pointToStd_add hp2, hA, hB]) k
  exact h

end CurveBridge

/-! ## Section 3: FIPS 186-5 Section 6 - Abstract ECDSA Equivalence -/

section Fips186ECDSA

/-- For every odd prime `n > 2`, `Standards.Fips186.ceilLog2 n = Standards.Fips186.len n`, so
FIPS 186-5 Section 6.4.1 `sign.e` and Section 6.4.2 `verify.e` agree identically on every bit
string `H`. -/
theorem fips186_ceilLog2_eq_len_of_odd_prime {n : ℕ} (hn : n.Prime) (hn2 : 2 < n) :
    Standards.Fips186.ceilLog2 n = Standards.Fips186.len n := by
  have hodd : n % 2 = 1 := by
    have h2 := hn.eq_two_or_odd
    omega
  have hlog_ge : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hne_pow : n ≠ 2 ^ n.log2 := by
    intro heq
    have hdvd : 2 ∣ 2 ^ n.log2 := dvd_pow_self 2 (by omega)
    rw [← heq] at hdvd
    omega
  have hlt : 2 ^ n.log2 < n := lt_of_le_of_ne (Nat.log2_self_le (by omega)) hne_pow.symm
  have hlog_le : n.log2 ≤ (n - 1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog_ge' : (n - 1).log2 ≤ n.log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.sub_le n 1))
  have hlog_eq : (n - 1).log2 = n.log2 := le_antisymm hlog_ge' hlog_le
  unfold Standards.Fips186.ceilLog2 Standards.Fips186.len
  simp [show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, hlog_eq]

/-- For every odd prime `n > 2`, FIPS 186-5 Section 6.4.1 `sign.e` equals Section 6.4.2
`verify.e` on all hash bit strings. -/
theorem fips186_sign_e_eq_verify_e {n : ℕ} (hn : n.Prime) (hn2 : 2 < n) (H : Standards.Bits) :
    Standards.Fips186.ECDSA.sign.e n H = Standards.Fips186.ECDSA.verify.e n H := by
  have hcl := fips186_ceilLog2_eq_len_of_odd_prime hn hn2
  unfold Standards.Fips186.ECDSA.sign.e Standards.Fips186.ECDSA.verify.e
  by_cases hlen : Standards.Fips186.ceilLog2 n ≥ H.length
  · have hlen' : Standards.Fips186.len n ≥ H.length := hcl ▸ hlen
    simp [hlen, hlen']
  · have hlen' : ¬ Standards.Fips186.len n ≥ H.length := hcl ▸ hlen
    simp [hlen, hlen']

/-- Canonical bijection from `Standards.Fips186.Interval q` (`[1, q - 1]`) to `(ZMod q)ˣ` for
prime `q`. -/
def intervalToUnit {q : ℕ} [Fact q.Prime] (x : Standards.Fips186.Interval q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime x.val <| by
    have hq : q.Prime := Fact.out
    have hlt : x.val < q := by have := x.property; have := hq.two_le; omega
    exact (hq.coprime_iff_not_dvd.mpr fun hdvd =>
      Nat.not_lt_of_ge (Nat.le_of_dvd (by have := x.property; omega) hdvd) hlt).symm

/-- Canonical inverse bijection from `(ZMod q)ˣ` to `Standards.Fips186.Interval q` for prime `q`. -/
def unitToInterval {q : ℕ} [Fact q.Prime] (x : (ZMod q)ˣ) : Standards.Fips186.Interval q :=
  ⟨(x : ZMod q).val, by
    have hq : q.Prime := Fact.out
    have hlt : (x : ZMod q).val < q := ZMod.val_lt _
    have hne : (x : ZMod q).val ≠ 0 := by
      intro h0
      have hz : (x : ZMod q) = 0 := by
        rw [← ZMod.natCast_zmod_val (x : ZMod q), h0, Nat.cast_zero]
      exact Units.ne_zero x hz
    omega⟩

@[simp] theorem val_intervalToUnit {q : ℕ} [Fact q.Prime] (x : Standards.Fips186.Interval q) :
    ((intervalToUnit x : (ZMod q)ˣ) : ZMod q).val = x.val := by
  have hq : q.Prime := Fact.out
  have hlt : x.val < q := by have := x.property; have := hq.two_le; omega
  simp [intervalToUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]

@[simp] theorem unitToInterval_intervalToUnit {q : ℕ} [Fact q.Prime]
    (x : Standards.Fips186.Interval q) :
    unitToInterval (intervalToUnit x) = x := by
  apply Subtype.ext
  simp [unitToInterval]

@[simp] theorem intervalToUnit_unitToInterval {q : ℕ} [Fact q.Prime] (x : (ZMod q)ˣ) :
    intervalToUnit (unitToInterval x) = x := by
  apply Units.ext
  simp [intervalToUnit, unitToInterval, ZMod.coe_unitOfCoprime]

/-- Canonical `x`-coordinate projection `ecRx` from a prime-order Weierstrass subgroup into
`ZMod q`, sending the point at infinity `0` to `0` and finite `(x, y)` to `(x.val : ZMod q)`. -/
def ecRx {p q : ℕ} [Fact p.Prime] {a b : ZMod p}
    {gPt : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (P : AddSubgroup.zmultiples gPt) : ZMod q :=
  match P.val with
  | .zero => 0
  | .some x _ _ => (x.val : ZMod q)

@[simp] theorem ecRx_zero {p q : ℕ} [Fact p.Prime] {a b : ZMod p}
    {gPt : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point} :
    ecRx (q := q) (0 : AddSubgroup.zmultiples gPt) = 0 := rfl

section GenericPrimeWeierstrassECDSA

variable {p : ℕ} [Fact p.Prime]
variable {a b : ZMod p}
variable (D : Standards.Domain (.prime p))
variable [Fact D.n.Prime]
variable (gPt : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point)

private theorem nsmul_zmultiples_eq_zero' {G : Type*} [AddCommGroup G] {g : G} {n : ℕ}
    (h : n • g = 0) (x : AddSubgroup.zmultiples g) : n • x = 0 := by
  rcases x with ⟨_, k, rfl⟩
  apply Subtype.ext
  change n • (k • g) = 0
  rw [smul_comm, h, smul_zero]

@[instance_reducible]
private def mkSubMod (horder : D.n • gPt = 0) :
    Module (ZMod D.n) (AddSubgroup.zmultiples gPt) :=
  AddCommMonoid.zmodModule (nsmul_zmultiples_eq_zero' horder)

private theorem domain_toCurve_eq (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) :
    D.toCurve = stdCurve a b := by
  rcases D with ⟨⟨da, db⟩, dG, dn, dh, hnz⟩
  simp only [stdCurve] at ha hb ⊢
  congr

private theorem zmod_smul_toStd (hp2 : 2 < p) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b)
    (c : ZMod D.n) (P : AddSubgroup.zmultiples gPt) :
    let _ := mkSubMod D gPt horder
    pointToStd (c • P).val = D.mul c.val (pointToStd P.val) := by
  dsimp only
  let _ := mkSubMod D gPt horder
  have hsmul : c • P = c.val • P := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul (ZMod D.n) c.val P
  rw [hsmul, AddSubgroup.coe_nsmul, pointToStd_nsmul hp2]
  change (stdCurve a b).mul c.val (pointToStd P.val) = D.toCurve.mul c.val (pointToStd P.val)
  rw [domain_toCurve_eq D ha hb]

/-- **FIPS 186-5 Section 6.2 (`ECDSA.ValidPair`) ↔ `LindellECDSA.ecdsaPublicKey`**:
for any prime-order short-Weierstrass subgroup matching `D : Standards.Domain (.prime p)`,
`ecdsaPublicKey` produces the exact public key `Q = [d]G`. -/
theorem ecdsaPublicKey_equiv (hp2 : 2 < p) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) (hG : pointToStd gPt = some D.G)
    (d : Standards.Fips186.Interval D.n) :
    let _ := mkSubMod D gPt horder
    let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
    Standards.Fips186.ECDSA.ValidPair D d
      (pointToStd (ecdsaPublicKey g (intervalToUnit d)).val) := by
  dsimp only [Standards.Fips186.ECDSA.ValidPair, ecdsaPublicKey]
  rw [zmod_smul_toStd D gPt hp2 horder ha hb, val_intervalToUnit, hG]

/-- **FIPS 186-5 Section 6.4.1 (`ECDSA.sign.pair`) ↔ `LindellECDSA.ecdsaSign`**:
for any prime-order short-Weierstrass subgroup matching `D`, any `d, k ∈ [1, n - 1]`, and any
message integer `e`, `Standards.Fips186.ECDSA.sign.pair D d e k` always succeeds and equals the
exact `(r, s)` pair computed by `Cslib.Crypto.Protocols.Threshold.ecdsaSign`. -/
theorem ecdsaSign_equiv_signPair (hp2 : 2 < p) (hg_ne : gPt ≠ 0) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) (hG : pointToStd gPt = some D.G)
    (d k : Standards.Fips186.Interval D.n) (e : ℕ) :
    let _ := mkSubMod D gPt horder
    let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
    let sig := ecdsaSign g (ecRx (q := D.n)) (intervalToUnit d) (intervalToUnit k) (e : ZMod D.n)
    Standards.Fips186.ECDSA.sign.pair D d e k = some (sig.1.val, sig.2.val) := by
  dsimp only
  let _ := mkSubMod D gPt horder
  let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
  have hn_prime : D.n.Prime := Fact.out
  have hk_lt : k.val < D.n := by have := k.property; have := hn_prime.two_le; omega
  have hk_pos : 0 < k.val := by have := k.property; omega
  have hk_cop : Nat.Coprime k.val D.n :=
    (hn_prime.coprime_iff_not_dvd.mpr fun hdvd =>
      Nat.not_lt_of_ge (Nat.le_of_dvd hk_pos hdvd) hk_lt).symm
  have hinv := fips186_inverse_eq_some hk_pos hk_lt hk_cop
  have hk_unit : ZMod.unitOfCoprime k.val hk_cop = intervalToUnit k := rfl
  have hR_eq : D.mul k.val (some D.G) = pointToStd (((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n) • g).val := by
    rw [zmod_smul_toStd D gPt hp2 horder ha hb, val_intervalToUnit, hG]
  have hR_ne_zero : (((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n) • g).val ≠ 0 := by
    intro h0
    have hsmul : (((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n) • g).val = k.val • gPt := by
      have h1 : ((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n) • g = k.val • g := by
        rw [← val_intervalToUnit k]
        conv_lhs => rw [← ZMod.natCast_zmod_val ((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n)]
        exact Nat.cast_smul_eq_nsmul (ZMod D.n) _ g
      rw [h1, AddSubgroup.coe_nsmul]
    rw [hsmul] at h0
    have hord_eq : addOrderOf gPt = D.n := addOrderOf_eq_prime horder hg_ne
    have hdvd0 : addOrderOf gPt ∣ k.val := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hord_eq] at hdvd0
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hk_pos hdvd0) hk_lt
  cases hRpt : (((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n) • g).val with
  | zero => exact absurd hRpt hR_ne_zero
  | some xR yR hns =>
    have hR_std : D.mul k.val (some D.G) = some (zmodToGF xR, zmodToGF yR) := by
      rw [hR_eq, hRpt, pointToStd_some]
    unfold Standards.Fips186.ECDSA.sign.pair
    simp only [hinv, hk_unit, hR_std, Option.pure_def]
    refine congrArg some (Prod.ext ?_ ?_)
    · dsimp only [ecdsaSign, ecRx, Standards.Sp800186.fieldElementToInteger, Standards.Fq.val]
      rw [hRpt, zmodToGF_val, ZMod.val_natCast]
    · dsimp only [ecdsaSign, ecRx, Standards.Sp800186.fieldElementToInteger, Standards.Fq.val]
      rw [hRpt, zmodToGF_val]
      set kinv : ZMod D.n := ((intervalToUnit k : (ZMod D.n)ˣ) : ZMod D.n)⁻¹
      have hkinv : (((intervalToUnit k)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n) = kinv := rfl
      rw [hkinv]
      have hcast :
          ((kinv.val * (e + xR.val % D.n * d.val) % D.n : ℕ) : ZMod D.n) =
            kinv * ((e : ZMod D.n) + (xR.val : ZMod D.n) * ((intervalToUnit d : (ZMod D.n)ˣ) : ZMod D.n)) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
          ZMod.natCast_zmod_val]
        simp [intervalToUnit, ZMod.coe_unitOfCoprime]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hn_prime.pos)] at hval

/-- **FIPS 186-5 Section 6.4.1 (`ECDSA.sign`, non-degenerate draw) ↔ `LindellECDSA.ecdsaSign`**:
when the first nonce draw `k 0` produces `r ≠ 0` and `s ≠ 0`, `Standards.Fips186.ECDSA.sign`
terminates immediately on step 12 with the exact `(r, s)` pair of `ecdsaSign`. -/
theorem ecdsaSign_equiv_sign (hp2 : 2 < p) (hg_ne : gPt ≠ 0) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) (hG : pointToStd gPt = some D.G)
    (Hash : Standards.Fips186.HashFunction) (M : Standards.Bits)
    (hM : M.length < 2 ^ Hash.B) (d : Standards.Fips186.Interval D.n)
    (k : ℕ → Standards.Fips186.Interval D.n) :
    let _ := mkSubMod D gPt horder
    let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
    let e := Standards.Fips186.ECDSA.sign.e D.n (Hash.Hash M hM).toList
    let sig := ecdsaSign g (ecRx (q := D.n)) (intervalToUnit d) (intervalToUnit (k 0)) (e : ZMod D.n)
    sig.1 ≠ 0 → sig.2 ≠ 0 →
      Standards.Fips186.ECDSA.sign D Hash M d k hM = some (some (sig.1.val, sig.2.val)) := by
  dsimp only
  let _ := mkSubMod D gPt horder
  intro hr hs
  set e := Standards.Fips186.ECDSA.sign.e D.n (Hash.Hash M hM).toList
  set g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
  set sig := ecdsaSign g (ecRx (q := D.n)) (intervalToUnit d) (intervalToUnit (k 0)) (e : ZMod D.n)
  have hpair := ecdsaSign_equiv_signPair D gPt hp2 hg_ne horder ha hb hG d (k 0) e
  have hr_ne : sig.1.val ≠ 0 := fun h0 => hr (by rw [← ZMod.natCast_zmod_val sig.1, h0, Nat.cast_zero])
  have hs_ne : sig.2.val ≠ 0 := fun h0 => hs (by rw [← ZMod.natCast_zmod_val sig.2, h0, Nat.cast_zero])
  unfold Standards.Fips186.ECDSA.sign
  rw [Standards.Fips186.ECDSA.sign.repeat]
  dsimp only at hpair ⊢
  rw [hpair]
  change (if sig.1.val = 0 ∨ sig.2.val = 0 then _ else some (some (sig.1.val, sig.2.val))) = _
  rw [ite_eq_right (not_or.mpr ⟨hr_ne, hs_ne⟩)]

/-- **FIPS 186-5 Section 6.4.2 (`ECDSA.verify`) ↔ `LindellECDSA.ecdsaVerify`**:
for any prime-order short-Weierstrass subgroup matching `D`, any hash function `Hash`, any message
`M`, any public key `Q` in the subgroup, and any in-range candidate integers `0 ≤ r < n`,
`0 ≤ s < n`, `Standards.Fips186.ECDSA.verify` agrees unconditionally with
`Cslib.Crypto.Protocols.Threshold.ecdsaVerify` (including zero-component rejection and
point-at-infinity rejection). -/
theorem ecdsaVerify_equiv (hp2 : 2 < p) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) (hG : pointToStd gPt = some D.G)
    (Hash : Standards.Fips186.HashFunction) (M : Standards.Bits)
    (hM : M.length < 2 ^ Hash.B)
    (Q : AddSubgroup.zmultiples gPt) {r s : ℤ}
    (hr0 : 0 ≤ r) (hrn : r < D.n) (hs0 : 0 ≤ s) (hsn : s < D.n) :
    let _ := mkSubMod D gPt horder
    let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
    let e := Standards.Fips186.ECDSA.verify.e D.n (Hash.Hash M hM).toList
    Standards.Fips186.ECDSA.verify D Hash M r s (pointToStd Q.val) hM =
      ecdsaVerify g (ecRx (q := D.n)) Q (e : ZMod D.n) ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n)) := by
  dsimp only
  let _ := mkSubMod D gPt horder
  let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
  set e := Standards.Fips186.ECDSA.verify.e D.n (Hash.Hash M hM).toList
  have hn_prime : D.n.Prime := Fact.out
  have hr_lt : r.toNat < D.n := by omega
  have hs_lt : s.toNat < D.n := by omega
  have hr_zmod : ((r.toNat : ZMod D.n) ≠ 0) ↔ (1 ≤ r ∧ r ≤ (D.n : ℤ) - 1) := by
    constructor
    · intro hne
      have hne0 : r.toNat ≠ 0 := fun h0 => hne (by simp [h0])
      omega
    · intro hrange h0
      have hdvd : D.n ∣ r.toNat := (ZMod.natCast_eq_zero_iff r.toNat D.n).mp h0
      have hge := Nat.le_of_dvd (by omega) hdvd
      omega
  have hs_zmod : ((s.toNat : ZMod D.n) ≠ 0) ↔ (1 ≤ s ∧ s ≤ (D.n : ℤ) - 1) := by
    constructor
    · intro hne
      have hne0 : s.toNat ≠ 0 := fun h0 => hne (by simp [h0])
      omega
    · intro hrange h0
      have hdvd : D.n ∣ s.toNat := (ZMod.natCast_eq_zero_iff s.toNat D.n).mp h0
      have hge := Nat.le_of_dvd (by omega) hdvd
      omega
  by_cases hrange : (1 ≤ r ∧ r ≤ (D.n : ℤ) - 1) ∧ (1 ≤ s ∧ s ≤ (D.n : ℤ) - 1)
  · have hr_pos : 0 < r.toNat := by omega
    have hs_pos : 0 < s.toNat := by omega
    have hs_cop : Nat.Coprime s.toNat D.n :=
      (hn_prime.coprime_iff_not_dvd.mpr fun hdvd =>
        Nat.not_lt_of_ge (Nat.le_of_dvd hs_pos hdvd) hs_lt).symm
    have hinv := fips186_inverse_eq_some hs_pos hs_lt hs_cop
    set sInv : ZMod D.n := (((ZMod.unitOfCoprime s.toNat hs_cop)⁻¹ : (ZMod D.n)ˣ) : ZMod D.n)
    have hsInv_eq : sInv = (s.toNat : ZMod D.n)⁻¹ := by
      have hmul : (s.toNat : ZMod D.n) * sInv = 1 := by
        simpa [sInv, ZMod.coe_unitOfCoprime] using Units.mul_inv (ZMod.unitOfCoprime s.toNat hs_cop)
      exact mul_left_cancel₀ (hs_zmod.mpr hrange.2) (by rw [hmul, mul_inv_cancel₀ (hs_zmod.mpr hrange.2)])
    have hu_val : (Standards.mod (↑e * ↑sInv.val) D.n).val = (sInv * (e : ZMod D.n)).val := by
      have hcast : ((e : ℤ) * (sInv.val : ℤ)) = ((e * sInv.val : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, mod_nat_val, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    have hv_val : (Standards.mod (r * ↑sInv.val) D.n).val = (sInv * (r.toNat : ZMod D.n)).val := by
      have hcast : (r * (sInv.val : ℤ)) = ((r.toNat * sInv.val : ℕ) : ℤ) := by
        have : r = (r.toNat : ℤ) := by omega
        rw [this]; push_cast; rfl
      rw [hcast, mod_nat_val, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    have hR1 :
        D.add (D.mul (Standards.mod (↑e * ↑sInv.val) D.n).val (some D.G))
          (D.mul (Standards.mod (r * ↑sInv.val) D.n).val (pointToStd Q.val)) =
          pointToStd (ecdsaRecoverNoncePoint g Q (e : ZMod D.n)
            ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n))).val := by
      rw [hu_val, hv_val]
      dsimp only [ecdsaRecoverNoncePoint]
      rw [AddSubgroup.coe_add, pointToStd_add hp2,
        zmod_smul_toStd D gPt hp2 horder ha hb, zmod_smul_toStd D gPt hp2 horder ha hb,
        hsInv_eq, hG]
      rw [domain_toCurve_eq D ha hb]
    unfold Standards.Fips186.ECDSA.verify
    rw [ite_eq_right (not_not.mpr hrange)]
    dsimp only [Id.run, pure]
    rw [hinv]
    dsimp only
    rw [hR1]
    cases hrec : (ecdsaRecoverNoncePoint g Q (e : ZMod D.n)
        ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n))).val with
    | zero =>
      dsimp only [pointToStd]
      symm
      rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
      rintro ⟨hr_ne, _, hrx⟩
      dsimp only [ecRx] at hrx
      rw [hrec] at hrx
      exact hr_ne hrx.symm
    | some xR yR hns =>
      rw [pointToStd_some, Bool.eq_iff_iff, decide_eq_true_iff, ecdsaVerify_eq_true_iff]
      dsimp only [Standards.Sp800186.fieldElementToInteger, Standards.Fq.val]
      rw [zmodToGF_val]
      have hr_ne := hr_zmod.mpr hrange.1
      have hs_ne := hs_zmod.mpr hrange.2
      have hrx_eq : ecRx (ecdsaRecoverNoncePoint g Q (e : ZMod D.n)
          ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n))) = (xR.val : ZMod D.n) := by
        dsimp only [ecRx]
        rw [hrec]
      have hmod_int : ((xR.val : ℤ) % (D.n : ℤ)) = ((xR.val % D.n : ℕ) : ℤ) :=
        (Int.natCast_emod xR.val D.n).symm
      rw [hmod_int]
      constructor
      · intro heq
        refine ⟨hr_ne, hs_ne, ?_⟩
        change ecRx (ecdsaRecoverNoncePoint g Q (e : ZMod D.n)
          ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n))) = (r.toNat : ZMod D.n)
        rw [hrx_eq]
        have hnat : r.toNat = xR.val % D.n := by omega
        rw [hnat, ZMod.natCast_mod]
      · rintro ⟨_, _, heq⟩
        change ecRx (ecdsaRecoverNoncePoint g Q (e : ZMod D.n)
          ((r.toNat : ZMod D.n), (s.toNat : ZMod D.n))) = (r.toNat : ZMod D.n) at heq
        rw [hrx_eq] at heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr_lt] at hval
        omega
  · unfold Standards.Fips186.ECDSA.verify
    rw [ite_eq_left hrange]
    dsimp only [Id.run, pure]
    symm
    rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨hr_ne, hs_ne, _⟩
    exact hrange ⟨hr_zmod.mp hr_ne, hs_zmod.mp hs_ne⟩

omit [Fact (Nat.Prime D.n)] in
/-- Out-of-range integer rejection boundary: FIPS 186-5 Section 6.4.2 step 1 rejects any integer
`r` or `s` outside `[1, n - 1]`. -/
theorem fips186_verify_rejects_out_of_range
    (Hash : Standards.Fips186.HashFunction) (M : Standards.Bits)
    (hM : M.length < 2 ^ Hash.B) (Q : Standards.Point (.prime p)) {r s : ℤ}
    (hout : r < 1 ∨ (D.n : ℤ) ≤ r ∨ s < 1 ∨ (D.n : ℤ) ≤ s) :
    Standards.Fips186.ECDSA.verify D Hash M r s Q hM = false := by
  have hnot : ¬ ((1 ≤ r ∧ r ≤ (D.n : ℤ) - 1) ∧ (1 ≤ s ∧ s ≤ (D.n : ℤ) - 1)) := by omega
  unfold Standards.Fips186.ECDSA.verify
  rw [ite_eq_left hnot]
  rfl

/-- **Lindell 2P ECDSA → FIPS 186-5 Section 6.4.2 verification chaining**:
under Lindell's Paillier no-wraparound guard `B_ρ * D.n + D.n ^ 2 ≤ N`, every non-degenerate
signature `(r, s)` produced by `lindell2PSign` verifies under `Standards.Fips186.ECDSA.verify`
with the joint public key `Q = (x₁ * x₂) • g`. -/
theorem lindell2PSign_verifies_fips186 (hp2 : 2 < p) (horder : D.n • gPt = 0)
    (ha : D.a = zmodToGF a) (hb : D.b = zmodToGF b) (hG : pointToStd gPt = some D.G)
    (Hash : Standards.Fips186.HashFunction) (M : Standards.Bits)
    (hM : M.length < 2 ^ Hash.B)
    {N B_ρ : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hguard : B_ρ * D.n + D.n ^ 2 ≤ N)
    {x₁ : (ZMod D.n)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (Cslib.Crypto.paillierEncrypt N
      ((x₁ : ZMod D.n).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod D.n)ˣ) (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ) :
    let _ := mkSubMod D gPt horder
    let g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
    let e := Standards.Fips186.ECDSA.verify.e D.n (Hash.Hash M hM).toList
    let sig := lindell2PSign N g (ecRx (q := D.n)) c_key x₂ k₁ k₂ (e : ZMod D.n) ρ r₃
    sig.1 ≠ 0 → sig.2 ≠ 0 →
      Standards.Fips186.ECDSA.verify D Hash M sig.1.val sig.2.val
        (pointToStd (lindellJointPublicKey g x₁ x₂).val) hM = true := by
  dsimp only
  let _ := mkSubMod D gPt horder
  intro hr hs
  set g : AddSubgroup.zmultiples gPt := ⟨gPt, AddSubgroup.mem_zmultiples gPt⟩
  set e := Standards.Fips186.ECDSA.verify.e D.n (Hash.Hash M hM).toList
  set sig := lindell2PSign N g (ecRx (q := D.n)) c_key x₂ k₁ k₂ (e : ZMod D.n) ρ r₃
  have hv := ecdsaVerify_equiv D gPt hp2 horder ha hb hG Hash M hM
    (lindellJointPublicKey g x₁ x₂)
    (Int.natCast_nonneg sig.1.val) (Int.ofNat_lt.mpr (ZMod.val_lt sig.1))
    (Int.natCast_nonneg sig.2.val) (Int.ofNat_lt.mpr (ZMod.val_lt sig.2))
  simp only [Int.toNat_natCast, ZMod.natCast_zmod_val] at hv
  rw [hv]
  exact lindell2PSign_correct hcop hguard g (ecRx (q := D.n)) hc_key x₂ k₁ k₂ (e : ZMod D.n)
    ρ r₃ hr hs

end GenericPrimeWeierstrassECDSA

/-! ### Concrete Instantiations: NIST P-256 & NIST P-384 (Cross-Ref S13) -/

section ConcreteP256P384

private instance instFactP256P : Fact Cslib.Crypto.P256.p256P.Prime :=
  ⟨Cslib.Crypto.P256.p256P_prime⟩
private instance instFactP256N : Fact Cslib.Crypto.P256.p256N.Prime :=
  ⟨Cslib.Crypto.P256.p256N_prime⟩
private instance instFactP384P : Fact Cslib.Crypto.P384.p384P.Prime :=
  ⟨Cslib.Crypto.P384.p384P_prime⟩
private instance instFactP384N : Fact Cslib.Crypto.P384.p384N.Prime :=
  ⟨Cslib.Crypto.P384.p384N_prime⟩

private theorem domain_transport {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
    (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
    (ha : D₁.a.val = D₂.a.val) (hb : D₁.b.val = D₂.b.val)
    (hGx : D₁.G.1.val = D₂.G.1.val) (hGy : D₁.G.2.val = D₂.G.2.val)
    (hn : D₁.n = D₂.n) (hh : D₁.h = D₂.h) :
    HEq D₁ D₂ := by
  subst hp
  rcases D₁ with ⟨⟨a₁, b₁⟩, ⟨gx₁, gy₁⟩, n₁, h₁, nz₁⟩
  rcases D₂ with ⟨⟨a₂, b₂⟩, ⟨gx₂, gy₂⟩, n₂, h₂, nz₂⟩
  simp only at ha hb hGx hGy hn hh
  subst hn; subst hh
  have ea : a₁ = a₂ := Fin.ext ha
  have eb : b₁ = b₂ := Fin.ext hb
  have egx : gx₁ = gx₂ := Fin.ext hGx
  have egy : gy₁ = gy₂ := Fin.ext hGy
  subst ea; subst eb; subst egx; subst egy
  rfl

/-- Transport a `Standards.Point (.prime p₁)` across an equality `p₁ = p₂`. -/
def transportPoint {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
    (P : Standards.Point (.prime p₁)) : Standards.Point (.prime p₂) :=
  hp ▸ P

/-- NIST P-256 base-field prime equality (`Cslib.Crypto.P256.p256P = Standards.Sp800186.P256.p`). -/
theorem p256P_eq_std : Cslib.Crypto.P256.p256P = Standards.Sp800186.P256.p := by
  decide +kernel

/-- NIST P-256 basepoint order equality (`Cslib.Crypto.P256.p256N = Standards.Sp800186.P256.n`). -/
theorem p256N_eq_std : Cslib.Crypto.P256.p256N = Standards.Sp800186.P256.n := by
  decide +kernel

private def stdP256Domain : Standards.Domain (.prime Cslib.Crypto.P256.p256P) where
  a := zmodToGF Cslib.Crypto.P256.p256A
  b := zmodToGF Cslib.Crypto.P256.p256B
  G := (zmodToGF Cslib.Crypto.P256.Gx, zmodToGF Cslib.Crypto.P256.Gy)
  n := Cslib.Crypto.P256.p256N
  h := 1
  nonzero := ⟨Cslib.Crypto.P256.p256N_prime.ne_zero⟩

private instance : Fact (Nat.Prime stdP256Domain.n) := ⟨Cslib.Crypto.P256.p256N_prime⟩

private theorem stdP256Domain_heq : HEq stdP256Domain Standards.Sp800186.P256 :=
  domain_transport p256P_eq_std stdP256Domain Standards.Sp800186.P256
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    p256N_eq_std rfl

/-- Canonical `x`-coordinate projection for `Cslib.Crypto.P256.P256Subgroup`. -/
def p256Rx : Cslib.Crypto.P256.P256Subgroup → ZMod Cslib.Crypto.P256.p256N :=
  ecRx (q := Cslib.Crypto.P256.p256N)

/-- **Concrete NIST P-256 ECDSA public-key equivalence** (`LindellECDSA.ecdsaPublicKey` ↔
`Standards.Fips186.ECDSA.ValidPair` on `Standards.Sp800186.P256`). -/
theorem p256_ecdsaPublicKey_equiv (d : Standards.Fips186.Interval Cslib.Crypto.P256.p256N) :
    Standards.Fips186.ECDSA.ValidPair Standards.Sp800186.P256
      ⟨d.val, p256N_eq_std ▸ d.property⟩
      (transportPoint p256P_eq_std
        (pointToStd (ecdsaPublicKey Cslib.Crypto.P256.subgroupGenerator (intervalToUnit d)).val)) := by
  have hgen := ecdsaPublicKey_equiv stdP256Domain Cslib.Crypto.P256.G
    (by decide +kernel) Cslib.Crypto.P256.p256N_smul_G rfl rfl rfl d
  have hdom := stdP256Domain_heq
  have hp := p256P_eq_std
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (d : Standards.Fips186.Interval D₁.n) (Q : Standards.Point (.prime p₁))
      (hn : D₁.n = D₂.n),
      Standards.Fips186.ECDSA.ValidPair D₁ d Q →
      Standards.Fips186.ECDSA.ValidPair D₂ ⟨d.val, hn ▸ d.property⟩ (transportPoint hp Q) := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD d Q hn h
    subst hp
    cases eq_of_heq hD
    exact h
  exact htr hp stdP256Domain Standards.Sp800186.P256 hdom d _ p256N_eq_std hgen

/-- **Concrete NIST P-256 ECDSA signing equivalence** (`LindellECDSA.ecdsaSign` ↔
`Standards.Fips186.ECDSA.sign.pair` on `Standards.Sp800186.P256`). -/
theorem p256_ecdsaSign_equiv (d k : Standards.Fips186.Interval Cslib.Crypto.P256.p256N) (e : ℕ) :
    let sig := ecdsaSign Cslib.Crypto.P256.subgroupGenerator p256Rx
      (intervalToUnit d) (intervalToUnit k) (e : ZMod Cslib.Crypto.P256.p256N)
    Standards.Fips186.ECDSA.sign.pair Standards.Sp800186.P256
      ⟨d.val, p256N_eq_std ▸ d.property⟩ e ⟨k.val, p256N_eq_std ▸ k.property⟩ =
      some (sig.1.val, sig.2.val) := by
  have hgen := ecdsaSign_equiv_signPair stdP256Domain Cslib.Crypto.P256.G
    (by decide +kernel) Cslib.Crypto.P256.G_ne_zero Cslib.Crypto.P256.p256N_smul_G rfl rfl rfl d k e
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (d k : Standards.Fips186.Interval D₁.n) (hn : D₁.n = D₂.n),
      Standards.Fips186.ECDSA.sign.pair D₂ ⟨d.val, hn ▸ d.property⟩ e ⟨k.val, hn ▸ k.property⟩ =
      Standards.Fips186.ECDSA.sign.pair D₁ d e k := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD d k hn
    subst hp
    cases eq_of_heq hD
    rfl
  rw [htr p256P_eq_std stdP256Domain Standards.Sp800186.P256 stdP256Domain_heq d k p256N_eq_std]
  exact hgen

/-- **Concrete NIST P-256 ECDSA verification equivalence** (`LindellECDSA.ecdsaVerify` ↔
`Standards.Fips186.ECDSA.verify` on `Standards.Sp800186.P256`). -/
theorem p256_ecdsaVerify_equiv (Hash : Standards.Fips186.HashFunction)
    (M : Standards.Bits) (hM : M.length < 2 ^ Hash.B)
    (Q : Cslib.Crypto.P256.P256Subgroup) {r s : ℤ}
    (hr0 : 0 ≤ r) (hrn : r < Cslib.Crypto.P256.p256N)
    (hs0 : 0 ≤ s) (hsn : s < Cslib.Crypto.P256.p256N) :
    let e := Standards.Fips186.ECDSA.verify.e Standards.Sp800186.P256.n (Hash.Hash M hM).toList
    Standards.Fips186.ECDSA.verify Standards.Sp800186.P256 Hash M r s
      (transportPoint p256P_eq_std (pointToStd Q.val)) hM =
      ecdsaVerify Cslib.Crypto.P256.subgroupGenerator p256Rx Q
        (e : ZMod Cslib.Crypto.P256.p256N)
        ((r.toNat : ZMod Cslib.Crypto.P256.p256N), (s.toNat : ZMod Cslib.Crypto.P256.p256N)) := by
  have hgen := ecdsaVerify_equiv stdP256Domain Cslib.Crypto.P256.G
    (by decide +kernel) Cslib.Crypto.P256.p256N_smul_G rfl rfl rfl Hash M hM Q hr0 hrn hs0 hsn
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (Q : Standards.Point (.prime p₁)),
      Standards.Fips186.ECDSA.verify D₂ Hash M r s (transportPoint hp Q) hM =
      Standards.Fips186.ECDSA.verify D₁ Hash M r s Q hM := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD Q
    subst hp
    cases eq_of_heq hD
    rfl
  rw [htr p256P_eq_std stdP256Domain Standards.Sp800186.P256 stdP256Domain_heq (pointToStd Q.val)]
  rw [← p256N_eq_std]
  exact hgen

set_option exponentiation.threshold 512 in
/-- NIST P-384 base-field prime equality (`Cslib.Crypto.P384.p384P = Standards.Sp800186.P384.p`). -/
theorem p384P_eq_std : Cslib.Crypto.P384.p384P = Standards.Sp800186.P384.p := by
  decide +kernel

/-- NIST P-384 basepoint order equality (`Cslib.Crypto.P384.p384N = Standards.Sp800186.P384.n`). -/
theorem p384N_eq_std : Cslib.Crypto.P384.p384N = Standards.Sp800186.P384.n := by
  decide +kernel

private def stdP384Domain : Standards.Domain (.prime Cslib.Crypto.P384.p384P) where
  a := zmodToGF Cslib.Crypto.P384.p384A
  b := zmodToGF Cslib.Crypto.P384.p384B
  G := (zmodToGF Cslib.Crypto.P384.Gx, zmodToGF Cslib.Crypto.P384.Gy)
  n := Cslib.Crypto.P384.p384N
  h := 1
  nonzero := ⟨Cslib.Crypto.P384.p384N_prime.ne_zero⟩

private instance : Fact (Nat.Prime stdP384Domain.n) := ⟨Cslib.Crypto.P384.p384N_prime⟩

set_option exponentiation.threshold 512 in
private theorem stdP384Domain_heq : HEq stdP384Domain Standards.Sp800186.P384 :=
  domain_transport p384P_eq_std stdP384Domain Standards.Sp800186.P384
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    p384N_eq_std rfl

/-- Canonical `x`-coordinate projection for `Cslib.Crypto.P384.P384Subgroup`. -/
def p384Rx : Cslib.Crypto.P384.P384Subgroup → ZMod Cslib.Crypto.P384.p384N :=
  ecRx (q := Cslib.Crypto.P384.p384N)

/-- **Concrete NIST P-384 ECDSA public-key equivalence** (`LindellECDSA.ecdsaPublicKey` ↔
`Standards.Fips186.ECDSA.ValidPair` on `Standards.Sp800186.P384`). -/
theorem p384_ecdsaPublicKey_equiv (d : Standards.Fips186.Interval Cslib.Crypto.P384.p384N) :
    Standards.Fips186.ECDSA.ValidPair Standards.Sp800186.P384
      ⟨d.val, p384N_eq_std ▸ d.property⟩
      (transportPoint p384P_eq_std
        (pointToStd (ecdsaPublicKey Cslib.Crypto.P384.subgroupGenerator (intervalToUnit d)).val)) := by
  have hgen := ecdsaPublicKey_equiv stdP384Domain Cslib.Crypto.P384.G
    (by decide +kernel) Cslib.Crypto.P384.p384N_smul_G rfl rfl rfl d
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (d : Standards.Fips186.Interval D₁.n) (Q : Standards.Point (.prime p₁))
      (hn : D₁.n = D₂.n),
      Standards.Fips186.ECDSA.ValidPair D₁ d Q →
      Standards.Fips186.ECDSA.ValidPair D₂ ⟨d.val, hn ▸ d.property⟩ (transportPoint hp Q) := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD d Q hn h
    subst hp
    cases eq_of_heq hD
    exact h
  exact htr p384P_eq_std stdP384Domain Standards.Sp800186.P384 stdP384Domain_heq d _ p384N_eq_std hgen

/-- **Concrete NIST P-384 ECDSA signing equivalence** (`LindellECDSA.ecdsaSign` ↔
`Standards.Fips186.ECDSA.sign.pair` on `Standards.Sp800186.P384`). -/
theorem p384_ecdsaSign_equiv (d k : Standards.Fips186.Interval Cslib.Crypto.P384.p384N) (e : ℕ) :
    let sig := ecdsaSign Cslib.Crypto.P384.subgroupGenerator p384Rx
      (intervalToUnit d) (intervalToUnit k) (e : ZMod Cslib.Crypto.P384.p384N)
    Standards.Fips186.ECDSA.sign.pair Standards.Sp800186.P384
      ⟨d.val, p384N_eq_std ▸ d.property⟩ e ⟨k.val, p384N_eq_std ▸ k.property⟩ =
      some (sig.1.val, sig.2.val) := by
  have hgen := ecdsaSign_equiv_signPair stdP384Domain Cslib.Crypto.P384.G
    (by decide +kernel) Cslib.Crypto.P384.G_ne_zero Cslib.Crypto.P384.p384N_smul_G rfl rfl rfl d k e
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (d k : Standards.Fips186.Interval D₁.n) (hn : D₁.n = D₂.n),
      Standards.Fips186.ECDSA.sign.pair D₂ ⟨d.val, hn ▸ d.property⟩ e ⟨k.val, hn ▸ k.property⟩ =
      Standards.Fips186.ECDSA.sign.pair D₁ d e k := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD d k hn
    subst hp
    cases eq_of_heq hD
    rfl
  rw [htr p384P_eq_std stdP384Domain Standards.Sp800186.P384 stdP384Domain_heq d k p384N_eq_std]
  exact hgen

/-- **Concrete NIST P-384 ECDSA verification equivalence** (`LindellECDSA.ecdsaVerify` ↔
`Standards.Fips186.ECDSA.verify` on `Standards.Sp800186.P384`). -/
theorem p384_ecdsaVerify_equiv (Hash : Standards.Fips186.HashFunction)
    (M : Standards.Bits) (hM : M.length < 2 ^ Hash.B)
    (Q : Cslib.Crypto.P384.P384Subgroup) {r s : ℤ}
    (hr0 : 0 ≤ r) (hrn : r < Cslib.Crypto.P384.p384N)
    (hs0 : 0 ≤ s) (hsn : s < Cslib.Crypto.P384.p384N) :
    let e := Standards.Fips186.ECDSA.verify.e Standards.Sp800186.P384.n (Hash.Hash M hM).toList
    Standards.Fips186.ECDSA.verify Standards.Sp800186.P384 Hash M r s
      (transportPoint p384P_eq_std (pointToStd Q.val)) hM =
      ecdsaVerify Cslib.Crypto.P384.subgroupGenerator p384Rx Q
        (e : ZMod Cslib.Crypto.P384.p384N)
        ((r.toNat : ZMod Cslib.Crypto.P384.p384N), (s.toNat : ZMod Cslib.Crypto.P384.p384N)) := by
  have hgen := ecdsaVerify_equiv stdP384Domain Cslib.Crypto.P384.G
    (by decide +kernel) Cslib.Crypto.P384.p384N_smul_G rfl rfl rfl Hash M hM Q hr0 hrn hs0 hsn
  have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] (hp : p₁ = p₂)
      (D₁ : Standards.Domain (.prime p₁)) (D₂ : Standards.Domain (.prime p₂))
      (hD : HEq D₁ D₂) (Q : Standards.Point (.prime p₁)),
      Standards.Fips186.ECDSA.verify D₂ Hash M r s (transportPoint hp Q) hM =
      Standards.Fips186.ECDSA.verify D₁ Hash M r s Q hM := by
    intro p₁ p₂ _ _ hp D₁ D₂ hD Q
    subst hp
    cases eq_of_heq hD
    rfl
  rw [htr p384P_eq_std stdP384Domain Standards.Sp800186.P384 stdP384Domain_heq (pointToStd Q.val)]
  rw [← p384N_eq_std]
  exact hgen

/-- **Abstract `rx 0 ≠ 0` infinity-point separation counterexample**:
FIPS 186-5 Section 6.4.2 step 7 unconditionally rejects when `R₁ = O` (point at infinity).
In `LindellECDSA.ecdsaVerify`, this rejection relies on `rx 0 = 0`; if an arbitrary total map
`rx` maps `0 ↦ 1`, then `ecdsaVerify` accepts `(1, 1)` on `Q = -m' • g` even though
`R₁ = 0` and `Standards.Fips186.ECDSA.verify` returns `false`. -/
theorem ecdsaVerify_rx_zero_ne_zero_counterexample
    (Hash : Standards.Fips186.HashFunction) (M : Standards.Bits) (hM : M.length < 2 ^ Hash.B) :
    let e := Standards.Fips186.ECDSA.verify.e Standards.Sp800186.P256.n (Hash.Hash M hM).toList
    let m' : ZMod Cslib.Crypto.P256.p256N := (e : ZMod Cslib.Crypto.P256.p256N)
    let Q : Cslib.Crypto.P256.P256Subgroup := (-m') • Cslib.Crypto.P256.subgroupGenerator
    let rxBad : Cslib.Crypto.P256.P256Subgroup → ZMod Cslib.Crypto.P256.p256N := fun _ => 1
    ecdsaVerify Cslib.Crypto.P256.subgroupGenerator rxBad Q m' (1, 1) = true ∧
      Standards.Fips186.ECDSA.verify Standards.Sp800186.P256 Hash M 1 1
        (transportPoint p256P_eq_std (pointToStd Q.val)) hM = false := by
  intro e m' Q rxBad
  have h1ne : (1 : ZMod Cslib.Crypto.P256.p256N) ≠ 0 := one_ne_zero
  constructor
  · rw [ecdsaVerify_eq_true_iff]
    exact ⟨h1ne, h1ne, rfl⟩
  · have hv := p256_ecdsaVerify_equiv Hash M hM Q
      (r := 1) (s := 1) (by omega) (by decide +kernel) (by omega) (by decide +kernel)
    rw [hv]
    rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, hrx⟩
    have hrec : ecdsaRecoverNoncePoint Cslib.Crypto.P256.subgroupGenerator Q m' (1, 1) = 0 := by
      dsimp only [ecdsaRecoverNoncePoint, Q]
      rw [inv_one, one_mul, one_mul, one_smul, neg_smul, add_neg_cancel]
    have h0 : p256Rx 0 = 1 := by
      change p256Rx (ecdsaRecoverNoncePoint Cslib.Crypto.P256.subgroupGenerator Q m' (1, 1)) = 1 at hrx
      rwa [hrec] at hrx
    exact h1ne h0.symm

end ConcreteP256P384

end Fips186ECDSA

/-! ## Section 4: FIPS 186-5 Section 5 & RFC 8017 - RSA Signing Primitives & PSS Bridge -/

section Fips186RSA

/-- Every `RSADesc` has a strictly positive private exponent `d` (since `e * d ≡ 1 [MOD φ(N)]` and
`φ(N) > 1`). -/
theorem rsadesc_d_pos (desc : RSADesc) : 0 < desc.d := by
  by_contra h0
  have hd0 : desc.d = 0 := by omega
  have hmod := desc.hed
  rw [hd0, mul_zero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt desc.totient_gt_one] at hmod
  omega

/-- Convert a `Cslib.Crypto.RSADesc` to a `Standards.Rfc8017.PublicKey`. -/
def rsadescToStdPub (desc : RSADesc) : Standards.Rfc8017.PublicKey :=
  ⟨⟨desc.modulus, desc.modulus_pos⟩, ⟨desc.e, desc.e_pos⟩⟩

/-- Convert a `Cslib.Crypto.RSADesc` to a first-form `Standards.Rfc8017.PrivateKey`. -/
def rsadescToStdPriv (desc : RSADesc) : Standards.Rfc8017.PrivateKey :=
  .first ⟨desc.modulus, desc.modulus_pos⟩ ⟨desc.d, rsadesc_d_pos desc⟩

/-- `Cslib.Crypto.rsaSignature` signing agrees identically with `Standards.Rfc8017.RSASP1` (invoked
by FIPS 186-5 Section 5.4) on every digest `H m < N`. -/
theorem rsaSignature_sign_equiv_rsasp1 {M : Type} (desc : RSADesc) (H : M → ℕ) (m : M)
    (hm : H m < desc.modulus) :
    Standards.Rfc8017.RSASP1 (rsadescToStdPriv desc) (H m) =
      some (rsaInvert desc.modulus desc.d (H m)) ∧
    (rsaSignature desc H).sign desc m = pure (rsaInvert desc.modulus desc.d (H m)) := by
  refine ⟨?_, rfl⟩
  unfold Standards.Rfc8017.RSASP1 rsadescToStdPriv Standards.Rfc8017.PrivateKey.n
  simp only [hm, not_true_eq_false, ↓reduceIte]
  rw [Standards.powMod_eq]
  rfl

/-- `Cslib.Crypto.rsaSignature` verification agrees identically with `Standards.Rfc8017.RSAVP1`
(invoked by FIPS 186-5 Section 5.4) on every digest `H m < N`. -/
theorem rsaSignature_verify_equiv_rsavp1 {M : Type} (desc : RSADesc) (H : M → ℕ) (m : M)
    (hm : H m < desc.modulus) (σ : ℕ) :
    (rsaSignature desc H).verify desc.publicKey m σ = true ↔
      Standards.Rfc8017.RSAVP1 (rsadescToStdPub desc) σ = some (H m) := by
  rw [rsaSignature_verify_iff, Nat.mod_eq_of_lt hm]
  unfold Standards.Rfc8017.RSAVP1 rsadescToStdPub
  dsimp only
  by_cases hlt : σ < desc.modulus
  · simp only [hlt, not_true_eq_false, ↓reduceIte, true_and, Option.some.injEq]
    rw [Standards.powMod_eq]
    rfl
  · simp [hlt]

/-- Unhashed RSA signatures (`Cslib.Crypto.unhashedRSASignature`) agree unconditionally with
`RSASP1` and `RSAVP1` across all message residues `m : Fin desc.modulus`. -/
theorem unhashedRSASignature_equiv_rsasp1_rsavp1 (desc : RSADesc) (m : Fin desc.modulus) (σ : ℕ) :
    Standards.Rfc8017.RSASP1 (rsadescToStdPriv desc) m.val =
      some (rsaInvert desc.modulus desc.d m.val) ∧
    ((unhashedRSASignature desc).verify desc.publicKey m σ = true ↔
      Standards.Rfc8017.RSAVP1 (rsadescToStdPub desc) σ = some m.val) :=
  ⟨(rsaSignature_sign_equiv_rsasp1 desc Fin.val m m.isLt).1,
   rsaSignature_verify_equiv_rsavp1 desc Fin.val m m.isLt σ⟩

/-- Every `RSADesc` satisfying FIPS 186-5 Section 5.1 / Appendix A.1.1 parameter criteria (even
`nlen ≥ 2048`, `validExponent e`, `InRange`, `¬close`, `2^(nlen/2) < d < lcm(p - 1, q - 1)`)
satisfies `Standards.Fips186.KeyPair` (since `lcm(p - 1, q - 1) ∣ (p - 1) * (q - 1)`). -/
theorem rsadesc_to_fips186_keyPair (desc : RSADesc) (nlen : ℕ)
    (hlen : Standards.Fips186.validLength nlen = true)
    (hexp : Standards.Fips186.validExponent desc.e = true)
    (hpR : Standards.Fips186.InRange (nlen / 2) desc.p)
    (hqR : Standards.Fips186.InRange (nlen / 2) desc.q)
    (hnclose : Standards.Fips186.close nlen desc.p desc.q = false)
    (hdlo : 2 ^ (nlen / 2) < desc.d)
    (hdhi : desc.d < (desc.p - 1).lcm (desc.q - 1)) :
    Standards.Fips186.KeyPair nlen desc.modulus desc.e desc.d desc.p desc.q := by
  have isPrime_of_natPrime {r : ℕ} (hr : r.Prime) : Standards.IsPrime r :=
    ⟨hr.two_le, fun m hmlt hdvd => (hr.eq_one_or_self_of_dvd m hdvd).resolve_right hmlt.ne⟩
  have hpe : (desc.p - 1).gcd desc.e = 1 := by
    rw [Nat.gcd_comm]
    exact (Nat.coprime_mul_iff_right.mp desc.he).1
  have hqe : (desc.q - 1).gcd desc.e = 1 := by
    rw [Nat.gcd_comm]
    exact (Nat.coprime_mul_iff_right.mp desc.he).2
  have hlcm_dvd : (desc.p - 1).lcm (desc.q - 1) ∣ (desc.p - 1) * (desc.q - 1) :=
    Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hlcm_gt1 : 1 < (desc.p - 1).lcm (desc.q - 1) := by omega
  have hed_lcm : desc.e * desc.d % (desc.p - 1).lcm (desc.q - 1) = 1 := by
    have hmod := desc.hed.of_dvd hlcm_dvd
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlcm_gt1] using hmod
  refine ⟨hlen, isPrime_of_natPrime desc.hp, isPrime_of_natPrime desc.hq, rfl, ?_⟩
  unfold Standards.Fips186.criteria
  simp [hexp, hpe, hqe, hpR, hqR, hnclose, hdlo, hdhi, hed_lcm]

/-- **Carmichael `λ(n)` vs Euler `φ(n)` separation**:
FIPS 186-5 Appendix A.1.1 defines `d = e⁻¹ mod lcm(p - 1, q - 1)`, whereas `Cslib.Crypto.RSADesc`
requires `e * d ≡ 1 [MOD (p - 1) * (q - 1)]`. On `p = 5, q = 11, e = 3, d = 7`, `d < λ(55) = 20`
and `3 * 7 % 20 = 1`, while `3 * 7 % 40 = 21 ≠ 1` (even though `x ^ (3 * 7) ≡ x [MOD 55]` for
every `x`). -/
theorem fips186_carmichael_vs_euler_separation :
    let p := 5; let q := 11; let e := 3; let d := 7
    p.Prime ∧ q.Prime ∧ p ≠ q ∧
      d < (p - 1).lcm (q - 1) ∧
      e * d % (p - 1).lcm (q - 1) = 1 ∧
      ¬ (e * d ≡ 1 [MOD (p - 1) * (q - 1)]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **`RSADesc` permits non-FIPS-186-5 parameters** (`p = 2, q = 3, e = 1, d = 1` violates
FIPS 186-5 Section 5.1 modulus length `≥ 2048`, odd-prime requirement, and `2^16 < e < 2^256`). -/
theorem rsadesc_allows_non_fips186_params :
    ∃ desc : RSADesc,
      Standards.Fips186.validExponent desc.e = false ∧
      ¬ Standards.Fips186.validLength (Standards.Fips186.len desc.modulus) := by
  refine ⟨⟨2, 3, 1, 1, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide⟩

/-! ### OS2IP / I2OSP & EMSA-PSS Helper Lemmas -/

private theorem natOfBytesBE_cons (b : Standards.Byte) (rest : Standards.Bytes) :
    Standards.natOfBytesBE (b :: rest) = b.toNat * 256 ^ rest.length + Standards.natOfBytesBE rest := by
  have hrev : ∀ xs : Standards.Bytes,
      Standards.natOfBytesLE (xs ++ [b]) = Standards.natOfBytesLE xs + b.toNat * 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => simp [Standards.natOfBytesLE]
    | cons x xs ih =>
      simp only [List.cons_append, Standards.natOfBytesLE, List.foldr_cons, List.length_cons] at ih ⊢
      rw [ih, Nat.pow_succ]
      ring
  unfold Standards.natOfBytesBE
  rw [List.reverse_cons, hrev, List.length_reverse, Nat.add_comm]

private theorem natOfBytesBE_lt (xs : Standards.Bytes) :
    Standards.natOfBytesBE xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b rest ih =>
    rw [natOfBytesBE_cons, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.isLt
    have h1 : (b.toNat + 1) * 256 ^ rest.length ≤ 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at h1
    omega

/-- `OS2IP` of `I2OSP x L` recovers `x` whenever `x < 256 ^ L`. -/
theorem os2ip_i2osp_eq {x L : ℕ} (hx : x < 256 ^ L) :
    ∃ v : Vector Standards.Byte L,
      Standards.Rfc8017.I2OSP x L = some v ∧ Standards.Rfc8017.OS2IP v.toList = x := by
  unfold Standards.Rfc8017.I2OSP
  simp only [show ¬ (x ≥ 256 ^ L) by omega, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  unfold Standards.Rfc8017.OS2IP
  rw [← Standards.natOfBitsMsb_bitsOfBytesMsb, Standards.bitsOfBytesMsb_bytesBE]
  unfold Standards.natOfBitsMsb Standards.bitsMsb
  rw [Vector.toList_reverse, List.reverse_reverse, Standards.natOfBitsLsb_bitsLsb]
  simp

/-- `I2OSP` of `OS2IP v.toList` recovers `some v` for every byte vector `v`. -/
theorem i2osp_os2ip_eq {L : ℕ} (v : Vector Standards.Byte L) :
    Standards.Rfc8017.I2OSP (Standards.Rfc8017.OS2IP v.toList) L = some v := by
  have hlt : Standards.Rfc8017.OS2IP v.toList < 256 ^ L := by
    unfold Standards.Rfc8017.OS2IP
    simpa [v.size_toArray] using natOfBytesBE_lt v.toList
  unfold Standards.Rfc8017.I2OSP
  simp only [show ¬ (Standards.Rfc8017.OS2IP v.toList ≥ 256 ^ L) by omega, ↓reduceDIte]
  congr 1
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesBE]
  have h1 : Standards.Rfc8017.OS2IP v.toList = Standards.natOfBitsMsb (Standards.bitsOfBytesMsb v.toList) := by
    unfold Standards.Rfc8017.OS2IP
    exact (Standards.natOfBitsMsb_bitsOfBytesMsb v.toList).symm
  let bvec : Vector Bool (8 * L) := ⟨(Standards.bitsOfBytesMsb v.toList).toArray, by simp⟩
  have hbits := Standards.bitsMsb_ofNat_natOfBitsMsb bvec
  have hbv : BitVec.ofNatLT (Standards.Rfc8017.OS2IP v.toList) (by rw [Nat.pow_mul]; exact hlt) =
      BitVec.ofNat (8 * L) (Standards.natOfBitsMsb bvec.toList) := by
    apply BitVec.eq_of_toNat_eq
    have hlt2 : Standards.Rfc8017.OS2IP v.toList < 2 ^ (8 * L) := by
      simpa [Nat.pow_mul] using hlt
    simp only [BitVec.toNat_ofNatLT, BitVec.toNat_ofNat, bvec, h1]
    exact (Nat.mod_eq_of_lt (h1 ▸ hlt2)).symm
  rw [hbv, hbits]
  rfl

/-- Every `x < n` fits in `k n` octets (`x < 256 ^ (k n)`). -/
theorem lt_pow_k_of_lt {x n : ℕ} (hx : x < n) : x < 256 ^ Standards.Rfc8017.k n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : n < 2 ^ Standards.Rfc8017.modBits n := by
    unfold Standards.Rfc8017.modBits
    exact Nat.lt_log2_self
  have h2 : Standards.Rfc8017.modBits n ≤ Standards.Rfc8017.k n * 8 :=
    Standards.le_ceilDiv_mul (Standards.Rfc8017.modBits n) 8
  have h3 : 2 ^ Standards.Rfc8017.modBits n ≤ 256 ^ Standards.Rfc8017.k n := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) h2
  omega

private theorem shift_0xff_lt {c : ℕ} (hc : c < 8) :
    ((0xff : Standards.Byte) >>> c).toNat < 2 ^ (8 - c) := by
  interval_cases c <;> decide

private theorem byte_and_mask_lt (b : Standards.Byte) {c : ℕ} (hc : c < 8) :
    (b &&& ((0xff : Standards.Byte) >>> c)).toNat < 2 ^ (8 - c) := by
  have hle : (b &&& ((0xff : Standards.Byte) >>> c)).toNat ≤ ((0xff : Standards.Byte) >>> c).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hmask := shift_0xff_lt hc
  omega

/-- Every `EMSA_PSS_ENCODE` output for `emBits = modBits n - 1` (`n > 1`) satisfies
`OS2IP EM < n` (so `RSASP1` never rejects an honest EMSA-PSS encoded message). -/
theorem os2ip_emsa_pss_encode_lt {H : Standards.Hash} {MGF : Standards.Rfc8017.MGF}
    {sLen n : ℕ} (hn1 : 1 < n) {M : Standards.Bytes} {salt : Standards.RBG sLen}
    {h : 8 + H.L + sLen < H.max}
    {EM : Vector Standards.Byte (Standards.ceilDiv (Standards.Rfc8017.modBits n - 1) 8)}
    (henc : Standards.Rfc8017.EMSA_PSS_ENCODE H MGF sLen M
      (Standards.Rfc8017.modBits n - 1) salt h = some EM) :
    Standards.Rfc8017.OS2IP EM.toList < n := by
  set emBits := Standards.Rfc8017.modBits n - 1
  set emLen := Standards.ceilDiv emBits 8
  unfold Standards.Rfc8017.EMSA_PSS_ENCODE at henc
  dsimp only [bind, Option.bind, pure] at henc
  by_cases hM : ¬ M.length < H.max
  · rw [dite_eq_left hM] at henc; cases henc
  · rw [dite_eq_right hM] at henc
    by_cases hem : emLen < H.L + sLen + 2
    · rw [dite_eq_left hem] at henc; cases henc
    · rw [dite_eq_right hem] at henc
      cases hsalt : salt with
      | none => rw [hsalt] at henc; cases henc
      | some saltVal =>
        rw [hsalt] at henc
        dsimp only at henc
        set mHash := H M (by omega)
        set M' := Standards.Rfc8017.octets (8 + H.L + sLen)
          ([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ mHash.toList ++ saltVal.toList)
        set Hval := H M' (by simp [M']; omega)
        set PS : Standards.Bytes := List.replicate (emLen - sLen - H.L - 2) 0x00
        set DB := Standards.Rfc8017.octets (emLen - H.L - 1) (PS ++ [0x01] ++ saltVal.toList)
        generalize hmgf : MGF Hval.toList (emLen - H.L - 1) = mgfRes at henc
        cases mgfRes with
        | none => cases henc
        | some dbMask =>
          simp only [Option.some.injEq] at henc
          subst henc
          have hlen_db : 0 < emLen - H.L - 1 := by omega
          have hc_lt : 8 * emLen - emBits < 8 := by
            unfold emLen Standards.ceilDiv
            omega
          have hc_le : emBits ≤ 8 * emLen := by
            have := Standards.le_ceilDiv_mul emBits 8
            omega
          set c := 8 * emLen - emBits
          set mDB := Standards.Rfc8017.clearLeft c (DB ^^^ dbMask) hlen_db
          set EM_vec := Standards.Rfc8017.octets emLen (mDB.toList ++ Hval.toList ++ [0xbc])
            (by simp [mDB, Hval]; omega)
          have hEM_head : ∃ b0 rest, EM_vec.toList = b0 :: rest ∧ rest.length = emLen - 1 ∧
              b0.toNat < 2 ^ (8 - c) := by
            cases hlist : EM_vec.toList with
            | nil =>
              have := congrArg List.length hlist
              simp at this
              omega
            | cons b0 rest =>
              refine ⟨b0, rest, rfl, ?_, ?_⟩
              · have := congrArg List.length hlist
                simp at this
                omega
              · have hb0 : b0 = mDB[0]'hlen_db := by
                  have hg := congrArg (fun l => l[0]?) hlist
                  simp only [List.getElem?_cons_zero] at hg
                  have hleft : EM_vec.toList[0]? = some mDB[0] := by
                    rw [List.getElem?_eq_getElem (by simp; omega)]
                    congr 1
                    simp [EM_vec, Standards.Rfc8017.octets, List.getElem_append_left, hlen_db]
                  rw [hleft, Option.some.injEq] at hg
                  exact hg.symm
                rw [hb0]
                simp only [mDB, Standards.Rfc8017.clearLeft, Vector.getElem_set_self]
                exact byte_and_mask_lt _ hc_lt
          rcases hEM_head with ⟨b0, rest, hlist, hrest_len, hb0_lt⟩
          unfold Standards.Rfc8017.OS2IP
          change Standards.natOfBytesBE EM_vec.toList < n
          rw [hlist, natOfBytesBE_cons]
          have hrest_lt : Standards.natOfBytesBE rest < 256 ^ (emLen - 1) := by
            simpa [hrest_len] using natOfBytesBE_lt rest
          have hmul_le : (b0.toNat + 1) * 256 ^ (emLen - 1) ≤
              2 ^ (8 - (8 * emLen - emBits)) * 256 ^ (emLen - 1) :=
            Nat.mul_le_mul_right _ hb0_lt
          have hpow_eq : 2 ^ (8 - (8 * emLen - emBits)) * 256 ^ (emLen - 1) = 2 ^ emBits := by
            rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
            congr 1
            omega
          have h2pow_le : 2 ^ emBits ≤ n := by
            have : emBits = n.log2 := by unfold emBits Standards.Rfc8017.modBits; omega
            rw [this]
            exact Nat.log2_self_le (by omega)
          rw [hrest_len]
          have : b0.toNat * 256 ^ (emLen - 1) + Standards.natOfBytesBE rest <
              (b0.toNat + 1) * 256 ^ (emLen - 1) := by
            rw [Nat.succ_mul]
            omega
          omega

/-- **FIPS 186-5 Section 5.4 (`RSASSA_PSS_SIGN`) instantiation via `Cslib.Crypto.rsaSignature`**:
given any honest `EMSA_PSS_ENCODE` output `EM`, FIPS 186-5 `RSASSA_PSS_SIGN` computes the `I2OSP`
encoding of `Cslib.Crypto.rsaInvert desc.modulus desc.d (OS2IP EM)` (the exact deterministic value
produced by `(rsaSignature desc (fun _ => OS2IP EM)).sign`). -/
theorem rsaSignature_instantiates_fips186_rsassa_pss_sign
    (desc : RSADesc) (H : Standards.Fips186.HashFunction) (MGF : Standards.Rfc8017.MGF)
    (sLen : ℕ) (M : Standards.Bytes) (salt : Standards.RBG sLen)
    (h : sLen ≤ H.L ∧ 8 + 2 * H.L < H.bytes.max)
    {EM : Vector Standards.Byte (Standards.ceilDiv (Standards.Rfc8017.modBits desc.modulus - 1) 8)}
    (henc : Standards.Rfc8017.EMSA_PSS_ENCODE H.bytes MGF sLen M
      (Standards.Rfc8017.modBits desc.modulus - 1) salt
      (by change 8 + H.L + sLen < H.bytes.max; omega) = some EM) :
    Standards.Fips186.RSASSA_PSS_SIGN H MGF sLen (rsadescToStdPriv desc) M salt h =
      Standards.Rfc8017.I2OSP (rsaInvert desc.modulus desc.d (Standards.Rfc8017.OS2IP EM.toList))
        (Standards.Rfc8017.k desc.modulus) := by
  have hm_lt : Standards.Rfc8017.OS2IP EM.toList < desc.modulus :=
    os2ip_emsa_pss_encode_lt desc.modulus_gt_one henc
  have hrsa := (rsaSignature_sign_equiv_rsasp1 desc (fun _ : Unit => Standards.Rfc8017.OS2IP EM.toList)
    () hm_lt).1
  unfold Standards.Fips186.RSASSA_PSS_SIGN Standards.Rfc8017.RSASSA_PSS_SIGN
  change (do
    let EM' ← Standards.Rfc8017.EMSA_PSS_ENCODE H.bytes MGF sLen M
      (Standards.Rfc8017.modBits desc.modulus - 1) salt
      (by change 8 + H.L + sLen < H.bytes.max; omega)
    let m := Standards.Rfc8017.OS2IP EM'.toList
    let s ← Standards.Rfc8017.RSASP1 (rsadescToStdPriv desc) m
    Standards.Rfc8017.I2OSP s (Standards.Rfc8017.k desc.modulus)) = _
  simp [henc, hrsa]

/-- **FIPS 186-5 Section 5.4 (`RSASSA_PSS_VERIFY`) instantiation via `Cslib.Crypto.rsaSignature`**:
for a valid `RSADesc`, when a candidate signature `S` of length `k desc.modulus` passes
`rsaSignature` verification against `OS2IP EM`, `Standards.Fips186.RSASSA_PSS_VERIFY` reduces
directly to `EMSA_PSS_VERIFY` together with FIPS 186-5 Section 5.4(g)'s `actualSaltLength ≤ H.L`
check. -/
theorem rsaSignature_instantiates_fips186_rsassa_pss_verify
    (desc : RSADesc) (H : Standards.Fips186.HashFunction) (MGF : Standards.Rfc8017.MGF)
    (sLen : ℕ) (M S : Standards.Bytes)
    (h : 8 + H.L + sLen < H.bytes.max)
    (hSlen : S.length = Standards.Rfc8017.k desc.modulus)
    {EM : Vector Standards.Byte (Standards.ceilDiv (Standards.Rfc8017.modBits desc.modulus - 1) 8)}
    (hEM_lt : Standards.Rfc8017.OS2IP EM.toList < desc.modulus)
    (hver : (rsaSignature desc (fun _ : Unit => Standards.Rfc8017.OS2IP EM.toList)).verify
      desc.publicKey () (Standards.Rfc8017.OS2IP S) = true) :
    Standards.Fips186.RSASSA_PSS_VERIFY H MGF sLen (rsadescToStdPub desc) M S h =
      (Standards.Rfc8017.EMSA_PSS_VERIFY H.bytes MGF sLen M
        (Standards.Rfc8017.modBits desc.modulus - 1) EM h &&
       decide (∃ actual ∈ Standards.Fips186.recoveredDB H MGF (rsadescToStdPub desc) S >>=
         Standards.Fips186.actualSaltLength, actual ≤ H.L)) := by
  have hrsavp := (rsaSignature_verify_equiv_rsavp1 desc
    (fun _ : Unit => Standards.Rfc8017.OS2IP EM.toList) () hEM_lt
    (Standards.Rfc8017.OS2IP S)).mp hver
  have hi2osp := i2osp_os2ip_eq EM
  have h8017 : Standards.Rfc8017.RSASSA_PSS_VERIFY H.bytes MGF sLen (rsadescToStdPub desc) M S h =
      Standards.Rfc8017.EMSA_PSS_VERIFY H.bytes MGF sLen M
        (Standards.Rfc8017.modBits desc.modulus - 1) EM h := by
    unfold Standards.Rfc8017.RSASSA_PSS_VERIFY
    dsimp only [Id.run, pure]
    rw [show (rsadescToStdPub desc).n = desc.modulus from rfl]
    rw [ite_eq_right (not_not.mpr hSlen), hrsavp]
    dsimp only
    rw [hi2osp]
  unfold Standards.Fips186.RSASSA_PSS_VERIFY
  rw [h8017, Bool.decide_and, Bool.decide_eq_true]

end Fips186RSA

/-! ## Section 5: RFC 9474 (RSA Blind Signatures) - Algebraic Core Equivalence -/

section Rfc9474BlindRSA

private theorem bv_clear_xor_cancel (a m k : Standards.Byte) (ham : a &&& m = a) :
    (((a ^^^ k) &&& m) ^^^ k) &&& m = a := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hj' := congrArg (fun v : Standards.Byte => v[j]) ham
  simp only [BitVec.getElem_and, BitVec.getElem_xor] at hj' ⊢
  cases ha : a[j] <;> cases hm : m[j] <;> cases hk : k[j] <;> simp_all

private theorem bv_xor_cancel (a b : Standards.Byte) : (a ^^^ b) ^^^ b = a := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [BitVec.getElem_xor]
  cases a[j] <;> cases b[j] <;> rfl

private theorem clearLeft_idempotent_of_masked (b : ℕ) {n : ℕ} (hn : 0 < n)
    (DB dbMask : Vector Standards.Byte n)
    (hDB0 : DB[0] &&& ((0xff : Standards.Byte) >>> b) = DB[0]) :
    Standards.Rfc8017.clearLeft b
      (Standards.Rfc8017.clearLeft b (DB ^^^ dbMask) hn ^^^ dbMask) hn = DB := by
  apply Vector.ext
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Standards.Rfc8017.clearLeft, Vector.getElem_set_self,
      show ∀ (x y : Vector Standards.Byte n), (x ^^^ y)[0]'hi = x[0]'hi ^^^ y[0]'hi from
        fun _ _ => Vector.getElem_zipWith ..]
    exact bv_clear_xor_cancel DB[0] ((0xff : Standards.Byte) >>> b) dbMask[0] hDB0
  · simp only [Standards.Rfc8017.clearLeft, Vector.getElem_set, show (0 : ℕ) ≠ i by omega,
      ↓reduceIte,
      show ∀ (x y : Vector Standards.Byte n), (x ^^^ y)[i]'hi = x[i]'hi ^^^ y[i]'hi from
        fun _ _ => Vector.getElem_zipWith ..]
    exact bv_xor_cancel DB[i] dbMask[i]

private theorem shift_0xff_bit (c i : ℕ) (hc : c < 8) (hi : i < c) :
    (((0xff : Standards.Byte) >>> c)[7 - i]'(by omega)) = false := by
  interval_cases c <;> interval_cases i <;> decide

private theorem first_bitsMsb_masked_eq_zeros (x : Standards.Byte) {c : ℕ} (hc : c < 8) :
    Standards.first c (Standards.bitsMsb (x &&& ((0xff : Standards.Byte) >>> c))).toList
      (by simp; omega) = Standards.zeros c := by
  apply Vector.ext
  intro i hi
  simp only [Standards.getElem_first, Vector.getElem_toList, Standards.getElem_bitsMsb,
    BitVec.getElem_and, Standards.zeros, Vector.getElem_replicate, Standards.bit_zero,
    shift_0xff_bit c i hc hi, Bool.and_false]

private theorem byte_one_and_mask {c : ℕ} (hc : c < 8) :
    (0x01 : Standards.Byte) &&& ((0xff : Standards.Byte) >>> c) = 0x01 := by
  interval_cases c <;> decide

private theorem emsa_pss_verify_of_parts {H : Standards.Hash} {MGF : Standards.Rfc8017.MGF}
    {sLen emBits : ℕ} {M : Standards.Bytes} {h : 8 + H.L + sLen < H.max}
    (hM : ¬ ¬ M.length < H.max)
    (hem : ¬ Standards.ceilDiv emBits 8 < H.L + sLen + 2)
    (EM : Vector Standards.Byte (Standards.ceilDiv emBits 8))
    (maskedDB DB dbMask : Vector Standards.Byte (Standards.ceilDiv emBits 8 - H.L - 1))
    (Hval : Vector Standards.Byte H.L) (saltVal : Vector Standards.Byte sLen)
    (hEM_last : EM[Standards.ceilDiv emBits 8 - 1]'(by omega) = 0xbc)
    (hfirst_mDB : Standards.first (Standards.ceilDiv emBits 8 - H.L - 1) EM.toList (by simp; omega) = maskedDB)
    (hfirst_H : Standards.first H.L (EM.toList.drop (Standards.ceilDiv emBits 8 - H.L - 1)) (by simp; omega) = Hval)
    (hzeros : Standards.first (8 * Standards.ceilDiv emBits 8 - emBits)
      (Standards.bitsMsb (maskedDB[0]'(by omega))).toList (by simp [Standards.ceilDiv]; omega) =
      Standards.zeros (8 * Standards.ceilDiv emBits 8 - emBits))
    (hmgf : MGF Hval.toList (Standards.ceilDiv emBits 8 - H.L - 1) = some dbMask)
    (hclear : Standards.Rfc8017.clearLeft (8 * Standards.ceilDiv emBits 8 - emBits)
      (maskedDB ^^^ dbMask) (by omega) = DB)
    (hPS_ok : Standards.first (Standards.ceilDiv emBits 8 - H.L - sLen - 2) DB.toList (by simp; omega) =
      Vector.replicate (Standards.ceilDiv emBits 8 - H.L - sLen - 2) 0x00)
    (hsep_ok : DB[Standards.ceilDiv emBits 8 - H.L - sLen - 1 - 1]'(by omega) = 0x01)
    (hsalt_ok : Standards.Rfc8017.octets sLen
      (DB.toList.drop (Standards.ceilDiv emBits 8 - H.L - 1 - sLen)) (by simp; omega) = saltVal)
    (hHval : Hval = H (Standards.Rfc8017.octets (8 + H.L + sLen)
      ([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ (H M (by omega)).toList ++ saltVal.toList))
      (by simp; omega)) :
    Standards.Rfc8017.EMSA_PSS_VERIFY H MGF sLen M emBits EM h = true := by
  unfold Standards.Rfc8017.EMSA_PSS_VERIFY
  dsimp only [Id.run, pure]
  rw [dite_eq_right hM, dite_eq_right hem]
  rw [ite_eq_right (show ¬ (EM[Standards.ceilDiv emBits 8 - 1] ≠ 0xbc) by
    rw [hEM_last]; decide)]
  rw [ite_eq_right (show ¬ (Standards.first (8 * Standards.ceilDiv emBits 8 - emBits)
      (Standards.bitsMsb ((Standards.first (Standards.ceilDiv emBits 8 - H.L - 1) EM.toList
        (by simp; omega))[0]'(by omega))).toList (by simp [Standards.ceilDiv]; omega) ≠
      Standards.zeros (8 * Standards.ceilDiv emBits 8 - emBits)) by
    simp only [hfirst_mDB, hzeros, ne_eq, not_true_eq_false, not_false_eq_true])]
  rw [hfirst_H, hmgf]
  dsimp only
  rw [ite_eq_right (show ¬ (Standards.first (Standards.ceilDiv emBits 8 - H.L - sLen - 2)
      (Standards.Rfc8017.clearLeft (8 * Standards.ceilDiv emBits 8 - emBits)
        (Standards.first (Standards.ceilDiv emBits 8 - H.L - 1) EM.toList (by simp; omega) ^^^ dbMask)
        (by omega)).toList (by simp; omega) ≠
      Vector.replicate (Standards.ceilDiv emBits 8 - H.L - sLen - 2) 0x00 ∨
      (Standards.Rfc8017.clearLeft (8 * Standards.ceilDiv emBits 8 - emBits)
        (Standards.first (Standards.ceilDiv emBits 8 - H.L - 1) EM.toList (by simp; omega) ^^^ dbMask)
        (by omega))[Standards.ceilDiv emBits 8 - H.L - sLen - 1 - 1]'(by omega) ≠ 0x01) by
    simp only [hfirst_mDB, hclear, hPS_ok, hsep_ok, ne_eq, not_true_eq_false, or_self, not_false_eq_true])]
  rw [decide_eq_true_iff]
  simp only [hfirst_mDB, hclear, hsalt_ok]
  exact hHval

/-- Honest `EMSA_PSS_ENCODE` outputs always pass `EMSA_PSS_VERIFY`. -/
theorem emsa_pss_verify_of_encode {H : Standards.Hash} {MGF : Standards.Rfc8017.MGF}
    {sLen emBits : ℕ} {M : Standards.Bytes} {salt : Standards.RBG sLen}
    {h : 8 + H.L + sLen < H.max}
    {EM : Vector Standards.Byte (Standards.ceilDiv emBits 8)}
    (henc : Standards.Rfc8017.EMSA_PSS_ENCODE H MGF sLen M emBits salt h = some EM) :
    Standards.Rfc8017.EMSA_PSS_VERIFY H MGF sLen M emBits EM h = true := by
  set emLen := Standards.ceilDiv emBits 8
  unfold Standards.Rfc8017.EMSA_PSS_ENCODE at henc
  dsimp only [bind, Option.bind, pure] at henc
  by_cases hM : ¬ M.length < H.max
  · rw [dite_eq_left hM] at henc; cases henc
  · rw [dite_eq_right hM] at henc
    by_cases hem : emLen < H.L + sLen + 2
    · rw [dite_eq_left hem] at henc; cases henc
    · rw [dite_eq_right hem] at henc
      cases hsalt : salt with
      | none => rw [hsalt] at henc; cases henc
      | some saltVal =>
        rw [hsalt] at henc
        dsimp only at henc
        set mHash := H M (by omega)
        set M' := Standards.Rfc8017.octets (8 + H.L + sLen)
          ([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ mHash.toList ++ saltVal.toList)
        set Hval := H M' (by simp [M']; omega)
        set PS : Standards.Bytes := List.replicate (emLen - sLen - H.L - 2) 0x00
        set DB := Standards.Rfc8017.octets (emLen - H.L - 1) (PS ++ [0x01] ++ saltVal.toList)
        generalize hmgf : MGF Hval.toList (emLen - H.L - 1) = mgfRes at henc
        cases mgfRes with
        | none => cases henc
        | some dbMask =>
          simp only [Option.some.injEq] at henc
          subst henc
          set c := 8 * emLen - emBits
          have hc_lt : c < 8 := by unfold c emLen Standards.ceilDiv; omega
          have hdb_pos : 0 < emLen - H.L - 1 := by omega
          set maskedDB := Standards.Rfc8017.clearLeft c (DB ^^^ dbMask) hdb_pos
          set EM_vec := Standards.Rfc8017.octets emLen (maskedDB.toList ++ Hval.toList ++ [0xbc])
          have hEM_last : EM_vec[emLen - 1] = (0xbc : Standards.Byte) := by
            simp only [EM_vec, Standards.Rfc8017.octets, Vector.getElem_mk, List.getElem_toArray]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          have hfirst_mDB : Standards.first (emLen - H.L - 1) EM_vec.toList (by simp; omega) = maskedDB := by
            apply Vector.toList_inj.1
            simp only [Standards.toList_first, EM_vec, Standards.Rfc8017.octets, Vector.toList_mk,
              List.append_assoc]
            rw [List.take_left' (by simp)]
          have hfirst_H : Standards.first H.L (EM_vec.toList.drop (emLen - H.L - 1)) (by simp; omega) = Hval := by
            apply Vector.toList_inj.1
            simp only [Standards.toList_first, EM_vec, Standards.Rfc8017.octets, Vector.toList_mk,
              List.append_assoc]
            rw [List.drop_left' (by simp), List.take_left' (by simp)]
          have hDB0 : DB[0] &&& ((0xff : Standards.Byte) >>> c) = DB[0] := by
            have hbyte0 : DB[0] = (0x00 : Standards.Byte) ∨ DB[0] = (0x01 : Standards.Byte) := by
              simp only [DB, Standards.Rfc8017.octets, Vector.getElem_mk, List.getElem_toArray,
                List.append_assoc, PS]
              by_cases hps : emLen - sLen - H.L - 2 = 0
              · right; simp [hps]
              · left
                rw [List.getElem_append_left (by simp; omega)]
                simp
            rcases hbyte0 with h0 | h1
            · rw [h0]; simp
            · rw [h1]; exact byte_one_and_mask hc_lt
          have hclear : Standards.Rfc8017.clearLeft c (maskedDB ^^^ dbMask) hdb_pos = DB :=
            clearLeft_idempotent_of_masked c hdb_pos DB dbMask hDB0
          have hzeros : Standards.first c (Standards.bitsMsb maskedDB[0]).toList (by simp; omega) =
              Standards.zeros c := by
            simp only [maskedDB, Standards.Rfc8017.clearLeft, Vector.getElem_set_self]
            exact first_bitsMsb_masked_eq_zeros _ hc_lt
          have hPS_ok : Standards.first (emLen - H.L - sLen - 2) DB.toList (by simp; omega) =
              Vector.replicate (emLen - H.L - sLen - 2) 0x00 := by
            apply Vector.toList_inj.1
            simp only [Standards.toList_first, DB, Standards.Rfc8017.octets, Vector.toList_mk,
              Vector.toList_replicate, List.append_assoc, PS,
              show emLen - sLen - H.L - 2 = emLen - H.L - sLen - 2 by omega]
            rw [List.take_left' (by simp)]
          have hsep_ok : DB[emLen - H.L - sLen - 1 - 1]'(by omega) = (0x01 : Standards.Byte) := by
            simp only [DB, Standards.Rfc8017.octets, Vector.getElem_mk, List.getElem_toArray,
              List.append_assoc, PS]
            rw [List.getElem_append_right (by simp; omega)]
            have hidx : emLen - H.L - sLen - 1 - 1 - (emLen - sLen - H.L - 2) = 0 := by omega
            simp [hidx]
          have hsalt_ok : Standards.Rfc8017.octets sLen
              (DB.toList.drop (emLen - H.L - 1 - sLen)) (by simp; omega) = saltVal := by
            apply Vector.toList_inj.1
            simp only [DB, Standards.Rfc8017.octets, Vector.toList_mk, PS]
            rw [List.drop_left' (by simp; omega)]
          exact emsa_pss_verify_of_parts hM hem EM_vec maskedDB DB dbMask Hval saltVal
            hEM_last hfirst_mDB hfirst_H hzeros hmgf hclear hPS_ok hsep_ok hsalt_ok rfl

/-- **RFC 9474 Section 4.2 (`Blind`) ↔ `ChaumBlindRSA.blind` (`Scheme.lean` & `ChaumBlindRSA.lean`)**:
when `EMSA_PSS_ENCODE` produces `encoded_msg` with `m = OS2IP encoded_msg` coprime to `N = desc.modulus`
and `r ∈ [1, N)` is coprime to `N`, `Standards.Rfc9474.Blind` succeeds with `(blinded_msg, inv)`
matching both `Cslib.Crypto.ChaumBlindRSA.blind` and `Cslib.Crypto.Protocols.ChaumBlindRSA.blind`
and returning the exact inverse `inv = BinaryGcd.modInv r N % N = (r⁻¹ : (ZMod N)ˣ).val`. -/
theorem rfc9474_blind_equiv (desc : RSADesc) (P : Standards.Rfc9474.Parameters)
    (msg : Standards.Bytes) (salt : Standards.RBG P.salt_len)
    (r : Standards.Rfc9474.random_integer_uniform 1 (rsadescToStdPub desc).n)
    {encoded_msg : Vector Standards.Byte
      (Standards.ceilDiv (Standards.Rfc9474.bit_len (rsadescToStdPub desc).n - 1) 8)}
    (henc : Standards.Rfc8017.EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg
      (Standards.Rfc9474.bit_len (rsadescToStdPub desc).n - 1) salt P.takes = some encoded_msg)
    (hm_cop : Nat.Coprime (Standards.Rfc9474.bytes_to_int encoded_msg.toList) desc.modulus)
    (hr_cop : Nat.Coprime r.val desc.modulus) :
    let pk := rsadescToStdPub desc
    let m := Standards.Rfc9474.bytes_to_int encoded_msg.toList
    let m_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime m hm_cop
    let r_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime r.val hr_cop
    ∃ blinded_msg inv,
      Standards.Rfc9474.Blind P pk msg salt r = some (blinded_msg, inv) ∧
      Standards.Rfc9474.bytes_to_int blinded_msg.toList =
        Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val ∧
      Standards.Rfc9474.bytes_to_int blinded_msg.toList =
        (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u) : ℕ) ∧
      inv = ((r_u⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val ∧
      inv = BinaryGcd.modInv r.val desc.modulus % desc.modulus := by
  intro pk m m_u r_u
  have hm_lt : m < desc.modulus := os2ip_emsa_pss_encode_lt desc.modulus_gt_one henc
  have hr_lt : r.val < desc.modulus := r.property.2
  have hcop_bool : Standards.Rfc9474.is_coprime m desc.modulus = true := by
    simp [Standards.Rfc9474.is_coprime, m, hm_cop.gcd_eq_one]
  obtain ⟨hinv_unit, hinv_mod⟩ := rfc9474_inverse_mod_eq_some (n := pk.n) desc.modulus_gt_one hr_cop
  have hrsavp : Standards.Rfc8017.RSAVP1 pk r.val = some (rsaEval desc.modulus desc.e r.val) := by
    unfold Standards.Rfc8017.RSAVP1 pk rsadescToStdPub
    simp only [hr_lt, not_true_eq_false, ↓reduceIte]
    rw [Standards.powMod_eq]
    rfl
  have hz_eq : (Standards.mod ((m : ℤ) * (rsaEval desc.modulus desc.e r.val : ℤ)) desc.modulus).val =
      Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val := by
    have hcast : ((m : ℤ) * (rsaEval desc.modulus desc.e r.val : ℤ)) =
        ↑(m * rsaEval desc.modulus desc.e r.val) := by push_cast; rfl
    rw [hcast, mod_nat_val]
    rfl
  have hz_lt : Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val < desc.modulus :=
    Nat.mod_lt _ desc.modulus_pos
  obtain ⟨bmsg, hbmsg_i2osp, hbmsg_os2ip⟩ := os2ip_i2osp_eq (lt_pow_k_of_lt hz_lt)
  have hmu_val : (desc.unitResidue m_u : ℕ) = m := by
    simp [RSADesc.unitResidue, m_u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hm_lt]
  have hru_val : (desc.unitResidue r_u : ℕ) = r.val := by
    simp [RSADesc.unitResidue, r_u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt]
  have hunit_blind :
      Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val =
        (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u) : ℕ) := by
    have h := Cslib.Crypto.ChaumBlindRSA.blind_eq_zmodUnits desc m_u r_u
    rw [hmu_val, hru_val] at h
    exact h
  refine ⟨bmsg, ((r_u⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val, ?_, hbmsg_os2ip,
    hbmsg_os2ip.trans hunit_blind, rfl, ?_⟩
  · unfold Standards.Rfc9474.Blind
    dsimp only [bind, Option.bind, pure]
    rw [henc]
    dsimp only
    rw [show Standards.Rfc9474.is_coprime (Standards.Rfc9474.bytes_to_int encoded_msg.toList) pk.n = true
      from hcop_bool]
    rw [ite_eq_right (by decide : true ≠ false), hinv_unit]
    dsimp only
    rw [hrsavp]
    dsimp only
    rw [show (Standards.mod (↑m * ↑(rsaEval desc.modulus desc.e ↑r)) ↑pk.n).val =
      Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val from hz_eq]
    rw [show Standards.Rfc9474.int_to_bytes (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val)
      (Standards.Rfc9474.modulus_len pk) = some bmsg from hbmsg_i2osp]
    rfl
  · exact Option.some.inj (hinv_unit.symm.trans hinv_mod)

/-- **RFC 9474 Section 4.2 step 8 (`blindingError`)**:
when `¬ Nat.Coprime r n`, `Standards.Rfc9474.Blind` returns `none` (whereas `Scheme.lean`
`unblind` is total and `Protocols/ChaumBlindRSA.lean` excludes non-units at the type level). -/
theorem rfc9474_blind_error_when_not_coprime (desc : RSADesc) (P : Standards.Rfc9474.Parameters)
    (msg : Standards.Bytes) (salt : Standards.RBG P.salt_len)
    (r : Standards.Rfc9474.random_integer_uniform 1 (rsadescToStdPub desc).n)
    (hr_ncop : ¬ Nat.Coprime r.val desc.modulus) :
    Standards.Rfc9474.Blind P (rsadescToStdPub desc) msg salt r = none := by
  have hinv := rfc9474_inverse_mod_eq_none (n := (rsadescToStdPub desc).n) desc.modulus_gt_one hr_ncop
  unfold Standards.Rfc9474.Blind
  simp only [bind, Option.bind, pure]
  cases Standards.Rfc8017.EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg
      (Standards.Rfc9474.bit_len (rsadescToStdPub desc).n - 1) salt P.takes with
  | none => rfl
  | some em =>
    dsimp only
    split_ifs
    · rfl
    · simp [hinv]

/-- **RFC 9474 Section 4.3 (`BlindSign`) ↔ `ChaumBlindRSA.blindSign` (`Scheme.lean` & `ChaumBlindRSA.lean`)**:
for any valid `RSADesc` and any `blinded_msg` with `m := bytes_to_int blinded_msg < desc.modulus`,
the RFC 9474 Section 4.3 step 3-4 fault check (`RSAVP1 pk s == m`) automatically passes and
`Standards.Rfc9474.BlindSign` returns `some blind_sig` whose integer value agrees with both
`Cslib.Crypto.ChaumBlindRSA.blindSign` and `Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign`. -/
theorem rfc9474_blindSign_equiv (desc : RSADesc) (blinded_msg : Standards.Bytes)
    (hm_lt : Standards.Rfc9474.bytes_to_int blinded_msg < desc.modulus) :
    let pk := rsadescToStdPub desc
    let sk := rsadescToStdPriv desc
    let m := Standards.Rfc9474.bytes_to_int blinded_msg
    ∃ blind_sig : Vector Standards.Byte (Standards.Rfc9474.modulus_len pk),
      Standards.Rfc9474.BlindSign pk sk blinded_msg = some blind_sig ∧
      Standards.Rfc9474.bytes_to_int blind_sig.toList =
        Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc) m ∧
      (∀ hm_cop : Nat.Coprime m desc.modulus,
        Standards.Rfc9474.bytes_to_int blind_sig.toList =
          (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign desc.d
            (ZMod.unitOfCoprime m hm_cop)) : ℕ)) := by
  intro pk sk m
  have hrsasp : Standards.Rfc8017.RSASP1 sk m = some (rsaInvert desc.modulus desc.d m) :=
    (rsaSignature_sign_equiv_rsasp1 desc (fun _ : Unit => m) () hm_lt).1
  have hs_lt : rsaInvert desc.modulus desc.d m < desc.modulus := Nat.mod_lt _ desc.modulus_pos
  have hrsavp : Standards.Rfc8017.RSAVP1 pk (rsaInvert desc.modulus desc.d m) = some m := by
    unfold Standards.Rfc8017.RSAVP1 pk rsadescToStdPub
    simp only [hs_lt, not_true_eq_false, ↓reduceIte]
    rw [Standards.powMod_eq]
    exact congrArg some (rsaEval_rsaInvert desc hm_lt)
  obtain ⟨bsig, hbsig_i2osp, hbsig_os2ip⟩ := os2ip_i2osp_eq (lt_pow_k_of_lt hs_lt)
  let bsig' : Vector Standards.Byte (Standards.Rfc9474.modulus_len pk) := bsig
  have hbsig_int : Standards.Rfc9474.bytes_to_int bsig'.toList =
      Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc) m :=
    hbsig_os2ip
  refine ⟨bsig', ?_, hbsig_int, ?_⟩
  · unfold Standards.Rfc9474.BlindSign
    dsimp only [bind, Option.bind, pure]
    rw [hrsasp]
    dsimp only
    rw [hrsavp]
    dsimp only
    rw [ite_eq_right (not_not.mpr rfl)]
    exact hbsig_i2osp
  · intro hm_cop
    rw [hbsig_int]
    have hm_lt' : m < desc.modulus := hm_lt
    have hmu_val : (desc.unitResidue (ZMod.unitOfCoprime m hm_cop) : ℕ) = m := by
      simp [RSADesc.unitResidue, ZMod.coe_unitOfCoprime, Nat.mod_eq_of_lt hm_lt']
    have h := Cslib.Crypto.ChaumBlindRSA.blindSign_eq_zmodUnits desc (ZMod.unitOfCoprime m hm_cop)
    rw [hmu_val] at h
    exact h

/-- **RFC 9474 Section 4.3 fault-guard separation**:
when a mismatched or faulted private exponent `d_bad` is supplied, `Standards.Rfc9474.BlindSign`
detects `m ≠ RSAVP1 pk s` and returns `none` (RFC 9474 Section 4.3 step 4 / Section 7.1), whereas
`Cslib.Crypto.ChaumBlindRSA.blindSign` returns a raw residue without checking against `pk`. -/
theorem rfc9474_blindSign_fault_guard_separation :
    let pk : Standards.Rfc8017.PublicKey := ⟨⟨15, by decide⟩, ⟨3, by decide⟩⟩
    let sk_bad : Standards.Rfc8017.PrivateKey := .first ⟨15, by decide⟩ ⟨1, by decide⟩
    let blinded_msg : Standards.Bytes := [0x02]
    Standards.Rfc9474.BlindSign pk sk_bad blinded_msg = none ∧
      Cslib.Crypto.ChaumBlindRSA.blindSign ⟨15, 1⟩ (Standards.Rfc9474.bytes_to_int blinded_msg) = 2 := by
  intro pk sk_bad blinded_msg
  have hm : Standards.Rfc9474.bytes_to_int blinded_msg = 2 := by decide
  constructor
  · unfold Standards.Rfc9474.BlindSign
    dsimp only [bind, Option.bind, pure]
    rw [hm]
    have hs : Standards.Rfc8017.RSASP1 sk_bad 2 = some 2 := by
      unfold Standards.Rfc8017.RSASP1 sk_bad Standards.Rfc8017.PrivateKey.n
      simp only [show 2 < 15 by decide, not_true_eq_false, ↓reduceIte]
      rw [Standards.powMod_eq]
    have hv : Standards.Rfc8017.RSAVP1 pk 2 = some 8 := by
      unfold Standards.Rfc8017.RSAVP1 pk
      simp only [show 2 < 15 by decide, not_true_eq_false, ↓reduceIte]
      rw [Standards.powMod_eq]
    rw [hs]
    dsimp only
    rw [hv]
    dsimp only
    rw [ite_eq_left (by decide : 2 ≠ 8)]
  · rw [hm]
    decide

/-- **RFC 9474 Section 4.4 (`Finalize` unblinding step) ↔ `ChaumBlindRSA.unblind`**:
for any `blind_sig` of length `modulus_len pk`, `z := bytes_to_int blind_sig`, and coprime
`r ∈ [1, N)` with `inverse_mod r n = some inv`, the unblinding calculation `(z * inv) mod n` in
`Standards.Rfc9474.Finalize` step 3 equals `Cslib.Crypto.ChaumBlindRSA.unblind desc.publicKey r z`
(and agrees with `Protocols.ChaumBlindRSA.unblind` on unit `z`). -/
theorem rfc9474_finalize_unblind_equiv (desc : RSADesc) (P : Standards.Rfc9474.Parameters)
    (msg blind_sig : Standards.Bytes)
    (hlen : blind_sig.length = Standards.Rfc9474.modulus_len (rsadescToStdPub desc))
    (r : Standards.Rfc9474.random_integer_uniform 1 (rsadescToStdPub desc).n)
    (hr_cop : Nat.Coprime r.val desc.modulus)
    {inv : ℕ} (hinv : Standards.Rfc9474.inverse_mod r.val (rsadescToStdPub desc).n = some inv) :
    let pk := rsadescToStdPub desc
    let z := Standards.Rfc9474.bytes_to_int blind_sig
    let s := Cslib.Crypto.ChaumBlindRSA.unblind desc.publicKey r.val z
    (Standards.mod ((z : ℤ) * (inv : ℤ)) desc.modulus).val = s ∧
    (z < desc.modulus → ∀ (hz_cop : Nat.Coprime z desc.modulus),
      s = (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.unblind
        (ZMod.unitOfCoprime z hz_cop) (ZMod.unitOfCoprime r.val hr_cop)) : ℕ)) ∧
    (∃ sig_vec : Vector Standards.Byte (Standards.Rfc9474.modulus_len pk),
      Standards.Rfc9474.int_to_bytes s (Standards.Rfc9474.modulus_len pk) = some sig_vec ∧
      Standards.Rfc9474.bytes_to_int sig_vec.toList = s ∧
      Standards.Rfc9474.Finalize P pk msg blind_sig inv =
        if Standards.Rfc9474.Verify P pk msg sig_vec.toList then some sig_vec else none) := by
  intro pk z s
  obtain ⟨_, hinv_mod⟩ := rfc9474_inverse_mod_eq_some (n := pk.n) desc.modulus_gt_one hr_cop
  have hinv_eq : inv = BinaryGcd.modInv r.val desc.modulus % desc.modulus :=
    Option.some.inj (hinv.symm.trans hinv_mod)
  have hs_eq : (Standards.mod ((z : ℤ) * (inv : ℤ)) desc.modulus).val = s := by
    have hcast : ((z : ℤ) * (inv : ℤ)) = ↑(z * inv) := by push_cast; rfl
    rw [hcast, mod_nat_val, hinv_eq, Nat.mul_mod_mod]
    rfl
  have hs_lt : s < desc.modulus := Nat.mod_lt _ desc.modulus_pos
  obtain ⟨sig_vec, hsig_i2osp, hsig_os2ip⟩ := os2ip_i2osp_eq (lt_pow_k_of_lt hs_lt)
  refine ⟨hs_eq, ?_, sig_vec, hsig_i2osp, hsig_os2ip, ?_⟩
  · intro hz_lt hz_cop
    have hr_lt : r.val < desc.modulus := r.property.2
    have hzu : (desc.unitResidue (ZMod.unitOfCoprime z hz_cop) : ℕ) = z := by
      simp [RSADesc.unitResidue, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hz_lt]
    have hru : (desc.unitResidue (ZMod.unitOfCoprime r.val hr_cop) : ℕ) = r.val := by
      simp [RSADesc.unitResidue, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt]
    have h := Cslib.Crypto.ChaumBlindRSA.unblind_eq_zmodUnits desc
      (ZMod.unitOfCoprime r.val hr_cop) (ZMod.unitOfCoprime z hz_cop)
    rw [hru, hzu] at h
    exact h
  · unfold Standards.Rfc9474.Finalize Standards.Rfc9474.Verify
    dsimp only [bind, Option.bind, pure]
    rw [ite_eq_right (not_not.mpr hlen)]
    rw [show (Standards.mod ((Standards.Rfc9474.bytes_to_int blind_sig : ℤ) * (inv : ℤ)) pk.n).val = s
      from hs_eq]
    rw [show Standards.Rfc9474.int_to_bytes s (Standards.Rfc9474.modulus_len pk) = some sig_vec
      from hsig_i2osp]

/-- **End-to-end RFC 9474 Blind → BlindSign → Finalize algebraic identity & full protocol equivalence**:
for any valid `RSADesc`, any `Standards.Rfc9474.Parameters`, any `msg`/`salt` whose `EMSA_PSS_ENCODE`
yields a unit `m = OS2IP encoded_msg`, and any unit blinding factor `r ∈ [1, N)`:
1. `Standards.Rfc9474.Blind`, `BlindSign`, and `Finalize` all succeed;
2. The resulting signature integer `OS2IP sig` equals:
   - `ChaumBlindRSA.unblind pk r (ChaumBlindRSA.blindSign sk (ChaumBlindRSA.blind pk m r))` (`Scheme.lean`),
   - `(Protocols.ChaumBlindRSA.unblind (blindSign d (blind e m_u r_u)) r_u).val` (`ChaumBlindRSA.lean`),
   - and the direct RSA signature `m ^ d % N`;
3. It passes `ChaumBlindRSA.verify`, `Protocols.ChaumBlindRSA.verifyBool`, `Rfc8017.RSAVP1`, and
   `Standards.Rfc9474.Verify`. -/
theorem rfc9474_blind_sign_finalize_equiv (desc : RSADesc) (P : Standards.Rfc9474.Parameters)
    (msg : Standards.Bytes) (salt : Standards.RBG P.salt_len)
    (r : Standards.Rfc9474.random_integer_uniform 1 (rsadescToStdPub desc).n)
    {encoded_msg : Vector Standards.Byte
      (Standards.ceilDiv (Standards.Rfc9474.bit_len (rsadescToStdPub desc).n - 1) 8)}
    (henc : Standards.Rfc8017.EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg
      (Standards.Rfc9474.bit_len (rsadescToStdPub desc).n - 1) salt P.takes = some encoded_msg)
    (hm_cop : Nat.Coprime (Standards.Rfc9474.bytes_to_int encoded_msg.toList) desc.modulus)
    (hr_cop : Nat.Coprime r.val desc.modulus) :
    let pk := rsadescToStdPub desc
    let sk := rsadescToStdPriv desc
    let m := Standards.Rfc9474.bytes_to_int encoded_msg.toList
    let m_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime m hm_cop
    let r_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime r.val hr_cop
    let s_alg := Cslib.Crypto.ChaumBlindRSA.unblind desc.publicKey r.val
      (Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc)
        (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey m r.val))
    ∃ blinded_msg inv blind_sig sig,
      Standards.Rfc9474.Blind P pk msg salt r = some (blinded_msg, inv) ∧
      Standards.Rfc9474.BlindSign pk sk blinded_msg.toList = some blind_sig ∧
      Standards.Rfc9474.Finalize P pk msg blind_sig.toList inv = some sig ∧
      Standards.Rfc9474.bytes_to_int sig.toList = s_alg ∧
      s_alg = (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.unblind
        (Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign desc.d
          (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u)) r_u) : ℕ) ∧
      s_alg = m ^ desc.d % desc.modulus ∧
      Cslib.Crypto.ChaumBlindRSA.verify desc.publicKey m s_alg = true ∧
      Standards.Rfc9474.Verify P pk msg sig.toList = true := by
  intro pk sk m m_u r_u s_alg
  obtain ⟨bmsg, inv, hblind, hbmsg_int, _, hinv_unit, _⟩ :=
    rfc9474_blind_equiv desc P msg salt r henc hm_cop hr_cop
  have hbmsg_lt : Standards.Rfc9474.bytes_to_int bmsg.toList < desc.modulus := by
    rw [hbmsg_int]
    exact Nat.mod_lt _ desc.modulus_pos
  obtain ⟨bsig, hbsign, hbsig_int, _⟩ := rfc9474_blindSign_equiv desc bmsg.toList hbmsg_lt
  obtain ⟨hinv_std, _⟩ := rfc9474_inverse_mod_eq_some (n := pk.n) desc.modulus_gt_one hr_cop
  have hinv_eq : Standards.Rfc9474.inverse_mod r.val pk.n = some inv := by
    rw [hinv_std, hinv_unit]
    rfl
  obtain ⟨_, _, sig, _, hsig_int, hfin⟩ :=
    rfc9474_finalize_unblind_equiv desc P msg bsig.toList (by simp) r hr_cop hinv_eq
  have hm_lt : m < desc.modulus := os2ip_emsa_pss_encode_lt desc.modulus_gt_one henc
  have hr_lt : r.val < desc.modulus := r.property.2
  have hmu_val : (desc.unitResidue m_u : ℕ) = m := by
    simp [RSADesc.unitResidue, m_u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hm_lt]
  have hru_val : (desc.unitResidue r_u : ℕ) = r.val := by
    simp [RSADesc.unitResidue, r_u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt]
  have hs_alg_unit :
      s_alg = (desc.unitResidue (Cslib.Crypto.Protocols.ChaumBlindRSA.unblind
        (Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign desc.d
          (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u)) r_u) : ℕ) := by
    have h1 := Cslib.Crypto.ChaumBlindRSA.blind_eq_zmodUnits desc m_u r_u
    have h2 := Cslib.Crypto.ChaumBlindRSA.blindSign_eq_zmodUnits desc
      (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u)
    have h3 := Cslib.Crypto.ChaumBlindRSA.unblind_eq_zmodUnits desc r_u
      (Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign desc.d
        (Cslib.Crypto.Protocols.ChaumBlindRSA.blind desc.e m_u r_u))
    rw [hmu_val, hru_val] at h1
    rw [← h1] at h2
    rw [hru_val, ← h2] at h3
    exact h3
  have hs_alg_pow : s_alg = m ^ desc.d % desc.modulus := by
    rw [hs_alg_unit,
      Cslib.Crypto.Protocols.ChaumBlindRSA.unblind_blindSign_blind
        (Cslib.Crypto.Protocols.ChaumBlindRSA.validKey_zmodUnits_of_mul_primes
          desc.hp desc.hq desc.hpq desc.hed) m_u r_u]
    have h1 := Cslib.Crypto.ChaumBlindRSA.blindSign_eq_zmodUnits desc m_u
    rw [hmu_val] at h1
    exact h1.symm
  have hsig_eq_alg : Standards.Rfc9474.bytes_to_int sig.toList = s_alg := by
    rw [hsig_int, hbsig_int, hbmsg_int]
  have hver_scheme : Cslib.Crypto.ChaumBlindRSA.verify desc.publicKey m s_alg = true := by
    have h := Cslib.Crypto.ChaumBlindRSA.verify_unblind_blindSign_blind desc m_u r_u
    rw [hmu_val, hru_val] at h
    exact h
  have hver_rfc : Standards.Rfc9474.Verify P pk msg sig.toList = true := by
    unfold Standards.Rfc9474.Verify Standards.Rfc8017.RSASSA_PSS_VERIFY
    have hsig_len : sig.toList.length = Standards.Rfc8017.k pk.n := by
      simp [Standards.Rfc9474.modulus_len, pk]
    dsimp only [Id.run, pure]
    rw [ite_eq_right (not_not.mpr hsig_len)]
    have hs_lt : s_alg < desc.modulus := by rw [hs_alg_pow]; exact Nat.mod_lt _ desc.modulus_pos
    have hrsavp : Standards.Rfc8017.RSAVP1 pk (Standards.Rfc8017.OS2IP sig.toList) = some m := by
      rw [show Standards.Rfc8017.OS2IP sig.toList = s_alg from hsig_eq_alg]
      unfold Standards.Rfc8017.RSAVP1 pk rsadescToStdPub
      simp only [hs_lt, not_true_eq_false, ↓reduceIte]
      rw [Standards.powMod_eq, hs_alg_pow]
      exact congrArg some (rsaEval_rsaInvert desc hm_lt)
    have hi2osp : Standards.Rfc8017.I2OSP m
        (Standards.ceilDiv (Standards.Rfc8017.modBits pk.n - 1) 8) = some encoded_msg :=
      i2osp_os2ip_eq encoded_msg
    rw [hrsavp]
    dsimp only
    rw [hi2osp]
    exact emsa_pss_verify_of_encode henc
  rw [hver_rfc] at hfin
  simp only [↓reduceIte] at hfin
  exact ⟨bmsg, inv, bsig, sig, hblind, hbsign, hfin, hsig_eq_alg, hs_alg_unit, hs_alg_pow,
    hver_scheme, hver_rfc⟩

/-- **Unconditional blindness bridge (RFC 9474 Section 7.3 ↔ `Protocols/ChaumBlindRSA.lean`)**:
for every valid `RSADesc` and every unit message digest `m_u : (ZMod desc.modulus)ˣ`, the
blinding distribution `blindDist desc.e m_u` underlying RFC 9474 Section 4.2 step 10 is identically
uniform over `(ZMod desc.modulus)ˣ`. -/
theorem rfc9474_blindDist_uniform (desc : RSADesc) (m_u : (ZMod desc.modulus)ˣ) :
    Cslib.Crypto.Protocols.ChaumBlindRSA.blindDist desc.e m_u =
      PMF.uniformOfFintype (ZMod desc.modulus)ˣ := by
  have hcard : Fintype.card (ZMod desc.modulus)ˣ = desc.totient := by
    rw [ZMod.card_units_eq_totient,
      Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
  exact Cslib.Crypto.Protocols.ChaumBlindRSA.blindDist_eq_uniform (hcard ▸ desc.he) m_u

end Rfc9474BlindRSA

/-! ## Section 6: Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for Section 1 (`fips186_inverse_eq_some` and `rfc9474_inverse_mod_eq_some`):
`3⁻¹ mod 11 = 4` and `gcd(3, 11) = 1`, while `gcd(2, 6) = 2` yields `none`. -/
example :
    Standards.Fips186.inverse 3 11 = some 4 ∧
    Standards.Rfc9474.inverse_mod 3 ⟨11, by decide⟩ = some 4 ∧
    Standards.Rfc9474.inverse_mod 2 ⟨6, by decide⟩ = none := by
  have h1 : Standards.Fips186.inverse 3 11 = some 4 := by
    rw [fips186_inverse_eq_some (by decide) (by decide) (by decide : Nat.Coprime 3 11)]
    congr 1
    have hmul : (3 : ZMod 11) * (4 : ZMod 11) = 1 := by decide
    have hinv : (((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 11))⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 4 :=
      (Units.eq_inv_of_mul_eq_one_right (by simpa [ZMod.coe_unitOfCoprime, mul_comm] using hmul)).symm
    rw [hinv]; decide
  have h2 : Standards.Rfc9474.inverse_mod 3 ⟨11, by decide⟩ = some 4 := by
    unfold Standards.Rfc9474.inverse_mod
    rw [ite_eq_right (by decide : (11 : ℕ) ≠ 1), mod_nat_val]
    exact h1
  have h3 : Standards.Rfc9474.inverse_mod 2 ⟨6, by decide⟩ = none :=
    rfc9474_inverse_mod_eq_none (by decide) (by decide)
  exact ⟨h1, h2, h3⟩

/-- Non-vacuity witness for Section 3 (`p256_ecdsaSign_equiv` and `p256_ecdsaVerify_equiv`):
concrete P-256 secret key `d = 1`, nonce `k = 1`, empty message `[]` with SHA-256 produces a
signature `(r, s)` accepted by both `LindellECDSA.ecdsaVerify` and `Standards.Fips186.ECDSA.verify`. -/
example :
    ∃ (d k : Standards.Fips186.Interval Standards.Sp800186.P256.n) (r s : ℕ),
      Standards.Fips186.ECDSA.sign.pair Standards.Sp800186.P256 d
        (Standards.Fips186.ECDSA.sign.e Standards.Sp800186.P256.n
          (Standards.Fips186.SHA256.Hash [] (by decide)).toList) k = some (r, s) ∧
      Standards.Fips186.ECDSA.verify Standards.Sp800186.P256 Standards.Fips186.SHA256 [] r s
        (Standards.Sp800186.P256.mul d.val Standards.Sp800186.P256.G) (by decide) = true := by
  let d : Standards.Fips186.Interval Cslib.Crypto.P256.p256N := ⟨1, by decide +kernel⟩
  let k : Standards.Fips186.Interval Cslib.Crypto.P256.p256N := ⟨1, by decide +kernel⟩
  let e := Standards.Fips186.ECDSA.sign.e Standards.Sp800186.P256.n
    (Standards.Fips186.SHA256.Hash [] (by decide)).toList
  let sig := ecdsaSign Cslib.Crypto.P256.subgroupGenerator p256Rx
    (intervalToUnit d) (intervalToUnit k) (e : ZMod Cslib.Crypto.P256.p256N)
  have hd1 : ((intervalToUnit d : (ZMod Cslib.Crypto.P256.p256N)ˣ) : ZMod Cslib.Crypto.P256.p256N) = 1 := by
    simp [intervalToUnit, ZMod.coe_unitOfCoprime, d]
  have hk1 : ((intervalToUnit k : (ZMod Cslib.Crypto.P256.p256N)ˣ) : ZMod Cslib.Crypto.P256.p256N) = 1 := by
    simp [intervalToUnit, ZMod.coe_unitOfCoprime, k]
  have hrxG : p256Rx Cslib.Crypto.P256.subgroupGenerator =
      (Cslib.Crypto.P256.p256GxNat : ZMod Cslib.Crypto.P256.p256N) := by
    simp [p256Rx, ecRx, Cslib.Crypto.P256.subgroupGenerator, Cslib.Crypto.P256.G,
      Cslib.Crypto.P256.Gx,
      ZMod.val_natCast_of_lt (by decide +kernel : Cslib.Crypto.P256.p256GxNat < Cslib.Crypto.P256.p256P)]
  have hr : sig.1 ≠ 0 := by
    have hval : sig.1 = (Cslib.Crypto.P256.p256GxNat : ZMod Cslib.Crypto.P256.p256N) := by
      simp only [sig, ecdsaSign, hk1, one_smul, hrxG]
    rw [hval]
    intro h0
    exact absurd ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by decide +kernel)
  have hs : sig.2 ≠ 0 := by
    have h1 : sig.2 = (e : ZMod Cslib.Crypto.P256.p256N) +
        (Cslib.Crypto.P256.p256GxNat : ZMod Cslib.Crypto.P256.p256N) := by
      simp only [sig, ecdsaSign, hk1, hd1, one_smul, inv_one, one_mul, mul_one, hrxG]
    rw [h1]
    intro h0
    have hnat : (e + Cslib.Crypto.P256.p256GxNat) % Cslib.Crypto.P256.p256N = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa [Nat.cast_add] using h0))
    exact absurd hnat (by decide +kernel)
  refine ⟨⟨d.val, p256N_eq_std ▸ d.property⟩, ⟨k.val, p256N_eq_std ▸ k.property⟩,
    sig.1.val, sig.2.val, p256_ecdsaSign_equiv d k e, ?_⟩
  have hQ : Standards.Sp800186.P256.mul d.val Standards.Sp800186.P256.G =
      transportPoint p256P_eq_std
        (pointToStd (ecdsaPublicKey Cslib.Crypto.P256.subgroupGenerator (intervalToUnit d)).val) :=
    (p256_ecdsaPublicKey_equiv d).symm
  rw [hQ]
  have hv := p256_ecdsaVerify_equiv Standards.Fips186.SHA256 [] (by decide)
    (ecdsaPublicKey Cslib.Crypto.P256.subgroupGenerator (intervalToUnit d))
    (Int.natCast_nonneg sig.1.val) (Int.ofNat_lt.mpr (ZMod.val_lt sig.1))
    (Int.natCast_nonneg sig.2.val) (Int.ofNat_lt.mpr (ZMod.val_lt sig.2))
  have he_eq : Standards.Fips186.ECDSA.verify.e Standards.Sp800186.P256.n
      (Standards.Fips186.SHA256.Hash [] (by decide)).toList = e :=
    (fips186_sign_e_eq_verify_e (p256N_eq_std ▸ Cslib.Crypto.P256.p256N_prime)
      (by decide +kernel) _).symm
  rw [hv]
  simpa only [he_eq, Int.toNat_natCast, ZMod.natCast_zmod_val] using
    ecdsaVerify_ecdsaSign Cslib.Crypto.P256.subgroupGenerator p256Rx
      (intervalToUnit d) (intervalToUnit k) (e : ZMod Cslib.Crypto.P256.p256N) hr hs

/-- Non-vacuity witness for Sections 4 and 5 (`rsaSignature_sign_equiv_rsasp1`,
`rfc9474_blindSign_equiv`, and `rfc9474_blindDist_uniform`): concrete RSA key
`p = 5, q = 11, N = 55, e = 3, d = 27` with unit digest `m = 2` and blinding factor `r = 7`. -/
example :
    ∃ (desc : RSADesc),
      desc.modulus = 55 ∧ desc.e = 3 ∧ desc.d = 27 ∧
      Standards.Rfc8017.RSASP1 (rsadescToStdPriv desc) 2 = some (rsaInvert 55 27 2) ∧
      (rsaSignature desc (fun _ : Unit => 2)).verify desc.publicKey () (rsaInvert 55 27 2) = true ∧
      Cslib.Crypto.ChaumBlindRSA.verify desc.publicKey 2
        (Cslib.Crypto.ChaumBlindRSA.unblind desc.publicKey 7
          (Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc)
            (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7))) = true ∧
      ∃ bsig,
        Standards.Rfc9474.BlindSign (rsadescToStdPub desc) (rsadescToStdPriv desc)
          [BitVec.ofNat 8 (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7)] = some bsig ∧
        Standards.Rfc9474.bytes_to_int bsig.toList =
          Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc)
            (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7) := by
  let desc : RSADesc := ⟨5, 11, 3, 27, by decide, by decide, by decide, by decide, by decide⟩
  let m_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let r_u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime 7 (by decide)
  have hmu : (desc.unitResidue m_u : ℕ) = 2 := by
    simp [RSADesc.unitResidue, m_u, ZMod.coe_unitOfCoprime, desc]
    decide
  have hru : (desc.unitResidue r_u : ℕ) = 7 := by
    simp [RSADesc.unitResidue, r_u, ZMod.coe_unitOfCoprime, desc]
    decide
  have hver_blind :
      Cslib.Crypto.ChaumBlindRSA.verify desc.publicKey 2
        (Cslib.Crypto.ChaumBlindRSA.unblind desc.publicKey 7
          (Cslib.Crypto.ChaumBlindRSA.blindSign (Cslib.Crypto.ChaumBlindRSA.signingKeyOfDesc desc)
            (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7))) = true := by
    have h := Cslib.Crypto.ChaumBlindRSA.verify_unblind_blindSign_blind desc m_u r_u
    rw [hmu, hru] at h
    exact h
  have hbm_val : Standards.Rfc9474.bytes_to_int
      [BitVec.ofNat 8 (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7)] =
      Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7 := by
    decide
  have hbm_lt : Standards.Rfc9474.bytes_to_int
      [BitVec.ofNat 8 (Cslib.Crypto.ChaumBlindRSA.blind desc.publicKey 2 7)] < desc.modulus := by
    rw [hbm_val]
    exact Nat.mod_lt _ desc.modulus_pos
  obtain ⟨bsig, hbsig_eq, hbsig_int, _⟩ := rfc9474_blindSign_equiv desc _ hbm_lt
  refine ⟨desc, rfl, rfl, rfl,
    (rsaSignature_sign_equiv_rsasp1 desc (fun _ : Unit => 2) () (by decide)).1,
    by decide, hver_blind, bsig, hbsig_eq, ?_⟩
  rwa [hbm_val] at hbsig_int

end NonVacuity

end SpecEquiv.Fips186Rfc9474Abstract
