/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Arith
public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.OnePort
public import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure

/-!
# Calibration standards with lumped models, and certified separation on a band

The calibration kit of a reflectometer (a vector network analyzer is the usual instance) defines its
standards by lumped models. The open is a fringing capacitance `C (ω)`, a polynomial in the
frequency (LibreVNA's `C0 + C1 f + C2 f² + C3 f³` in the frequency `f`, `calstandard.cpp`,
line 188; here the coefficients are those of the polynomial in the angular frequency `ω = 2π f`),
the short an inductance `L (ω)`, and the load a resistance with a series inductance. With
reference impedance `Z₀`, their reflection coefficients are

* open: `Γ = (1 - i X) / (1 + i X)` with `X = ω Z₀ C (ω)` (`FreqRatFun.openStd`);
* short: `Γ = (i X - Z₀) / (i X + Z₀)` with `X = ω L (ω)` (`FreqRatFun.shortStd`);
* load: `Γ = (R - Z₀ + i X) / (R + Z₀ + i X)` with `X = ω L (ω)` (`FreqRatFun.loadStd`).

The open and the short have modulus `1` (`FreqRatFun.norm_eval_openStd`,
`FreqRatFun.norm_eval_shortStd`), and the load is passive for `R ≥ 0`, `Z₀ > 0`
(`FreqRatFun.norm_eval_loadStd_le_one`).

Each is a `FreqRatFun`: a complex-valued rational function `(p (ω) + i q (ω)) / (u (ω) + i v (ω))`
of the real angular frequency `ω`, with rational coefficient lists `p, q, u, v`. Offset lines
(delay `e^{-i ω τ}` and loss) are not rational in `ω` and are not modelled; they can be applied
per frequency as data.

## Separation on a band

For two such functions `F₁ = n₁ / d₁` and `F₂ = n₂ / d₂`,
`|F₁ - F₂|² = |n₁ d₂ - n₂ d₁|² / (|d₁|² |d₂|²)`, and every term is a real polynomial in `ω`.
`FreqRatFun.sepOn F₁ F₂ δ lo hi` checks, by the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign`, that `|d₁|²` and `|d₂|²`
have no root on the band and that `|n₁ d₂ - n₂ d₁|² - δ² |d₁|² |d₂|² ≥ 0` there. If it accepts,
then `|δ| ≤ |F₁ (ω) - F₂ (ω)|` at every `ω` of the band (`FreqRatFun.le_norm_sub_of_sepOn`). The
check is sufficient, not necessary: like `nonnegOn`, it may reject a band on which the separation
holds with equality at an interior point.

Three standards pairwise separated by `δ` on a band feed the closed-form bound of
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure` at every frequency of the
band (`norm_sub_correct_oslSolve_le_of_sepOn`): this is milestone 4 of #10005, the band over which
the OSL system stays away from singular (`oslDenom` is a Vandermonde product of the definitions).

## Clients

A made-up kit (`Z₀ = 50`, an open with a cubic fringing capacitance, a short with a constant
inductance, a 50.5 Ω load with a series inductance; frequencies in units where the values are
small rationals) is certified pairwise separated by `1/2` on a band. An open with a far larger
capacitance turns towards the short as the frequency grows: at the witness frequency `ω = 100` its
definition is within `0.1` of the short's, so no separation `1/2` holds on any band containing it,
and there the OSL disk of `oslDisk` (tolerances `0.005`, `0.01`, `0.02`, the error box of
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure`'s clients) has radius
above `0.2`, against below `0.06` at `ω = 10`.

## Main definitions

* `Cslib.Electrical.Reflectometer.FreqRatFun`, `FreqRatFun.eval`, `FreqRatFun.evalQ`.
* `FreqRatFun.openStd`, `FreqRatFun.shortStd`, `FreqRatFun.loadStd`.
* `FreqRatFun.sepOn`.

## Main results

* `FreqRatFun.toComplex_evalQ`: exact values at rational frequencies.
* `FreqRatFun.eval_openStd`, `FreqRatFun.eval_shortStd`, `FreqRatFun.eval_loadStd`, with
  `FreqRatFun.norm_eval_openStd`, `FreqRatFun.norm_eval_shortStd` and
  `FreqRatFun.norm_eval_loadStd_le_one`: the values of the standards, and their moduli.
* `FreqRatFun.le_norm_sub_of_sepOn`: soundness of the separation check.
* `Cslib.Electrical.Reflectometer.norm_sub_correct_oslSolve_le_of_sepOn`: the OSL error bound at
  every frequency of a certified band.

The proofs do not follow a source.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Polynomial Complex Cslib.RealRoot
open Cslib.LinearAlgebra (toComplex toComplex_apply)

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

/-- The real polynomial with rational coefficient list `l`, at `ω`. -/
local notation "rpoly " l:max ω:max => aeval ω (ofCoeffList l)

/-- A **complex rational function of a real frequency**:
`(p (ω) + i q (ω)) / (u (ω) + i v (ω))`, with rational coefficient lists. -/
structure FreqRatFun where
  /-- The real part of the numerator. -/
  p : List ℚ
  /-- The imaginary part of the numerator. -/
  q : List ℚ
  /-- The real part of the denominator. -/
  u : List ℚ
  /-- The imaginary part of the denominator. -/
  v : List ℚ

namespace FreqRatFun

open Polynomial.CoeffList

/-- The numerator at `ω`. -/
@[expose] noncomputable def num (F : FreqRatFun) (ω : ℝ) : ℂ := rpoly F.p ω + rpoly F.q ω * I

/-- The denominator at `ω`. -/
@[expose] noncomputable def den (F : FreqRatFun) (ω : ℝ) : ℂ := rpoly F.u ω + rpoly F.v ω * I

/-- The value at the real frequency `ω`. -/
@[expose] noncomputable def eval (F : FreqRatFun) (ω : ℝ) : ℂ := F.num ω / F.den ω

/-- The exact value at a rational frequency, in `ℚ(i)`. -/
@[expose] def evalQ (F : FreqRatFun) (ω : ℚ) : ℚi :=
  ⟨evalAt F.p ω, evalAt F.q ω⟩ / ⟨evalAt F.u ω, evalAt F.v ω⟩

/-- At a rational frequency the value is the exact Gaussian rational `evalQ`. -/
theorem toComplex_evalQ (F : FreqRatFun) (ω : ℚ) : toComplex (F.evalQ ω) = F.eval ω := by
  rw [evalQ, map_div₀, eval, num, den, toComplex_apply, toComplex_apply]
  simp only [aeval_ratCast]

/-- `|d|² = u² + v²`, as a coefficient list. -/
@[expose] def denSq (F : FreqRatFun) : List ℚ := add (mul F.u F.u) (mul F.v F.v)

/-- The real part of `n₁ d₂ - n₂ d₁`. -/
@[expose] def crossRe (F G : FreqRatFun) : List ℚ :=
  sub (sub (mul F.p G.u) (mul F.q G.v)) (sub (mul G.p F.u) (mul G.q F.v))

/-- The imaginary part of `n₁ d₂ - n₂ d₁`. -/
@[expose] def crossIm (F G : FreqRatFun) : List ℚ :=
  sub (add (mul F.p G.v) (mul F.q G.u)) (add (mul G.p F.v) (mul G.q F.u))

/-- The polynomial `|n₁ d₂ - n₂ d₁|² - δ² |d₁|² |d₂|²`, nonnegative exactly where `|F - G| ≥ δ`
(where the denominators do not vanish). -/
@[expose] def sepPoly (F G : FreqRatFun) (δ : ℚ) : List ℚ :=
  sub (add (mul (crossRe F G) (crossRe F G)) (mul (crossIm F G) (crossIm F G)))
    (smul (δ ^ 2) (mul F.denSq G.denSq))

/-- **The separation check** of `F` and `G` by `δ` on the band `[lo, hi]` (`[lo, ∞)` for
`hi = none`): both denominators are root-free and `sepPoly F G δ ≥ 0` there. -/
@[expose] def sepOn (F G : FreqRatFun) (δ lo : ℚ) (hi : Option ℚ) : Bool :=
  rootFreeOn F.denSq lo hi && rootFreeOn G.denSq lo hi && nonnegOn (sepPoly F G δ) lo hi

private theorem rpoly_add (a b : List ℚ) (ω : ℝ) :
    rpoly (add a b) ω = rpoly a ω + rpoly b ω := by simp

private theorem rpoly_mul (a b : List ℚ) (ω : ℝ) :
    rpoly (mul a b) ω = rpoly a ω * rpoly b ω := by simp

private theorem rpoly_sub (a b : List ℚ) (ω : ℝ) :
    rpoly (sub a b) ω = rpoly a ω - rpoly b ω := by simp

private theorem rpoly_smul (c : ℚ) (a : List ℚ) (ω : ℝ) :
    rpoly (smul c a) ω = c * rpoly a ω := by simp

/-- `‖d (ω)‖² = |d|²(ω)`. -/
private theorem sq_norm_den (F : FreqRatFun) (ω : ℝ) : ‖F.den ω‖ ^ 2 = rpoly F.denSq ω := by
  rw [Complex.sq_norm, den, Complex.normSq_add_mul_I, denSq, rpoly_add, rpoly_mul, rpoly_mul]
  ring

/-- `‖n₁ d₂ - n₂ d₁‖²` in terms of the cross polynomials. -/
private theorem sq_norm_cross (F G : FreqRatFun) (ω : ℝ) :
    ‖F.num ω * G.den ω - G.num ω * F.den ω‖ ^ 2 =
      rpoly (crossRe F G) ω ^ 2 + rpoly (crossIm F G) ω ^ 2 := by
  have h : F.num ω * G.den ω - G.num ω * F.den ω =
      (rpoly (crossRe F G) ω : ℂ) + (rpoly (crossIm F G) ω : ℂ) * I := by
    simp only [num, den, crossRe, crossIm, rpoly_add, rpoly_mul, rpoly_sub]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- **Soundness of the separation check.** If `sepOn F G δ lo hi` accepts, then at every `ω` of
the band the denominators of `F` and `G` do not vanish and `|δ| ≤ ‖F ω - G ω‖`. -/
theorem le_norm_sub_of_sepOn {F G : FreqRatFun} {δ lo : ℚ} {hi : Option ℚ}
    (h : sepOn F G δ lo hi = true) {ω : ℝ} (hω : ω ∈ bandSet lo hi) :
    F.den ω ≠ 0 ∧ G.den ω ≠ 0 ∧ |(δ : ℝ)| ≤ ‖F.eval ω - G.eval ω‖ := by
  simp only [sepOn, Bool.and_eq_true] at h
  obtain ⟨⟨hF, hG⟩, hP⟩ := h
  have hF' : rpoly F.denSq ω ≠ 0 := by
    rw [← eval_map_algebraMap]; exact eval_ne_zero_of_rootFreeOn hF hω
  have hG' : rpoly G.denSq ω ≠ 0 := by
    rw [← eval_map_algebraMap]; exact eval_ne_zero_of_rootFreeOn hG hω
  have hFd : F.den ω ≠ 0 := fun h0 => hF' (by rw [← sq_norm_den, h0, norm_zero]; ring)
  have hGd : G.den ω ≠ 0 := fun h0 => hG' (by rw [← sq_norm_den, h0, norm_zero]; ring)
  refine ⟨hFd, hGd, ?_⟩
  have hP' : 0 ≤ rpoly (sepPoly F G δ) ω := by
    rw [← eval_map_algebraMap]; exact eval_nonneg_of_nonnegOn hP hω
  simp only [sepPoly, rpoly_sub, rpoly_add, rpoly_mul, rpoly_smul] at hP'
  have hsub : F.eval ω - G.eval ω =
      (F.num ω * G.den ω - G.num ω * F.den ω) / (F.den ω * G.den ω) := by
    rw [eval, eval, div_sub_div _ _ hFd hGd, mul_comm (F.den ω)]
  have hpos : 0 < ‖F.den ω * G.den ω‖ ^ 2 := by
    have := mul_ne_zero hFd hGd
    positivity
  have hsq : (δ : ℝ) ^ 2 ≤ ‖F.eval ω - G.eval ω‖ ^ 2 := by
    rw [hsub, norm_div, div_pow, le_div_iff₀ hpos, sq_norm_cross, norm_mul, mul_pow,
      sq_norm_den, sq_norm_den]
    push_cast at hP'
    nlinarith
  exact abs_le_of_sq_le_sq hsq (norm_nonneg _)

/-- The **open** with fringing capacitance `C (ω)` (coefficient list `C`) at reference impedance
`Z₀`: `Γ = (1 - i X) / (1 + i X)` with `X = ω Z₀ C (ω)` (`eval_openStd`). -/
@[expose] def openStd (Z₀ : ℚ) (C : List ℚ) : FreqRatFun :=
  ⟨[1], neg (shift 1 (smul Z₀ C)), [1], shift 1 (smul Z₀ C)⟩

/-- The **short** with inductance `L (ω)` at reference impedance `Z₀`:
`Γ = (i X - Z₀) / (i X + Z₀)` with `X = ω L (ω)` (`eval_shortStd`). -/
@[expose] def shortStd (Z₀ : ℚ) (L : List ℚ) : FreqRatFun :=
  ⟨[-Z₀], shift 1 L, [Z₀], shift 1 L⟩

/-- The **load**, a resistance `R` with series inductance `L (ω)`, at reference impedance `Z₀`:
`Γ = (R - Z₀ + i X) / (R + Z₀ + i X)` with `X = ω L (ω)` (`eval_loadStd`). -/
@[expose] def loadStd (Z₀ R : ℚ) (L : List ℚ) : FreqRatFun :=
  ⟨[R - Z₀], shift 1 L, [R + Z₀], shift 1 L⟩

/-- The value of a function `⟨[a], q, [b], v⟩` with constant real parts. -/
private theorem eval_const_re (a b : ℚ) (q v : List ℚ) (ω : ℝ) :
    (⟨[a], q, [b], v⟩ : FreqRatFun).eval ω =
      ((a : ℂ) + ((rpoly q ω : ℝ) : ℂ) * I) / ((b : ℂ) + ((rpoly v ω : ℝ) : ℂ) * I) := by
  simp [eval, num, den, ofCoeffList_singleton]

/-- The denominator of a function `⟨[a], q, [b], v⟩` with `b ≠ 0` does not vanish. -/
private theorem den_const_re_ne_zero {a b : ℚ} (q v : List ℚ) (hb : b ≠ 0) (ω : ℝ) :
    (⟨[a], q, [b], v⟩ : FreqRatFun).den ω ≠ 0 := fun h => hb <| by
  have := congrArg Complex.re h
  simpa [den, ofCoeffList_singleton] using this

private theorem rpoly_shift_one (l : List ℚ) (ω : ℝ) : rpoly (shift 1 l) ω = ω * rpoly l ω := by
  simp

/-- **The open's value**: `(1 - i X) / (1 + i X)` with `X = ω Z₀ C (ω)`. -/
theorem eval_openStd (Z₀ : ℚ) (C : List ℚ) (ω : ℝ) :
    (openStd Z₀ C).eval ω =
      (1 - ((ω * Z₀ * rpoly C ω : ℝ) : ℂ) * I) / (1 + ((ω * Z₀ * rpoly C ω : ℝ) : ℂ) * I) := by
  rw [openStd, eval_const_re]
  simp only [ofCoeffList_neg, map_neg, rpoly_shift_one, ofCoeffList_smul, map_mul, aeval_C,
    eq_ratCast]
  push_cast
  ring

theorem den_openStd_ne_zero (Z₀ : ℚ) (C : List ℚ) (ω : ℝ) : (openStd Z₀ C).den ω ≠ 0 :=
  den_const_re_ne_zero _ _ (one_ne_zero (α := ℚ)) ω

/-- **The open is lossless**: its reflection coefficient has modulus `1`. -/
theorem norm_eval_openStd (Z₀ : ℚ) (C : List ℚ) (ω : ℝ) : ‖(openStd Z₀ C).eval ω‖ = 1 := by
  set X : ℝ := ω * Z₀ * rpoly C ω
  have h1 : (1 : ℂ) - (X : ℂ) * I = ((1 : ℝ) : ℂ) + ((-X : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : (1 : ℂ) + (X : ℂ) * I = ((1 : ℝ) : ℂ) + (X : ℂ) * I := by push_cast; ring
  have hd : (1 : ℂ) + (X : ℂ) * I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
  rw [eval_openStd, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), h1, h2,
    norm_add_mul_I, norm_add_mul_I, neg_sq]

/-- **The short's value**: `(i X - Z₀) / (i X + Z₀)` with `X = ω L (ω)`. -/
theorem eval_shortStd (Z₀ : ℚ) (L : List ℚ) (ω : ℝ) :
    (shortStd Z₀ L).eval ω =
      (((ω * rpoly L ω : ℝ) : ℂ) * I - Z₀) / (((ω * rpoly L ω : ℝ) : ℂ) * I + Z₀) := by
  rw [shortStd, eval_const_re, rpoly_shift_one]
  push_cast
  ring

theorem den_shortStd_ne_zero {Z₀ : ℚ} (hZ : Z₀ ≠ 0) (L : List ℚ) (ω : ℝ) :
    (shortStd Z₀ L).den ω ≠ 0 :=
  den_const_re_ne_zero _ _ hZ ω

/-- **The short is lossless** (for `Z₀ ≠ 0`): its reflection coefficient has modulus `1`. -/
theorem norm_eval_shortStd {Z₀ : ℚ} (hZ : Z₀ ≠ 0) (L : List ℚ) (ω : ℝ) :
    ‖(shortStd Z₀ L).eval ω‖ = 1 := by
  set X : ℝ := ω * rpoly L ω
  have h1 : (X : ℂ) * I - Z₀ = ((-Z₀ : ℝ) : ℂ) + (X : ℂ) * I := by push_cast; ring
  have h2 : (X : ℂ) * I + Z₀ = ((Z₀ : ℝ) : ℂ) + (X : ℂ) * I := by push_cast; ring
  have hd : (X : ℂ) * I + Z₀ ≠ 0 := fun h0 => hZ <| by
    have := congrArg Complex.re h0
    simpa using this
  rw [eval_shortStd, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), h1, h2,
    norm_add_mul_I, norm_add_mul_I, neg_sq]

/-- **The load's value**: `(R - Z₀ + i X) / (R + Z₀ + i X)` with `X = ω L (ω)`. -/
theorem eval_loadStd (Z₀ R : ℚ) (L : List ℚ) (ω : ℝ) :
    (loadStd Z₀ R L).eval ω =
      ((R : ℂ) - Z₀ + ((ω * rpoly L ω : ℝ) : ℂ) * I) /
        ((R : ℂ) + Z₀ + ((ω * rpoly L ω : ℝ) : ℂ) * I) := by
  rw [loadStd, eval_const_re, rpoly_shift_one]
  push_cast
  ring

theorem den_loadStd_ne_zero {Z₀ R : ℚ} (h : R + Z₀ ≠ 0) (L : List ℚ) (ω : ℝ) :
    (loadStd Z₀ R L).den ω ≠ 0 :=
  den_const_re_ne_zero _ _ h ω

/-- **The load is passive**: for `R ≥ 0` and `Z₀ > 0` its reflection coefficient has modulus at
most `1`. -/
theorem norm_eval_loadStd_le_one {Z₀ R : ℚ} (hR : 0 ≤ R) (hZ : 0 < Z₀) (L : List ℚ) (ω : ℝ) :
    ‖(loadStd Z₀ R L).eval ω‖ ≤ 1 := by
  set X : ℝ := ω * rpoly L ω
  have h1 : (R : ℂ) - Z₀ + (X : ℂ) * I = ((R - Z₀ : ℝ) : ℂ) + (X : ℂ) * I := by push_cast; ring
  have h2 : (R : ℂ) + Z₀ + (X : ℂ) * I = ((R + Z₀ : ℝ) : ℂ) + (X : ℂ) * I := by push_cast; ring
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hZ' : (0 : ℝ) < Z₀ := by exact_mod_cast hZ
  have hd : 0 < ‖(R : ℂ) + Z₀ + (X : ℂ) * I‖ := by
    rw [h2, norm_add_mul_I]
    exact Real.sqrt_pos.2 (by positivity)
  rw [eval_loadStd, norm_div, div_le_one hd, h1, h2, norm_add_mul_I, norm_add_mul_I]
  exact Real.sqrt_le_sqrt (by nlinarith)

end FreqRatFun

open FreqRatFun

/-- **The OSL error bound on a certified band.** If the defined standards `S` are pairwise
separated by `δ` on the band (`sepOn`, checked for `i < j`), then at every frequency `ω` of the
band the bound of `norm_sub_correct_oslSolve_le_of_sep` holds with the definitions `S i` evaluated
at `ω`. -/
theorem norm_sub_correct_oslSolve_le_of_sepOn {S : Fin 3 → FreqRatFun} {δ lo : ℚ}
    {hi : Option ℚ} (hsep : ∀ i j, i < j → sepOn (S i) (S j) δ lo hi = true) {ω : ℝ}
    (hω : ω ∈ bandSet lo hi) {e : OnePortError ℂ} {x : Fin 3 → ℂ}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : ℂ}
    (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom (fun i => (S i).eval ω) (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).R +
      (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).S *
        (e.measure z - (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).D) ≠ 0)
    {ρ r : ℝ}
    (hg : ∀ i, ‖(oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).correct
      (e.measure z) - (S i).eval ω‖ ≤ ρ)
    (hε : ∀ i, ‖x i - (S i).eval ω‖ ≤ r) (h : 3 * r * ρ < (δ : ℝ) ^ 2) :
    ‖z - (oslSolve (fun i => (S i).eval ω) fun i => e.measure (x i)).correct (e.measure z)‖ ≤
      3 * r * ρ * (ρ + r) / ((δ : ℝ) ^ 2 - 3 * r * ρ) := by
  have hrρ : 0 ≤ 3 * r * ρ := by
    have := (norm_nonneg _).trans (hg 0)
    have := (norm_nonneg _).trans (hε 0)
    positivity
  have hδ : 0 < |(δ : ℝ)| := abs_pos.2 fun h0 => by
    rw [h0] at h
    norm_num at h
    linarith
  have hsep' (i j : Fin 3) (hij : i ≠ j) : |(δ : ℝ)| ≤ ‖(S i).eval ω - (S j).eval ω‖ := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact (le_norm_sub_of_sepOn (hsep i j hij) hω).2.2
    · rw [norm_sub_rev]
      exact (le_norm_sub_of_sepOn (hsep j i hij) hω).2.2
  simpa only [sq_abs] using
    norm_sub_correct_oslSolve_le_of_sep hS hz hd hPw hδ hsep' hg hε (by rwa [sq_abs])

/-! ### Clients -/

/-- A made-up kit at `Z₀ = 50`: a short with inductance `1/100`, an open with fringing
capacitance `C (ω) = 1/2000 + ω/10⁵ - ω²/10⁶ + ω³/10⁸`, and a `50.5 Ω` load with a series
inductance `1/1000`. -/
private def kit : Fin 3 → FreqRatFun :=
  ![shortStd 50 [1 / 100],
    openStd 50 [1 / 2000, 1 / 100000, -1 / 1000000, 1 / 100000000],
    loadStd 50 (101 / 2) [1 / 1000]]

/-- **The kit is separated by `1/2` on the band `[0, 20]`.** -/
private example : ∀ i j : Fin 3, i < j → sepOn (kit i) (kit j) (1 / 2) 0 (some 20) = true := by
  decide +kernel

/-- An open with a far larger fringing capacitance, `1/125`, beside the same short and load. -/
private def bigCapKit : Fin 3 → FreqRatFun := ![kit 0, openStd 50 [1 / 125], kit 2]

/-- The error box of the clients. -/
private def box : OnePortError ℚi := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- The tolerances of the short, the open and the load. -/
private def tol : Fin 3 → ℚ := ![0.005, 0.01, 0.02]

/-- The device. -/
private def dut : ℚi := ⟨0.3, -0.45⟩

/-- The OSL disk of the device at the rational frequency `ω`, with the big-capacitance kit's
definitions there and readings generated by `box`. -/
private def diskAt (ω : ℚ) : RatDisk :=
  oslDisk (fun i => (bigCapKit i).evalQ ω) (fun i => box.measure ((bigCapKit i).evalQ ω))
    (box.measure dut) tol

/-- **Witness frequency**: at `ω = 100` the big-capacitance open is defined within `0.1` of the
short, and the certified OSL disk has radius above `0.2`; at `ω = 10` it is below `0.06`. Both
disks are certified (`oslDiskCheck`). -/
private example :
    QuadraticAlgebra.norm ((bigCapKit 1).evalQ 100 - (bigCapKit 0).evalQ 100) < (1 / 10) ^ 2 ∧
      oslDiskCheck (fun i => (bigCapKit i).evalQ 100)
        (fun i => box.measure ((bigCapKit i).evalQ 100)) (box.measure dut) tol = true ∧
      1 / 5 < (diskAt 100).radius ∧
      oslDiskCheck (fun i => (bigCapKit i).evalQ 10)
        (fun i => box.measure ((bigCapKit i).evalQ 10)) (box.measure dut) tol = true ∧
      (diskAt 10).radius < 3 / 50 := by
  decide +kernel

/-- No separation `1/2` holds for the big-capacitance kit on a band containing the witness
frequency `100`. -/
private example {lo : ℚ} {hi : Option ℚ} (hω : (100 : ℝ) ∈ bandSet lo hi) :
    sepOn (bigCapKit 1) (bigCapKit 0) (1 / 2) lo hi = false := by
  by_contra h
  have h1 := (le_norm_sub_of_sepOn (Bool.not_eq_false _ ▸ h) hω).2.2
  rw [show (100 : ℝ) = ((100 : ℚ) : ℝ) by norm_num, ← toComplex_evalQ, ← toComplex_evalQ,
    ← map_sub] at h1
  have hq : QuadraticAlgebra.norm ((bigCapKit 1).evalQ 100 - (bigCapKit 0).evalQ 100) <
      (1 / 10) ^ 2 := by decide +kernel
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Complex.sq_norm, Cslib.LinearAlgebra.normSq_toComplex] at h2
  have h3 := (Rat.cast_lt (K := ℝ)).2 hq
  push_cast at h3
  norm_num at h2 h3
  linarith

end Cslib.Electrical.Reflectometer
