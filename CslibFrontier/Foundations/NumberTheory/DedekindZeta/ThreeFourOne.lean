/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.ThreeFourOne
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.LogDeriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# `3-4-1` Trigonometric Positivity and Conditional Boundary Non-Vanishing for `dedekindZeta`

Builds on `CslibFrontier.Foundations.NumberTheory.DedekindZeta.LogDeriv` to prove both the
real-part logarithmic-derivative and magnitude `3-4-1` trigonometric positivity inequalities for
`NumberField.dedekindZeta K` on `1 < σ`, together with a conditional boundary non-vanishing step on
`s.re = 1` for any extension `Z` of `NumberField.dedekindZeta K` that is complex differentiable at
`s` and continuous at `2 * s - 1` (applied unconditionally to `zetaContinuation` in
`CslibFrontier.Foundations.NumberTheory.DedekindZeta.Nonvanishing`).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.re_neg_logDeriv_dedekindZeta_trigPoly_nonneg` and
  `re_neg_logDeriv_dedekindZeta_three_four_one_nonneg`: general nonnegative cosine-polynomial and
  `3-4-1` positivity inequalities for `-ζ_K'/ζ_K` (`[Kadiri2012]`, § 2.1.1 eqs. (2.5)–(2.6) p. 5,
  proved via the unsmoothed `κ = 0` analogue of the § 2 eqs. (2.4)–(2.6) argument, whereas
  eq. (2.3) defines the differenced expression and eq. (2.4) is the real-part series equality;
  Kadiri takes `κ = 1 / √5`, standing `1 < σ < 1.15`, the ordinate `γ₀` of a zero, and `a k > 0`,
  whereas Lean proves the inequality for `κ = 0`, all `σ > 1`, arbitrary `t : ℝ`, and arbitrary
  real `a k` with nonnegative cosine polynomial, e.g. `1 - cos θ`).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.norm_dedekindZeta_three_four_one`: magnitude `3-4-1`
  inequality `1 ≤ ‖ζ_K(σ)‖ ^ 3 * ‖ζ_K(σ + t * I)‖ ^ 4 * ‖ζ_K(σ + 2 * t * I)‖` (number-field
  counterpart of `[Landau1903]`, Part I, § 1, unnumbered inequality on printed p. 649 / PDF p. 6,
  immediately preceding the `ζ(1 + ε)` bound and distinct from eq. (9)).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_extension_ne_zero_of_re_eq_one`:
  conditional intermediate step toward `Re(s) = 1` non-vanishing (`[Landau1903]`, Part II,
  Introduction, fact 2, p. 666) for any extension matching `dedekindZeta K` on `1 < z.re` that is
  differentiable at `s` (`s.re = 1`) and continuous at `2 * s - 1` (applied unconditionally to
  `zetaContinuation` in `CslibFrontier.Foundations.NumberTheory.DedekindZeta.Nonvanishing`).

## References

* E. Landau, *Neuer Beweis des Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56
  (1903), 645–670 (`[Landau1903]`, Part I, § 1, trigonometric calculation on p. 648 / PDF p. 5,
  unnumbered `3-4-1` magnitude inequality on p. 649 / PDF p. 6 preceding the `ζ(1 + ε)` bound and
  eq. (9), eq. (9) with `ε^(3/4)/2^(3/4)` numerator on `0 < ε ≤ 1`, and footnote `*`, p. 649;
  Part II, Introduction, fact 2, p. 666).
* H. Kadiri, *Explicit zero-free regions for Dedekind zeta functions*, Int. J. Number Theory 8
  (2012), 125–147 / `arXiv:1106.1868v1` (`[Kadiri2012]`, § 2 eqs. (2.3)–(2.4) p. 4 and § 2.1.1
  eqs. (2.5)–(2.6) p. 5).
* `Mathlib.NumberTheory.LSeries.Nonvanishing` (Copyright (c) 2024 Michael Stoll; Authors:
  Michael Stoll, David Loeffler, Terence Tao; Apache License 2.0): the `IsBigO` boundary
  contradiction in `dedekindZeta_extension_ne_zero_of_re_eq_one` adapts
  `DirichletCharacter.LFunction_ne_zero_of_not_quadratic_or_ne_one`, and the Euler-product
  logarithmic series reduction in `norm_dedekindZeta_three_four_one` adapts the structure of
  `DirichletCharacter.norm_LSeries_product_ge_one`.
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Complex Filter Ideal IsDedekindDomain NumberField Topology
open scoped BigOperators

section TrigonometricPositivityAndNonvanishing

private lemma idealAbsNorm_cpow_eq {K : Type*} [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (σ t : ℝ) :
    (Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ((Ideal.absNorm J : ℝ) ^ (-σ) : ℝ) *
        Complex.exp (-(((t * Real.log (Ideal.absNorm J) : ℝ) : ℂ) * I)) := by
  have hJ_pos : 0 < Ideal.absNorm J :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  have hpos : (0 : ℝ) < Ideal.absNorm J := by exact_mod_cast hJ_pos
  have hne : (Ideal.absNorm J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
  rw [neg_add, Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hpos.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  congr 2
  push_cast
  ring

/-- **General Trigonometric Positivity for `-ζ_K'/ζ_K`**: positivity inequality proved via the
unsmoothed (`κ = 0`) analogue of the argument in `[Kadiri2012]` § 2 eqs. (2.4)–(2.6) (pp. 4–5),
where eq. (2.3) defines the differenced expression
`f(σ, t) = -Re(ζ_K'/ζ_K(σ + it) - κ ζ_K'/ζ_K(σ₁ + it))`, eq. (2.4) is the real-part series
equality used to derive the § 2.1.1 eqs. (2.5)–(2.6) inequalities, and complex Dirichlet series
identities remain mapped to `[Landau1903]`.

Source mapping and material differences from `[Kadiri2012]`:
* Kadiri sets `κ = 1 / √5`, assumes the standing range `1 < σ < 1.15`, evaluates at `t = γ₀` (the
  ordinate of a nontrivial zero `ϱ₀ = β₀ + i γ₀`), and assumes all coefficients `a k > 0`.
* Lean proves the inequality for `κ = 0` (`f(σ, t) = -Re(ζ_K'/ζ_K(σ + it))`), for all `σ > 1`,
  for arbitrary `t : ℝ`, and for arbitrary real coefficients `a : ℕ → ℝ` (of either sign) satisfying
  nonnegativity `0 ≤ ∑ k ∈ range (n + 1), a k * Real.cos (k * θ)` (e.g., admitting `1 - cos θ`). -/
theorem re_neg_logDeriv_dedekindZeta_trigPoly_nonneg
    (K : Type*) [Field K] [NumberField K]
    {n : ℕ} {a : ℕ → ℝ} (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * θ))
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (n + 1),
      a k * (-deriv (dedekindZeta K) ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I)).re := by
  have hsum_k : ∀ k : ℕ, Summable (fun J : Ideal (𝓞 K) ↦
      vonMangoldtIdeal K J *
        ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re) := by
    intro k
    have hs : 1 < ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I).re := by simpa using hσ
    have hC := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
    refine (Complex.hasSum_re hC.hasSum).summable.congr fun J ↦ ?_
    simp [Complex.mul_re]
  have hterm : ∀ k : ℕ,
      (-deriv (dedekindZeta K) ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I)).re =
      ∑' J : Ideal (𝓞 K),
        vonMangoldtIdeal K J *
          ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re := by
    intro k
    have hs : 1 < ((σ : ℂ) + (k : ℂ) * (t : ℂ) * I).re := by simpa using hσ
    have hlog := logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs
    rw [neg_div, hlog, neg_neg]
    have hC := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
    rw [Complex.re_tsum hC]
    refine tsum_congr fun J ↦ ?_
    simp [Complex.mul_re]
  simp_rw [hterm, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ ↦ (hsum_k k).mul_left (a k))]
  refine tsum_nonneg fun J ↦ ?_
  by_cases hJ : J = ⊥
  · subst hJ
    simp
  · have hcos : ∀ k : ℕ,
        a k * (vonMangoldtIdeal K J *
          ((Ideal.absNorm J : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * (t : ℂ) * I))).re) =
        (vonMangoldtIdeal K J * (Ideal.absNorm J : ℝ) ^ (-σ)) *
          (a k * Real.cos (k * (t * Real.log (Ideal.absNorm J)))) := by
      intro k
      have hc : (k : ℂ) * (t : ℂ) * I = (((k : ℝ) * t : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [hc, idealAbsNorm_cpow_eq hJ σ (k * t)]
      have hexp :
          -(((k * t * Real.log (Ideal.absNorm J) : ℝ) : ℂ) * I) =
            ((-(k * t * Real.log (Ideal.absNorm J)) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_assoc (k : ℝ) t]
      ring
    simp_rw [hcos, ← Finset.mul_sum]
    exact mul_nonneg
      (mul_nonneg (vonMangoldtIdeal_nonneg K J) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hP (t * Real.log (Ideal.absNorm J)))

/-- **`3-4-1` Logarithmic-Derivative Positivity for `dedekindZeta K`**: specialization of
`re_neg_logDeriv_dedekindZeta_trigPoly_nonneg` to `2(1 + cos θ)^2 = 3 + 4 cos θ + cos(2θ)` for all
`1 < σ` and `t : ℝ` (`[Kadiri2012]`, § 2.1.1 eqs. (2.5)–(2.6) p. 5, via the unsmoothed `κ = 0`
analogue of the § 2 eqs. (2.4)–(2.6) argument, with arbitrary `1 < σ` and `t : ℝ`). -/
theorem re_neg_logDeriv_dedekindZeta_three_four_one_nonneg
    (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re +
      4 * (-deriv (dedekindZeta K) ((σ : ℂ) + (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + (t : ℂ) * I)).re +
      (-deriv (dedekindZeta K) ((σ : ℂ) + 2 * (t : ℂ) * I) /
        dedekindZeta K ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  have hres := re_neg_logDeriv_dedekindZeta_trigPoly_nonneg K (n := 2)
    Cslib.ForMathlib.Real.threeFourOneCoeff_cos_nonneg hσ t
  simpa [Finset.sum_range_succ, Cslib.ForMathlib.Real.threeFourOneCoeff] using hres

private lemma re_neg_log_trigPoly_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ)
    {n : ℕ} {a : ℕ → ℝ}
    (hP : ∀ φ : ℝ, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * φ)) :
    0 ≤ ∑ k ∈ Finset.range (n + 1),
      a k * (-Complex.log (1 - (r : ℂ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * I)))).re := by
  let w : ℕ → ℂ := fun k ↦ (r : ℂ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * I))
  have hterm : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ (r ^ m / (m : ℝ)) * (a k * Real.cos (k * (m * θ))))
        (a k * (-Complex.log (1 - w k)).re) := by
    intro k
    have hw_norm : ‖w k‖ < 1 := by
      have hexp : -((k : ℂ) * (θ : ℂ) * I) = (((-(k : ℝ) * θ : ℝ) : ℂ) * I) := by
        push_cast
        ring
      rw [show w k = (r : ℂ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) from rfl,
        norm_mul, Complex.norm_of_nonneg hr₀, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₁
    refine ((Complex.hasSum_re
      (Complex.hasSum_taylorSeries_neg_log hw_norm)).mul_left (a k)).congr_fun fun m ↦ ?_
    have hexp_pow :
        Complex.exp (-((k : ℂ) * (θ : ℂ) * I)) ^ m =
          Complex.exp (((-((k : ℝ) * (m * θ)) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [w, mul_pow, hexp_pow, ← Complex.ofReal_pow, Complex.div_natCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
    ring
  rw [← (hasSum_sum fun k _ ↦ hterm k).tsum_eq]
  refine tsum_nonneg fun m ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (by positivity) (hP (m * θ))

/-- **`3-4-1` Magnitude Inequality for `dedekindZeta K`**: for `1 < σ` and `t : ℝ`,
`1 ≤ ‖ζ_K(σ)‖ ^ 3 * ‖ζ_K(σ + t * I)‖ ^ 4 * ‖ζ_K(σ + 2 * t * I)‖` (number-field counterpart of
`[Landau1903]`, Part I, § 1, unnumbered magnitude inequality on printed p. 649 / PDF p. 6 following
the p. 648 trigonometric calculation and immediately preceding the `ζ(1 + ε)` bound, distinct from
the subsequent eq. (9) with numerator `ε^(3/4)/2^(3/4)` for `0 < ε ≤ 1`; the Euler-product
logarithmic series reduction adapts `DirichletCharacter.norm_LSeries_product_ge_one` from
`Mathlib.NumberTheory.LSeries.Nonvanishing`). -/
theorem norm_dedekindZeta_three_four_one (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K (σ : ℂ)‖ ^ 3 * ‖dedekindZeta K ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖dedekindZeta K ((σ : ℂ) + 2 * (t : ℂ) * I)‖ := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by simpa using hσ
  have H0 := summable_neg_log_one_sub_idealAbsNorm_cpow K h0
  have H1 := summable_neg_log_one_sub_idealAbsNorm_cpow K h1
  have H2 := summable_neg_log_one_sub_idealAbsNorm_cpow K h2
  have hs0 := (Complex.hasSum_re H0.hasSum).summable.mul_left 3
  have hs1 := (Complex.hasSum_re H1.hasSum).summable.mul_left 4
  have hs2 := (Complex.hasSum_re H2.hasSum).summable
  rw [dedekindZeta_eq_exp_tsum_neg_log K h0, dedekindZeta_eq_exp_tsum_neg_log K h1,
    dedekindZeta_eq_exp_tsum_neg_log K h2, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    Real.one_le_exp_iff, Complex.re_tsum H0, Complex.re_tsum H1, Complex.re_tsum H2,
    ← tsum_mul_left, ← tsum_mul_left]
  simp only [Nat.cast_ofNat]
  rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  refine tsum_nonneg fun P ↦ ?_
  have hgt1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
  have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast hgt1.bot_lt
  have ha1 : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hgt1) (by linarith)
  have hcomb := re_neg_log_trigPoly_nonneg (Real.rpow_nonneg hpos.le _) ha1
    (t * Real.log (Ideal.absNorm P.asIdeal)) Cslib.ForMathlib.Real.threeFourOneCoeff_cos_nonneg
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Cslib.ForMathlib.Real.threeFourOneCoeff, Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at hcomb
  have hP0 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)) =
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) := by
    simpa [add_zero] using idealAbsNorm_cpow_eq P.ne_bot σ 0
  have hP1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) *
        Complex.exp (-(((t * Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) * I)) :=
    idealAbsNorm_cpow_eq P.ne_bot σ t
  have hP2 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + 2 * (t : ℂ) * I)) =
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) *
        Complex.exp (-(2 * ((t * Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) * I)) := by
    have h2t : (σ : ℂ) + 2 * (t : ℂ) * I = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h2t, idealAbsNorm_cpow_eq P.ne_bot σ (2 * t)]
    congr 2
    push_cast
    ring
  simpa only [hP0, hP1, hP2, ← add_assoc] using hcomb

/-- Conditional intermediate step toward `[Landau1903]` (Part II, Introduction, fact 2, p. 666),
not by itself the unconditional non-vanishing theorem for `NumberField.dedekindZeta`; it is
applied unconditionally to `zetaContinuation` in
`CslibFrontier.Foundations.NumberTheory.DedekindZeta.Nonvanishing`. For any
function `Z : ℂ → ℂ` that agrees with `NumberField.dedekindZeta K` on `1 < z.re`, is complex
differentiable at `s` (with `s.re = 1`), and is continuous at `2 * s - 1` (`= 1 + 2 * s.im * I`),
we have `Z s ≠ 0` (the `IsBigO` boundary contradiction adapts
`DirichletCharacter.LFunction_ne_zero_of_not_quadratic_or_ne_one` from
`Mathlib.NumberTheory.LSeries.Nonvanishing`, after `[Landau1903]`, Part I, § 1, footnote `*`,
p. 649). Note that no `s ≠ 1` assumption is required: continuity of `Z` at `s = 1` forces
`x * Z (1 + x) → 0` as `x → 0⁺`, contradicting the nonzero simple-pole residue from
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. -/
theorem dedekindZeta_extension_ne_zero_of_re_eq_one
    (K : Type*) [Field K] [NumberField K]
    {Z : ℂ → ℂ}
    (hZ_eq : ∀ z : ℂ, 1 < z.re → Z z = dedekindZeta K z)
    {s : ℂ} (hs : s.re = 1)
    (hZ_diff : DifferentiableAt ℂ Z s)
    (hZ_cont : ContinuousAt Z (2 * s - 1)) :
    Z s ≠ 0 := by
  intro hZs
  let t : ℝ := s.im
  have hs_eq : s = 1 + (t : ℂ) * I := Complex.ext (by simp [hs]) (by simp [t])
  have h_pole_x : Tendsto (fun x : ℝ ↦ (x : ℂ) * Z (1 + (x : ℂ))) (𝓝[>] 0)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    have hmap : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ (1 : ℝ) + x) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using by simpa using hx
    refine ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [hZ_eq _ (show 1 < (1 + (x : ℂ)).re by simpa using hx)]
  have hO_pole : (fun x : ℝ ↦ Z (1 + (x : ℂ))) =O[𝓝[>] 0] fun x : ℝ ↦ (1 : ℂ) / x := by
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mp (h_pole_x.isBigO_one ℂ)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hO_zero : (fun x : ℝ ↦ Z (1 + (x : ℂ) + (t : ℂ) * I)) =O[𝓝[>] 0]
      fun x : ℝ ↦ (x : ℂ) := by
    have hO_s : (fun w : ℂ ↦ Z w) =O[𝓝 s] fun w : ℂ ↦ w - s := by
      simpa [hZs] using hZ_diff.isBigO_sub
    have htend : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + (t : ℂ) * I) (𝓝[>] 0) (𝓝 s) := by
      have hc : Continuous (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + (t : ℂ) * I) := by fun_prop
      simpa [hs_eq] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hO_s.comp_tendsto htend).congr (fun _ ↦ rfl) fun x ↦ by simp [hs_eq]
  have hO_two : (fun x : ℝ ↦ Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) =O[𝓝[>] 0]
      fun _ ↦ (1 : ℂ) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) 0 := by
      have hcont : Continuous (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) + 2 * (t : ℂ) * I) := by fun_prop
      exact hZ_cont.comp_of_eq hcont.continuousAt (Complex.ext
        (by
          simp [hs]
          norm_num) (by simp [t]))
    exact (hc.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  have hO_prod : (fun x : ℝ ↦ Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + (t : ℂ) * I) ^ 4 *
      Z (1 + (x : ℂ) + 2 * (t : ℂ) * I)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
    refine (((hO_pole.pow 3).mul (hO_zero.pow 4)).mul hO_two).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hx)]
  have hO_lb : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun x : ℝ ↦
      Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + (t : ℂ) * I) ^ 4 *
        Z (1 + (x : ℂ) + 2 * (t : ℂ) * I) := by
    refine Asymptotics.IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hx' : 1 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    rw [hZ_eq _ (by simpa using hx), hZ_eq _ (by simpa using hx), hZ_eq _ (by simpa using hx)]
    simpa [norm_mul, norm_pow] using norm_dedekindZeta_three_four_one K hx' t
  have hcontra := (hO_lb.trans hO_prod).norm_right
  simp only [norm_real] at hcontra
  exact Asymptotics.isLittleO_irrefl (Filter.Frequently.of_forall fun _ ↦ one_ne_zero)
    (hcontra.of_norm_right.trans_isLittleO (Asymptotics.isLittleO_id_one.mono nhdsWithin_le_nhds))

end TrigonometricPositivityAndNonvanishing

section Examples

private lemma absNorm_map_ringOfIntegersEquiv (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) = Ideal.absNorm I := by
  by_cases hI : I = ⊥
  · subst hI
    simp
  have hmap : I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) ≠ ⊥ := by
    intro h0
    apply hI
    have := congrArg (Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)) h0
    simpa [Ideal.map_map] using this
  rw [Ideal.absNorm_of_ne_bot hmap, Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  let e : (𝓞 ℚ ⧸ I) ≃+* (ℤ ⧸ I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) :=
    Ideal.quotientEquiv I (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) Rat.ringOfIntegersEquiv rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  have hcard : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
    let e : {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} ≃ {J : Ideal ℤ // Ideal.absNorm J = n} :=
      { toFun := fun I ↦ ⟨I.val.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ),
          (absNorm_map_ringOfIntegersEquiv I.val).trans I.property⟩
        invFun := fun J ↦ ⟨J.val.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ), by
          have hinv : (J.val.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)).map
              (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) = J.val := by
            simpa [RingEquiv.symm_symm] using
              (Ideal.map_of_equiv (I := J.val) Rat.ringOfIntegersEquiv.symm)
          rw [← absNorm_map_ringOfIntegersEquiv, hinv]
          exact J.property⟩
        left_inv := fun I ↦ Subtype.ext (Ideal.map_of_equiv Rat.ringOfIntegersEquiv)
        right_inv := fun J ↦ Subtype.ext <| by
          simpa [RingEquiv.symm_symm] using
            (Ideal.map_of_equiv (I := J.val) Rat.ringOfIntegersEquiv.symm) }
    rw [Nat.card_congr e]
    have : Unique {J : Ideal ℤ // Ideal.absNorm J = n} :=
      { default := ⟨Ideal.span {(n : ℤ)}, by simp⟩
        uniq := fun J ↦ Subtype.ext <| by
          rw [← Int.ideal_span_absNorm_eq_self J.val, J.property] }
    exact Nat.card_unique
  simp [hcard]

-- Non-vacuity check for `dedekindZeta_extension_ne_zero_of_re_eq_one` at `Z = riemannZeta`.
private example : riemannZeta (1 + Complex.I) ≠ 0 :=
  dedekindZeta_extension_ne_zero_of_re_eq_one ℚ (Z := riemannZeta)
    (fun _ hz ↦ (dedekindZeta_rat_eq_riemannZeta hz).symm)
    (by simp)
    (differentiableAt_riemannZeta (by simp))
    ((differentiableAt_riemannZeta (by norm_num [Complex.ext_iff])).continuousAt)

end Examples

end Cslib.ForMathlib.NumberTheory.DedekindZeta
