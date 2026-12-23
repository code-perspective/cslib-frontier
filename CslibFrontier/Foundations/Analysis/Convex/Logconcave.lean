/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometry of log-concave functions

This module establishes core geometric and analytic properties of log-concave functions on real
vector spaces and finite-dimensional real normed spaces, after Lovász–Vempala [LovaszVempala2007]
(author-hosted March 2005 version, §§2.1, 5.1, 5.2, and 5.4). These declarations are unregistered
foundational Mathlib-candidate statements (pending independent non-author source verification
before any `CslibFrontierResults/` registration), rather than registered results-inventory entries:

* `Cslib.ForMathlib.Analysis.IsLogconcave`: nonnegative `f : E → ℝ` satisfying
  `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y` and `t ∈ [0, 1]`, equivalent
  to convexity of `Function.support f` together with concavity of `Real.log ∘ f` on it.
* Closure under nonnegative scalar multiplication, products, pointwise minima, restriction to
  convex sets, precomposition with affine maps, and automatic null-measurability with respect to
  additive Haar measures in finite dimensions.
* Closure under marginals, convolutions, and cumulative distribution functions
  `z ↦ ∫ x in Set.Iic z, f x ∂μ` (via `Cslib.ForMathlib.MeasureTheory.prekopa_leindler`, imported
  privately; after [LovaszVempala2007], Theorem 5.1, p. 14 within §5.1, pp. 13–14).
* Existence of an integrable log-concave density for the pushforward of a measure with an
  integrable log-concave density along any surjective affine map.
* Boundedness, exponential tail decay, and arbitrary-order polynomial moment integrability for
  integrable 1D log-concave functions, finite-dimensional boundedness for positive-integral
  log-concave functions, and existence of the centroid `∫ x, f x • x ∂μ` in finite dimensions.
* Grünbaum's halfspace lower bound (after [LovaszVempala2007], Lemma 5.4, p. 16 and Lemma 5.12,
  p. 24): every closed halfspace containing the centroid of a log-concave probability density has
  integral at least `Real.exp (-1)`.

All higher-dimensional integration and measure theorems are stated for arbitrary finite-dimensional
real normed spaces equipped with additive Haar measures, without requiring an inner product
structure (while the 1D boundedness, exponential-decay, moment-integrability, and halfline tail
bounds specialize to `(ℝ, volume)`).

## Main definitions

* `Cslib.ForMathlib.Analysis.IsLogconcave`: log-concavity of a real-valued function on a real
  module.

## Main results

* `Cslib.ForMathlib.Analysis.isLogconcave_iff_convex_support_concaveOn_log`: equivalence with
  convex support and concavity of `Real.log ∘ f` on the support (after [LovaszVempala2007], §2.1,
  p. 3).
* `Cslib.ForMathlib.Analysis.IsLogconcave.marginal`: log-concavity of marginals (unregistered
  foundational step after [LovaszVempala2007], Theorem 5.1, p. 14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.convolution`: log-concavity of convolutions of integrable
  log-concave functions (unregistered foundational step after [LovaszVempala2007], Theorem 5.1,
  p. 14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.setIntegral_Iic`: log-concavity of the distribution
  function `z ↦ ∫ x in Set.Iic z, f x ∂μ` (unregistered foundational step after
  [LovaszVempala2007], Theorem 5.1, p. 14 within §5.1, pp. 13–14).
* `Cslib.ForMathlib.Analysis.IsLogconcave.exists_density_map_affineMap`: pushforward of a measure
  with an integrable log-concave density under a surjective affine map admits an integrable
  log-concave density.
* `Cslib.ForMathlib.Analysis.IsLogconcave.bddAbove_range_of_integral_pos` and
  `Cslib.ForMathlib.Analysis.IsLogconcave.bddAbove_range`: boundedness above for integrable
  log-concave functions with positive integral in finite dimensions, and unconditionally on `ℝ`.
* `Cslib.ForMathlib.Analysis.IsLogconcave.exists_exp_decay`: global exponential decay of integrable
  1D log-concave functions.
* `Cslib.ForMathlib.Analysis.IsLogconcave.integrable_pow_mul` and
  `Cslib.ForMathlib.Analysis.IsLogconcave.integrableOn_pow_mul`: arbitrary-order 1D polynomial
  moment integrability on `ℝ` and on sets via log-concave zero extension.
* `Cslib.ForMathlib.Analysis.IsLogconcave.integrable_smul_id`: integrability of `x ↦ f x • x` in
  finite dimensions (centroid definition in [LovaszVempala2007], §2.1, p. 4).
* `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_Iic_mean` and
  `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_Ici_mean`: 1D upper- and
  reflected lower-tail bounds `Real.exp (-1)` at the mean (unregistered foundational steps after
  [LovaszVempala2007], Lemma 5.4, p. 16, which states `P(X ≥ E X) ≥ 1 / e`).
* `Cslib.ForMathlib.Analysis.IsLogconcave.exp_neg_one_le_setIntegral_halfspace`: finite-dimensional
  halfspace lower bound `Real.exp (-1)` around the centroid (unregistered foundational step after
  [LovaszVempala2007], Lemma 5.12, p. 24).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §§2.1, 5.1, 5.2, 5.4).
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Analysis

section Basic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `f : E → ℝ` is *log-concave* if it is nonnegative and satisfies
`f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for all `x, y : E` and `t ∈ Set.Icc 0 1`
([LovaszVempala2007], §2.1, p. 3, written with `α = 1 - t`). -/
structure IsLogconcave (f : E → ℝ) : Prop where
  /-- A log-concave function takes nonnegative values. -/
  nonneg : ∀ x, 0 ≤ f x
  /-- Pointwise geometric-mean inequality along every line segment. -/
  rpow_mul_le : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

private theorem isLogconcave_of_Ioo {f : E → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (h : ∀ x y, ∀ t ∈ Ioo (0 : ℝ) 1, f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) :
    IsLogconcave f := by
  refine ⟨hnn, fun x y t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  exact h x y t ⟨ht0, ht1⟩

private theorem isLogconcave_zero : IsLogconcave (fun _ : E => (0 : ℝ)) :=
  isLogconcave_of_Ioo (fun _ => le_rfl) fun _ _ t ht => by
    rw [zero_rpow (sub_pos.2 ht.2).ne', zero_mul]

/-- A nonnegative function is log-concave iff its support is convex and `Real.log ∘ f` is concave on
its support ([LovaszVempala2007], §2.1, p. 3). -/
theorem isLogconcave_iff_convex_support_concaveOn_log {f : E → ℝ} :
    IsLogconcave f ↔ (∀ x, 0 ≤ f x) ∧ Convex ℝ (Function.support f) ∧
      ConcaveOn ℝ (Function.support f) (fun x => log (f x)) := by
  constructor
  · intro hf
    have hpos {x : E} (hx : x ∈ Function.support f) : 0 < f x :=
      lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx)
    have hsupp : Convex ℝ (Function.support f) := by
      intro x hx y hy a b ha hb hab
      have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
      rw [show 1 - b = a by linarith] at hle
      exact (lt_of_lt_of_le (mul_pos (rpow_pos_of_pos (hpos hx) a) (rpow_pos_of_pos (hpos hy) b))
        hle).ne'
    refine ⟨hf.nonneg, hsupp, hsupp, fun x hx y hy a b ha hb hab => ?_⟩
    have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
    rw [show 1 - b = a by linarith] at hle
    have hl := log_le_log (mul_pos (rpow_pos_of_pos (hpos hx) a) (rpow_pos_of_pos (hpos hy) b)) hle
    rwa [log_mul (rpow_pos_of_pos (hpos hx) a).ne' (rpow_pos_of_pos (hpos hy) b).ne',
      log_rpow (hpos hx), log_rpow (hpos hy)] at hl
  · rintro ⟨hnn, hsupp, hconc⟩
    refine isLogconcave_of_Ioo hnn fun x y t ht => ?_
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    rcases (hnn x).eq_or_lt with hx0 | hx
    · rw [← hx0, zero_rpow h1.ne', zero_mul]
      exact hnn _
    rcases (hnn y).eq_or_lt with hy0 | hy
    · rw [← hy0, zero_rpow ht.1.ne', mul_zero]
      exact hnn _
    have hlog := hconc.2 hx.ne' hy.ne' h1.le ht.1.le (sub_add_cancel 1 t)
    have hmem := hsupp hx.ne' hy.ne' h1.le ht.1.le (sub_add_cancel 1 t)
    have hxy : 0 < f ((1 - t) • x + t • y) := lt_of_le_of_ne (hnn _) (Ne.symm hmem)
    rw [← log_le_log_iff (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) hxy,
      log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne', log_rpow hx, log_rpow hy]
    simpa [smul_eq_mul] using hlog

/-- Every superlevel set `{x | c ≤ f x}` of a log-concave function is convex
([LovaszVempala2007], §2.1, p. 4). -/
theorem IsLogconcave.convex_superlevel {f : E → ℝ} (hf : IsLogconcave f) (c : ℝ) :
    Convex ℝ {x | c ≤ f x} := by
  intro x hx y hy a b ha hb hab
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (hf.nonneg _)
  have hle := hf.rpow_mul_le x y b ⟨hb, by linarith⟩
  rw [show 1 - b = a by linarith] at hle
  calc c = c ^ (a + b) := by rw [hab, rpow_one]
    _ = c ^ a * c ^ b := rpow_add hc a b
    _ ≤ f x ^ a * f y ^ b := mul_le_mul (rpow_le_rpow hc.le hx ha) (rpow_le_rpow hc.le hy hb)
        (rpow_nonneg hc.le _) (rpow_nonneg (hf.nonneg x) _)
    _ ≤ f (a • x + b • y) := hle

/-- The indicator of a convex set times `exp ∘ g` for a concave function `g` is log-concave. -/
theorem isLogconcave_indicator_exp {s : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ s g) :
    IsLogconcave (s.indicator (fun x => exp (g x))) := by
  refine isLogconcave_iff_convex_support_concaveOn_log.2 ?_
  have hsupp : Function.support (s.indicator (fun x => exp (g x))) = s := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, (exp_pos _).ne']
  rw [hsupp]
  exact ⟨fun x => indicator_nonneg (fun _ _ => (exp_pos _).le) x, hg.1,
    hg.congr fun x hx => by simp [hx]⟩

private theorem isLogconcave_indicator_one {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (s.indicator (fun _ => (1 : ℝ))) := by
  simpa using isLogconcave_indicator_exp (g := fun _ => (0 : ℝ)) (concaveOn_const 0 hs)

/-- Scaling a log-concave function by a nonnegative constant preserves log-concavity. -/
theorem IsLogconcave.const_mul {f : E → ℝ} (hf : IsLogconcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogconcave (fun x => c * f x) := by
  refine isLogconcave_of_Ioo (fun x => mul_nonneg hc (hf.nonneg x)) fun x y t ht => ?_
  rw [mul_rpow hc (hf.nonneg x), mul_rpow hc (hf.nonneg y), mul_mul_mul_comm]
  rcases hc.eq_or_lt with rfl | hc'
  · rw [zero_rpow (sub_pos.2 ht.2).ne', zero_mul, zero_mul, zero_mul]
  rw [← rpow_add hc', sub_add_cancel, rpow_one]
  exact mul_le_mul_of_nonneg_left (hf.rpow_mul_le x y t ⟨ht.1.le, ht.2.le⟩) hc

/-- The pointwise product of two log-concave functions is log-concave
(after [LovaszVempala2007], §5.1, p. 14). -/
theorem IsLogconcave.mul {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g) :
    IsLogconcave (fun x => f x * g x) := by
  refine ⟨fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x), fun x y t ht => ?_⟩
  rw [mul_rpow (hf.nonneg x) (hg.nonneg x), mul_rpow (hf.nonneg y) (hg.nonneg y),
    mul_mul_mul_comm]
  exact mul_le_mul (hf.rpow_mul_le x y t ht) (hg.rpow_mul_le x y t ht)
    (mul_nonneg (rpow_nonneg (hg.nonneg x) _) (rpow_nonneg (hg.nonneg y) _)) (hf.nonneg _)

/-- Restricting a log-concave function to a convex set preserves log-concavity. -/
theorem IsLogconcave.indicator {f : E → ℝ} (hf : IsLogconcave f) {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (s.indicator f) := by
  convert hf.mul (isLogconcave_indicator_one hs) using 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- The pointwise minimum of two log-concave functions is log-concave
(after [LovaszVempala2007], §5.1, p. 14). -/
theorem IsLogconcave.min {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g) :
    IsLogconcave (fun x => min (f x) (g x)) := by
  refine ⟨fun x => le_min (hf.nonneg x) (hg.nonneg x), fun x y t ht => ?_⟩
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine le_min ?_ ?_
  · exact (mul_le_mul (rpow_le_rpow (le_min (hf.nonneg x) (hg.nonneg x)) (min_le_left _ _) h1)
      (rpow_le_rpow (le_min (hf.nonneg y) (hg.nonneg y)) (min_le_left _ _) ht.1)
      (rpow_nonneg (le_min (hf.nonneg y) (hg.nonneg y)) _) (rpow_nonneg (hf.nonneg x) _)).trans
      (hf.rpow_mul_le x y t ht)
  · exact (mul_le_mul (rpow_le_rpow (le_min (hf.nonneg x) (hg.nonneg x)) (min_le_right _ _) h1)
      (rpow_le_rpow (le_min (hf.nonneg y) (hg.nonneg y)) (min_le_right _ _) ht.1)
      (rpow_nonneg (le_min (hf.nonneg y) (hg.nonneg y)) _) (rpow_nonneg (hg.nonneg x) _)).trans
      (hg.rpow_mul_le x y t ht)

/-- Precomposing a log-concave function with an affine map preserves log-concavity. -/
theorem IsLogconcave.comp_affineMap {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F'] [Module ℝ F'] {f : F' → ℝ} (hf : IsLogconcave f) (φ : E' →ᵃ[ℝ] F') :
    IsLogconcave (f ∘ φ) := by
  refine ⟨fun x => hf.nonneg (φ x), fun x y t ht => ?_⟩
  have hmap : φ ((1 - t) • x + t • y) = (1 - t) • φ x + t • φ y := by
    simpa [AffineMap.lineMap_apply_module] using φ.apply_lineMap x y t
  simpa only [Function.comp_apply, hmap] using hf.rpow_mul_le (φ x) (φ y) t ht

/-- If `u` is concave on `s`, then `Real.log ∘ u` is concave on `{x ∈ s | 0 < u x}`. -/
theorem ConcaveOn.log_comp_pos {s : Set E} {u : E → ℝ} (hconc : ConcaveOn ℝ s u) :
    ConcaveOn ℝ {x ∈ s | 0 < u x} (fun x => Real.log (u x)) := by
  have hpos (x y : E) (hx : 0 < u x) (hy : 0 < u y) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
      (hac : a + c = 1) : 0 < a * u x + c * u y := by
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  refine ⟨fun x hx y hy a c ha hc hac => ⟨hconc.1 hx.1 hy.1 ha hc hac,
      lt_of_lt_of_le (hpos x y hx.2 hy.2 a c ha hc hac)
        (by simpa only [smul_eq_mul] using hconc.2 hx.1 hy.1 ha hc hac)⟩,
    fun x hx y hy a c ha hc hac => ?_⟩
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx.2 hy.2 ha hc hac
  have hmono := Real.log_le_log (hpos x y hx.2 hy.2 a c ha hc hac)
    (by simpa only [smul_eq_mul] using hconc.2 hx.1 hy.1 ha hc hac)
  simpa only [smul_eq_mul] using hlog.trans hmono

end Basic

section HaarPrekopa

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Every log-concave function on a finite-dimensional real normed space is null-measurable with
respect to any additive Haar measure, since its superlevel sets are convex. -/
theorem IsLogconcave.nullMeasurable {f : E → ℝ} (hf : IsLogconcave f) (μ : Measure E)
    [μ.IsAddHaarMeasure] : NullMeasurable f μ :=
  nullMeasurable_of_Ici fun c => (hf.convex_superlevel c).nullMeasurableSet μ

private theorem prekopa_leindler_addHaar (μ : Measure F) [μ.IsAddHaarMeasure]
    {f g h : F → ℝ≥0∞} (hh : AEMeasurable h μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (combo : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ ∫⁻ x, h x ∂μ := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ _).trans (Module.finBasis ℝ F).equivFunL.symm
  have : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume.map e)
  have hc0 : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hμ : μ = (c : ℝ≥0∞) • volume.map e := Measure.isAddLeftInvariant_eq_smul μ (volume.map e)
  have he : MeasurePreserving e volume (volume.map e) := e.continuous.measurable.measurePreserving _
  have hac : volume.map e ≪ μ := by
    rw [hμ]
    exact Measure.absolutelyContinuous_smul hc0
  have hhm : AEMeasurable (h ∘ e) volume := by
    obtain ⟨h', hh'm, hh'ae⟩ := hh.mono_ac hac
    exact ⟨h' ∘ e, hh'm.comp e.continuous.measurable, he.quasiMeasurePreserving.ae_eq_comp hh'ae⟩
  have hpl := Cslib.ForMathlib.MeasureTheory.prekopa_leindler hhm ha hb hab fun x y => by
    simpa [Function.comp_apply, map_add, map_smul] using combo (e x) (e y)
  have hlin (u : F → ℝ≥0∞) : ∫⁻ x, u x ∂μ = (c : ℝ≥0∞) * ∫⁻ x, u (e x) := by
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.lintegral_map u
  rw [hlin f, hlin g, hlin h, ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm,
    ← ENNReal.rpow_add a b hc0 ENNReal.coe_ne_top, hab, ENNReal.rpow_one]
  exact mul_le_mul_right hpl _

private theorem IsLogconcave.lintegral_marginal {G : Type*} [AddCommGroup G] [Module ℝ G]
    {f : G × F → ℝ} (hf : IsLogconcave f) (ν : Measure F) [ν.IsAddHaarMeasure]
    (x y : G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ z, ENNReal.ofReal (f (x, z)) ∂ν) ^ (1 - t) *
      (∫⁻ z, ENNReal.ofReal (f (y, z)) ∂ν) ^ t ≤
      ∫⁻ z, ENNReal.ofReal (f ((1 - t) • x + t • y, z)) ∂ν := by
  have hslice (w : G) : IsLogconcave (fun z => f (w, z)) :=
    hf.comp_affineMap ((AffineMap.const ℝ F w).prod (AffineMap.id ℝ F))
  have hh : AEMeasurable (fun z => ENNReal.ofReal (f ((1 - t) • x + t • y, z))) ν :=
    ((hslice _).nullMeasurable ν).aemeasurable.ennreal_ofReal
  refine prekopa_leindler_addHaar ν hh (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t) fun z w => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (x, z)) (sub_pos.2 ht.2).le,
    ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (y, w)) ht.1.le,
    ← ENNReal.ofReal_mul (rpow_nonneg (hf.nonneg (x, z)) _)]
  exact ENNReal.ofReal_le_ofReal (hf.rpow_mul_le (x, z) (y, w) t ⟨ht.1.le, ht.2.le⟩)

/-- If `f : G × F → ℝ` is log-concave and every fiber `y ↦ f (x, y)` is integrable with respect
to an additive Haar measure `ν`, then the marginal `x ↦ ∫ y, f (x, y) ∂ν` is log-concave
(unregistered foundational step after [LovaszVempala2007], Theorem 5.1, p. 14). -/
theorem IsLogconcave.marginal {G : Type*} [AddCommGroup G] [Module ℝ G]
    {f : G × F → ℝ} (hf : IsLogconcave f) {ν : Measure F} [ν.IsAddHaarMeasure]
    (hint : ∀ x, Integrable (fun y => f (x, y)) ν) :
    IsLogconcave (fun x => ∫ y, f (x, y) ∂ν) := by
  have hnn (x : G) : 0 ≤ ∫ y, f (x, y) ∂ν := integral_nonneg fun y => hf.nonneg (x, y)
  refine isLogconcave_of_Ioo hnn fun x y t ht => ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (hnn _),
    ENNReal.ofReal_mul (rpow_nonneg (hnn x) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hnn x) (sub_pos.2 ht.2).le,
    ← ENNReal.ofReal_rpow_of_nonneg (hnn y) ht.1.le,
    ofReal_integral_eq_lintegral_ofReal (hint x) (.of_forall fun _ => hf.nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hint y) (.of_forall fun _ => hf.nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall fun _ => hf.nonneg _)]
  exact hf.lintegral_marginal ν x y ht

/-- If a log-concave function `f : E × F → ℝ` is integrable with strictly positive total integral,
then every fiber `y ↦ f (x, y)` is integrable (not merely almost every fiber). -/
theorem IsLogconcave.integrable_prod_right {f : E × F → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} {ν : Measure F} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hint : Integrable f (μ.prod ν)) (hpos : 0 < ∫ p, f p ∂(μ.prod ν)) (x : E) :
    Integrable (fun y => f (x, y)) ν := by
  have hslice : IsLogconcave (fun y => f (x, y)) :=
    hf.comp_affineMap ((AffineMap.const ℝ F x).prod (AffineMap.id ℝ F))
  refine ⟨(hslice.nullMeasurable ν).aemeasurable.aestronglyMeasurable, ?_⟩
  let g : E → ℝ≥0∞ := fun u => ∫⁻ y, ENNReal.ofReal (f (u, y)) ∂ν
  have hfm : AEMeasurable (fun p => ENNReal.ofReal (f p)) (μ.prod ν) :=
    (hf.nullMeasurable (μ.prod ν)).aemeasurable.ennreal_ofReal
  have hg_meas : AEMeasurable g μ := hfm.lintegral_prod_right'
  have hg_int : ∫⁻ u, g u ∂μ < ⊤ := by
    rw [← lintegral_prod _ hfm]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall hf.nonneg)).1 hint.hasFiniteIntegral
  have hg_pos : μ {u | 0 < g u} ≠ 0 := by
    intro h0
    have hae : g =ᵐ[μ] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
      exact nonpos_iff_eq_zero.1 (not_lt.1 hu)
    have hlt := ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf.nonneg)
    rw [lintegral_prod _ hfm, lintegral_congr_ae hae] at hlt
    simp only [Pi.zero_apply, lintegral_zero] at hlt
    exact (ENNReal.ofReal_pos.2 hpos).ne' hlt
  have hfin : g x ≠ ⊤ := by
    intro htop
    have hsub : (fun u => (2 : ℝ)⁻¹ • (x + u)) '' {u | 0 < g u} ⊆ {w | g w = ⊤} := by
      rintro _ ⟨u, hu, rfl⟩
      have hmid := hf.lintegral_marginal ν x u (t := (2 : ℝ)⁻¹) (by norm_num)
      have heq : (1 - (2 : ℝ)⁻¹) • x + (2 : ℝ)⁻¹ • u = (2 : ℝ)⁻¹ • (x + u) := by
        rw [smul_add]
        congr 2
        norm_num
      rw [heq] at hmid
      have hlhs : g x ^ (1 - (2 : ℝ)⁻¹) * g u ^ (2 : ℝ)⁻¹ = ⊤ := by
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul]
        exact (ENNReal.rpow_pos_of_nonneg hu (by norm_num)).ne'
      exact top_unique (hlhs ▸ hmid)
    have himg : 0 < μ {w | g w = ⊤} := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have himg_eq : (fun u => (2 : ℝ)⁻¹ • (x + u)) '' {u | 0 < g u} =
          (2 : ℝ)⁻¹ • ((fun u => x + u) '' {u | 0 < g u}) :=
        (Set.image_image (fun w => (2 : ℝ)⁻¹ • w) (fun u => x + u) {u | 0 < g u}).symm
      rw [himg_eq, Measure.addHaar_smul, image_add_left, measure_preimage_add]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hg_pos
    exact (measure_eq_top_of_lintegral_ne_top hg_meas hg_int.ne).not_gt himg
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hf.nonneg _)).2 hfin.lt_top

/-- The convolution of two integrable log-concave functions with respect to an additive Haar
measure `μ` is log-concave (unregistered foundational step after [LovaszVempala2007], Theorem 5.1,
p. 14). -/
theorem IsLogconcave.convolution {f g : E → ℝ} (hf : IsLogconcave f) (hg : IsLogconcave g)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hgi : Integrable g μ) :
    IsLogconcave (fun z => ∫ x, f x * g (z - x) ∂μ) := by
  have hf_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf.nonneg
  rcases hf_nn.eq_or_lt with hf0 | hfpos
  · have hz (z : E) : ∫ x, f x * g (z - x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg hf.nonneg hfi).1 hf0.symm] with x hx
      simp [hx]
    simpa only [hz] using isLogconcave_zero
  have hg_nn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg.nonneg
  rcases hg_nn.eq_or_lt with hg0 | hgpos
  · have hz (z : E) : ∫ x, f x * g (z - x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hae := (Measure.measurePreserving_sub_left μ z).quasiMeasurePreserving.ae_eq_comp
        ((integral_eq_zero_iff_of_nonneg hg.nonneg hgi).1 hg0.symm)
      filter_upwards [hae] with x hx
      dsimp only [Function.comp_apply, Pi.zero_apply] at hx ⊢
      rw [hx, mul_zero]
    simpa only [hz] using isLogconcave_zero
  let k : E × E → ℝ := fun p => f p.2 * g (p.1 - p.2)
  have hk_lc : IsLogconcave k :=
    (hf.comp_affineMap (LinearMap.snd ℝ E E).toAffineMap).mul
      (hg.comp_affineMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap)
  let ψ : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hmp : MeasurePreserving ψ (μ.prod μ) (μ.prod μ) := measurePreserving_sub_prod μ μ
  have hk_int : Integrable k (μ.prod μ) := by
    have hcomp := (hmp.integrable_comp_emb ψ.measurableEmbedding).2 (hgi.mul_prod hfi)
    exact hcomp.congr (.of_forall fun p => mul_comm _ _)
  have hk_pos : 0 < ∫ p, k p ∂(μ.prod μ) := by
    have hprod_eq : ∫ p, k p ∂(μ.prod μ) = ∫ p, g p.1 * f p.2 ∂(μ.prod μ) := by
      simpa only [k, ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_comm (g _)] using
        hmp.integral_comp ψ.measurableEmbedding (fun p : E × E => g p.1 * f p.2)
    rw [hprod_eq, integral_prod_mul]
    exact mul_pos hgpos hfpos
  exact hk_lc.marginal (hk_lc.integrable_prod_right hk_int hk_pos)

private theorem IsLogconcave.setIntegral_sub_mem {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E}
    [μ.IsAddHaarMeasure] (hfi : Integrable f μ) {s : Set E} (hs : Convex ℝ s) :
    IsLogconcave (fun z => ∫ x in {x | z - x ∈ s}, f x ∂μ) := by
  let k : E × E → ℝ := fun p => s.indicator (fun _ => (1 : ℝ)) (p.1 - p.2) * f p.2
  have hk : IsLogconcave k :=
    ((isLogconcave_indicator_one hs).comp_affineMap
      (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap).mul
      (hf.comp_affineMap (LinearMap.snd ℝ E E).toAffineMap)
  have hint (z : E) : Integrable (fun x => k (z, x)) μ := by
    have hslice := hk.comp_affineMap ((AffineMap.const ℝ E z).prod (AffineMap.id ℝ E))
    refine hfi.mono' (hslice.nullMeasurable μ).aemeasurable.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hk.nonneg (z, x))]
    dsimp only [k]
    by_cases hx : z - x ∈ s <;> simp [hx, hf.nonneg x]
  have heq (z : E) : ∫ x, k (z, x) ∂μ = ∫ x in {x | z - x ∈ s}, f x ∂μ := by
    have hnm : NullMeasurableSet {x | z - x ∈ s} μ :=
      (hs.affine_preimage (AffineMap.const ℝ E z - AffineMap.id ℝ E)).nullMeasurableSet μ
    rw [← integral_indicator₀ hnm]
    congr 1
    ext x
    by_cases hx : z - x ∈ s <;> simp [k, hx]
  simpa only [heq] using hk.marginal hint

/-- For an integrable log-concave function `f`, its cumulative distribution function
`z ↦ ∫ x in Set.Iic z, f x ∂μ` is log-concave (unregistered foundational step after
[LovaszVempala2007], Theorem 5.1, p. 14 within §5.1, pp. 13–14). -/
theorem IsLogconcave.setIntegral_Iic [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) :
    IsLogconcave (fun z => ∫ x in Iic z, f x ∂μ) := by
  have h := hf.setIntegral_sub_mem hfi (convex_Ici (0 : E))
  have heq (z : E) : {x : E | z - x ∈ Ici (0 : E)} = Iic z := by
    ext x
    simp [sub_nonneg]
  simpa only [heq] using h

/-- Pushforward of a measure with an integrable log-concave density along a surjective affine map
admits an integrable log-concave density with respect to any additive Haar measure on the
codomain. -/
theorem IsLogconcave.exists_density_map_affineMap {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} {ν : Measure F} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hfi : Integrable f μ) (φ : E →ᵃ[ℝ] F) (hφ : Function.Surjective φ) :
    ∃ g : F → ℝ, IsLogconcave g ∧ Integrable g ν ∧
      (μ.withDensity (fun x => ENNReal.ofReal (f x))).map φ =
        ν.withDensity (fun y => ENNReal.ofReal (g y)) := by
  have hφ_eq (x : E) : φ x = φ.linear x + φ 0 := by
    simpa [vadd_eq_add] using φ.map_vadd 0 x
  have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
  rcases (integral_nonneg hf.nonneg : 0 ≤ ∫ x, f x ∂μ).eq_or_lt with hf0 | hfpos
  · refine ⟨fun _ => 0, isLogconcave_zero, integrable_zero _ _ _, ?_⟩
    have hae : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ] 0 :=
      ((integral_eq_zero_iff_of_nonneg hf.nonneg hfi).1 hf0.symm).mono fun x hx => by simp [hx]
    simp [withDensity_congr_ae hae]
  have hLsurj : Function.Surjective φ.linear := fun y =>
    (hφ (y + φ 0)).imp fun x hx => add_right_cancel (by rwa [← hφ_eq x])
  let K : Submodule ℝ E := LinearMap.ker φ.linear
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl K
  let L' : T ≃L[ℝ] F := (LinearEquiv.ofBijective (φ.linear.domRestrict T)
    ⟨LinearMap.injective_domRestrict_iff.2 hT.symm.disjoint,
      (LinearMap.surjective_domRestrict_iff hLsurj).2 hT.symm.codisjoint⟩).toContinuousLinearEquiv
  let e : (F × K) ≃L[ℝ] E := (L'.symm.prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans
    (Submodule.prodEquivOfIsCompl T K hT.symm).toContinuousLinearEquiv
  let μK : Measure K := Measure.addHaar
  have : ((ν.prod μK).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map (ν.prod μK)
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ((ν.prod μK).map e)
  have hcpos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμ : μ = (c : ℝ≥0∞) • (ν.prod μK).map e := Measure.isAddLeftInvariant_eq_smul _ _
  have hfe_lc : IsLogconcave (fun p : F × K => f (e p)) := hf.comp_affineMap e.toAffineMap
  have he_mp : MeasurePreserving e (ν.prod μK) ((ν.prod μK).map e) :=
    e.continuous.measurable.measurePreserving _
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hfe_int : Integrable (fun p : F × K => f (e p)) (ν.prod μK) :=
    (he_mp.integrable_comp_emb he_emb).2
      ((integrable_smul_measure (ENNReal.coe_ne_zero.2 hcpos.ne') ENNReal.coe_ne_top).1 (hμ ▸ hfi))
  have hfe_pos : 0 < ∫ p, f (e p) ∂(ν.prod μK) := by
    rw [hμ, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      ← he_mp.integral_comp he_emb f] at hfpos
    exact pos_of_mul_pos_right hfpos c.coe_nonneg
  let h : F → ℝ := fun w => ∫ z, f (e (w, z)) ∂μK
  have hfib := hfe_lc.integrable_prod_right hfe_int hfe_pos
  have hh_lc : IsLogconcave h := hfe_lc.marginal hfib
  let g : F → ℝ := fun y => (c : ℝ) * h (y - φ 0)
  refine ⟨g, (hh_lc.comp_affineMap (AffineMap.id ℝ F - AffineMap.const ℝ F (φ 0))).const_mul
      c.coe_nonneg, (hfe_int.integral_prod_left.comp_sub_right (φ 0)).const_mul c,
      Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hφ_cont.measurable hs, withDensity_apply _ (hs.preimage hφ_cont.measurable),
    withDensity_apply _ hs, hμ, Measure.restrict_smul, lintegral_smul_measure,
    ← he_mp.setLIntegral_comp_preimage_emb he_emb (fun x => ENNReal.ofReal (f x)) (φ ⁻¹' s)]
  have hpre : e ⁻¹' (φ ⁻¹' s) = ((fun y => y + φ 0) ⁻¹' s) ×ˢ (univ : Set K) := by
    ext ⟨w, z⟩
    have hL : φ.linear ((L'.symm w : T) : E) = w := L'.apply_symm_apply w
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
    rw [hφ_eq, show e (w, z) = ((L'.symm w : T) : E) + (z : E) from rfl, map_add, hL,
      LinearMap.mem_ker.1 z.property, add_zero]
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ ((hfe_lc.nullMeasurable (ν.prod μK)).aemeasurable.ennreal_ofReal.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hfib _) (.of_forall fun _ => hf.nonneg _)]
  change (c : ℝ≥0∞) * ∫⁻ w in (fun y => y + φ 0) ⁻¹' s, ENNReal.ofReal (h w) ∂ν = _
  rw [← (measurePreserving_add_right ν (φ 0)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (φ 0)).measurableEmbedding (fun y => ENNReal.ofReal (g y)) s,
    ← lintegral_const_mul'' _ (hh_lc.nullMeasurable ν).aemeasurable.ennreal_ofReal.restrict]
  exact setLIntegral_congr_fun (hs.preimage (measurable_id.add_const (φ 0))) fun w _ => by
    simp [g, h, ENNReal.ofReal_mul c.coe_nonneg]

end HaarPrekopa

section DecayAndCentroid

private theorem exists_right_exp_decay {f : ℝ → ℝ} (hf : IsLogconcave f) (hfi : Integrable f)
    {a : ℝ} (ha : 0 < f a) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ x, a + R ≤ x → f x ≤ f a * exp (-c * (x - a)) := by
  let R : ℝ := 2 * (∫ t, f t) / f a + 1
  have hR : 0 < R := by
    have : 0 ≤ ∫ t, f t := integral_nonneg fun t => hf.nonneg t
    positivity
  have hlt : f (a + R) < f a / 2 := by
    by_contra hge
    push Not at hge
    have hlow : ∀ x ∈ Icc a (a + R), f a / 2 ≤ f x := fun _ hx =>
      (hf.convex_superlevel (f a / 2)).ordConnected.out (by dsimp; linarith) hge hx
    have hint_le : ∫ _ in Icc a (a + R), f a / 2 ≤ ∫ t, f t :=
      (setIntegral_mono_on integrableOn_const hfi.integrableOn measurableSet_Icc hlow).trans
        (setIntegral_le_integral hfi (.of_forall hf.nonneg))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hint_le
    dsimp only [R] at hint_le
    field_simp at hint_le
    linarith
  refine ⟨R, log 2 / R, hR, div_pos (log_pos one_lt_two) hR, fun x hx => ?_⟩
  rcases (hf.nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]
    positivity
  have hxa : 0 < x - a := by linarith
  let t : ℝ := R / (x - a)
  have ht_pos : 0 < t := div_pos hR hxa
  have ht_le : t ≤ 1 := (div_le_one hxa).2 (by linarith)
  have hpt : (1 - t) • a + t • x = a + R := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hcombo := hf.rpow_mul_le a x t ⟨ht_pos.le, ht_le⟩
  rw [hpt] at hcombo
  have h1 : f (a + R) < f a * exp (-log 2) := by rwa [exp_neg, exp_log two_pos, ← div_eq_mul_inv]
  have hp := mul_pos (rpow_pos_of_pos ha (1 - t)) (rpow_pos_of_pos hxpos t)
  have hl := log_le_log hp (hcombo.trans h1.le)
  rw [log_mul (rpow_pos_of_pos ha _).ne' (rpow_pos_of_pos hxpos _).ne', log_rpow ha, log_rpow hxpos,
    log_mul ha.ne' (exp_pos _).ne', log_exp] at hl
  rw [← log_le_log_iff hxpos (mul_pos ha (exp_pos _)), log_mul ha.ne' (exp_pos _).ne', log_exp]
  have hdiv : log (f x) - log (f a) ≤ -log 2 / t := (le_div_iff₀ ht_pos).2 (by linarith)
  calc log (f x) ≤ log (f a) + -log 2 / t := by linarith
    _ = log (f a) + -(log 2 / R) * (x - a) := by
        dsimp only [t]
        field_simp

/-- Every integrable log-concave function `f : E → ℝ` on a finite-dimensional real normed space
with strictly positive additive-Haar integral `0 < ∫ x, f x ∂μ` is bounded above.
The positivity assumption is necessary in dimension `≥ 2` (for instance,
`f (x, y) = if y = 0 then Real.exp x else 0` is log-concave and integrable on `ℝ²` with zero
integral, yet unbounded). -/
theorem IsLogconcave.bddAbove_range_of_integral_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure]
    (hfi : Integrable f μ) (hfpos : 0 < ∫ x, f x ∂μ) : BddAbove (Set.range f) := by
  have hex_c : ∃ c > (0 : ℝ), 0 < μ {y | c ≤ f y} := by
    by_contra! hno
    have hzero (k : ℕ) : μ {y | (1 : ℝ) / (k + 1) ≤ f y} = 0 :=
      nonpos_iff_eq_zero.1 (hno _ (by positivity))
    have hae : f =ᵐ[μ] 0 := ae_iff.2 <| measure_mono_null (fun y hy => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (lt_of_le_of_ne (hf.nonneg y) (Ne.symm (by simpa using hy)))
      exact mem_iUnion.2 ⟨k, hk.le⟩) (measure_iUnion_null hzero)
    linarith [integral_eq_zero_of_ae hae]
  obtain ⟨c, hc, hμpos⟩ := hex_c
  let S : Set E := {y | c ≤ f y}
  have hS_fin : μ S < ⊤ := hfi.measure_ge_lt_top hc
  let r : ℝ := (2⁻¹ : ℝ) ^ Module.finrank ℝ E * μ.real S
  have hr : 0 < r := mul_pos (pow_pos (by positivity) _) (ENNReal.toReal_pos hμpos.ne' hS_fin.ne)
  refine ⟨((∫ w, f w ∂μ) / r) ^ 2 / c, ?_⟩
  rintro _ ⟨x, rfl⟩
  let T : Set E := (2⁻¹ : ℝ) • ((fun y => x + y) '' S)
  have hT_meas : NullMeasurableSet T μ :=
    (((hf.convex_superlevel c).translate x).smul (2⁻¹ : ℝ)).nullMeasurableSet μ
  have hT_eq : μ T = ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ E) * μ S := by
    rw [Measure.addHaar_smul, Set.image_add_left, measure_preimage_add,
      abs_of_pos (pow_pos (by positivity) _)]
  have hT_fin : μ T < ⊤ := hT_eq ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
  have hT_vol : μ.real T = r := by
    simp [measureReal_def, hT_eq, ENNReal.toReal_mul, r]
  have hlow : ∀ w ∈ T, √(c * f x) ≤ f w := by
    rintro w ⟨u, ⟨y, hy, rfl⟩, rfl⟩
    have hmid := hf.rpow_mul_le x y (2⁻¹ : ℝ) (by norm_num)
    rw [show (1 - (2⁻¹ : ℝ)) • x + (2⁻¹ : ℝ) • y = (2⁻¹ : ℝ) • (x + y) by
        rw [smul_add]; congr 2; norm_num,
      show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at hmid
    rw [sqrt_eq_rpow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, mul_comm c (f x),
      mul_rpow (hf.nonneg x) hc.le]
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hc.le hy (by norm_num))
      (rpow_nonneg (hf.nonneg x) _)).trans hmid
  have hintT : r * √(c * f x) ≤ ∫ w, f w ∂μ := by
    calc r * √(c * f x) = ∫ _ in T, √(c * f x) ∂μ := by simp [hT_vol]
      _ ≤ ∫ w, f w ∂μ := (setIntegral_mono_on₀ (integrableOn_const hT_fin.ne)
          hfi.integrableOn hT_meas hlow).trans
          (setIntegral_le_integral hfi (.of_forall hf.nonneg))
  have hp := pow_le_pow_left₀ (sqrt_nonneg _) ((le_div_iff₀' hr).2 hintT) 2
  rw [sq_sqrt (mul_nonneg hc.le (hf.nonneg x))] at hp
  exact (le_div_iff₀' hc).2 hp

/-- Every integrable 1D log-concave function `f : ℝ → ℝ` is bounded above (including the zero-mass
case, where `{x | 0 < f x}` has at most one point). -/
theorem IsLogconcave.bddAbove_range {f : ℝ → ℝ} (hf : IsLogconcave f) (hfi : Integrable f) :
    BddAbove (Set.range f) := by
  rcases (integral_nonneg hf.nonneg : 0 ≤ ∫ x, f x).eq_or_lt with h0 | hpos
  · by_contra hnb
    obtain ⟨_, ⟨a, rfl⟩, hfa⟩ := not_bddAbove_iff.1 hnb 0
    obtain ⟨_, ⟨x, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hnb (f a)
    have hne : a ≠ x := fun h => by subst h; exact hlt.false
    have hmin : ∀ y ∈ uIcc a x, f a ≤ f y := fun y hy =>
      (hf.convex_superlevel (f a)).ordConnected.uIcc_subset (le_refl (f a)) hlt.le hy
    have hint_pos : 0 < ∫ y, f y := by
      have hvol : 0 < volume.real (uIcc a x) := by
        rw [Real.volume_real_interval]
        exact abs_pos.2 (sub_ne_zero.2 hne.symm)
      have hint_u : ∫ _ in uIcc a x, f a ≤ ∫ y, f y :=
        (setIntegral_mono_on integrableOn_const hfi.integrableOn measurableSet_Icc hmin).trans
          (setIntegral_le_integral hfi (.of_forall hf.nonneg))
      rw [setIntegral_const, smul_eq_mul] at hint_u
      exact (mul_pos hvol hfa).trans_le hint_u
    linarith
  · exact hf.bddAbove_range_of_integral_pos hfi hpos

/-- Every integrable 1D log-concave function decays exponentially at infinity: there exist
`C ≥ 0` and `c > 0` such that `f x ≤ C * Real.exp (-c * |x|)` for all `x : ℝ`. -/
theorem IsLogconcave.exists_exp_decay {f : ℝ → ℝ} (hf : IsLogconcave f) (hfi : Integrable f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x : ℝ, f x ≤ C * exp (-c * |x|) := by
  by_cases ha : ∃ a, 0 < f a
  · rcases ha with ⟨a, hfa⟩
    obtain ⟨R₁, c₁, hR₁, hc₁, hd₁⟩ := exists_right_exp_decay hf hfi hfa
    have hneg_lc : IsLogconcave (fun x => f (-x)) :=
      hf.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
    obtain ⟨R₂, c₂, hR₂, hc₂, hd₂⟩ := exists_right_exp_decay hneg_lc hfi.comp_neg
      (a := -a) (by simpa using hfa)
    obtain ⟨M, hM⟩ := hf.bddAbove_range hfi
    have hMnn : 0 ≤ M := (hf.nonneg a).trans (hM (mem_range_self a))
    let R : ℝ := max R₁ R₂
    let c : ℝ := Min.min c₁ c₂
    have hR : 0 ≤ R := hR₁.le.trans (le_max_left R₁ R₂)
    have hc : 0 < c := lt_min hc₁ hc₂
    refine ⟨M * exp (c * (|a| + R)), c, by positivity, hc, fun x => ?_⟩
    rw [mul_assoc, ← exp_add]
    by_cases hx : R ≤ |x - a|
    · have hdecay : f x ≤ f a * exp (-c * |x - a|) := by
        rcases le_or_gt a x with hax | hax
        · rw [abs_of_nonneg (sub_nonneg.2 hax)] at hx ⊢
          exact (hd₁ x (by linarith [le_max_left R₁ R₂])).trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])) hfa.le)
        · rw [abs_of_neg (sub_neg.2 hax)] at hx ⊢
          have h2 : f x ≤ f a * exp (-c₂ * (a - x)) := by
            simpa [sub_eq_add_neg, add_comm] using hd₂ (-x) (by linarith [le_max_right R₁ R₂])
          exact h2.trans
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])) hfa.le)
      exact hdecay.trans (mul_le_mul (hM (mem_range_self a)) (exp_le_exp.2
        (by nlinarith [abs_sub_abs_le_abs_sub x a])) (exp_pos _).le hMnn)
    · push Not at hx
      simpa using mul_le_mul (hM (mem_range_self x)) (one_le_exp_iff.2
        (by nlinarith [abs_sub_abs_le_abs_sub x a])) zero_le_one hMnn
  · exact ⟨0, 1, le_rfl, one_pos, fun x => by simp [le_of_not_gt fun hx => ha ⟨x, hx⟩]⟩

/-- Every integrable 1D log-concave function `f : ℝ → ℝ` has integrable polynomial moments
`x ↦ x ^ k * f x` for every `k : ℕ`. -/
theorem IsLogconcave.integrable_pow_mul {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (k : ℕ) : Integrable (fun x => x ^ k * f x) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := hf.exists_exp_decay hfi
  let c' : ℝ := c / (2 * (k + 1 : ℝ))
  have hc' : 0 < c' := div_pos hc (by positivity)
  have hdom : Integrable (fun x : ℝ => C / c' ^ k * exp (-(c / 2) * |x|)) := by
    refine (integrableOn_univ.1 ?_).const_mul _
    rw [← Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_exp_mul_Iic (half_pos hc) 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos hx, neg_mul_neg]) measurableSet_Iic).union
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 (half_pos hc)) 0).congr_fun
        (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi)
  refine hdom.mono' ((continuous_pow k).aestronglyMeasurable.mul hfi.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (hf.nonneg x)]
  have hpow : |x| ^ k ≤ exp ((k : ℝ) * c' * |x|) / c' ^ k := by
    rw [le_div_iff₀ (pow_pos hc' k), ← mul_pow, mul_comm |x|, mul_assoc (k : ℝ),
      exp_natCast_mul]
    exact pow_le_pow_left₀ (mul_nonneg hc'.le (abs_nonneg x))
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (c' * |x|))) k
  have hk : (k : ℝ) * c' - c ≤ -(c / 2) := by
    have hkc : (k : ℝ) * c' ≤ c / 2 := by
      rw [show c' = c / (2 * (k + 1 : ℝ)) from rfl, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    linarith
  calc |x| ^ k * f x
      ≤ (exp ((k : ℝ) * c' * |x|) / c' ^ k) * (C * exp (-c * |x|)) :=
        mul_le_mul hpow (hdec x) (hf.nonneg x) (by positivity)
    _ = C / c' ^ k * exp (((k : ℝ) * c' - c) * |x|) := by
        rw [show exp ((k : ℝ) * c' * |x|) / c' ^ k * (C * exp (-c * |x|)) =
          C / c' ^ k * (exp ((k : ℝ) * c' * |x|) * exp (-c * |x|)) by ring, ← exp_add]
        congr 2
        ring
    _ ≤ C / c' ^ k * exp (-(c / 2) * |x|) := by
        gcongr

/-- Any `k`-th moment `t ↦ t ^ k * g t` of a function `g : ℝ → ℝ` that is integrable on a set `s`
with log-concave zero-extension `s.indicator g` is integrable on `s`. -/
theorem IsLogconcave.integrableOn_pow_mul {s : Set ℝ} {g : ℝ → ℝ}
    (hg : IsLogconcave (s.indicator g)) (hgi : IntegrableOn g s) (k : ℕ) :
    IntegrableOn (fun t => t ^ k * g t) s := by
  let u : Set ℝ := Function.support (s.indicator g)
  have hu_sub : u ⊆ s := fun _ ht => by_contra fun h => ht (indicator_of_notMem h g)
  have hu_meas : MeasurableSet u :=
    (isLogconcave_iff_convex_support_concaveOn_log.1 hg).2.1.ordConnected.measurableSet
  have hsi : Integrable (s.indicator g) := by
    have hu_ind : u.indicator g = s.indicator g := by
      ext t
      by_cases ht : t ∈ u
      · simp [ht, hu_sub ht]
      · simp [ht, Function.notMem_support.1 ht]
    exact hu_ind ▸ (integrable_indicator_iff hu_meas).2 (hgi.mono_set hu_sub)
  let h : ℝ → ℝ := hgi.aestronglyMeasurable.mk g
  let B : Set ℝ := uᶜ ∩ {t | h t ≠ 0}
  have hB_meas : MeasurableSet B :=
    hu_meas.compl.inter ((measurableSet_singleton (0 : ℝ)).compl.preimage
      hgi.aestronglyMeasurable.measurable_mk)
  have hB_null : (volume.restrict s) B = 0 := by
    rw [Measure.restrict_apply hB_meas]
    refine measure_mono_null ?_
      (Measure.measure_inter_eq_zero_of_restrict (ae_iff.1 hgi.aestronglyMeasurable.ae_eq_mk))
    rintro t ⟨⟨ht_u, ht_h⟩, ht_s⟩
    exact ⟨fun heq => ht_h <|
      heq.symm.trans <| by_contra fun hg0 => ht_u (by simp [u, ht_s, hg0]), ht_s⟩
  have hae : g =ᵐ[volume.restrict s] s.indicator g := by
    refine ae_iff.2 (measure_mono_null (fun t ht => ?_)
      (measure_union_null (ae_iff.1 hgi.aestronglyMeasurable.ae_eq_mk) hB_null))
    by_cases hgh : g t = h t
    · refine Or.inr ⟨fun htu => ht ?_, fun hh0 => ht ?_⟩
      · exact (indicator_of_mem (hu_sub htu) g).symm
      · have hts : t ∉ s := fun hts => ht (indicator_of_mem hts g).symm
        simp [hts, hgh, hh0]
    · exact Or.inl hgh
  exact (hg.integrable_pow_mul hsi k).integrableOn.congr
    (hae.symm.mono fun t ht => by dsimp only; rw [ht])

private theorem integrable_abs_linear_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure]
    (hfi : Integrable f μ) (ℓ : E →ₗ[ℝ] ℝ) : Integrable (fun x => |ℓ x| * f x) μ := by
  by_cases h0 : ℓ = 0
  · simp [h0]
  obtain ⟨g, hg_lc, hg_int, hmap⟩ :=
    hf.exists_density_map_affineMap (ν := volume) hfi ℓ.toAffineMap (ℓ.surjective h0)
  have h1 : Integrable (fun t : ℝ => |t|)
      ((μ.withDensity (fun x => ENNReal.ofReal (f x))).map ℓ) := by
    rw [show (μ.withDensity (fun x => ENNReal.ofReal (f x))).map ℓ =
        volume.withDensity (fun t => ENNReal.ofReal (g t)) from hmap,
      integrable_withDensity_iff_integrable_smul₀' hg_int.aemeasurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (hg_lc.integrable_pow_mul hg_int 1).norm.congr (.of_forall fun t => by
      simp [ENNReal.toReal_ofReal (hg_lc.nonneg t), abs_of_nonneg (hg_lc.nonneg t), mul_comm])
  have h2 := h1.comp_measurable (LinearMap.continuous_of_finiteDimensional ℓ).measurable
  rw [integrable_withDensity_iff_integrable_smul₀' hfi.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
  exact h2.congr (.of_forall fun x => by simp [ENNReal.toReal_ofReal (hf.nonneg x), mul_comm])

/-- Every integrable log-concave function on a finite-dimensional real normed space has an
integrable first moment `x ↦ f x • x`, ensuring existence of the centroid (whose definition is
given in [LovaszVempala2007], §2.1, p. 4; standalone integrability is proved here). -/
theorem IsLogconcave.integrable_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) :
    Integrable (fun x => f x • x) μ := by
  let b := Module.finBasis ℝ E
  have heq : (fun x => ∑ i, (f x * b.coord i x) • b i) = fun x => f x • x := by
    ext x
    simp_rw [← smul_smul, ← Finset.smul_sum, b.coord_apply, b.sum_repr]
  rw [← heq]
  refine integrable_finsetSum Finset.univ fun i _ =>
    ((integrable_abs_linear_mul hf hfi (b.coord i)).mul_const ‖b i‖).mono'
      ((hfi.aestronglyMeasurable.mul
        (b.coord i).continuous_of_finiteDimensional.aestronglyMeasurable).smul_const _)
      (.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), mul_comm (f x)]

end DecayAndCentroid

section Grunbaum

private theorem lintegral_Ioi_zero_eq_Iic_neg (u : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), u x = ∫⁻ x in Iic (0 : ℝ), u (-x) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding u (Ioi (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x
    simp
  rw [hpre] at hmp
  exact hmp.symm.trans (setLIntegral_congr Iio_ae_eq_Iic)

private theorem lintegral_cdf_Iic_zero {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hxm : Integrable (fun x => x * f x)) :
    ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t) =
      ENNReal.ofReal (∫ t in Iic (0 : ℝ), (-t) * f t) := by
  let ν : Measure ℝ := (volume.restrict (Iic (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (f t))
  have h1 : ∫⁻ s in Ioi (0 : ℝ), ν {t | s ≤ -t} =
      ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t) := by
    rw [lintegral_Ioi_zero_eq_Iic_neg]
    refine setLIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    rw [show {t : ℝ | -x ≤ -t} = Iic x from Set.ext fun _ => neg_le_neg_iff,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.2 (Iic_subset_Iic.2 hx),
      ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (.of_forall hnn)]
  have h2 := lintegral_eq_lintegral_meas_le ν (withDensity_absolutelyContinuous
    (volume.restrict (Iic (0 : ℝ))) _ ((ae_restrict_mem measurableSet_Iic).mono fun t ht =>
      neg_nonneg.2 ht.out)) continuous_neg.measurable.aemeasurable
  have h3 := lintegral_withDensity_eq_lintegral_mul₀' (μ := volume.restrict (Iic (0 : ℝ)))
    (hfi.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
    continuous_neg.measurable.ennreal_ofReal.aemeasurable
  rw [← h1, ← h2, h3, setLIntegral_congr_fun measurableSet_Iic fun t ht => by
      rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (neg_nonneg.2 ht)],
    ← ofReal_integral_eq_lintegral_ofReal
      (hxm.neg.integrableOn.congr_fun (fun _ _ => (neg_mul _ _).symm) measurableSet_Iic)
      (ae_restrict_of_forall_mem measurableSet_Iic fun _ ht =>
        mul_nonneg (neg_nonneg.2 ht) (hnn _))]

private theorem lintegral_cdf_balance {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hxm : Integrable (fun x => x * f x)) (hf1 : ∫ t, f t = 1) (hmean : ∫ t, t * f t = 0) :
    ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (∫ t in Iic x, f t) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - ∫ t in Iic x, f t) := by
  have hccdf (x : ℝ) : 1 - ∫ t in Iic x, f t = ∫ t in Iic (-x), f (-t) := by
    rw [integral_comp_neg_Iic, neg_neg]
    linarith [compl_Iic (a := x) ▸ (integral_add_compl measurableSet_Iic hfi).trans hf1]
  simp_rw [lintegral_cdf_Iic_zero hnn hfi hxm, lintegral_Ioi_zero_eq_Iic_neg, hccdf, neg_neg]
  rw [lintegral_cdf_Iic_zero (fun x => hnn (-x)) hfi.comp_neg
    (by simpa [neg_mul] using hxm.neg.comp_neg),
    integral_comp_neg_Iic (f := fun t => t * f t), neg_zero]
  have hadd := (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hxm).trans hmean
  simp only [compl_Iic, neg_mul, integral_neg] at hadd ⊢
  exact congrArg ENNReal.ofReal (by linarith)

/-- A 1D log-concave function `f : ℝ → ℝ` with `x₀` in the interior of its support admits a
supporting exponential upper bound `f x ≤ f x₀ * Real.exp (c * (x - x₀))` for all `x : ℝ`. -/
private theorem IsLogconcave.exists_le_mul_exp {f : ℝ → ℝ} (hf : IsLogconcave f) {x₀ : ℝ}
    (hx₀ : x₀ ∈ interior (Function.support f)) :
    ∃ c : ℝ, ∀ x : ℝ, f x ≤ f x₀ * exp (c * (x - x₀)) := by
  have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf.nonneg x₀) (Ne.symm (interior_subset hx₀))
  let φ : ℝ → ℝ := fun x => -log (f x)
  have hconv : ConvexOn ℝ (Function.support f) φ :=
    (isLogconcave_iff_convex_support_concaveOn_log.1 hf).2.2.neg
  let c := -derivWithin φ (Ioi x₀) x₀
  have hlin : ConvexOn ℝ (Function.support f) (fun x => c * x) :=
    (LinearMap.mul ℝ ℝ c).convexOn hconv.1
  have hmin : IsMinOn (fun x => φ x + c * x) (Function.support f) x₀ := by
    refine (hconv.add hlin).isMinOn_of_rightDeriv_eq_zero hx₀
      (HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi x₀))
    simpa [c] using (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hx₀).add
      ((hasDerivAt_id x₀).const_mul c).hasDerivWithinAt
  refine ⟨c, fun x => ?_⟩
  by_cases hx : 0 < f x
  · have hmx : φ x₀ + c * x₀ ≤ φ x + c * x := hmin hx.ne'
    rw [← exp_log hx, ← exp_log hx₀_pos, ← exp_add]
    exact exp_le_exp.2 (by dsimp only [φ] at hmx; linarith)
  · exact (not_lt.1 hx).trans (by positivity)

private theorem setIntegral_Iic_zero_pos_of_mean_zero {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hxm : Integrable (fun x => x * f x))
    (hf1 : ∫ x, f x = 1) (hmean : ∫ x, x * f x = 0) : 0 < ∫ x in Iic (0 : ℝ), f x := by
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hle := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall hnn) hfi.integrableOn).1 h0.symm
  have hgt := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => mul_nonneg ht.out.le (hnn _))
    hxm.integrableOn).1 <| by
    have h0' : ∫ t in Iic (0 : ℝ), t * f t = 0 :=
      integral_eq_zero_of_ae (hle.mono fun _ ht => mul_eq_zero_of_right _ ht)
    linarith [compl_Iic (a := (0 : ℝ)) ▸ (integral_add_compl measurableSet_Iic hxm).trans hmean]
  exact one_ne_zero <| hf1.symm.trans <| integral_eq_zero_of_ae <|
    ((ae_restrict_iff' measurableSet_Iic).1 hle).mp <|
      ((ae_restrict_iff' measurableSet_Ioi).1 hgt).mono fun t h2 h1 =>
        (le_or_gt t 0).elim h1 fun ht => (mul_eq_zero.1 (h2 ht)).resolve_left ht.ne'

private theorem exp_neg_one_le_setIntegral_Iic_zero {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) (hmean : ∫ x, x * f x = 0) :
    exp (-1) ≤ ∫ x in Iic (0 : ℝ), f x := by
  let G : ℝ → ℝ := fun x => ∫ t in Iic x, f t
  rcases le_or_gt 1 (G 0) with hG0 | hG0_lt
  · exact (exp_le_one_iff.2 (by norm_num)).trans hG0
  have hG_mono : Monotone G := fun _ _ hxy => setIntegral_mono_set
    hfi.integrableOn (.of_forall hf.nonneg) (.of_forall fun _ ht => ht.trans hxy)
  have hxm : Integrable (fun x => x * f x) := by
    simpa using hf.integrable_pow_mul hfi 1
  have hG0_pos : 0 < G 0 := setIntegral_Iic_zero_pos_of_mean_zero hf.nonneg hfi hxm hf1 hmean
  obtain ⟨a, hGa, ha⟩ := ((((hfi.integrableOn.continuousOn_Iic_primitive_Iic (a₀ := (0 : ℝ)) 0
    le_rfl).mono Iio_subset_Iic_self).tendsto.eventually (Ioi_mem_nhds hG0_pos)).and
    self_mem_nhdsWithin).exists
  have hG_top : Tendsto G atTop (𝓝 1) := by
    simpa only [G, iUnion_Iic, setIntegral_univ, hf1] using tendsto_setIntegral_of_monotone
      (fun _ => measurableSet_Iic) (fun _ _ h => Iic_subset_Iic.2 h) hfi.integrableOn
  obtain ⟨c, hG_exp⟩ := (hf.setIntegral_Iic hfi).exists_le_mul_exp <| mem_interior_iff_mem_nhds.2 <|
    mem_of_superset (Ioi_mem_nhds ha) fun _ hy => (hGa.trans_le (hG_mono hy.le)).ne'
  obtain ⟨y, hy1, hy2⟩ :=
    ((hG_top.eventually (Ioi_mem_nhds hG0_lt)).and (eventually_gt_atTop 0)).exists
  have hc : 0 < c := pos_of_mul_pos_left
    (one_lt_exp_iff.1 (by nlinarith [show G y ≤ G 0 * exp (c * y) by simpa using hG_exp y])) hy2.le
  have hlow : ENNReal.ofReal c⁻¹ ≤ ∫⁻ x in Iic c⁻¹, ENNReal.ofReal (G x) := by
    rw [← Iic_union_Ioc_eq_Iic (inv_pos.2 hc).le,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
      lintegral_cdf_balance hf.nonneg hfi hxm hf1 hmean,
      ← Ioc_union_Ioi_eq_Ioi (inv_pos.2 hc).le,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, add_right_comm,
      ← lintegral_add_left' (f := fun x => ENNReal.ofReal (1 - G x))
        (aemeasurable_const.sub hG_mono.measurable.aemeasurable).ennreal_ofReal.restrict]
    refine le_trans ?_ le_self_add
    simpa [Real.volume_Ioc] using (setLIntegral_one (Ioc 0 c⁻¹) (μ := volume)).symm.trans_le
      (setLIntegral_mono' measurableSet_Ioc fun x _ => by
        simpa using ENNReal.ofReal_add_le (p := 1 - G x) (q := G x))
  have hup : ∫⁻ x in Iic c⁻¹, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (G 0 * exp 1 / c) :=
    (setLIntegral_mono_ae' measurableSet_Iic (.of_forall fun x _ =>
      ENNReal.ofReal_le_ofReal (by simpa using hG_exp x))).trans_eq <| by
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Iic hc c⁻¹).const_mul (G 0)) (.of_forall fun _ => by positivity),
        integral_const_mul, integral_exp_mul_Iic hc c⁻¹, mul_inv_cancel₀ hc.ne', mul_div_assoc]
  have hineq := mul_le_mul_of_nonneg_right
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)) hc.le
  rw [inv_mul_cancel₀ hc.ne', div_mul_cancel₀ _ hc.ne'] at hineq
  exact (exp_neg 1).symm ▸ (inv_le_iff_one_le_mul₀ (exp_pos 1)).2 hineq

/-- For every integrable log-concave probability density `f : ℝ → ℝ`, the left halfline
`(-∞, μ]` ending at the mean `μ = ∫ t, t * f t` carries mass at least `Real.exp (-1)`
(unregistered foundational step, reflected lower-tail form after [LovaszVempala2007], Lemma 5.4,
p. 16, which states the upper-tail form `P(X ≥ E X) ≥ 1 / e`). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_Iic_mean {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    exp (-1) ≤ ∫ x in Iic (∫ t, t * f t), f x := by
  let m : ℝ := ∫ t, t * f t
  have hxm : Integrable (fun t => t * f t) := by
    simpa using hf.integrable_pow_mul hfi 1
  have hg_mean : ∫ x, x * f (x + m) = 0 := by
    have hsub : ∫ t, (t - m) * f t = 0 := by
      simp [sub_mul, integral_sub hxm (hfi.const_mul m), integral_const_mul, hf1, m]
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun t => (t - m) * f t) m).trans hsub
  have hshift_Iic : ∫ x in Iic (0 : ℝ), f (x + m) = ∫ x in Iic m, f x := by
    simpa using (measurePreserving_add_right volume m).setIntegral_preimage_emb
      (MeasurableEquiv.addRight m).measurableEmbedding f (Iic m)
  exact hshift_Iic ▸ exp_neg_one_le_setIntegral_Iic_zero
    (hf.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ m)) (hfi.comp_add_right m)
    ((integral_add_right_eq_self f m).trans hf1) hg_mean

/-- For every integrable log-concave probability density `f : ℝ → ℝ`, the right halfline
`[μ, ∞)` starting at the mean `μ = ∫ t, t * f t` carries mass at least `Real.exp (-1)`
(unregistered foundational step after [LovaszVempala2007], Lemma 5.4, p. 16). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_Ici_mean {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    exp (-1) ≤ ∫ x in Ici (∫ t, t * f t), f x := by
  let g : ℝ → ℝ := fun x => f (-x)
  have hg_lc : IsLogconcave g :=
    hf.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  have hg_int : Integrable g := hfi.comp_neg
  have hg1 : ∫ x, g x = 1 := (integral_neg_eq_self f volume).trans hf1
  have hgm : ∫ t, t * g t = -(∫ t, t * f t) := by
    simpa [g, neg_mul, integral_neg] using integral_neg_eq_self (fun t => (-t) * f t) volume
  have hres := hg_lc.exp_neg_one_le_setIntegral_Iic_mean hg_int hg1
  rw [hgm, integral_comp_neg_Iic, neg_neg] at hres
  exact hres.trans_eq integral_Ici_eq_integral_Ioi.symm

/-- For every integrable log-concave probability density `f : E → ℝ` on a finite-dimensional real
normed space (with additive Haar measure `μ`), any closed halfspace `{x | c ≤ ℓ x}` containing the
centroid `∫ y, f y • y ∂μ` has integral at least `Real.exp (-1)` (unregistered foundational step
after [LovaszVempala2007], Lemma 5.12, p. 24). -/
theorem IsLogconcave.exp_neg_one_le_setIntegral_halfspace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ) (hf1 : ∫ x, f x ∂μ = 1)
    (ℓ : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≤ ℓ (∫ y, f y • y ∂μ)) :
    exp (-1) ≤ ∫ x in {x | c ≤ ℓ x}, f x ∂μ := by
  have hmono : ∫ x in {x | ℓ (∫ y, f y • y ∂μ) ≤ ℓ x}, f x ∂μ ≤ ∫ x in {x | c ≤ ℓ x}, f x ∂μ :=
    setIntegral_mono_set hfi.integrableOn (.of_forall hf.nonneg)
      (.of_forall fun _ hx => hc.trans hx)
  refine le_trans ?_ hmono
  by_cases h0 : ℓ = 0
  · simp only [h0, LinearMap.zero_apply, le_refl, ofPred_true, Measure.restrict_univ, hf1]
    exact exp_le_one_iff.2 (by norm_num)
  obtain ⟨g, hg_lc, hg_int, hmap⟩ := hf.exists_density_map_affineMap (ν := volume) hfi
    ℓ.toAffineMap (ℓ.surjective h0)
  have hℓ_cont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  let νf := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let νg := volume.withDensity (fun t => ENNReal.ofReal (g t))
  have hmap' : νf.map ℓ = νg := hmap
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hfi.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun t => ENNReal.ofReal (g t)) volume :=
    hg_int.aemeasurable.ennreal_ofReal
  have hset (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ t in s, g t = ∫ x in ℓ ⁻¹' s, f x ∂μ := by
    have hm_eq := congrArg (fun m => m s) hmap'
    rw [Measure.map_apply hℓ_cont.measurable hs, withDensity_apply _ hs,
      withDensity_apply _ (hs.preimage hℓ_cont.measurable)] at hm_eq
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_lc.nonneg)
      (integral_nonneg hf.nonneg),
      ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (.of_forall hg_lc.nonneg),
      ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (.of_forall hf.nonneg)]
    exact hm_eq.symm
  have hg1 : ∫ t, g t = 1 := by simpa [hf1] using hset univ MeasurableSet.univ
  have hg_mean : ∫ t, t * g t = ℓ (∫ y, f y • y ∂μ) := by
    have hcomp := (LinearMap.toContinuousLinearMap ℓ).integral_comp_comm
      (hf.integrable_smul_id hfi)
    have h1 : ∫ t, t ∂νg = ∫ x, ℓ x ∂νf := by
      rw [← hmap']
      exact integral_map hℓ_cont.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ t, t ∂νg = ∫ t, t * g t := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hgm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp [ENNReal.toReal_ofReal (hg_lc.nonneg t), mul_comm]
    have h3 : ∫ x, ℓ x ∂νf = ∫ x, f x * ℓ x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hfm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hf.nonneg x)]
    calc ∫ t, t * g t = ∫ x, f x * ℓ x ∂μ := h2.symm.trans (h1.trans h3)
      _ = ∫ x, (LinearMap.toContinuousLinearMap ℓ) (f x • x) ∂μ := by
          simp [map_smul, smul_eq_mul]
      _ = ℓ (∫ y, f y • y ∂μ) := hcomp
  have h1d := hg_lc.exp_neg_one_le_setIntegral_Ici_mean hg_int hg1
  rw [hg_mean, hset (Ici _) measurableSet_Ici] at h1d
  exact h1d

end Grunbaum

section Witnesses

private example : IsLogconcave ((Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
  isLogconcave_indicator_one (convex_Icc 0 1)

private example : ¬ IsLogconcave (fun x : ℝ => x ^ 2) := by
  intro h
  have hmid := h.rpow_mul_le (-1) 1 (2⁻¹ : ℝ) (by norm_num)
  norm_num at hmid

private example : ¬ IsLogconcave (fun _ : ℝ => (-1 : ℝ)) := fun h => by
  linarith [h.nonneg 0]

private example :
    let f : ℝ → ℝ := (Ici (-1 : ℝ)).indicator (fun x => exp (-(x + 1)))
    IsLogconcave f ∧ ∫ x, f x = 1 ∧ ∫ x, x * f x = 0 ∧
      ∫ x in Ici (0 : ℝ), f x = exp (-1) := by
  intro f
  have hconc : ConcaveOn ℝ (Ici (-1 : ℝ)) (fun x => -(x + 1)) :=
    ((convexOn_id (convex_Ici _)).add (convexOn_const 1 (convex_Ici _))).neg
  have hlc : IsLogconcave f := isLogconcave_indicator_exp hconc
  have heq_exp (x : ℝ) : exp (-(x + 1)) = exp (-1) * exp ((-1) * x) := by
    rw [← exp_add]
    congr 1
    ring
  have hint_tail (a : ℝ) : ∫ x in Ioi a, exp (-(x + 1)) = exp (-(a + 1)) := by
    simp_rw [heq_exp]
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -1) (by norm_num) a]
    simp only [neg_mul, one_mul, div_neg, div_one, neg_neg, ← exp_add]
  have hf1 : ∫ x, f x = 1 := by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, hint_tail]
    simp
  have htail : ∫ x in Ici (0 : ℝ), f x = exp (-1) := by
    have hcongr : ∫ x in Ici (0 : ℝ), f x = ∫ x in Ici (0 : ℝ), exp (-(x + 1)) :=
      setIntegral_congr_fun measurableSet_Ici fun x hx =>
        indicator_of_mem (show (-1 : ℝ) ≤ x by linarith [mem_Ici.1 hx]) _
    rw [hcongr, integral_Ici_eq_integral_Ioi, hint_tail]
    simp
  have hmean : ∫ x, x * f x = 0 := by
    have hgi : IntegrableOn (fun x => exp (-(x + 1))) (Ici (-1)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hi := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (-1 : ℝ)).const_mul (exp (-1))
      simpa only [IntegrableOn, heq_exp] using hi
    have hxm : IntegrableOn (fun x => x * exp (-(x + 1))) (Ioi (-1)) := by
      simpa using (hlc.integrableOn_pow_mul hgi 1).mono_set Ioi_subset_Ici_self
    rw [show (fun x => x * f x) = (Ici (-1 : ℝ)).indicator (fun x => x * exp (-(x + 1))) by
          ext x
          by_cases hx : (-1 : ℝ) ≤ x <;> simp [f, hx],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hd : ∀ x ∈ Ici (-1 : ℝ),
        HasDerivAt (fun t => -(t + 1) * exp (-(t + 1))) (x * exp (-(x + 1))) x := fun x _ => by
      have h1 : HasDerivAt (fun t => -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
      exact (h1.mul h1.exp).congr_deriv (by ring)
    have h0 : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0' : Tendsto (fun x : ℝ => -(x + 1) * exp (-(x + 1))) atTop (𝓝 0) := by
      have ht := (h0.comp (tendsto_id.atTop_add tendsto_const_nhds :
        Tendsto (fun x : ℝ => x + 1) atTop atTop)).neg
      rw [neg_zero] at ht
      exact ht.congr fun x => by dsimp only [Function.comp_apply, Pi.neg_apply, id_eq]; ring_nf
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hxm h0'
  exact ⟨hlc, hf1, hmean, htail⟩

private example (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * exp (-t)) (Ioi 0) := by
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => -t) :=
    (-LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ioi 0)
  have hlc : IsLogconcave ((Ioi (0 : ℝ)).indicator (fun t => exp (-t))) :=
    isLogconcave_indicator_exp hconc
  have hgi : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  exact hlc.integrableOn_pow_mul hgi k

private example :
    let f : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.2 = 0}).indicator (fun p => exp p.1)
    IsLogconcave f ∧ Integrable f ∧ ¬ BddAbove (Set.range f) := by
  intro f
  have hcvx : Convex ℝ {p : ℝ × ℝ | p.2 = 0} :=
    (LinearMap.snd ℝ ℝ ℝ).ker.convex
  have hlc : IsLogconcave f :=
    isLogconcave_indicator_exp ((LinearMap.fst ℝ ℝ ℝ).concaveOn hcvx)
  have hae : f =ᵐ[volume] 0 := by
    have h0 : volume ({p : ℝ × ℝ | p.2 = 0}) = 0 := by
      rw [show {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ ({(0 : ℝ)} : Set ℝ) by ext ⟨x, y⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact ae_iff.2 (measure_mono_null
      (fun p hp => by_contra fun hm => hp (indicator_of_notMem hm _)) h0)
  refine ⟨hlc, (integrable_zero _ _ _).congr hae.symm, fun hbdd => ?_⟩
  obtain ⟨M, hM⟩ := hbdd
  have hle := hM ⟨(max M 0 + 1, 0), rfl⟩
  simp only [f, mem_ofPred_eq, indicator_of_mem] at hle
  linarith [add_one_le_exp (max M 0 + 1), le_max_left M 0]

end Witnesses

end Cslib.ForMathlib.Analysis
