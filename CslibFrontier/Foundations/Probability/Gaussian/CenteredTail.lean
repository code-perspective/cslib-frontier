/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
public import CslibFrontier.Foundations.Probability.Gaussian.DiscreteTail

import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Uniform tails of centered lattice Gaussians

## Main results

* `ZLattice.discreteGaussian_zero_norm_ge_le`: a bound uniform over full-rank lattices
  at every radius.
* `ZLattice.discreteGaussian_zero_norm_gt_sqrt_lt`: the strict probability bound outside
  radius `s * sqrt dim`, including dimension zero.
* `ZLattice.gaussianMass_dual_sub_one_le_of_gap`: a quantitative sufficient width criterion
  bounding the nonzero dual Gaussian mass from an explicit dual norm gap.
* `Cslib.ForMathlib.ZLattice.le_sum_gaussianWeight_ball`: lower bound on the Gaussian mass of a
  `Finset` covering a closed Euclidean ball in any full-rank lattice `L`.
* `Cslib.ForMathlib.ZLattice.gaussianMass_dual_sub_one_le_two_mul_exp`: `2 * t` explicit dual
  Gaussian mass bound under a dual norm gap when `t ≤ 1 / 2`.

## References

The strict-radius endpoint is the normalized probability form of [Regev2009], Lemma 2.5,
printed page 16 of the May 2, 2009 author version, credited there to Banaszczyk. Its mass
comparison is proved using Lemma 2.4, rather than assumed. The proof uses the exponential
moment at width `2 * s`. The dual-gap width criterion supports the dual-tail condition in
[Regev2009], Claim 3.8, and the smoothing-parameter upper bound in [MicciancioRegev2007],
Lemma 3.2. These estimates are centered at zero; uniform off-center estimates, eventual
smoothing criteria, efficient sampling and the quantum reduction remain separate work.
-/

public section

noncomputable section

open Module ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A uniform centered tail estimate obtained by doubling the width in the exponential moment. -/
theorem discreteGaussian_zero_norm_ge_le (s : ℝ) (hs : 0 < s) (R : ℝ) (hR : 0 ≤ R) :
    (discreteGaussian L s hs 0).toOuterMeasure {z : L | R ≤ ‖(z : E)‖} ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * R ^ 2 / (4 * s ^ 2))) := by
  have ht : s < 2 * s := by linarith
  have h := discreteGaussian_norm_ge_le L s hs (2 * s) ht 0 R hR
  simp only [sub_zero] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-Real.pi * (1 / s ^ 2 - 1 / (2 * s) ^ 2) * R ^ 2) *
        ((2 * s) / s) ^ finrank ℝ E :=
      mul_le_mul_of_nonneg_left (gaussianMass_zero_div_le L s hs (2 * s) ht.le)
        (Real.exp_pos _).le
    _ = 2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * R ^ 2 / (4 * s ^ 2)) := by
      have hw : (2 * s) / s = 2 := by field_simp
      rw [hw, mul_comm]
      congr 2
      field_simp
      ring

private theorem two_pow_mul_exp_lt_quarter_pow (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n * Real.exp (-3 * Real.pi * n / 4) < (1 / 4 : ℝ) ^ n := by
  have hpi : 4 * Real.log 2 < Real.pi := by
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * (3 * Real.log 2) < (n : ℝ) * (3 * Real.pi / 4) :=
    mul_lt_mul_of_pos_left (by linarith) hnR
  real_log

/-- A centered discrete Gaussian lies strictly outside radius `s * sqrt dim` with probability
strictly less than `4 ^ (-dim)`. In dimension zero the strict event is empty. -/
theorem discreteGaussian_zero_norm_gt_sqrt_lt (s : ℝ) (hs : 0 < s) :
    (discreteGaussian L s hs 0).toOuterMeasure
      {z : L | s * Real.sqrt (finrank ℝ E) < ‖(z : E)‖} <
        ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) := by
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := (finrank_zero_iff).mp hn
    have hempty : {z : L | s * Real.sqrt (finrank ℝ E) < ‖(z : E)‖} = ∅ := by
      ext z
      change (s * Real.sqrt (finrank ℝ E) < ‖(z : E)‖) ↔ False
      rw [Subsingleton.elim (z : E) 0, hn]
      simp
    rw [hempty, measure_empty, hn]
    norm_num
  · have hnpos : 0 < finrank ℝ E := Nat.pos_of_ne_zero hn
    have h := discreteGaussian_zero_norm_ge_le L s hs
      (s * Real.sqrt (finrank ℝ E)) (by positivity)
    have heq : -3 * Real.pi * (s * Real.sqrt (finrank ℝ E)) ^ 2 / (4 * s ^ 2) =
        -3 * Real.pi * finrank ℝ E / 4 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    rw [heq] at h
    have hsubset : {z : L | s * Real.sqrt (finrank ℝ E) < ‖(z : E)‖} ⊆
        {z : L | s * Real.sqrt (finrank ℝ E) ≤ ‖(z : E)‖} :=
      fun _ hz => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz))
    refine ((discreteGaussian L s hs 0).toOuterMeasure.mono hsubset).trans_lt (h.trans_lt ?_)
    ennreal_to_real using two_pow_mul_exp_lt_quarter_pow (finrank ℝ E) hnpos

private theorem discreteGaussian_nonzero_toReal
    (M : Submodule ℤ E) [DiscreteTopology M] (s : ℝ) (hs : 0 < s) :
    ((discreteGaussian M s hs 0).toOuterMeasure {z : M | z ≠ 0}).toReal =
      1 - 1 / gaussianMass M s 0 := by
  let p := discreteGaussian M s hs 0
  have hevent : {z : M | z ≠ 0} = ({0} : Set M)ᶜ := rfl
  rw [hevent, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply p
    (measurableSet_singleton 0).compl]
  change p.toMeasure.real ({0} : Set M)ᶜ = _
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), Measure.real,
    PMF.toMeasure_apply_singleton p 0 (measurableSet_singleton 0)]
  simp [p, discreteGaussian_apply_toReal, gaussianWeight]

/-- An explicit dual gap and exponential width criterion bound the actual nonzero dual mass.
The error `ε` is arbitrary and positive; it is not assumed to bound the desired mass. -/
theorem gaussianMass_dual_sub_one_le_of_gap (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 < a)
    (hgap : ∀ w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      w ≠ 0 → a ≤ ‖(w : E)‖)
    (ε : ℝ) (hε : 0 < ε)
    (hwidth : 2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * s ^ 2 * a ^ 2 / 4) ≤
      ε / (1 + ε)) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  have htail := discreteGaussian_zero_norm_ge_le D (1 / s) hs' a ha.le
  have hexp : -3 * Real.pi * a ^ 2 / (4 * (1 / s) ^ 2) =
      -3 * Real.pi * s ^ 2 * a ^ 2 / 4 := by
    field_simp
  rw [hexp] at htail
  have hsubset : {w : D | w ≠ 0} ⊆ {w : D | a ≤ ‖(w : E)‖} := fun w hw ↦ hgap w hw
  have hreal := ((discreteGaussian D (1 / s) hs' 0).toOuterMeasure.mono hsubset).trans
    (htail.trans (ENNReal.ofReal_le_ofReal hwidth))
  ennreal_to_real at hreal
  rw [OuterMeasure.measureOf_eq_coe, discreteGaussian_nonzero_toReal D (1 / s) hs'] at hreal
  have hm : 0 < gaussianMass D (1 / s) 0 := gaussianMass_pos D (1 / s) hs' 0
  have he : 0 < 1 + ε := by positivity
  have hr : 1 - 1 / gaussianMass D (1 / s) 0 =
      (gaussianMass D (1 / s) 0 - 1) / gaussianMass D (1 / s) 0 := by
    field_simp
  rw [hr] at hreal
  have hmul := (div_le_div_iff₀ hm he).mp hreal
  change gaussianMass D (1 / s) 0 - 1 ≤ ε
  nlinarith

end ZLattice

namespace Cslib.ForMathlib.ZLattice

/-- Lower bound on the Gaussian mass of any `Finset` covering a closed Euclidean ball around `c`
in a full-rank discrete lattice `L`, bounding the exterior tail via
`ProbabilityTheory.gaussianWeight_mul_exp` and `ZLattice.gaussianMass_zero_div_le`. -/
theorem le_sum_gaussianWeight_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (c : E) (F : Finset L)
    (hF : ∀ q : L, ‖(q : E) - c‖ ≤ R → q ∈ F) :
    _root_.ZLattice.gaussianMass L r c -
        (2 : ℝ) ^ finrank ℝ E * Real.exp (-3 * Real.pi * R ^ 2 / (4 * r ^ 2)) *
          _root_.ZLattice.gaussianMass L r 0 ≤
      ∑ q ∈ F, gaussianWeight r ((q : E) - c) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hs1 := _root_.ZLattice.summable_gaussianWeight L r hr c
  have hs2 := _root_.ZLattice.summable_gaussianWeight L (2 * r) (by linarith) c
  have hsplit1 : (∑ q ∈ F, gaussianWeight r ((q : E) - c)) +
      (∑' q : ↥(↑F : Set L)ᶜ, gaussianWeight r ((q : E) - c)) =
      _root_.ZLattice.gaussianMass L r c := hs1.sum_add_tsum_compl
  have hsplit2 : (∑ q ∈ F, gaussianWeight (2 * r) ((q : E) - c)) +
      (∑' q : ↥(↑F : Set L)ᶜ, gaussianWeight (2 * r) ((q : E) - c)) =
      _root_.ZLattice.gaussianMass L (2 * r) c := hs2.sum_add_tsum_compl
  have hpt (q : ↥(↑F : Set L)ᶜ) : gaussianWeight r ((q : E) - c) ≤
      Real.exp (-3 * Real.pi * R ^ 2 / (4 * r ^ 2)) *
        gaussianWeight (2 * r) ((q : E) - c) := by
    have hgt : R < ‖(q.val : E) - c‖ := not_le.mp (mt (hF q.val) q.property)
    have hκ : Real.pi * (1 / r ^ 2 - 1 / (2 * r) ^ 2) = 3 * Real.pi / (4 * r ^ 2) := by
      field_simp [hr.ne']
      ring
    rw [← gaussianWeight_mul_exp r (2 * r), hκ, mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (gaussianWeight_pos _ _).le (Real.one_le_exp ?_)
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hgt.le 2)
      (by positivity : 0 ≤ 3 * Real.pi / (4 * r ^ 2))
    linarith [show -3 * Real.pi * R ^ 2 / (4 * r ^ 2) = -(3 * Real.pi / (4 * r ^ 2) * R ^ 2) by
      ring]
  have hdiv := _root_.ZLattice.gaussianMass_zero_div_le L r hr (2 * r) (by linarith)
  rw [show 2 * r / r = 2 by field_simp [hr.ne'],
    div_le_iff₀ (_root_.ZLattice.gaussianMass_pos L r hr 0)] at hdiv
  have hsub2 : (∑' q : ↥(↑F : Set L)ᶜ, gaussianWeight (2 * r) ((q : E) - c)) ≤
      (2 : ℝ) ^ finrank ℝ E * _root_.ZLattice.gaussianMass L r 0 := by
    have hF0 : 0 ≤ ∑ q ∈ F, gaussianWeight (2 * r) ((q : E) - c) :=
      Finset.sum_nonneg fun _ _ => (gaussianWeight_pos _ _).le
    have hmax : _root_.ZLattice.gaussianMass L (2 * r) c ≤
        _root_.ZLattice.gaussianMass L (2 * r) 0 := by
      let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
      have : DiscreteTopology D := _root_.ZLattice.discreteTopology_dualSubmodule L
      have h2r : (0 : ℝ) < 2 * r := by linarith
      have hsumD : Summable (fun w : D => gaussianWeight (1 / (2 * r)) (w : E)) := by
        simpa only [sub_zero] using
          _root_.ZLattice.summable_gaussianWeight D (1 / (2 * r)) (one_div_pos.mpr h2r) 0
      have hsumCos : Summable (fun w : D =>
          gaussianWeight (1 / (2 * r)) (w : E) * Real.cos (2 * Real.pi * ⟪c, (w : E)⟫)) := by
        refine Summable.of_norm_bounded hsumD fun w => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
        exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
      rw [_root_.ZLattice.gaussianMass_eq_tsum_dual_cos L (2 * r) h2r c,
        _root_.ZLattice.gaussianMass_zero_poisson_eq L (2 * r) h2r, _root_.ZLattice.gaussianMass]
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left
        (hsumCos.tsum_le_tsum (fun w => mul_le_of_le_one_right (gaussianWeight_pos _ _).le
          (Real.cos_le_one _)) hsumD)
        (div_nonneg (pow_nonneg h2r.le _) (_root_.ZLattice.covolume_pos L volume).le)
    exact (by linarith : _ ≤ _root_.ZLattice.gaussianMass L (2 * r) c).trans (hmax.trans hdiv)
  have htail := (hs1.subtype _).tsum_le_tsum hpt ((hs2.subtype _).mul_left _)
  rw [tsum_mul_left] at htail
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hsub2 (Real.exp_pos _).le)
  linarith

/-- Explicit `2 * t` upper bound on the nonzero dual Gaussian mass from a dual norm gap `a > 0`
whenever `t = 2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * a ^ 2 / (4 * r ^ 2)) ≤ 1 / 2`. -/
theorem gaussianMass_dual_sub_one_le_two_mul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hgap : ∀ w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L, w ≠ 0 → a ≤ ‖(w : E)‖)
    (ht : (2 : ℝ) ^ finrank ℝ E * Real.exp (-3 * Real.pi * a ^ 2 / (4 * r ^ 2)) ≤ 1 / 2) :
    _root_.ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) r 0 - 1 ≤
      2 * (2 : ℝ) ^ finrank ℝ E * Real.exp (-3 * Real.pi * a ^ 2 / (4 * r ^ 2)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set t := (2 : ℝ) ^ finrank ℝ E * Real.exp (-3 * Real.pi * a ^ 2 / (4 * r ^ 2))
  have htpos : 0 < t := by positivity
  have hwidth : (2 : ℝ) ^ finrank ℝ E *
      Real.exp (-3 * Real.pi * (1 / r) ^ 2 * a ^ 2 / 4) ≤ 2 * t / (1 + 2 * t) := by
    rw [show -3 * Real.pi * (1 / r) ^ 2 * a ^ 2 / 4 = -3 * Real.pi * a ^ 2 / (4 * r ^ 2) by
      field_simp [hr.ne']]
    change t ≤ 2 * t / (1 + 2 * t)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h := _root_.ZLattice.gaussianMass_dual_sub_one_le_of_gap L (1 / r) (one_div_pos.mpr hr)
    a ha hgap (2 * t) (by positivity) hwidth
  rw [one_div_one_div] at h
  exact h.trans_eq (by ring)

end Cslib.ForMathlib.ZLattice
