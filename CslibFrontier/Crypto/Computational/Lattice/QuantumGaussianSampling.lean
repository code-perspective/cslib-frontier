/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.QFT
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Convolution
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Foundations.Quantum.Measurement.Readout
import Mathlib.Tactic.Ring

/-!
# Finite-grid quantum Gaussian Fourier sampling for dual lattices

This module is a finite-parameter intermediate step toward `#1213` (Regev's quantum worst-case to
average-case lattice reduction, after `[Regev2009]`), not a registered cited result in
`CslibFrontierResults/`. For a full-rank integer lattice `L = intLattice B ⊂ ℝⁿ` (`B.det ≠ 0`, with
no divisibility requirement between `B.det` and `2 ^ k`), fine-grid scale `M > 0`, QFT bit width
`k` (modulus `Q = 2 ^ k`), Gaussian window width `T > 0`, and primal Gaussian amplitude width
`s > 0`, it analyzes applying the exact `n`-dimensional tensor QFT circuit
`Cslib.Quantum.qftNDCodes k n` over `Cslib.Quantum.DyadicGateCode` to a Gaussian-windowed
lattice-coset superposition on `(ZMod (2 ^ k))ⁿ`, measuring in the computational basis, and
decoding by exact rational dual-basis rounding (`Cslib.Crypto.qftDualDecode`). Non-wrapping `BDD`
unique recovery, finite-ball truncation, and concrete 1-D/2-D non-vacuity witnesses live in
`CslibFrontier/Crypto/Computational/Lattice/QuantumGaussianSampling/Truncation.lean`.

## Mathematical route

1. **Exact discrete-grid Poisson transform.** For `affineLatticeShift B M Q u z =
   (M • B *ᵥ u + z) mod Q` (matching the modular arithmetic of
   `CslibFrontier/Computability/Circuit/Quantum/ReversibleArith.lean`; note that
   `encodeVecModPow2` is LSB-first while `Cslib.Quantum.bitsEquivZModVec` is big-endian, so
   connecting the two circuits requires per-coordinate bit-reversal swaps),
   `windowedLatticeGaussianAmp` sums `ρ_T(u) · ρ_{M s}(z)` over all `(u, z) ∈ ℤⁿ × ℤⁿ` mapping
   to `x`. Applying `ZLattice.gaussianMass_eq_tsum_dual` twice on the self-dual lattice
   `intLattice 1 = ℤⁿ` maps `windowedLatticeGaussianVec B M k T s` under `qftNDCodes k n` to a
   positive real product of two shifted `ℤⁿ` Gaussian masses
   (`eval_qftNDCodes_windowedLatticeGaussianVec`).
2. **Two-sided `ℓ²`-norm bounds.** Expanding collisions via `sum_sq_affineLatticeShift_eq`,
   completing the square (`Cslib.ForMathlib.ZLattice.gaussianWeight_mul_complete_square`), and
   decoupling `m ≠ 0` wrap-around terms via `gaussianWeight_mul_wrap_le` bounds the squared `ℓ²`
   norm using `ρ_{√2 s}(L)` and `qftWrapError` (without `Tⁿ` or `|det B|` loss). Poisson summation
   on `L` produces the matching prefactor `(T * M * s² / √2)ⁿ / |det B|` times `ρ_{1 / (√2 s)}(L*)`
   (`norm_sq_windowedLatticeGaussianVec_le_dual`).
3. **Dual-lattice `CloseTo` and exponential bounds.** Keeping one positive term in each dual
   Poisson sum and summing over each rounding cell via
   `ZLattice.gaussianMass_mem_Icc_of_dual_mass_le` on `intLattice Bᵀ` yields a pointwise lower
   bound (`le_toReal_measure_qftDualDecode_windowed`). Combining with
   `ZLattice.discreteGaussian_zero_norm_ge_le` bounds the total-variation distance to
   `ZLattice.discreteGaussian L* (1 / (√2 * s)) _ 0` by `qftDualSamplingError`
   (`closeTo_measure_qftNDCodes_windowedLatticeGaussian`), extending by unitarity to any unit state
   (`closeTo_measure_qftNDCodes_of_unit`) and any shifted contiguous block of a wider register
   (`closeTo_measure_shifted_qftNDCodes_of_unit`). `ZLattice.gaussianMass_dual_sub_one_le_of_gap`
   bounds `qftWrapError` and `qftDualSamplingError` in closed exponential form
   (`qftWrapError_le_exp`, `qftDualSamplingError_le_expBound`).

## Scope and conventions

* **Independent Gaussian-windowed formulation.** The coordinate register `u ∈ ℤⁿ` carries a
  spherical discrete Gaussian window `ρ_T(u)` (a product of `n` centered 1-D discrete Gaussians,
  avoiding `det B ∣ 2 ^ k` and Dirichlet-kernel boundary sums) rather than a uniform box window.
  Exact correspondence with `[Regev2009]` is not claimed; internal section and lemma locators were
  not locally inspected and are omitted.
* **Gate set and remaining steps.** Circuits use `qftNDCodes` over the unbounded-precision dyadic
  gate set `Cslib.Quantum.DyadicGateCode`, not a finite universal gate set such as `Clifford + T`
  or `{H, NOT, CNOT, Toffoli}`. Preparing the `n`-dimensional Gaussian-windowed input state,
  compiling the reversible BDD-oracle uncomputation circuit, proving polynomial-time computability
  of `qftDualDecodeCoords`, iterating the classical-quantum DGS loop, and deriving asymptotic
  `GapSVP`/`SIVP` reductions remain outside this module (`ROADMAP.md`, `#1213`).
* **Norm and distance conventions.** `‖matR B‖` and `‖(matR B)⁻¹‖` use `Matrix.Norms.L2Operator`;
  `qftDualSamplingExpBound` uses `max 1 ‖matR B‖` to keep the denominator positive at `n = 0`
  (equal to `‖matR B‖` for `n ≥ 1` and `B.det ≠ 0`). `Cslib.Probability.CloseTo` is half-`L¹` total
  variation distance in `[0, 1]`.

## Main definitions

* `Cslib.Crypto.affineLatticeShift`, `Cslib.Crypto.qftFreqVec`
* `Cslib.Crypto.windowedLatticeGaussianAmp`, `Cslib.Crypto.windowedLatticeGaussianVec`
* `Cslib.Crypto.qftDualDecodeCoords`, `Cslib.Crypto.qftDualDecode`
* `Cslib.Crypto.qftWrapError`, `Cslib.Crypto.qftDualSamplingError`,
  `Cslib.Crypto.qftDualSamplingExpBound`

## Main results

* `Cslib.Crypto.affineLatticeShift_eq_iff`,
  `Cslib.Crypto.sum_le_windowedLatticeGaussianAmp`,
  `Cslib.Crypto.sum_windowedLatticeGaussianAmp_mul_stdAddChar`,
  `Cslib.Crypto.eval_qftNDCodes_windowedLatticeGaussianVec`
* `Cslib.Crypto.qftWrapError_le_exp`, `Cslib.Crypto.gaussianWeight_mul_wrap_le`,
  `Cslib.Crypto.sum_sq_affineLatticeShift_eq`,
  `Cslib.Crypto.le_sum_sq_windowedLatticeGaussianAmp`,
  `Cslib.Crypto.sum_sq_windowedLatticeGaussianAmp_le`,
  `Cslib.Crypto.norm_sq_windowedLatticeGaussianVec_le_dual`
* `Cslib.Crypto.qftDualDecodeCoords_intCast_eq`,
  `Cslib.Crypto.qftDualSamplingError_le_expBound`,
  `Cslib.Crypto.le_norm_sq_eval_qftNDCodes_windowedLatticeGaussianVec`,
  `Cslib.Crypto.le_measureProb_qftDualDecode_windowed`,
  `Cslib.Crypto.le_toReal_measure_qftDualDecode_windowed`,
  `Cslib.Crypto.closeTo_measure_qftNDCodes_windowedLatticeGaussian`,
  `Cslib.Crypto.closeTo_measure_qftNDCodes_of_unit`,
  `Cslib.Crypto.closeTo_measure_shifted_qftNDCodes_of_unit`

## References

Cited as background (internal section and lemma locators were not inspected and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.Probability Cslib.Quantum
open Cslib.ForMathlib.ProbabilityTheory
  (gaussianWeight_le_one gaussianWeight_neg gaussianWeight_smul_eq gaussianWeight_sq)
open Cslib.ForMathlib.ZLattice
  (gaussianMass_dual_sub_one_le_two_mul_exp le_sum_gaussianWeight_ball)
open LinearMap.BilinForm (dualSubmodule)
open MeasureTheory Module ProbabilityTheory ZLattice
open NormedSpace (normalize norm_normalize)
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Real RealInnerProductSpace _root_.Matrix

/-! ### 1. Integer-lattice Gaussian identities and tail bounds -/

section LatticeGaussian

variable {n : ℕ}

private noncomputable def intVecEquiv (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    (Fin n → ℤ) ≃ intLattice B :=
  Equiv.ofBijective
    (fun u => ⟨toVecℤ (B *ᵥ u), (mem_intLattice_iff B _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h => Matrix.mulVec_injective_of_det_ne_zero hB
        (toVecℤ_injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨u, hu⟩ := (mem_intLattice_iff B x.val).mp x.property
        exact ⟨u, Subtype.ext hu.symm⟩⟩

private theorem summable_gaussianWeight_mulVec {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    Summable (fun u : Fin n → ℤ => gaussianWeight r (toVecℤ (B *ᵥ u) - c)) :=
  (intVecEquiv B hB).summable_iff.mpr (summable_gaussianWeight (intLattice B) r hr c)

private theorem gaussianMass_intLattice_eq_tsum {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    gaussianMass (intLattice B) r c =
      ∑' u : Fin n → ℤ, gaussianWeight r (toVecℤ (B *ᵥ u) - c) :=
  ((intVecEquiv B hB).tsum_eq fun z : intLattice B => gaussianWeight r ((z : _) - c)).symm

private theorem ofReal_gaussianMass_intLattice {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (gaussianMass (intLattice B) r c) =
      ∑' u : Fin n → ℤ, ENNReal.ofReal (gaussianWeight r (toVecℤ (B *ᵥ u) - c)) := by
  rw [gaussianMass_intLattice_eq_tsum hB, ENNReal.ofReal_tsum_of_nonneg
    (fun _ => (gaussianWeight_pos _ _).le) (summable_gaussianWeight_mulVec hB hr c)]

private theorem summable_gaussianWeight_intVec {r : ℝ} (hr : 0 < r) :
    Summable (fun z : Fin n → ℤ => gaussianWeight r (toVecℤ z)) := by
  simpa only [Matrix.one_mulVec, sub_zero] using
    summable_gaussianWeight_mulVec (B := (1 : Matrix (Fin n) (Fin n) ℤ)) (by simp) hr 0

private theorem gaussianMass_intLattice_one_eq_tsum (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) r c =
      ∑' z : Fin n → ℤ, gaussianWeight r (toVecℤ z - c) := by
  simpa only [Matrix.one_mulVec] using
    gaussianMass_intLattice_eq_tsum (B := (1 : Matrix (Fin n) (Fin n) ℤ)) (by simp) r c

private theorem dualSubmodule_intLattice_one (n : ℕ) :
    dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) =
      intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h1 : matR (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    ext i j
    simp [matR, Matrix.one_apply]
  have hinv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  ext x
  rw [mem_dual_intLattice_iff (by simp), mem_intLattice_iff, h1, hinv, Matrix.transpose_one]
  refine exists_congr fun c => ?_
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  exact ⟨fun h => PiLp.ext fun i => congrFun h i, fun h => congrArg WithLp.ofLp h⟩

private theorem covolume_intLattice_one (n : ℕ) :
    covolume (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) volume = 1 := by
  rw [covolume_intLattice (by simp), Matrix.det_one, Int.cast_one, abs_one]

private theorem one_le_norm_toVecℤ_of_ne_zero {v : Fin n → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ ‖toVecℤ v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact h1.trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ v) i)

private theorem gaussianWeight_toVecℤ_zero (r : ℝ) :
    gaussianWeight r (toVecℤ (0 : Fin n → ℤ)) = 1 := by
  rw [show toVecℤ (0 : Fin n → ℤ) = 0 from PiLp.ext fun _ => Int.cast_zero]
  simp [gaussianWeight]

/-- Every nonzero vector in `(intLattice Bᵀ)*` satisfies `1 ≤ ‖matR B‖ * ‖w‖` under the `ℓ²`
operator norm, supplying the dual-lattice norm gap `‖matR B‖⁻¹` for the QFT smoothing term. -/
private theorem one_le_norm_matR_mul_of_mem_dual_transpose {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ)) (hw0 : w ≠ 0) :
    (1 : ℝ) ≤ ‖matR B‖ * ‖w‖ := by
  obtain ⟨c, hc⟩ := (mem_dual_intLattice_iff (by rwa [Matrix.det_transpose]) w).mp hw
  have hmatT : (matR Bᵀ)⁻¹ᵀ = (matR B)⁻¹ := by
    change (matR B)ᵀ⁻¹ᵀ = (matR B)⁻¹
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  rw [hmatT] at hc
  have hBw : toVecℤ c = WithLp.toLp 2 (matR B *ᵥ w.ofLp) := PiLp.ext fun i => by
    change (c i : ℝ) = (matR B *ᵥ w.ofLp) i
    rw [hc, Matrix.mulVec_mulVec, matR_mul_inv hB, Matrix.one_mulVec]
  have hc0 : c ≠ 0 := fun h0 => hw0 <| PiLp.ext fun i => by
    change w.ofLp i = 0
    rw [hc, h0, show (fun j : Fin n => ((0 : Fin n → ℤ) j : ℝ)) = 0 from
      funext fun _ => Int.cast_zero, Matrix.mulVec_zero, Pi.zero_apply]
  exact (one_le_norm_toVecℤ_of_ne_zero hc0).trans (hBw ▸ Matrix.l2_opNorm_mulVec (matR B) w.ofLp)

/-- Exact Poisson summation identity for the `ℤⁿ` discrete Gaussian Fourier series at positive
width `r` and arbitrary frequency `ξ ∈ ℝⁿ`. -/
private theorem tsum_gaussianWeight_mul_fourierChar_intVec {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑' z : Fin n → ℤ,
      (gaussianWeight r (toVecℤ z) : ℂ) * (Real.fourierChar ⟪toVecℤ z, ξ⟫ : ℂ)) =
    (r : ℂ) ^ n * (gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / r) ξ : ℂ) := by
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have : IsZLattice ℝ Z := isZLattice_intLattice (by simp)
  have hpois := gaussianMass_eq_tsum_dual Z (1 / r) (one_div_pos.mpr hr) (-ξ)
  rw [finrank_euclideanSpace_fin, covolume_intLattice_one, Complex.ofReal_one, div_one,
    one_div_one_div] at hpois
  have hneg : gaussianMass Z (1 / r) (-ξ) = gaussianMass Z (1 / r) ξ := by
    rw [gaussianMass_intLattice_one_eq_tsum, gaussianMass_intLattice_one_eq_tsum,
      ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    have hz : toVecℤ (-z) - -ξ = -(toVecℤ z - ξ) := PiLp.ext fun i => by
      simp only [PiLp.sub_apply, PiLp.neg_apply, Pi.neg_apply, Int.cast_neg]
      ring
    rw [Equiv.neg_apply, hz, gaussianWeight_neg]
  let eD : (Fin n → ℤ) ≃ dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) Z :=
    (intVecEquiv (1 : Matrix (Fin n) (Fin n) ℤ) (by simp)).trans
      (LinearEquiv.ofEq _ _ (dualSubmodule_intLattice_one n).symm).toEquiv
  have hsum : (∑' w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) Z,
      (gaussianWeight r (w : EuclideanSpace ℝ (Fin n)) : ℂ) *
        (Real.fourierChar (-⟪-ξ, (w : EuclideanSpace ℝ (Fin n))⟫) : ℂ)) =
      ∑' z : Fin n → ℤ,
        (gaussianWeight r (toVecℤ z) : ℂ) * (Real.fourierChar ⟪toVecℤ z, ξ⟫ : ℂ) := by
    rw [← eD.tsum_eq]
    refine tsum_congr fun z => ?_
    have hcoe : ((eD z : _) : EuclideanSpace ℝ (Fin n)) = toVecℤ z := by simp [eD, intVecEquiv]
    rw [hcoe, inner_neg_left, neg_neg, real_inner_comm]
  rw [hneg, hsum] at hpois
  rw [hpois, ← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, one_div, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr.ne')), one_mul]

private theorem tsum_ofReal_gaussianWeight_mul_sub_le {r : ℝ} (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑' z : Fin n → ℤ,
      ENNReal.ofReal (gaussianWeight r (toVecℤ z)) *
        ENNReal.ofReal (gaussianWeight r (toVecℤ z - v))) ≤
      ENNReal.ofReal (gaussianWeight (√2 * r) v) *
        ENNReal.ofReal (gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (r / √2) 0) := by
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have ht2 : (√2 * r) ^ 2 = r ^ 2 + r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hpt (z : Fin n → ℤ) :
      ENNReal.ofReal (gaussianWeight r (toVecℤ z)) *
          ENNReal.ofReal (gaussianWeight r (toVecℤ z - v)) =
        ENNReal.ofReal (gaussianWeight (√2 * r) v) *
          ENNReal.ofReal (gaussianWeight (r / √2) (toVecℤ z - (1 / 2 : ℝ) • v)) := by
    have hcs := Cslib.ForMathlib.ZLattice.gaussianWeight_mul_complete_square
      r r (√2 * r) hr hr (mul_pos h2 hr) ht2 v (toVecℤ z)
    rw [show v - toVecℤ z = -(toVecℤ z - v) by abel, gaussianWeight_neg,
      show r * r / (√2 * r) = r / √2 by field_simp [hr.ne', h2.ne'],
      show (r / (√2 * r)) ^ 2 = 1 / 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
        field_simp [hr.ne']] at hcs
    rw [← ENNReal.ofReal_mul (gaussianWeight_pos _ _).le, hcs,
      ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
  have hmass : (∑' z : Fin n → ℤ,
      ENNReal.ofReal (gaussianWeight (r / √2) (toVecℤ z - (1 / 2 : ℝ) • v))) =
      ENNReal.ofReal (gaussianMass Z (r / √2) ((1 / 2 : ℝ) • v)) := by
    simpa only [Matrix.one_mulVec] using
      (ofReal_gaussianMass_intLattice (B := (1 : Matrix (Fin n) (Fin n) ℤ)) (by simp)
        (div_pos hr h2) ((1 / 2 : ℝ) • v)).symm
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, hmass]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (gaussianMass_le_gaussianMass_zero Z (r / √2) (div_pos hr h2) _))

private theorem gaussianMass_intLattice_one_sub_one_le_two_mul_exp {r : ℝ} (hr : 0 < r)
    (ht : (2 : ℝ) ^ n * Real.exp (-3 * π / (4 * r ^ 2)) ≤ 1 / 2) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) r 0 - 1 ≤
      2 * (2 : ℝ) ^ n * Real.exp (-3 * π / (4 * r ^ 2)) := by
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have : IsZLattice ℝ Z := isZLattice_intLattice (by simp)
  have hgap : ∀ w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) Z,
      w ≠ 0 → (1 : ℝ) ≤ ‖(w : EuclideanSpace ℝ (Fin n))‖ := fun w hw => by
    have hmem : (w : EuclideanSpace ℝ (Fin n)) ∈ Z :=
      (SetLike.ext_iff.mp (dualSubmodule_intLattice_one n) _).mp w.property
    obtain ⟨v, hv⟩ := (mem_intLattice_iff 1 _).mp hmem
    rw [Matrix.one_mulVec] at hv
    have hv0 : v ≠ 0 := fun h0 => hw <| Subtype.ext <|
      hv.trans (h0 ▸ (PiLp.ext fun _ => Int.cast_zero))
    exact hv ▸ one_le_norm_toVecℤ_of_ne_zero hv0
  have h := gaussianMass_dual_sub_one_le_two_mul_exp Z hr one_pos hgap (by simpa using ht)
  rw [dualSubmodule_intLattice_one, finrank_euclideanSpace_fin] at h
  simpa using h

private theorem gaussianMass_intLattice_one_poisson {r : ℝ} (hr : 0 < r) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) r 0 =
      r ^ n * gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / r) 0 := by
  have : IsZLattice ℝ (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) := isZLattice_intLattice (by simp)
  rw [gaussianMass_zero_poisson_eq _ r hr, finrank_euclideanSpace_fin, covolume_intLattice_one,
    div_one, dualSubmodule_intLattice_one]

end LatticeGaussian

/-! ### 2. Gaussian-windowed lattice-coset superposition and exact `qftNDCodes` action -/

section WindowedState

variable {n : ℕ}

/-- Modular affine lattice shift `(u, z) ↦ (M • B *ᵥ u + z) mod Q` into `(ZMod Q)ⁿ`. -/
@[expose] def affineLatticeShift (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ)
    (u z : Fin n → ℤ) : Fin n → ZMod Q :=
  fun i => (((M : ℤ) * (B *ᵥ u) i + z i : ℤ) : ZMod Q)

/-- Exact collision characterization for `affineLatticeShift` over any modulus `Q`. -/
theorem affineLatticeShift_eq_iff (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ)
    (u z u' z' : Fin n → ℤ) :
    affineLatticeShift B M Q u z = affineLatticeShift B M Q u' z' ↔
      ∃ m : Fin n → ℤ, z' = z + (M : ℤ) • (B *ᵥ (u - u')) + (Q : ℤ) • m := by
  constructor
  · intro h
    have hdvd (i : Fin n) : (Q : ℤ) ∣ z' i - (z i + (M : ℤ) * (B *ᵥ (u - u')) i) := by
      have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp (congrFun h i)
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      convert hi using 1
      ring
    choose m hm using hdvd
    refine ⟨m, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hm i]
  · rintro ⟨m, rfl⟩
    funext i
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mpr ⟨m i, ?_⟩
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Centered dual frequency vector `(M / Q) • y.valMinAbs` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def qftFreqVec (M Q : ℕ) (y : Fin n → ZMod Q) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (M : ℝ) * ((y i).valMinAbs : ℝ) / (Q : ℝ)

/-- Unnormalized Gaussian-windowed lattice-coset amplitude at `x : Fin n → ZMod Q`: the sum of
`ρ_T(u) * ρ_{M s}(z)` over all `(u, z) ∈ ℤⁿ × ℤⁿ` with `affineLatticeShift B M Q u z = x`. -/
@[expose] noncomputable def windowedLatticeGaussianAmp
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s : ℝ) (x : Fin n → ZMod Q) : ℝ :=
  ∑' p : (Fin n → ℤ) × (Fin n → ℤ),
    if affineLatticeShift B M Q p.1 p.2 = x then
      gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
    else 0

/-- Unnormalized Gaussian-windowed lattice-coset superposition on `n * k` qubits (modulus
`Q = 2 ^ k`), indexed by `Cslib.Quantum.bitsEquivZModVec k n`. -/
@[expose] noncomputable def windowedLatticeGaussianVec
    (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ) (T s : ℝ) : Qubits (n * k) :=
  WithLp.toLp 2 fun x =>
    (windowedLatticeGaussianAmp B M (2 ^ k) T s (bitsEquivZModVec k n x) : ℂ)

private theorem summable_pairWeight_ite {M : ℕ} (hM : 0 < M) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (P : (Fin n → ℤ) × (Fin n → ℤ) → Prop) [DecidablePred P] :
    Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      if P p then gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
      else 0) :=
  Summable.of_nonneg_of_le
    (fun _ => by split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le
      (gaussianWeight_pos _ _).le])
    (fun _ => by split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le
      (gaussianWeight_pos _ _).le])
    ((summable_gaussianWeight_intVec hT).mul_of_nonneg
      (summable_gaussianWeight_intVec (mul_pos (Nat.cast_pos.mpr hM) hs))
      (fun _ => (gaussianWeight_pos _ _).le) (fun _ => (gaussianWeight_pos _ _).le))

private theorem ofReal_windowedLatticeGaussianAmp (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (Q : ℕ)
    (hM : 0 < M) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x : Fin n → ZMod Q) :
    ENNReal.ofReal (windowedLatticeGaussianAmp B M Q T s x) =
      ∑' p : (Fin n → ℤ) × (Fin n → ℤ),
        if affineLatticeShift B M Q p.1 p.2 = x then
          ENNReal.ofReal (gaussianWeight T (toVecℤ p.1)) *
            ENNReal.ofReal (gaussianWeight ((M : ℝ) * s) (toVecℤ p.2))
        else 0 := by
  rw [windowedLatticeGaussianAmp, ENNReal.ofReal_tsum_of_nonneg
    (fun _ => by split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le
      (gaussianWeight_pos _ _).le])
    (summable_pairWeight_ite hM hT hs _)]
  refine tsum_congr fun _ => ?_
  split_ifs <;> simp [ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]

/-- Every amplitude of `windowedLatticeGaussianAmp` is nonnegative. -/
theorem windowedLatticeGaussianAmp_nonneg (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ)
    (T s : ℝ) (x : Fin n → ZMod Q) : 0 ≤ windowedLatticeGaussianAmp B M Q T s x :=
  tsum_nonneg fun _ => by
    split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le]

/-- Every finite partial sum of the fiber over `x` is bounded above by
`windowedLatticeGaussianAmp B M Q T s x`. -/
theorem sum_le_windowedLatticeGaussianAmp (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (Q : ℕ)
    (hM : 0 < M) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (S : Finset ((Fin n → ℤ) × (Fin n → ℤ))) (x : Fin n → ZMod Q) :
    (∑ p ∈ S, if affineLatticeShift B M Q p.1 p.2 = x then
      gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) else 0) ≤
      windowedLatticeGaussianAmp B M Q T s x :=
  (summable_pairWeight_ite hM hT hs _).sum_le_tsum S fun _ _ => by
    split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le]

/-- At `x = 0`, `windowedLatticeGaussianAmp` is at least `1` (from `(u, z) = (0, 0)`). -/
theorem one_le_windowedLatticeGaussianAmp_zero (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (Q : ℕ)
    (hM : 0 < M) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    1 ≤ windowedLatticeGaussianAmp B M Q T s 0 := by
  have h0 : affineLatticeShift B M Q 0 0 = 0 := funext fun _ => by simp [affineLatticeShift]
  simpa only [Finset.sum_singleton, h0, ↓reduceIte, gaussianWeight_toVecℤ_zero, mul_one] using
    sum_le_windowedLatticeGaussianAmp B Q hM hT hs {(0, 0)} 0

/-- `windowedLatticeGaussianVec` is nonzero for positive `M`, `T`, and `s`. -/
theorem windowedLatticeGaussianVec_ne_zero (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (k : ℕ)
    (hM : 0 < M) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    windowedLatticeGaussianVec B M k T s ≠ 0 := fun h0 => by
  have hx := congrArg (fun v : Qubits (n * k) =>
    (v.ofLp ((bitsEquivZModVec k n).symm 0)).re) h0
  simp only [windowedLatticeGaussianVec, Equiv.apply_symm_apply, Complex.ofReal_re,
    WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_re] at hx
  linarith [one_le_windowedLatticeGaussianAmp_zero B (2 ^ k) hM hT hs]

private theorem stdAddChar_dot_affineLatticeShift (B : Matrix (Fin n) (Fin n) ℤ)
    (M Q : ℕ) [NeZero Q] (y : Fin n → ZMod Q) (u z : Fin n → ℤ) :
    ZMod.stdAddChar (∑ i : Fin n, y i * affineLatticeShift B M Q u z i) =
      (Real.fourierChar ⟪toVecℤ u, WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M Q y).ofLp)⟫ : ℂ) *
        (Real.fourierChar ⟪toVecℤ z, qftFreqVec 1 Q y⟫ : ℂ) := by
  have hcast : (∑ i : Fin n, y i * affineLatticeShift B M Q u z i) =
      ((∑ i : Fin n, (y i).valMinAbs * ((M : ℤ) * (B *ᵥ u) i + z i) : ℤ) : ZMod Q) := by
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by simp [affineLatticeShift]
  rw [hcast, ZMod.stdAddChar_coe, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1
  have hu : ⟪toVecℤ u, WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M Q y).ofLp)⟫ =
      (∑ i : Fin n, ((y i).valMinAbs : ℝ) * ((M : ℝ) * ((B *ᵥ u) i : ℝ))) / (Q : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, matR, Matrix.map_apply, qftFreqVec, toVecℤ, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hz : ⟪toVecℤ z, qftFreqVec 1 Q y⟫ =
      (∑ i : Fin n, ((y i).valMinAbs : ℝ) * (z i : ℝ)) / (Q : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, qftFreqVec, toVecℤ,
      Nat.cast_one, one_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hu, hz]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem summable_norm_gaussian_fourierChar {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun z : Fin n → ℤ =>
      ‖(gaussianWeight r (toVecℤ z) : ℂ) * (Real.fourierChar ⟪toVecℤ z, ξ⟫ : ℂ)‖) := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianWeight_pos _ _).le,
    Circle.norm_coe, mul_one] using summable_gaussianWeight_intVec (n := n) hr

/-- Exact discrete Fourier transform of `windowedLatticeGaussianAmp` over `(ZMod Q)ⁿ` for any
positive modulus `Q` (with no invertibility assumption on `B`), factoring as a positive real
product of two shifted `ℤⁿ` Gaussian masses via Poisson summation. -/
theorem sum_windowedLatticeGaussianAmp_mul_stdAddChar
    (B : Matrix (Fin n) (Fin n) ℤ) {M Q : ℕ} [NeZero Q] (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (y : Fin n → ZMod Q) :
    (∑ x : Fin n → ZMod Q,
      (windowedLatticeGaussianAmp B M Q T s x : ℂ) *
        ZMod.stdAddChar (∑ i : Fin n, y i * x i)) =
    ((T ^ n * ((M : ℝ) * s) ^ n *
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / T)
        (WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M Q y).ofLp)) *
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / ((M : ℝ) * s))
        (qftFreqVec 1 Q y) : ℝ) : ℂ) := by
  have hMs : 0 < (M : ℝ) * s := mul_pos (Nat.cast_pos.mpr hM) hs
  let ξu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M Q y).ofLp)
  let ξz : EuclideanSpace ℝ (Fin n) := qftFreqVec 1 Q y
  let fu (u : Fin n → ℤ) : ℂ :=
    (gaussianWeight T (toVecℤ u) : ℂ) * (Real.fourierChar ⟪toVecℤ u, ξu⟫ : ℂ)
  let fz (z : Fin n → ℤ) : ℂ :=
    (gaussianWeight ((M : ℝ) * s) (toVecℤ z) : ℂ) * (Real.fourierChar ⟪toVecℤ z, ξz⟫ : ℂ)
  have hts (x : Fin n → ZMod Q) :=
    (Complex.summable_ofReal.mpr (summable_pairWeight_ite hM hT hs
      (fun p => affineLatticeShift B M Q p.1 p.2 = x))).mul_right
      (ZMod.stdAddChar (∑ i : Fin n, y i * x i))
  calc _ = ∑ x : Fin n → ZMod Q, ∑' p : (Fin n → ℤ) × (Fin n → ℤ),
          ((if affineLatticeShift B M Q p.1 p.2 = x then
            gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
          else 0 : ℝ) : ℂ) * ZMod.stdAddChar (∑ i : Fin n, y i * x i) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [windowedLatticeGaussianAmp, Complex.ofReal_tsum, ← tsum_mul_right]
    _ = ∑' p : (Fin n → ℤ) × (Fin n → ℤ), fu p.1 * fz p.2 := by
        rw [← Summable.tsum_finsetSum fun x _ => hts x]
        refine tsum_congr fun ⟨u, z⟩ => ?_
        simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          stdAddChar_dot_affineLatticeShift B M Q y u z, Complex.ofReal_mul, fu, fz, ξu, ξz]
        ring
    _ = (∑' u, fu u) * (∑' z, fz z) :=
        (tsum_mul_tsum_of_summable_norm (summable_norm_gaussian_fourierChar hT ξu)
          (summable_norm_gaussian_fourierChar hMs ξz)).symm
    _ = _ := by
        rw [tsum_gaussianWeight_mul_fourierChar_intVec hT ξu,
          tsum_gaussianWeight_mul_fourierChar_intVec hMs ξz]
        push_cast
        ring

/-- Exact output amplitude of `qftNDCodes k n` applied to `windowedLatticeGaussianVec B M k T s`. -/
theorem eval_qftNDCodes_windowedLatticeGaussianVec
    (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (k : ℕ) (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (y : Fin (n * k) → Bool) :
    ((Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)).eval
      (windowedLatticeGaussianVec B M k T s)).ofLp y =
    (((T ^ n * ((M : ℝ) * s) ^ n / (2 : ℝ) ^ ((n * k : ℝ) / 2)) *
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / T)
        (WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M (2 ^ k) (bitsEquivZModVec k n y)).ofLp)) *
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / ((M : ℝ) * s))
        (qftFreqVec 1 (2 ^ k) (bitsEquivZModVec k n y)) : ℝ) : ℂ) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  have hchar (u v : Fin n → ZMod (2 ^ k)) :
      Complex.exp (2 * π * Complex.I *
        (∑ i : Fin n, ((u i).val : ℂ) * ((v i).val : ℂ)) / (2 : ℂ) ^ k) =
        ZMod.stdAddChar (∑ i : Fin n, u i * v i) := by
    have hcast : (∑ i : Fin n, u i * v i) =
        ((∑ i : Fin n, ((u i).val : ℤ) * ((v i).val : ℤ) : ℤ) : ZMod (2 ^ k)) := by
      push_cast
      exact Finset.sum_congr rfl fun _ _ => by simp
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp_rw [qftNDCodes_matrix_eq_exp, hchar, windowedLatticeGaussianVec, div_mul_eq_mul_div,
    ← Finset.sum_div, mul_comm (ZMod.stdAddChar _)]
  rw [Fintype.sum_equiv (bitsEquivZModVec k n) _
      (fun v => (windowedLatticeGaussianAmp B M (2 ^ k) T s v : ℂ) *
        ZMod.stdAddChar (∑ i : Fin n, bitsEquivZModVec k n y i * v i)) (fun _ => rfl),
    sum_windowedLatticeGaussianAmp_mul_stdAddChar B hM hT hs (bitsEquivZModVec k n y)]
  push_cast
  ring

end WindowedState

/-! ### 3. Two-sided `ℓ²`-norm bounds on `windowedLatticeGaussianVec` -/

section NormBounds

variable {n : ℕ}

/-- Wrap-around error term in the squared `ℓ²`-norm upper bound of `windowedLatticeGaussianAmp`,
controlling collisions `M B (u - u') + (z - z') = -Q m` with `m ≠ 0`. -/
@[expose] noncomputable def qftWrapError
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s : ℝ) : ℝ :=
  √2 ^ n * (gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ))
    (4 * max s (T * ‖matR B‖) * (M : ℝ) / (Q : ℝ)) 0 - 1)

/-- `qftWrapError` is nonnegative for positive `M`, `Q`, and `s`. -/
theorem qftWrapError_nonneg (B : Matrix (Fin n) (Fin n) ℤ) {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (T : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ qftWrapError B M Q T s := by
  have hmx : 0 < max s (T * ‖matR B‖) := lt_of_lt_of_le hs (le_max_left _ _)
  exact mul_nonneg (by positivity) (gaussianMass_zero_sub_one_nonneg _ _ (by positivity))

/-- Closed-form exponential upper bound on `qftWrapError` whenever the target bound is at most `1`.
-/
theorem qftWrapError_le_exp (B : Matrix (Fin n) (Fin n) ℤ) {M Q : ℕ}
    (hM : 0 < M) (hQ : 0 < Q) (T : ℝ) {s : ℝ} (hs : 0 < s)
    (ht : 2 * (2 * √2) ^ n *
      Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * max s (T * ‖matR B‖) ^ 2 * (M : ℝ) ^ 2)) ≤ 1) :
    qftWrapError B M Q T s ≤ 2 * (2 * √2) ^ n *
      Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * max s (T * ‖matR B‖) ^ 2 * (M : ℝ) ^ 2)) := by
  set mx := max s (T * ‖matR B‖)
  have hmx : 0 < mx := lt_of_lt_of_le hs (le_max_left _ _)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hexp : -3 * π / (4 * (4 * mx * (M : ℝ) / (Q : ℝ)) ^ 2) =
      -3 * π * (Q : ℝ) ^ 2 / (64 * mx ^ 2 * (M : ℝ) ^ 2) := by
    field_simp [hmx.ne', hMR.ne', hQR.ne']
    ring
  have hsq1 : (1 : ℝ) ≤ √2 ^ n :=
    one_le_pow₀ (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
  have hpow : (2 * √2) ^ n = √2 ^ n * (2 : ℝ) ^ n := by rw [mul_comm 2, mul_pow]
  have hhalf : (2 : ℝ) ^ n * Real.exp (-3 * π / (4 * (4 * mx * (M : ℝ) / (Q : ℝ)) ^ 2)) ≤
      1 / 2 := by
    rw [hexp]
    rw [hpow] at ht
    nlinarith [show 0 ≤ (2 : ℝ) ^ n *
      Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * mx ^ 2 * (M : ℝ) ^ 2)) by positivity]
  have h := gaussianMass_intLattice_one_sub_one_le_two_mul_exp (n := n) (by positivity) hhalf
  rw [hexp] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √2 ^ n)).trans_eq <| by
    rw [hpow]
    ring

/-- Diagonal lower bound on the squared `ℓ²` norm of `windowedLatticeGaussianAmp`. -/
theorem le_sum_sq_windowedLatticeGaussianAmp
    (B : Matrix (Fin n) (Fin n) ℤ) {M Q : ℕ} [NeZero Q] (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0 ≤
      ∑ x : Fin n → ZMod Q, windowedLatticeGaussianAmp B M Q T s x ^ 2 := by
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hMs : 0 < (M : ℝ) * s := mul_pos (Nat.cast_pos.mpr hM) hs
  let w (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ≥0∞ :=
    ENNReal.ofReal (gaussianWeight T (toVecℤ p.1)) *
      ENNReal.ofReal (gaussianWeight ((M : ℝ) * s) (toVecℤ p.2))
  let f (p : (Fin n → ℤ) × (Fin n → ℤ)) := affineLatticeShift B M Q p.1 p.2
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_mul (gaussianMass_pos _ _ (div_pos hT h2) 0).le,
    ofReal_gaussianMass_intLattice (by simp) (div_pos hT h2) 0,
    ofReal_gaussianMass_intLattice (by simp) (div_pos hMs h2) 0,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hlhs : (∑' u : Fin n → ℤ, ENNReal.ofReal (gaussianWeight (T / √2)
        (toVecℤ ((1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ u) - 0))) *
      (∑' z : Fin n → ℤ, ENNReal.ofReal (gaussianWeight ((M : ℝ) * s / √2)
        (toVecℤ ((1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ z) - 0))) =
      ∑' p, w p ^ 2 := by
    rw [← ENNReal.tsum_mul_right, tsum_prod' (f := fun p => w p ^ 2)]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [w, Matrix.one_mulVec, sub_zero, ← gaussianWeight_sq,
      ENNReal.ofReal_pow (gaussianWeight_pos _ _).le, mul_pow]
  rw [hlhs]
  calc (∑' p, w p ^ 2)
      = ∑' p, ∑ x : Fin n → ZMod Q, (if f p = x then w p else 0) ^ 2 :=
        tsum_congr fun p => by simp [apply_ite (· ^ 2)]
    _ = ∑ x : Fin n → ZMod Q, ∑' p, (if f p = x then w p else 0) ^ 2 :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ x : Fin n → ZMod Q, ENNReal.ofReal (windowedLatticeGaussianAmp B M Q T s x ^ 2) :=
        Finset.sum_le_sum fun x _ => by
          rw [ENNReal.ofReal_pow (windowedLatticeGaussianAmp_nonneg B M Q T s x),
            ofReal_windowedLatticeGaussianAmp B Q hM hT hs x, sq (∑' p, _),
            ← ENNReal.tsum_mul_right]
          exact tsum_le_tsum fun p => by
            rw [sq]
            exact mul_le_mul' le_rfl (le_tsum (fun q => if f q = x then w q else 0) p)

/-- Pointwise wrap-around decoupling inequality (with no `Tⁿ` or `|det B|` factor): for every
period `P > 0`, widths `T, s > 0`, and integer vectors `du, m`, either `‖B du + P m‖ ≥ (P / 2) ‖m‖`
or `‖B du‖ > (P / 2) ‖m‖`, transferring decay in `m` to width `4 * max s (T * ‖matR B‖) / P` while
retaining a `2 * s`-width Gaussian factor in `B du + P m`. -/
theorem gaussianWeight_mul_wrap_le (B : Matrix (Fin n) (Fin n) ℤ) {P T s : ℝ}
    (hP : 0 < P) (hT : 0 < T) (hs : 0 < s) (du m : Fin n → ℤ) :
    gaussianWeight (√2 * T) (toVecℤ du) *
        gaussianWeight (√2 * s) (toVecℤ (B *ᵥ du) + P • toVecℤ m) ≤
      gaussianWeight (4 * max s (T * ‖matR B‖) / P) (toVecℤ m) *
        gaussianWeight (2 * s) (toVecℤ (B *ᵥ du) + P • toVecℤ m) := by
  set τ := 4 * max s (T * ‖matR B‖) / P
  set v := toVecℤ (B *ᵥ du) + P • toVecℤ m
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have h2le : √2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  have hmx_s : s ≤ max s (T * ‖matR B‖) := le_max_left _ _
  have hmx_B : T * ‖matR B‖ ≤ max s (T * ‖matR B‖) := le_max_right _ _
  have hτ : 0 < τ := div_pos (by linarith) hP
  have hPτ : P * τ = 4 * max s (T * ‖matR B‖) := mul_div_cancel₀ _ hP.ne'
  have hcmp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : EuclideanSpace ℝ (Fin n)}
      (h : ‖y‖ * a ≤ ‖x‖ * b) : gaussianWeight a x ≤ gaussianWeight b y := by
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_mul, neg_div, neg_le_neg_iff]
    rw [div_le_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos ha)]
    nlinarith [Real.pi_pos, pow_le_pow_left₀ (by positivity) h 2]
  by_cases hv : (P / 2) * ‖toVecℤ m‖ ≤ ‖v‖
  · have hsplit : gaussianWeight (√2 * s) v = gaussianWeight (2 * s) v * gaussianWeight (2 * s) v :=
      by rw [← sq, gaussianWeight_sq, show 2 * s / √2 = √2 * s by
        rw [div_eq_iff h2.ne']
        nlinarith [Real.sq_sqrt zero_le_two]]
    have hle1 : gaussianWeight (2 * s) v ≤ gaussianWeight τ (toVecℤ m) :=
      hcmp (by positivity) hτ <| le_of_mul_le_mul_left
        (by nlinarith [norm_nonneg v, norm_nonneg (toVecℤ m)] :
          P * (‖toVecℤ m‖ * (2 * s)) ≤ P * (‖v‖ * τ)) hP
    rw [hsplit]
    exact (mul_le_of_le_one_left (mul_nonneg (gaussianWeight_pos _ _).le
      (gaussianWeight_pos _ _).le) (gaussianWeight_le_one _ _)).trans
      (mul_le_mul_of_nonneg_right hle1 (gaussianWeight_pos _ _).le)
  · push Not at hv
    have htri := norm_sub_le v (toVecℤ (B *ᵥ du))
    rw [show v - toVecℤ (B *ᵥ du) = P • toVecℤ m by simp [v], norm_smul,
      Real.norm_of_nonneg hP.le] at htri
    have hBnorm : ‖toVecℤ (B *ᵥ du)‖ ≤ ‖matR B‖ * ‖toVecℤ du‖ := by
      rw [show toVecℤ (B *ᵥ du) = WithLp.toLp 2 (matR B *ᵥ fun j => (du j : ℝ)) from
        PiLp.ext fun i => congrFun (ofLp_toVecℤ_mulVec B du) i]
      exact Matrix.l2_opNorm_mulVec (matR B) (fun j => (du j : ℝ))
    have hBdu : P * ‖toVecℤ m‖ ≤ 2 * (‖matR B‖ * ‖toVecℤ du‖) := by linarith
    have hle1 : gaussianWeight (√2 * T) (toVecℤ du) ≤ gaussianWeight τ (toVecℤ m) := by
      refine hcmp (by positivity) hτ (le_of_mul_le_mul_left ?_ hP)
      have h1 := mul_le_mul_of_nonneg_right hBdu (by positivity : 0 ≤ √2 * T)
      have h2' : 2 * √2 * (T * ‖matR B‖) ≤ P * τ := by
        nlinarith [show 0 ≤ T * ‖matR B‖ by positivity]
      have h3 := mul_le_mul_of_nonneg_right h2' (norm_nonneg (toVecℤ du))
      linarith [show P * (‖toVecℤ m‖ * (√2 * T)) = P * ‖toVecℤ m‖ * (√2 * T) by ring,
        show 2 * (‖matR B‖ * ‖toVecℤ du‖) * (√2 * T) =
          2 * √2 * (T * ‖matR B‖) * ‖toVecℤ du‖ by ring,
        show P * τ * ‖toVecℤ du‖ = P * (‖toVecℤ du‖ * τ) by ring]
    exact mul_le_mul hle1 (gaussianWeight_le_of_le (by positivity) (by nlinarith) v)
      (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le

/-- Exact `ℝ≥0∞` collision-sum expansion for product-weighted fibers of `affineLatticeShift` over a
positive modulus `Q`, indexed by wrap-around quotient `m` and coordinate difference `du`. -/
theorem sum_sq_affineLatticeShift_eq (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) [NeZero Q]
    (wu wz : (Fin n → ℤ) → ℝ≥0∞) :
    (∑ x : Fin n → ZMod Q,
      (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
        if affineLatticeShift B M Q p.1 p.2 = x then wu p.1 * wz p.2 else 0) ^ 2) =
      ∑' m : Fin n → ℤ, ∑' du : Fin n → ℤ,
        (∑' u, wu u * wu (u - du)) *
          (∑' z, wz z * wz (z + (M : ℤ) • (B *ᵥ du) + (Q : ℤ) • m)) := by
  let f (p : (Fin n → ℤ) × (Fin n → ℤ)) := affineLatticeShift B M Q p.1 p.2
  have h1 : (∑ x : Fin n → ZMod Q, (∑' p, if f p = x then wu p.1 * wz p.2 else 0) ^ 2) =
      ∑' p : (Fin n → ℤ) × (Fin n → ℤ), ∑' q : (Fin n → ℤ) × (Fin n → ℤ),
        if f p = f q then wu p.1 * wz p.2 * (wu q.1 * wz q.2) else 0 := by
    calc _ = ∑ x, ∑' p, ∑' q, (if f p = x then wu p.1 * wz p.2 else 0) *
            (if f q = x then wu q.1 * wz q.2 else 0) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [sq, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun _ => ENNReal.tsum_mul_left.symm
      _ = ∑' p, ∑' q, ∑ x, (if f p = x then wu p.1 * wz p.2 else 0) *
            (if f q = x then wu q.1 * wz q.2 else 0) := by
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          exact tsum_congr fun _ =>
            (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
      _ = _ := tsum_congr fun p => tsum_congr fun q => by
          simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
  let F (p r : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ≥0∞ :=
    (wu p.1 * wu (p.1 - r.2)) * (wz p.2 * wz (p.2 + (M : ℤ) • (B *ᵥ r.2) + (Q : ℤ) • r.1))
  have hQ0 : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne Q)
  have h2 (p : (Fin n → ℤ) × (Fin n → ℤ)) :
      (∑' q, if f p = f q then wu p.1 * wz p.2 * (wu q.1 * wz q.2) else 0) = ∑' r, F p r := by
    rw [tsum_prod' (f := fun q => if f p = f q then wu p.1 * wz p.2 * (wu q.1 * wz q.2) else 0),
      tsum_prod' (f := F p), tsum_comm (f := fun m du => F p (m, du)),
      ← (Equiv.subLeft p.1).tsum_eq]
    refine tsum_congr fun du => ?_
    let ψ (m : Fin n → ℤ) : Fin n → ℤ := p.2 + (M : ℤ) • (B *ᵥ du) + (Q : ℤ) • m
    have hψ : Function.Injective ψ := fun _ _ h => funext fun i =>
      mul_left_cancel₀ hQ0 (add_left_cancel (congrFun h i))
    rw [Equiv.subLeft_apply, ← hψ.tsum_eq]
    · refine tsum_congr fun m => ?_
      have hhit : f p = f (p.1 - du, ψ m) :=
        (affineLatticeShift_eq_iff B M Q p.1 p.2 (p.1 - du) (ψ m)).mpr ⟨m, by simp [ψ]⟩
      rw [ite_eq_left hhit]
      dsimp only [F, ψ]
      ring
    · intro z' hne
      have heq : f p = f (p.1 - du, z') := by_contra fun h => hne (ite_eq_right h)
      obtain ⟨m, hm⟩ := (affineLatticeShift_eq_iff B M Q p.1 p.2 (p.1 - du) z').mp heq
      exact ⟨m, by simpa [ψ] using hm.symm⟩
  rw [h1]
  simp_rw [h2]
  rw [tsum_comm, tsum_prod' (f := fun r => ∑' p, F p r)]
  refine tsum_congr fun m => tsum_congr fun du => ?_
  rw [tsum_prod' (f := fun p => F p (m, du))]
  dsimp only [F]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem tsum_ofReal_wrap_collision_le {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    (∑' m : Fin n → ℤ, ∑' du : Fin n → ℤ,
      ENNReal.ofReal (gaussianWeight (√2 * T) (toVecℤ du)) *
        ENNReal.ofReal (gaussianWeight (√2 * s)
          (toVecℤ (B *ᵥ du) + ((Q : ℝ) / M) • toVecℤ m))) ≤
      ENNReal.ofReal (gaussianMass (intLattice B) (√2 * s) 0 * (1 + qftWrapError B M Q T s)) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  set P : ℝ := (Q : ℝ) / (M : ℝ)
  have hP : 0 < P := div_pos (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hM)
  set τ : ℝ := 4 * max s (T * ‖matR B‖) / P
  have hτ : 0 < τ := div_pos (by linarith [le_max_left s (T * ‖matR B‖)]) hP
  have h2s : 0 < √2 * s := mul_pos (Real.sqrt_pos.mpr two_pos) hs
  have hLpos : 0 < gaussianMass (intLattice B) (√2 * s) 0 := gaussianMass_pos _ _ h2s 0
  have hL2 := gaussianMass_zero_div_le (intLattice B) (√2 * s) h2s (2 * s)
    (mul_le_mul_of_nonneg_right (by nlinarith only [Real.sq_sqrt zero_le_two]) hs.le)
  rw [finrank_euclideanSpace_fin, show 2 * s / (√2 * s) = √2 by
    rw [div_eq_iff h2s.ne', ← mul_assoc, Real.mul_self_sqrt zero_le_two],
    div_le_iff₀ hLpos] at hL2
  let g (m : Fin n → ℤ) : ℝ≥0∞ := ∑' du : Fin n → ℤ,
    ENNReal.ofReal (gaussianWeight (√2 * T) (toVecℤ du)) *
      ENNReal.ofReal (gaussianWeight (√2 * s) (toVecℤ (B *ᵥ du) + P • toVecℤ m))
  have hg0 : g 0 ≤ ENNReal.ofReal (gaussianMass (intLattice B) (√2 * s) 0) := by
    rw [ofReal_gaussianMass_intLattice hB h2s 0]
    refine tsum_le_tsum fun du => ?_
    rw [show toVecℤ (0 : Fin n → ℤ) = 0 from PiLp.ext fun _ => Int.cast_zero,
      smul_zero, add_zero, sub_zero]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (gaussianWeight_le_one _ _))
  set C := √2 ^ n * gaussianMass (intLattice B) (√2 * s) 0
  have hgm (m : Fin n → ℤ) :
      g m ≤ ENNReal.ofReal (gaussianWeight τ (toVecℤ m)) * ENNReal.ofReal C := by
    have hstep : g m ≤ ∑' du : Fin n → ℤ, ENNReal.ofReal (gaussianWeight τ (toVecℤ m)) *
        ENNReal.ofReal (gaussianWeight (2 * s) (toVecℤ (B *ᵥ du) + P • toVecℤ m)) :=
      tsum_le_tsum fun du => by
        rw [← ENNReal.ofReal_mul (gaussianWeight_pos _ _).le,
          ← ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
        exact ENNReal.ofReal_le_ofReal (gaussianWeight_mul_wrap_le B hP hT hs du m)
    have hsum := ofReal_gaussianMass_intLattice hB (mul_pos two_pos hs) (-(P • toVecℤ m))
    simp_rw [sub_neg_eq_add] at hsum
    rw [ENNReal.tsum_mul_left, ← hsum] at hstep
    exact hstep.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      ((gaussianMass_le_gaussianMass_zero _ (2 * s) (mul_pos two_pos hs) _).trans hL2)))
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have hmass := ofReal_gaussianMass_intLattice (B := (1 : Matrix (Fin n) (Fin n) ℤ)) (by simp) hτ 0
  simp_rw [Matrix.one_mulVec, sub_zero] at hmass
  have htot := singleton_add_tsum_ne (f := fun m : Fin n → ℤ =>
    ENNReal.ofReal (gaussianWeight τ (toVecℤ m))) (i := 0)
  rw [← hmass, gaussianWeight_toVecℤ_zero, ENNReal.ofReal_one] at htot
  have hτ0 := gaussianMass_zero_sub_one_nonneg Z τ hτ
  have hC0 : 0 ≤ C := mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) n) hLpos.le
  have hreq : gaussianMass (intLattice B) (√2 * s) 0 * (1 + qftWrapError B M Q T s) =
      gaussianMass (intLattice B) (√2 * s) 0 + (gaussianMass Z τ 0 - 1) * C := by
    rw [qftWrapError, show 4 * max s (T * ‖matR B‖) * (M : ℝ) / (Q : ℝ) = τ from
      (div_div_eq_mul_div _ _ _).symm]
    dsimp only [Z, C]
    ring
  change ∑' m, g m ≤ _
  rw [← singleton_add_tsum_ne (f := g) (i := 0), hreq,
    ENNReal.ofReal_add hLpos.le (mul_nonneg hτ0 hC0), ENNReal.ofReal_mul hτ0,
    ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  dsimp only [Z]
  rw [← htot, ENNReal.add_sub_cancel_left ENNReal.one_ne_top, ← ENNReal.tsum_mul_right]
  exact add_le_add hg0 (tsum_le_tsum fun m => hgm m.val)

/-- Upper bound on the squared `ℓ²` norm of `windowedLatticeGaussianAmp` in terms of the primal
lattice Gaussian mass `ρ_{√2 s}(intLattice B)` and `qftWrapError`. -/
theorem sum_sq_windowedLatticeGaussianAmp_le
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M Q : ℕ} [NeZero Q] (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    (∑ x : Fin n → ZMod Q, windowedLatticeGaussianAmp B M Q T s x ^ 2) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0 *
        gaussianMass (intLattice B) (√2 * s) 0 * (1 + qftWrapError B M Q T s) := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  set Zu := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0
  set Zz := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0
  have hZu : 0 ≤ Zu := (gaussianMass_pos _ _ (div_pos hT h2) 0).le
  have hZz : 0 ≤ Zz := (gaussianMass_pos _ _ (div_pos (mul_pos hMR hs) h2) 0).le
  have hZL := (gaussianMass_pos (intLattice B) (√2 * s) (mul_pos h2 hs) 0).le
  have hw := qftWrapError_nonneg B hM (NeZero.pos Q) T hs
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (windowedLatticeGaussianAmp_nonneg B M Q T s _),
    ofReal_windowedLatticeGaussianAmp B Q hM hT hs]
  let wu (u : Fin n → ℤ) : ℝ≥0∞ := ENNReal.ofReal (gaussianWeight T (toVecℤ u))
  let wz (z : Fin n → ℤ) : ℝ≥0∞ := ENNReal.ofReal (gaussianWeight ((M : ℝ) * s) (toVecℤ z))
  refine (sum_sq_affineLatticeShift_eq B M Q wu wz).trans_le ?_
  set P : ℝ := (Q : ℝ) / (M : ℝ)
  have hpt (m du : Fin n → ℤ) :
      (∑' u, wu u * wu (u - du)) * (∑' z, wz z * wz (z + (M : ℤ) • (B *ᵥ du) + (Q : ℤ) • m)) ≤
        ENNReal.ofReal (Zu * Zz) * (ENNReal.ofReal (gaussianWeight (√2 * T) (toVecℤ du)) *
          ENNReal.ofReal (gaussianWeight (√2 * s) (toVecℤ (B *ᵥ du) + P • toVecℤ m))) := by
    have hu := tsum_ofReal_gaussianWeight_mul_sub_le hT (toVecℤ du)
    simp_rw [show ∀ u : Fin n → ℤ, toVecℤ u - toVecℤ du = toVecℤ (u - du) from
      fun u => PiLp.ext fun i => (Int.cast_sub (u i) (du i)).symm] at hu
    let v : EuclideanSpace ℝ (Fin n) := (M : ℝ) • (toVecℤ (B *ᵥ du) + P • toVecℤ m)
    have hv (z : Fin n → ℤ) : toVecℤ z - -v = toVecℤ (z + (M : ℤ) • (B *ᵥ du) + (Q : ℤ) • m) :=
      PiLp.ext fun i => by
        simp only [v, P, sub_neg_eq_add, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        field_simp [hMR.ne']
        ring
    have hz := tsum_ofReal_gaussianWeight_mul_sub_le (mul_pos hMR hs) (-v)
    simp_rw [hv] at hz
    rw [gaussianWeight_neg, show √2 * ((M : ℝ) * s) = (M : ℝ) * (√2 * s) by ring,
      gaussianWeight_smul_eq (√2 * s) hMR.ne'] at hz
    rw [ENNReal.ofReal_mul hZu]
    exact (mul_le_mul' hu hz).trans_eq (by ring)
  refine (tsum_le_tsum fun m => tsum_le_tsum fun du => hpt m du).trans ?_
  simp_rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_ofReal_wrap_collision_le hB hM (NeZero.pos Q) hT hs)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hZu hZz), mul_assoc (Zu * Zz)]

/-- Squared Euclidean norm of `windowedLatticeGaussianVec` as a sum over `(ZMod (2 ^ k))ⁿ`. -/
theorem norm_sq_windowedLatticeGaussianVec (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ) (T s : ℝ) :
    ‖windowedLatticeGaussianVec B M k T s‖ ^ 2 =
      ∑ x : Fin n → ZMod (2 ^ k), windowedLatticeGaussianAmp B M (2 ^ k) T s x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (bitsEquivZModVec k n) _ _ fun _ => by
    simp only [windowedLatticeGaussianVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Poisson-dual form of the squared `ℓ²`-norm upper bound on `windowedLatticeGaussianVec`,
matching the prefactor `(T * M * s² / √2)ⁿ / |det B|` of the dual-lattice QFT cell sum. -/
theorem norm_sq_windowedLatticeGaussianVec_le_dual
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ) (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    ‖windowedLatticeGaussianVec B M k T s‖ ^ 2 ≤
      ((T * (M : ℝ) * s ^ 2 / √2) ^ n / |(B.det : ℝ)|) *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / T) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / ((M : ℝ) * s)) 0 *
        (1 + qftWrapError B M (2 ^ k) T s) *
        gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
          (1 / (√2 * s)) 0 := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hMs : 0 < (M : ℝ) * s := mul_pos (Nat.cast_pos.mpr hM) hs
  rw [norm_sq_windowedLatticeGaussianVec]
  refine (sum_sq_windowedLatticeGaussianAmp_le hB hM hT hs).trans_eq ?_
  rw [gaussianMass_intLattice_one_poisson (div_pos hT h2),
    gaussianMass_intLattice_one_poisson (div_pos hMs h2),
    gaussianMass_zero_poisson_eq (intLattice B) (√2 * s) (mul_pos h2 hs),
    finrank_euclideanSpace_fin, covolume_intLattice hB, one_div_div, one_div_div]
  have hpref : (T / √2) ^ n * ((M : ℝ) * s / √2) ^ n * (√2 * s) ^ n =
      (T * (M : ℝ) * s ^ 2 / √2) ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [h2.ne']
  rw [← hpref]
  ring

end NormBounds

/-! ### 4. Dual-lattice decoding and `CloseTo` bounds for `qftNDCodes` -/

section DualSampling

variable {n : ℕ}

/-- Computable exact-rational rounding of a measured QFT outcome `y : Fin n → ZMod Q` to dual-basis
integer coordinates `c_j = round (M * (∑_i B_{i, j} * (y_i).valMinAbs) / Q)`. -/
@[expose] def qftDualDecodeCoords
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (y : Fin n → ZMod Q) : Fin n → ℤ :=
  fun j => round ((M : ℚ) * (∑ i : Fin n, (B i j : ℚ) * ((y i).valMinAbs : ℚ)) / (Q : ℚ))

/-- Classical dual-lattice decoding of a measured QFT outcome `y : Fin n → ZMod Q` into
`(intLattice B)*`, returning `(matR B)⁻¹ᵀ *ᵥ qftDualDecodeCoords B M Q y`. -/
@[expose] noncomputable def qftDualDecode
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (M Q : ℕ) (y : Fin n → ZMod Q) :
    dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
  ⟨WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (qftDualDecodeCoords B M Q y j : ℝ)),
    (mem_dual_intLattice_iff hB _).mpr ⟨qftDualDecodeCoords B M Q y, rfl⟩⟩

/-- Ambient-space coercion of `qftDualDecode`. -/
@[simp] theorem coe_qftDualDecode (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (M Q : ℕ) (y : Fin n → ZMod Q) :
    (qftDualDecode B hB M Q y : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (qftDualDecodeCoords B M Q y j : ℝ)) :=
  rfl

/-- Real-valued characterization of `qftDualDecodeCoords` via `qftFreqVec`. -/
theorem qftDualDecodeCoords_eq_round (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ)
    (y : Fin n → ZMod Q) (j : Fin n) :
    qftDualDecodeCoords B M Q y j = round (((matR B)ᵀ *ᵥ (qftFreqVec M Q y).ofLp) j) := by
  rw [qftDualDecodeCoords, ← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono, Rat.coe_castHom]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply,
    qftFreqVec, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Additive dual-mass total-variation (`CloseTo`) error bound for measuring `qftNDCodes k n` on
`NormedSpace.normalize (windowedLatticeGaussianVec B M k T s)` and decoding with `qftDualDecode`
(with `Q = 2 ^ k`, dual truncation radius `R`, and rounding-cell radius `δ`). -/
@[expose] noncomputable def qftDualSamplingError
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s R δ : ℝ) : ℝ :=
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  let η := ‖(matR B)⁻¹‖ * δ
  (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2) +
    2 * π * s ^ 2 * (2 * R * η + η ^ 2) +
    2 * ((2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2)) +
    (gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ))
      (√2 * T * (M : ℝ) / (Q : ℝ)) 0 - 1) +
    (gaussianMass Z (√2 / T) 0 - 1) +
    (gaussianMass Z (√2 / ((M : ℝ) * s)) 0 - 1) +
    qftWrapError B M Q T s

private theorem qftDualSamplingError_masses_nonneg {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    0 ≤ gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ))
        (√2 * T * (M : ℝ) / (Q : ℝ)) 0 - 1 ∧
      0 ≤ gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / T) 0 - 1 ∧
      0 ≤ gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / ((M : ℝ) * s)) 0 - 1 ∧
      0 ≤ qftWrapError B M Q T s := by
  have : IsZLattice ℝ (intLattice Bᵀ) := isZLattice_intLattice (by rwa [Matrix.det_transpose])
  have : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ)) :=
    discreteTopology_dualSubmodule (intLattice Bᵀ)
  exact ⟨gaussianMass_zero_sub_one_nonneg _ _ (by positivity),
    gaussianMass_zero_sub_one_nonneg _ _ (by positivity),
    gaussianMass_zero_sub_one_nonneg _ _ (by positivity),
    qftWrapError_nonneg B hM hQ T hs⟩

/-- `qftDualSamplingError` is nonnegative on its valid parameter domain. -/
theorem qftDualSamplingError_nonneg {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) {T s R δ : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    0 ≤ qftDualSamplingError B M Q T s R δ := by
  obtain ⟨h1, h2, h3, h4⟩ := qftDualSamplingError_masses_nonneg hB hM hQ hT hs
  unfold qftDualSamplingError
  dsimp only
  positivity

/-- Elementary closed-form exponential upper bound corresponding to `qftDualSamplingError`, using
`max 1 ‖matR B‖` so the denominator is strictly positive in all dimensions (including `n = 0`). -/
@[expose] noncomputable def qftDualSamplingExpBound
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s R δ : ℝ) : ℝ :=
  let η := ‖(matR B)⁻¹‖ * δ
  let bNorm := max 1 ‖matR B‖
  let mx := max s (T * ‖matR B‖)
  (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2) +
    2 * π * s ^ 2 * (2 * R * η + η ^ 2) +
    2 * (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2) +
    2 * (2 : ℝ) ^ n * Real.exp (-3 * π * (Q : ℝ) ^ 2 / (8 * T ^ 2 * (M : ℝ) ^ 2 * bNorm ^ 2)) +
    2 * (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 / 8) +
    2 * (2 : ℝ) ^ n * Real.exp (-3 * π * (M : ℝ) ^ 2 * s ^ 2 / 8) +
    2 * (2 * √2) ^ n * Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * mx ^ 2 * (M : ℝ) ^ 2))

private theorem gaussianMass_intLattice_one_sqrt2_div_le {a : ℝ} (ha : 0 < a)
    (ht : (2 : ℝ) ^ n * Real.exp (-3 * π * a ^ 2 / 8) ≤ 1 / 2) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / a) 0 - 1 ≤
      2 * ((2 : ℝ) ^ n * Real.exp (-3 * π * a ^ 2 / 8)) := by
  have hexp : -3 * π / (4 * (√2 / a) ^ 2) = -3 * π * a ^ 2 / 8 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    field_simp [ha.ne']
    ring
  have h := gaussianMass_intLattice_one_sub_one_le_two_mul_exp (n := n)
    (by positivity : 0 < √2 / a) (by rwa [hexp])
  rw [hexp] at h
  exact h.trans_eq (by ring)

/-- Whenever `qftDualSamplingExpBound ≤ 1`, it upper-bounds `qftDualSamplingError` by discharging
all four nonzero lattice Gaussian masses via `ZLattice.gaussianMass_dual_sub_one_le_of_gap`. -/
theorem qftDualSamplingError_le_expBound {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) {T s R δ : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hle : qftDualSamplingExpBound B M Q T s R δ ≤ 1) :
    qftDualSamplingError B M Q T s R δ ≤ qftDualSamplingExpBound B M Q T s R δ := by
  have : IsZLattice ℝ (intLattice Bᵀ) := isZLattice_intLattice (by rwa [Matrix.det_transpose])
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  set bNorm := max 1 ‖matR B‖
  have hbNorm : 0 < bNorm := lt_of_lt_of_le one_pos (le_max_left _ _)
  set tP := (2 : ℝ) ^ n * Real.exp (-3 * π * (Q : ℝ) ^ 2 / (8 * T ^ 2 * (M : ℝ) ^ 2 * bNorm ^ 2))
  set tu := (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 / 8)
  set tM := (2 : ℝ) ^ n * Real.exp (-3 * π * (M : ℝ) ^ 2 * s ^ 2 / 8)
  set tw := 2 * (2 * √2) ^ n *
    Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * max s (T * ‖matR B‖) ^ 2 * (M : ℝ) ^ 2))
  have htP : 0 ≤ tP := by positivity
  have htu : 0 ≤ tu := by positivity
  have htM : 0 ≤ tM := by positivity
  have htw : 0 ≤ tw := by positivity
  have hsum : 2 * tP + 2 * tu + 2 * tM + tw ≤ 1 := by
    unfold qftDualSamplingExpBound at hle
    dsimp only at hle
    have h1 : 0 ≤ (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2) := by positivity
    have h2 : 0 ≤ 2 * π * s ^ 2 * (2 * R * (‖(matR B)⁻¹‖ * δ) + (‖(matR B)⁻¹‖ * δ) ^ 2) := by
      positivity
    have h3 : 0 ≤ 2 * (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2) := by positivity
    linarith
  have hP_exp : -3 * π * bNorm⁻¹ ^ 2 / (4 * (√2 * T * (M : ℝ) / (Q : ℝ)) ^ 2) =
      -3 * π * (Q : ℝ) ^ 2 / (8 * T ^ 2 * (M : ℝ) ^ 2 * bNorm ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hT.ne', hMR.ne', hQR.ne', hbNorm.ne']
    ring
  have hgap : ∀ w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ),
      w ≠ 0 → bNorm⁻¹ ≤ ‖(w : EuclideanSpace ℝ (Fin n))‖ := fun w hw => by
    rw [inv_le_iff_one_le_mul₀ hbNorm, mul_comm]
    exact (one_le_norm_matR_mul_of_mem_dual_transpose hB w.property
      (fun h0 => hw (Subtype.ext h0))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hP_le := gaussianMass_dual_sub_one_le_two_mul_exp (intLattice Bᵀ)
    (by positivity : 0 < √2 * T * (M : ℝ) / (Q : ℝ)) (inv_pos.mpr hbNorm) hgap
    (by
      rw [finrank_euclideanSpace_fin, hP_exp]
      linarith)
  rw [finrank_euclideanSpace_fin, hP_exp] at hP_le
  have hu_le := gaussianMass_intLattice_one_sqrt2_div_le (n := n) hT (by linarith)
  have hMs_eq : -3 * π * ((M : ℝ) * s) ^ 2 / 8 = -3 * π * (M : ℝ) ^ 2 * s ^ 2 / 8 := by ring
  have hM_le := gaussianMass_intLattice_one_sqrt2_div_le (n := n) (mul_pos hMR hs)
    (by
      rw [hMs_eq]
      linarith)
  rw [hMs_eq] at hM_le
  have hw_le := qftWrapError_le_exp B hM hQ T hs (by linarith)
  unfold qftDualSamplingError qftDualSamplingExpBound
  dsimp only
  linarith

private theorem pos_of_radius_lt_half {B : Matrix (Fin n) (Fin n) ℤ} {M : ℕ} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) : 0 < M :=
  Nat.cast_pos.mp ((div_pos_iff_of_pos_right two_pos).mp
    (lt_of_le_of_lt (add_nonneg hR (mul_nonneg (norm_nonneg _) hδ)) hM))

/-- Rounding-cell correctness for `qftDualDecodeCoords`: any integer frequency `v` whose image
`Bᵀ *ᵥ v` lies within `(2 ^ k / M) * δ` of `(2 ^ k / M) • c` (for `0 ≤ δ < 1 / 2` and a dual point
`w = (matR B)⁻¹ᵀ *ᵥ c` with `‖w‖ ≤ R` and `R + ‖(matR B)⁻¹‖ * δ < M / 2`) does not wrap modulo
`2 ^ k`, decodes to `c`, and has centered frequency within `‖(matR B)⁻¹‖ * δ` of `w`. -/
theorem qftDualDecodeCoords_intCast_eq {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M : ℕ} (k : ℕ) {R δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) {c v : Fin n → ℤ}
    (hw : ‖(WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ R)
    (hq : ‖toVecℤ (Bᵀ *ᵥ v) - ((2 : ℝ) ^ k / (M : ℝ)) • toVecℤ c‖ ≤
      ((2 : ℝ) ^ k / (M : ℝ)) * δ) :
    let y : Fin n → ZMod (2 ^ k) := fun i => (v i : ZMod (2 ^ k))
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ))
    (∀ i, (y i).valMinAbs = v i) ∧ qftDualDecodeCoords B M (2 ^ k) y = c ∧
      ‖qftFreqVec M (2 ^ k) y - w‖ ≤ ‖(matR B)⁻¹‖ * δ ∧
      WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M (2 ^ k) y).ofLp) - toVecℤ c =
        ((M : ℝ) / (2 : ℝ) ^ k) • (toVecℤ (Bᵀ *ᵥ v) - ((2 : ℝ) ^ k / (M : ℝ)) • toVecℤ c) := by
  intro y w
  have hMR : (0 : ℝ) < M :=
    Nat.cast_pos.mpr (pos_of_radius_lt_half ((norm_nonneg _).trans hw) hδ0 hM)
  have hQR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let ξ : EuclideanSpace ℝ (Fin n) := ((M : ℝ) / (2 : ℝ) ^ k) • toVecℤ v
  have hdiff : WithLp.toLp 2 ((matR B)ᵀ *ᵥ ξ.ofLp) - toVecℤ c =
      ((M : ℝ) / (2 : ℝ) ^ k) • (toVecℤ (Bᵀ *ᵥ v) - ((2 : ℝ) ^ k / (M : ℝ)) • toVecℤ c) :=
    PiLp.ext fun j => by
      have hBT : ((Bᵀ *ᵥ v) j : ℝ) = ((matR B)ᵀ *ᵥ fun i => (v i : ℝ)) j :=
        congrFun (ofLp_toVecℤ_mulVec Bᵀ v) j
      have hξ : ξ.ofLp = ((M : ℝ) / (2 : ℝ) ^ k) • fun i => (v i : ℝ) := rfl
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hξ, Matrix.mulVec_smul,
        Pi.smul_apply, hBT]
      field_simp [hMR.ne', hQR.ne']
  have hdiff_norm : ‖WithLp.toLp 2 ((matR B)ᵀ *ᵥ ξ.ofLp) - toVecℤ c‖ ≤ δ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by field_simp [hMR.ne', hQR.ne'])
  have hξw_eq : ξ - w =
      WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ ((matR B)ᵀ *ᵥ ξ.ofLp - fun j => (c j : ℝ))) := by
    have hinvT : (matR B)⁻¹ᵀ * (matR B)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, matR_mul_inv hB, Matrix.transpose_one]
    refine PiLp.ext fun i => ?_
    change ξ.ofLp i - ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) i =
      ((matR B)⁻¹ᵀ *ᵥ ((matR B)ᵀ *ᵥ ξ.ofLp - fun j => (c j : ℝ))) i
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec, Pi.sub_apply]
  have hξw : ‖ξ - w‖ ≤ ‖(matR B)⁻¹‖ * δ := by
    have hT : ‖(matR B)⁻¹ᵀ‖ = ‖(matR B)⁻¹‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (matR B)⁻¹
    rw [hξw_eq]
    exact (Matrix.l2_opNorm_mulVec (matR B)⁻¹ᵀ _).trans
      (hT ▸ mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _))
  have hval (i : Fin n) : (y i).valMinAbs = v i := by
    refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
    have ht := norm_add_le (ξ - w) w
    rw [sub_add_cancel] at ht
    have hi : (M : ℝ) / (2 : ℝ) ^ k * |(v i : ℝ)| ≤ ‖ξ‖ := by
      simpa only [ξ, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos hMR hQR)] using PiLp.norm_apply_le ξ i
    have h1 : (M : ℝ) / (2 : ℝ) ^ k * |(v i : ℝ)| < (M : ℝ) / 2 := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hQR two_pos] at h1
    have hltR : 2 * |(v i : ℝ)| < ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      nlinarith
    exact_mod_cast hltR
  have hfreq : qftFreqVec M (2 ^ k) y = ξ := PiLp.ext fun i => by
    simp only [qftFreqVec, ξ, hval i, Nat.cast_pow, Nat.cast_ofNat, PiLp.smul_apply, smul_eq_mul,
      div_mul_eq_mul_div]
  have hdec : qftDualDecodeCoords B M (2 ^ k) y = c := funext fun j => by
    rw [qftDualDecodeCoords_eq_round, hfreq, round_eq_iff, Set.mem_Ico]
    have hj0 : |((matR B)ᵀ *ᵥ ξ.ofLp) j - (c j : ℝ)| ≤
        ‖WithLp.toLp 2 ((matR B)ᵀ *ᵥ ξ.ofLp) - toVecℤ c‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 ((matR B)ᵀ *ᵥ ξ.ofLp) - toVecℤ c) j
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hj0.trans hdiff_norm)
    exact ⟨by linarith, by linarith⟩
  exact ⟨hval, hdec, hfreq ▸ hξw, hfreq ▸ hdiff⟩

private theorem gaussianWeight_le_gaussianMass_one {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℤ) :
    gaussianWeight r (ξ - toVecℤ c) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) r ξ := by
  rw [gaussianMass_intLattice_one_eq_tsum]
  have hsum : Summable (fun m : Fin n → ℤ => gaussianWeight r (toVecℤ m - ξ)) := by
    simpa only [Matrix.one_mulVec] using
      summable_gaussianWeight_mulVec (B := (1 : Matrix (Fin n) (Fin n) ℤ)) (by simp) hr ξ
  have hle := hsum.le_tsum c fun _ _ => (gaussianWeight_pos _ _).le
  rwa [show toVecℤ c - ξ = -(ξ - toVecℤ c) by abel, gaussianWeight_neg] at hle

/-- Single-term lower bound on the squared output amplitude of `qftNDCodes k n` applied to
`windowedLatticeGaussianVec B M k T s`, retaining mode `c` in the window Poisson sum and mode `0`
in the fine-grid Poisson sum. -/
theorem le_norm_sq_eval_qftNDCodes_windowedLatticeGaussianVec
    (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (k : ℕ) (hM : 0 < M)
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (y : Fin n → ZMod (2 ^ k)) (c : Fin n → ℤ) :
    (T ^ n * ((M : ℝ) * s) ^ n) ^ 2 / ((2 : ℝ) ^ k) ^ n *
        gaussianWeight (1 / (√2 * T))
          (WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M (2 ^ k) y).ofLp) - toVecℤ c) *
        gaussianWeight (1 / (√2 * s)) (qftFreqVec M (2 ^ k) y) ≤
      ‖((Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)).eval
        (windowedLatticeGaussianVec B M k T s)).ofLp ((bitsEquivZModVec k n).symm y)‖ ^ 2 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMs : 0 < (M : ℝ) * s := mul_pos hMR hs
  let ξu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((matR B)ᵀ *ᵥ (qftFreqVec M (2 ^ k) y).ofLp)
  let ξz : EuclideanSpace ℝ (Fin n) := qftFreqVec 1 (2 ^ k) y
  have hgu := gaussianWeight_le_gaussianMass_one (one_div_pos.mpr hT) ξu c
  have hgz : gaussianWeight (1 / s) (qftFreqVec M (2 ^ k) y) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / ((M : ℝ) * s)) ξz := by
    have hle := gaussianWeight_le_gaussianMass_one (one_div_pos.mpr hMs) ξz 0
    rw [show toVecℤ (0 : Fin n → ℤ) = 0 from PiLp.ext fun _ => Int.cast_zero, sub_zero] at hle
    have hξ : (M : ℝ) • ξz = qftFreqVec M (2 ^ k) y := PiLp.ext fun _ => by
      simp [ξz, qftFreqVec, mul_div_assoc]
    rwa [← hξ, show 1 / s = (M : ℝ) * (1 / ((M : ℝ) * s)) by field_simp [hMR.ne', hs.ne'],
      gaussianWeight_smul_eq _ hMR.ne']
  have hden : ((2 : ℝ) ^ ((n * k : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ k) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n * k : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
      Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, ← pow_mul, Nat.mul_comm k n,
      ← Real.rpow_natCast (2 : ℝ) (n * k), Nat.cast_mul]
  have hsq_u : gaussianWeight (1 / (√2 * T)) (ξu - toVecℤ c) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / T) ξu ^ 2 := by
    rw [show 1 / (√2 * T) = (1 / T) / √2 by ring, ← gaussianWeight_sq]
    exact pow_le_pow_left₀ (gaussianWeight_pos _ _).le hgu 2
  have hsq_z : gaussianWeight (1 / (√2 * s)) (qftFreqVec M (2 ^ k) y) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (1 / ((M : ℝ) * s)) ξz ^ 2 := by
    rw [show 1 / (√2 * s) = (1 / s) / √2 by ring, ← gaussianWeight_sq]
    exact pow_le_pow_left₀ (gaussianWeight_pos _ _).le hgz 2
  rw [eval_qftNDCodes_windowedLatticeGaussianVec B k hM hT hs, Equiv.apply_symm_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsq_u (by positivity)) hsq_z
    (gaussianWeight_pos _ _).le (by positivity)).trans_eq ?_
  rw [← hden]
  ring

private theorem sum_cell_intLattice_transpose_ge {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M : ℕ} (k : ℕ) (hM : 0 < M) {T δ : ℝ} (hT : 0 < T) (hδ0 : 0 ≤ δ) (c : Fin n → ℤ)
    (F : Finset (intLattice Bᵀ))
    (hF : ∀ q : intLattice Bᵀ, q ∈ F ↔
      ‖(q : EuclideanSpace ℝ (Fin n)) - ((2 : ℝ) ^ k / (M : ℝ)) • toVecℤ c‖ ≤
        ((2 : ℝ) ^ k / (M : ℝ)) * δ) :
    let P : ℝ := (2 : ℝ) ^ k / (M : ℝ)
    let σP : ℝ := P / (√2 * T)
    let εP : ℝ := gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ))
      (√2 * T * (M : ℝ) / (2 : ℝ) ^ k) 0 - 1
    let εT : ℝ := (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2)
    (σP ^ n / |(B.det : ℝ)|) * (1 - εP - εT * (1 + εP)) ≤
      ∑ q ∈ F, gaussianWeight σP ((q : EuclideanSpace ℝ (Fin n)) - P • toVecℤ c) := by
  intro P σP εP εT
  have hBT : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have : IsZLattice ℝ (intLattice Bᵀ) := isZLattice_intLattice hBT
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hP : 0 < P := div_pos (by positivity) hMR
  have hσP : 0 < σP := div_pos hP (by positivity)
  have hinv : 1 / σP = √2 * T * (M : ℝ) / (2 : ℝ) ^ k := by
    simp only [σP, P]
    field_simp [hMR.ne', hT.ne']
  have hcov : covolume (intLattice Bᵀ) volume = |(B.det : ℝ)| := by
    rw [covolume_intLattice hBT, Matrix.det_transpose]
  have hlo := (gaussianMass_mem_Icc_of_dual_mass_le (intLattice Bᵀ) σP hσP εP
    (by rw [hinv]) (P • toVecℤ c)).1
  rw [finrank_euclideanSpace_fin, hcov] at hlo
  have hzero : gaussianMass (intLattice Bᵀ) σP 0 = σP ^ n / |(B.det : ℝ)| * (1 + εP) := by
    rw [gaussianMass_zero_poisson_eq (intLattice Bᵀ) σP hσP, finrank_euclideanSpace_fin, hcov, hinv]
    simp only [εP, add_sub_cancel]
  have hball := le_sum_gaussianWeight_ball (intLattice Bᵀ) hσP (mul_nonneg hP.le hδ0)
    (P • toVecℤ c) F (fun q => (hF q).mpr)
  rw [finrank_euclideanSpace_fin,
    show -3 * π * (P * δ) ^ 2 / (4 * σP ^ 2) = -3 * π * T ^ 2 * δ ^ 2 / 2 by
      simp only [σP, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      field_simp [hP.ne', hT.ne']
      ring, hzero] at hball
  linarith

private theorem gaussianWeight_inv_sqrt2_shift_ge {s R η : ℝ} (hη : 0 ≤ η)
    {ξ w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ R) (hξw : ‖ξ - w‖ ≤ η) :
    Real.exp (-2 * π * s ^ 2 * (2 * R * η + η ^ 2)) * gaussianWeight (1 / (√2 * s)) w ≤
      gaussianWeight (1 / (√2 * s)) ξ := by
  have ht := norm_add_le (ξ - w) w
  rw [sub_add_cancel] at ht
  have hsq : ‖ξ‖ ^ 2 ≤ ‖w‖ ^ 2 + (2 * R * η + η ^ 2) := by
    nlinarith [norm_nonneg ξ, norm_nonneg w]
  simp only [gaussianWeight, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [one_div, inv_pow, div_inv_eq_mul, div_inv_eq_mul, mul_pow √2 s, Real.sq_sqrt zero_le_two]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg s)]

/-- Unnormalized lower bound on the QFT measurement weight assigned to the decoding cell of any
dual lattice vector `w ∈ (intLattice B)*` with `‖w‖ ≤ R`. -/
theorem le_measureProb_qftDualDecode_windowed
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2)
    (w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
    (hw : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R)
    [DecidablePred fun x : Fin (n * k) → Bool =>
      qftDualDecode B hB M (2 ^ k) (bitsEquivZModVec k n x) = w] :
    let η := ‖(matR B)⁻¹‖ * δ
    let εP := gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ))
      (√2 * T * (M : ℝ) / (2 : ℝ) ^ k) 0 - 1
    let εT := (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2)
    ((T * (M : ℝ) * s ^ 2 / √2) ^ n / |(B.det : ℝ)|) *
        Real.exp (-2 * π * s ^ 2 * (2 * R * η + η ^ 2)) * (1 - εP - εT * (1 + εP)) *
        gaussianWeight (1 / (√2 * s)) (w : EuclideanSpace ℝ (Fin n)) ≤
      measureProb ((Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)).eval
          (windowedLatticeGaussianVec B M k T s))
        (Finset.univ.filter fun x =>
          qftDualDecode B hB M (2 ^ k) (bitsEquivZModVec k n x) = w) := by
  intro η εP εT
  have hMpos : 0 < M := pos_of_radius_lt_half ((norm_nonneg _).trans hw) hδ0 hM
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hBT : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc⟩ := (mem_dual_intLattice_iff hB w.val).mp w.property
  have hw_eq : (w : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) := PiLp.ext fun i => congrFun hc i
  set P : ℝ := (2 : ℝ) ^ k / (M : ℝ)
  have hP : 0 < P := div_pos (by positivity) hMR
  have hfin : {q : intLattice Bᵀ | ‖(q : _) - P • toVecℤ c‖ ≤ P * δ}.Finite :=
    ((Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le (intLattice Bᵀ)
      (P * δ + ‖P • toVecℤ c‖)).preimage Subtype.val_injective.injOn).subset fun q hq =>
      ⟨q.property, by linarith [norm_sub_norm_le (q : EuclideanSpace ℝ (Fin n)) (P • toVecℤ c),
        Set.mem_ofPred_eq.mp hq]⟩
  let toV (q : intLattice Bᵀ) : Fin n → ℤ := (intVecEquiv Bᵀ hBT).symm q
  have htoV (q : intLattice Bᵀ) : toVecℤ (Bᵀ *ᵥ toV q) = (q : EuclideanSpace ℝ (Fin n)) :=
    congrArg Subtype.val ((intVecEquiv Bᵀ hBT).apply_symm_apply q)
  let emb (q : intLattice Bᵀ) := (bitsEquivZModVec k n).symm fun i => (toV q i : ZMod (2 ^ k))
  have hprops (q) (hq : q ∈ hfin.toFinset) := qftDualDecodeCoords_intCast_eq hB k hδ0 hδ1 hM
    (by rwa [← hw_eq]) ((htoV q).symm ▸ Set.mem_ofPred_eq.mp (hfin.mem_toFinset.mp hq))
  have hemb_inj : Set.InjOn emb hfin.toFinset := fun q₁ h₁ q₂ h₂ heq =>
    (intVecEquiv Bᵀ hBT).symm.injective (funext fun i => by
      change toV q₁ i = toV q₂ i
      rw [← (hprops q₁ h₁).1 i, ← (hprops q₂ h₂).1 i]
      exact congrArg ZMod.valMinAbs (congrFun ((bitsEquivZModVec k n).symm.injective heq) i))
  let ψhat := (Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)).eval
    (windowedLatticeGaussianVec B M k T s)
  let K : ℝ := (T ^ n * ((M : ℝ) * s) ^ n) ^ 2 / ((2 : ℝ) ^ k) ^ n *
    Real.exp (-2 * π * s ^ 2 * (2 * R * η + η ^ 2)) * gaussianWeight (1 / (√2 * s)) w.val
  have hPinv : P * ((M : ℝ) / (2 : ℝ) ^ k) = 1 :=
    (div_mul_div_cancel₀' (pow_ne_zero k two_ne_zero) (M : ℝ) (M : ℝ)).trans (div_self hMR.ne')
  have hterm (q : intLattice Bᵀ) (hq : q ∈ hfin.toFinset) :
      K * gaussianWeight (P / (√2 * T)) (q.val - P • toVecℤ c) ≤ ‖ψhat.ofLp (emb q)‖ ^ 2 := by
    obtain ⟨-, -, hξw, hdiff⟩ := hprops q hq
    have hbase := le_norm_sq_eval_qftNDCodes_windowedLatticeGaussianVec B k hMpos hT hs
      (fun i => (toV q i : ZMod (2 ^ k))) c
    rw [hdiff, htoV, ← gaussianWeight_smul_eq (1 / (√2 * T)) hP.ne', smul_smul, hPinv,
      one_smul, mul_one_div] at hbase
    have hlip := gaussianWeight_inv_sqrt2_shift_ge (s := s) (mul_nonneg (norm_nonneg _) hδ0)
      hw (by rwa [hw_eq])
    exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlip
      (mul_nonneg (by positivity) (gaussianWeight_pos _ _).le))).trans hbase
  have hcell := sum_cell_intLattice_transpose_ge hB k hMpos hT hδ0 c _ (fun _ => hfin.mem_toFinset)
  have hpref : (T ^ n * ((M : ℝ) * s) ^ n) ^ 2 / ((2 : ℝ) ^ k) ^ n * (P / (√2 * T)) ^ n =
      (T * (M : ℝ) * s ^ 2 / √2) ^ n := by
    rw [← mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, ← div_pow, ← mul_pow]
    exact congrArg (· ^ n) (by
      dsimp only [P]
      field_simp [hMR.ne', hT.ne'])
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hcell
    (mul_nonneg (by positivity) (gaussianWeight_pos _ _).le : 0 ≤ K)).trans ?_)
  · rw [← hpref]
    ring
  · rw [Finset.mul_sum, measureProb]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_image (f := fun x => ‖ψhat.ofLp x‖ ^ 2) hemb_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
        simp only [emb, Equiv.apply_symm_apply, coe_qftDualDecode, (hprops q hq).2.1, hw_eq]⟩)
      fun _ _ _ => sq_nonneg _

private theorem one_sub_sum_le_ratio {elip eT eP eu eM ew t : ℝ}
    (helip : 0 ≤ elip) (heT : 0 ≤ eT) (heP : 0 ≤ eP)
    (heu : 0 ≤ eu) (heM : 0 ≤ eM) (hew : 0 ≤ ew) (ht0 : 0 ≤ t)
    (ht : Real.exp (-elip) * (1 - eP - eT * (1 + eP)) /
      ((1 + eu) * (1 + eM) * (1 + ew)) ≤ t) :
    1 - (elip + 2 * eT + eP + eu + eM + ew) ≤ t := by
  set b := elip + 2 * eT + eP
  set S := b + eu + eM + ew
  by_cases hS : 1 ≤ S
  · linarith
  · push Not at hS
    have hexp : 1 - elip ≤ Real.exp (-elip) := by linarith [Real.add_one_le_exp (-elip)]
    have hnum : 1 - b ≤ Real.exp (-elip) * (1 - eP - eT * (1 + eP)) :=
      (by nlinarith : 1 - b ≤ (1 - elip) * (1 - (eP + 2 * eT))).trans
        ((mul_le_mul_of_nonneg_right hexp (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le))
    refine le_trans ((le_div_iff₀ (by positivity)).mpr ?_) ht
    have h1 : (1 - S) * (1 + eu) ≤ 1 - (b + eM + ew) := by nlinarith
    have h2 : (1 - (b + eM + ew)) * (1 + eM) ≤ 1 - (b + ew) := by nlinarith
    have h3 : (1 - (b + ew)) * (1 + ew) ≤ 1 - b := by nlinarith
    calc (1 - S) * ((1 + eu) * (1 + eM) * (1 + ew))
        = (1 - S) * (1 + eu) * (1 + eM) * (1 + ew) := by ring
      _ ≤ (1 - (b + eM + ew)) * (1 + eM) * (1 + ew) := by gcongr
      _ ≤ (1 - (b + ew)) * (1 + ew) := by gcongr
      _ ≤ _ := h3.trans hnum

/-- Pointwise normalized probability lower bound for every dual lattice vector `w ∈ (intLattice B)*`
with `‖w‖ ≤ R` under `qftNDCodes k n` applied to the normalized `windowedLatticeGaussianVec`. -/
theorem le_toReal_measure_qftDualDecode_windowed
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2)
    (w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
    (hw : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
    let φ := normalize (windowedLatticeGaussianVec B M k T s)
    have hφ : ‖C.eval φ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize (windowedLatticeGaussianVec_ne_zero B k
        (Nat.cast_pos.mp ((div_pos_iff_of_pos_right two_pos).mp
          (lt_of_le_of_lt (add_nonneg ((norm_nonneg _).trans hw)
            (mul_nonneg (norm_nonneg _) hδ0)) hM))) hT hs)]
    (1 - (qftDualSamplingError B M (2 ^ k) T s R δ -
        (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2))) *
        (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
          (1 / (√2 * s)) (by positivity) 0 w).toReal ≤
      (((Quantum.measure (C.eval φ) hφ).map
        (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n)) w).toReal := by
  classical
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  have hMpos : 0 < M := pos_of_radius_lt_half hR hδ0 hM
  obtain ⟨heP, heu, heM, hew⟩ :=
    qftDualSamplingError_masses_nonneg hB hMpos (Nat.two_pow_pos k) hT hs
  rw [Nat.cast_pow, Nat.cast_ofNat] at heP
  let D := dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  intro C φ hφ
  set Φ := windowedLatticeGaussianVec B M k T s
  have hΦ_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr (windowedLatticeGaussianVec_ne_zero B k hMpos hT hs)
  let σ : ℝ := 1 / (√2 * s)
  have hσ : 0 < σ := by positivity
  set elip := 2 * π * s ^ 2 * (2 * R * (‖(matR B)⁻¹‖ * δ) + (‖(matR B)⁻¹‖ * δ) ^ 2)
  set eT := (2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2)
  set eP := gaussianMass (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice Bᵀ))
    (√2 * T * (M : ℝ) / (2 : ℝ) ^ k) 0 - 1
  set eu := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / T) 0 - 1
  set eM := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (√2 / ((M : ℝ) * s)) 0 - 1
  set ew := qftWrapError B M (2 ^ k) T s
  have hν_eq : (discreteGaussian D σ hσ 0 w).toReal =
      gaussianWeight σ (w : EuclideanSpace ℝ (Fin n)) / gaussianMass D σ 0 := by
    simpa only [sub_zero] using discreteGaussian_apply_toReal D σ hσ 0 w
  have hgw := gaussianWeight_pos σ (w : EuclideanSpace ℝ (Fin n))
  have hgm := gaussianMass_pos D σ hσ 0
  have hν_pos : 0 < (discreteGaussian D σ hσ 0 w).toReal := hν_eq ▸ div_pos hgw hgm
  rw [show qftDualSamplingError B M (2 ^ k) T s R δ -
      (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2) = elip + 2 * eT + eP + eu + eM + ew by
    simp only [qftDualSamplingError, elip, eT, eP, eu, eM, ew, Nat.cast_pow, Nat.cast_ofNat]
    ring, ← le_div_iff₀ hν_pos]
  refine one_sub_sum_le_ratio (by positivity) (by positivity) heP heu heM hew
    (div_nonneg ENNReal.toReal_nonneg hν_pos.le) ?_
  set fac := (1 + eu) * (1 + eM) * (1 + ew)
  have hfac : 0 < fac := by positivity
  by_cases hA : 0 ≤ 1 - eP - eT * (1 + eP)
  · have hsmul : C.eval φ = ((‖Φ‖⁻¹ : ℝ) : ℂ) • C.eval Φ := by
      change C.eval (‖Φ‖⁻¹ • Φ) = _
      rw [← Complex.coe_smul, map_smul]
    change _ ≤ (Quantum.measureOut (C.eval φ) hφ
        (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n) w).toReal / _
    rw [Quantum.measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _),
      hsmul, measureProb_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΦ_pos.le),
      inv_pow, inv_mul_eq_div, hν_eq]
    set pref := (T * (M : ℝ) * s ^ 2 / √2) ^ n / |(B.det : ℝ)|
    have hpref : 0 < pref := div_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hB))
    have hnum := le_measureProb_qftDualDecode_windowed hB k hT hs hδ0 hδ1 hM w hw
    dsimp only at hnum
    rw [show -2 * π * s ^ 2 * (2 * R * (‖(matR B)⁻¹‖ * δ) + (‖(matR B)⁻¹‖ * δ) ^ 2) = -elip by
      ring] at hnum
    change pref * Real.exp (-elip) * (1 - eP - eT * (1 + eP)) *
      gaussianWeight σ (w : EuclideanSpace ℝ (Fin n)) ≤ _ at hnum
    have hden : ‖Φ‖ ^ 2 ≤ pref * fac * gaussianMass D σ 0 :=
      (norm_sq_windowedLatticeGaussianVec_le_dual hB k hMpos hT hs).trans_eq <| by
        simp only [pref, fac, eu, eM, ew, σ, D, add_sub_cancel]
        ring
    have hdiv := (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hΦ_pos) hden).trans
      (div_le_div_of_nonneg_right hnum (sq_nonneg _))
    exact (le_of_eq (by field_simp [hpref.ne', hgw.ne', hgm.ne', hfac.ne'])).trans
      (div_le_div_of_nonneg_right hdiv (div_pos hgw hgm).le)
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (le_of_not_ge hA)) hfac.le).trans (div_nonneg ENNReal.toReal_nonneg hν_pos.le)

/-- **Finite-grid quantum Gaussian Fourier-sampling theorem** (intermediate step toward `#1213`,
after `[Regev2009]`): applying `qftNDCodes k n` to the normalized `windowedLatticeGaussianVec`,
measuring in the computational basis, and decoding via `qftDualDecode` yields a distribution within
`qftDualSamplingError B M (2 ^ k) T s R δ` (`CloseTo`) of
`ZLattice.discreteGaussian (intLattice B)* (1 / (√2 * s)) _ 0`. -/
theorem closeTo_measure_qftNDCodes_windowedLatticeGaussian
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
    let φ := normalize (windowedLatticeGaussianVec B M k T s)
    have hφ : ‖C.eval φ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize (windowedLatticeGaussianVec_ne_zero B k
        (Nat.cast_pos.mp ((div_pos_iff_of_pos_right two_pos).mp
          (lt_of_le_of_lt (add_nonneg hR (mul_nonneg (norm_nonneg _) hδ0)) hM))) hT hs)]
    CloseTo
      ((Quantum.measure (C.eval φ) hφ).map (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (qftDualSamplingError B M (2 ^ k) T s R δ)) := by
  have hMpos : 0 < M := pos_of_radius_lt_half hR hδ0 hM
  obtain ⟨h1, h2, h3, h4⟩ := qftDualSamplingError_masses_nonneg hB hMpos (Nat.two_pow_pos k) hT hs
  let D := dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  intro C φ hφ
  let μ : PMF D := (Quantum.measure (C.eval φ) hφ).map
    (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n)
  let σ : ℝ := 1 / (√2 * s)
  have hσ : 0 < σ := by positivity
  let ν : PMF D := discreteGaussian D σ hσ 0
  set eR := (2 : ℝ) ^ n * Real.exp (-3 * π * s ^ 2 * R ^ 2 / 2)
  set S := qftDualSamplingError B M (2 ^ k) T s R δ - eR
  have hS_nn : 0 ≤ S := by
    have : 0 ≤ 2 * π * s ^ 2 * (2 * R * (‖(matR B)⁻¹‖ * δ) + (‖(matR B)⁻¹‖ * δ) ^ 2) := by
      positivity
    have : 0 ≤ 2 * ((2 : ℝ) ^ n * Real.exp (-3 * π * T ^ 2 * δ ^ 2 / 2)) := by positivity
    simp only [S, eR, qftDualSamplingError]
    linarith
  let bad : Set D := {w : D | R ≤ ‖(w : EuclideanSpace ℝ (Fin n))‖}
  have hpt (w : D) : ν w - μ w ≤ ENNReal.ofReal S * ν w + bad.indicator ν w := by
    by_cases hw : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≤ R
    · refine (tsub_le_iff_left.mpr ?_).trans le_self_add
      have hlo := le_toReal_measure_qftDualDecode_windowed hB k hT hs hδ0 hδ1 hM w hw
      have he := ENNReal.ofReal_le_ofReal (by linarith :
        (ν w).toReal ≤ (μ w).toReal + S * (ν w).toReal)
      rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hS_nn ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hS_nn, ENNReal.ofReal_toReal (ν.apply_ne_top w),
        ENNReal.ofReal_toReal (μ.apply_ne_top w)] at he
    · have hmem : w ∈ bad := Set.mem_ofPred_eq.mpr (le_of_not_ge hw)
      rw [Set.indicator_of_mem hmem]
      exact tsub_le_self.trans le_add_self
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  have htail := discreteGaussian_zero_norm_ge_le D σ hσ R hR
  rw [finrank_euclideanSpace_fin, show -3 * π * R ^ 2 / (4 * σ ^ 2) = -3 * π * s ^ 2 * R ^ 2 / 2 by
    simp only [σ, one_div, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hs.ne']
    ring] at htail
  refine CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)
  calc (∑' w : D, (ν w - μ w))
      ≤ ENNReal.ofReal S + ν.toOuterMeasure bad := by
        refine (tsum_le_tsum hpt).trans_eq ?_
        rw [tsum_add, ENNReal.tsum_mul_left, ν.tsum_coe, mul_one, PMF.toOuterMeasure_apply]
    _ ≤ ENNReal.ofReal S + ENNReal.ofReal eR := add_le_add le_rfl htail
    _ = ENNReal.ofReal (qftDualSamplingError B M (2 ^ k) T s R δ) := by
        rw [← ENNReal.ofReal_add hS_nn (by positivity), sub_add_cancel]

/-- Computational-basis measurement distributions of two unit states are within `CloseTo` distance
`‖ψ - φ‖`. -/
private theorem closeTo_measure_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    CloseTo (Quantum.measure ψ hψ) (Quantum.measure φ hφ) (ENNReal.ofReal ‖ψ - φ‖) := by
  classical
  intro E
  rw [← Set.coe_toFinset E, measure_toOuterMeasure_apply, measure_toOuterMeasure_apply,
    ← ENNReal.ofReal_add (measureProb_nonneg φ _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal <| by
    linarith [(abs_sub_le_iff.mp (abs_measureProb_sub_le_norm_sub hψ hφ E.toFinset)).1]

/-- Stability of `closeTo_measure_qftNDCodes_windowedLatticeGaussian` for an arbitrary unit input
state `ψ : Qubits (n * k)`. -/
theorem closeTo_measure_qftNDCodes_of_unit
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) {ψ : Qubits (n * k)} (hψ : ‖ψ‖ = 1) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
    CloseTo
      ((Quantum.measure (C.eval ψ) (by rw [Circuit.norm_eval, hψ])).map
        (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (‖ψ - normalize (windowedLatticeGaussianVec B M k T s)‖ +
        qftDualSamplingError B M (2 ^ k) T s R δ)) := by
  have hMpos : 0 < M := pos_of_radius_lt_half hR hδ0 hM
  intro C
  let φ := normalize (windowedLatticeGaussianVec B M k T s)
  have hφ : ‖C.eval φ‖ = 1 := by
    rw [Circuit.norm_eval, norm_normalize (windowedLatticeGaussianVec_ne_zero B k hMpos hT hs)]
  have hdist : ‖C.eval ψ - C.eval φ‖ = ‖ψ - φ‖ := by rw [← map_sub, Circuit.norm_eval]
  have h1 := (closeTo_measure_norm_sub (by rw [Circuit.norm_eval, hψ] : ‖C.eval ψ‖ = 1) hφ).map
    (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n)
  rw [hdist] at h1
  rw [ENNReal.ofReal_add (norm_nonneg _)
    (qftDualSamplingError_nonneg hB hMpos (Nat.two_pow_pos k) hT hs hR hδ0)]
  exact h1.trans (closeTo_measure_qftNDCodes_windowedLatticeGaussian hB k hT hs hR hδ0 hδ1 hM)

/-- Shifted-register version of `closeTo_measure_qftNDCodes_of_unit`: running
`(qftNDCodes k n).map (.shift ℓ)` on wires `ℓ .. ℓ + n * k - 1` of a `w`-qubit register with the
remaining wires of the reference state fixed to `anc`. -/
theorem closeTo_measure_shifted_qftNDCodes_of_unit
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {ℓ w : ℕ} (hℓ : ℓ + n * k ≤ w) (anc : Fin w → Bool)
    {T s R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) {ψ : Qubits w} (hψ : ‖ψ‖ = 1) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes w ((qftNDCodes k n).map (.shift ℓ))
    let φ := normalize (windowedLatticeGaussianVec B M k T s)
    CloseTo
      ((Quantum.measure (C.eval ψ) (by rw [Circuit.norm_eval, hψ])).map
        (fun y => qftDualDecode B hB M (2 ^ k) (bitsEquivZModVec k n (y ∘ blockEmb ℓ hℓ))))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (‖ψ - embedState (blockEmb ℓ hℓ) anc φ‖ +
        qftDualSamplingError B M (2 ^ k) T s R δ)) := by
  have hMpos : 0 < M := pos_of_radius_lt_half hR hδ0 hM
  intro C φ
  let C₀ := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
  let e := blockEmb ℓ hℓ
  have hφ0 : ‖φ‖ = 1 := norm_normalize (windowedLatticeGaussianVec_ne_zero B k hMpos hT hs)
  have hCφ : C.eval (embedState e anc φ) = embedState e anc (C₀.eval φ) := by
    rw [show C = C₀.mapWires e from Circuit.ofDyadicCodes_map_shift hℓ (wellFormed_qftNDCodes k n),
      Circuit.eval_mapWires_embedState]
  have hnorm_emb : ‖C.eval (embedState e anc φ)‖ = 1 := by
    rw [Circuit.norm_eval, LinearIsometry.norm_map, hφ0]
  have hdist : ‖C.eval ψ - C.eval (embedState e anc φ)‖ = ‖ψ - embedState e anc φ‖ := by
    rw [← map_sub, Circuit.norm_eval]
  let dec := qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n
  have h1 := (closeTo_measure_norm_sub (by rw [Circuit.norm_eval, hψ] : ‖C.eval ψ‖ = 1)
    hnorm_emb).map (dec ∘ (· ∘ e))
  have hmap : (Quantum.measure (C.eval (embedState e anc φ)) hnorm_emb).map (dec ∘ (· ∘ e)) =
      (Quantum.measure (C₀.eval φ) (by rw [Circuit.norm_eval, hφ0])).map dec := by
    rw [← PMF.map_comp]
    congr 1
    simp_rw [hCφ]
    ext z
    change Quantum.measureOut (embedState e anc (C₀.eval φ)) _ (· ∘ e) z =
      Quantum.measure (C₀.eval φ) _ z
    rw [Quantum.measureOut_eq_ofReal_measureProb, measureProb_embedState, Quantum.measure_apply]
    congr 1
    simp [measureProb, glue_comp, Finset.sum_filter]
  rw [hdist, hmap] at h1
  rw [ENNReal.ofReal_add (norm_nonneg _)
    (qftDualSamplingError_nonneg hB hMpos (Nat.two_pow_pos k) hT hs hR hδ0)]
  exact h1.trans (closeTo_measure_qftNDCodes_windowedLatticeGaussian hB k hT hs hR hδ0 hδ1 hM)

end DualSampling

/-! ### 5. Concrete decoding and boundary witnesses -/

section Examples

/-- Exact dual-basis decoding on `B = !![2, 1; 0, 3]` (`det B = 6`), including a negative coordinate
(`y = ![-2, 3]` mod `16`, `M = 4`, so `Bᵀ ξ = ![-1, 7/4]`, rounding to `![-1, 2]`). -/
private example :
    qftDualDecodeCoords !![(2 : ℤ), 1; 0, 3] 4 16 ![2, 2] = ![1, 2] ∧
      qftDualDecodeCoords !![(2 : ℤ), 1; 0, 3] 4 16 ![-2, 3] = ![-1, 2] := by
  have hv2 : (2 : ZMod 16).valMinAbs = 2 := by decide
  have hvm2 : (-2 : ZMod 16).valMinAbs = -2 := by decide
  have hv3 : (3 : ZMod 16).valMinAbs = 3 := by decide
  constructor
  · funext j
    fin_cases j <;> norm_num [qftDualDecodeCoords, Fin.sum_univ_two, hv2, round_eq_iff]
  · funext j
    fin_cases j <;> norm_num [qftDualDecodeCoords, Fin.sum_univ_two, hvm2, hv3, round_eq_iff]

/-- Dimension-zero boundary witness: `qftNDCodes 0 0` maps `windowedLatticeGaussianVec` to `1`. -/
private example :
    ((Circuit.ofDyadicCodes (0 * 0) (qftNDCodes 0 0)).eval
      (windowedLatticeGaussianVec (1 : Matrix (Fin 0) (Fin 0) ℤ) 1 0 1 1)).ofLp Fin.elim0 = 1 := by
  rw [eval_qftNDCodes_windowedLatticeGaussianVec _ 0 one_pos one_pos one_pos]
  have hgm (c : EuclideanSpace ℝ (Fin 0)) :
      gaussianMass (intLattice (1 : Matrix (Fin 0) (Fin 0) ℤ)) 1 c = 1 := by
    rw [gaussianMass_intLattice_one_eq_tsum, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    exact (congrArg (gaussianWeight 1) (Subsingleton.elim _ 0)).trans (by simp [gaussianWeight])
  simp [hgm]

end Examples

end Cslib.Crypto
