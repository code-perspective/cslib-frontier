/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure
import CslibFrontier.Languages.Electrical.Mismatch

/-!
# One-port measurement uncertainty after calibration

A calibrated one-port reflectometer (a vector network analyzer port is the usual instance) reads a
load `Γ` through its true error box `e` (`OnePortError.measure`), the reading is perturbed by
noise and drift, and the instrument corrects the perturbed reading `w` with an *estimate* `ê` of
the error box (`OnePortError.correct`). This file bounds the distance from the corrected value
`ê.correct w` to the true load `Γ`, exactly and with closed forms: through the residual error box,
from term-by-term errors of the estimate, and for OSL calibration with noisy readings.

## The residual error box

Correcting with `ê` the exact reading through `e` is again a one-port error box, the *residual*
box `residual e ê`, with residual directivity `(e.D - ê.D) / A`, source match
`e.S - ê.S e.R / A` and tracking `e.R ê.R / A²`, where `A = ê.R + ê.S (e.D - ê.D)`
(`correct_measure_eq_residual`, when `A ≠ 0` and the correction's denominator is nonzero; for
`A = 0` the composition has a pole at `Γ = 0` and is not a box). The usual uncertainty model
`|E.D| + |E.R - 1| |Γ| + |E.S| |Γ|²` is a first-order approximation of `E.measure Γ - Γ` for a
box `E`; the exact error is (`OnePortError.measure_sub_self`)

  `E.measure Γ - Γ = (E.D + (E.R - 1 - E.D E.S) Γ + E.S Γ²) / (1 - E.S Γ)`,

so (`OnePortError.norm_measure_sub_le`) with `|E.D| ≤ dD`, `|E.S| ≤ dS`, `|E.R - 1| ≤ dT`,
`|Γ| ≤ ρ` and `dS ρ < 1`:

  `|E.measure Γ - Γ| ≤ (dD + (dT + dD dS) ρ + dS ρ²) / (1 - dS ρ)`.

The second-order cross term `dD dS ρ` and the denominator are what the first-order model drops.
Applied to `E = residual e ê`, this bounds the error of a correction of an exact reading.

## From the error-box estimate

If instead the estimate `ê` is known to be within `δD`, `δS`, `δR` of the true box term by term,
the reading `w` is within `η` of the true reading `e.measure Γ`, `|Γ| ≤ ρ`, `|e.S| ≤ σ`,
`|ê.S| ≤ σ'` and `|e.R| ≥ τ > 0`, then (`norm_correct_sub_le`)

  `|ê.correct w - Γ| ≤ uncNum / (1 - uncLoss)`, where
  `uncNum = ((δD + η)(1 + σ' ρ) + δR ρ) (1 + σ ρ) / τ + δS ρ²`,
  `uncLoss = (δR + σ' (δD + η)) (1 + σ ρ) / τ + δS ρ`,

whenever `σ ρ < 1` (which keeps `1 - e.S Γ` away from `0`) and `uncLoss < 1`; the correction's
denominator is then nonzero. The three terms of `uncNum` are the directivity term (with the noise,
which enters exactly as a directivity error), the tracking term `∝ ρ` and the source-match term
`∝ ρ²`; `uncLoss` collects the second-order terms. `uncBound` and `uncCheck` evaluate the bound
over `ℚ` (`norm_correct_sub_le_uncBound`); `noiseBound` is the case `ê = e`, the move of the
corrected value under a reading perturbation alone.

## Chaining with OSL calibration

For an OSL-calibrated instrument the estimate is `oslSolve c m` for the standards' definitions
`c` and their *noisy* readings `m`. Noise on a standard's reading is a perturbation of the
standard: `e.correct (m i)` is a standard read exactly as `m i`, within `s i` of the true
standard `x i`. So the tolerances of `Enclosure` (`oslDisk_contains`) apply with `r + s`, at the
load `e.correct w` read exactly as `w`, which is within `t` of the true load. The
**measurement disk** `measDisk c m w r s t` has center the corrected value and radius
`oslRadius c (r + s) g + t` (`measDisk_contains`); with `s` and `t` given by `noiseBound`
(`norm_correct_sub_le_uncBound` with `ê = e`), the disk is certified from the definitions, the
readings, the tolerances, the noise levels and bounds `|e.S| ≤ σ`, `|e.R| ≥ τ` on the true box
only (`measDisk_contains_of_noise`). Drift between calibration and measurement is either a
perturbation of the readings (in `η`) or of the box (in `δD`, `δS`, `δR`); leakage into the
receiver is part of the directivity, and its drift is in `δD`.

## Main definitions

* `Cslib.Electrical.Reflectometer.OnePortError.residual`: the residual error box.
* `Cslib.Electrical.Reflectometer.corrErrNum`, `Cslib.Electrical.Reflectometer.corrErrDen`:
  numerator and denominator of the exact error of a corrected noisy reading.
* `Cslib.Electrical.Reflectometer.uncNum`, `Cslib.Electrical.Reflectometer.uncLoss`: numerator
  and second-order loss of the bound.
* `Cslib.Electrical.Reflectometer.uncBound`, `Cslib.Electrical.Reflectometer.uncCheck`,
  `Cslib.Electrical.Reflectometer.noiseBound`: rational evaluation.
* `Cslib.Electrical.Reflectometer.measDisk`: the certified disk of an OSL-corrected reading.

## Main results

* `Cslib.Electrical.Reflectometer.OnePortError.correct_measure_eq_residual`,
  `Cslib.Electrical.Reflectometer.OnePortError.measure_sub_self`,
  `Cslib.Electrical.Reflectometer.OnePortError.norm_measure_sub_le`: the residual-box model,
  exact.
* `Cslib.Electrical.Reflectometer.correct_sub_eq`,
  `Cslib.Electrical.Reflectometer.norm_correct_sub_le`,
  `Cslib.Electrical.Reflectometer.norm_correct_sub_le_uncBound`: the bound from an error-box
  estimate and a noisy reading.
* `Cslib.Electrical.Reflectometer.measDisk_contains`,
  `Cslib.Electrical.Reflectometer.measDisk_contains_of_noise`: OSL calibration with noisy
  readings of the standards and of the load.

## References

* Hewlett-Packard, *Applying Error Correction to Network Analyzer Measurements*, Application Note
  1287-3, publication 5965-7709E, 1997 (p. 4, "One-Port Calibration"), for the three-term error
  model. The residual box and the bounds are original.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.LinearAlgebra (toComplex)

/-! ## The residual error box -/

namespace OnePortError

section Field

variable {K : Type*} [Field K]

/-- The **residual error box** of correcting with `ê` what is read through `e`: with
`A = ê.R + ê.S (e.D - ê.D)`, residual directivity `(e.D - ê.D) / A`, source match
`e.S - ê.S e.R / A` and tracking `e.R ê.R / A²` (`correct_measure_eq_residual`). -/
@[expose] def residual (e ê : OnePortError K) : OnePortError K where
  D := (e.D - ê.D) / (ê.R + ê.S * (e.D - ê.D))
  S := e.S - ê.S * e.R / (ê.R + ê.S * (e.D - ê.D))
  R := e.R * ê.R / (ê.R + ê.S * (e.D - ê.D)) ^ 2

/-- **Correction of an exact reading is the residual box.** If `A = ê.R + ê.S (e.D - ê.D) ≠ 0`,
`1 - e.S Γ ≠ 0` and the correction of `e.measure Γ` has a nonzero denominator, then
`ê.correct (e.measure Γ) = (residual e ê).measure Γ`, with `1 - (residual e ê).S Γ ≠ 0`. -/
theorem correct_measure_eq_residual {e ê : OnePortError K} {Γ : K}
    (hA : ê.R + ê.S * (e.D - ê.D) ≠ 0) (hP : 1 - e.S * Γ ≠ 0)
    (hc : ê.R + ê.S * (e.measure Γ - ê.D) ≠ 0) :
    1 - (residual e ê).S * Γ ≠ 0 ∧ ê.correct (e.measure Γ) = (residual e ê).measure Γ := by
  have hP' : 1 - Γ * e.S ≠ 0 := by rwa [mul_comm]
  set A := ê.R + ê.S * (e.D - ê.D) with hAdef
  -- Both sides are `N / Q` with `N = e.D - ê.D + (e.R - (e.D - ê.D) e.S) Γ` and
  -- `Q = A - (e.S A - ê.S e.R) Γ`.
  have hnum : e.measure Γ - ê.D = (e.D - ê.D + (e.R - (e.D - ê.D) * e.S) * Γ) / (1 - e.S * Γ) := by
    rw [measure_eq]; field_simp; ring
  have hden : ê.R + ê.S * (e.measure Γ - ê.D) =
      (A - (e.S * A - ê.S * e.R) * Γ) / (1 - e.S * Γ) := by
    rw [measure_eq, hAdef]; field_simp; ring
  have hQ : A - (e.S * A - ê.S * e.R) * Γ ≠ 0 := by
    rw [hden] at hc; exact (div_ne_zero_iff.1 hc).1
  have h1 : 1 - (residual e ê).S * Γ = (A - (e.S * A - ê.S * e.R) * Γ) / A := by
    simp only [residual, ← hAdef]; field_simp
  refine ⟨by rw [h1]; exact div_ne_zero hQ hA, ?_⟩
  rw [correct_eq, hden, hnum, div_div_div_cancel_right₀ hP, measure_eq, h1, div_div_eq_mul_div,
    div_eq_iff hQ, add_mul, div_mul_cancel₀ _ hQ]
  simp only [residual, ← hAdef]
  field_simp
  rw [hAdef]
  ring

/-- **The exact residual error.** For any one-port error box `E`,
`E.measure Γ - Γ = (E.D + (E.R - 1 - E.D E.S) Γ + E.S Γ²) / (1 - E.S Γ)`. -/
theorem measure_sub_self (E : OnePortError K) {Γ : K} (hΓ : 1 - E.S * Γ ≠ 0) :
    E.measure Γ - Γ = (E.D + (E.R - 1 - E.D * E.S) * Γ + E.S * Γ ^ 2) / (1 - E.S * Γ) := by
  rw [measure_eq, eq_div_iff hΓ, sub_mul, add_mul, div_mul_cancel₀ _ hΓ]
  ring

end Field

/-- **The residual-error model, exact.** For a box `E` (e.g. `residual e ê`) with directivity
`|E.D| ≤ dD`, source match `|E.S| ≤ dS`, tracking `|E.R - 1| ≤ dT` and a load `|Γ| ≤ ρ` with
`dS ρ < 1`, `|E.measure Γ - Γ| ≤ (dD + (dT + dD dS) ρ + dS ρ²) / (1 - dS ρ)`. -/
theorem norm_measure_sub_le {𝕜 : Type*} [NormedField 𝕜] (E : OnePortError 𝕜) {Γ : 𝕜}
    {dD dS dT ρ : ℝ} (hD : ‖E.D‖ ≤ dD) (hS : ‖E.S‖ ≤ dS) (hT : ‖E.R - 1‖ ≤ dT) (hΓ : ‖Γ‖ ≤ ρ)
    (h1 : dS * ρ < 1) :
    ‖E.measure Γ - Γ‖ ≤ (dD + (dT + dD * dS) * ρ + dS * ρ ^ 2) / (1 - dS * ρ) := by
  have hP := (norm_one_sub_mul_mem hS hΓ).1
  have hP0 : 1 - E.S * Γ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hN : ‖E.D + (E.R - 1 - E.D * E.S) * Γ + E.S * Γ ^ 2‖ ≤
      dD + (dT + dD * dS) * ρ + dS * ρ ^ 2 :=
    norm_add_le_of_le (norm_add_le_of_le hD
      (norm_mul_le_of_le (norm_sub_le_of_le hT (norm_mul_le_of_le hD hS)) hΓ))
      (norm_mul_le_of_le hS (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hΓ 2))
  rw [measure_sub_self E hP0, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hN) hN (by linarith) hP

end OnePortError

/-! ## The bound from an error-box estimate -/

section Estimate

variable {F : Type*} [Field F]

/-- The numerator of the one-port uncertainty bound:
`((δD + η)(1 + σ' ρ) + δR ρ) (1 + σ ρ) / τ + δS ρ²`. -/
@[expose] def uncNum (δD δS δR η σ σ' τ ρ : F) : F :=
  ((δD + η) * (1 + σ' * ρ) + δR * ρ) * ((1 + σ * ρ) / τ) + δS * ρ ^ 2

/-- The second-order loss of the one-port uncertainty bound:
`(δR + σ' (δD + η)) (1 + σ ρ) / τ + δS ρ`. -/
@[expose] def uncLoss (δD δS δR η σ σ' τ ρ : F) : F :=
  (δR + σ' * (δD + η)) * ((1 + σ * ρ) / τ) + δS * ρ

variable {K : Type*} [Field K]

/-- The numerator of the error of a corrected noisy reading: with `P = (1 - e.S Γ) / e.R`,
`ε = (e.D - ê.D) + (w - e.measure Γ)` (directivity error plus noise), `b = ê.S - e.S`,
`c = ê.R - e.R`, it is `(ε (1 - ê.S Γ) - c Γ) P - b Γ²`. -/
@[expose] def corrErrNum (e ê : OnePortError K) (Γ w : K) : K :=
  ((e.D - ê.D + (w - e.measure Γ)) * (1 - ê.S * Γ) - (ê.R - e.R) * Γ) *
    ((1 - e.S * Γ) / e.R) - (ê.S - e.S) * Γ ^ 2

/-- The denominator of the error of a corrected noisy reading, `1 + (c + ê.S ε) P + b Γ` in the
notation of `corrErrNum`. -/
@[expose] def corrErrDen (e ê : OnePortError K) (Γ w : K) : K :=
  1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
    (ê.S - e.S) * Γ

/-- **The exact error of a corrected noisy reading.** With the true box `e` (`e.R ≠ 0`), the
estimate `ê` and the perturbed reading `w` of a load `Γ` (`1 - e.S Γ ≠ 0`), the correction's
denominator is `e.R / (1 - e.S Γ) · corrErrDen` and, when `corrErrDen ≠ 0`,
`ê.correct w - Γ = corrErrNum / corrErrDen`. -/
theorem correct_sub_eq {e ê : OnePortError K} {Γ w : K} (hR : e.R ≠ 0) (hP : 1 - e.S * Γ ≠ 0) :
    ê.R + ê.S * (w - ê.D) = e.R / (1 - e.S * Γ) * corrErrDen e ê Γ w ∧
      (corrErrDen e ê Γ w ≠ 0 → ê.correct w - Γ = corrErrNum e ê Γ w / corrErrDen e ê Γ w) := by
  have hm : e.measure Γ = e.D + e.R * Γ / (1 - e.S * Γ) := OnePortError.measure_eq e Γ
  have hP' : 1 - Γ * e.S ≠ 0 := by rwa [mul_comm]
  have hden : ê.R + ê.S * (w - ê.D) = e.R / (1 - e.S * Γ) * corrErrDen e ê Γ w := by
    rw [corrErrDen, hm]; field_simp; ring
  refine ⟨hden, fun hX => ?_⟩
  have hnum : w - ê.D = e.R / (1 - e.S * Γ) * (Γ * corrErrDen e ê Γ w + corrErrNum e ê Γ w) := by
    rw [corrErrDen, corrErrNum, hm]; field_simp; ring
  rw [OnePortError.correct_eq, hden, hnum, mul_div_mul_left _ _ (div_ne_zero hR hP), add_div,
    mul_div_cancel_right₀ _ hX, add_sub_cancel_left]

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **One-port uncertainty from an error-box estimate.** If the estimate `ê` is within `δD`,
`δS`, `δR` of the true box `e` term by term, the reading `w` is within `η` of the true reading
`e.measure Γ`, the load has `|Γ| ≤ ρ`, `|e.S| ≤ σ`, `|ê.S| ≤ σ'`, `|e.R| ≥ τ > 0`, `σ ρ < 1`
(which keeps `1 - e.S Γ ≠ 0`) and `uncLoss < 1`, then the correction of `w` has a nonzero
denominator and `|ê.correct w - Γ| ≤ uncNum / (1 - uncLoss)`. -/
theorem norm_correct_sub_le {e ê : OnePortError 𝕜} {Γ w : 𝕜} {δD δS δR η σ σ' τ ρ : ℝ}
    (hD : ‖ê.D - e.D‖ ≤ δD) (hS : ‖ê.S - e.S‖ ≤ δS) (hR : ‖ê.R - e.R‖ ≤ δR)
    (hw : ‖w - e.measure Γ‖ ≤ η) (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖e.S‖ ≤ σ) (hσ' : ‖ê.S‖ ≤ σ')
    (hτ : 0 < τ) (hτR : τ ≤ ‖e.R‖) (hσρ : σ * ρ < 1)
    (hloss : uncLoss δD δS δR η σ σ' τ ρ < 1) :
    ê.R + ê.S * (w - ê.D) ≠ 0 ∧
      ‖ê.correct w - Γ‖ ≤ uncNum δD δS δR η σ σ' τ ρ / (1 - uncLoss δD δS δR η σ σ' τ ρ) := by
  have hR0 : e.R ≠ 0 := norm_pos_iff.1 (hτ.trans_le hτR)
  obtain ⟨hPlo, hPhi⟩ := norm_one_sub_mul_mem hσ hΓ
  have hP0 : 1 - e.S * Γ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hPR : ‖(1 - e.S * Γ) / e.R‖ ≤ (1 + σ * ρ) / τ := by
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans hPhi) hPhi hτ hτR
  have hεb : ‖e.D - ê.D + (w - e.measure Γ)‖ ≤ δD + η :=
    norm_add_le_of_le (by rwa [norm_sub_rev]) hw
  -- The denominator.
  have hXlo : 1 - uncLoss δD δS δR η σ σ' τ ρ ≤ ‖corrErrDen e ê Γ w‖ := by
    have hc := norm_add_le_of_le
      (norm_mul_le_of_le (norm_add_le_of_le hR (norm_mul_le_of_le hσ' hεb)) hPR)
      (norm_mul_le_of_le hS hΓ)
    have h1 := norm_sub_norm_le (1 : 𝕜)
      (-((ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
        (ê.S - e.S) * Γ))
    rw [norm_one, norm_neg, sub_neg_eq_add, ← add_assoc] at h1
    rw [uncLoss, corrErrDen]
    linarith
  have hX0 : corrErrDen e ê Γ w ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨hden, hsub⟩ := correct_sub_eq (ê := ê) (w := w) hR0 hP0
  refine ⟨by rw [hden]; exact mul_ne_zero (div_ne_zero hR0 hP0) hX0, ?_⟩
  -- The numerator.
  have hY : ‖corrErrNum e ê Γ w‖ ≤ uncNum δD δS δR η σ σ' τ ρ :=
    norm_sub_le_of_le
      (norm_mul_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le hεb
        (norm_sub_le_of_le (by rw [norm_one] : ‖(1 : 𝕜)‖ ≤ 1) (norm_mul_le_of_le hσ' hΓ)))
        (norm_mul_le_of_le hR hΓ)) hPR)
      (norm_mul_le_of_le hS (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hΓ 2))
  rw [hsub hX0, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hY) hY (by linarith) hXlo

/-! ### Rational evaluation -/

/-- The one-port uncertainty bound `uncNum / (1 - uncLoss)` over `ℚ`. -/
@[expose] def uncBound (δD δS δR η σ σ' τ ρ : ℚ) : ℚ :=
  uncNum δD δS δR η σ σ' τ ρ / (1 - uncLoss δD δS δR η σ σ' τ ρ)

/-- The bound on the move of a corrected value under a reading perturbation `η` alone: the case
`ê = e` of `norm_correct_sub_le_uncBound`. -/
@[expose] def noiseBound (η σ τ ρ : ℚ) : ℚ := uncBound 0 0 0 η σ σ τ ρ

/-- The side conditions of `norm_correct_sub_le` that are not norms: `0 < τ`, `σ ρ < 1` and
`uncLoss < 1`. -/
@[expose] def uncCheck (δD δS δR η σ σ' τ ρ : ℚ) : Bool :=
  decide (0 < τ) && decide (σ * ρ < 1) && decide (uncLoss δD δS δR η σ σ' τ ρ < 1)

private theorem cast_uncNum (δD δS δR η σ σ' τ ρ : ℚ) :
    ((uncNum δD δS δR η σ σ' τ ρ : ℚ) : ℝ) = uncNum (δD : ℝ) δS δR η σ σ' τ ρ := by
  simp only [uncNum]; push_cast; ring

private theorem cast_uncLoss (δD δS δR η σ σ' τ ρ : ℚ) :
    ((uncLoss δD δS δR η σ σ' τ ρ : ℚ) : ℝ) = uncLoss (δD : ℝ) δS δR η σ σ' τ ρ := by
  simp only [uncLoss]; push_cast; ring

/-- **The rational evaluator is sound.** If `uncCheck` accepts rational parameters, the
hypotheses of `norm_correct_sub_le` on norms give `|ê.correct w - Γ| ≤ uncBound`. -/
theorem norm_correct_sub_le_uncBound {δD δS δR η σ σ' τ ρ : ℚ}
    (h : uncCheck δD δS δR η σ σ' τ ρ = true) {e ê : OnePortError 𝕜} {Γ w : 𝕜}
    (hD : ‖ê.D - e.D‖ ≤ δD) (hS : ‖ê.S - e.S‖ ≤ δS) (hR : ‖ê.R - e.R‖ ≤ δR)
    (hw : ‖w - e.measure Γ‖ ≤ η) (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖e.S‖ ≤ σ) (hσ' : ‖ê.S‖ ≤ σ')
    (hτR : τ ≤ ‖e.R‖) :
    ê.R + ê.S * (w - ê.D) ≠ 0 ∧ ‖ê.correct w - Γ‖ ≤ uncBound δD δS δR η σ σ' τ ρ := by
  simp only [uncCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hτ, hσρ⟩, hl⟩ := h
  have hl' : uncLoss (δD : ℝ) δS δR η σ σ' τ ρ < 1 := by
    rw [← cast_uncLoss]; exact_mod_cast hl
  obtain ⟨h0, hb⟩ := norm_correct_sub_le hD hS hR hw hΓ hσ hσ' (by exact_mod_cast hτ) hτR
    (by exact_mod_cast hσρ) hl'
  refine ⟨h0, hb.trans_eq ?_⟩
  rw [uncBound, Rat.cast_div, Rat.cast_sub, Rat.cast_one, cast_uncNum, cast_uncLoss]

end Estimate

/-! ## OSL calibration with noisy readings -/

section Disk

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

/-- The **measurement disk** of an OSL-corrected reading `w`: centered at the value corrected
with the OSL solve on the definitions `c` and the readings `m` of the standards, with radius
`oslRadius c (r + s) g + t`, for definition tolerances `r`, standard-reading noise radii `s`
and load-reading noise radius `t`. -/
@[expose] def measDisk (c m : Fin 3 → ℚi) (w : ℚi) (r s : Fin 3 → ℚ) (t : ℚ) : RatDisk :=
  ⟨(oslSolve c m).correct w, oslRadius c (r + s) ((oslSolve c m).correct w) + t⟩

/-- **The measurement disk is sound.** If `oslDiskCheck c m w (r + s)` accepts, then for every
error box `e` over `ℂ` with `e.R ≠ 0`, all true standards `xᵢ` within `rᵢ` of `cᵢ` and every
load `Γ`: if correcting the readings with the true box moves each `mᵢ` to within `sᵢ` of `xᵢ`
and `w` to within `t` of `Γ` (with nonzero denominators), the true load lies in
`measDisk c m w r s t`. -/
theorem measDisk_contains {c m : Fin 3 → ℚi} {w : ℚi} {r s : Fin 3 → ℚ} {t : ℚ}
    (h : oslDiskCheck c m w (r + s) = true) {e : OnePortError ℂ} {x : Fin 3 → ℂ} {Γ : ℂ}
    (hR : e.R ≠ 0) (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i)
    (hm : ∀ i, e.R + e.S * (toComplex (m i) - e.D) ≠ 0)
    (hs : ∀ i, ‖e.correct (toComplex (m i)) - x i‖ ≤ s i)
    (hw : e.R + e.S * (toComplex w - e.D) ≠ 0) (ht : ‖e.correct (toComplex w) - Γ‖ ≤ t) :
    (measDisk c m w r s t).Contains Γ := by
  have hd := oslDisk_contains h (e := e) (x := fun i => e.correct (toComplex (m i)))
    (z := e.correct (toComplex w))
    (fun i => by
      have := (norm_sub_le_norm_sub_add_norm_sub (e.correct (toComplex (m i)))
        (x i) (toComplex (c i))).trans (add_le_add (hs i) (hx i))
      simp only [Pi.add_apply, Rat.cast_add]
      linarith)
    (fun i => OnePortError.one_sub_S_mul_correct_ne_zero hR (hm i))
    (OnePortError.one_sub_S_mul_correct_ne_zero hR hw)
    (fun i => OnePortError.measure_correct hR (hm i)) (OnePortError.measure_correct hR hw)
  rw [RatDisk.contains_iff] at hd ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub Γ (e.correct (toComplex w))
    (toComplex (oslDisk c m w (r + s)).center)
  have ht' : ‖Γ - e.correct (toComplex w)‖ ≤ t := by rw [norm_sub_rev]; exact ht
  have h2 : ((measDisk c m w r s t).radius : ℝ) = t + (oslDisk c m w (r + s)).radius := by
    simp only [measDisk, oslDisk]; push_cast; ring
  rw [show (measDisk c m w r s t).center = (oslDisk c m w (r + s)).center from rfl, h2]
  linarith

/-- **Certified OSL measurement with noisy readings.** Standards within `rᵢ` of the definitions
`cᵢ` and a load `Γ`, all with `|·| ≤ ρ`, are read through an error box `e` with `|e.S| ≤ σ` and
`|e.R| ≥ τ`, the standards' readings `mᵢ` within `ηs` and the load's reading `w` within `ηw` of
the exact readings. If the checks accept, the true load lies in the measurement disk with noise
radii `noiseBound ηs σ τ ρ` and `noiseBound ηw σ τ ρ`. -/
theorem measDisk_contains_of_noise {c m : Fin 3 → ℚi} {w : ℚi} {r : Fin 3 → ℚ}
    {ηs ηw σ τ ρ : ℚ}
    (h : oslDiskCheck c m w (r + fun _ => noiseBound ηs σ τ ρ) = true)
    (hs : uncCheck 0 0 0 ηs σ σ τ ρ = true) (hw : uncCheck 0 0 0 ηw σ σ τ ρ = true)
    {e : OnePortError ℂ} {x : Fin 3 → ℂ} {Γ : ℂ} (hσ : ‖e.S‖ ≤ σ) (hτ : τ ≤ ‖e.R‖)
    (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i) (hxρ : ∀ i, ‖x i‖ ≤ ρ) (hΓ : ‖Γ‖ ≤ ρ)
    (hm : ∀ i, ‖toComplex (m i) - e.measure (x i)‖ ≤ ηs)
    (hwΓ : ‖toComplex w - e.measure Γ‖ ≤ ηw) :
    (measDisk c m w r (fun _ => noiseBound ηs σ τ ρ) (noiseBound ηw σ τ ρ)).Contains Γ := by
  have hτ0 : (0 : ℝ) < τ := by
    simp only [uncCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1
  have hR : e.R ≠ 0 := norm_pos_iff.1 (hτ0.trans_le hτ)
  have nb (i : Fin 3) := norm_correct_sub_le_uncBound hs (ê := e) (by simp) (by simp) (by simp)
    (hm i) (hxρ i) hσ hσ hτ
  have nw := norm_correct_sub_le_uncBound hw (ê := e) (by simp) (by simp) (by simp) hwΓ hΓ hσ hσ hτ
  exact measDisk_contains h hR hx (fun i => (nb i).1) (fun i => (nb i).2) nw.1 nw.2

/-! ### Clients

Synthetic values, not taken from a measurement or from any instrument. -/

/-- Residual errors of one percent on each term, a reading perturbation of `0.001`, `|S| ≤ 0.1`,
`|R| ≥ 0.9` and a passive load: the corrected value is within `0.04`. -/
private example : uncCheck (1 / 100) (1 / 100) (1 / 100) (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 =
      true ∧
    uncBound (1 / 100) (1 / 100) (1 / 100) (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 ≤ 1 / 25 := by
  decide +kernel

/-- A made-up error box with `|S| ≤ 0.1` and `|R| ≥ 0.9`. -/
private def box : OnePortError ℚi := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- Short `-1`, open `0.985 + 0.17 i`, load `0`. -/
private def defs : Fin 3 → ℚi := ![⟨-1, 0⟩, ⟨0.985, 0.17⟩, 0]

/-- A reading of the standards perturbed by `0.0007` in each, and of a device `0.3 - 0.45 i`
perturbed by `-0.0006 i`. -/
private def readings : Fin 3 → ℚi := fun i => box.measure (defs i) + ⟨0.0007, 0⟩

private def dutReading : ℚi := box.measure ⟨0.3, -0.45⟩ + ⟨0, -0.0006⟩

/-- With tolerances `0.005`, `0.01`, `0.02` on the standards and reading noise `0.001`, the checks
accept, the box satisfies the bounds, and the certified radius is at most `0.045`, of which the
load's reading noise contributes at most `0.0015`. -/
private example :
    oslDiskCheck defs readings dutReading
        (![0.005, 0.01, 0.02] + fun _ => noiseBound (1 / 1000) (1 / 10) (9 / 10) 1) = true ∧
      uncCheck 0 0 0 (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 = true ∧
      QuadraticAlgebra.norm box.S ≤ (1 / 10) ^ 2 ∧ (9 / 10) ^ 2 ≤ QuadraticAlgebra.norm box.R ∧
      noiseBound (1 / 1000) (1 / 10) (9 / 10) 1 ≤ 3 / 2000 ∧
      (measDisk defs readings dutReading ![0.005, 0.01, 0.02]
          (fun _ => noiseBound (1 / 1000) (1 / 10) (9 / 10) 1)
          (noiseBound (1 / 1000) (1 / 10) (9 / 10) 1)).radius ≤ 9 / 200 := by
  decide +kernel

end Disk

end Cslib.Electrical.Reflectometer
