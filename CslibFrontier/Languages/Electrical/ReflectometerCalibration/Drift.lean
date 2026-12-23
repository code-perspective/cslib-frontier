/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Uncertainty

/-!
# Drift, temperature and connector repeatability as declared inputs

A calibration identifies the error box `e₀` of a one-port reflectometer at the time and
temperature `T₀` of the calibration. By the time a device is measured the box has become `E T`:
it has drifted (to `E T₀`, at the calibration temperature) and the temperature has moved to `T`.
The device is reconnected, which moves its reading (connector repeatability), and the reading is
noisy. The instrument still corrects with `e₀`. This file takes each of these effects as a
declared input (`DriftInputs`) and bounds the corrected value with the contribution of each
input separated.

## The declared inputs

`DriftInputs` records, as rationals:

* `dD`, `dS`, `dR`: the drift of each error term between calibration and measurement, at the
  calibration temperature: `|(E T₀).D - e₀.D| ≤ dD`, and so on;
* `kD`, `kS`, `kR`, `dT`: the temperature coefficient of each term and a bound on the
  temperature difference: `|(E T).D - (E T₀).D| ≤ kD |T - T₀|` and `|T - T₀| ≤ dT`;
* `rep`: the connector repeatability of the device, as a perturbation of its reading;
* `repStd`: the connector repeatability of the standards, as a tolerance on each standard;
* `noise`: the reading noise.

`DriftInputs.BoxDrift` states the first two items for a box `e₀` and a temperature-indexed box
`E`. Where the inputs come from (a drift test, a data sheet, a thermal model) is outside this file;
they are hypotheses of every statement.

## The separated bound

Correcting with `e₀` a reading through `E T` is the case `ê = e₀`, `e = E T` of
`norm_correct_sub_le_uncBound`, with term errors `dD + kD dT` (and so on) and reading
perturbation `rep + noise`. Its numerator `uncNum` and loss `uncLoss` are linear in the term
errors and the perturbation, so they split by source: `DriftInputs.num` and `DriftInputs.loss`
are each a sum of four `uncNum` (resp. `uncLoss`) terms, for drift, temperature, repeatability
and noise, and

  `u = (u_drift + u_temp + u_rep + u_noise) / (1 - (l_drift + l_temp + l_rep + l_noise))`

(`DriftInputs.bound`; `DriftInputs.norm_correct_sub_le_bound`). For an OSL calibration
(`measDisk`) the standards' connector repeatability adds to their definition tolerances and
their reading noise enters through `noiseBound`, as in `measDisk_contains_of_noise`, so the
radius of the certified disk is `oslRadius c (r + repStd + noiseBound noise) g + u`
(`DriftInputs.measDisk_contains`). A checked witness with nonzero drift and temperature change
is in `CslibFrontierTests.ReflectometerCalibration`.

## Main definitions

* `Cslib.Electrical.Reflectometer.DriftInputs`: the declared inputs.
* `Cslib.Electrical.Reflectometer.DriftInputs.BoxDrift`: the box drift and temperature
  hypotheses.
* `Cslib.Electrical.Reflectometer.DriftInputs.num`,
  `Cslib.Electrical.Reflectometer.DriftInputs.loss`,
  `Cslib.Electrical.Reflectometer.DriftInputs.bound`,
  `Cslib.Electrical.Reflectometer.DriftInputs.check`: the separated bound over `ℚ`.

## Main results

* `Cslib.Electrical.Reflectometer.DriftInputs.norm_correct_sub_le_bound`: the corrected value is
  within `DriftInputs.bound` of the true load.
* `Cslib.Electrical.Reflectometer.DriftInputs.measDisk_contains`: chained with OSL calibration
  with noisy, repeatability-limited readings of the standards.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.LinearAlgebra (toComplex)

/-- **Declared drift, temperature, repeatability and noise inputs** of a one-port measurement
after calibration (see the module docstring for the meaning of each field). -/
structure DriftInputs where
  /-- Drift of the directivity between calibration and measurement, at the calibration
  temperature. -/
  dD : ℚ
  /-- Drift of the source match, at the calibration temperature. -/
  dS : ℚ
  /-- Drift of the reflection tracking, at the calibration temperature. -/
  dR : ℚ
  /-- Temperature coefficient of the directivity, per unit of temperature. -/
  kD : ℚ
  /-- Temperature coefficient of the source match. -/
  kS : ℚ
  /-- Temperature coefficient of the reflection tracking. -/
  kR : ℚ
  /-- Bound on the temperature difference between calibration and measurement. -/
  dT : ℚ
  /-- Connector repeatability of the device, as a perturbation of its reading. -/
  rep : ℚ
  /-- Connector repeatability of the standards, as a tolerance on each standard. -/
  repStd : ℚ
  /-- Reading noise, of the standards and of the device. -/
  noise : ℚ

namespace DriftInputs

/-- The box `E T` at measurement temperature `T` has drifted from the calibrated box `e₀` within
the declared inputs: term by term within `dD`, `dS`, `dR` at the calibration temperature `T₀`,
then within the temperature coefficients times `|T - T₀| ≤ dT`. -/
structure BoxDrift {𝕜 : Type*} [NormedField 𝕜] (d : DriftInputs) (e₀ : OnePortError 𝕜)
    (E : ℝ → OnePortError 𝕜) (T₀ T : ℝ) : Prop where
  /-- Drift of the directivity at the calibration temperature. -/
  driftD : ‖(E T₀).D - e₀.D‖ ≤ d.dD
  /-- Drift of the source match at the calibration temperature. -/
  driftS : ‖(E T₀).S - e₀.S‖ ≤ d.dS
  /-- Drift of the reflection tracking at the calibration temperature. -/
  driftR : ‖(E T₀).R - e₀.R‖ ≤ d.dR
  /-- Temperature dependence of the directivity. -/
  tempD : ‖(E T).D - (E T₀).D‖ ≤ d.kD * |T - T₀|
  /-- Temperature dependence of the source match. -/
  tempS : ‖(E T).S - (E T₀).S‖ ≤ d.kS * |T - T₀|
  /-- Temperature dependence of the reflection tracking. -/
  tempR : ‖(E T).R - (E T₀).R‖ ≤ d.kR * |T - T₀|
  /-- The temperature difference is within `dT`. -/
  temp : |T - T₀| ≤ d.dT

variable (d : DriftInputs)

/-- The numerator of the bound, separated by source: drift, temperature, device repeatability and
reading noise, each its `uncNum` term for `|S| ≤ σ`, `|R| ≥ τ`, `|Γ| ≤ ρ`. -/
@[expose] def num (σ τ ρ : ℚ) : ℚ :=
  uncNum d.dD d.dS d.dR 0 σ σ τ ρ + uncNum (d.kD * d.dT) (d.kS * d.dT) (d.kR * d.dT) 0 σ σ τ ρ +
    uncNum 0 0 0 d.rep σ σ τ ρ + uncNum 0 0 0 d.noise σ σ τ ρ

/-- The second-order loss of the bound, separated by source as in `num`. -/
@[expose] def loss (σ τ ρ : ℚ) : ℚ :=
  uncLoss d.dD d.dS d.dR 0 σ σ τ ρ + uncLoss (d.kD * d.dT) (d.kS * d.dT) (d.kR * d.dT) 0 σ σ τ ρ +
    uncLoss 0 0 0 d.rep σ σ τ ρ + uncLoss 0 0 0 d.noise σ σ τ ρ

/-- The bound `num / (1 - loss)` on the corrected value (`norm_correct_sub_le_bound`). -/
@[expose] def bound (σ τ ρ : ℚ) : ℚ := d.num σ τ ρ / (1 - d.loss σ τ ρ)

/-- The side conditions for the device bound: nonnegative temperature coefficients and `uncCheck`
for the combined drift, temperature, repeatability and noise inputs. -/
@[expose] def check (σ τ ρ : ℚ) : Bool :=
  decide (0 ≤ d.kD) && decide (0 ≤ d.kS) && decide (0 ≤ d.kR) &&
    uncCheck (d.dD + d.kD * d.dT) (d.dS + d.kS * d.dT) (d.dR + d.kR * d.dT) (d.rep + d.noise)
      σ σ τ ρ

/-- The separated bound is the one-port bound for the combined inputs. -/
private theorem bound_eq (σ τ ρ : ℚ) :
    d.bound σ τ ρ = uncBound (d.dD + d.kD * d.dT) (d.dS + d.kS * d.dT) (d.dR + d.kR * d.dT)
      (d.rep + d.noise) σ σ τ ρ := by
  rw [bound, uncBound, num, loss]
  simp only [uncNum, uncLoss]
  ring

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **Drift, temperature, repeatability and noise, separated.** If the box `E T` at measurement
has drifted from the calibrated box `e₀` within the declared inputs (`BoxDrift`), the device's
reading `v` is within `rep` of the exact reading `(E T).measure Γ`, the noisy reading `w` is
within `noise` of `v`, `|Γ| ≤ ρ`, `|e₀.S| ≤ σ`, `|(E T).S| ≤ σ`, `|(E T).R| ≥ τ` and `check`
accepts, then correcting `w` with `e₀` has a nonzero denominator and
`|e₀.correct w - Γ| ≤ bound`. -/
theorem norm_correct_sub_le_bound {σ τ ρ : ℚ} (h : d.check σ τ ρ = true)
    {e₀ : OnePortError 𝕜} {E : ℝ → OnePortError 𝕜} {T₀ T : ℝ} (hE : d.BoxDrift e₀ E T₀ T)
    {Γ v w : 𝕜} (hv : ‖v - (E T).measure Γ‖ ≤ d.rep) (hw : ‖w - v‖ ≤ d.noise)
    (hΓ : ‖Γ‖ ≤ ρ) (hσ₀ : ‖e₀.S‖ ≤ σ) (hσ : ‖(E T).S‖ ≤ σ) (hτ : τ ≤ ‖(E T).R‖) :
    e₀.R + e₀.S * (w - e₀.D) ≠ 0 ∧ ‖e₀.correct w - Γ‖ ≤ d.bound σ τ ρ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hkD, hkS⟩, hkR⟩, hu⟩ := h
  -- Each term: drift at `T₀`, then the temperature move.
  have term {a b c : 𝕜} {x k : ℚ} (h1 : ‖b - a‖ ≤ x) (h2 : ‖c - b‖ ≤ k * |T - T₀|)
      (hk : 0 ≤ k) : ‖a - c‖ ≤ ((x + k * d.dT : ℚ) : ℝ) := by
    have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : (k : ℝ) * |T - T₀| ≤ k * d.dT := mul_le_mul_of_nonneg_left hE.temp hk'
    have h4 := norm_add_le_of_le h1 h2
    rw [sub_add_sub_cancel'] at h4
    rw [norm_sub_rev]
    push_cast
    linarith
  have hη : ‖w - (E T).measure Γ‖ ≤ ((d.rep + d.noise : ℚ) : ℝ) := by
    have := norm_sub_le_norm_sub_add_norm_sub w v ((E T).measure Γ)
    push_cast
    linarith
  obtain ⟨h0, hb⟩ := norm_correct_sub_le_uncBound hu (term hE.driftD hE.tempD hkD)
    (term hE.driftS hE.tempS hkS) (term hE.driftR hE.tempR hkR) hη hΓ hσ hσ₀ hτ
  exact ⟨h0, hb.trans_eq (by rw [bound_eq])⟩

section Disk

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

/-- **Certified OSL measurement under drift, temperature and repeatability.** The standards are
within `rᵢ` of their definitions `cᵢ`; as connected they are `x' i`, within `repStd` of `x i`,
and read through the calibration-time box `e₀` within `noise`. The device `Γ` is read later
through `E T` as in `norm_correct_sub_le_bound`. If `check`, the standards' noise check `hs`, and
`oslDiskCheck` accept, `Γ` lies in the measurement disk with tolerances `r + repStd`, standard
noise radius `noiseBound noise` and load radius `bound`. -/
theorem measDisk_contains {σ τ ρ : ℚ} (h : d.check σ τ ρ = true)
    (hs : uncCheck 0 0 0 d.noise σ σ τ ρ = true) {c m : Fin 3 → ℚi} {w : ℚi} {r : Fin 3 → ℚ}
    (hosl : oslDiskCheck c m w ((r + fun _ => d.repStd) + fun _ => noiseBound d.noise σ τ ρ) =
      true)
    {e₀ : OnePortError ℂ} {x x' : Fin 3 → ℂ} (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i)
    (hx' : ∀ i, ‖x' i - x i‖ ≤ d.repStd) (hxρ : ∀ i, ‖x' i‖ ≤ ρ)
    (hm : ∀ i, ‖toComplex (m i) - e₀.measure (x' i)‖ ≤ d.noise) (hσ₀ : ‖e₀.S‖ ≤ σ)
    (hτ₀ : τ ≤ ‖e₀.R‖) {E : ℝ → OnePortError ℂ} {T₀ T : ℝ} (hE : d.BoxDrift e₀ E T₀ T)
    {Γ v : ℂ} (hv : ‖v - (E T).measure Γ‖ ≤ d.rep) (hw : ‖toComplex w - v‖ ≤ d.noise)
    (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖(E T).S‖ ≤ σ) (hτ : τ ≤ ‖(E T).R‖) :
    (measDisk c m w (r + fun _ => d.repStd) (fun _ => noiseBound d.noise σ τ ρ)
      (d.bound σ τ ρ)).Contains Γ := by
  have hτ0 : (0 : ℝ) < τ := by
    simp only [uncCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1
  have nb (i : Fin 3) := norm_correct_sub_le_uncBound hs (ê := e₀) (by simp) (by simp)
    (by simp) (hm i) (hxρ i) hσ₀ hσ₀ hτ₀
  obtain ⟨h0, hb⟩ := d.norm_correct_sub_le_bound h hE hv hw hΓ hσ₀ hσ hτ
  refine Reflectometer.measDisk_contains hosl (norm_pos_iff.1 (hτ0.trans_le hτ₀)) (fun i => ?_)
    (fun i => (nb i).1) (fun i => (nb i).2) h0 hb
  have := norm_sub_le_norm_sub_add_norm_sub (x' i) (x i) (toComplex (c i))
  simp only [Pi.add_apply, Rat.cast_add]
  linarith [hx i, hx' i]

end Disk

end DriftInputs

end Cslib.Electrical.Reflectometer
