/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.ReflectometerCalibration
import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Drift
import Mathlib.Tactic.Linarith

/-! # Exact reflectometer calibration over the Gaussian rationals

Tests of `CslibFrontier.Languages.Electrical.ReflectometerCalibration` at one frequency, with
every value an exact Gaussian rational (Mathlib's `QuadraticAlgebra` over the rationals with
`i² = -1`).

## The data

All error terms, standards and devices below are constructed for this test, with magnitudes
typical of a low-cost two-port VNA after its internal normalization (directivity and match a few
percent, tracking near one with some phase). They are not measurements and are not taken from
LibreVNA or any other file. The raw measurements are generated from them by the model.

## The checks

* `osl_exact`: the OSL solve recovers the one-port error terms of both ports, for ideal
  standards and for non-ideal (but exactly known) ones.
* `solt_exact`, `correct_exact`: the SOLT solve with a lossy, slightly mismatched through
  recovers all twelve terms, and the correction returns an asymmetric, non-reciprocal device.
  `solt_flush_exact` does the same with a flush through.
* `soltRegular`, `regular_dut`: the hypotheses `SOLTRegular` and `TwoPortError.Regular` hold
  for these data, so the general theorems apply to them.
* `measure_eq_star`: the 12-term model agrees with the cascade of error box, device and
  receiver by the star product of `Cslib.Electrical.TwoPort.star`.
* `soltNoRx_wrong`: with a receiver match that is not zero, the solve without receiver match
  returns wrong terms and a wrong corrected device (`soltNoRx_measure_eq_iff`).
* `osl_error_exact`: with wrong definitions of the open and the load, the corrected value of a
  load is the same through two different error boxes and equals `z + oslErrNum / oslErrDen`
  (`correct_oslSolve_sub`).
* `osl_error_illConditioned`: definition errors of the same size cause a corrected-value error
  more than ten times larger when two standards are defined close together.
* `oslDenom_singular`, `oslMobius_singular`: pairwise distinct definitions `1, 2, 3` read as
  `6, 3, 2` (the Möbius map `x ↦ 6 / x`, which takes `0` to `∞` and so is no finite error box)
  make the OSL system singular, `oslDenom = 0`, while the Cramer matrix has determinant `-24`;
  the projective solve `oslMobius` still takes the readings back to the definitions.
* `drift_boxDrift`, `drift_checks`, `drift_measDisk`: a `DriftInputs.BoxDrift` witness over
  `port1`, `trueStd` and `load` with `T ≠ T₀` (`22 ≠ 20`), nonzero drift at `T₀`, and nonzero
  temperature change from `T₀` to `T`, exercising `DriftInputs.norm_correct_sub_le_bound` and
  `DriftInputs.measDisk_contains`.

Every check is by `decide +kernel` (equalities of error terms field by field; a determinant
after its closed form `det_oslMatrix`), except that `oslMobius_singular` applies
`oslMobius_smul_coe` to kernel-checked distinctness; the whole
file takes about `7 s` on one thread.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ReflectometerCalibration

open Cslib.Electrical Cslib.Electrical.Reflectometer

/-- The Gaussian rationals, with `i² = -1`. -/
abbrev QI := QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

/-- The one-port error terms of port 1. -/
def port1 : OnePortError QI := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- The one-port error terms of port 2. -/
def port2 : OnePortError QI := ⟨⟨-0.018, 0.027⟩, ⟨-0.05, 0.07⟩, ⟨0.88, 0.17⟩⟩

/-- The twelve error terms. -/
def errs : TwoPortError QI :=
  ⟨![port1, port2], ![⟨0.06, -0.025⟩, ⟨-0.04, 0.035⟩], ![⟨0.83, 0.24⟩, ⟨0.86, -0.19⟩],
    ![⟨0.0004, 0.0002⟩, ⟨-0.0003, 0.0001⟩]⟩

/-- Ideal short, open and load. -/
def ideal : Fin 3 → QI := ![⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]

/-- Non-ideal short, open and load with exactly known reflection coefficients. -/
def nonIdeal : Fin 3 → QI := ![⟨-0.995, -0.06⟩, ⟨0.99, 0.08⟩, ⟨0.012, -0.004⟩]

/-- A lossy, slightly mismatched through. -/
def thru : Matrix (Fin 2) (Fin 2) QI :=
  !![⟨0.012, 0.018⟩, ⟨0.93, -0.27⟩; ⟨0.93, -0.27⟩, ⟨0.015, -0.01⟩]

/-- The flush through. -/
def flush : Matrix (Fin 2) (Fin 2) QI := !![0, 1; 1, 0]

/-- An asymmetric, non-reciprocal device (an amplifier stage). -/
def dut : Matrix (Fin 2) (Fin 2) QI :=
  !![⟨0.21, -0.33⟩, ⟨0.04, 0.015⟩; ⟨2.6, 1.9⟩, ⟨-0.12, 0.28⟩]

/-- The raw measurements of three standards at each port. -/
def reflMeas (c : Fin 3 → QI) : Fin 2 → Fin 3 → QI := fun i k => (errs.port i).measure (c k)

/-- The OSL solve recovers both ports' terms, for ideal and non-ideal standards; the solves are
nonsingular. -/
theorem osl_exact :
    oslDenom ideal (reflMeas ideal 0) ≠ 0 ∧ oslSolve ideal (reflMeas ideal 0) = port1 ∧
      oslSolve ideal (reflMeas ideal 1) = port2 ∧
      oslSolve nonIdeal (reflMeas nonIdeal 0) = port1 ∧
      oslSolve nonIdeal (reflMeas nonIdeal 1) = port2 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩ <;> ext <;> decide +kernel

/-- The SOLT solve with the lossy through recovers all twelve terms. -/
theorem solt_exact :
    solt (fun _ => nonIdeal) (reflMeas nonIdeal) thru (errs.measure thru) errs.I = errs := by
  apply TwoPortError.ext <;> funext i <;> fin_cases i <;> ext <;> decide +kernel

/-- The SOLT solve with a flush through and ideal standards recovers all twelve terms. -/
theorem solt_flush_exact :
    solt (fun _ => ideal) (reflMeas ideal) flush (errs.measure flush) errs.I = errs := by
  apply TwoPortError.ext <;> funext i <;> fin_cases i <;> ext <;> decide +kernel

/-- The correction with the solved terms returns the device, and its incident-wave matrix is
invertible. -/
theorem correct_exact :
    (errs.incident (errs.measure dut)).det ≠ 0 ∧
      (solt (fun _ => nonIdeal) (reflMeas nonIdeal) thru (errs.measure thru) errs.I).correct
        (errs.measure dut) = dut := by
  decide +kernel

/-- The hypotheses of exact SOLT recovery hold for these terms, standards and through. -/
theorem soltRegular : SOLTRegular errs (fun _ => nonIdeal) thru :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The model is regular at the device. -/
theorem regular_dut : errs.Regular dut :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `correct_exact` again, now from `correct_solt_measure` and the two regularity checks. -/
example :
    (solt (fun _ => nonIdeal) (reflMeas nonIdeal) thru (errs.measure thru) errs.I).correct
      (errs.measure dut) = dut :=
  correct_solt_measure soltRegular regular_dut correct_exact.1

/-- The forward path of the experiment driving port `i`: the port's error box, the device seen
from port `i`, and the receiver (match `L i`, tracking `T i`), cascaded by the star product. -/
def path (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) QI) : Matrix (Fin 2) (Fin 2) QI :=
  TwoPort.star (TwoPort.star (errs.port i).box (orient i A)) !![errs.L i, 0; errs.T i, 0]

/-- The 12-term model agrees with the flow graph as a cascade (Redheffer star product) of error
box, device and receiver, in both directions. -/
theorem measure_eq_star :
    ∀ i : Fin 2, errs.measure dut i i = path i dut 0 0 ∧
      errs.measure dut i.rev i = errs.I i + path i dut 1 0 := by
  decide +kernel

/-- With a receiver match that is not zero, the solve without receiver match is wrong, and so is
its corrected device. -/
theorem soltNoRx_wrong :
    soltNoRx (fun _ => nonIdeal) (reflMeas nonIdeal) thru (errs.measure thru) errs.I ≠ errs ∧
      (soltNoRx (fun _ => nonIdeal) (reflMeas nonIdeal) thru (errs.measure thru) errs.I).correct
        (errs.measure dut) ≠ dut := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  have hL := congrArg TwoPortError.L h
  revert hL
  decide +kernel

/-- A second, quite different one-port error box. -/
def otherBox : OnePortError QI := ⟨⟨-0.2, 0.15⟩, ⟨0.3, -0.25⟩, ⟨0.5, 0.6⟩⟩

/-- The true short, open and load: the open has a fringing phase and the load a small
reflection. -/
def trueStd : Fin 3 → QI := ![⟨-1, 0⟩, ⟨0.985, 0.17⟩, ⟨0.02, 0.015⟩]

/-- The device's true reflection coefficient. -/
def load : QI := ⟨0.3, -0.45⟩

/-- The value corrected through the box `e`, with standards defined as `c'`. -/
def corrected (e : OnePortError QI) (c' : Fin 3 → QI) (z : QI) : QI :=
  (oslSolve c' fun i => e.measure (trueStd i)).correct (e.measure z)

/-- With the ideal definitions (wrong for the open and the load), the corrected value is the
same through both error boxes, is not the true value, and is `z + oslErrNum / oslErrDen`. -/
theorem osl_error_exact :
    corrected port1 ideal load = corrected otherBox ideal load ∧
      corrected port1 ideal load ≠ load ∧
      corrected port1 ideal load - load =
        oslErrNum trueStd (ideal - trueStd) load / oslErrDen trueStd (ideal - trueStd) load := by
  decide +kernel

/-- The squared modulus of a Gaussian rational. -/
def normSq (q : QI) : ℚ := q.re * q.re + q.im * q.im

/-- Short and open nearly coincide (as at a frequency where the open's offset delay turns it by
almost half a turn): `-1` and `-0.96 + 0.28 i`. -/
def badTrue : Fin 3 → QI := ![⟨-1, 0⟩, ⟨-0.96, 0.28⟩, ⟨0.02, 0.015⟩]

/-- The same definition errors as `ideal` against `trueStd`, applied to `badTrue`. -/
def badDef : Fin 3 → QI := badTrue + (ideal - trueStd)

/-- An ill-conditioned standard set: with the same definition errors, the corrected value of
`load` is off by more than ten times as much as with well-separated standards. -/
theorem osl_error_illConditioned :
    100 * normSq (corrected port1 ideal load - load) <
      normSq ((oslSolve badDef fun i => port1.measure (badTrue i)).correct
        (port1.measure load) - load) := by
  decide +kernel

/-- Pairwise distinct definitions. -/
def singularDefs : Fin 3 → ℚ := ![1, 2, 3]

/-- Their readings through the Möbius map `x ↦ 6 / x`, which takes `0` to `∞`. -/
def singularMeas : Fin 3 → ℚ := ![6, 3, 2]

/-- **The OSL system is singular on distinct data**: `oslDenom = 0`, while the Cramer matrix is
nonsingular, with determinant `-24`. -/
theorem oslDenom_singular :
    oslDenom singularDefs singularMeas = 0 ∧ (oslMatrix singularDefs singularMeas).det = -24 := by
  rw [det_oslMatrix]
  decide +kernel

open scoped OnePoint in
/-- **The projective solve still recovers the definitions** from the readings when
`oslDenom = 0`. -/
theorem oslMobius_singular (i : Fin 3) :
    oslMobius singularDefs singularMeas • (singularMeas i : OnePoint ℚ) = singularDefs i :=
  oslMobius_smul_coe (by decide +kernel) (by decide +kernel) i

/-! ### Drift, temperature and repeatability witness -/

open Cslib.LinearAlgebra (toComplex toComplex_apply normSq_toComplex)

/-- Declared drift (`0.001`), temperature coefficients (`0.0001` over `ΔT ≤ 2`), device
repeatability (`0.0005`), standards' repeatability (`0.002`) and noise (`0.001`). -/
def driftInputs : DriftInputs :=
  ⟨1 / 1000, 1 / 1000, 1 / 1000, 1 / 10000, 1 / 10000, 1 / 10000, 2, 1 / 2000, 1 / 500, 1 / 1000⟩

/-- `port1` embedded into `ℂ`. -/
noncomputable def port1C : OnePortError ℂ :=
  ⟨toComplex port1.D, toComplex port1.S, toComplex port1.R⟩

/-- `port1` after nonzero drift at the calibration temperature `T₀ = 20`. -/
def driftPort1 : OnePortError QI :=
  ⟨port1.D + ⟨6 / 10000, 0⟩, port1.S - ⟨5 / 10000, 0⟩, port1.R + ⟨7 / 10000, 0⟩⟩

/-- `driftPort1` after a nonzero temperature shift from `T₀ = 20` to `T = 22`. -/
def driftedPort1 : OnePortError QI :=
  ⟨driftPort1.D + ⟨16 / 100000, 0⟩, driftPort1.S + ⟨12 / 100000, 0⟩,
    driftPort1.R - ⟨18 / 100000, 0⟩⟩

/-- Temperature-indexed error box matching `driftPort1` at `T₀ = 20` and `driftedPort1` at
`T = 22`. -/
noncomputable def driftBox (t : ℝ) : OnePortError ℂ :=
  ⟨toComplex driftPort1.D + (8 / 100000 : ℂ) * (t - 20),
    toComplex driftPort1.S + (6 / 100000 : ℂ) * (t - 20),
    toComplex driftPort1.R - (9 / 100000 : ℂ) * (t - 20)⟩

/-- Standards' readings through `port1` perturbed by `0.0007`. -/
def driftStdMeas : Fin 3 → QI := fun i => port1.measure (trueStd i) + ⟨7 / 10000, 0⟩

/-- Reading of `load` through `driftedPort1`, perturbed by repeatability `0.0003` and noise
`-0.0009 i`. -/
def driftDutMeas : QI := driftedPort1.measure load + ⟨3 / 10000, -9 / 10000⟩

private theorem toComplex_mk (a b : ℚ) :
    toComplex (⟨a, b⟩ : QI) = (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [toComplex_apply]; norm_cast

/-- A `BoxDrift` witness with `T = 22 ≠ 20 = T₀`, nonzero drift at `T₀`, and nonzero temperature
shift from `T₀` to `T`. -/
theorem drift_boxDrift :
    driftInputs.BoxDrift port1C driftBox 20 22 ∧
      (22 : ℝ) ≠ 20 ∧ driftBox 20 ≠ port1C ∧ driftBox 22 ≠ driftBox 20 := by
  have hD0 : (driftBox 20).D - port1C.D = (6 / 10000 : ℂ) := by
    simp only [driftBox, port1C, driftPort1, map_add, toComplex_mk]; push_cast; ring
  have hS0 : (driftBox 20).S - port1C.S = (-5 / 10000 : ℂ) := by
    simp only [driftBox, port1C, driftPort1, map_sub, toComplex_mk]; push_cast; ring
  have hR0 : (driftBox 20).R - port1C.R = (7 / 10000 : ℂ) := by
    simp only [driftBox, port1C, driftPort1, map_add, toComplex_mk]; push_cast; ring
  have hDT : (driftBox 22).D - (driftBox 20).D = (16 / 100000 : ℂ) := by
    simp [driftBox]; ring
  have hST : (driftBox 22).S - (driftBox 20).S = (12 / 100000 : ℂ) := by
    simp [driftBox]; ring
  have hRT : (driftBox 22).R - (driftBox 20).R = (-18 / 100000 : ℂ) := by
    simp [driftBox]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num, ?_, ?_⟩
  · rw [hD0]; norm_num [driftInputs]
  · rw [hS0]; norm_num [driftInputs]
  · rw [hR0]; norm_num [driftInputs]
  · rw [hDT]; norm_num [driftInputs]
  · rw [hST]; norm_num [driftInputs]
  · rw [hRT]; norm_num [driftInputs]
  · norm_num [driftInputs]
  · intro h; have := congrArg OnePortError.D h; rw [sub_eq_zero.2 this] at hD0; norm_num at hD0
  · intro h; have := congrArg OnePortError.D h; rw [sub_eq_zero.2 this] at hDT; norm_num at hDT

/-- Kernel-checked Boolean guards and rational uncertainty bounds for the drift fixture. -/
theorem drift_checks :
    driftInputs.check (1 / 10) (9 / 10) 1 = true ∧
      uncCheck 0 0 0 driftInputs.noise (1 / 10) (1 / 10) (9 / 10) 1 = true ∧
      oslDiskCheck trueStd driftStdMeas driftDutMeas
        ((![0.005, 0.01, 0.02] + fun _ => driftInputs.repStd) +
          fun _ => noiseBound driftInputs.noise (1 / 10) (9 / 10) 1) = true ∧
      driftInputs.bound (1 / 10) (9 / 10) 1 ≤ 13 / 2000 ∧
      uncNum driftInputs.dD driftInputs.dS driftInputs.dR 0 (1 / 10) (1 / 10) (9 / 10) 1 ≤
        9 / 2500 ∧
      (measDisk trueStd driftStdMeas driftDutMeas
          (![0.005, 0.01, 0.02] + fun _ => driftInputs.repStd)
          (fun _ => noiseBound driftInputs.noise (1 / 10) (9 / 10) 1)
          (driftInputs.bound (1 / 10) (9 / 10) 1)).radius ≤ 9 / 200 := by
  decide +kernel

private theorem norm_toComplex_le {q : QI} {r : ℚ} (hr : 0 ≤ r)
    (h : QuadraticAlgebra.norm q ≤ r ^ 2) : ‖toComplex q‖ ≤ (r : ℝ) := by
  have h1 : ‖toComplex q‖ ^ 2 ≤ ((r : ℝ) ^ 2) := by
    rw [Complex.sq_norm, normSq_toComplex]; exact_mod_cast h
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [norm_nonneg (toComplex q)]

private theorem le_norm_toComplex {q : QI} {r : ℚ} (hr : 0 ≤ r)
    (h : r ^ 2 ≤ QuadraticAlgebra.norm q) : (r : ℝ) ≤ ‖toComplex q‖ := by
  have h1 : ((r : ℝ) ^ 2) ≤ ‖toComplex q‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_toComplex]; exact_mod_cast h
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [norm_nonneg (toComplex q)]

/-- End-to-end application of `DriftInputs.norm_correct_sub_le_bound` and
`DriftInputs.measDisk_contains` to the concrete `BoxDrift` witness. -/
theorem drift_measDisk :
    (port1C.R + port1C.S * (toComplex driftDutMeas - port1C.D) ≠ 0 ∧
        ‖port1C.correct (toComplex driftDutMeas) - toComplex load‖ ≤
          driftInputs.bound (1 / 10) (9 / 10) 1) ∧
      (measDisk trueStd driftStdMeas driftDutMeas
          (![0.005, 0.01, 0.02] + fun _ => driftInputs.repStd)
          (fun _ => noiseBound driftInputs.noise (1 / 10) (9 / 10) 1)
          (driftInputs.bound (1 / 10) (9 / 10) 1)).Contains (toComplex load) := by
  have hE22 : driftBox 22 = ⟨toComplex driftedPort1.D, toComplex driftedPort1.S,
      toComplex driftedPort1.R⟩ := by
    ext <;> simp only [driftBox, driftedPort1, map_add, map_sub, toComplex_mk] <;>
      push_cast <;> ring
  have hmeas (e : OnePortError QI) (z : QI) :
      toComplex (e.measure z) =
        (⟨toComplex e.D, toComplex e.S, toComplex e.R⟩ : OnePortError ℂ).measure (toComplex z) := by
    simp [OnePortError.measure, TwoPort.terminate, OnePortError.box]
  set v : ℂ := (driftBox 22).measure (toComplex load) + (3 / 10000 : ℂ)
  have hv : ‖v - (driftBox 22).measure (toComplex load)‖ ≤ driftInputs.rep := by
    simp only [v, add_sub_cancel_left]; norm_num [driftInputs]
  have hw : ‖toComplex driftDutMeas - v‖ ≤ driftInputs.noise := by
    have hdiff : toComplex driftDutMeas - v = (-9 / 10000 : ℂ) * Complex.I := by
      simp only [v, driftDutMeas, hE22, map_add, hmeas, toComplex_apply]; push_cast; ring
    rw [hdiff]; norm_num [driftInputs]
  have hσ₀ : ‖port1C.S‖ ≤ (1 / 10 : ℚ) :=
    norm_toComplex_le (by norm_num) (by decide +kernel)
  have hτ₀ : ((9 / 10 : ℚ) : ℝ) ≤ ‖port1C.R‖ :=
    le_norm_toComplex (by norm_num) (by decide +kernel)
  have hσ : ‖(driftBox 22).S‖ ≤ (1 / 10 : ℚ) := by
    rw [hE22]; exact norm_toComplex_le (by norm_num) (by decide +kernel)
  have hτ : ((9 / 10 : ℚ) : ℝ) ≤ ‖(driftBox 22).R‖ := by
    rw [hE22]; exact le_norm_toComplex (by norm_num) (by decide +kernel)
  have hΓ : ‖toComplex load‖ ≤ (1 : ℚ) :=
    norm_toComplex_le (by norm_num) (by decide +kernel)
  have hstdρ (i : Fin 3) : ‖toComplex (trueStd i)‖ ≤ (1 : ℚ) := by
    fin_cases i <;> exact norm_toComplex_le (by norm_num) (by decide +kernel)
  have hm (i : Fin 3) : ‖toComplex (driftStdMeas i) - port1C.measure (toComplex (trueStd i))‖ ≤
      driftInputs.noise := by
    have hd : toComplex (driftStdMeas i) - port1C.measure (toComplex (trueStd i)) =
        (7 / 10000 : ℂ) := by
      simp only [driftStdMeas, port1C, map_add, hmeas, toComplex_mk]; push_cast; ring
    rw [hd]; norm_num [driftInputs]
  refine ⟨driftInputs.norm_correct_sub_le_bound drift_checks.1 drift_boxDrift.1 hv hw hΓ hσ₀ hσ hτ,
    driftInputs.measDisk_contains drift_checks.1 drift_checks.2.1 drift_checks.2.2.1
      (x := fun i => toComplex (trueStd i))
      (fun i => by fin_cases i <;> simp <;> norm_num) (fun _ => by simp [driftInputs])
      hstdρ hm hσ₀ hτ₀ drift_boxDrift.1 hv hw hΓ hσ hτ⟩

end CslibFrontierTests.ReflectometerCalibration
