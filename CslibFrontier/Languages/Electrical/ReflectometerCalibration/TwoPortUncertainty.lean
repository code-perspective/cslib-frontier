/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.ReflectometerCalibration
import CslibFrontier.Foundations.Analysis.Normed.Perturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two-port measurement uncertainty after 12-term correction

A two-port reflectometer (a vector network analyzer is the usual instance) reads a device `A`
through its true 12-term error model `E` (`TwoPortError.measure`), the raw matrix is perturbed by
noise and drift to `M`, and the instrument corrects `M` with an *estimate* `Ê` of the twelve terms
(`TwoPortError.correct`, the wave-matrix correction `b a⁻¹`). This file bounds every entry of the
corrected matrix `Ê.correct M` against the device, exactly: no linearization and no small-error
approximation. It is the two-port counterpart of the one-port bound of
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Uncertainty`.

## The residual wave matrix

With `b = Ê.reflected M` and `a = Ê.incident M` the wave matrices the correction computes, and
`a` invertible, for **every** device `A` (`TwoPortError.correct_sub_eq`)

  `Ê.correct M - A = (b - A a) a⁻¹`.

If `A` is read through a regular true model `E`, its exact waves `b⁰ = A a⁰` (`reflected_measure`),
so the residual wave matrix is `b - A a = (b - b⁰) - A (a - a⁰)`
(`TwoPortError.reflected_sub_mul_incident`). Column `i` of it involves only the experiment
driving port `i` (the forward direction for `i = 0`): the errors of that port's directivity
`D_i`, source match `S_i` and reflection tracking `R_i`, of the receiver match `L_i`,
transmission tracking `T_i` and isolation `I_i` of that direction, and the perturbations of that
column's readings. In closed form (`TwoPortError.reflected_sub_diag`,
`TwoPortError.reflected_sub_offDiag`, `TwoPortError.incident_apply`)

  `b_ii - b⁰_ii = ((R_i - R̂_i) b_ii + (D_i - D̂_i) + (M_ii - M⁰_ii)) / R_i`,
  `b_ji - b⁰_ji = ((T_i - T̂_i) b_ji + (I_i - Î_i) + (M_ji - M⁰_ji)) / T_i`,
  `a_ii - a⁰_ii = (Ŝ_i - S_i) b_ii + S_i (b_ii - b⁰_ii)`,
  `a_ji - a⁰_ji = (L̂_i - L_i) b_ji + L_i (b_ji - b⁰_ji)`,

where `M⁰ = E.measure A` is the exact reading and `j ≠ i`.

## The bound

The declared inputs (`TwoPortTol`) are bounds `dD, dS, dR, dL, dT, dI` on the term-by-term errors
of the estimate, a bound `η r i` on the perturbation of each reading, and a bound `ρ` on the
entries of the device (`ρ = 1` for a passive device). Everything else is bounded by
`m : TwoPortMag` (upper bounds on `|b|`, `|Ŝ|`, `|L̂|` and `|(a⁻¹)_ij|`, and lower bounds
`m.R i ≤ |R̂_i|`, `m.T i ≤ |T̂_i|`), so the bound is a posteriori, like the measurement disk of the
one-port file. With `reflErr` and `incErr` the bounds of the four identities above and
`waveErr r i = reflErr r i + ρ (incErr 0 i + incErr 1 i)`, `TwoPortError.norm_correct_sub_le`
gives, whenever `a` is invertible and `u.dR i < m.R i`, `u.dT i < m.T i`,

  `|(Ê.correct M)_rj - A_rj| ≤ twoPortBound r j = Σᵢ waveErr r i |(a⁻¹)_ij|`.

The residual receiver match enters through `incErr` off the diagonal, the residual transmission
tracking and isolation through `reflErr` off the diagonal.

## Rational evaluation

At one frequency the estimate and the reading are Gaussian rationals. `TwoPortMag.ofData` rounds
the computed magnitudes outward (`gaussNormAbove`, `gaussNormBelow`), `twoPortCheck` decides
the side conditions, and `norm_correct_sub_le_twoPortBound` certifies the bound for every regular
true model over `ℂ` and every device within the tolerances.

## Not treated here

Switch terms (the 8-term model with measured switch terms), noisy readings of the calibration
standards (through, line) chained with SOLT or TRL calibration, and an a priori bound that does
not use the computed `a⁻¹` remain for later work (#19368, milestone 2).

## Main definitions

* `Cslib.Electrical.Reflectometer.TwoPortTol`, `Cslib.Electrical.Reflectometer.TwoPortMag`: the
  declared inputs and the computed magnitudes, with `Holds` predicates.
* `Cslib.Electrical.Reflectometer.reflErr`, `Cslib.Electrical.Reflectometer.incErr`,
  `Cslib.Electrical.Reflectometer.waveErr`, `Cslib.Electrical.Reflectometer.twoPortBound`.
* `Cslib.Electrical.Reflectometer.TwoPortError.map`,
  `Cslib.Electrical.Reflectometer.TwoPortMag.ofData`,
  `Cslib.Electrical.Reflectometer.twoPortCheck`.

## Main results

* `Cslib.Electrical.Reflectometer.TwoPortError.correct_sub_eq`,
  `Cslib.Electrical.Reflectometer.TwoPortError.reflected_sub_mul_incident`: the exact error.
* `Cslib.Electrical.Reflectometer.TwoPortError.norm_correct_sub_le`: the bound.
* `Cslib.Electrical.Reflectometer.norm_correct_sub_le_twoPortBound`: the rational evaluator is
  sound.

## References

Hewlett-Packard, *Applying Error Correction to Network Analyzer Measurements*, Application Note
1287-3, publication 5965-7709E, 1997 (p. 6, Figure 5), for the 12-term model. The residual wave
matrix and the bound are original.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.ForMathlib (norm_div_le_of_le norm_le_add_of_le sub_le_norm_of_le)
open Cslib.LinearAlgebra
  (gaussNormAbove gaussNormBelow toComplex norm_toComplex_le_sqrtAbove sqrtBelow_le_norm_toComplex)

namespace TwoPortError

section Field

variable {K : Type*} [Field K]

/-- The incident waves are the reflected ones seen through the source match (on the diagonal)
and the receiver match (off it): `a_ii = 1 + S_i b_ii` and `a_ji = L_i b_ji`. -/
theorem incident_apply (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) (r i : Fin 2) :
    E.incident M r i =
      if r = i then 1 + (E.port i).S * E.reflected M i i else E.L i * E.reflected M r i := by
  by_cases h : r = i
  · subst h; simp only [incident, reflected, Matrix.of_apply, ite_true]; ring
  · simp only [incident, reflected, Matrix.of_apply, h, ite_false]; ring

/-- **The error of a correction is the residual wave matrix seen through `a⁻¹`.** Whenever the
incident-wave matrix `a` of the correction is invertible, for every device `A`,
`Ê.correct M - A = (b - A a) a⁻¹` with `b = Ê.reflected M`, `a = Ê.incident M`. -/
theorem correct_sub_eq (Ê : TwoPortError K) (M A : Matrix (Fin 2) (Fin 2) K)
    (h : (Ê.incident M).det ≠ 0) :
    Ê.correct M - A = (Ê.reflected M - A * Ê.incident M) * inv2 (Ê.incident M) := by
  rw [correct, Matrix.sub_mul, Matrix.mul_assoc, inv2_eq,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one]

/-- On a device measured through a regular true model `E`, the residual wave matrix is the
error of the reflected waves minus `A` times the error of the incident waves. -/
theorem reflected_sub_mul_incident {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K}
    (hE : E.Regular A) (Ê : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Ê.reflected M - A * Ê.incident M = (Ê.reflected M - E.reflected (E.measure A)) -
      A * (Ê.incident M - E.incident (E.measure A)) := by
  rw [Matrix.mul_sub, ← reflected_measure hE]
  abel

/-- The error of a reflected wave, on the diagonal: with `b̂ = Ê.reflected M`,
`b̂_ii - b_ii = ((R_i - R̂_i) b̂_ii + (D_i - D̂_i) + (M_ii - M'_ii)) / R_i`, where `M'` is the
exact reading and `b` its waves through the true model. -/
theorem reflected_sub_diag {E Ê : TwoPortError K} {M M' : Matrix (Fin 2) (Fin 2) K} {i : Fin 2}
    (hR : (E.port i).R ≠ 0) (hR' : (Ê.port i).R ≠ 0) :
    Ê.reflected M i i - E.reflected M' i i = (((E.port i).R - (Ê.port i).R) *
      Ê.reflected M i i + ((E.port i).D - (Ê.port i).D) + (M i i - M' i i)) / (E.port i).R := by
  simp only [reflected, Matrix.of_apply, ite_true]
  field_simp
  ring

/-- The error of a reflected wave, off the diagonal: with `b̂ = Ê.reflected M` and `r ≠ i`,
`b̂_ri - b_ri = ((T_i - T̂_i) b̂_ri + (I_i - Î_i) + (M_ri - M'_ri)) / T_i`. -/
theorem reflected_sub_offDiag {E Ê : TwoPortError K} {M M' : Matrix (Fin 2) (Fin 2) K}
    {r i : Fin 2} (hri : r ≠ i) (hT : E.T i ≠ 0) (hT' : Ê.T i ≠ 0) :
    Ê.reflected M r i - E.reflected M' r i = ((E.T i - Ê.T i) * Ê.reflected M r i +
      (E.I i - Ê.I i) + (M r i - M' r i)) / E.T i := by
  simp only [reflected, Matrix.of_apply, hri, ite_false]
  field_simp
  ring

end Field

end TwoPortError

/-! ## Declared inputs and the bound -/

/-- The declared inputs of the two-port bound: per port `i`, bounds on the errors of the
estimate's directivity `dD i`, source match `dS i`, reflection tracking `dR i`, receiver match
`dL i`, transmission tracking `dT i` and isolation `dI i`; a bound `η r i` on the perturbation of
each raw reading; and a bound `ρ` on the entries of the device. -/
structure TwoPortTol (F : Type*) where
  /-- Directivity error, per port. -/
  dD : Fin 2 → F
  /-- Source-match error, per port. -/
  dS : Fin 2 → F
  /-- Reflection-tracking error, per port. -/
  dR : Fin 2 → F
  /-- Receiver-match error, per driven port. -/
  dL : Fin 2 → F
  /-- Transmission-tracking error, per driven port. -/
  dT : Fin 2 → F
  /-- Isolation error, per driven port. -/
  dI : Fin 2 → F
  /-- Perturbation of each raw reading. -/
  η : Matrix (Fin 2) (Fin 2) F
  /-- Bound on the entries of the device. -/
  ρ : F

/-- Bounds on the magnitudes of what the correction computes from the reading `M` and the
estimate `Ê`: upper bounds `b r i` on the reflected waves `|b̂_ri|`, `S i` on `|Ŝ_i|`, `L i` on
`|L̂_i|` and `inv i j` on the entries of `a⁻¹`, and lower bounds `R i` on `|R̂_i|` and `T i` on
`|T̂_i|`. -/
structure TwoPortMag (F : Type*) where
  /-- Upper bounds on the reflected waves. -/
  b : Matrix (Fin 2) (Fin 2) F
  /-- Upper bounds on the estimated source matches. -/
  S : Fin 2 → F
  /-- Upper bounds on the estimated receiver matches. -/
  L : Fin 2 → F
  /-- Lower bounds on the estimated reflection trackings. -/
  R : Fin 2 → F
  /-- Lower bounds on the estimated transmission trackings. -/
  T : Fin 2 → F
  /-- Upper bounds on the entries of the inverse incident-wave matrix. -/
  inv : Matrix (Fin 2) (Fin 2) F

section Bound

variable {F G : Type*} [Field F] [Field G]

/-- The tolerances mapped entrywise (e.g. cast from `ℚ` to `ℝ`). -/
@[expose] def TwoPortTol.map (f : F →+* G) (u : TwoPortTol F) : TwoPortTol G :=
  ⟨fun i => f (u.dD i), fun i => f (u.dS i), fun i => f (u.dR i), fun i => f (u.dL i),
    fun i => f (u.dT i), fun i => f (u.dI i), u.η.map f, f u.ρ⟩

/-- The magnitudes mapped entrywise (e.g. cast from `ℚ` to `ℝ`). -/
@[expose] def TwoPortMag.map (f : F →+* G) (m : TwoPortMag F) : TwoPortMag G :=
  ⟨m.b.map f, fun i => f (m.S i), fun i => f (m.L i), fun i => f (m.R i), fun i => f (m.T i),
    m.inv.map f⟩

/-- The bound on the error of the reflected wave `b̂_ri`:
`(dR_i |b̂_ii| + dD_i + η_ii) / (|R̂_i| - dR_i)` on the diagonal and
`(dT_i |b̂_ri| + dI_i + η_ri) / (|T̂_i| - dT_i)` off it. -/
@[expose] def reflErr (u : TwoPortTol F) (m : TwoPortMag F) (r i : Fin 2) : F :=
  if r = i then (u.dR i * m.b i i + u.dD i + u.η i i) / (m.R i - u.dR i)
  else (u.dT i * m.b r i + u.dI i + u.η r i) / (m.T i - u.dT i)

/-- The bound on the error of the incident wave `â_ri`:
`dS_i |b̂_ii| + (|Ŝ_i| + dS_i) reflErr_ii` on the diagonal and
`dL_i |b̂_ri| + (|L̂_i| + dL_i) reflErr_ri` off it. -/
@[expose] def incErr (u : TwoPortTol F) (m : TwoPortMag F) (r i : Fin 2) : F :=
  if r = i then u.dS i * m.b i i + (m.S i + u.dS i) * reflErr u m i i
  else u.dL i * m.b r i + (m.L i + u.dL i) * reflErr u m r i

/-- The bound on the residual wave `(b̂ - A â)_ri`: `reflErr_ri + ρ (incErr_0i + incErr_1i)`. -/
@[expose] def waveErr (u : TwoPortTol F) (m : TwoPortMag F) (r i : Fin 2) : F :=
  reflErr u m r i + u.ρ * (incErr u m 0 i + incErr u m 1 i)

/-- The **two-port bound** on the error of the corrected entry `(r, j)`:
`Σᵢ waveErr_ri |(a⁻¹)_ij|`. -/
@[expose] def twoPortBound (u : TwoPortTol F) (m : TwoPortMag F) (r j : Fin 2) : F :=
  ∑ i, waveErr u m r i * m.inv i j

/-- The bound commutes with ring homs (used to cast it from `ℚ` to `ℝ`). -/
theorem map_twoPortBound (f : F →+* G) (u : TwoPortTol F) (m : TwoPortMag F) (r j : Fin 2) :
    f (twoPortBound u m r j) = twoPortBound (u.map f) (m.map f) r j := by
  simp only [twoPortBound, waveErr, incErr, reflErr, map_sum, map_mul, map_add, apply_ite f,
    map_div₀, map_sub, TwoPortTol.map, TwoPortMag.map, Matrix.map_apply]

end Bound

section Norm

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The declared tolerances `u` hold for the true model `E`, its estimate `Ê`, the device `A`
and the raw reading `M`. -/
structure TwoPortTol.Holds (u : TwoPortTol ℝ) (E Ê : TwoPortError 𝕜)
    (A M : Matrix (Fin 2) (Fin 2) 𝕜) : Prop where
  /-- The directivity errors. -/
  D : ∀ i, ‖(Ê.port i).D - (E.port i).D‖ ≤ u.dD i
  /-- The source-match errors. -/
  S : ∀ i, ‖(Ê.port i).S - (E.port i).S‖ ≤ u.dS i
  /-- The reflection-tracking errors. -/
  R : ∀ i, ‖(Ê.port i).R - (E.port i).R‖ ≤ u.dR i
  /-- The receiver-match errors. -/
  L : ∀ i, ‖Ê.L i - E.L i‖ ≤ u.dL i
  /-- The transmission-tracking errors. -/
  T : ∀ i, ‖Ê.T i - E.T i‖ ≤ u.dT i
  /-- The isolation errors. -/
  I : ∀ i, ‖Ê.I i - E.I i‖ ≤ u.dI i
  /-- The perturbation of the reading. -/
  reading : ∀ r i, ‖M r i - E.measure A r i‖ ≤ u.η r i
  /-- The device's entries. -/
  device : ∀ r s, ‖A r s‖ ≤ u.ρ

/-- The magnitudes `m` bound those of the correction of `M` with `Ê`. -/
structure TwoPortMag.Holds (m : TwoPortMag ℝ) (Ê : TwoPortError 𝕜)
    (M : Matrix (Fin 2) (Fin 2) 𝕜) : Prop where
  /-- The reflected waves. -/
  b : ∀ r i, ‖Ê.reflected M r i‖ ≤ m.b r i
  /-- The estimated source matches. -/
  S : ∀ i, ‖(Ê.port i).S‖ ≤ m.S i
  /-- The estimated receiver matches. -/
  L : ∀ i, ‖Ê.L i‖ ≤ m.L i
  /-- The estimated reflection trackings. -/
  R : ∀ i, m.R i ≤ ‖(Ê.port i).R‖
  /-- The estimated transmission trackings. -/
  T : ∀ i, m.T i ≤ ‖Ê.T i‖
  /-- The inverse incident-wave matrix. -/
  inv : ∀ i j, ‖inv2 (Ê.incident M) i j‖ ≤ m.inv i j

variable {E Ê : TwoPortError 𝕜} {A M : Matrix (Fin 2) (Fin 2) 𝕜} {u : TwoPortTol ℝ}
  {m : TwoPortMag ℝ}

/-- The error of each reflected wave is within `reflErr`. -/
private theorem norm_reflected_sub_le (hE : E.Regular A) (hu : u.Holds E Ê A M)
    (hm : m.Holds Ê M) (hτ : ∀ i, u.dR i < m.R i ∧ u.dT i < m.T i) (r i : Fin 2) :
    ‖Ê.reflected M r i - E.reflected (E.measure A) r i‖ ≤ reflErr u m r i := by
  by_cases hri : r = i
  · subst hri
    have hR' : (Ê.port r).R ≠ 0 :=
      norm_pos_iff.1 (by linarith [hm.R r, (norm_nonneg _).trans (hu.R r), (hτ r).1])
    rw [TwoPortError.reflected_sub_diag (hE.R_ne_zero r) hR', reflErr]
    simp only [↓reduceIte]
    refine norm_div_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_)
      (by linarith [(hτ r).1]) (sub_le_norm_of_le (hm.R r) (hu.R r))
    · exact norm_mul_le_of_le (by rw [norm_sub_rev]; exact hu.R r) (hm.b r r)
    · rw [norm_sub_rev]; exact hu.D r
    · exact hu.reading r r
  · have hT' : Ê.T i ≠ 0 :=
      norm_pos_iff.1 (by linarith [hm.T i, (norm_nonneg _).trans (hu.T i), (hτ i).2])
    rw [TwoPortError.reflected_sub_offDiag hri (hE.T_ne_zero i) hT', reflErr]
    simp only [hri, ↓reduceIte]
    refine norm_div_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_)
      (by linarith [(hτ i).2]) (sub_le_norm_of_le (hm.T i) (hu.T i))
    · exact norm_mul_le_of_le (by rw [norm_sub_rev]; exact hu.T i) (hm.b r i)
    · rw [norm_sub_rev]; exact hu.I i
    · exact hu.reading r i

/-- The error of each incident wave is within `incErr`. -/
private theorem norm_incident_sub_le (hE : E.Regular A) (hu : u.Holds E Ê A M)
    (hm : m.Holds Ê M) (hτ : ∀ i, u.dR i < m.R i ∧ u.dT i < m.T i) (r i : Fin 2) :
    ‖Ê.incident M r i - E.incident (E.measure A) r i‖ ≤ incErr u m r i := by
  have hb := norm_reflected_sub_le hE hu hm hτ r i
  rw [TwoPortError.incident_apply, TwoPortError.incident_apply, incErr]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte]
    rw [show 1 + (Ê.port r).S * Ê.reflected M r r -
        (1 + (E.port r).S * E.reflected (E.measure A) r r) =
        ((Ê.port r).S - (E.port r).S) * Ê.reflected M r r +
          (E.port r).S * (Ê.reflected M r r - E.reflected (E.measure A) r r) by ring]
    exact norm_add_le_of_le (norm_mul_le_of_le (hu.S r) (hm.b r r))
      (norm_mul_le_of_le (norm_le_add_of_le (hm.S r) (hu.S r)) hb)
  · simp only [hri, ↓reduceIte]
    rw [show Ê.L i * Ê.reflected M r i - E.L i * E.reflected (E.measure A) r i =
        (Ê.L i - E.L i) * Ê.reflected M r i +
          E.L i * (Ê.reflected M r i - E.reflected (E.measure A) r i) by ring]
    exact norm_add_le_of_le (norm_mul_le_of_le (hu.L i) (hm.b r i))
      (norm_mul_le_of_le (norm_le_add_of_le (hm.L i) (hu.L i)) hb)

/-- **Two-port uncertainty after 12-term correction.** A device `A` is read through a regular
true model `E` as the raw matrix `E.measure A`, perturbed to `M`, and corrected with an estimate
`Ê`. If the tolerances `u` hold (term-by-term errors of `Ê`, the perturbation of `M` and a bound
on the entries of `A`), the magnitudes `m` bound those of the correction's reflected waves,
estimated matches, estimated trackings (`m.R i ≤ |R̂_i|`, `m.T i ≤ |T̂_i|`) and inverse
incident-wave matrix, the certified tracking lower bounds strictly exceed their error bounds
(`u.dR i < m.R i`, `u.dT i < m.T i`), and the incident-wave matrix is invertible, then every entry
of the corrected matrix is within `twoPortBound u m r j` of the device's. -/
theorem TwoPortError.norm_correct_sub_le (hE : E.Regular A) (hdet : (Ê.incident M).det ≠ 0)
    (hu : u.Holds E Ê A M) (hm : m.Holds Ê M) (hτ : ∀ i, u.dR i < m.R i ∧ u.dT i < m.T i)
    (r j : Fin 2) : ‖Ê.correct M r j - A r j‖ ≤ twoPortBound u m r j := by
  have hw (i : Fin 2) : ‖(Ê.reflected M - E.reflected (E.measure A) -
      A * (Ê.incident M - E.incident (E.measure A))) r i‖ ≤ waveErr u m r i := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    refine (norm_sub_le_of_le (norm_reflected_sub_le hE hu hm hτ r i)
      (norm_add_le_of_le (norm_mul_le_of_le (hu.device r 0) (norm_incident_sub_le hE hu hm hτ 0 i))
        (norm_mul_le_of_le (hu.device r 1) (norm_incident_sub_le hE hu hm hτ 1 i)))).trans_eq ?_
    rw [waveErr]
    ring
  rw [← Matrix.sub_apply, TwoPortError.correct_sub_eq Ê M A hdet,
    TwoPortError.reflected_sub_mul_incident hE, Matrix.mul_apply, twoPortBound]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (hw i) (hm.inv i j) (norm_nonneg _)
      ((norm_nonneg _).trans (hw i)))

end Norm

/-! ## Rational evaluation -/

namespace TwoPortError

variable {K L : Type*} [Field K] [Field L]

/-- The model with every term mapped by a ring hom (e.g. from `ℚ(i)` into `ℂ`). -/
@[expose] def map (f : K →+* L) (E : TwoPortError K) : TwoPortError L where
  port i := ⟨f (E.port i).D, f (E.port i).S, f (E.port i).R⟩
  L i := f (E.L i)
  T i := f (E.T i)
  I i := f (E.I i)

/-- The reflected waves commute with ring homs. -/
theorem map_reflected (f : K →+* L) (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    (E.map f).reflected (M.map f) = (E.reflected M).map f := by
  ext r i
  by_cases h : r = i <;> simp [reflected, map, h, map_div₀]

/-- The incident waves commute with ring homs. -/
theorem map_incident (f : K →+* L) (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    (E.map f).incident (M.map f) = (E.incident M).map f := by
  ext r i
  by_cases h : r = i <;> simp [incident, map, h, map_div₀]

/-- The closed-form inverse commutes with ring homs. -/
theorem map_inv2 (f : K →+* L) (a : Matrix (Fin 2) (Fin 2) K) :
    inv2 (a.map f) = (inv2 a).map f := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [inv2, map_inv₀]

/-- The correction commutes with ring homs. -/
theorem map_correct (f : K →+* L) (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    (E.map f).correct (M.map f) = (E.correct M).map f := by
  rw [correct, correct, map_reflected, map_incident, map_inv2, Matrix.map_mul]

end TwoPortError

section Rational

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

/-- The magnitudes of the correction of a Gaussian-rational reading `M` with a
Gaussian-rational estimate `Ê`, rounded outward by `Cslib.sqrtAbove` and `Cslib.sqrtBelow`. -/
@[expose] def TwoPortMag.ofData (Ê : TwoPortError ℚi) (M : Matrix (Fin 2) (Fin 2) ℚi) :
    TwoPortMag ℚ :=
  ⟨Matrix.of fun r i => gaussNormAbove (Ê.reflected M r i),
    fun i => gaussNormAbove (Ê.port i).S,
    fun i => gaussNormAbove (Ê.L i),
    fun i => gaussNormBelow (Ê.port i).R,
    fun i => gaussNormBelow (Ê.T i),
    Matrix.of fun i j => gaussNormAbove (inv2 (Ê.incident M) i j)⟩

/-- The side conditions of `TwoPortError.norm_correct_sub_le` that the data decide: the
incident-wave matrix is invertible and each outward-rounded tracking lower bound strictly exceeds
its error bound (`u.dR i < m.R i`, `u.dT i < m.T i`). -/
@[expose] def twoPortCheck (Ê : TwoPortError ℚi) (M : Matrix (Fin 2) (Fin 2) ℚi)
    (u : TwoPortTol ℚ) : Bool :=
  decide (Ê.incident M 0 0 * Ê.incident M 1 1 - Ê.incident M 0 1 * Ê.incident M 1 0 ≠ 0) &&
    decide (∀ i, u.dR i < (TwoPortMag.ofData Ê M).R i ∧ u.dT i < (TwoPortMag.ofData Ê M).T i)

/-- The rounded magnitudes bound the exact ones. -/
private theorem ofData_holds (Ê : TwoPortError ℚi) (M : Matrix (Fin 2) (Fin 2) ℚi) :
    ((TwoPortMag.ofData Ê M).map (Rat.castHom ℝ)).Holds (Ê.map (toComplex : ℚi →+* ℂ))
      (M.map (toComplex : ℚi →+* ℂ)) where
  b r i := by
    have h := congrFun (congrFun (TwoPortError.map_reflected (toComplex : ℚi →+* ℂ) Ê M) r) i
    rw [h]
    exact norm_toComplex_le_sqrtAbove _
  S i := norm_toComplex_le_sqrtAbove _
  L i := norm_toComplex_le_sqrtAbove _
  R i := sqrtBelow_le_norm_toComplex _
  T i := sqrtBelow_le_norm_toComplex _
  inv i j := by
    have h := congrFun (congrFun (TwoPortError.map_inv2 (toComplex : ℚi →+* ℂ)
      (Ê.incident M)) i) j
    rw [TwoPortError.map_incident, h]
    exact norm_toComplex_le_sqrtAbove _

/-- **The rational evaluator is sound.** If `twoPortCheck` accepts a Gaussian-rational estimate
`Ê`, reading `M` and rational tolerances `u`, then for every regular true model `E` over `ℂ` and
every device `A` for which the tolerances hold, every entry of the corrected matrix is within
`twoPortBound u (TwoPortMag.ofData Ê M)` of the device's. -/
theorem norm_correct_sub_le_twoPortBound {Ê : TwoPortError ℚi} {M : Matrix (Fin 2) (Fin 2) ℚi}
    {u : TwoPortTol ℚ} (h : twoPortCheck Ê M u = true) {E : TwoPortError ℂ}
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hE : E.Regular A)
    (hu : (u.map (Rat.castHom ℝ)).Holds E (Ê.map (toComplex : ℚi →+* ℂ)) A
      (M.map (toComplex : ℚi →+* ℂ)))
    (r j : Fin 2) :
    ‖toComplex (Ê.correct M r j) - A r j‖ ≤ twoPortBound u (TwoPortMag.ofData Ê M) r j := by
  simp only [twoPortCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hdet, hτ⟩ := h
  have hdet' :
      ((Ê.map (toComplex : ℚi →+* ℂ)).incident (M.map (toComplex : ℚi →+* ℂ))).det ≠ 0 := by
    rw [TwoPortError.map_incident, Matrix.det_fin_two]
    simpa [map_sub, map_mul] using (map_ne_zero (toComplex : ℚi →+* ℂ)).2 hdet
  have hb := TwoPortError.norm_correct_sub_le hE hdet' hu (ofData_holds Ê M)
    (fun i => ⟨by simpa [TwoPortTol.map, TwoPortMag.map] using (hτ i).1,
      by simpa [TwoPortTol.map, TwoPortMag.map] using (hτ i).2⟩) r j
  rw [TwoPortError.map_correct, ← map_twoPortBound] at hb
  simpa using hb

/-! ### Clients

Synthetic values, not taken from a measurement or from any instrument. -/

/-- A made-up estimate of the twelve terms: directivities and source matches of a few percent,
trackings near one, receiver matches of a few percent and small isolations. -/
private def estimate : TwoPortError ℚi :=
  ⟨![⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩,
      ⟨⟨-0.02, 0.025⟩, ⟨0.06, -0.07⟩, ⟨0.88, 0.3⟩⟩],
    ![⟨0.05, 0.03⟩, ⟨-0.04, 0.06⟩], ![⟨0.9, -0.25⟩, ⟨0.87, 0.28⟩], ![⟨0, 0.001⟩, ⟨0.0008, 0⟩]⟩

/-- A raw reading: a made-up device with entrywise bound `|A_rs| ≤ 1` read through the estimate,
perturbed by `0.0007` on every entry. -/
private def reading : Matrix (Fin 2) (Fin 2) ℚi :=
  estimate.measure !![⟨0.3, -0.45⟩, ⟨0.02, 0.01⟩; ⟨0.85, -0.3⟩, ⟨0.25, 0.4⟩] +
    Matrix.of fun _ _ => ⟨0.0007, 0⟩

/-- Term errors of `0.01` (isolation `0.001`), reading perturbations of `0.001` and entrywise
device bound `ρ = 1` (`|A_rs| ≤ 1`). -/
private def tol : TwoPortTol ℚ :=
  ⟨fun _ => 0.01, fun _ => 0.01, fun _ => 0.01, fun _ => 0.01, fun _ => 0.01, fun _ => 0.001,
    Matrix.of fun _ _ => 0.001, 1⟩

/-- The check accepts, every corrected entry is certified to within `0.04`, and the transmission
`S₂₁` is certified to within `0.031` (while `0.029` is rejected). -/
private example : twoPortCheck estimate reading tol = true ∧
    (∀ r j, twoPortBound tol (TwoPortMag.ofData estimate reading) r j ≤ 1 / 25) ∧
    twoPortBound tol (TwoPortMag.ofData estimate reading) 1 0 ≤ 31 / 1000 ∧
    29 / 1000 < twoPortBound tol (TwoPortMag.ofData estimate reading) 1 0 := by
  decide +kernel

end Rational

end Cslib.Electrical.Reflectometer
