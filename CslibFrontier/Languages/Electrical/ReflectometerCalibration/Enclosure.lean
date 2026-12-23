/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.PolarEnclosure
public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Sensitivity

/-!
# Certified OSL sensitivity: separation bounds and rational disks

A one-port OSL calibration uses three standards (short, open, load) whose reflection
coefficients are known only up to a tolerance: the open's fringing capacitance is known to some
`± ΔC`, the load's reflection only up to `|l_c| ≤ ρ`.
`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Sensitivity` gives the exact error of
the corrected value when the definitions are wrong,
`z - g = oslErrNum c' (x - c') g / oslErrDen c' (x - c') g` for the corrected value `g`, true
standards `x` and definitions `c'` (`sub_correct_oslSolve`), and a norm bound on it
(`norm_oslErr_le`). This file makes that bound usable in two ways.

## The bound in terms of the standards' separation

If the defined standards are pairwise at distance at least `δ > 0`, the point `g` is within `ρ`
of each of them and each definition is off by at most `r`, then (`norm_oslErr_le_of_sep`,
`norm_sub_correct_oslSolve_le_of_sep`)

  `‖z - g‖ ≤ 3 r ρ (ρ + r) / (δ² - 3 r ρ)`, whenever `3 r ρ < δ²`.

The node factors `κᵢ(g)` and Lagrange factors `ℓᵢ(g)` of the bound of `norm_oslErr_le` have the
Vandermonde-type products `(cᵢ - c (i+1)) (cᵢ - c (i+2))` in their denominators, and these are at
least `δ²`. So the bound grows like `1 / δ²` as two standards approach each other: this is the
sense in which the firmware's denominator (`oslDenom`, a Vandermonde product of the definitions by
`oslDenom_mul_prod`) controls the error. A Smith-chart point has `‖g - cᵢ‖ ≤ 2` when `g` and the
definitions lie in the unit disk, so `ρ = 2` is always a valid choice for passive data.

## Rational disks

At one frequency, a calibration's inputs are rational: the definitions `c`, the readings `m` of
the standards and the reading `w` of the device are Gaussian rationals, and the tolerances `r` are
rationals. `oslDisk c m w r` is the disk with center the corrected value `g` (computed exactly in
`ℚ(i)`) and radius `oslRadius c r g`, the bound of `norm_oslErr_le` at nodes `c` and point `g`
with every modulus `|κᵢ(g)|`, `|ℓᵢ(g)|` replaced by the rational upper bound `Cslib.sqrtAbove` of
its square. `oslDiskCheck` checks, by evaluation, that the solve and the correction are
nonsingular, that the definitions are pairwise distinct, that the tolerances are nonnegative, and
that the denominator of the bound is positive. The tolerance disks `‖xᵢ - cᵢ‖ ≤ rᵢ` may overlap:
two equal true standards would send the correction to the third definition, where the
denominator condition fails. If it accepts, then (`oslDisk_contains`) for **every** error box
`e` over `ℂ`, every choice of true standards `xᵢ` within `rᵢ` of `cᵢ` and every load `z` whose
readings through `e` are `m` and `w`, the true load `z` lies in the disk. A tolerance on the load
`|l_c| ≤ ρ` is the case `c 2 = 0`, `r 2 = ρ`.

This is the one-port part of milestone 3 of #10005; interval enclosures of the full two-port
correction (with the through's loss as an interval) are not treated here.

## Clients

At the end of the file, at one frequency with an error box typical of a low-cost vector network
analyzer (values made up for the example, not taken from a measurement or from LibreVNA): with
well-separated definitions (short `-1`, open `0.985 + 0.17 i`, load `0`) and tolerances `0.005`,
`0.01`, `0.02`, the certified radius is at most `0.04`. With an open defined as `-0.99 + 0.1 i`,
close to the short (as at a frequency where the open's offset delay turns it by nearly half a turn),
the same tolerances give a radius at most `0.21`, and the bound is not loose: true standards within
the tolerances, all passive, give a corrected value off by more than `0.15`.

## Main definitions

* `Cslib.Electrical.Reflectometer.oslNodeBound`, `Cslib.Electrical.Reflectometer.oslRadius`,
  `Cslib.Electrical.Reflectometer.oslDisk`, `Cslib.Electrical.Reflectometer.oslDiskCheck`.

## Main results

* `Cslib.Electrical.Reflectometer.norm_nodeFactor_le`,
  `Cslib.Electrical.Reflectometer.norm_lagrangeFactor_le`.
* `Cslib.Electrical.Reflectometer.norm_oslErr_le_of_sep`,
  `Cslib.Electrical.Reflectometer.norm_sub_correct_oslSolve_le_of_sep`: the closed-form bound in
  terms of the separation.
* `Cslib.Electrical.Reflectometer.oslDisk_contains`: soundness of the rational disk.

The proofs do not follow a source.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.LinearAlgebra (gaussNormAbove toComplex norm_toComplex_le_sqrtAbove)

/-! ## A bound in terms of the standards' separation -/

section Separation

variable {𝕜 : Type*} [NormedField 𝕜]

private theorem ne_add_one_and_two (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 := by
  fin_cases i <;> decide

/-- With nodes pairwise at distance at least `δ`, the product of the distances from a node to the
other two is at least `δ²`. -/
private theorem sq_le_norm_mul {x : Fin 3 → 𝕜} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (i : Fin 3) :
    δ ^ 2 ≤ ‖(x i - x (i + 1)) * (x i - x (i + 2))‖ := by
  obtain ⟨h1, h2⟩ := ne_add_one_and_two i
  rw [norm_mul, sq]
  exact mul_le_mul (hsep _ _ h1) (hsep _ _ h2) hδ (hδ.trans (hsep _ _ h1))

/-- With nodes pairwise at distance at least `δ > 0` and a point `z` within `ρ` of each,
`|κᵢ(z)| ≤ ρ / δ²`. -/
theorem norm_nodeFactor_le {x : Fin 3 → 𝕜} {z : 𝕜} {δ ρ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (hz : ∀ i, ‖z - x i‖ ≤ ρ) (i : Fin 3) :
    ‖nodeFactor x z i‖ ≤ ρ / δ ^ 2 := by
  rw [nodeFactor, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans (hz i)) (hz i) (by positivity)
    (sq_le_norm_mul hδ.le hsep i)

/-- With nodes pairwise at distance at least `δ > 0` and a point `z` within `ρ` of each,
`|ℓᵢ(z)| ≤ ρ² / δ²`. -/
theorem norm_lagrangeFactor_le {x : Fin 3 → 𝕜} {z : 𝕜} {δ ρ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (hz : ∀ i, ‖z - x i‖ ≤ ρ) (i : Fin 3) :
    ‖lagrangeFactor x z i‖ ≤ ρ ^ 2 / δ ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz 0)
  rw [lagrangeFactor, norm_div, norm_mul, sq ρ]
  exact div_le_div₀ (by positivity) (mul_le_mul (hz _) (hz _) (norm_nonneg _) hρ)
    (by positivity) (sq_le_norm_mul hδ.le hsep i)

/-- With nodes pairwise at distance at least `δ > 0`, a point `z` within `ρ` of each and
`0 ≤ r`, `Σᵢ r |κᵢ(z)| ≤ 3 r ρ / δ²`. -/
private theorem sum_nodeFactor_le {x : Fin 3 → 𝕜} {z : 𝕜} {δ ρ r : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (hz : ∀ i, ‖z - x i‖ ≤ ρ) (hr : 0 ≤ r) :
    ∑ i, r * ‖nodeFactor x z i‖ ≤ 3 * r * ρ / δ ^ 2 := by
  calc ∑ i, r * ‖nodeFactor x z i‖ ≤ ∑ _i : Fin 3, r * (ρ / δ ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_nodeFactor_le hδ hsep hz i) hr
    _ = 3 * r * ρ / δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The OSL error bound in terms of the standards' separation.** If the nodes `x` are pairwise
at distance at least `δ > 0`, the point `z` is within `ρ` of each node, the errors satisfy
`‖εᵢ‖ ≤ r` and `3 r ρ < δ²`, then `oslErrDen x ε z ≠ 0` and
`‖oslErrNum x ε z / oslErrDen x ε z‖ ≤ 3 r ρ (ρ + r) / (δ² - 3 r ρ)`. -/
theorem norm_oslErr_le_of_sep {x ε : Fin 3 → 𝕜} {z : 𝕜} {δ ρ r : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (hz : ∀ i, ‖z - x i‖ ≤ ρ) (hε : ∀ i, ‖ε i‖ ≤ r)
    (h : 3 * r * ρ < δ ^ 2) :
    oslErrDen x ε z ≠ 0 ∧
      ‖oslErrNum x ε z / oslErrDen x ε z‖ ≤ 3 * r * ρ * (ρ + r) / (δ ^ 2 - 3 * r * ρ) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz 0)
  have hr : 0 ≤ r := (norm_nonneg _).trans (hε 0)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hK := norm_nodeFactor_le hδ hsep hz
  have hL := norm_lagrangeFactor_le hδ hsep hz
  have hs := sum_nodeFactor_le hδ hsep hz hr
  have hN : ∑ i, (r * ‖lagrangeFactor x z i‖ + r * r * ‖nodeFactor x z i‖) ≤
      3 * r * ρ * (ρ + r) / δ ^ 2 := by
    calc ∑ i, (r * ‖lagrangeFactor x z i‖ + r * r * ‖nodeFactor x z i‖) ≤
          ∑ _i : Fin 3, (r * (ρ ^ 2 / δ ^ 2) + r * r * (ρ / δ ^ 2)) :=
          Finset.sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_left (hL i) hr)
            (mul_le_mul_of_nonneg_left (hK i) (mul_nonneg hr hr))
      _ = 3 * r * ρ * (ρ + r) / δ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h3 : 3 * r * ρ / δ ^ 2 < 1 := by rwa [div_lt_one hδ2]
  obtain ⟨hQ, hb⟩ := norm_oslErr_le (r := fun _ => r) hε (hs.trans_lt h3)
  refine ⟨hQ, hb.trans ?_⟩
  calc (∑ i, (r * ‖lagrangeFactor x z i‖ + r * r * ‖nodeFactor x z i‖)) /
        (1 - ∑ i, r * ‖nodeFactor x z i‖) ≤
        (3 * r * ρ * (ρ + r) / δ ^ 2) / (1 - 3 * r * ρ / δ ^ 2) :=
        div_le_div₀ (by positivity) hN (by linarith) (by linarith)
    _ = 3 * r * ρ * (ρ + r) / (δ ^ 2 - 3 * r * ρ) := by
        rw [one_sub_div hδ2.ne', div_div_div_cancel_right₀ hδ2.ne']

/-- If two standards read the same, the OSL solve sends every reading to the third definition:
with `m i = m (i + 1)`, a nonsingular solve has `D = m i`, `S = 1 / c (i + 2)` and `R = 0`. -/
private theorem correct_oslSolve_of_eq {c m : Fin 3 → 𝕜} {w : 𝕜} (hd : oslDenom c m ≠ 0)
    (hPw : (oslSolve c m).R + (oslSolve c m).S * (w - (oslSolve c m).D) ≠ 0) (i : Fin 3)
    (h : m i = m (i + 1)) : (oslSolve c m).correct w = c (i + 2) := by
  have key : oslDenom c m = c (i + 2) * oslNumS c m ∧ oslNumD c m = m i * oslDenom c m ∧
      oslNumδ c m = m i * oslNumS c m := by
    have hcyc : (i, i + 1, i + 2) = (0, 1, 2) ∨ (i, i + 1, i + 2) = (1, 2, 0) ∨
        (i, i + 1, i + 2) = (2, 0, 1) := by
      fin_cases i <;> decide
    generalize i + 1 = j at h hcyc ⊢
    generalize i + 2 = k at hcyc ⊢
    rcases hcyc with h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
      obtain ⟨rfl, rfl, rfl⟩ := h' <;> simp only [oslDenom, oslNumS, oslNumD, oslNumδ] <;>
      rw [h] <;> refine ⟨by ring, by ring, by ring⟩
  obtain ⟨e1, e2, e3⟩ := key
  have hc : c (i + 2) ≠ 0 := left_ne_zero_of_mul (e1 ▸ hd)
  have hn : oslNumS c m ≠ 0 := right_ne_zero_of_mul (e1 ▸ hd)
  have hD : (oslSolve c m).D = m i := by
    simp only [oslSolve]; rw [e2, mul_div_cancel_right₀ _ hd]
  have hS : (oslSolve c m).S = (c (i + 2))⁻¹ := by
    simp only [oslSolve]; rw [e1]; field_simp
  have hR : (oslSolve c m).R = 0 := by
    simp only [oslSolve]; rw [e2, e3, e1]; field_simp; ring
  rw [hD, hS, hR, zero_add] at hPw
  rw [OnePortError.correct_eq, hD, hS, hR, zero_add]
  field_simp [right_ne_zero_of_mul hPw]

/-- At the third node `x (i + 2)`, the node factors of the nodes `i` and `i + 1` both have modulus
`1 / ‖x i - x (i + 1)‖`, so their weighted sum bounds `(r i + r (i + 1)) / ‖x i - x (i + 1)‖`. -/
private theorem add_div_le_sum_nodeFactor {x : Fin 3 → 𝕜} {r : Fin 3 → ℝ} (hr : ∀ l, 0 ≤ r l)
    (hx : ∀ a b, a ≠ b → x a ≠ x b) (i : Fin 3) :
    (r i + r (i + 1)) / ‖x i - x (i + 1)‖ ≤ ∑ l, r l * ‖nodeFactor x (x (i + 2)) l‖ := by
  obtain ⟨h1, h2⟩ := ne_add_one_and_two i
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have e1 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have e2 : i + 1 + 2 = i := by fin_cases i <;> rfl
  have hn1 : ‖x i - x (i + 1)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hx _ _ h1))
  have hn2 : ‖x i - x (i + 2)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hx _ _ h2))
  have hn12 : ‖x (i + 1) - x (i + 2)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hx _ _ h12))
  have a : ‖nodeFactor x (x (i + 2)) i‖ = ‖x i - x (i + 1)‖⁻¹ := by
    unfold nodeFactor
    rw [norm_div, norm_mul, norm_sub_rev (x (i + 2)) (x i)]
    field_simp
  have b : ‖nodeFactor x (x (i + 2)) (i + 1)‖ = ‖x i - x (i + 1)‖⁻¹ := by
    unfold nodeFactor
    rw [e1, e2, norm_div, norm_mul, norm_sub_rev (x (i + 2)) (x (i + 1)),
      norm_sub_rev (x (i + 1)) (x i)]
    field_simp
  calc (r i + r (i + 1)) / ‖x i - x (i + 1)‖ =
        r i * ‖nodeFactor x (x (i + 2)) i‖ + r (i + 1) * ‖nodeFactor x (x (i + 2)) (i + 1)‖ := by
        rw [a, b]
        ring
    _ = ∑ l ∈ {i, i + 1}, r l * ‖nodeFactor x (x (i + 2)) l‖ :=
        (Finset.sum_pair (f := fun l => r l * ‖nodeFactor x (x (i + 2)) l‖) h1).symm
    _ ≤ ∑ l, r l * ‖nodeFactor x (x (i + 2)) l‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
          mul_nonneg (hr l) (norm_nonneg _)

/-- **The true standards are distinct.** If the true standards `x` are within `rᵢ` of pairwise
distinct definitions `c`, the solve and the correction are nonsingular and
`Σₗ rₗ |κₗ(g)| < 1` at the corrected value `g`, then the true standards are pairwise distinct:
two equal true standards `x i = x (i + 1)` would send the correction to `c (i + 2)`, where the
node factors give `(r i + r (i + 1)) / |c i - c (i + 1)| < 1`, while the triangle inequality gives
`|c i - c (i + 1)| ≤ r i + r (i + 1)`. -/
private theorem ne_of_sum_nodeFactor_lt_one {e : OnePortError 𝕜} {x c : Fin 3 → 𝕜} {z : 𝕜}
    {r : Fin 3 → ℝ} (hc : ∀ i j, i ≠ j → c i ≠ c j)
    (hd : oslDenom c (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c fun i => e.measure (x i)).R + (oslSolve c fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c fun i => e.measure (x i)).D) ≠ 0)
    (hx : ∀ i, ‖x i - c i‖ ≤ r i)
    (h1 : ∑ l, r l * ‖nodeFactor c
      ((oslSolve c fun i => e.measure (x i)).correct (e.measure z)) l‖ < 1) :
    x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0 := by
  have hne (i : Fin 3) : x i ≠ x (i + 1) := by
    intro hxi
    rw [correct_oslSolve_of_eq hd hPw i (by simp only [hxi])] at h1
    have hlt := (add_div_le_sum_nodeFactor (fun l => (norm_nonneg _).trans (hx l)) hc i).trans_lt h1
    rw [div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 (hc _ _ (ne_add_one_and_two i).1)))] at hlt
    have htri : ‖c i - c (i + 1)‖ ≤ ‖x i - c i‖ + ‖x (i + 1) - c (i + 1)‖ := by
      calc ‖c i - c (i + 1)‖ = ‖-(x i - c i) + (x (i + 1) - c (i + 1))‖ := by
            rw [hxi]
            congr 1
            ring
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [hx i, hx (i + 1)]
  exact ⟨hne 0, hne 1, by simpa using hne 2⟩

/-- **A posteriori OSL error bound in terms of the separation of the definitions.** In the
setting of `sub_correct_oslSolve`, let `g` be the corrected value. If the defined standards `c'`
are pairwise at distance at least `δ > 0`, `g` is within `ρ` of each of them, the definitions are
off by at most `r` and `3 r ρ < δ²`, then the true load is within
`3 r ρ (ρ + r) / (δ² - 3 r ρ)` of `g`. Unlike `sub_correct_oslSolve`, the true standards `x` are
not assumed distinct: the other hypotheses imply it. -/
theorem norm_sub_correct_oslSolve_le_of_sep {e : OnePortError 𝕜} {x c' : Fin 3 → 𝕜}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : 𝕜}
    (hz : 1 - e.S * z ≠ 0) (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0)
    {δ ρ r : ℝ} (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ ‖c' i - c' j‖)
    (hg : ∀ i, ‖(oslSolve c' fun i => e.measure (x i)).correct (e.measure z) - c' i‖ ≤ ρ)
    (hε : ∀ i, ‖x i - c' i‖ ≤ r) (h : 3 * r * ρ < δ ^ 2) :
    ‖z - (oslSolve c' fun i => e.measure (x i)).correct (e.measure z)‖ ≤
      3 * r * ρ * (ρ + r) / (δ ^ 2 - 3 * r * ρ) := by
  have hne : ∀ i j, i ≠ j → c' i ≠ c' j := fun i j hij hc => by
    have := hsep i j hij
    rw [hc, sub_self, norm_zero] at this
    linarith
  have hx := ne_of_sum_nodeFactor_lt_one (r := fun _ => r) hne hd hPw hε
    ((sum_nodeFactor_le hδ hsep hg ((norm_nonneg _).trans (hε 0))).trans_lt
      (by rwa [div_lt_one (by positivity)]))
  rw [sub_correct_oslSolve hx ⟨hne 0 1 (by decide), hne 1 2 (by decide), hne 2 0 (by decide)⟩ hS
    hz hd hPw]
  exact (norm_oslErr_le_of_sep hδ hsep hg hε h).2

end Separation

/-! ## Rational disks -/

section Disk

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

section Map

variable {K L F : Type*} [Field K] [Field L] [FunLike F K L] [RingHomClass F K L] (f : F)

private theorem map_nodeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) :
    f (nodeFactor x z i) = nodeFactor (fun j => f (x j)) (f z) i := by
  simp [nodeFactor, map_div₀]

private theorem map_lagrangeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) :
    f (lagrangeFactor x z i) = lagrangeFactor (fun j => f (x j)) (f z) i := by
  simp [lagrangeFactor, map_div₀]

private theorem map_oslDenom (c m : Fin 3 → K) :
    f (oslDenom c m) = oslDenom (fun i => f (c i)) fun i => f (m i) := by
  simp [oslDenom]

private theorem map_oslSolve_D (c m : Fin 3 → K) :
    f (oslSolve c m).D = (oslSolve (fun i => f (c i)) fun i => f (m i)).D := by
  simp [oslSolve, oslDenom, oslNumD, map_div₀]

private theorem map_oslSolve_S (c m : Fin 3 → K) :
    f (oslSolve c m).S = (oslSolve (fun i => f (c i)) fun i => f (m i)).S := by
  simp [oslSolve, oslDenom, oslNumS, map_div₀]

private theorem map_oslSolve_R (c m : Fin 3 → K) :
    f (oslSolve c m).R = (oslSolve (fun i => f (c i)) fun i => f (m i)).R := by
  simp [oslSolve, oslDenom, oslNumD, oslNumS, oslNumδ, map_div₀]

private theorem map_correct_oslSolve (c m : Fin 3 → K) (w : K) :
    f ((oslSolve c m).correct w) =
      (oslSolve (fun i => f (c i)) fun i => f (m i)).correct (f w) := by
  rw [OnePortError.correct_eq, OnePortError.correct_eq, map_div₀, map_sub, map_add, map_mul,
    map_sub, map_oslSolve_D, map_oslSolve_S, map_oslSolve_R]

private theorem map_correctDen (c m : Fin 3 → K) (w : K) :
    f ((oslSolve c m).R + (oslSolve c m).S * (w - (oslSolve c m).D)) =
      (oslSolve (fun i => f (c i)) fun i => f (m i)).R +
        (oslSolve (fun i => f (c i)) fun i => f (m i)).S *
          (f w - (oslSolve (fun i => f (c i)) fun i => f (m i)).D) := by
  rw [map_add, map_mul, map_sub, map_oslSolve_D, map_oslSolve_S, map_oslSolve_R]

end Map

/-- `Σᵢ rᵢ ⌈|κᵢ(g)|⌉`: the sum in the denominator of the OSL error bound at nodes `c` and point
`g`, with each modulus rounded up by `Cslib.sqrtAbove`. -/
@[expose] def oslNodeBound (c : Fin 3 → ℚi) (r : Fin 3 → ℚ) (g : ℚi) : ℚ :=
  ∑ i, r i * gaussNormAbove (nodeFactor c g i)

/-- The **radius** of the OSL error bound at nodes `c` and point `g`, with tolerances `r`:
`Σᵢ (rᵢ ⌈|ℓᵢ(g)|⌉ + r (i+1) r (i+2) ⌈|κᵢ(g)|⌉) / (1 - oslNodeBound c r g)`. -/
@[expose] def oslRadius (c : Fin 3 → ℚi) (r : Fin 3 → ℚ) (g : ℚi) : ℚ :=
  (∑ i, (r i * gaussNormAbove (lagrangeFactor c g i) +
      r (i + 1) * r (i + 2) * gaussNormAbove (nodeFactor c g i))) /
    (1 - oslNodeBound c r g)

/-- The **OSL disk** of a reading `w`: centered at the value corrected with the OSL solve on the
definitions `c` and the readings `m` of the standards, with radius `oslRadius` for tolerances
`r`. -/
@[expose] def oslDisk (c m : Fin 3 → ℚi) (w : ℚi) (r : Fin 3 → ℚ) : RatDisk :=
  ⟨(oslSolve c m).correct w, oslRadius c r ((oslSolve c m).correct w)⟩

/-- The check of `oslDisk_contains`: the solve is nonsingular, the correction of `w` has a
nonzero denominator, the definitions `cᵢ` are pairwise distinct, the tolerances are nonnegative,
and `oslNodeBound < 1`. The tolerance disks `‖xᵢ - cᵢ‖ ≤ rᵢ` may overlap: `oslNodeBound < 1`
already keeps the true standards apart (`oslDisk_contains`). -/
@[expose] def oslDiskCheck (c m : Fin 3 → ℚi) (w : ℚi) (r : Fin 3 → ℚ) : Bool :=
  decide (oslDenom c m ≠ 0) &&
    decide ((oslSolve c m).R + (oslSolve c m).S * (w - (oslSolve c m).D) ≠ 0) &&
    decide (∀ i j : Fin 3, i ≠ j → c i ≠ c j) &&
    decide (∀ i, 0 ≤ r i) &&
    decide (oslNodeBound c r ((oslSolve c m).correct w) < 1)

/-- **The OSL disk is sound.** If `oslDiskCheck c m w r` accepts, then for every error box `e`
over `ℂ`, all true standards `xᵢ` within `rᵢ` of the definitions `cᵢ`, and every load `z`, if
`e` reads the standards as `m` and the load as `w` (with `1 - S xᵢ ≠ 0` and `1 - S z ≠ 0`), then
the true load lies in `oslDisk c m w r`. -/
theorem oslDisk_contains {c m : Fin 3 → ℚi} {w : ℚi} {r : Fin 3 → ℚ}
    (h : oslDiskCheck c m w r = true) {e : OnePortError ℂ} {x : Fin 3 → ℂ} {z : ℂ}
    (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i) (hS : ∀ i, 1 - e.S * x i ≠ 0)
    (hz : 1 - e.S * z ≠ 0) (hm : ∀ i, e.measure (x i) = toComplex (m i))
    (hw : e.measure z = toComplex w) : (oslDisk c m w r).Contains z := by
  simp only [oslDiskCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hPw⟩, hc⟩, -⟩, h1⟩ := h
  have hmx : (fun i => e.measure (x i)) = fun i => toComplex (m i) := funext hm
  have hcC (i j : Fin 3) (hij : i ≠ j) : toComplex (c i) ≠ toComplex (c j) := fun he =>
    hc i j hij (toComplex.toRingHom.injective he)
  have hd' : oslDenom (fun i => toComplex (c i)) (fun i => e.measure (x i)) ≠ 0 := by
    rw [hmx, ← map_oslDenom]
    exact (map_ne_zero toComplex).2 hd
  have hPw' := (map_ne_zero toComplex).2 hPw
  rw [map_correctDen, ← hw, ← hmx] at hPw'
  set g := (oslSolve c m).correct w with hg
  have hgC : (oslSolve (fun i => toComplex (c i)) fun i => e.measure (x i)).correct (e.measure z) =
      toComplex g := by
    rw [hmx, hw, hg, map_correct_oslSolve]
  have hr (i : Fin 3) : (0 : ℝ) ≤ r i := (norm_nonneg _).trans (hx i)
  have hK (i : Fin 3) : ‖nodeFactor (fun j => toComplex (c j)) (toComplex g) i‖ ≤
      gaussNormAbove (nodeFactor c g i) := by
    rw [← map_nodeFactor]
    exact norm_toComplex_le_sqrtAbove _
  have hs : ∑ i, (r i : ℝ) * ‖nodeFactor (fun j => toComplex (c j)) (toComplex g) i‖ ≤
      (oslNodeBound c r g : ℝ) := by
    rw [oslNodeBound]
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK i) (hr i)
  have h1' : (oslNodeBound c r g : ℝ) < 1 := by exact_mod_cast h1
  have hxne := ne_of_sum_nodeFactor_lt_one (c := fun j => toComplex (c j))
    (r := fun j => (r j : ℝ)) hcC hd' hPw' hx (by rw [hgC]; exact hs.trans_lt h1')
  have key := norm_sub_correct_oslSolve_le hxne
    ⟨hcC 0 1 (by decide), hcC 1 2 (by decide), hcC 2 0 (by decide)⟩
    hS hz hd' hPw' (r := fun i => (r i : ℝ)) hx
  rw [hgC] at key
  have hb := key (hs.trans_lt h1')
  rw [RatDisk.contains_iff]
  refine hb.trans ?_
  have hA (i : Fin 3) : ‖lagrangeFactor (fun j => toComplex (c j)) (toComplex g) i‖ ≤
      gaussNormAbove (lagrangeFactor c g i) := by
    rw [← map_lagrangeFactor]
    exact norm_toComplex_le_sqrtAbove _
  change _ ≤ ((oslRadius c r g : ℚ) : ℝ)
  rw [oslRadius, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  push_cast
  refine div_le_div₀ ?_ ?_ (by linarith) (by linarith)
  · exact Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (hr i) ((norm_nonneg _).trans (hA i)))
      (mul_nonneg (mul_nonneg (hr _) (hr _)) ((norm_nonneg _).trans (hK i)))
  · exact Finset.sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_left (hA i) (hr i))
      (mul_le_mul_of_nonneg_left (hK i) (mul_nonneg (hr _) (hr _)))

/-! ### Clients

One frequency, a made-up error box with directivity and source match of a few percent and
tracking near one, and tolerances `0.005` (short), `0.01` (open, a `± ΔC` on the fringing
capacitance at this frequency) and `0.02` (load, `|l_c| ≤ 0.02`). In the first two examples the
readings are generated by the error box from the definitions; the third takes definitions whose
tolerance disks overlap, with readings through the identity error box; the fourth generates the
readings from true standards `nearShortTrue` within the tolerances. -/

/-- The error box. -/
private def box : OnePortError ℚi := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- The tolerances of the short, the open and the load. -/
private def tol : Fin 3 → ℚ := ![0.005, 0.01, 0.02]

/-- Well-separated definitions: short `-1`, open `0.985 + 0.17 i`, load `0`. -/
private def wellSep : Fin 3 → ℚi := ![⟨-1, 0⟩, ⟨0.985, 0.17⟩, 0]

/-- An open defined close to the short: `-0.99 + 0.1 i`, at distance about `0.1`. -/
private def nearShort : Fin 3 → ℚi := ![⟨-1, 0⟩, ⟨-0.99, 0.1⟩, 0]

/-- The device. -/
private def dut : ℚi := ⟨0.3, -0.45⟩

/-- With well-separated definitions the check accepts and the certified radius is at most
`0.04`. -/
private example :
    oslDiskCheck wellSep (fun i => box.measure (wellSep i)) (box.measure dut) tol = true ∧
      (oslDisk wellSep (fun i => box.measure (wellSep i)) (box.measure dut) tol).radius ≤
        1 / 25 := by
  decide +kernel

/-- With the open defined close to the short the check still accepts, with a radius at most
`0.21`. -/
private example :
    oslDiskCheck nearShort (fun i => box.measure (nearShort i)) (box.measure dut) tol = true ∧
      (oslDisk nearShort (fun i => box.measure (nearShort i)) (box.measure dut) tol).radius ≤
        21 / 100 := by
  decide +kernel

/-- The tolerance disks need not be disjoint: with definitions `-1`, `-0.9`, `0`, tolerances
`0.06`, `0.06`, `0.01` (the first two disks overlap) and readings through the identity error box,
the check accepts. -/
private example :
    oslDiskCheck ![⟨-1, 0⟩, ⟨-0.9, 0⟩, 0] ![⟨-1, 0⟩, ⟨-0.9, 0⟩, 0] ⟨-0.95, 0⟩ ![0.06, 0.06, 0.01] =
        true ∧
      QuadraticAlgebra.norm ((⟨-1, 0⟩ : ℚi) - ⟨-0.9, 0⟩) < (0.06 + 0.06) ^ 2 := by
  decide +kernel

/-- True standards within the tolerances of `nearShort`, all passive (`|xᵢ| ≤ 1`). -/
private def nearShortTrue : Fin 3 → ℚi := ![⟨-0.997, -0.004⟩, ⟨-0.99, 0.11⟩, ⟨-0.02, 0⟩]

/-- **The ill-conditioned set is a real failure, not a loose bound**: with true standards within
the tolerances of `nearShort` (and passive), the corrected value of the device is off by more
than `0.15`, almost four times the radius certified for the well-separated set. The solve, the
correction and the readings are nonsingular, so this is not a division by zero. -/
private example :
    (∀ i, QuadraticAlgebra.norm (nearShortTrue i - nearShort i) ≤ tol i ^ 2 ∧
        QuadraticAlgebra.norm (nearShortTrue i) ≤ 1 ∧ 1 - box.S * nearShortTrue i ≠ 0) ∧
      1 - box.S * dut ≠ 0 ∧
      oslDenom nearShort (fun i => box.measure (nearShortTrue i)) ≠ 0 ∧
      (oslSolve nearShort fun i => box.measure (nearShortTrue i)).R +
          (oslSolve nearShort fun i => box.measure (nearShortTrue i)).S *
            (box.measure dut - (oslSolve nearShort fun i => box.measure (nearShortTrue i)).D) ≠
        0 ∧
      (3 / 20 : ℚ) ^ 2 < QuadraticAlgebra.norm
        ((oslSolve nearShort fun i => box.measure (nearShortTrue i)).correct (box.measure dut) -
          dut) := by
  decide +kernel

end Disk

end Cslib.Electrical.Reflectometer
