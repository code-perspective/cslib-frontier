/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Real.Sqrt

/-!
# Overlap bounds distinguishability

Two unit states with a large overlap give nearly the same probability to every set of outcomes:
`|⟨ψ, φ⟩|² + (P_ψ(S) - P_φ(S))² ≤ 1` (`Cslib.Quantum.norm_inner_sq_add_sq_measureProb_sub_le_one`).
This is how an adversary argument turns a bound on overlaps into a bound on the success
probability of a measurement. In particular, states that a measurement tells apart with error
`ε ≤ 1/2` have overlap at most `2√(ε(1-ε))`
(`Cslib.Quantum.norm_inner_le_two_mul_sqrt_of_measureProb`, [Ambainis2002], Lemma 1). Since
`1 - |⟨ψ, φ⟩|² ≤ ‖ψ - φ‖²`, the probability of every set of outcomes also moves by at most the
distance between the states (`Cslib.Quantum.abs_measureProb_sub_le_norm_sub`).

## Main results

* `Cslib.Quantum.norm_inner_sq_add_sq_measureProb_sub_le_one`: `|⟨ψ, φ⟩|² + (p - q)² ≤ 1`.
* `Cslib.Quantum.abs_measureProb_sub_le_norm_sub_smul`,
  `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`:
  `|P_ψ(S) - P_φ(S)| ≤ ‖ψ - z • φ‖` (and `z = 1`) for unit states.
* `Cslib.Quantum.abs_measureProb_sub_le_norm_sub_smul_of_norm_eq`,
  `Cslib.Quantum.abs_measureProb_sub_le_norm_sub_of_norm_eq_le_one`:
  `|P_ψ(S) - P_φ(S)| ≤ ‖ψ‖ * ‖ψ - z • φ‖` for equal-norm states (and `≤ ‖ψ - φ‖` when `‖ψ‖ ≤ 1`).
* `Cslib.Quantum.abs_sqrt_measureProb_sub_le_norm_sub`:
  `|√(measureProb ψ S) - √(measureProb φ S)| ≤ ‖ψ - φ‖` for arbitrary (not necessarily unit) states.
* `Cslib.Quantum.norm_inner_le_two_mul_sqrt_of_measureProb`: `|⟨ψ, φ⟩| ≤ 2√(ε(1-ε))` when a
  measurement accepts `ψ` with probability at least `1 - ε` and `φ` with probability at most
  `ε ≤ 1/2`.
* `Cslib.Quantum.one_sub_two_mul_sqrt_nonneg`: the resulting factor `1 - 2√(ε(1-ε))` is
  nonnegative.

## References

* [A. Ambainis, *Quantum lower bounds by quantum arguments*][Ambainis2002]
-/

public section

namespace Cslib.Quantum

open Finset

/-- **Overlap and distinguishability**: for unit states `ψ` and `φ` and a set `S` of outcomes,
`|⟨ψ, φ⟩|² + (P_ψ(S) - P_φ(S))² ≤ 1`. Splitting the overlap along `S` and its complement and
applying Cauchy–Schwarz to each part bounds it by `√(pq) + √((1-p)(1-q))`, where `p` and `q` are
the probabilities of `S`. -/
theorem norm_inner_sq_add_sq_measureProb_sub_le_one {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (S : Finset ι) :
    ‖inner ℂ ψ φ‖ ^ 2 + (measureProb ψ S - measureProb φ S) ^ 2 ≤ 1 := by
  classical
  set p := measureProb ψ S
  set q := measureProb φ S
  have hp1 : measureProb ψ Sᶜ = 1 - p := by rw [measureProb_compl, hψ, one_pow]
  have hq1 : measureProb φ Sᶜ = 1 - q := by rw [measureProb_compl, hφ, one_pow]
  -- Cauchy–Schwarz on `S` and on its complement
  have hcs (T : Finset ι) : ‖∑ k ∈ T, (starRingEnd ℂ) (ψ.ofLp k) * φ.ofLp k‖ ≤
      √(measureProb ψ T) * √(measureProb φ T) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsplit : inner ℂ ψ φ = ∑ k ∈ S, (starRingEnd ℂ) (ψ.ofLp k) * φ.ofLp k +
      ∑ k ∈ Sᶜ, (starRingEnd ℂ) (ψ.ofLp k) * φ.ofLp k := by
    rw [sum_add_sum_compl, PiLp.inner_apply]
    simp only [RCLike.inner_apply']
  have hinner : ‖inner ℂ ψ φ‖ ≤ √p * √q + √(1 - p) * √(1 - q) := by
    rw [hsplit, ← hp1, ← hq1]
    exact (norm_add_le _ _).trans (add_le_add (hcs S) (hcs Sᶜ))
  -- the algebra of two unit vectors in the plane
  set a := √p; set a' := √(1 - p); set b := √q; set b' := √(1 - q)
  have ha : a ^ 2 = p := Real.sq_sqrt (measureProb_nonneg _ _)
  have ha' : a' ^ 2 = 1 - p := Real.sq_sqrt (hp1 ▸ measureProb_nonneg _ _)
  have hb : b ^ 2 = q := Real.sq_sqrt (measureProb_nonneg _ _)
  have hb' : b' ^ 2 = 1 - q := Real.sq_sqrt (hq1 ▸ measureProb_nonneg _ _)
  have hn : a ^ 2 + a' ^ 2 = 1 := by rw [ha, ha']; ring
  have hm : b ^ 2 + b' ^ 2 = 1 := by rw [hb, hb']; ring
  have hsum : (a * b + a' * b') ^ 2 + (a * b' - a' * b) ^ 2 = 1 := by
    rw [add_comm, ← sq_add_sq_mul_sq_add_sq, hn, add_comm (b' ^ 2), hm, one_mul]
  have hcross : (a * b' + a' * b) ^ 2 ≤ 1 := calc
    _ ≤ (a * b - a' * b') ^ 2 + _ := le_add_of_nonneg_left (sq_nonneg _)
    _ = 1 := by rw [← sq_add_sq_mul_sq_add_sq, hn, hm, one_mul]
  have hdiff : p - q = (a * b' - a' * b) * (a * b' + a' * b) := by
    rw [show p - q = p * (1 - q) - (1 - p) * q by ring, ← hb', ← ha', ← ha, ← hb]; ring
  have h₁ : ‖inner ℂ ψ φ‖ ^ 2 ≤ (a * b + a' * b') ^ 2 := by gcongr
  have h₂ : (p - q) ^ 2 ≤ (a * b' - a' * b) ^ 2 := by
    rw [hdiff, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcross
  exact (add_le_add h₁ h₂).trans_eq hsum

/-- **Nearby unit states up to scalar multiple give nearby measurement probabilities**: for unit
states `ψ` and `φ`, any scalar `z : ℂ` (in particular a unit phase), and any outcome set `S`,
`|P_ψ(S) - P_φ(S)| ≤ ‖ψ - z • φ‖`. By the overlap bound and Cauchy–Schwarz,
`(P_ψ(S) - P_φ(S))² ≤ 1 - |⟨ψ, φ⟩|² ≤ 1 - 2 ‖z‖ |⟨ψ, φ⟩| + ‖z‖² ≤ ‖ψ - z • φ‖²`. -/
theorem abs_measureProb_sub_le_norm_sub_smul {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (z : ℂ) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ ‖ψ - z • φ‖ := by
  have hov := norm_inner_sq_add_sq_measureProb_sub_le_one hψ hφ S
  have hnorm : ‖ψ - z • φ‖ ^ 2 = 1 - 2 * RCLike.re (z * inner ℂ ψ φ) + ‖z‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hψ, norm_smul, hφ, mul_one, inner_smul_right]
    ring
  have hre : RCLike.re (z * inner ℂ ψ φ) ≤ ‖z‖ * ‖inner ℂ ψ φ‖ :=
    (RCLike.re_le_norm _).trans_eq (norm_mul z (inner ℂ ψ φ))
  have hsq : (measureProb ψ S - measureProb φ S) ^ 2 ≤ ‖ψ - z • φ‖ ^ 2 := by
    linarith [sq_nonneg (‖z‖ - ‖inner ℂ ψ φ‖),
      show (‖z‖ - ‖inner ℂ ψ φ‖) ^ 2 =
        ‖z‖ ^ 2 - 2 * (‖z‖ * ‖inner ℂ ψ φ‖) + ‖inner ℂ ψ φ‖ ^ 2 by ring]
  exact abs_le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Nearby states give nearby measurement probabilities**: for unit states `ψ` and `φ` and a set
`S` of outcomes, `|P_ψ(S) - P_φ(S)| ≤ ‖ψ - φ‖`. By the overlap bound,
`(P_ψ(S) - P_φ(S))² ≤ 1 - |⟨ψ, φ⟩|² ≤ 2 - 2 |⟨ψ, φ⟩| ≤ 2 - 2 Re ⟨ψ, φ⟩ = ‖ψ - φ‖²`. -/
theorem abs_measureProb_sub_le_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ ‖ψ - φ‖ := by
  have h := abs_measureProb_sub_le_norm_sub_smul hψ hφ 1 S
  rwa [one_smul] at h

/-- **Nearby equal-norm states up to scalar multiple give nearby measurement probabilities**: if
`‖ψ‖ = ‖φ‖`, then `|P_ψ(S) - P_φ(S)| ≤ ‖ψ‖ * ‖ψ - z • φ‖` for every scalar `z : ℂ`. -/
theorem abs_measureProb_sub_le_norm_sub_smul_of_norm_eq {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (heq : ‖ψ‖ = ‖φ‖) (z : ℂ) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ ‖ψ‖ * ‖ψ - z • φ‖ := by
  by_cases h0 : ‖ψ‖ = 0
  · have hψ0 : ψ = 0 := norm_eq_zero.mp h0
    have hφ0 : φ = 0 := norm_eq_zero.mp (heq.symm.trans h0)
    simp only [hψ0, hφ0, smul_zero, sub_self, measureProb, WithLp.ofLp_zero, Pi.zero_apply,
      zero_pow two_ne_zero, sum_const_zero, abs_zero, norm_zero, zero_mul, le_rfl]
  · let r : ℂ := ((‖ψ‖⁻¹ : ℝ) : ℂ)
    have hr : ‖r‖ = ‖ψ‖⁻¹ := by
      simp only [r, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ψ))]
    have hψ' : ‖r • ψ‖ = 1 := by rw [norm_smul, hr, inv_mul_cancel₀ h0]
    have hφ' : ‖r • φ‖ = 1 := by rw [norm_smul, hr, ← heq, inv_mul_cancel₀ h0]
    have hunit := abs_measureProb_sub_le_norm_sub_smul hψ' hφ' z S
    rw [measureProb_smul, measureProb_smul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
      ← smul_comm r z φ, ← smul_sub, norm_smul, hr] at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖ψ‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul, sq, mul_assoc,
      mul_inv_cancel_left₀ h0] at hmul
    exact hmul

/-- **Nearby equal-norm subnormalized states give nearby measurement probabilities**: if
`‖ψ‖ = ‖φ‖` and `‖ψ‖ ≤ 1`, then `|P_ψ(S) - P_φ(S)| ≤ ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le_norm_sub_of_norm_eq_le_one {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (heq : ‖ψ‖ = ‖φ‖) (hψ : ‖ψ‖ ≤ 1) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ ‖ψ - φ‖ := by
  have h := (abs_measureProb_sub_le_norm_sub_smul_of_norm_eq heq 1 S).trans
    (mul_le_of_le_one_left (norm_nonneg _) hψ)
  rwa [one_smul] at h

/-- **Square-root measurement-probability continuity**: for any two states `ψ` and `φ` (not
necessarily unit) and any set `S` of outcomes, `|√(measureProb ψ S) - √(measureProb φ S)| ≤
‖ψ - φ‖`. -/
theorem abs_sqrt_measureProb_sub_le_norm_sub {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) (S : Finset ι) :
    |√(measureProb ψ S) - √(measureProb φ S)| ≤ ‖ψ - φ‖ := by
  have h1 : √(measureProb ψ S) = ‖restrictOutcomes S ψ‖ := by
    rw [← norm_restrictOutcomes_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : √(measureProb φ S) = ‖restrictOutcomes S φ‖ := by
    rw [← norm_restrictOutcomes_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, h2]
  calc
    |‖restrictOutcomes S ψ‖ - ‖restrictOutcomes S φ‖|
        ≤ ‖restrictOutcomes S ψ - restrictOutcomes S φ‖ := abs_norm_sub_norm_le _ _
    _ = ‖restrictOutcomes S (ψ - φ)‖ := by rw [← map_sub]
    _ ≤ ‖ψ - φ‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_restrictOutcomes_sq, ← measureProb_univ]
      exact measureProb_le_measureProb_univ (ψ - φ) S

/-- **Distinguishable states have small overlap** [Ambainis2002], Lemma 1: if a measurement
accepts the unit state `ψ` with probability at least `1 - ε` and the unit state `φ` with
probability at most `ε ≤ 1/2`, then `|⟨ψ, φ⟩| ≤ 2√(ε(1-ε))`. -/
theorem norm_inner_le_two_mul_sqrt_of_measureProb {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {S : Finset ι} {ε : ℝ}
    (h₁ : 1 - ε ≤ measureProb ψ S) (h₂ : measureProb φ S ≤ ε) (hε : 2 * ε ≤ 1) :
    ‖inner ℂ ψ φ‖ ≤ 2 * √(ε * (1 - ε)) := by
  have hov := norm_inner_sq_add_sq_measureProb_sub_le_one hψ hφ S
  have hε0 : 0 ≤ ε := (measureProb_nonneg φ S).trans h₂
  have hgap : (1 - 2 * ε) ^ 2 ≤ (measureProb ψ S - measureProb φ S) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hc : (2 * √(ε * (1 - ε))) ^ 2 = 4 * (ε * (1 - ε)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hε0 (by linarith))]; norm_num
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [hc]
  linarith [show 4 * (ε * (1 - ε)) = 1 - (1 - 2 * ε) ^ 2 by ring]

/-- The factor `1 - 2√(ε(1-ε))` of the adversary bounds is nonnegative, as `ε (1 - ε) ≤ 1/4`. -/
theorem one_sub_two_mul_sqrt_nonneg (ε : ℝ) : 0 ≤ 1 - 2 * √(ε * (1 - ε)) := by
  have : √(ε * (1 - ε)) ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 <| by
    linarith [sq_nonneg (1 - 2 * ε), show (1 - 2 * ε) ^ 2 = 1 - 4 * (ε * (1 - ε)) by ring]
  linarith

end Cslib.Quantum

namespace Cslib.ForMathlib

/-- Weighted AM–GM: for `w² ≤ a b` with `a, b, x, y ≥ 0`, `2 w (x y) ≤ a x² + b y²`. -/
theorem two_mul_mul_le_of_sq_le_mul {w x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : w ^ 2 ≤ a * b) :
    2 * w * (x * y) ≤ a * x ^ 2 + b * y ^ 2 := by
  have hw : w ≤ √a * √b := (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_mul ha b)
  calc
    2 * w * (x * y) ≤ 2 * (√a * √b) * (x * y) := by gcongr
    _ = 2 * (√a * x) * (√b * y) := by ring
    _ ≤ (√a * x) ^ 2 + (√b * y) ^ 2 := two_mul_le_add_sq _ _
    _ = a * x ^ 2 + b * y ^ 2 := by simp [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

end Cslib.ForMathlib
