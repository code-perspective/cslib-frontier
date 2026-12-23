/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Basic
public import CslibFrontier.Init
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# ALOV Local-to-Global Theorem and Log-Concavity of Lorentzian Polynomials

Proves that every Lorentzian polynomial has a Hessian with at most one positive eigenvalue
throughout the positive orthant `posOrthant σ` and, when nonzero, is log-concave on
`posOrthant σ` (Anari–Liu–Oveis Gharan–Vinzant 2024; Brändén–Huh 2020).

## Main results

* `Cslib.Lorentzian.IsLorentzian.concaveOn_log_and_hessian`: log-concavity (for nonzero
  polynomials) and unconditional positive-orthant Lorentzian Hessian of every Lorentzian
  polynomial.

## Implementation notes

The positive-orthant Hessian bound proceeds by induction on degree using the weighted Markov
operator `M` induced by `MvPolynomial.hessian w P` on the active coordinate set
`S = {i | pderiv i P ≠ 0}`. The finite-dimensional Rayleigh-quotient maximization on `{1}⊥` is
factored into `exists_rayleigh_eigenvector_on_orth`, isolating compactness and first-order
optimality from the M-convex connectivity cut (`mconvex_graph_connected`).
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open Cslib.ForMathlib.MvPolynomial.IsHomogeneous (dotProduct_gradient hessian_mulVec_self)
open scoped BigOperators

section LogConcavity

variable {σ : Type*}

/-- Connectivity of the second-derivative graph of a degree-`(d + 3)` polynomial with M-convex
support: no nontrivial cut `(A, S \ A)` of active variables can have all cross-partials zero. -/
private lemma mconvex_graph_connected [Fintype σ] [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3))
    (hmc : IsMConvexSupport P.support) {S A : Finset σ}
    (hS : S = Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0))
    (hAS : A ⊆ S) (hA_ne : A.Nonempty) (hB_ne : (S \ A).Nonempty)
    (hcut : ∀ i ∈ A, ∀ j ∈ S \ A, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0) :
    False := by
  have hmemS {k γ} (hγ : γ ∈ P.support) (hk : 0 < γ k) : k ∈ S :=
    hS ▸ mem_filter.mpr ⟨mem_univ k, support_nonempty.mp
      ⟨γ - Finsupp.single k 1, (mem_support_pderiv_iff k _).mpr <| by
        rwa [tsub_add_cancel_of_le (finsupp_single_le_of_pos hk)]⟩⟩
  have hno_cross {γ} (hγ : γ ∈ P.support) {i j} (hi : i ∈ A) (hj : j ∈ S \ A) :
      γ i = 0 ∨ γ j = 0 := by
    by_contra h
    have hne : i ≠ j := fun he => (mem_sdiff.mp hj).2 (he ▸ hi)
    have hmem : γ - Finsupp.single i 1 - Finsupp.single j 1 ∈ (pderiv i (pderiv j P)).support :=
      (mem_support_pderiv_iff i _).mpr <| (mem_support_pderiv_iff j _).mpr <|
        (show γ - Finsupp.single i (1 : ℕ) - Finsupp.single j 1 + Finsupp.single i 1 +
          Finsupp.single j 1 = γ from Finsupp.ext fun k => by grind [Finsupp.tsub_apply]).symm ▸ hγ
    exact notMem_empty _ (hcut i hi j hj ▸ hmem)
  have hpick {k} (hk : k ∈ S) : ∃ μ ∈ P.support, 0 < μ k := by
    have hk' := (Finset.mem_filter.mp (hS ▸ hk)).2
    obtain ⟨μ', hμ'⟩ := support_nonempty.mpr hk'
    exact ⟨μ' + Finsupp.single k 1, (mem_support_pderiv_iff k μ').mp hμ', by simp⟩
  obtain ⟨i₀, hi₀⟩ := hA_ne
  obtain ⟨j₀, hj₀⟩ := hB_ne
  obtain ⟨α, hα, hαi₀⟩ := hpick (hAS hi₀)
  obtain ⟨β, hβ, hβj₀⟩ := hpick (mem_sdiff.mp hj₀).1
  have hβi₀ : β i₀ = 0 := (hno_cross hβ hi₀ hj₀).resolve_right hβj₀.ne'
  obtain ⟨j, hj, hγ⟩ := hmc α hα β hβ i₀ (by omega)
  have hjB : j ∈ S \ A := mem_sdiff.mpr ⟨hmemS hβ (by omega), fun hjA =>
    absurd (hno_cross hβ hjA hj₀) (by omega)⟩
  have hα_out {k} (hk : k ∉ A) : α k = 0 := Classical.byContradiction fun hk0 =>
    absurd (hno_cross hα hi₀ (mem_sdiff.mpr ⟨hmemS hα (Nat.pos_of_ne_zero hk0), hk⟩)) (by omega)
  set γ := α - Finsupp.single i₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
  have hsum_γ := sum_eq_of_mem_support hdeg hγ
  have h1 : ∑ k : σ, γ k = 1 :=
    (Finset.sum_eq_single_of_mem j (mem_univ j) fun k _ hkj =>
      if hkA : k ∈ A then (hno_cross hγ hkA hjB).resolve_right (by simp [γ])
      else by grind [hα_out hkA, Finsupp.tsub_apply]).trans <| by
      have hji₀ : j ≠ i₀ := fun he => (mem_sdiff.mp hjB).2 (he ▸ hi₀)
      grind [hα_out (mem_sdiff.mp hjB).2, Finsupp.tsub_apply]
  omega

/-- Every nonzero vector `π`-orthogonal to `1` on a finite type attains a strictly positive
maximum and is not constant. -/
private lemma exists_pos_max_ne_const [Fintype σ] {π u : σ → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hnorm : 0 < ∑ i, π i * u i * u i) (horth : ∑ i, π i * u i = 0) :
    ∃ i_max j₀ : σ, 0 < u i_max ∧ (∀ j, u j ≤ u i_max) ∧ u j₀ < u i_max := by
  have hne : (Finset.univ : Finset σ).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => by
    simp [h] at hnorm
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ u hne
  have ha_pos : 0 < u i_max := lt_of_not_ge fun hle0 => by
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
      nlinarith [hπ_pos j, hi_max j (mem_univ j)]).mp horth
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ =>
      mul_eq_zero_of_left (hzero i (mem_univ i)) (u i)]
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ i, π i * u i := Finset.sum_pos (fun i _ => by
    rw [le_antisymm (hi_max i (mem_univ i)) (hall i_max i ha_pos (fun j => hi_max j (mem_univ j)))]
    exact mul_pos (hπ_pos i) ha_pos) hne
  linarith

/-- Spectral theorem on `{p}⊥` for a symmetric matrix `H` with `H *ᵥ w = p` (`w, p > 0`):
if `y` is `p`-orthogonal and has strictly positive `H`-quadratic form, then `H` has a nonzero
eigenvector `w * u` orthogonal to `p` with positive eigenvalue `lam > 0`. -/
private lemma exists_rayleigh_eigenvector_on_orth [Fintype σ]
    {H : Matrix σ σ ℝ} {w p : σ → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 < p i) (hH : H.IsSymm) (hHw : H.mulVec w = p)
    {y : σ → ℝ} (hy_orth : dotProduct y p = 0) (hy_pos : 0 < dotProduct y (H.mulVec y)) :
    ∃ u : σ → ℝ, ∃ lam : ℝ,
      0 < ∑ i, w i * p i * u i * u i ∧ ∑ i, w i * p i * u i = 0 ∧ 0 < lam ∧
      (∀ i, ∑ j, H i j * (w j * u j) = lam * p i * u i) := by
  classical
  let s (i : σ) : ℝ := Real.sqrt (w i) / Real.sqrt (p i)
  let r (i : σ) : ℝ := Real.sqrt (w i) * Real.sqrt (p i)
  have hs_pos (i : σ) : 0 < s i := div_pos (Real.sqrt_pos.mpr (hw i)) (Real.sqrt_pos.mpr (hp i))
  have hr_pos (i : σ) : 0 < r i := mul_pos (Real.sqrt_pos.mpr (hw i)) (Real.sqrt_pos.mpr (hp i))
  have hr_sq (i : σ) : r i * r i = w i * p i := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i).le, Real.mul_self_sqrt (hp i).le]
  have hsr (i : σ) : s i * r i = w i := by
    simp only [s, r, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hp i)).ne', Real.mul_self_sqrt (hw i).le]
  have hsp (i : σ) : s i * p i = r i := by
    simp only [s, r, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr (hp i)).ne', mul_assoc,
      Real.mul_self_sqrt (hp i).le]
  let D : Matrix σ σ ℝ := diagonal s
  let A : Matrix σ σ ℝ := D * H * D
  have hA : A.IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, A, D, hH.eq, Matrix.mul_assoc]
  have hDp : D.mulVec p = r := funext fun i => by simpa only [D, mulVec_diagonal] using hsp i
  have hDr : D.mulVec r = w := funext fun i => by simpa only [D, mulVec_diagonal] using hsr i
  have hAr : A.mulVec r = r := by simp only [A, Matrix.mul_assoc, ← mulVec_mulVec, hDr, hHw, hDp]
  let z (i : σ) : ℝ := y i / s i
  have hDz : D.mulVec z = y := funext fun i => by
    simp only [D, mulVec_diagonal, z, mul_div_cancel₀ _ (hs_pos i).ne']
  have hrz : dotProduct r z = 0 := by
    rw [← hDp, dotProduct_comm, dotProduct_mulVec_symm (isSymm_diagonal s), hDz,
      dotProduct_comm, hy_orth]
  have hzAz : 0 < dotProduct z (A.mulVec z) := by
    rwa [show dotProduct z (A.mulVec z) = dotProduct y (H.mulVec y) by
      dsimp only [A]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hDz, dotProduct_mulVec,
        ← mulVec_transpose, diagonal_transpose, hDz]]
  let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
  let c : σ → ℝ := Uᵀ.mulVec z
  have hspec : ∑ _ : σ, (0 : ℝ) < ∑ k, hA.eigenvalues k * (c k) ^ 2 := by
    rw [sum_const_zero]
    refine hzAz.trans_eq ?_
    conv_lhs => rw [show A = U * diagonal hA.eigenvalues * Uᵀ by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [c, dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun k _ => by ring
  obtain ⟨k, _, hk⟩ := exists_lt_of_sum_lt hspec
  set μ := hA.eigenvalues k
  let e : σ → ℝ := ⇑(hA.eigenvectorBasis k)
  have hAe : A.mulVec e = μ • e := hA.mulVec_eigenvectorBasis k
  have hrr_pos : 0 < dotProduct r r :=
    sum_pos (fun i _ => mul_pos (hr_pos i) (hr_pos i)) ⟨k, mem_univ k⟩
  have hre : μ * dotProduct r e = dotProduct r e := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hAe, dotProduct_mulVec, ← mulVec_transpose,
      ← conjTranspose_eq_transpose_of_trivial, hA.eq, hAr]
  let v : σ → ℝ := e - (dotProduct r e / dotProduct r r) • r
  have hrv : dotProduct r v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hrr_pos.ne', sub_self]
  have hAv : A.mulVec v = μ • v := by
    simp only [v, mulVec_sub, mulVec_smul, hAe, hAr, smul_sub, smul_smul,
      show μ * (dotProduct r e / dotProduct r r) = dotProduct r e / dotProduct r r by
        rw [← mul_div_assoc, hre]]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (show v ≠ 0 from fun h0 => by
    have hck : c k = 0 := by
      simpa [v, hrz, show dotProduct e z = c k from rfl] using congrArg (dotProduct · z) h0
    simp [hck] at hk)
  let u (i : σ) : ℝ := v i / r i
  have hru (i : σ) : r i * u i = v i := mul_div_cancel₀ _ (hr_pos i).ne'
  refine ⟨u, μ, ?_, ?_, pos_of_mul_pos_left hk (sq_nonneg _), fun i => ?_⟩
  · rw [show ∑ i, w i * p i * u i * u i = ∑ i, v i * v i from sum_congr rfl fun i _ => by
      rw [← hr_sq i, show r i * r i * u i * u i = (r i * u i) * (r i * u i) by ring, hru i]]
    exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, mem_univ i₀, mul_self_pos.mpr hi₀⟩
  · exact (sum_congr rfl fun i _ => by rw [← hr_sq i, mul_assoc, hru i]).trans hrv
  · refine mul_left_cancel₀ (hs_pos i).ne' ?_
    have hAi := congrFun hAv i
    simp only [A, Matrix.mul_assoc, ← mulVec_mulVec,
      show D.mulVec v = fun j => w j * u j from funext fun j => by
        simp only [D, mulVec_diagonal, ← hru j, ← mul_assoc, hsr j],
      D, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hAi
    rw [show s i * ∑ j, H i j * (w j * u j) = μ * v i from hAi,
      show s i * (μ * p i * u i) = μ * (s i * p i) * u i by ring, hsp i, mul_assoc, hru i]

variable [Fintype σ]

/-- Weighted sum of partial-derivative Hessian quadratic forms equals `m` times the Hessian
quadratic form for degree-`(m + 2)` homogeneous `P`. -/
private lemma sum_hessian_pderiv_quad {m : ℕ} {P : MvPolynomial σ ℝ}
    (hdeg : P.IsHomogeneous (m + 2)) (w v : σ → ℝ) :
    ∑ i : σ, w i * dotProduct v ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec v) =
      (m : ℝ) * dotProduct v ((MvPolynomial.hessian w P).mulVec v) := by
  simp only [dotProduct, mulVec, MvPolynomial.hessian, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j : σ, ∑ k : σ, v j * v k *
      dotProduct (gradient w (pderiv j (pderiv k P))) w
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun k _ => by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [gradient]
        rw [MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm j i]
        ring
  · simp_rw [fun j k =>
      dotProduct_gradient (d := m) ((hdeg.pderiv (i := k)).pderiv (i := j)) w]
    sum_ring

/-- ALOV local-to-global theorem: every Lorentzian polynomial has a Hessian with at most one
positive eigenvalue at every point of `posOrthant σ`. -/
private lemma isLorentzian_hessian_posOrthant :
    ∀ {d : ℕ} {P : MvPolynomial σ ℝ}, IsLorentzian d P →
      ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P)
  | 0, _, hP, w, _ | 1, _, hP, w, _ =>
    hessian_eq_zero_of_deg_le_one hP.isHomogeneous (by omega) w ▸ hasAtMostOnePosEig_zero
  | 2, _, hP, w, _ => by
    simpa only [hessian_eq_zero_eval_of_deg_two hP.isHomogeneous w, iterPDeriv_zero] using
      hP.hessian_hasAtMostOnePosEig 0 (by simp)
  | d + 3, P, hP, w, hw => by
    classical
    let H := hessian w P
    have hHsym : H.IsSymm := hessian_isSymm P w
    let S : Finset σ := univ.filter (fun i => pderiv i P ≠ 0)
    let p (i : σ) : ℝ := (d + 2 : ℝ) * eval w (pderiv i P)
    have hpderiv_zero {i} (hi : i ∉ S) : pderiv i P = 0 := by simpa [S] using hi
    have hp_pos (i : S) : 0 < p ↑i := mul_pos (by positivity)
      (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.coeff_nonneg ↑i)
        (mem_filter.mp i.property).2 hw)
    have hH_zero {i} (hi : i ∉ S) (j : σ) : H i j = 0 := by
      simp [H, hessian, pderiv_comm i j, hpderiv_zero hi]
    have hsumS (f : σ → ℝ) (hf : ∀ i ∉ S, f i = 0) : ∑ i : S, f ↑i = ∑ i : σ, f i :=
      (sum_coe_sort S f).trans (sum_subset (subset_univ S) fun i _ hi => hf i hi)
    have hsum_S (i : σ) (f : σ → ℝ) : ∑ j : S, H i ↑j * f ↑j = ∑ j : σ, H i j * f j :=
      hsumS (fun j => H i j * f j) fun j hj =>
        mul_eq_zero_of_left ((hHsym.apply i j).symm.trans (hH_zero hj i)) _
    have heuler (i : σ) : ∑ j : σ, H i j * w j = p i := by
      simpa [H, p, mulVec, dotProduct, gradient] using
        congrFun (hessian_mulVec_self hP.isHomogeneous w) i
    let HS : Matrix S S ℝ := H.submatrix Subtype.val Subtype.val
    refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun y hy => not_lt.mp fun hy_pos => ?_
    obtain ⟨uStar, lam, hu_pos, hu_orth, hlam_pos, hSeig⟩ :=
      exists_rayleigh_eigenvector_on_orth (H := HS) (w := fun i => w ↑i) (p := fun i => p ↑i)
        (fun i => hw ↑i) hp_pos (Matrix.ext fun i j => hHsym.apply ↑i ↑j)
        (funext fun i => (hsum_S ↑i w).trans (heuler ↑i))
        ((hsumS (fun i => y i * p i) fun i hi => by simp [p, hpderiv_zero hi]).trans <| by
          simpa only [dotProduct, mulVec, heuler] using
            (dotProduct_mulVec_symm hHsym w y ▸ hy : dotProduct y (H.mulVec w) = 0))
        (by
          have hq := hsumS (fun i => y i * ∑ j, H i j * y j) fun i hi => by simp [hH_zero hi]
          simpa only [dotProduct, mulVec, HS, submatrix_apply, hsum_S, hq] using hy_pos)
    simp only [HS, submatrix_apply] at hSeig
    let wu (k : σ) : ℝ := if hk : k ∈ S then w k * uStar ⟨k, hk⟩ else 0
    have hHeig (i : S) : ∑ j : σ, H ↑i j * wu j = lam * p ↑i * uStar i :=
      (hsum_S ↑i wu).symm.trans <|
        (sum_congr rfl fun j _ => by simp only [wu, j.property, ↓reduceDIte]).trans (hSeig i)
    have hlam_ge : 1 ≤ lam := by
      have hwuHwu : dotProduct wu (H.mulVec wu) =
          lam * ∑ i : S, w ↑i * p ↑i * uStar i * uStar i := by
        rw [dotProduct, ← hsumS (fun i => wu i * (H.mulVec wu) i) fun i hi => by simp [wu, hi],
          mul_sum]
        exact sum_congr rfl fun i _ => by
          simp only [mulVec, dotProduct, wu, i.property, ↓reduceDIte, hHeig i]
          ring
      have hquad := (hsumS (fun i => w i * dotProduct wu ((hessian w (pderiv i P)).mulVec wu))
        fun i hi => by simp [hpderiv_zero hi, hessian_zero]).trans
        (by simpa only [H, Nat.cast_add, Nat.cast_one] using
          sum_hessian_pderiv_quad hP.isHomogeneous w wu)
      have hle : ∑ i : S, w ↑i * dotProduct wu ((hessian w (pderiv ↑i P)).mulVec wu) ≤
          (d + 1 : ℝ) * (lam ^ 2 * ∑ i : S, w ↑i * p ↑i * uStar i * uStar i) := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hHi := isLorentzian_hessian_posOrthant (hP.pderiv ↑i) w hw
        have hdeg' : (pderiv ↑i P).IsHomogeneous (d + 2) := hP.isHomogeneous.pderiv
        have hwHiw : dotProduct w ((hessian w (pderiv ↑i P)).mulVec w) = (d + 1 : ℝ) * p ↑i := by
          simpa [p, dotProduct_smul, dotProduct_comm w, dotProduct_gradient hdeg' w, add_assoc,
            one_add_one_eq_two] using congrArg (dotProduct w) (hessian_mulVec_self hdeg' w)
        have hwHiwu : dotProduct w ((hessian w (pderiv ↑i P)).mulVec wu) =
            (d + 1 : ℝ) * (lam * p ↑i * uStar i) := by
          rw [dotProduct_mulVec_symm hHi.isSymm, hessian_mulVec_self hdeg' w, dotProduct_smul,
            ← hHeig i, smul_eq_mul, show d + 2 - 1 = d + 1 by omega, Nat.cast_add, Nat.cast_one]
          exact congrArg _ (Finset.sum_congr rfl fun j _ => by
            simp only [gradient, H, hessian, pderiv_comm j ↑i, mul_comm])
        have hcs := hHi.cauchy_sylvester w wu (hwHiw ▸ mul_pos (by positivity) (hp_pos i))
        rw [hwHiw, hwHiwu] at hcs
        nlinarith [mul_pos (by positivity : (0 : ℝ) < d + 1) (hp_pos i), hw ↑i]
      nlinarith [mul_pos (by positivity : (0 : ℝ) < d + 1) (mul_pos hlam_pos hu_pos)]
    obtain ⟨i_max, j₀, ha_pos, hi_max, hj₀⟩ :=
      exists_pos_max_ne_const (fun i : S => mul_pos (hw ↑i) (hp_pos i)) hu_pos hu_orth
    set a := uStar i_max
    let A : Finset σ := S.filter fun i => if hi : i ∈ S then uStar ⟨i, hi⟩ = a else False
    refine mconvex_graph_connected hP.isHomogeneous hP.mConvexSupport rfl (A := A)
      (filter_subset _ S) ⟨↑i_max, by simp [A, i_max.property, a]⟩
      ⟨↑j₀, by simp [A, j₀.property, hj₀.ne]⟩ fun i hiA j hjB => ?_
    obtain ⟨hiS, hui⟩ := mem_filter.mp hiA
    obtain ⟨hjS, hjNA⟩ := mem_sdiff.mp hjB
    have hsum_diff : ∑ k : S, H i ↑k * w ↑k * (a - uStar k) = a * p i - lam * p i * a := by
      rw [← show uStar ⟨i, hiS⟩ = a by simpa only [hiS, ↓reduceDIte] using hui, ← hSeig ⟨i, hiS⟩,
        ← heuler i, ← hsum_S i w]
      sum_ring
    have hH_pos {k : σ} (h : pderiv i (pderiv k P) ≠ 0) : 0 < H i k :=
      eval_pos_of_nonneg_ne_zero
        (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.coeff_nonneg k) i) h hw
    by_contra hpd_ne
    nlinarith [mul_pos ha_pos (hp_pos ⟨i, hiS⟩), sum_pos' (fun (k : S) _ =>
      mul_nonneg (mul_nonneg ((eq_or_ne (pderiv i (pderiv ↑k P)) 0).elim
        (fun h0 => by simp [H, hessian, h0]) fun h0 => (hH_pos h0).le) (hw ↑k).le)
        (sub_nonneg.mpr (hi_max k)))
      ⟨⟨j, hjS⟩, mem_univ _, mul_pos (mul_pos (hH_pos hpd_ne) (hw j))
        (sub_pos.mpr <| (hi_max ⟨j, hjS⟩).lt_of_ne fun h =>
          hjNA (mem_filter.mpr ⟨hjS, by simp [show j ∈ S from hjS, h]⟩))⟩]

/-- Directional derivative along a line `t ↦ eval (x + t • v) P`. -/
private lemma hasDerivAt_eval_line (P : MvPolynomial σ ℝ) (x v : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (x + s • v) P)
      (∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add P Q ihP ihQ => simpa only [map_add, mul_add, Finset.sum_add_distrib] using ihP.fun_add ihQ
  | mul_X P i ihP =>
    have hXi : HasDerivAt (fun s => x i + s * v i) (v i) t := by
      simpa using (hasDerivAt_const t (x i)).fun_add ((hasDerivAt_id' t).mul_const (v i))
    convert ihP.fun_mul hXi using 1
    · ext s
      simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        apply_ite (eval (x + t • v)), map_zero, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      sum_ring

/-- A nonzero homogeneous polynomial with nonnegative coefficients whose Hessian has at most one
positive eigenvalue throughout `posOrthant σ` is log-concave on `posOrthant σ`. -/
private lemma concaveOn_log_of_hessian_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous d) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hP0 : P ≠ 0)
    (hhess : ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P)) :
    ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) := by
  refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
  let v : σ → ℝ := y - x
  let φ : ℝ → ℝ := fun t => MvPolynomial.eval (x + t • v) P
  let φ' : ℝ → ℝ := fun t => ∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)
  let φ'' : ℝ → ℝ := fun t => dotProduct v ((MvPolynomial.hessian (x + t • v) P).mulVec v)
  have hline (t : ℝ) : x + t • v = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hmem_orth {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • v ∈ posOrthant σ :=
    hline t ▸ convex_posOrthant σ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < φ t :=
    eval_pos_of_nonneg_ne_zero hnn hP0 (hmem_orth ht)
  have hdφ (t : ℝ) : HasDerivAt φ (φ' t) t := hasDerivAt_eval_line P x v t
  have hdφ' (t : ℝ) : HasDerivAt φ' (φ'' t) t := by
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_eval_line (MvPolynomial.pderiv i P) x v t).const_mul (v i) using 1
    simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian, MvPolynomial.pderiv_comm]
    sum_ring
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    (fun t ht => ((hdφ t).continuousAt.log (hφ_pos ht).ne').continuousWithinAt)
    (fun t ht => ((hdφ t).log (hφ_pos (interior_subset ht)).ne').hasDerivWithinAt)
    (fun t ht => ((hdφ' t).div (hdφ t) (hφ_pos (interior_subset ht)).ne').hasDerivWithinAt)
    (fun t ht => by
      have htIcc := interior_subset ht
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      by_cases hd : d ≤ 1
      · simp only [φ'', hessian_eq_zero_of_deg_le_one hdeg hd, zero_mulVec, dotProduct_zero]
        nlinarith [sq_nonneg (φ' t)]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
        have hHw := hhess (x + t • v) (hmem_orth htIcc)
        have hwHw : dotProduct (x + t • v) ((hessian (x + t • v) P).mulVec (x + t • v)) =
            (m + 2 : ℝ) * (m + 1 : ℝ) * φ t := by
          rw [hessian_mulVec_self hdeg, dotProduct_smul, dotProduct_comm, dotProduct_gradient hdeg]
          simp only [φ, show 2 + m - 1 = m + 1 by omega, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
            Nat.cast_one]
          ring
        have hwHv : dotProduct (x + t • v) ((hessian (x + t • v) P).mulVec v) =
            (m + 1 : ℝ) * φ' t := by
          rw [dotProduct_mulVec_symm hHw.isSymm, hessian_mulVec_self hdeg, dotProduct_smul]
          simp only [dotProduct, gradient, φ', show 2 + m - 1 = m + 1 by omega, smul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_sum]
        have hcs : (m + 2 : ℝ) * (m + 1 : ℝ) * φ t * φ'' t ≤ ((m + 1 : ℝ) * φ' t) ^ 2 := by
          simpa only [hwHw, hwHv] using
            hHw.cauchy_sylvester (x + t • v) v (hwHw ▸ mul_pos (by positivity) (hφ_pos htIcc))
        have hcs' : (m + 2 : ℝ) * (φ t * φ'' t) ≤ (m + 1 : ℝ) * (φ' t) ^ 2 :=
          le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < m + 1)
        nlinarith [sq_nonneg (φ' t)])
  simpa only [φ, smul_eq_mul, zero_smul, add_zero, one_smul, v, add_sub_cancel,
    show x + (a * 0 + b * 1) • (y - x) = a • x + b • y by
      rw [mul_zero, zero_add, mul_one, hline, show 1 - b = a by linarith]] using
    hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab

/-- Log-concavity (when `P ≠ 0`) and unconditional positive-orthant Lorentzian Hessian of every
Lorentzian polynomial. At `P = 0` the first conjunct takes the `P = 0` branch (matching
`IsStronglyLogConcave`) rather than relying on `Real.log 0 = 0`, while the Hessian signature
holds unconditionally. -/
theorem IsLorentzian.concaveOn_log_and_hessian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    (P = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P))) ∧
      ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) :=
  ⟨(Classical.em (P = 0)).imp_right fun hP0 =>
      concaveOn_log_of_hessian_posOrthant hP.isHomogeneous hP.coeff_nonneg hP0
        (isLorentzian_hessian_posOrthant hP),
    isLorentzian_hessian_posOrthant hP⟩

end LogConcavity

end Cslib.Lorentzian
