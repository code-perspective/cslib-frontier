/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Equivalence
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Rename
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lorentzian-Preserving Linear and Algebraic Operators

Proves that `IsLorentzian` is closed under nonnegative directional derivatives (`dirDeriv`),
nonnegative linear variable substitutions (`Cslib.ForMathlib.MvPolynomial.linearSubst`),
variable renamings
(`MvPolynomial.rename`), and polynomial products (`*`) (Brändén–Huh 2020, Theorem 2.10 and
Corollary 2.32).

## Main results

* `Cslib.Lorentzian.IsLorentzian.dirDeriv`: nonnegative directional derivatives preserve
  `IsLorentzian`.
* `Cslib.Lorentzian.IsLorentzian.linearSubst`: nonnegative linear substitutions preserve
  `IsLorentzian` (Brändén–Huh 2020, Theorem 2.10).
* `Cslib.Lorentzian.IsLorentzian.rename`: variable identification / diagonalization preserves
  `IsLorentzian`.
* `Cslib.Lorentzian.IsLorentzian.mul`: products preserve `IsLorentzian`
  (Brändén–Huh 2020, Corollary 2.32).

## Implementation notes

Strict positivity cases (`w ∈ posOrthant σ` for `dirDeriv`, entrywise positive `A` for
`linearSubst`) are proved directly via M-convexity, Euler's identity, and strong log-concavity,
and then extended to all nonnegative weights/matrices by coefficientwise limit closure
(`isLorentzian_of_tendsto`). Product closure lifts `P` and `Q` to disjoint variable blocks
`σ ⊕ σ`, applies strong log-concavity, and diagonalizes via `IsLorentzian.rename`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open Cslib.ForMathlib.MvPolynomial (linearSubst pderiv_linearSubst)
open Cslib.ForMathlib.MvPolynomial.IsHomogeneous (dotProduct_gradient)
open scoped BigOperators

/-! ### Directional Derivatives -/

section DirDeriv

variable {σ : Type*} [Fintype σ]

private lemma dirDeriv_isHomogeneous {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous (d + 1)) (w : σ → ℝ) :
    (dirDeriv w P).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa only [zero_add, Nat.add_sub_cancel] using (isHomogeneous_C σ (w i)).mul hP.pderiv

private lemma dirDeriv_isNonnegCoeff
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ α, 0 ≤ (dirDeriv w P).coeff α := fun α =>
  (coeff_sum univ (fun i => C (w i) * pderiv i P) α).symm ▸ sum_nonneg fun i _ =>
    (coeff_C_mul α (w i) _).symm ▸ mul_nonneg (hw i) (isNonnegCoeff_pderiv hP i α)

private lemma dirDeriv_pderiv (w : σ → ℝ) (i : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (dirDeriv w P) = dirDeriv w (MvPolynomial.pderiv i P) := by
  simp only [dirDeriv, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_comm]

private lemma iterPDeriv_dirDeriv (α : σ →₀ ℕ) (w : σ → ℝ) (P : MvPolynomial σ ℝ) :
    iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P) :=
  finsupp_induction_single_one
    (p := fun α => iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P))
    (by simp)
    (fun _ _ ih => by rw [iterPDeriv_add_single, iterPDeriv_add_single, ih, dirDeriv_pderiv]) α

private lemma dirDeriv_isLorentzian_of_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : w ∈ posOrthant σ) :
    IsLorentzian d (dirDeriv w P) := by
  classical
  refine ⟨dirDeriv_isHomogeneous hP.isHomogeneous w,
    dirDeriv_isNonnegCoeff hP.coeff_nonneg (fun i => (hw i).le), ?_, ?_⟩
  · have hmem (γ : σ →₀ ℕ) :
        γ ∈ (dirDeriv w P).support ↔ ∃ k : σ, γ + Finsupp.single k (1 : ℕ) ∈ P.support := by
      rw [mem_support_iff, dirDeriv, coeff_sum, ← not_iff_not, not_not, not_exists,
        sum_eq_zero_iff_of_nonneg fun k _ =>
          (coeff_C_mul γ (w k) _).symm ▸
            mul_nonneg (hw k).le (isNonnegCoeff_pderiv hP.coeff_nonneg k γ)]
      simp only [mem_univ, forall_const, coeff_C_mul, mul_eq_zero, (hw _).ne', false_or,
        ← notMem_support_iff, mem_support_pderiv_iff]
    intro α hα β hβ i hi
    obtain ⟨k₁, hα'⟩ := (hmem α).mp hα
    obtain ⟨k₂, hβ'⟩ := (hmem β).mp hβ
    set α' := α + Finsupp.single k₁ (1 : ℕ)
    set β' := β + Finsupp.single k₂ (1 : ℕ)
    have hfinish {γ : σ →₀ ℕ} (hγ : γ ∈ P.support)
        (hγ_eq : γ = α - Finsupp.single i 1 + Finsupp.single k₁ 1 + Finsupp.single k₂ 1)
        (hk₁k₂ : k₁ ≠ k₂) (hγk₂ : γ k₂ = β' k₂) (hγi : β' i ≤ γ i) :
        ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ (dirDeriv w P).support := by
      by_cases hk₁_lt : α k₁ < β k₁
      · exact ⟨k₁, hk₁_lt, (hmem _).mpr ⟨k₂, hγ_eq ▸ hγ⟩⟩
      obtain ⟨j₂, hj₂', hstep2⟩ := hP.mConvexSupport γ hγ β' hβ' k₁ (by grind [Finsupp.tsub_apply])
      refine ⟨j₂, by grind [Finsupp.tsub_apply], (hmem _).mpr ⟨k₂, ?_⟩⟩
      rwa [hγ_eq, add_right_comm _ (Finsupp.single k₁ 1), add_tsub_cancel_right,
        add_right_comm] at hstep2
    by_cases hi' : β' i < α' i
    · obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport α' hα' β' hβ' i hi'
      by_cases hj : α j < β j
      · exact ⟨j, hj, (hmem _).mpr ⟨k₁,
          finsupp_add_single_sub_add_single (α := α) (i := i) (k := k₁) (by omega) ▸ hstep⟩⟩
      have hjk₂ : j = k₂ := by grind
      subst hjk₂
      exact hfinish hstep
        ((finsupp_add_single_sub_add_single (α := α) (k := k₁) (by omega)).trans
          (add_right_comm _ _ _))
        (by grind) (by grind [Finsupp.tsub_apply]) (by grind [Finsupp.tsub_apply])
    · have hik₂ : i = k₂ := by grind
      subst hik₂
      exact hfinish hα'
        (by rw [add_right_comm, tsub_add_cancel_of_le (finsupp_single_le_of_pos (by omega))])
        (by grind) (by grind) (by grind)
  · intro α hα
    rw [iterPDeriv_dirDeriv]
    have hQ : IsLorentzian 3 (iterPDeriv α P) := by
      simpa only [show d + 1 - ∑ i : σ, α i = 3 by omega] using hP.iterPDeriv α (by omega)
    simpa only [show hessian 0 (dirDeriv w (iterPDeriv α P)) = hessian w (iterPDeriv α P) from
      Matrix.ext fun i j => by
        have hdeg1 : (pderiv i (pderiv j (iterPDeriv α P))).IsHomogeneous 1 :=
          (hQ.isHomogeneous.pderiv (i := j)).pderiv
        rw [hessian, hessian, dirDeriv_pderiv, dirDeriv_pderiv]
        simpa only [dirDeriv, dotProduct, gradient, map_sum, map_mul, eval_C, Nat.cast_one,
          one_mul, mul_comm (w _),
          eval_eq_eval_zero_of_isHomogeneous_zero (hdeg1.pderiv (i := _)) w] using
          dotProduct_gradient hdeg1 w] using hQ.concaveOn_log_and_hessian.2 w hw

/-- Nonnegative directional derivatives `∂_w` (`w ≥ 0`) preserve `IsLorentzian`. -/
theorem IsLorentzian.dirDeriv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsLorentzian d (Lorentzian.dirDeriv w P) :=
  isLorentzian_of_tendsto (dirDeriv_isHomogeneous hP.isHomogeneous w)
    (fun k => dirDeriv_isLorentzian_of_posOrthant hP
      (w := fun i => w i + 1 / ((k : ℝ) + 1)) fun i =>
      add_pos_of_nonneg_of_pos (hw i) (by positivity)) fun α => by
    simp only [Lorentzian.dirDeriv, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    exact tendsto_finsetSum _ fun i _ =>
      (show Filter.Tendsto (fun k : ℕ => w i + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (w i)) by
        simpa only [add_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (w i)).mul_const _

end DirDeriv

/-! ### Linear Substitutions -/

section LinearSubst

variable {σ τ : Type*}

private lemma eval_linearSubst [Fintype τ] (A : Matrix σ τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (linearSubst A P) =
      MvPolynomial.eval (A.mulVec x) P := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (aeval x).comp (linearSubst A))
    (g := aeval (A.mulVec x)) fun i => by simp [linearSubst, mulVec, dotProduct]) P

private lemma linearSubst_monomial [Fintype τ] (A : Matrix σ τ ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    linearSubst A (MvPolynomial.monomial α c) =
      MvPolynomial.C c *
        ∏ i ∈ α.support, (∑ l : τ, MvPolynomial.C (A i l) * MvPolynomial.X l) ^ α i := by
  rw [linearSubst, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    ← MvPolynomial.C_eq_smul_one, Finsupp.prod]

/-- Linear variable substitutions preserve homogeneity of degree `d`. -/
lemma isHomogeneous_linearSubst [Fintype τ] (A : Matrix σ τ ℝ)
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) :
    (linearSubst A P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ _ fun α hα => ?_
  rw [linearSubst_monomial]
  have hdeg : ∑ i ∈ α.support, α i = d := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
      hP (MvPolynomial.mem_support_iff.mp hα)
  simpa only [zero_add, hdeg] using (isHomogeneous_C τ (P.coeff α)).mul <|
    IsHomogeneous.prod α.support _ (fun i => α i) fun i _ =>
      Eq.mp (congrArg _ (Nat.one_mul (α i))) <| (IsHomogeneous.sum univ _ _ fun l _ => by
        simpa only [zero_add] using
          (isHomogeneous_C τ (A i l)).mul (isHomogeneous_X ℝ l)).pow (α i)

private lemma isNonnegCoeff_mul {P Q : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (hQ : ∀ α, 0 ≤ Q.coeff α) : ∀ α, 0 ≤ (P * Q).coeff α := fun α => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hP p.1) (hQ p.2)

/-- Natural-number powers of a polynomial with nonnegative coefficients have nonnegative
coefficients. -/
lemma isNonnegCoeff_pow {P : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (n : ℕ) : ∀ α, 0 ≤ (P ^ n).coeff α := by
  classical
  induction n with
  | zero =>
    exact fun α => by
      rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> norm_num
  | succ n ih => exact pow_succ P n ▸ isNonnegCoeff_mul ih hP

private lemma isNonnegCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, ∀ α, 0 ≤ (f i).coeff α) : ∀ α, 0 ≤ (∑ i ∈ s, f i).coeff α := fun α =>
  MvPolynomial.coeff_sum s f α ▸ Finset.sum_nonneg fun i hi => hf i hi α

/-- Nonnegative linear substitutions preserve coefficient nonnegativity. -/
lemma isNonnegCoeff_linearSubst [Fintype τ]
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) :
    ∀ α, 0 ≤ (linearSubst A P).coeff α := by
  classical
  rw [P.as_sum, map_sum]
  refine isNonnegCoeff_sum P.support fun α _ => linearSubst_monomial A α (P.coeff α) ▸
    isNonnegCoeff_mul (fun β => by
      rw [coeff_C]
      split_ifs <;> simp [hP α]) ?_
  refine Finset.prod_induction _ (fun Q : MvPolynomial τ ℝ => ∀ β, 0 ≤ Q.coeff β)
    (fun _ _ => isNonnegCoeff_mul) (isNonnegCoeff_pow (P := 0) (fun _ => by simp) 0) fun i _ => ?_
  refine isNonnegCoeff_pow (isNonnegCoeff_sum Finset.univ fun l _ β => ?_) (α i)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs <;> simp [hA i l]

private lemma linearSubst_isLorentzian_of_pos [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 < A i j) :
    IsLorentzian d (linearSubst A P) := by
  classical
  rw [isLorentzian_iff_isStronglyLogConcave]
  refine ⟨isHomogeneous_linearSubst A hP.isHomogeneous,
    isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hP.coeff_nonneg, fun β =>
      (le_or_gt (∑ j : τ, β j) d).elim (fun hle => ?_) fun hgt =>
        Or.inl (iterPDeriv_eq_zero_of_lt (isHomogeneous_linearSubst A hP.isHomogeneous) hgt)⟩
  have hstep : ∀ γ : τ →₀ ℕ, (∑ j : τ, γ j) ≤ d →
      ∃ Q : MvPolynomial σ ℝ, IsLorentzian (d - ∑ j : τ, γ j) Q ∧
        iterPDeriv γ (linearSubst A P) = linearSubst A Q :=
    finsupp_induction_single_one (fun _ => ⟨P, by simpa using hP, iterPDeriv_zero _⟩)
      fun γ j ih hle' => by
        obtain ⟨Q, hQlor, hQeq⟩ := ih (by grind)
        refine ⟨dirDeriv (fun i => A i j) Q,
          ((show d - ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l + 1 = d - ∑ l : τ, γ l by grind) ▸
            hQlor).dirDeriv fun i => (hA i j).le, ?_⟩
        rw [iterPDeriv_add_single, hQeq, pderiv_linearSubst]
        simp only [dirDeriv, map_sum, map_mul, linearSubst, aeval_C,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  obtain ⟨Q, hQlor, hQeq⟩ := hstep β hle
  rw [hQeq]
  refine hQlor.concaveOn_log_and_hessian.1.imp (fun hQ0 => by rw [hQ0, map_zero]) fun hconcQ =>
    ⟨convex_posOrthant τ, fun x hx y hy a b ha hb hab => ?_⟩
  by_cases hτ : Nonempty τ
  · simp_rw [eval_linearSubst, mulVec_add, mulVec_smul]
    exact hconcQ.2 (fun i => sum_pos (fun j _ => mul_pos (hA i j) (hx j)) univ_nonempty)
      (fun i => sum_pos (fun j _ => mul_pos (hA i j) (hy j)) univ_nonempty) ha hb hab
  · have : IsEmpty τ := not_nonempty_iff.mp hτ
    rw [Subsingleton.elim y x, Subsingleton.elim (a • x + b • x) x, ← add_smul, hab, one_smul]

/-- Entrywise convergence of matrices implies coefficientwise convergence of `linearSubst`. -/
lemma tendsto_coeff_linearSubst [Fintype τ]
    {Aseq : ℕ → Matrix σ τ ℝ} {A : Matrix σ τ ℝ}
    (hlim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop (nhds (A i j)))
    (P : MvPolynomial σ ℝ) :
    ∀ α : τ →₀ ℕ, Filter.Tendsto (fun k => (linearSubst (Aseq k) P).coeff α)
      Filter.atTop (nhds ((linearSubst A P).coeff α)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => exact fun _ => by simp [linearSubst]
  | add P Q ihP ihQ =>
    exact fun α => by simpa [AddMonoidAlgebra.coeff_add] using (ihP α).add (ihQ α)
  | mul_X P i ihP =>
    intro α
    have hterm (B : Matrix σ τ ℝ) : (linearSubst B (P * X i)).coeff α =
        ∑ j : τ, B i j *
          if j ∈ α.support then (linearSubst B P).coeff (α - Finsupp.single j 1) else 0 := by
      simp only [map_mul, linearSubst, MvPolynomial.aeval_X, Finset.mul_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, mul_comm (aeval _ P), mul_assoc, MvPolynomial.coeff_C_mul,
          mul_comm (aeval _ P), MvPolynomial.coeff_X_mul']
    simp_rw [hterm]
    exact tendsto_finsetSum _ fun j _ => by
      split_ifs
      · exact (hlim i j).mul (ihP _)
      · simpa only [mul_zero] using tendsto_const_nhds

/-- Nonnegative linear substitutions `Cslib.ForMathlib.MvPolynomial.linearSubst A` (`A ≥ 0`)
preserve
`IsLorentzian` (Brändén–Huh 2020, Theorem 2.10). -/
theorem IsLorentzian.linearSubst [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsLorentzian d (linearSubst A P) :=
  isLorentzian_of_tendsto (isHomogeneous_linearSubst A hP.isHomogeneous)
    (fun k => linearSubst_isLorentzian_of_pos hP
      (A := Matrix.of fun i j => A i j + 1 / ((k : ℝ) + 1))
      fun i j => add_pos_of_nonneg_of_pos (hA i j) (by positivity))
    (tendsto_coeff_linearSubst (fun i j => by
      simpa only [Matrix.of_apply, add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (A i j)) P)

end LinearSubst

/-! ### Variable Renaming and Product Closure -/

section RenameMul

variable {σ τ : Type*}

/-- Diagonalization / variable identification `MvPolynomial.rename f` preserves `IsLorentzian`. -/
theorem IsLorentzian.rename [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (f : σ → τ) :
    IsLorentzian d (MvPolynomial.rename f P) := by
  classical
  let A : Matrix σ τ ℝ := Matrix.of fun i j => if f i = j then 1 else 0
  have heq : MvPolynomial.rename f = Cslib.ForMathlib.MvPolynomial.linearSubst A :=
    MvPolynomial.algHom_ext fun i => by
      simp [Cslib.ForMathlib.MvPolynomial.linearSubst, A, apply_ite C]
  exact AlgHom.congr_fun heq P ▸ hP.linearSubst fun i j => by
    dsimp only [A, Matrix.of_apply]
    split_ifs <;> norm_num

/-- Products preserve `IsLorentzian` (Brändén–Huh 2020, Corollary 2.32). -/
theorem IsLorentzian.mul [Fintype σ]
    {d e : ℕ} {P Q : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (hQ : IsLorentzian e Q) :
    IsLorentzian (d + e) (P * Q) := by
  classical
  let cL (β : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := β.comapDomain Sum.inl Sum.inl_injective.injOn
  let cR (β : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := β.comapDomain Sum.inr Sum.inr_injective.injOn
  let P' : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inl P
  let Q' : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inr Q
  have hprod_lor : IsLorentzian (d + e) (P' * Q') := by
    rw [isLorentzian_iff_isStronglyLogConcave]
    refine ⟨(hP.rename Sum.inl).isHomogeneous.mul (hQ.rename Sum.inr).isHomogeneous,
      isNonnegCoeff_mul (hP.rename Sum.inl).coeff_nonneg (hQ.rename Sum.inr).coeff_nonneg,
      fun α => ?_⟩
    have hiter_prod : Lorentzian.iterPDeriv α (P' * Q') =
        MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv (cL α) P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv (cR α) Q) := by
      refine finsupp_induction_single_one (p := fun β => Lorentzian.iterPDeriv β (P' * Q') =
          MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv (cL β) P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv (cR β) Q))
        (by simp [cL, cR, P', Q']) (fun β s ih => ?_) α
      rw [iterPDeriv_add_single, ih, pderiv_mul]
      cases s with
      | inl i =>
        rw [show cL (β + Finsupp.single (Sum.inl i) 1) = cL β + Finsupp.single i 1 from
              Finsupp.ext fun j => by simp [cL, Finsupp.single_apply],
            show cR (β + Finsupp.single (Sum.inl i) 1) = cR β from
              Finsupp.ext fun j => by simp [cR],
            iterPDeriv_add_single, pderiv_rename_of_ne (fun _ => Sum.inr_ne_inl),
            pderiv_rename Sum.inl_injective, mul_zero, add_zero]
      | inr i =>
        rw [show cL (β + Finsupp.single (Sum.inr i) 1) = cL β from
              Finsupp.ext fun j => by simp [cL],
            show cR (β + Finsupp.single (Sum.inr i) 1) = cR β + Finsupp.single i 1 from
              Finsupp.ext fun j => by simp [cR, Finsupp.single_apply],
            iterPDeriv_add_single, pderiv_rename_of_ne (fun _ => Sum.inl_ne_inr),
            pderiv_rename Sum.inr_injective, zero_mul, zero_add]
    rw [hiter_prod]
    set PL := Lorentzian.iterPDeriv (cL α) P
    set QR := Lorentzian.iterPDeriv (cR α) Q
    refine (eq_or_ne PL 0).elim (fun h0L => Or.inl (by rw [h0L, map_zero, zero_mul])) fun h0L =>
      (eq_or_ne QR 0).elim (fun h0R => Or.inl (by rw [h0R, map_zero, mul_zero])) fun h0R =>
        Or.inr ⟨convex_posOrthant _, fun x hx y hy a b ha hb hab => ?_⟩
    have hlog {z : σ ⊕ σ → ℝ} (hz : z ∈ posOrthant (σ ⊕ σ)) :
        Real.log (eval z (MvPolynomial.rename Sum.inl PL * MvPolynomial.rename Sum.inr QR)) =
        Real.log (eval (z ∘ Sum.inl) PL) + Real.log (eval (z ∘ Sum.inr) QR) := by
      rw [map_mul, eval_rename, eval_rename]
      exact Real.log_mul
        (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hP.coeff_nonneg _) h0L
          fun i => hz (Sum.inl i)).ne'
        (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hQ.coeff_nonneg _) h0R
          fun i => hz (Sum.inr i)).ne'
    have hL := (((isLorentzian_iff_isStronglyLogConcave.mp hP).concaveOn_log_iterPDeriv
      (cL α)).resolve_left h0L).2 (x := x ∘ Sum.inl) (fun i => hx (Sum.inl i))
      (y := y ∘ Sum.inl) (fun i => hy (Sum.inl i)) ha hb hab
    have hR := (((isLorentzian_iff_isStronglyLogConcave.mp hQ).concaveOn_log_iterPDeriv
      (cR α)).resolve_left h0R).2 (x := x ∘ Sum.inr) (fun i => hx (Sum.inr i))
      (y := y ∘ Sum.inr) (fun i => hy (Sum.inr i)) ha hb hab
    simp only [smul_eq_mul, hlog hx, hlog hy, hlog (convex_posOrthant _ hx hy ha hb hab), PL, QR,
      show (a • x + b • y) ∘ Sum.inl = a • (x ∘ Sum.inl) + b • (y ∘ Sum.inl) from rfl,
      show (a • x + b • y) ∘ Sum.inr = a • (x ∘ Sum.inr) + b • (y ∘ Sum.inr) from rfl] at hL hR ⊢
    linarith
  simpa [P', Q', MvPolynomial.rename_rename, show Sum.elim (id : σ → σ) id ∘ Sum.inl = id from rfl,
    show Sum.elim (id : σ → σ) id ∘ Sum.inr = id from rfl] using hprod_lor.rename (Sum.elim id id)

end RenameMul

end Cslib.Lorentzian
