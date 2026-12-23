/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.LogConcavity
public import CslibFrontier.Init
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of Lorentzian and Strongly Log-Concave Polynomials

Establishes the reverse implication from Gurvits strong log-concavity to the Lorentzian
conditions (Brändén–Huh 2020, Theorem 2.30) and deduces coefficientwise limit closure of
`IsLorentzian`.

## Main results

* `Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave`: Brändén–Huh Theorem 2.30, showing
  `IsLorentzian d P ↔ IsStronglyLogConcave d P`.
* `Cslib.Lorentzian.isLorentzian_of_tendsto`: coefficientwise limit closure of `IsLorentzian d`.

## Implementation notes

In the reverse direction (`IsStronglyLogConcave → IsLorentzian`), quadratic log-concavity yields
`HasAtMostOnePosEig` of degree-`2` Hessians and M-convexity for degree `2`. For degrees `≥ 3`,
when two support monomials `α, β` have disjoint coordinate supports, log-concavity along a scaled
midpoint (`exists_mixed_of_concaveOn_log`) forces a mixed monomial `γ` whose `β`-weight and
`α`-excess are minimized via induction on `pderiv`. Coefficientwise limit closure transfers
log-concavity along `IsStronglyLogConcave` over the finite box `degFinset σ d`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open Cslib.ForMathlib.MvPolynomial.IsHomogeneous (dotProduct_gradient hessian_mulVec_self)
open scoped BigOperators

section Equivalence

variable {σ : Type*}

/-- If `∂_k P` has M-convex support, then any two monomials in `P.support` sharing coordinate `k`
admit an exchange step. -/
private lemma exchange_of_pderiv_mconvex {P : MvPolynomial σ ℝ} {k : σ}
    (hmc : IsMConvexSupport (MvPolynomial.pderiv k P).support)
    {γ δ : σ →₀ ℕ} (hγ : γ ∈ P.support) (hδ : δ ∈ P.support)
    (hγk : 0 < γ k) (hδk : 0 < δ k) {r : σ} (hr : δ r < γ r) :
    ∃ j : σ, γ j < δ j ∧ γ - Finsupp.single r 1 + Finsupp.single j 1 ∈ P.support := by
  classical
  have hsub {μ : σ →₀ ℕ} (hμ : μ ∈ P.support) (hk : 0 < μ k) :
      μ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support :=
    (mem_support_pderiv_iff k _).mpr (by rwa [tsub_add_cancel_of_le (finsupp_single_le_of_pos hk)])
  obtain ⟨j, hj', hstep⟩ := hmc _ (hsub hγ hγk) _ (hsub hδ hδk) r (by grind [Finsupp.tsub_apply])
  have hrew : γ - Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) +
      Finsupp.single k (1 : ℕ) = γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) := by
    ext m
    clear hmc hsub hstep
    grind [Finsupp.tsub_apply]
  refine ⟨j, ?_, hrew ▸ (mem_support_pderiv_iff k _).mp hstep⟩
  clear hmc hsub hstep hrew
  grind [Finsupp.tsub_apply]

private lemma hessian_zero_coeff_eq [DecidableEq σ] (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  simp only [hessian, eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
  split_ifs with hij
  · subst hij
    rw [← Finsupp.single_add, Finsupp.single_eq_same]
    simp only [FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, Nat.cast_one]
    ring
  · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]

/-- A monomial `γ` mixing coordinates from disjoint supports of `α` and `β` without leaving
their union. -/
private structure IsMixedMonomial (α β γ : σ →₀ ℕ) : Prop where
  exists_left : ∃ a : σ, 0 < α a ∧ 0 < γ a
  exists_right : ∃ b : σ, 0 < β b ∧ 0 < γ b
  subset_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k

private lemma eval_mul_le_sq_midpoint {P : MvPolynomial σ ℝ} (hnn : ∀ α, 0 ≤ P.coeff α)
    (hP0 : P ≠ 0) (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {x y : σ → ℝ} (hx : x ∈ posOrthant σ) (hy : y ∈ posOrthant σ) :
    MvPolynomial.eval x P * MvPolynomial.eval y P ≤
      (MvPolynomial.eval ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) P) ^ 2 := by
  have hp1 := eval_pos_of_nonneg_ne_zero hnn hP0 hx
  have hp2 := eval_pos_of_nonneg_ne_zero hnn hP0 hy
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpm := eval_pos_of_nonneg_ne_zero hnn hP0
    (convex_posOrthant σ hx hy hhalf hhalf (by norm_num))
  have hmid := hconc.2 hx hy hhalf hhalf (by norm_num)
  refine (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hpm)).mp ?_
  rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
  simp only [smul_eq_mul] at hmid
  cast_linarith

variable [Fintype σ]

private lemma isLorentzian_imp_isStronglyLogConcave
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    IsStronglyLogConcave d P :=
  ⟨hP.isHomogeneous, hP.coeff_nonneg, fun α =>
    if hle : (∑ i : σ, α i) ≤ d then (hP.iterPDeriv α hle).concaveOn_log_and_hessian.1
    else Or.inl (iterPDeriv_eq_zero_of_lt hP.isHomogeneous (by omega))⟩

private lemma eval_deg_two_eq_half_quad
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.eval x Q = (1 / 2 : ℝ) * dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := by
  rw [← hessian_eq_zero_eval_of_deg_two hQ x, hessian_mulVec_self hQ, dotProduct_smul,
    dotProduct_comm, dotProduct_gradient hQ]
  simp only [Nat.reduceSub, Nat.cast_one, one_smul, Nat.cast_ofNat]
  ring

private lemma hasAtMostOnePosEig_of_deg_two_concaveOn_log
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ Q.coeff α)
    (hconc : Q = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x Q))) :
    HasAtMostOnePosEig (MvPolynomial.hessian 0 Q) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simpa only [hessian_zero] using hasAtMostOnePosEig_zero
  replace hconc := hconc.resolve_left hQ0
  set H := MvPolynomial.hessian 0 Q
  have hHsym : H.IsSymm := hessian_isSymm Q 0
  set w : σ → ℝ := fun _ => 1
  have hQw : 0 < eval w Q := eval_pos_of_nonneg_ne_zero hnn hQ0 fun _ => zero_lt_one
  refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun v hv => ?_
  set t : ℝ := (∑ i : σ, |v i| + 1)⁻¹
  have ht : 0 < t := by positivity
  have hmem (s : ℝ) (hs : |s| = t) : w + s • v ∈ posOrthant σ := fun i => by
    have h1 : |s * v i| < 1 := by
      rw [abs_mul, hs]
      exact (inv_mul_lt_iff₀ (by positivity)).mpr <| by
        linarith [single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (mem_univ i)]
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp h1).1]
  have heval_pm (s : ℝ) : eval (w + s • v) Q =
      eval w Q + (1 / 2 : ℝ) * s ^ 2 * dotProduct v (H.mulVec v) := by
    rw [eval_deg_two_eq_half_quad hQ, eval_deg_two_eq_half_quad hQ,
      quad_add_smul hHsym v w s, dotProduct_mulVec_symm hHsym v w, hv]
    ring
  have hmid := eval_mul_le_sq_midpoint hnn hQ0 hconc (hmem t (abs_of_pos ht))
    (hmem (-t) (by rw [abs_neg, abs_of_pos ht]))
  rw [show (1 / 2 : ℝ) • (w + t • v) + (1 / 2 : ℝ) • (w + (-t) • v) = w by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring,
      heval_pm t, heval_pm (-t), neg_sq] at hmid
  by_contra hpos
  nlinarith [mul_pos (sq_pos_of_pos ht) (not_le.mp hpos)]

private lemma exists_pair_of_sum_eq_two {α : σ →₀ ℕ} (hα : ∑ k : σ, α k = 2) :
    ∃ a b : σ, α = Finsupp.single a 1 + Finsupp.single b 1 := by
  obtain ⟨a, hα_eq, hsum'⟩ := finsupp_exists_sub_single (m := 1) hα
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ k : σ, (α - Finsupp.single a (1 : ℕ)) k ≠ 0)
  exact ⟨a, b, by rw [hα_eq, finsupp_eq_single_of_sum_eq_one hsum' hb, add_comm]⟩

/-- Every degree-`2` nonnegative quadratic form whose Hessian has at most one positive eigenvalue
has M-convex support. -/
private lemma isMConvexSupport_of_deg_two_lorentzian
    {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P)) :
    IsMConvexSupport P.support := by
  classical
  set H := MvPolynomial.hessian 0 P
  have hH_nonneg (a b : σ) : 0 ≤ H a b := by
    rw [show H a b = hessian 0 P a b from rfl, hessian_zero_coeff_eq]
    split_ifs <;> linarith [hnn (Finsupp.single a 2), hnn (Finsupp.single a 1 + Finsupp.single b 1)]
  have hH_pos_iff (a b : σ) : 0 < H a b ↔ Finsupp.single a 1 + Finsupp.single b 1 ∈ P.support := by
    rw [show H a b = hessian 0 P a b from rfl, hessian_zero_coeff_eq, mem_support_iff]
    split_ifs with hab
    · simpa only [hab, ← Finsupp.single_add, one_add_one_eq_two,
        mul_pos_iff_of_pos_left (two_pos : (0 : ℝ) < 2)] using (hnn (Finsupp.single b 2)).lt_iff_ne'
    · exact (hnn _).lt_iff_ne'
  have hbilin (c₁ c₂ d₁ d₂ : ℝ) (p₁ p₂ q₁ q₂ : σ) :
      dotProduct (c₁ • Pi.single p₁ 1 + c₂ • Pi.single p₂ 1)
        (H.mulVec (d₁ • Pi.single q₁ 1 + d₂ • Pi.single q₂ 1)) =
        c₁ * d₁ * H p₁ q₁ + c₁ * d₂ * H p₁ q₂ + c₂ * d₁ * H p₂ q₁ + c₂ * d₂ * H p₂ q₂ := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  intro α hα β hβ i hi
  have hsum_rem : ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m = 1 := by
    linarith [finsupp_sum_sub_single (α := α) (i := i) (by omega), sum_eq_of_mem_support hdeg hα]
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (hsum_rem.symm ▸ one_ne_zero)
  have hrem_eq := finsupp_eq_single_of_sum_eq_one hsum_rem hk
  have hα_eq : α = Finsupp.single i 1 + Finsupp.single k 1 := by
    rw [← tsub_add_cancel_of_le (finsupp_single_le_of_pos (α := α) (i := i) (by omega)),
      hrem_eq, add_comm]
  obtain ⟨a, b, hβ_eq⟩ := exists_pair_of_sum_eq_two (sum_eq_of_mem_support hdeg hβ)
  have hHki : 0 < H k i := (hH_pos_iff k i).mpr (by rwa [add_comm, ← hα_eq])
  have hHab : 0 < H a b := (hH_pos_iff a b).mpr (hβ_eq ▸ hβ)
  by_cases h1 : 0 < H k a ∧ α a < β a
  · exact ⟨a, h1.2, hrem_eq ▸ (hH_pos_iff k a).mp h1.1⟩
  by_cases h2 : 0 < H k b ∧ α b < β b
  · exact ⟨b, h2.2, hrem_eq ▸ (hH_pos_iff k b).mp h2.1⟩
  exfalso
  have hzero {x y : σ} (hβ' : β = Finsupp.single x 1 + Finsupp.single y 1)
      (hHxy : 0 < H x y) (hnx : ¬ (0 < H k x ∧ α x < β x))
      (hny : ¬ (0 < H k y ∧ α y < β y)) : H k x = 0 :=
    have hlt {z : σ} (hz : (z = x ∧ k ≠ x) ∨ (z = y ∧ k = x)) : α z < β z := by grind
    le_antisymm (not_lt.mp fun hpos => hnx ⟨hpos,
      if hkx : k = x then absurd ⟨hkx ▸ hHxy, hlt (Or.inr ⟨rfl, hkx⟩)⟩ hny
      else hlt (Or.inl ⟨rfl, hkx⟩)⟩) (hH_nonneg k x)
  have hka0 := hzero hβ_eq hHab h1 h2
  have hkb0 := hzero (add_comm (Finsupp.single a 1) _ ▸ hβ_eq) (hH.isSymm.apply a b ▸ hHab) h2 h1
  let u : σ → ℝ := (1 : ℝ) • Pi.single a 1 + (1 : ℝ) • Pi.single b 1
  set q := dotProduct u (H.mulVec u)
  have hu_pos : 0 < q := by
    rw [show q = dotProduct u (H.mulVec u) from rfl, hbilin, hH.isSymm.apply a b]
    linarith [hH_nonneg a a, hH_nonneg b b]
  set c := (H a i + H b i) ^ 2 + 1
  have hcs := hH.cauchy_sylvester u (c • Pi.single k 1 + (q * H k i) • Pi.single i 1) hu_pos
  rw [hbilin 1 1 c _, hbilin c _ c _, hH.isSymm.apply k a, hH.isSymm.apply k b,
    hka0, hkb0, hH.isSymm.apply k i] at hcs
  nlinarith [sq_pos_of_pos (mul_pos hu_pos hHki),
    mul_nonneg hu_pos.le (mul_nonneg (sq_nonneg c) (hH_nonneg k k)),
    mul_nonneg hu_pos.le (mul_nonneg (sq_nonneg (q * H k i)) (hH_nonneg i i))]

end Equivalence

/-- For a degree-`(d + 3)` log-concave polynomial with two disjoint-support monomials `α, β`,
there must exist a mixed support monomial `γ` hitting both `supp α` and `supp β` inside their
union. -/
private lemma exists_mixed_of_concaveOn_log {σ : Type*} [Finite σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3)) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {α β : σ →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ P.support)
    (hdisj : ∀ k : σ, α k = 0 ∨ β k = 0) :
    ∃ γ ∈ P.support, IsMixedMonomial α β γ := by
  classical
  have := Fintype.ofFinite σ
  by_contra hNoMix
  push Not at hNoMix
  set SA := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < α k)
  set SB := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < β k)
  set A : ℝ := ∑ γ ∈ SA, P.coeff γ
  set B : ℝ := ∑ γ ∈ SB, P.coeff γ
  have hA_pos : 0 < A := sum_pos' (fun γ _ => hnn γ)
    ⟨α, mem_filter.mpr ⟨hα, fun _ hk => hk⟩, (hnn α).lt_of_ne' (mem_support_iff.mp hα)⟩
  have hB_pos : 0 < B := sum_pos' (fun γ _ => hnn γ)
    ⟨β, mem_filter.mpr ⟨hβ, fun _ hk => hk⟩, (hnn β).lt_of_ne' (mem_support_iff.mp hβ)⟩
  set D : ℕ := d + 3
  set a : ℝ := (B / A) ^ ((D : ℝ)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have hAa : A * a ^ D = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB_pos.le hA_pos.le),
      inv_mul_cancel₀ (by positivity), Real.rpow_one, mul_div_cancel₀ _ hA_pos.ne']
  let mkPt (t s ε : ℝ) (k : σ) : ℝ := if 0 < α k then t else if 0 < β k then s else ε
  have hmkPt_pos {t s ε : ℝ} (ht : 0 < t) (hs : 0 < s) (hε : 0 < ε) :
      mkPt t s ε ∈ posOrthant σ := fun k => by grind
  have hdisj_AB : Disjoint SA SB := disjoint_left.mpr fun γ hγA hγB => by
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero
      ((sum_eq_of_mem_support hdeg (mem_filter.mp hγA).1).symm ▸ (by omega : D ≠ 0))
    grind [(mem_filter.mp hγA).2 k (Nat.pos_of_ne_zero hk),
      (mem_filter.mp hγB).2 k (Nat.pos_of_ne_zero hk)]
  have heval_zero (t s : ℝ) : eval (mkPt t s 0) P = A * t ^ D + B * s ^ D := by
    rw [eval_eq, ← sum_subset (union_subset (s := SA) (t := SB)
      (filter_subset _ _) (filter_subset _ _)), sum_union hdisj_AB]
    · have hprod {γ : σ →₀ ℕ} (v : ℝ) (hγ : γ ∈ P.support)
          (hv : ∀ k ∈ γ.support, mkPt t s 0 k = v) :
          P.coeff γ * ∏ k ∈ γ.support, (mkPt t s 0 k) ^ (γ k) = P.coeff γ * v ^ D := by
        rw [prod_congr rfl fun k hk => by rw [hv k hk], prod_pow_eq_pow_sum,
          sum_subset (subset_univ _) fun k _ hk => Finsupp.notMem_support_iff.mp hk,
          sum_eq_of_mem_support hdeg hγ]
      rw [sum_congr rfl fun γ hγ => hprod t (mem_filter.mp hγ).1 fun k hk => by
            have hαk := (mem_filter.mp hγ).2 k (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
            simp [mkPt, hαk],
          sum_congr rfl fun γ hγ => hprod s (mem_filter.mp hγ).1 fun k hk => by
            have hβk := (mem_filter.mp hγ).2 k (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
            simp [mkPt, show ¬ 0 < α k by grind, hβk],
          ← sum_mul, ← sum_mul]
    · intro γ hγ hnot
      rw [mem_union, not_or] at hnot
      obtain ⟨k₁, hk₁, hna⟩ : ∃ k, 0 < γ k ∧ ¬ 0 < α k := by simpa [SA, hγ] using hnot.1
      obtain ⟨k₂, hk₂, hnb⟩ : ∃ k, 0 < γ k ∧ ¬ 0 < β k := by simpa [SB, hγ] using hnot.2
      by_cases hu : ∀ k, 0 < γ k → 0 < α k ∨ 0 < β k
      · exact absurd ⟨⟨k₂, (hu k₂ hk₂).resolve_right hnb, hk₂⟩,
          ⟨k₁, (hu k₁ hk₁).resolve_left hna, hk₁⟩, hu⟩ (hNoMix γ hγ)
      · push Not at hu
        obtain ⟨k₀, hk₀, hα0, hβ0⟩ := hu
        rw [prod_eq_zero (Finsupp.mem_support_iff.mpr hk₀.ne')
          (by simp [mkPt, not_lt.mpr hα0, not_lt.mpr hβ0, zero_pow hk₀.ne']), mul_zero]
  have hlim_eval (t s : ℝ) : Filter.Tendsto (fun n : ℕ => eval (mkPt t s (1 / ((n : ℝ) + 1))) P)
      Filter.atTop (nhds (A * t ^ D + B * s ^ D)) := by
    simp_rw [← heval_zero t s, eval_eq]
    refine tendsto_finsetSum _ fun γ _ => Filter.Tendsto.const_mul _ <|
      tendsto_finsetProd _ fun k _ => Filter.Tendsto.pow ?_ _
    dsimp only [mkPt]
    split_ifs <;> first | exact tendsto_const_nhds | exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_le := le_of_tendsto_of_tendsto ((hlim_eval (2 * a) 1).mul (hlim_eval (1 * a) 2))
    ((hlim_eval ((3 / 2 : ℝ) * a) (3 / 2 : ℝ)).pow 2) <| Filter.Eventually.of_forall fun n =>
      (eval_mul_le_sq_midpoint hnn (support_nonempty.mp ⟨α, hα⟩) hconc
        (hmkPt_pos (by positivity) one_pos (by positivity))
        (hmkPt_pos (by positivity) two_pos (by positivity))).trans_eq <|
        congrArg (fun x => eval x P ^ 2) <| funext fun k => by
          simp only [mkPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
  have hscal (c₁ c₂ : ℝ) : A * (c₁ * a) ^ D + B * c₂ ^ D = B * (c₁ ^ D + c₂ ^ D) := by
    rw [mul_pow, mul_left_comm A, hAa]
    ring
  rw [hscal, hscal, hscal, one_pow] at hlim_le
  have h32 : (3 / 2 : ℝ) ^ D ≤ (27 / 64 : ℝ) * 2 ^ D := by
    rw [show (3 / 2 : ℝ) = (3 / 4) * 2 by norm_num, mul_pow]
    gcongr
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 3 ≤ D by omega)).trans_eq (by norm_num)
  have hsq : (2 * (3 / 2 : ℝ) ^ D) ^ 2 < (2 ^ D + 1) ^ 2 := by
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) D, pow_pos (by norm_num : (0 : ℝ) < 3 / 2) D]
  nlinarith [sq_pos_of_pos hB_pos]

section ReverseEquivalence

variable {σ : Type*} [Fintype σ]

private lemma finsupp_dist_dec {α γ : σ →₀ ℕ} {r j : σ}
    (hr : α r < γ r) (hj : γ j < α j) :
    (∑ k : σ, (γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) - α) k) + 1 =
      ∑ k : σ, (γ - α) k := by
  classical
  let γ' := γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ)
  rw [← add_sum_erase univ (fun k => (γ' - α) k) (mem_univ r),
    ← add_sum_erase univ (fun k => (γ - α) k) (mem_univ r),
    sum_congr rfl (g := fun k => (γ - α) k) fun k hk => by
      have hkr := ne_of_mem_erase hk
      grind [Finsupp.tsub_apply],
    show (γ' - α) r = (γ - α) r - 1 by grind [Finsupp.tsub_apply],
    add_right_comm, Nat.sub_add_cancel (by grind [Finsupp.tsub_apply])]

private lemma isStronglyLogConcave_pderiv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave (d + 1) P) (i : σ) :
    IsStronglyLogConcave d (MvPolynomial.pderiv i P) :=
  ⟨hP.isHomogeneous.pderiv, isNonnegCoeff_pderiv hP.coeff_nonneg i, fun α => by
    rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
    exact hP.concaveOn_log_iterPDeriv _⟩

/-- Reverse direction of Brändén–Huh Theorem 2.30: strong log-concavity implies Lorentzian. -/
private lemma isStronglyLogConcave_imp_isLorentzian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave d P) :
    IsLorentzian d P := by
  classical
  refine ⟨hP.isHomogeneous, hP.coeff_nonneg, ?_, fun α hα =>
    hasAtMostOnePosEig_of_deg_two_concaveOn_log
      (by simpa only [show d - ∑ i : σ, α i = 2 by omega] using
        isHomogeneous_iterPDeriv hP.isHomogeneous α (by omega))
      (isNonnegCoeff_iterPDeriv hP.coeff_nonneg α) (hP.concaveOn_log_iterPDeriv α)⟩
  induction d generalizing P with
  | zero =>
    exact fun α hα _ _ i hi => absurd
      (finsupp_eq_zero_of_sum_eq_zero (sum_eq_of_mem_support hP.isHomogeneous hα) ▸ hi)
      (Nat.not_lt_zero _)
  | succ d ih =>
    have hsum {μ : σ →₀ ℕ} (hμ : μ ∈ P.support) := sum_eq_of_mem_support hP.isHomogeneous hμ
    rcases d with _ | _ | d
    · intro α hα β hβ i hi
      obtain ⟨j, _, hj⟩ :=
        exists_ne_zero_of_sum_ne_zero ((hsum hβ).symm ▸ Nat.add_one_ne_zero 0)
      have hα' := finsupp_eq_single_of_sum_eq_one (j := i) (hsum hα) (by omega)
      have hβ' := finsupp_eq_single_of_sum_eq_one (hsum hβ) hj
      exact ⟨j, by grind, by rwa [hα', tsub_self, zero_add, ← hβ']⟩
    · exact isMConvexSupport_of_deg_two_lorentzian hP.isHomogeneous hP.coeff_nonneg <|
        hasAtMostOnePosEig_of_deg_two_concaveOn_log hP.isHomogeneous hP.coeff_nonneg
          (by simpa only [iterPDeriv_zero] using hP.concaveOn_log_iterPDeriv 0)
    · have hih := fun k => ih (isStronglyLogConcave_pderiv hP k)
      intro α hα β hβ i hi
      obtain ⟨k, hαk, hβk⟩ | hsh := em (∃ k : σ, 0 < α k ∧ 0 < β k)
      · exact exchange_of_pderiv_mconvex (hih k) hα hβ hαk hβk hi
      have hdisj (k : σ) : α k = 0 ∨ β k = 0 := by grind
      let dist (γ : σ →₀ ℕ) : ℕ := ∑ k : σ, (γ - α) k
      obtain ⟨γ₀, hγ₀, hm₀⟩ := exists_mixed_of_concaveOn_log hP.isHomogeneous hP.coeff_nonneg
        ((iterPDeriv_zero P ▸ hP.concaveOn_log_iterPDeriv 0).resolve_left
          (support_nonempty.mp ⟨α, hα⟩)) hα hβ hdisj
      obtain ⟨γ, hγMix, hγmin⟩ := exists_min_image (P.support.filter (IsMixedMonomial α β))
        dist ⟨γ₀, mem_filter.mpr ⟨hγ₀, hm₀⟩⟩
      obtain ⟨hγ_supp, hγ_mix⟩ := mem_filter.mp hγMix
      obtain ⟨b₀, hβb₀, hγb₀⟩ := hγ_mix.exists_right
      have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
      have hdist1 : dist γ = 1 := by
        have hge1 : 1 ≤ dist γ := le_trans (Nat.le_sub_of_add_le (by omega))
          (single_le_sum (f := fun k => (γ - α) k) (fun _ _ => Nat.zero_le _) (mem_univ b₀))
        by_contra hne1
        obtain ⟨a₀, hαa₀, hγa₀⟩ := hγ_mix.exists_left
        obtain ⟨r, hαr, hrb₀⟩ : ∃ r, α r < γ r ∧ 0 < (γ - Finsupp.single r (1 : ℕ)) b₀ := by
          obtain ⟨r, hr, hne⟩ | h := em (∃ r, α r < γ r ∧ r ≠ b₀)
          · refine ⟨r, hr, ?_⟩
            simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, tsub_zero] using hγb₀
          · have hdist_eq : dist γ = γ b₀ - α b₀ := (sum_eq_single_of_mem b₀ (mem_univ b₀)
              fun k _ hkb => Finsupp.tsub_apply γ α k ▸
                Nat.sub_eq_zero_of_le (not_lt.mp fun hlt => h ⟨k, hlt, hkb⟩)).trans
              (Finsupp.tsub_apply _ _ _)
            refine ⟨b₀, by omega, ?_⟩
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
        obtain ⟨j, hj, hγ₁⟩ := exchange_of_pderiv_mconvex (hih a₀) hγ_supp hα hγa₀ hαa₀ hαr
        have hdec : dist (γ - Finsupp.single r 1 + Finsupp.single j 1) + 1 = dist γ :=
          finsupp_dist_dec hαr hj
        linarith [hγmin _ (mem_filter.mpr ⟨hγ₁, ⟨j, by omega, by simp⟩,
          ⟨b₀, hβb₀, by simpa only [add_apply] using Nat.lt_add_right _ hrb₀⟩,
          fun k hk => if hkj : k = j then Or.inl (hkj ▸ by omega)
            else hγ_mix.subset_union k (lt_of_lt_of_le (by
              simpa only [add_apply, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne hkj, add_zero] using hk) (Nat.sub_le _ _))⟩)]
      have hα_dist : ∑ k : σ, (α - γ) k = 1 := by
        have : ∑ k : σ, ((α - γ) k + γ k) = ∑ k : σ, ((γ - α) k + α k) :=
          sum_congr rfl fun k _ => by grind [Finsupp.tsub_apply]
        simp only [sum_add_distrib] at this
        linarith [hsum hα, hsum hγ_supp, show ∑ k : σ, (γ - α) k = 1 from hdist1]
      obtain ⟨a₀, _, ha₀⟩ := exists_ne_zero_of_sum_ne_zero (hα_dist.symm ▸ one_ne_zero)
      have hγ_eq : γ = α - Finsupp.single a₀ 1 + Finsupp.single b₀ 1 := Finsupp.ext fun k => by
        have h1 := congrArg (· k) (finsupp_eq_single_of_sum_eq_one hdist1 (j := b₀)
          (Nat.sub_ne_zero_of_lt (by omega)))
        have h2 := congrArg (· k) (finsupp_eq_single_of_sum_eq_one hα_dist ha₀)
        simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
      by_cases ha₀i : a₀ = i
      · exact ⟨b₀, by omega, ha₀i ▸ hγ_eq ▸ hγ_supp⟩
      have hb₀i : i ≠ b₀ := fun h => absurd (h ▸ hαb₀) (by omega)
      obtain ⟨b₁, hb₁, hδ⟩ := exchange_of_pderiv_mconvex (hih b₀) hγ_supp hβ hγb₀ hβb₀ (r := i) <|
        by simpa only [hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm ha₀i),
          Finsupp.single_eq_of_ne hb₀i, tsub_zero, add_zero] using hi
      have hαb₁ : α b₁ = 0 := (hdisj b₁).resolve_right (by omega)
      have hb₁i : i ≠ b₁ := fun h => absurd (h ▸ hαb₁) (by omega)
      obtain ⟨a₂, _, ha₂⟩ := exists_lt_of_sum_lt (s := univ) (g := fun k => α k)
        (f := fun k : σ => (if k = a₀ then 1 else 0) + (if k = i then 1 else 0))
        (by simp [hsum hα, sum_add_distrib])
      obtain ⟨j, hj, hfinal⟩ := exchange_of_pderiv_mconvex (hih a₂) hα hδ (by omega)
        (by
          simp only [hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (r := i) <| by
          simpa only [hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm ha₀i),
            Finsupp.single_eq_of_ne hb₀i, Finsupp.single_eq_of_ne hb₁i, Finsupp.single_eq_same,
            tsub_zero, add_zero] using Nat.sub_lt (by omega : 0 < α i) one_pos
      refine ⟨j, by_contra fun hle => ?_, hfinal⟩
      simp only [hγ_eq, add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne (show j ≠ b₀ from fun h => hle (h ▸ by omega)),
        Finsupp.single_eq_of_ne (show j ≠ b₁ from fun h => hle (h ▸ by omega))] at hj
      omega

/-- **Brändén–Huh Theorem 2.30 (Lorentzian ↔ Strongly Log-Concave)**. -/
theorem isLorentzian_iff_isStronglyLogConcave {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ IsStronglyLogConcave d P :=
  ⟨isLorentzian_imp_isStronglyLogConcave, isStronglyLogConcave_imp_isLorentzian⟩

end ReverseEquivalence

/-! ### Coefficientwise Limit Closure of `IsLorentzian` -/

section LimitClosure

variable {σ : Type*} [Fintype σ]

private noncomputable def degFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm

private lemma mem_degFinset_of_sum_le [DecidableEq σ]
    {d : ℕ} {α : σ →₀ ℕ} (hα : (∑ i : σ, α i) ≤ d) :
    α ∈ degFinset σ d :=
  Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite α, Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      (single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hα,
    Finsupp.equivFunOnFinite.symm_apply_apply α⟩

private lemma eval_eq_sum_degFinset [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    MvPolynomial.eval x P =
      ∑ α ∈ degFinset σ d, P.coeff α * ∏ i : σ, (x i) ^ (α i) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun α hα => mem_degFinset_of_sum_le (sum_eq_of_mem_support hP hα).le)
    fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

/-- Coefficientwise limit closure of `IsLorentzian d`. -/
theorem isLorentzian_of_tendsto
    {d : ℕ} {seq : ℕ → MvPolynomial σ ℝ} {P : MvPolynomial σ ℝ}
    (hdegP : P.IsHomogeneous d) (hseq : ∀ k, IsLorentzian d (seq k))
    (hlim : ∀ α : σ →₀ ℕ,
      Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))) :
    IsLorentzian d P := by
  classical
  rw [isLorentzian_iff_isStronglyLogConcave]
  have hnnP (α : σ →₀ ℕ) : 0 ≤ P.coeff α :=
    ge_of_tendsto' (hlim α) fun k => (hseq k).coeff_nonneg α
  refine ⟨hdegP, hnnP, fun α => (eq_or_ne (iterPDeriv α P) 0).imp_right fun h0 => ?_⟩
  have hle : (∑ i : σ, α i) ≤ d := not_lt.mp fun hgt => h0 (iterPDeriv_eq_zero_of_lt hdegP hgt)
  have hlim_eval (x : σ → ℝ) :
      Filter.Tendsto (fun k => eval x (iterPDeriv α (seq k))) Filter.atTop
        (nhds (eval x (iterPDeriv α P))) := by
    simp_rw [eval_eq_sum_degFinset (isHomogeneous_iterPDeriv hdegP α hle),
      eval_eq_sum_degFinset (isHomogeneous_iterPDeriv (hseq _).isHomogeneous α hle),
      coeff_iterPDeriv]
    exact tendsto_finsetSum _ fun β _ => ((hlim (β + α)).mul_const _).mul_const _
  refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
  have hpos {z : σ → ℝ} (hz : z ∈ posOrthant σ) : 0 < eval z (iterPDeriv α P) :=
    eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hz
  have hlog {z : σ → ℝ} (hz : z ∈ posOrthant σ) := (hlim_eval z).log (hpos hz).ne'
  simpa only [smul_eq_mul] using
    le_of_tendsto_of_tendsto (((hlog hx).const_mul a).add ((hlog hy).const_mul b))
      (hlog (convex_posOrthant σ hx hy ha hb hab)) <|
      ((hlim_eval x).eventually (lt_mem_nhds (hpos hx))).mono fun k hk => by
        simpa only [smul_eq_mul] using (((isLorentzian_iff_isStronglyLogConcave.mp
          (hseq k)).concaveOn_log_iterPDeriv α).resolve_left fun hz => by simp [hz] at hk).2
          hx hy ha hb hab

end LimitClosure

end Cslib.Lorentzian
