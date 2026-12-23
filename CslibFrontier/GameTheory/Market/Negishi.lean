/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.HomogeneousFisher
import CslibFrontier.GameTheory.Market.Welfare
import CslibFrontier.Foundations.Analysis.Berge
import CslibFrontier.Foundations.Analysis.Kakutani
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Analysis.SpecialFunctions.WeightedGeomMean
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Negishi's theorem, log-homogeneous KKT weights, and Eisenberg's aggregation theorem

This module formalizes three closely connected optimization characterizations of competitive market
equilibria from [CodenottiVaradarajan2007]:

1. **Negishi's Theorem (`Theorem 6.3`, Section 6.1.6, pp. 139–140; Negishi 1960):**
   in an `ExchangeMarket I G` where every trader holds a strictly positive initial endowment of
   every good (`∀ i g, 0 < E.endowment i g`) and has a continuous, concave, locally nonsatiated
   utility function on `ℝ_+^G` (note `ConcaveOn.isLocallyNonsatiated_of_nonsatiable` derives local
   nonsatiation from concavity and global nonsatiation as stated in Section 6.1.1, p. 136), there
   exist strictly positive welfare weights `α : I → ℝ` (`∑ i, α i = 1`), a feasible allocation `x`
   maximizing the weighted welfare objective `E.weightedWelfare α y = ∑ i, α i * E.utility i (y i)`
   (`E.IsNegishiOptimal α x`), and nonnegative prices `π` such that `(x, π)` is a competitive
   equilibrium of `E` (`ExchangeMarket.exists_negishi_equilibrium`). When every trader's utility is
   strictly concave on `ℝ_+^G`, the Negishi maximizer is unique, so every optimal solution of the
   Negishi convex program for `α` is an equilibrium allocation
   (`ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn`).
   The existence proof uses Kakutani's fixed-point theorem
   (`Cslib.Kakutani.exists_mem_of_isClosed_graph`) on the product of welfare weights, truncated
   allocations, and bounded Lagrange multipliers, yielding competitive equilibrium existence without
   requiring differentiability.
2. **Log-homogeneous utilities and Negishi KKT characterization (motivated by
   [CodenottiVaradarajan2007], Section 6.1.5, p. 139 and Section 6.1.6, p. 140):**
   * For finite-on-`ℝ₊^G` differentiable concave utilities, Farkas' lemma yields KKT multipliers
     `(π, lam)` at any Negishi maximizer (`ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal`),
     and Negishi KKT plus budget balance `expenditure π (x i) = E.income π i` certifies competitive
     equilibrium (`ExchangeMarket.IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`).
   * A utility function `u` is log-homogeneous on `S` (`IsLogHomogeneousOn`) if
     `u (c • b) = Real.log c + u b` for all `b ∈ S` and `c > 0`, as in
     [CodenottiVaradarajan2007], Section 6.1.5, p. 139—in particular, `Real.log ∘ u₀` on
     `{b ≥ 0 | 0 < u₀ b}` for any degree-`1` homogeneous `u₀`
     (`IsHomogeneousDegOne.isLogHomogeneousOn_log`). Because `Real.log (u₀ (c • b)) → -∞` as
     `c → 0⁺`, a log-homogeneous function cannot be concave or continuous on all of `ℝ₊^G`, and
     putting `Real.log ∘ u₀` directly in `ExchangeMarket.utility` would admit Mathlib's junk value
     `Real.log 0 = 0` on `{b ≥ 0 | u₀ b = 0}`.
   * While [CodenottiVaradarajan2007], pp. 139–140 motivates the log-homogeneous KKT spending
     identity and equilibrium calculation, the positive-utility domain (`E.IsLogNegishiFeasible`,
     `E.IsLogNegishiOptimal`) keeping `u₀` in `ExchangeMarket.utility`, Farkas extraction under
     local continuity and differentiability
     (`ExchangeMarket.exists_isLogNegishiKKT_of_isLogNegishiOptimal`), Euler's identity `L x = 1`
     (`IsLogHomogeneousOn.fderivWithin_self_eq`) forcing `expenditure π (x i) = α i`
     (`ExchangeMarket.IsLogNegishiKKT.expenditure_eq_weight`, which gives `α i = E.income π i`
     when combined with budget balance `expenditure π (x i) = E.income π i`), and budget-balanced
     equilibrium sufficiency for `u₀` using concavity of `Real.log ∘ u₀` on `{b ≥ 0 | 0 < u₀ b}`
     (e.g. via `Cslib.ForMathlib.Analysis.ConcaveOn.log_comp_pos`) plus `u₀ b ≤ 0 < u₀ (x i)` on
     nonpositive-utility bundles
     (`ExchangeMarket.IsLogNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`) are local
     formalizations for this library's `ExchangeMarket` model.
3. **Eisenberg's representative-consumer aggregation theorem (`Section 6.7`, p. 155; Eisenberg
   1961):**
   for a `FisherMarket I G` with positive buyer budgets summing to `1` and continuous, concave,
   nonnegative, degree-`1` homogeneous utilities, the social utility function
   `M.socialUtility s = max {∏ i, (M.utility i (x i)) ^ (M.budget i) | x ≥ 0, ∑ i, x i ≤ s}` is
   attained, positively homogeneous of degree `1`, and concave on `ℝ_+^G`, and at every strictly
   positive price vector `p > 0` (when each buyer has some positive-utility bundle) its single-agent
   demand set at income `1` coincides exactly with the aggregate market demand
   `{∑ i, x i | ∀ i, x i ∈ M.demandSet p i}` (`FisherMarket.mem_demandSet_socialUtility_iff`).

## Main definitions

* `Cslib.GameTheory.Market.IsLogHomogeneousOn`: log-homogeneity `u (c • b) = log c + u b`
  ([CodenottiVaradarajan2007], Section 6.1.5, p. 139).
* `Cslib.GameTheory.Market.ExchangeMarket.weightedWelfare`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsNegishiOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsNegishiKKT`: Negishi weighted welfare objective,
  optimality predicate, and KKT conditions for finite-on-`ℝ₊^G` concave utilities
  ([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140).
* `Cslib.GameTheory.Market.ExchangeMarket.IsLogNegishiFeasible`,
  `Cslib.GameTheory.Market.ExchangeMarket.weightedLogWelfare`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsLogNegishiOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsLogNegishiKKT`: local positive-utility logarithmic
  Negishi objective, optimality predicate, and KKT conditions for `ExchangeMarket` with nonnegative
  homogeneous utilities (motivated by [CodenottiVaradarajan2007], pp. 139–140).
* `Cslib.GameTheory.Market.FisherMarket.socialUtility`: Eisenberg's representative-consumer social
  utility function ([CodenottiVaradarajan2007], Section 6.7, p. 155).

## Main results

* `Cslib.GameTheory.Market.ConcaveOn.isLocallyNonsatiated_of_nonsatiable`: concavity plus global
  nonsatiation on `ℝ_+^G` implies local nonsatiation.
* `Cslib.GameTheory.Market.ExchangeMarket.exists_negishi_equilibrium`,
  `ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn`:
  **Theorem 6.3 (Negishi's Theorem)** ([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140).
* `Cslib.GameTheory.Market.IsLogHomogeneousOn.fderivWithin_self_eq`,
  `Cslib.GameTheory.Market.ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal`,
  `ExchangeMarket.IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`,
  `Cslib.GameTheory.Market.ExchangeMarket.exists_isLogNegishiKKT_of_isLogNegishiOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsLogNegishiKKT.expenditure_eq_weight`,
  `ExchangeMarket.IsLogNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`:
  local `ExchangeMarket` formalizations motivated by the log-homogeneous KKT spending identity and
  equilibrium calculation in [CodenottiVaradarajan2007], pp. 139–140: Farkas KKT extraction under
  local continuity and differentiability, the spending identity `expenditure π (x i) = α i` (which
  yields `α i = E.income π i` under budget balance `expenditure π (x i) = E.income π i`), and
  budget-balanced equilibrium sufficiency for finite concave utilities and for nonnegative
  degree-`1` homogeneous utilities over positive-utility allocations.
* `Cslib.GameTheory.Market.FisherMarket.isHomogeneousDegOne_socialUtility`,
  `Cslib.GameTheory.Market.FisherMarket.concaveOn_socialUtility`,
  `Cslib.GameTheory.Market.FisherMarket.mem_demandSet_socialUtility_iff`: **Eisenberg's
  representative-consumer aggregation theorem** ([CodenottiVaradarajan2007], Section 6.7, p. 155).

## References

* [CodenottiVaradarajan2007], Section 6.1.1, p. 136; Section 6.1.5, p. 139; Section 6.1.6,
  Theorem 6.3, pp. 139–140; Section 6.7, p. 155
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Matrix Set
open Cslib.ForMathlib (isCompact_nonneg_sum_le isCompact_nonneg_sum_eq_one)
open scoped BigOperators Topology

/-! ### Concavity + global nonsatiation implies local nonsatiation -/

section Nonsatiation

/-- Concavity plus global nonsatiation on `ℝ_+^G` (the standing assumptions of
[CodenottiVaradarajan2007], Section 6.1.1, p. 136) implies `IsLocallyNonsatiated`. -/
theorem ConcaveOn.isLocallyNonsatiated_of_nonsatiable {G : Type*} [Finite G]
    {u : (G → ℝ) → ℝ} (hconc : ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u)
    (hns : ∀ b : G → ℝ, (∀ g, 0 ≤ b g) → ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ u b < u y) :
    IsLocallyNonsatiated u := by
  have : Fintype G := Fintype.ofFinite G
  intro b hb ε hε
  obtain ⟨y, hy, huy⟩ := hns b hb
  set M : ℝ := ∑ g : G, |y g - b g|
  have hM_nn : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := ε / (ε + 1 + M)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨(1 - t) • b + t • y,
    fun g => add_nonneg (mul_nonneg h1t_nn (hb g)) (mul_nonneg ht_pos.le (hy g)),
    fun g => ?_, ?_⟩
  · rw [show ((1 - t) • b + t • y) g - b g = t * (y g - b g) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, abs_mul, abs_of_pos ht_pos]
    have htd : t * (ε + 1 + M) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [single_le_sum (f := fun k => |y k - b k|) (fun _ _ => abs_nonneg _) (mem_univ g)]
  · have hcomb := hconc.2 hb hy h1t_nn ht_pos.le (by ring)
    simp only [smul_eq_mul] at hcomb; nlinarith

end Nonsatiation

/-! ### Negishi's Theorem (`Theorem 6.3`) -/

namespace ExchangeMarket

section Negishi

variable {I G : Type*} [Fintype I] (E : ExchangeMarket I G)

/-- **Negishi weighted social welfare** `∑ i, α i * E.utility i (x i)`
([CodenottiVaradarajan2007], Section 6.1.6, Theorem 6.3, p. 140). -/
def weightedWelfare (α : I → ℝ) (x : I → G → ℝ) : ℝ :=
  ∑ i : I, α i * E.utility i (x i)

theorem weightedWelfare_eq_sum (α : I → ℝ) (x : I → G → ℝ) :
    E.weightedWelfare α x = ∑ i : I, α i * E.utility i (x i) := by rfl

/-- Allocation `x` is **Negishi-optimal** for welfare weights `α` if it maximizes
`E.weightedWelfare α` over all feasible allocations of `E` ([CodenottiVaradarajan2007],
Section 6.1.6, Theorem 6.3, p. 140). -/
@[expose] def IsNegishiOptimal (α : I → ℝ) (x : I → G → ℝ) : Prop :=
  E.IsFeasibleAllocation x ∧
    ∀ y : I → G → ℝ, E.IsFeasibleAllocation y → E.weightedWelfare α y ≤ E.weightedWelfare α x

/-- Under strictly concave utilities and strictly positive weights `α > 0`, any two Negishi-optimal
allocations coincide. -/
theorem IsNegishiOptimal.eq_of_strictConcaveOn {E : ExchangeMarket I G}
    {α : I → ℝ} {x y : I → G → ℝ}
    (hα : ∀ i, 0 < α i)
    (hsc : ∀ i, StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hx : E.IsNegishiOptimal α x) (hy : E.IsNegishiOptimal α y) :
    x = y := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  let m : I → G → ℝ := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • y i
  have hm_feas : E.IsFeasibleAllocation m :=
    ⟨fun i g => by
        simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hx.1.1 i g, hy.1.1 i g],
      fun g => by
        simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        linarith [hx.1.2 g, hy.1.2 g]⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum_lt : ∑ i : I, ((1 / 2 : ℝ) * (α i * E.utility i (x i)) +
      (1 / 2 : ℝ) * (α i * E.utility i (y i))) < ∑ i : I, α i * E.utility i (m i) :=
    sum_lt_sum (fun i _ => by
      have h1 := (hsc i).concaveOn.2 (hx.1.1 i) (hy.1.1 i) hhalf.le hhalf.le (by norm_num)
      simp only [smul_eq_mul] at h1; nlinarith [hα i])
      ⟨i₀, mem_univ i₀, by
        have h1 := (hsc i₀).2 (hx.1.1 i₀) (hy.1.1 i₀) hi₀ hhalf hhalf (by norm_num)
        simp only [smul_eq_mul] at h1; nlinarith [hα i₀]⟩
  simp only [sum_add_distrib, ← mul_sum] at hsum_lt; linarith
    [hx.2 m hm_feas, hy.2 m hm_feas, E.weightedWelfare_eq_sum α x,
      E.weightedWelfare_eq_sum α y, E.weightedWelfare_eq_sum α m]

/-- The box `∏ g, [0, 2 · E.totalSupply g]` of bundles over which the Negishi fixed-point argument
maximizes: it contains every bundle of a feasible allocation, with room to perturb it. -/
private def bbox : Set (G → ℝ) :=
  Set.pi Set.univ fun g => Icc 0 (2 * E.totalSupply g)

private theorem isCompact_bbox : IsCompact E.bbox :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem bbox_subset : E.bbox ⊆ {b : G → ℝ | ∀ g, 0 ≤ b g} :=
  fun _ hb g => (hb g (mem_univ g)).1

private theorem zero_mem_bbox : (0 : G → ℝ) ∈ E.bbox :=
  fun g _ => ⟨le_rfl, mul_nonneg zero_le_two (E.totalSupply_nonneg g)⟩

/-- A nonnegative bundle exceeding trader `i`'s bundle in a feasible allocation by at most the total
supply lies in the box. -/
private theorem IsFeasibleAllocation.mem_bbox_of_le {E : ExchangeMarket I G}
    {x : I → G → ℝ} (hx : E.IsFeasibleAllocation x) {i : I} {b : G → ℝ} (hb : ∀ g, 0 ≤ b g)
    (hle : ∀ g, b g ≤ x i g + E.totalSupply g) : b ∈ E.bbox := fun g _ =>
  ⟨hb g, by linarith [hle g, (single_le_sum (fun k _ => hx.1 k g) (mem_univ i)).trans (hx.2 g)]⟩

private theorem IsFeasibleAllocation.mem_bbox {E : ExchangeMarket I G}
    {x : I → G → ℝ} (hx : E.IsFeasibleAllocation x) (i : I) : x i ∈ E.bbox :=
  hx.mem_bbox_of_le (hx.1 i) fun g => le_add_of_nonneg_right (E.totalSupply_nonneg g)

/-- The welfare Lagrangian `∑ i, (α i * u_i (x i) - lam · x i)`, maximized over the box in the
Negishi fixed-point argument. -/
private def negishiLagrangian [Fintype G] (α : I → ℝ) (lam : G → ℝ) (x : I → G → ℝ) : ℝ :=
  ∑ i : I, (α i * E.utility i (x i) - expenditure lam (x i))

/-- A maximizer of the welfare Lagrangian over the box maximizes each trader's term over the box:
compare with the allocation that changes only trader `i`'s bundle. -/
private theorem negishiLagrangian_term_le [Fintype G] {α : I → ℝ} {lam : G → ℝ}
    {x : I → G → ℝ} (hx : ∀ i, x i ∈ E.bbox)
    (hmax : ∀ z : I → G → ℝ, (∀ i, z i ∈ E.bbox) →
      E.negishiLagrangian α lam z ≤ E.negishiLagrangian α lam x)
    (i : I) {b : G → ℝ} (hb : b ∈ E.bbox) :
    α i * E.utility i b - expenditure lam b ≤ α i * E.utility i (x i) - expenditure lam (x i) := by
  classical
  have h := hmax (Function.update x i b)
    ((Function.forall_update_iff x fun _ v => v ∈ E.bbox).2 ⟨hb, fun k _ => hx k⟩)
  rw [negishiLagrangian, negishiLagrangian, sum_apply_update_of_mem (mem_univ i)
    (fun j v => α j * E.utility j v - expenditure lam v), ← add_sum_erase _ _ (mem_univ i)] at h
  linarith

/-- States `(α, x, lam)` of the Negishi fixed-point argument: welfare weights, an allocation and
multipliers on goods. -/
private abbrev NegishiState (I G : Type*) := (I → ℝ) × (I → G → ℝ) × (G → ℝ)

open Cslib.Berge in
/-- Kakutani fixed-point step for Negishi's theorem: produces a triple `(α, x, lam)` on
`Δ_I × box^I × {lam ≥ 0 | ∑ lam ≤ B}` that simultaneously maximizes the welfare Lagrangian
over `box^I`, maximizes excess-demand value over bounded multipliers, and fixes the
surplus-adjusted welfare weights `α`. -/
private theorem exists_negishi_fixedPt [Nonempty I] [Fintype G]
    (E : ExchangeMarket I G)
    (hconc : ∀ i : I, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {B : ℝ} (hB_pos : 0 < B) :
    let Λ : Set (G → ℝ) := {lam | (∀ g, 0 ≤ lam g) ∧ ∑ g : G, lam g ≤ B}
    ∃ (α : I → ℝ) (x : I → G → ℝ) (lam : G → ℝ),
      ((∀ i, 0 ≤ α i) ∧ ∑ i : I, α i = 1) ∧ (∀ i, x i ∈ E.bbox) ∧ lam ∈ Λ ∧
      (∀ i : I, α i = (α i + max 0 (E.income lam i - expenditure lam (x i))) /
        (1 + ∑ k : I, max 0 (E.income lam k - expenditure lam (x k)))) ∧
      (∀ z : I → G → ℝ, (∀ i, z i ∈ E.bbox) →
        E.negishiLagrangian α lam z ≤ E.negishiLagrangian α lam x) ∧
      (∀ l ∈ Λ, expenditure l (E.excessDemand x) ≤ expenditure lam (E.excessDemand x)) := by
  intro Λ
  let X₂ : Set (I → G → ℝ) := Set.univ.pi fun _ => E.bbox
  let ΔI : Set (I → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i : I, α i = 1}
  have hΔI_ne : ΔI.Nonempty := ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity, by
    simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]⟩
  have hΔI_conv : Convex ℝ ΔI := fun _ h₁ _ h₂ _ _ ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h₁.2, h₂.2,
        mul_one, hab]⟩
  have hX₂_ne : X₂.Nonempty := ⟨0, fun _ _ => E.zero_mem_bbox⟩
  have hX₂_conv : Convex ℝ X₂ := convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hX₂_comp : IsCompact X₂ := isCompact_univ_pi fun _ => E.isCompact_bbox
  have hΛ_ne : Λ.Nonempty := ⟨0, fun _ => le_rfl, by simp [hB_pos.le]⟩
  have hΛ_conv : Convex ℝ Λ := fun _ h₁ _ h₂ _ _ ha hb hab =>
    ⟨fun g => add_nonneg (mul_nonneg ha (h₁.1 g)) (mul_nonneg hb (h₂.1 g)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]; nlinarith
        [h₁.2, h₂.2]⟩
  have hΛ_comp : IsCompact Λ := isCompact_nonneg_sum_le B
  let K : Set (NegishiState I G) := ΔI ×ˢ (X₂ ×ˢ Λ)
  have hK_comp : IsCompact K := isCompact_nonneg_sum_eq_one.prod (hX₂_comp.prod hΛ_comp)
  let gα : NegishiState I G → I → ℝ := fun q i =>
    (q.1 i + max 0 (E.income q.2.2 i - expenditure q.2.2 (q.2.1 i))) /
      (1 + ∑ k : I, max 0 (E.income q.2.2 k - expenditure q.2.2 (q.2.1 k)))
  let uX : NegishiState I G → (I → G → ℝ) → ℝ := fun q z => E.negishiLagrangian q.1 q.2.2 z
  let uΛ : NegishiState I G → (G → ℝ) → ℝ := fun q l => expenditure l (E.excessDemand q.2.1)
  let F : NegishiState I G → Set (NegishiState I G) := fun q =>
    {gα q} ×ˢ (argmaxSet (fun _ => X₂) uX q ×ˢ argmaxSet (fun _ => Λ) uΛ q)
  have huX_cont : ContinuousOn (fun p : NegishiState I G × (I → G → ℝ) => uX p.1 p.2)
      (K ×ˢ X₂) := by
    simp only [uX, negishiLagrangian, expenditure_eq_sum]
    refine continuousOn_finsetSum univ fun i _ => ContinuousOn.sub ?_ (by fun_prop)
    exact (Continuous.continuousOn (by fun_prop)).mul ((hcont i).comp
      (Continuous.continuousOn (by fun_prop)) fun _ hp => E.bbox_subset (hp.2 i trivial))
  have huΛ_cont : Continuous fun p : NegishiState I G × (G → ℝ) => uΛ p.1 p.2 := by
    simp only [uΛ, expenditure_eq_sum, excessDemand_eq]
    fun_prop
  have hgα_cont : Continuous gα := by
    simp only [gα, income_eq, expenditure_eq_sum]
    fun_prop (disch := exact fun _ => by positivity)
  have hF_ne : ∀ q ∈ K, (F q).Nonempty := fun q hq =>
    (Set.singleton_nonempty _).prod
      ((argmaxSet_nonempty (Γ := fun _ => X₂) (u := uX) hX₂_ne hX₂_comp
        (huX_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hz => ⟨hq, hz⟩)).prod
      (argmaxSet_nonempty (Γ := fun _ => Λ) (u := uΛ) hΛ_ne hΛ_comp
        (huΛ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn))
  have hF_sub : ∀ q ∈ K, F q ⊆ K := fun q hq q' hq' =>
    ⟨(mem_singleton_iff.1 hq'.1).symm ▸ ⟨fun i => div_nonneg (add_nonneg (hq.1.1 i)
      (le_max_left 0 _)) (by positivity), by
        rw [← sum_div, sum_add_distrib, hq.1.2, div_self (by positivity)]⟩,
      hq'.2.1.1, hq'.2.2.1⟩
  have huX_conc : ∀ q ∈ K, ConcaveOn ℝ X₂ (uX q) := fun q hq =>
    ⟨hX₂_conv, fun _ h₁ _ h₂ _ _ ha hb hab => by
      simp only [uX, negishiLagrangian, smul_eq_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hu := (hconc i).2 (E.bbox_subset (h₁ i trivial)) (E.bbox_subset (h₂ i trivial)) ha hb hab
      simp only [Pi.add_apply, Pi.smul_apply, expenditure_add, expenditure_smul_right,
        smul_eq_mul] at hu ⊢; nlinarith [mul_le_mul_of_nonneg_left hu (hq.1.1 i)]⟩
  have hF_conv : ∀ q ∈ K, Convex ℝ (F q) := fun q hq =>
    (convex_singleton _).prod
      ((convex_argmaxSet (Γ := fun _ => X₂) hX₂_conv (huX_conc q hq).quasiconcaveOn).prod
        (convex_argmaxSet (Γ := fun _ => Λ) hΛ_conv
          (ConcaveOn.quasiconcaveOn ⟨hΛ_conv, fun _ _ _ _ _ _ _ _ _ => le_of_eq <| by
            sum_ring [uΛ, expenditure_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩)))
  have hF_graph : IsClosed {p : NegishiState I G × NegishiState I G | p.1 ∈ K ∧ p.2 ∈ F p.1} := by
    convert (isClosed_eq (continuous_fst.comp continuous_snd)
      (hgα_cont.comp continuous_fst)).inter
      (((isClosed_graph_argmaxSet_const hK_comp.isClosed hX₂_comp.isClosed huX_cont).preimage
        (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inter
      ((isClosed_graph_argmaxSet_const hK_comp.isClosed hΛ_comp.isClosed
        huΛ_cont.continuousOn).preimage
        (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))) using 1
    ext p
    simp only [F, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_prod, mem_singleton_iff]
    tauto
  obtain ⟨⟨α, x, lam⟩, hmem, hfix⟩ := Cslib.Kakutani.exists_mem_of_isClosed_graph
    (hΔI_ne.prod (hX₂_ne.prod hΛ_ne)) hK_comp (hΔI_conv.prod (hX₂_conv.prod hΛ_conv))
    hF_ne hF_sub hF_conv hF_graph
  exact ⟨α, x, lam, hmem.1, fun i => hmem.2.1 i trivial, hmem.2.2,
    fun i => congrFun (mem_singleton_iff.1 hfix.1) i,
    fun z hz => hfix.2.1.2 z fun i _ => hz i, hfix.2.2.2⟩

/-- **Negishi's Theorem (Theorem 6.3)** (Negishi 1960; [CodenottiVaradarajan2007], Section 6.1.6,
pp. 139–140): in a finite Arrow–Debreu exchange economy where every trader holds a strictly
positive initial endowment of every good (`∀ i g, 0 < E.endowment i g`) and every trader's utility
function is concave, continuous on `ℝ_+^G`, and locally nonsatiated, there exist strictly positive
welfare weights `α : I → ℝ` (`∑ i, α i = 1`), a Negishi-optimal allocation `x` maximizing
`∑ i, α i * E.utility i (x i)` over all feasible allocations, and nonnegative prices `π` such that
`(x, π)` is a competitive equilibrium of `E`. -/
theorem exists_negishi_equilibrium [Nonempty I] [Fintype G]
    (hw : ∀ (i : I) (g : G), 0 < E.endowment i g)
    (hconc : ∀ i : I, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hlns : ∀ i : I, IsLocallyNonsatiated (E.utility i)) :
    ∃ (α : I → ℝ) (x : I → G → ℝ) (π : G → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : I, α i = 1) ∧
      E.IsNegishiOptimal α x ∧ E.IsCompetitiveEquilibrium x π := by
  classical
  have hG_ne : Nonempty G := by_contra fun hG =>
    have := not_nonempty_iff.1 hG
    (hlns (Classical.arbitrary I) 0 isEmptyElim 1 one_pos).elim fun _ ⟨_, _, h⟩ =>
      h.ne (congrArg _ (Subsingleton.elim _ _))
  obtain ⟨gMin, hgMin⟩ := Finite.exists_min E.totalSupply
  have hWmin_pos : 0 < E.totalSupply gMin :=
    E.totalSupply_eq_sum gMin ▸ sum_pos (fun i _ => hw i gMin) univ_nonempty
  set Wmin : ℝ := E.totalSupply gMin
  choose M hM using fun i => (E.isCompact_bbox.image_of_continuousOn
    (((hcont i).mono E.bbox_subset).sub continuousOn_const)).bddAbove
  obtain ⟨Umax, hUmax⟩ : ∃ U, ∀ i, M i ≤ U := (Finite.exists_max M).elim fun i hi => ⟨M i, hi⟩
  have hUmax_le (i : I) {b : G → ℝ} (hb : b ∈ E.bbox) : E.utility i b - E.utility i 0 ≤ Umax :=
    (hM i ⟨b, hb, rfl⟩).trans (hUmax i)
  set B : ℝ := (Umax + 1) / Wmin
  have hB_pos : 0 < B := div_pos (by linarith [(show 0 ≤ Umax by
    simpa using hUmax_le (Classical.arbitrary I) E.zero_mem_bbox)]) hWmin_pos
  obtain ⟨α, x, lam, hα_mem, hx_mem, hlam_mem, hα_fix, hx_max, hlam_max⟩ :=
    exists_negishi_fixedPt E hconc hcont hB_pos
  have hterm := E.negishiLagrangian_term_le hx_mem hx_max
  have hsum_exp : ∑ i : I, expenditure lam (x i) = expenditure lam E.totalSupply +
      expenditure lam (E.excessDemand x) := by sum_ring [E.expenditure_excessDemand, E.sum_income]
  -- Step 1: Total expenditure bound `∑ i, expenditure lam (x i) ≤ Umax` via `z = 0`.
  have hsum_exp_le : ∑ i : I, expenditure lam (x i) ≤ Umax := by
    have h0 := hx_max 0 fun _ => E.zero_mem_bbox
    have hgain := sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hUmax_le i (hx_mem i)) (hα_mem.1 i)
    simp only [negishiLagrangian, Pi.zero_apply, expenditure_zero_right, sub_zero, mul_sub,
      sum_sub_distrib, ← sum_mul, hα_mem.2, one_mul] at h0 hgain; linarith
  -- Step 2: Market clearing `∀ g, E.excessDemand x g ≤ 0` and complementary slackness.
  have hclear : ∀ g : G, E.excessDemand x g ≤ 0 := by
    by_contra! ⟨g₀, hg₀⟩
    obtain ⟨gMax, hgMax⟩ := Finite.exists_max (E.excessDemand x)
    have hMex : 0 < E.excessDemand x gMax := hg₀.trans_le (hgMax g₀)
    have hge : B * E.excessDemand x gMax ≤ expenditure lam (E.excessDemand x) := by
      simpa [expenditure_eq_sum, Pi.single_apply] using
        hlam_max (Pi.single gMax B) ⟨(Pi.single_nonneg.2 hB_pos.le : (0 : G → ℝ) ≤ _), by simp⟩
    have hle := expenditure_mono hlam_mem.1 hgMax
    have hsup := expenditure_mono hlam_mem.1 hgMin
    simp only [expenditure_eq_sum, ← sum_mul] at hge hle hsup hsum_exp hsum_exp_le
    nlinarith [le_of_mul_le_mul_right (hge.trans hle) hMex, mul_pos hB_pos hMex,
      show B * Wmin = Umax + 1 from div_mul_cancel₀ _ hWmin_pos.ne']
  have hx_feas : E.IsFeasibleAllocation x :=
    ⟨fun i => E.bbox_subset (hx_mem i), fun g => sub_nonpos.1 (E.excessDemand_eq x g ▸ hclear g)⟩
  have hexp_ex0 : expenditure lam (E.excessDemand x) = 0 := le_antisymm
    ((expenditure_mono hlam_mem.1 hclear).trans_eq (expenditure_zero_right lam))
    (by simpa using hlam_max 0 ⟨fun _ => le_rfl, by simp [hB_pos.le]⟩)
  -- Step 3: `lam` is nonzero (`∃ g, 0 < lam g`), so every trader has positive income.
  have hlam_pos : ∃ g : G, 0 < lam g := by
    by_contra! hzero
    obtain ⟨i₀, -, hi₀⟩ := exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ)) (g := α)
      (by simp [hα_mem.2])
    obtain ⟨b', hb'_nn, hb'_dist, hb'_gt⟩ := hlns i₀ (x i₀) (hx_feas.1 i₀) Wmin hWmin_pos
    have h := hterm i₀ (hx_feas.mem_bbox_of_le hb'_nn fun g => by
      linarith [le_abs_self (b' g - x i₀ g), hb'_dist g, hgMin g])
    simp only [show lam = 0 from funext fun g => le_antisymm (hzero g) (hlam_mem.1 g),
      expenditure_zero_left, sub_zero] at h; nlinarith
  have hinc_pos (i : I) : 0 < E.income lam i := hlam_pos.elim fun g₀ hg₀ =>
    ((E.income_eq lam i).trans (expenditure_eq_sum lam (E.endowment i))) ▸ sum_pos'
      (fun g _ => mul_nonneg (hlam_mem.1 g) (hw i g).le) ⟨g₀, mem_univ _, mul_pos hg₀ (hw i g₀)⟩
  -- Step 4: Budget balance `∀ i, expenditure lam (x i) = E.income lam i` and `∀ i, 0 < α i`.
  let s : I → ℝ := fun i => E.income lam i - expenditure lam (x i)
  have hsum_s : ∑ i : I, s i = 0 := by simp only [s, sum_sub_distrib, E.sum_income]; linarith
  have hα0_s (i : I) (hα0 : α i = 0) : 0 < s i := by
    have h := hterm i E.zero_mem_bbox
    simp only [s, hα0, zero_mul, expenditure_zero_right, sub_zero, zero_sub] at h ⊢; linarith
      [hinc_pos i]
  set S : ℝ := ∑ k : I, max 0 (s k)
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => le_max_left 0 _
  have hαS (i : I) : α i * S = max 0 (s i) := by
    linarith [(eq_div_iff (by linarith : 1 + S ≠ 0)).1 (hα_fix i)]
  have hS0 : S = 0 := by_contra fun hne => (sum_pos (fun i _ => by_contra fun hle =>
    (not_lt.1 hle).not_gt <| hα0_s i <|
      (mul_eq_zero.1 ((hαS i).trans (max_eq_left (not_lt.1 hle)))).resolve_right
        (hS_nn.lt_of_ne' hne).ne') univ_nonempty).ne' hsum_s
  have hs0 (i : I) : s i = 0 := (sum_eq_zero_iff_of_nonpos fun k _ => max_eq_left_iff.1
    (by rw [← hαS k, hS0, mul_zero])).1 hsum_s i (Finset.mem_univ i)
  have hα_pos (i : I) : 0 < α i := (hα_mem.1 i).lt_of_ne' fun h0 => (hα0_s i h0).ne' (hs0 i)
  -- Step 5: Negishi optimality of `x` for `α` and competitive equilibrium `(x, lam)`.
  exact ⟨α, x, lam, hα_pos, hα_mem.2, ⟨hx_feas, fun y hy => by
    have hL_le := hx_max y hy.mem_bbox
    simp only [negishiLagrangian, sum_sub_distrib] at hL_le; linarith
      [hy.sum_expenditure_le_totalSupply hlam_mem.1, E.weightedWelfare_eq_sum α y,
        E.weightedWelfare_eq_sum α x]⟩,
    hlam_mem.1, fun i => E.mem_demandSet.2 <| Market.mem_demandSet.2
      ⟨⟨hx_feas.1 i, (sub_eq_zero.1 (hs0 i)).ge⟩, fun b hb => by
        have hMb_nn : 0 ≤ ∑ g : G, b g := sum_nonneg fun g _ => hb.1 g
        set t : ℝ := Wmin / (Wmin + ∑ g : G, b g)
        have ht_pos : 0 < t := div_pos hWmin_pos (by positivity)
        have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))
        have htd : t * (Wmin + ∑ g : G, b g) = Wmin := div_mul_cancel₀ _ (by positivity)
        have hy := hterm i (b := (1 - t) • x i + t • b) (hx_feas.mem_bbox_of_le
          (fun g => add_nonneg (mul_nonneg h1t_nn (hx_feas.1 i g)) (mul_nonneg ht_pos.le (hb.1 g)))
          fun g => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
              [single_le_sum (fun k _ => hb.1 k) (Finset.mem_univ g), hgMin g, hx_feas.1 i g])
        have hu := (hconc i).2 (hx_feas.1 i) hb.1 h1t_nn ht_pos.le (by ring)
        simp only [expenditure_add, expenditure_smul_right, smul_eq_mul] at hy hu; nlinarith
          [mul_le_mul_of_nonneg_left hu (hα_pos i).le, hb.2, sub_eq_zero.1 (hs0 i),
            mul_pos (hα_pos i) ht_pos]⟩,
    hclear, hx_feas.price_mul_excessDemand_eq_zero hlam_mem.1 hexp_ex0⟩

/-- **Strictly concave Negishi's Theorem (Theorem 6.3, universal form)**
([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140): when every trader's utility function is
strictly concave, continuous on `ℝ_+^G`, and locally nonsatiated, and every trader holds a positive
initial endowment of every good, there exist strictly positive welfare weights `α` (`∑ i, α i = 1`)
and prices `π` such that **every** optimal solution `x` of the Negishi convex program for `α` forms
a competitive equilibrium `(x, π)` of `E`. -/
theorem exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn [Nonempty I] [Fintype G]
    (hw : ∀ (i : I) (g : G), 0 < E.endowment i g)
    (hsc : ∀ i : I, StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hlns : ∀ i : I, IsLocallyNonsatiated (E.utility i)) :
    ∃ (α : I → ℝ) (π : G → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : I, α i = 1) ∧
      (∃ x, E.IsNegishiOptimal α x) ∧
      ∀ x : I → G → ℝ, E.IsNegishiOptimal α x → E.IsCompetitiveEquilibrium x π := by
  obtain ⟨α, x₀, π, hα_pos, hα_sum, hopt₀, heq₀⟩ :=
    E.exists_negishi_equilibrium hw (fun i => (hsc i).concaveOn) hcont hlns
  exact ⟨α, π, hα_pos, hα_sum, ⟨x₀, hopt₀⟩, fun x hx =>
    (hx.eq_of_strictConcaveOn hα_pos hsc hopt₀).symm ▸ heq₀⟩

end Negishi

end ExchangeMarket

/-! ### Log-homogeneous utilities and Negishi KKT characterization (`§6.1.5`, `§6.1.6`) -/

section LogHomogeneous

variable {G : Type*}

/-- A utility function `u : (G → ℝ) → ℝ` is **log-homogeneous on `S`**
([CodenottiVaradarajan2007], Section 6.1.5, p. 139) if `u (c • b) = Real.log c + u b` for every
`b ∈ S` and every positive scalar `c > 0`. -/
@[expose] def IsLogHomogeneousOn (S : Set (G → ℝ)) (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃b : G → ℝ⦄, b ∈ S → ∀ ⦃c : ℝ⦄, 0 < c → u (c • b) = Real.log c + u b

/-- Composing a positively homogeneous degree-`1` utility `u` with `Real.log` yields a
log-homogeneous function on `{b | (∀ g, 0 ≤ b g) ∧ 0 < u b}`. -/
theorem IsHomogeneousDegOne.isLogHomogeneousOn_log {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) :
    IsLogHomogeneousOn {b : G → ℝ | (∀ g, 0 ≤ b g) ∧ 0 < u b} (fun b => Real.log (u b)) := by
  intro b hb c hc
  dsimp only
  rw [hhom hb.1 hc, Real.log_mul hc.ne' hb.2.ne']

/-- **Euler's identity for log-homogeneous functions**: if `u` is log-homogeneous on `S`, `x ∈ S` is
nonnegative, and `u` has Fréchet derivative `L` within `ℝ_+^G` at `x`, then `L x = 1`. -/
theorem IsLogHomogeneousOn.fderivWithin_self_eq [Finite G] {S : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hlog : IsLogHomogeneousOn S u) {x : G → ℝ} (hxS : x ∈ S) (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    L x = 1 :=
  (hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg hx hL).unique
    ((show HasDerivAt (fun t : ℝ => Real.log t + u x) 1 1 by
        simpa only [inv_one] using (Real.hasDerivAt_log one_ne_zero).add_const (u x))
      |>.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun _ ht => hlog hxS (mem_Ioi.1 ht)))

/-- Partial-derivative coordinate form of Euler's identity for log-homogeneous functions:
`∑ g, L (Pi.single g 1) * x g = 1`. -/
theorem IsLogHomogeneousOn.sum_partial_mul_eq [Fintype G] [DecidableEq G] {S : Set (G → ℝ)}
    {u : (G → ℝ) → ℝ} (hlog : IsLogHomogeneousOn S u) {x : G → ℝ} (hxS : x ∈ S)
    (hx : ∀ g, 0 ≤ x g) {L : (G → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    ∑ g : G, L (Pi.single g 1) * x g = 1 := by
  rw [← continuousLinearMap_apply_eq_sum L x]
  exact hlog.fderivWithin_self_eq hxS hx hL

end LogHomogeneous

namespace ExchangeMarket

section NegishiKKT

variable {I G : Type*} [Fintype I] (E : ExchangeMarket I G)

/-- **Karush–Kuhn–Tucker optimality conditions for Negishi's convex program**
([CodenottiVaradarajan2007], Section 6.1.6, p. 140): dual prices `π ≥ 0` and nonnegativity
multipliers `lam ≥ 0` satisfying complementary slackness and
`α i * ∂u_i/∂x_{ig}(x i) = π g - lam i g`. -/
structure IsNegishiKKT [DecidableEq G] (α : I → ℝ) (x : I → G → ℝ)
    (L : I → (G → ℝ) →L[ℝ] ℝ) (π : G → ℝ) (lam : I → G → ℝ) : Prop where
  /-- Primal allocation is feasible (`x ≥ 0`, `∑_i x_{ig} ≤ W_g`). -/
  feas : E.IsFeasibleAllocation x
  /-- Each trader's utility is differentiable within `ℝ_+^G` at `x i` with derivative `L i`. -/
  hasFDeriv : ∀ i : I, HasFDerivWithinAt (E.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  /-- Prices are nonnegative (`π_g ≥ 0`). -/
  price_nonneg : ∀ g : G, 0 ≤ π g
  /-- Nonnegativity multipliers are nonnegative (`λ_{ig} ≥ 0`). -/
  lam_nonneg : ∀ (i : I) (g : G), 0 ≤ lam i g
  /-- Supply complementary slackness `π_g * E.excessDemand x g = 0`. -/
  supply_slackness : ∀ g : G, π g * E.excessDemand x g = 0
  /-- Nonnegativity complementary slackness `λ_{ig} * x_{ig} = 0`. -/
  nonneg_slackness : ∀ (i : I) (g : G), lam i g * x i g = 0
  /-- Stationarity `α_i * ∂u_i/∂x_{ig}(x_i) = π_g - λ_{ig}`. -/
  stationarity : ∀ (i : I) (g : G), α i * L i (Pi.single g 1) = π g - lam i g

/-- **KKT sufficiency for competitive equilibrium**: if `(x, L, π, lam)` satisfies Negishi KKT
conditions for strictly positive weights `α > 0` and concave utilities, and every trader's bundle
costs `E.income π i` (vanishing budget transfers), then `(x, π)` is a competitive equilibrium. -/
theorem IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income [Fintype G] [DecidableEq G]
    {E : ExchangeMarket I G} {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : E.IsNegishiKKT α x L π lam)
    (hα : ∀ i, 0 < α i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hbal : ∀ i, expenditure π (x i) = E.income π i) :
    E.IsCompetitiveEquilibrium x π :=
  ⟨hkkt.price_nonneg, fun i => E.mem_demandSet.2 <| Market.mem_demandSet.2
    ⟨⟨hkkt.feas.1 i, (hbal i).le⟩, fun _ hb =>
      le_of_concaveOn_kkt (hconc i) (hkkt.feas.1 i) hb.1 (hkkt.hasFDeriv i) (hα i)
        (hkkt.lam_nonneg i) hb.1 (hkkt.stationarity i) (hkkt.nonneg_slackness i)
        ((hbal i).symm ▸ hb.2)⟩,
    fun g => E.excessDemand_eq x g ▸ sub_nonpos.2 (hkkt.feas.2 g), hkkt.supply_slackness⟩

/-- **Unconditional KKT existence for Negishi's convex program via Farkas' lemma**
([CodenottiVaradarajan2007], Section 6.1.6, p. 140): every differentiable maximizer `x` of
`E.weightedWelfare α` over feasible allocations admits nonnegative KKT multipliers `(π, lam)`. -/
theorem exists_isNegishiKKT_of_isNegishiOptimal [Finite G] [DecidableEq G] {E : ExchangeMarket I G}
    {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    (hopt : E.IsNegishiOptimal α x)
    (hL : ∀ i : I, HasFDerivWithinAt (E.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ), E.IsNegishiKKT α x L π lam := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨π, lam, hπ, hlam, hsup_cs, hnn_cs, hstat⟩ :=
    FisherMarket.exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt
      hopt.1.1 hopt.1.2 (fun i => (hL i).const_mul (α i))
      (S := fun _ => Set.univ) (fun _ => Filter.Eventually.of_forall fun _ => trivial)
      (fun y h1 h2 _ => hopt.2 y ⟨h1, h2⟩)
  exact ⟨π, lam, hopt.1, hL, hπ, hlam, fun g => E.excessDemand_eq x g ▸ hsup_cs g, hnn_cs,
    fun i g => by simpa only [smul_apply, smul_eq_mul] using hstat i g⟩

/-- Feasible allocations of `E` giving every trader strictly positive utility, forming the effective
domain of this library's local logarithmic Negishi objective `E.weightedLogWelfare` on
`ExchangeMarket` so `Real.log 0 = 0` never enters the optimization. -/
@[expose] def IsLogNegishiFeasible (x : I → G → ℝ) : Prop :=
  E.IsFeasibleAllocation x ∧ ∀ i : I, 0 < E.utility i (x i)

/-- **Logarithmic Negishi weighted social welfare** `∑ i, α i * Real.log (E.utility i (x i))`
(local formalization for `ExchangeMarket`, motivated by [CodenottiVaradarajan2007], pp. 139–140),
defined directly from the nonnegative utilities `E.utility` and optimized over
`E.IsLogNegishiFeasible`. -/
noncomputable def weightedLogWelfare (α : I → ℝ) (x : I → G → ℝ) : ℝ :=
  ∑ i : I, α i * Real.log (E.utility i (x i))

theorem weightedLogWelfare_eq_sum (α : I → ℝ) (x : I → G → ℝ) :
    E.weightedLogWelfare α x = ∑ i : I, α i * Real.log (E.utility i (x i)) := by rfl

/-- Allocation `x` is **positive-utility log-Negishi optimal** for weights `α` if it gives every
trader strictly positive utility (`E.IsLogNegishiFeasible x`) and maximizes
`E.weightedLogWelfare α` over all positive-utility feasible allocations. -/
@[expose] def IsLogNegishiOptimal (α : I → ℝ) (x : I → G → ℝ) : Prop :=
  E.IsLogNegishiFeasible x ∧
    ∀ y : I → G → ℝ, E.IsLogNegishiFeasible y →
      E.weightedLogWelfare α y ≤ E.weightedLogWelfare α x

/-- **Karush–Kuhn–Tucker optimality conditions for the positive-utility logarithmic Negishi
program** (local formalization for `ExchangeMarket`, motivated by [CodenottiVaradarajan2007],
pp. 139–140): primal allocation `x` gives every trader strictly positive utility, each
`Real.log ∘ E.utility i` has Fréchet derivative `L i` within `ℝ_+^G` at `x i`, and dual multipliers
`(π, lam) ≥ 0` satisfy supply/nonnegativity complementary slackness and stationarity
`α i * L i (Pi.single g 1) = π g - lam i g`. -/
structure IsLogNegishiKKT [DecidableEq G] (α : I → ℝ) (x : I → G → ℝ)
    (L : I → (G → ℝ) →L[ℝ] ℝ) (π : G → ℝ) (lam : I → G → ℝ) : Prop where
  /-- Primal allocation is feasible and gives every trader strictly positive utility. -/
  pos_alloc : E.IsLogNegishiFeasible x
  /-- Each trader's log-utility is differentiable within `ℝ_+^G` at `x i` with derivative `L i`. -/
  hasFDeriv : ∀ i : I,
    HasFDerivWithinAt (fun b => Real.log (E.utility i b)) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  /-- Prices are nonnegative (`π_g ≥ 0`). -/
  price_nonneg : ∀ g : G, 0 ≤ π g
  /-- Nonnegativity multipliers are nonnegative (`λ_{ig} ≥ 0`). -/
  lam_nonneg : ∀ (i : I) (g : G), 0 ≤ lam i g
  /-- Supply complementary slackness `π_g * E.excessDemand x g = 0`. -/
  supply_slackness : ∀ g : G, π g * E.excessDemand x g = 0
  /-- Nonnegativity complementary slackness `λ_{ig} * x_{ig} = 0`. -/
  nonneg_slackness : ∀ (i : I) (g : G), lam i g * x i g = 0
  /-- Stationarity `α_i * ∂(log ∘ u_i)/∂x_{ig}(x_i) = π_g - λ_{ig}`. -/
  stationarity : ∀ (i : I) (g : G), α i * L i (Pi.single g 1) = π g - lam i g

/-- **Positive-utility log-Negishi KKT spending identity** (local formalization for
`ExchangeMarket`, motivated by [CodenottiVaradarajan2007], pp. 139–140): when trader `i`'s utility
`E.utility i` is positively homogeneous of degree `1`, the positive-utility log-Negishi KKT
conditions force `expenditure π (x i) = α i` (combining with budget balance
`expenditure π (x i) = E.income π i` yields the income equality `α i = E.income π i`). -/
theorem IsLogNegishiKKT.expenditure_eq_weight [Fintype G] [DecidableEq G] {E : ExchangeMarket I G}
    {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : E.IsLogNegishiKKT α x L π lam) {i : I}
    (hhom : IsHomogeneousDegOne (E.utility i)) :
    expenditure π (x i) = α i := by
  rw [expenditure_eq_mul_of_kkt (hkkt.stationarity i) (hkkt.nonneg_slackness i),
    hhom.isLogHomogeneousOn_log.fderivWithin_self_eq ⟨hkkt.pos_alloc.1.1 i, hkkt.pos_alloc.2 i⟩
      (hkkt.pos_alloc.1.1 i) (hkkt.hasFDeriv i),
    mul_one]

/-- **Positive-utility log-Negishi KKT sufficiency for competitive equilibrium** (local
formalization for `ExchangeMarket`, motivated by [CodenottiVaradarajan2007], pp. 139–140): if
`(x, L, π, lam)` satisfies the positive-utility log-Negishi KKT conditions for `α > 0`, each
`Real.log ∘ E.utility i` is concave on `{b ≥ 0 | 0 < E.utility i b}`, and budget balance
`expenditure π (x i) = E.income π i` holds for every trader, then `(x, π)` is a competitive
equilibrium of `E` for the original utilities `E.utility` (handling nonpositive-utility bundles
directly via `E.utility i b ≤ 0 < E.utility i (x i)` without evaluating `Real.log` at nonpositive
values). -/
theorem IsLogNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income
    [Fintype G] [DecidableEq G] {E : ExchangeMarket I G} {α : I → ℝ} {x : I → G → ℝ}
    {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : E.IsLogNegishiKKT α x L π lam)
    (hα : ∀ i, 0 < α i)
    (hlog_conc : ∀ i, ConcaveOn ℝ {b : G → ℝ | (∀ g, 0 ≤ b g) ∧ 0 < E.utility i b}
      (fun b => Real.log (E.utility i b)))
    (hbal : ∀ i, expenditure π (x i) = E.income π i) :
    E.IsCompetitiveEquilibrium x π := by
  refine ⟨hkkt.price_nonneg, fun i => E.mem_demandSet.2 <| Market.mem_demandSet.2
    ⟨⟨hkkt.pos_alloc.1.1 i, (hbal i).le⟩, fun b hb => ?_⟩,
    fun g => E.excessDemand_eq x g ▸ sub_nonpos.2 (hkkt.pos_alloc.1.2 g), hkkt.supply_slackness⟩
  rcases le_or_gt (E.utility i b) 0 with hb_le | hb_pos
  · exact hb_le.trans (hkkt.pos_alloc.2 i).le
  · exact (Real.log_le_log_iff hb_pos (hkkt.pos_alloc.2 i)).1 <|
      le_of_concaveOn_kkt (hlog_conc i) ⟨hkkt.pos_alloc.1.1 i, hkkt.pos_alloc.2 i⟩
        ⟨hb.1, hb_pos⟩
        ((hkkt.hasFDeriv i).mono (s := {b : G → ℝ | (∀ g, 0 ≤ b g) ∧ 0 < E.utility i b})
          fun _ hz => hz.1)
        (hα i) (hkkt.lam_nonneg i) hb.1 (hkkt.stationarity i) (hkkt.nonneg_slackness i)
        ((hbal i).symm ▸ hb.2)

/-- **Farkas KKT extraction for the positive-utility logarithmic Negishi program** (local
formalization for `ExchangeMarket`, motivated by [CodenottiVaradarajan2007], pp. 139–140): every
maximizer `x` of `E.weightedLogWelfare α` over positive-utility feasible allocations at which each
`E.utility i` is continuous within `ℝ_+^G` and `Real.log ∘ E.utility i` has Fréchet derivative
`L i` within `ℝ_+^G` admits nonnegative KKT multipliers `(π, lam)`. -/
theorem exists_isLogNegishiKKT_of_isLogNegishiOptimal [Finite G] [DecidableEq G]
    {E : ExchangeMarket I G} {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    (hopt : E.IsLogNegishiOptimal α x)
    (hcont : ∀ i : I, ContinuousWithinAt (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i))
    (hL : ∀ i : I, HasFDerivWithinAt (fun b => Real.log (E.utility i b)) (L i)
      {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ), E.IsLogNegishiKKT α x L π lam := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨π, lam, hπ, hlam, hsup_cs, hnn_cs, hstat⟩ :=
    FisherMarket.exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt
      hopt.1.1.1 hopt.1.1.2 (fun i => (hL i).const_mul (α i))
      (S := fun i => {b : G → ℝ | 0 < E.utility i b})
      (fun i => (hcont i).eventually (Ioi_mem_nhds (hopt.1.2 i)))
      (fun y h1 h2 h3 => hopt.2 y ⟨⟨h1, h2⟩, h3⟩)
  exact ⟨π, lam, hopt.1, hL, hπ, hlam, fun g => E.excessDemand_eq x g ▸ hsup_cs g, hnn_cs,
    fun i g => by simpa only [smul_apply, smul_eq_mul] using hstat i g⟩

end NegishiKKT

end ExchangeMarket

/-! ### Eisenberg's representative-consumer aggregation (`§6.7`, p. 155) -/

namespace FisherMarket

section EisenbergAggregation

variable {I G : Type*} [Fintype I] (M : FisherMarket I G)

/-- **Eisenberg's social utility function** (Eisenberg 1961; [CodenottiVaradarajan2007],
Section 6.7, p. 155): for a Fisher market with normalized budgets `∑ i, M.budget i = 1`,
`M.socialUtility s = max {∏ i, (M.utility i (x i)) ^ (M.budget i) | x ≥ 0, ∑ i, x i ≤ s}`. -/
noncomputable def socialUtility (s : G → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : I → G → ℝ, (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i : I, x i g ≤ s g) ∧
    r = ∏ i : I, (M.utility i (x i)) ^ (M.budget i)}

/-- Attainment of `M.socialUtility s` on `ℝ_+^G` under continuity and positive budgets. -/
theorem exists_socialUtility_eq [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {s : G → ℝ} (hs : ∀ g, 0 ≤ s g) :
    ∃ x : I → G → ℝ, (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i : I, x i g ≤ s g) ∧
      M.socialUtility s = ∏ i : I, (M.utility i (x i)) ^ (M.budget i) ∧
      ∀ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) → (∀ g, ∑ i : I, y i g ≤ s g) →
        ∏ i : I, (M.utility i (y i)) ^ (M.budget i) ≤
          ∏ i : I, (M.utility i (x i)) ^ (M.budget i) := by
  have : Fintype G := Fintype.ofFinite G
  let S : Set (I → G → ℝ) := {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i : I, x i g ≤ s g}
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      ((isClosed_Ici (a := (0 : I → G → ℝ))).inter <| isClosed_le (g := fun _ => s)
        (continuous_pi fun g => continuous_finsetSum univ fun i _ =>
          (continuous_apply g).comp (continuous_apply i)) continuous_const)
      fun _ hx i _ g _ =>
        ⟨hx.1 i g, (single_le_sum (fun k _ => hx.1 k g) (mem_univ i)).trans (hx.2 g)⟩
  obtain ⟨x, hxS, hxmax⟩ := hS_comp.exists_isMaxOn ⟨0, fun _ _ => le_rfl, fun g => by simp [hs g]⟩
    (continuousOn_finsetProd univ fun i _ => ContinuousOn.rpow_const
      ((hcont i).comp ((continuous_apply i).continuousOn (s := S)) fun _ hx => hx.1 i)
      fun _ _ => Or.inr (hbudget i).le)
  exact ⟨x, hxS.1, hxS.2, IsGreatest.csSup_eq ⟨⟨x, hxS.1, hxS.2, rfl⟩,
    fun _ ⟨_, hy1, hy2, hy⟩ => hy ▸ hxmax ⟨hy1, hy2⟩⟩, fun _ hy1 hy2 => hxmax ⟨hy1, hy2⟩⟩

theorem prod_rpow_le_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {s : G → ℝ} (hs : ∀ g, 0 ≤ s g) {x : I → G → ℝ}
    (hx_nn : ∀ i g, 0 ≤ x i g) (hx_sum : ∀ g, ∑ i : I, x i g ≤ s g) :
    ∏ i : I, (M.utility i (x i)) ^ (M.budget i) ≤ M.socialUtility s := by
  obtain ⟨xStar, -, -, hEq, hmax⟩ := exists_socialUtility_eq hbudget hcont hs
  exact hEq ▸ hmax x hx_nn hx_sum

/-- **Homogeneity of Eisenberg's social utility** ([CodenottiVaradarajan2007], Section 6.7,
p. 155): when `∑ i, M.budget i = 1` and each `M.utility i` is nonnegative and homogeneous of
degree `1`, `M.socialUtility` is positively homogeneous of degree `1` on `ℝ_+^G`. -/
theorem isHomogeneousDegOne_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g}) :
    IsHomogeneousDegOne M.socialUtility := by
  -- scaling a maximizer at `t` by `k` is feasible at `k • t`, so `k * SU t ≤ SU (k • t)`
  have key : ∀ t : G → ℝ, (∀ g, 0 ≤ t g) → ∀ k : ℝ, 0 < k →
      k * M.socialUtility t ≤ M.socialUtility (k • t) := fun t ht k hk => by
    obtain ⟨x, hx1, hx2, hxEq, _⟩ := exists_socialUtility_eq hbudget hcont ht
    have h := prod_rpow_le_socialUtility hbudget hcont (fun g => mul_nonneg hk.le (ht g))
      (x := fun i => k • x i) (fun i g => mul_nonneg hk.le (hx1 i g)) fun g => by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (hx2 g) hk.le
    simp_rw [fun i => hhom i (hx1 i) hk] at h
    rwa [Real.prod_mul_rpow_of_sum_eq_one_of_pos hsum_e hk fun i _ => hu_nn i (x i) (hx1 i),
      ← hxEq] at h
  intro s hs c hc
  refine le_antisymm ?_ (key s hs c hc)
  have h := key (c • s) (fun g => mul_nonneg hc.le (hs g)) c⁻¹ (inv_pos.2 hc)
  rw [inv_smul_smul₀ hc.ne'] at h
  exact (inv_mul_le_iff₀ hc).1 h

/-- **Concavity of Eisenberg's social utility** ([CodenottiVaradarajan2007], Section 6.7, p. 155):
when `∑ i, M.budget i = 1`, `M.budget > 0`, and each `M.utility i` is nonnegative, concave, and
continuous on `ℝ_+^G`, `M.socialUtility` is concave on `ℝ_+^G`. -/
theorem concaveOn_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g}) :
    ConcaveOn ℝ {s : G → ℝ | ∀ g, 0 ≤ s g} M.socialUtility := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ a b ha hb _ g =>
      add_nonneg (mul_nonneg ha (hs₁ g)) (mul_nonneg hb (hs₂ g)),
    fun s₁ hs₁ s₂ hs₂ a b ha hb hab => ?_⟩
  obtain ⟨x₁, hx₁1, hx₁2, hx₁Eq, _⟩ := exists_socialUtility_eq hbudget hcont hs₁
  obtain ⟨x₂, hx₂1, hx₂2, hx₂Eq, _⟩ := exists_socialUtility_eq hbudget hcont hs₂
  let x : I → G → ℝ := fun i => a • x₁ i + b • x₂ i
  let A : I → ℝ := fun i => a * M.utility i (x₁ i)
  let B : I → ℝ := fun i => b * M.utility i (x₂ i)
  have hA_nn (i : I) : 0 ≤ A i := mul_nonneg ha (hu_nn i (x₁ i) (hx₁1 i))
  have hB_nn (i : I) : 0 ≤ B i := mul_nonneg hb (hu_nn i (x₂ i) (hx₂1 i))
  have hAB_le : (∏ i : I, A i ^ M.budget i) + (∏ i : I, B i ^ M.budget i) ≤
      ∏ i : I, (A i + B i) ^ M.budget i := by
    by_cases hzero : ∃ i : I, A i + B i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      rw [prod_eq_zero (mem_univ i₀)
          ((show A i₀ = 0 by linarith [hA_nn i₀, hB_nn i₀]) ▸ Real.zero_rpow (hbudget i₀).ne'),
        prod_eq_zero (mem_univ i₀)
          ((show B i₀ = 0 by linarith [hA_nn i₀, hB_nn i₀]) ▸ Real.zero_rpow (hbudget i₀).ne'),
        add_zero]
      exact prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hA_nn i) (hB_nn i)) _
    · push Not at hzero
      have hC_pos (i : I) : 0 < A i + B i := (add_nonneg (hA_nn i) (hB_nn i)).lt_of_ne' (hzero i)
      have hgm (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
          (∏ i : I, f i ^ M.budget i) / ∏ i : I, (A i + B i) ^ M.budget i ≤
            ∑ i : I, M.budget i * (f i / (A i + B i)) := by
        rw [← Real.prod_div_rpow (fun i _ => hf i) fun i _ => (hC_pos i).le]
        exact Real.geom_mean_le_arith_mean_weighted univ M.budget _ (fun i _ => (hbudget i).le)
          hsum_e fun i _ => div_nonneg (hf i) (hC_pos i).le
      rw [← div_le_one (prod_pos fun i _ => Real.rpow_pos_of_pos (hC_pos i) _), add_div]
      linarith [hgm A hA_nn, hgm B hB_nn,
        show (∑ i, M.budget i * (A i / (A i + B i))) + ∑ i, M.budget i * (B i / (A i + B i)) = 1
          by rw [← sum_add_distrib, sum_congr rfl fun i _ => by
            rw [← mul_add, ← add_div, div_self (hC_pos i).ne', mul_one], hsum_e]]
  have hconc_prod : ∏ i, (A i + B i) ^ M.budget i ≤ ∏ i, M.utility i (x i) ^ M.budget i :=
    Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (add_nonneg (hA_nn i) (hB_nn i)) _) fun i _ =>
      Real.rpow_le_rpow (add_nonneg (hA_nn i) (hB_nn i))
        (by simpa only [smul_eq_mul] using (hconc i).2 (hx₁1 i) (hx₂1 i) ha hb hab) (hbudget i).le
  simp only [smul_eq_mul]
  rw [hx₁Eq, hx₂Eq,
    ← Real.prod_mul_rpow_of_sum_eq_one (fun i _ => (hbudget i).le) hsum_e ha
      (fun i _ => hu_nn i (x₁ i) (hx₁1 i)),
    ← Real.prod_mul_rpow_of_sum_eq_one (fun i _ => (hbudget i).le) hsum_e hb
      (fun i _ => hu_nn i (x₂ i) (hx₂1 i))]
  exact (hAB_le.trans hconc_prod).trans (prod_rpow_le_socialUtility hbudget hcont
    (fun g => add_nonneg (mul_nonneg ha (hs₁ g)) (mul_nonneg hb (hs₂ g)))
    (fun i g => add_nonneg (mul_nonneg ha (hx₁1 i g)) (mul_nonneg hb (hx₂1 i g)))
    fun g => by
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      nlinarith [hx₁2 g, hx₂2 g])

/-- **Eisenberg's Representative-Consumer Aggregation Theorem** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.7, p. 155): in a Fisher market with positive buyer budgets
summing to `1` and continuous, nonnegative, positively homogeneous-of-degree-`1` utilities where
each buyer has some positive-utility bundle, at any strictly positive price vector `p > 0` a bundle
`s` belongs to the representative consumer's demand set `Market.demandSet M.socialUtility p 1` if
and only if `s` is the aggregate bundle `∑ i, x i` of an individual demand profile
`∀ i, x i ∈ M.demandSet p i`. -/
theorem mem_demandSet_socialUtility_iff [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hpos : ∀ i, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (s : G → ℝ) :
    s ∈ Market.demandSet M.socialUtility p 1 ↔
      ∃ x : I → G → ℝ, (∀ i, x i ∈ M.demandSet p i) ∧ ∀ g, ∑ i : I, x i g = s g := by
  have hu0 (i : I) : M.utility i 0 = 0 := by
    linarith [show M.utility i 0 = 2 * M.utility i 0 by
      simpa only [smul_zero] using hhom i (b := 0) (fun _ => le_rfl) two_pos]
  have hfeas_pos (i : I) : ∃ b : G → ℝ, IsBudgetFeasible p (M.budget i) b ∧ 0 < M.utility i b := by
    obtain ⟨b, hb_nn, hub⟩ := hpos i
    have hexp_nn : 0 ≤ expenditure p b := expenditure_nonneg (fun g => (hp g).le) hb_nn
    have hc : 0 < M.budget i / (1 + expenditure p b) := div_pos (hbudget i) (by linarith)
    refine ⟨_ • b, ⟨fun g => mul_nonneg hc.le (hb_nn g), ?_⟩, hhom i hb_nn hc ▸ mul_pos hc hub⟩
    rw [expenditure_smul_right, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hbudget i]
  constructor
  · intro hs
    rw [Market.mem_demandSet] at hs
    obtain ⟨x, hx_nn, hx_sum, hx_eq, _⟩ := exists_socialUtility_eq hbudget hcont hs.1.1
    have hopt {y : I → G → ℝ} (hy : ∀ i g, 0 ≤ y i g) (hy1 : ∑ i : I, expenditure p (y i) ≤ 1) :
        ∏ i : I, M.utility i (y i) ^ M.budget i ≤ ∏ i : I, M.utility i (x i) ^ M.budget i :=
      have hfeas : IsBudgetFeasible p 1 fun g => ∑ i : I, y i g :=
        ⟨fun g => sum_nonneg fun i _ => hy i g, (expenditure_sum p univ y).trans_le hy1⟩
      hx_eq ▸ (prod_rpow_le_socialUtility hbudget hcont hfeas.1 hy fun _ => le_rfl).trans
        (hs.2 _ hfeas)
    have hV_pos : 0 < ∏ i : I, M.utility i (x i) ^ M.budget i := by
      choose b0 hb0_feas hb0_pos using hfeas_pos
      exact (prod_pos fun i _ => Real.rpow_pos_of_pos (hb0_pos i) _).trans_le
        (hopt (fun i => (hb0_feas i).1) ((sum_le_sum fun i _ => (hb0_feas i).2).trans hsum_e.le))
    have hux_pos (i : I) : 0 < M.utility i (x i) := (hu_nn i (x i) (hx_nn i)).lt_of_ne fun h0 =>
      hV_pos.ne' (prod_eq_zero (mem_univ i) (h0 ▸ Real.zero_rpow (hbudget i).ne'))
    have hm_pos (i : I) : 0 < expenditure p (x i) :=
      (expenditure_nonneg (fun g => (hp g).le) (hx_nn i)).lt_of_ne fun h0 => (hux_pos i).ne' <| by
        rw [IsBudgetFeasible.eq_zero_of_zero hp ⟨hx_nn i, h0.symm.le⟩, hu0 i]
    let r : I → ℝ := fun i => expenditure p (x i) / M.budget i
    have hr_pos (i : I) : 0 < r i := div_pos (hm_pos i) (hbudget i)
    have hAM_le : ∑ i : I, M.budget i * r i ≤ 1 :=
      (sum_congr rfl fun i _ => mul_div_cancel₀ _ (hbudget i).ne').trans_le
        ((sum_expenditure_le (fun g => (hp g).le) hx_sum).trans hs.1.2)
    have hGM : 1 ≤ ∏ i : I, r i ^ M.budget i := by
      have h := hopt (y := fun i => (r i)⁻¹ • x i)
        (fun i g => mul_nonneg (inv_pos.2 (hr_pos i)).le (hx_nn i g))
        ((sum_congr rfl fun i _ => by
          rw [expenditure_smul_right, inv_div, div_mul_cancel₀ _ (hm_pos i).ne']).trans_le
            hsum_e.le)
      simp_rw [fun i => hhom i (hx_nn i) (inv_pos.2 (hr_pos i)),
        fun i => Real.mul_rpow (inv_pos.2 (hr_pos i)).le (hux_pos i).le,
        fun i => Real.inv_rpow (hr_pos i).le, prod_mul_distrib, prod_inv_distrib] at h
      exact (inv_le_one₀ (prod_pos fun i _ => Real.rpow_pos_of_pos (hr_pos i) _)).1
        (le_of_mul_le_mul_right (by rwa [one_mul]) hV_pos)
    have hgm := Real.geom_mean_le_arith_mean_weighted univ M.budget r
      (fun i _ => (hbudget i).le) hsum_e fun i _ => (hr_pos i).le
    have hexp_eq (i : I) : expenditure p (x i) = M.budget i :=
      (div_eq_one_iff_eq (hbudget i).ne').1 <| (show ∑ i : I, M.budget i * r i = 1 by linarith) ▸
        (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ M.budget r
          (fun i _ => hbudget i) hsum_e fun i _ => (hr_pos i).le).1 (by linarith) i (mem_univ i)
    have hsum_x_eq_s (g : G) : ∑ i : I, x i g = s g := mul_left_cancel₀ (hp g).ne' <|
      (sum_eq_sum_iff_of_le fun k _ => mul_le_mul_of_nonneg_left (hx_sum k) (hp k).le).1 (by
        have hle := sum_expenditure_le (fun g => (hp g).le) hx_sum
        simp only [← expenditure_eq_sum, expenditure_sum, hexp_eq, hsum_e] at hle ⊢
        linarith [hs.1.2]) g (mem_univ g)
    refine ⟨x, fun i => M.mem_demandSet.2 <| Market.mem_demandSet.2
      ⟨⟨hx_nn i, (hexp_eq i).le⟩, fun b hb => by
        classical
        have h := hopt (y := Function.update x i b)
          ((Function.forall_update_iff x fun _ v => ∀ g, 0 ≤ v g).2 ⟨hb.1, fun k _ => hx_nn k⟩)
          (by
            simp only [sum_apply_update_of_mem (mem_univ i) (fun _ v => expenditure p v)]
            linarith [hb.2, hexp_eq i,
              add_sum_erase univ (fun k => expenditure p (x k)) (mem_univ i),
              show ∑ k : I, expenditure p (x k) = 1 by simp only [hexp_eq, hsum_e]])
        rw [prod_apply_update_of_mem (mem_univ i) (fun k v => M.utility k v ^ M.budget k),
          ← mul_prod_erase univ (fun k => M.utility k (x k) ^ M.budget k) (mem_univ i)] at h
        exact (Real.rpow_le_rpow_iff (hu_nn i b hb.1) (hux_pos i).le (hbudget i)).1
          (le_of_mul_le_mul_right h (prod_pos fun k _ => Real.rpow_pos_of_pos (hux_pos k) _))⟩,
      hsum_x_eq_s⟩
  · rintro ⟨x, hdem, hsum_x⟩
    simp only [FisherMarket.mem_demandSet, Market.mem_demandSet] at hdem
    have hs_nn : ∀ g, 0 ≤ s g := fun g => hsum_x g ▸ sum_nonneg fun i _ => (hdem i).1.1 g
    have hux_pos (i : I) : 0 < M.utility i (x i) :=
      (hfeas_pos i).elim fun b ⟨hb, hub⟩ => hub.trans_le ((hdem i).2 b hb)
    refine Market.mem_demandSet.2 ⟨⟨hs_nn, (funext hsum_x ▸ expenditure_sum p univ x).trans_le
      ((sum_le_sum fun i _ => (hdem i).1.2).trans hsum_e.le)⟩, fun s' hs' => ?_⟩
    obtain ⟨y, hy_nn, hy_sum, hy_eq, _⟩ := exists_socialUtility_eq hbudget hcont hs'.1
    have hratio (i : I) :
        M.budget i * (M.utility i (y i) / M.utility i (x i)) ≤ expenditure p (y i) := by
      rw [mul_div_assoc', div_le_iff₀ (hux_pos i)]
      rcases (expenditure_nonneg (fun g => (hp g).le) (hy_nn i)).eq_or_lt with h0 | hpy_pos
      · exact (IsBudgetFeasible.eq_zero_of_zero hp ⟨hy_nn i, h0.symm.le⟩).symm ▸ by simp [hu0 i]
      · have hc : 0 < M.budget i / expenditure p (y i) := div_pos (hbudget i) hpy_pos
        have hle := (hdem i).2 ((M.budget i / expenditure p (y i)) • y i)
          ⟨fun g => mul_nonneg hc.le (hy_nn i g),
            by rw [expenditure_smul_right, div_mul_cancel₀ _ hpy_pos.ne']⟩
        rwa [hhom i (hy_nn i) hc, div_mul_eq_mul_div, div_le_iff₀ hpy_pos,
          mul_comm (M.utility i (x i))] at hle
    have hgm := Real.geom_mean_le_arith_mean_weighted univ M.budget
      (fun i => M.utility i (y i) / M.utility i (x i)) (fun i _ => (hbudget i).le) hsum_e
      (fun i _ => div_nonneg (hu_nn i (y i) (hy_nn i)) (hux_pos i).le)
    rw [Real.prod_div_rpow (fun i _ => hu_nn i (y i) (hy_nn i)) fun i _ => (hux_pos i).le] at hgm
    exact hy_eq.trans_le <| ((div_le_one (prod_pos fun i _ => Real.rpow_pos_of_pos (hux_pos i) _)).1
      (hgm.trans ((sum_le_sum fun i _ => hratio i).trans
        ((sum_expenditure_le (fun g => (hp g).le) hy_sum).trans hs'.2)))).trans
      (prod_rpow_le_socialUtility hbudget hcont hs_nn (fun i => (hdem i).1.1)
        fun g => (hsum_x g).le)

end EisenbergAggregation

end FisherMarket

end Cslib.GameTheory.Market
