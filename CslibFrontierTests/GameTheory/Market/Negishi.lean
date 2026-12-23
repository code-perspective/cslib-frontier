/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.Negishi
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Analysis.Convex.Logconcave
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Negishi's theorem, log-homogeneous KKT weights, and Eisenberg aggregation: checked witnesses

This test module imports only the public surface of `CslibFrontier.GameTheory.Market.Negishi`
(no `import all`) and exercises every headline theorem on concrete economies:

1. **Theorem 6.3 (Negishi's Theorem, general concave form):** instantiates
   `ExchangeMarket.exists_negishi_equilibrium` and
   `ConcaveOn.isLocallyNonsatiated_of_nonsatiable` on an asymmetric 2-trader, 2-good linear
   exchange economy with strictly positive endowments.
2. **Theorem 6.3 (Negishi's Theorem, strictly concave universal form):** instantiates
   `ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn` on a
   strictly concave shifted-logarithmic exchange economy (`u_i(b) = a_{i0} log(b_0 + 1) +
   a_{i1} log(b_1 + 1)`), certifying that every Negishi maximizer at the equilibrium weights is a
   competitive equilibrium allocation.
3. **Finite concave Negishi KKT and positive-utility log-Negishi KKT (`§6.1.5`–`§6.1.6`):**
   * invokes `ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal` and
     `ExchangeMarket.IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income` on the finite
     concave economy `asymLinearExchange` (`α = ![3/5, 2/5]`, `x = ![![3, 0], ![0, 3]]`);
   * keeps the nonnegative degree-`1` homogeneous utility `cobbDouglasUtility ![1/2, 1/2]` directly
     in `ExchangeMarket.utility` on `cobbDouglasExchange s` (for arbitrary `s > 0`, instantiated at
     the half-scaled economy `s = 1/2` where `u₀(x'₀) = 1/2 < 1`), exercising
     `ExchangeMarket.IsLogNegishiOptimal`,
     `ExchangeMarket.exists_isLogNegishiKKT_of_isLogNegishiOptimal`,
     `ExchangeMarket.IsLogNegishiKKT.expenditure_eq_weight` (via
     `IsHomogeneousDegOne.isLogHomogeneousOn_log` and `IsLogHomogeneousOn.fderivWithin_self_eq`),
     `Cslib.ForMathlib.Analysis.ConcaveOn.log_comp_pos`, and
     `ExchangeMarket.IsLogNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income` without
     `Real.log_zero`, together with negative witnesses excluding `![0, 0]` from positive-utility
     allocations and equilibrium demand.
4. **Eisenberg representative-consumer aggregation (`§6.7`, p. 155):**
   verifies `FisherMarket.isHomogeneousDegOne_socialUtility`,
   `FisherMarket.concaveOn_socialUtility`, and `FisherMarket.mem_demandSet_socialUtility_iff` on an
   asymmetric 2-buyer linear Fisher market, showing both positive membership
   `![1/3, 2/3] ∈ Market.demandSet M.socialUtility ![1, 1] 1` and a negative boundary separation
   `![1, 0] ∉ Market.demandSet M.socialUtility ![1, 1] 1`.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.Negishi

open Cslib.GameTheory.Market
open Finset
open scoped Topology

/-! ### 1. General concave Negishi's Theorem (`Theorem 6.3`) -/

/-- Asymmetric 2-trader, 2-good linear exchange economy with strictly positive endowments. -/
def asymLinearExchange : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![2, 1], ![1, 2]]
  utility := ![linearUtility ![2, 1], linearUtility ![1, 3]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem asymLinearExchange_negishi_equilibrium :
    ∃ (α : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : Fin 2, α i = 1) ∧
      asymLinearExchange.IsNegishiOptimal α x ∧
      asymLinearExchange.IsCompetitiveEquilibrium x π := by
  refine asymLinearExchange.exists_negishi_equilibrium ?_ ?_ ?_ ?_
  · intro i g; fin_cases i <;> fin_cases g <;> norm_num [asymLinearExchange]
  · intro i; fin_cases i <;> exact concaveOn_linearUtility _
  · intro i; fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  · intro i
    have hconc : ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (asymLinearExchange.utility i) := by
      fin_cases i <;> exact concaveOn_linearUtility _
    refine hconc.isLocallyNonsatiated_of_nonsatiable fun b hb => ?_
    refine ⟨fun g => b g + 1, fun g => by linarith [hb g], ?_⟩
    fin_cases i <;>
      simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two] <;> linarith

/-! ### 2. Strictly concave Negishi's Theorem (universal optimality form) -/

/-- Strictly concave shifted-logarithmic utility `a 0 * log(b 0 + 1) + a 1 * log(b 1 + 1)`. -/
noncomputable def shiftedLogUtil (a b : Fin 2 → ℝ) : ℝ :=
  a 0 * Real.log (b 0 + 1) + a 1 * Real.log (b 1 + 1)

private theorem strictConcaveOn_shiftedLogUtil {a : Fin 2 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) :
    StrictConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (shiftedLogUtil a) := by
  refine ⟨fun x hx y hy c d hc hd _ g =>
      add_nonneg (mul_nonneg hc (hx g)) (mul_nonneg hd (hy g)),
    fun x hx y hy hne c d hc hd hcd => ?_⟩
  have hcoord : ∀ g : Fin 2, c * Real.log (x g + 1) + d * Real.log (y g + 1) ≤
      Real.log ((c • x + d • y) g + 1) := fun g => by
    have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (show (0 : ℝ) < x g + 1 by linarith [hx g])
      (show (0 : ℝ) < y g + 1 by linarith [hy g]) hc.le hd.le hcd
    have heq : c • (x g + 1) + d • (y g + 1) = (c • x + d • y) g + 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hcd
    rw [heq] at h1
    simpa only [smul_eq_mul] using h1
  have hstrict : ∀ g : Fin 2, x g ≠ y g →
      c * Real.log (x g + 1) + d * Real.log (y g + 1) < Real.log ((c • x + d • y) g + 1) := by
    intro g hgx
    have h1 := strictConcaveOn_log_Ioi.2 (show (0 : ℝ) < x g + 1 by linarith [hx g])
      (show (0 : ℝ) < y g + 1 by linarith [hy g]) (fun h => hgx (by linarith)) hc hd hcd
    have heq : c • (x g + 1) + d • (y g + 1) = (c • x + d • y) g + 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hcd
    rw [heq] at h1
    simpa only [smul_eq_mul] using h1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  simp only [shiftedLogUtil, smul_eq_mul]
  fin_cases g₀
  · linarith [mul_lt_mul_of_pos_left (hstrict 0 hg₀) ha0,
      mul_le_mul_of_nonneg_left (hcoord 1) ha1.le]
  · linarith [mul_le_mul_of_nonneg_left (hcoord 0) ha0.le,
      mul_lt_mul_of_pos_left (hstrict 1 hg₀) ha1]

private theorem continuousOn_shiftedLogUtil (a : Fin 2 → ℝ) :
    ContinuousOn (shiftedLogUtil a) {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := by
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.mul
      (((continuous_apply (0 : Fin 2)).add continuous_const).continuousOn.log
        fun b hb => by linarith [hb 0])
  · exact continuousOn_const.mul
      (((continuous_apply (1 : Fin 2)).add continuous_const).continuousOn.log
        fun b hb => by linarith [hb 1])

/-- Strictly concave exchange economy with shifted-logarithmic utilities. -/
noncomputable def strictlyConcaveExchange : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 2], ![2, 1]]
  utility := ![shiftedLogUtil ![2, 1], shiftedLogUtil ![1, 2]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem strictlyConcaveExchange_negishi_universal :
    ∃ (α : Fin 2 → ℝ) (π : Fin 2 → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : Fin 2, α i = 1) ∧
      (∃ x, strictlyConcaveExchange.IsNegishiOptimal α x) ∧
      ∀ x, strictlyConcaveExchange.IsNegishiOptimal α x →
        strictlyConcaveExchange.IsCompetitiveEquilibrium x π := by
  refine strictlyConcaveExchange.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn
    ?_ ?_ ?_ ?_
  · intro i g; fin_cases i <;> fin_cases g <;> norm_num [strictlyConcaveExchange]
  · intro i; fin_cases i <;> exact strictConcaveOn_shiftedLogUtil (by norm_num) (by norm_num)
  · intro i; fin_cases i <;> exact continuousOn_shiftedLogUtil _
  · intro i
    have hsc : StrictConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g}
        (strictlyConcaveExchange.utility i) := by
      fin_cases i <;> exact strictConcaveOn_shiftedLogUtil (by norm_num) (by norm_num)
    refine hsc.concaveOn.isLocallyNonsatiated_of_nonsatiable fun b hb => ?_
    refine ⟨fun g => b g + 1, fun g => by linarith [hb g], ?_⟩
    have hlt0 : Real.log (b 0 + 1) < Real.log (b 0 + 1 + 1) :=
      Real.log_lt_log (by linarith [hb 0]) (by linarith)
    have hlt1 : Real.log (b 1 + 1) < Real.log (b 1 + 1 + 1) :=
      Real.log_lt_log (by linarith [hb 1]) (by linarith)
    fin_cases i <;> simp [strictlyConcaveExchange, shiftedLogUtil] <;> linarith

/-! ### 3. Finite concave Negishi KKT and positive-utility log-Negishi KKT (`§6.1.5`–`§6.1.6`) -/

/-- Finite-concave Negishi KKT pipeline on `asymLinearExchange`: extracts KKT multipliers via
`exists_isNegishiKKT_of_isNegishiOptimal` and certifies equilibrium via
`IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`. -/
theorem asymLinearExchange_kkt_pipeline :
    asymLinearExchange.IsNegishiOptimal ![3 / 5, 2 / 5] ![![3, 0], ![0, 3]] ∧
    ∃ π : Fin 2 → ℝ,
      π = ![6 / 5, 6 / 5] ∧
      asymLinearExchange.IsCompetitiveEquilibrium ![![3, 0], ![0, 3]] π := by
  let α : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let x : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![0, 3]]
  have hopt : asymLinearExchange.IsNegishiOptimal α x := by
    refine ⟨⟨fun i g => by fin_cases i <;> fin_cases g <;> norm_num [x],
        fun g => by fin_cases g <;> simp [asymLinearExchange, ExchangeMarket.totalSupply_eq_sum,
          x, Fin.sum_univ_two] <;> norm_num⟩,
      fun y hy => ?_⟩
    have hsup0 : y 0 0 + y 1 0 ≤ 3 := by
      have h := hy.2 0
      simp [asymLinearExchange, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two] at h
      linarith
    have hsup1 : y 0 1 + y 1 1 ≤ 3 := by
      have h := hy.2 1
      simp [asymLinearExchange, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two] at h
      linarith
    simp only [ExchangeMarket.weightedWelfare_eq_sum, asymLinearExchange, linearUtility_eq_sum,
      Fin.sum_univ_two, α, x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    linarith [hy.1 0 1, hy.1 1 0]
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ![(2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2),
      (1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)]
  have hL : ∀ i : Fin 2, HasFDerivWithinAt (asymLinearExchange.utility i) (L i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (x i) := by
    intro i
    have hp0 : HasFDerivWithinAt (fun b : Fin 2 → ℝ => b 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (x i) :=
      (hasFDerivAt_apply (0 : Fin 2) (x i)).hasFDerivWithinAt
    have hp1 : HasFDerivWithinAt (fun b : Fin 2 → ℝ => b 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (x i) :=
      (hasFDerivAt_apply (1 : Fin 2) (x i)).hasFDerivWithinAt
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact ((hp0.const_mul (2 : ℝ)).add (hp1.const_mul (1 : ℝ))).congr
        (fun b _ => by simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two])
        (by simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two])
    · exact ((hp0.const_mul (1 : ℝ)).add (hp1.const_mul (3 : ℝ))).congr
        (fun b _ => by simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two])
        (by simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two])
  obtain ⟨π, lam, hkkt⟩ := ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal hopt hL
  have hπ0 : π 0 = 6 / 5 := by
    have hlam0 : lam 0 0 = 0 := by
      have h := hkkt.nonneg_slackness 0 0
      simp [x] at h
      linarith
    have hs := hkkt.stationarity 0 0
    simp [α, L] at hs
    linarith
  have hπ1 : π 1 = 6 / 5 := by
    have hlam1 : lam 1 1 = 0 := by
      have h := hkkt.nonneg_slackness 1 1
      simp [x] at h
      linarith
    have hs := hkkt.stationarity 1 1
    simp [α, L] at hs
    linarith
  have hπ_eq : π = ![6 / 5, 6 / 5] := by
    funext g
    fin_cases g
    · simpa using hπ0
    · simpa using hπ1
  refine ⟨hopt, π, hπ_eq, hkkt.isCompetitiveEquilibrium_of_expenditure_eq_income
    (fun i => by fin_cases i <;> norm_num [α])
    (fun i => by fin_cases i <;> exact concaveOn_linearUtility _)
    (fun i => by fin_cases i <;> simp [asymLinearExchange, ExchangeMarket.income_eq,
      expenditure_eq_sum, Fin.sum_univ_two, x, hπ0, hπ1] <;> norm_num)⟩

/-- Symmetric Cobb–Douglas exchange economy with scale `s > 0` and endowments `![s, s]` and
`![3 * s, 3 * s]`, storing the nonnegative degree-`1` homogeneous utility `cobbDouglasUtility`
directly in `ExchangeMarket.utility`. -/
noncomputable def cobbDouglasExchange (s : ℝ) (hs : 0 < s) : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![s, s], ![3 * s, 3 * s]]
  utility _ b := cobbDouglasUtility ![1 / 2, 1 / 2] b
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> dsimp <;> linarith

/-- Direct positive-utility log-Negishi optimality of the endowment allocation on
`cobbDouglasExchange s hs` for weights `![1/4, 3/4]` at any scale `s > 0`. -/
theorem cobbDouglasExchange_isLogNegishiOptimal (s : ℝ) (hs : 0 < s) :
    (cobbDouglasExchange s hs).IsLogNegishiOptimal ![1 / 4, 3 / 4] ![![s, s], ![3 * s, 3 * s]] := by
  have hlog_cd (b : Fin 2 → ℝ) (hb0 : 0 < b 0) (hb1 : 0 < b 1) :
      Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] b) =
        (1 / 2 : ℝ) * Real.log (b 0) + (1 / 2 : ℝ) * Real.log (b 1) := by
    simp only [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    rw [Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (Real.rpow_pos_of_pos hb1 _).ne',
      Real.log_rpow hb0, Real.log_rpow hb1]
  refine ⟨⟨⟨fun i g => by fin_cases i <;> fin_cases g <;> dsimp <;> linarith,
      fun g => by fin_cases g <;> simp [cobbDouglasExchange, ExchangeMarket.totalSupply_eq_sum,
        Fin.sum_univ_two]⟩,
    fun i => by
      fin_cases i
      · simp only [cobbDouglasExchange, cobbDouglasUtility_eq_prod, Fin.prod_univ_two,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hs _)
      · simp only [cobbDouglasExchange, cobbDouglasUtility_eq_prod, Fin.prod_univ_two,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_pos_of_pos (by linarith) _)⟩,
    fun y hy => ?_⟩
  have hy_pos : ∀ i g : Fin 2, 0 < y i g := fun i g =>
    (hy.1.1 i g).lt_of_ne' fun h0 => by
      have hpos := hy.2 i
      simp only [cobbDouglasExchange, cobbDouglasUtility_eq_prod, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hpos
      fin_cases g
      · simp only [Fin.zero_eta, Fin.isValue] at h0
        rw [h0, Real.zero_rpow (by norm_num)] at hpos
        simp at hpos
      · simp only [Fin.mk_one, Fin.isValue] at h0
        rw [h0, Real.zero_rpow (by norm_num)] at hpos
        simp at hpos
  have hcoord (g : Fin 2) :
      (1 / 4 : ℝ) * (Real.log (y 0 g) - Real.log s) +
        (3 / 4 : ℝ) * (Real.log (y 1 g) - Real.log (3 * s)) ≤ 0 := by
    have h0 := Real.log_le_sub_one_of_pos (div_pos (hy_pos 0 g) hs)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hy_pos 1 g) (by linarith : 0 < 3 * s))
    rw [Real.log_div (hy_pos 0 g).ne' hs.ne'] at h0
    rw [Real.log_div (hy_pos 1 g).ne' (by linarith : (3 * s : ℝ) ≠ 0)] at h1
    have hsup : y 0 g + y 1 g ≤ 4 * s := by
      have hg := hy.1.2 g
      fin_cases g
      · simp [cobbDouglasExchange, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two] at hg ⊢
        linarith
      · simp [cobbDouglasExchange, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two] at hg ⊢
        linarith
    have hrew : (1 / 4 : ℝ) * (y 0 g / s - 1) + (3 / 4 : ℝ) * (y 1 g / (3 * s) - 1) =
        (y 0 g + y 1 g - 4 * s) / (4 * s) := by
      field_simp
      ring
    have hsum_le : (1 / 4 : ℝ) * (y 0 g / s - 1) + (3 / 4 : ℝ) * (y 1 g / (3 * s) - 1) ≤ 0 := by
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  simp only [ExchangeMarket.weightedLogWelfare_eq_sum, cobbDouglasExchange, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [hlog_cd (y 0) (hy_pos 0 0) (hy_pos 0 1), hlog_cd (y 1) (hy_pos 1 0) (hy_pos 1 1),
    hlog_cd ![s, s] hs hs, hlog_cd ![3 * s, 3 * s] (by dsimp; linarith) (by dsimp; linarith)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  linarith [hcoord 0, hcoord 1]

/-- End-to-end positive-utility log-Negishi KKT pipeline on `cobbDouglasExchange s hs`:
extracts KKT multipliers via `exists_isLogNegishiKKT_of_isLogNegishiOptimal`, derives
`expenditure π (x i) = α i = income π i` via `IsLogNegishiKKT.expenditure_eq_weight`, and certifies
`IsCompetitiveEquilibrium` for the original Cobb–Douglas utilities via
`IsLogNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income` (for every scale `s > 0`,
including `s = 1 / 2` where `u₀ (x 0) < 1`, without `Real.log_zero`). -/
theorem cobbDouglasExchange_log_kkt_witness (s : ℝ) (hs : 0 < s) :
    let E := cobbDouglasExchange s hs
    let α : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let x : Fin 2 → Fin 2 → ℝ := ![![s, s], ![3 * s, 3 * s]]
    E.IsLogNegishiOptimal α x ∧
    ∃ π : Fin 2 → ℝ,
      π = ![1 / (8 * s), 1 / (8 * s)] ∧
      (∀ i, expenditure π (x i) = α i) ∧
      (∀ i, α i = E.income π i) ∧
      E.IsCompetitiveEquilibrium x π ∧
      (![0, 0] : Fin 2 → ℝ) ∉ E.demandSet π 0 := by
  intro E α x
  have hopt : E.IsLogNegishiOptimal α x := cobbDouglasExchange_isLogNegishiOptimal s hs
  have hsum_half : ∑ g : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) g = 1 := by
    simp [Fin.sum_univ_two]
    norm_num
  have hcd_hom : IsHomogeneousDegOne (cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ)) :=
    fun _ hb _ hc => cobbDouglasUtility_smul hsum_half hb hc
  have hcd_conc : ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g}
      (cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ)) :=
    concaveOn_cobbDouglasUtility (fun g => by fin_cases g <;> norm_num) hsum_half
  have hderiv (b : Fin 2 → ℝ) (hb0 : 0 < b 0) (hb1 : 0 < b 1) :
      HasFDerivAt (fun z : Fin 2 → ℝ => Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] z))
        ((1 / (2 * b 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
         (1 / (2 * b 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) b := by
    have hopen : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))
    have hev : (fun z : Fin 2 → ℝ => Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] z)) =ᶠ[𝓝 b]
        (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * Real.log (z 0) + (1 / 2 : ℝ) * Real.log (z 1)) := by
      filter_upwards [hopen.mem_nhds ⟨hb0, hb1⟩] with z ⟨hz0, hz1⟩
      simp only [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      rw [Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (Real.rpow_pos_of_pos hz1 _).ne',
        Real.log_rpow hz0, Real.log_rpow hz1]
    have hterm (g : Fin 2) (hbg : 0 < b g) :
        HasFDerivAt (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * Real.log (z g))
          ((1 / (2 * b g)) • ContinuousLinearMap.proj (R := ℝ) g) b := by
      have hp : HasFDerivAt (fun z : Fin 2 → ℝ => z g)
          (ContinuousLinearMap.proj (R := ℝ) g) b := hasFDerivAt_apply g b
      have hcomp := ((Real.hasDerivAt_log hbg.ne').comp_hasFDerivAt b hp).const_mul (1 / 2 : ℝ)
      have heq : (1 / (2 * b g)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) g =
          (1 / 2 : ℝ) • (b g)⁻¹ •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) g := by
        rw [smul_smul]
        congr 1
        ring
      exact heq.symm ▸ hcomp
    exact ((hterm 0 hb0).add (hterm 1 hb1)).congr_of_eventuallyEq hev
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i =>
    (1 / (2 * x i 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      (1 / (2 * x i 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hL : ∀ i : Fin 2, HasFDerivWithinAt (fun b => Real.log (E.utility i b)) (L i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (x i) := fun i => by
    fin_cases i <;>
      exact (hderiv _ (by dsimp [x]; linarith) (by dsimp [x]; linarith)).hasFDerivWithinAt
  obtain ⟨π, lam, hkkt⟩ := ExchangeMarket.exists_isLogNegishiKKT_of_isLogNegishiOptimal hopt
    (fun _ => (continuous_cobbDouglasUtility
      (fun g => by fin_cases g <;> norm_num)).continuousWithinAt)
    hL
  have hwx : ∀ i : Fin 2, expenditure π (x i) = α i := fun i => hkkt.expenditure_eq_weight hcd_hom
  have hbal : ∀ i : Fin 2, expenditure π (x i) = E.income π i := fun i => by
    fin_cases i <;> simp [E, cobbDouglasExchange, ExchangeMarket.income_eq, x]
  have hπ_eq : π = ![1 / (8 * s), 1 / (8 * s)] := by
    funext g
    have hlam0 : lam 0 g = 0 := by
      have h := hkkt.nonneg_slackness 0 g
      have hpos : 0 < x 0 g := by fin_cases g <;> dsimp [x] <;> linarith
      nlinarith
    have hs0 := hkkt.stationarity 0 g
    rw [hlam0, sub_zero] at hs0
    have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    rcases hg with rfl | rfl
    · have h0 : π 0 = 1 / 4 * (1 / (2 * s)) := by
        simpa [α, L, x] using hs0.symm
      rw [h0, Matrix.cons_val_zero]
      ring
    · have h1 : π 1 = 1 / 4 * (1 / (2 * s)) := by
        simpa [α, L, x] using hs0.symm
      rw [h1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have heq : E.IsCompetitiveEquilibrium x π :=
    hkkt.isCompetitiveEquilibrium_of_expenditure_eq_income
      (fun i => by fin_cases i <;> norm_num [α])
      (fun _ => Cslib.ForMathlib.Analysis.ConcaveOn.log_comp_pos hcd_conc)
      hbal
  refine ⟨hopt, π, hπ_eq, hwx, fun i => (hwx i).symm.trans (hbal i), heq, fun hmem => ?_⟩
  have hle := (mem_demandSet.1 (E.mem_demandSet.1 hmem)).2 (x 0)
    ⟨hkkt.pos_alloc.1.1 0, (hbal 0).le⟩
  have hzero : E.utility 0 (![0, 0] : Fin 2 → ℝ) = 0 := by
    simp [E, cobbDouglasExchange, cobbDouglasUtility_eq_prod, Fin.prod_univ_two]
  linarith [hkkt.pos_alloc.2 0]

/-- Half-scaled Cobb–Douglas witness (`endowment = ![![1/2, 1/2], ![3/2, 3/2]]`, `π = ![1/4, 1/4]`),
where `u₀ (x' 0) = 1/2 < 1` so `Real.log (u₀ (x' 0)) < 0 = Real.log 0`: scale-invariance holds
cleanly under the positive-utility log-Negishi formulation, and `![0, 0]` is excluded from both
positive-utility allocations and equilibrium demand. -/
theorem cobbDouglasExchange_half_kkt_and_negative_witness :
    let E := cobbDouglasExchange (1 / 2) (by norm_num)
    let α : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let x' : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![3 / 2, 3 / 2]]
    E.utility 0 (x' 0) < 1 ∧
    E.IsLogNegishiOptimal α x' ∧
    E.IsCompetitiveEquilibrium x' ![1 / 4, 1 / 4] ∧
    ¬ E.IsLogNegishiFeasible ![![0, 0], ![2, 2]] ∧
    (![0, 0] : Fin 2 → ℝ) ∉ E.demandSet ![1 / 4, 1 / 4] 0 := by
  have h := cobbDouglasExchange_log_kkt_witness (1 / 2) (by norm_num)
  rcases h with ⟨hopt, π, hπ, -, -, heq, hnot_dem⟩
  have hπ' : π = ![1 / 4, 1 / 4] := by
    rw [hπ]
    funext g
    fin_cases g <;> norm_num
  have hx' : (![![(1 / 2 : ℝ), 1 / 2], ![3 * (1 / 2), 3 * (1 / 2)]] : Fin 2 → Fin 2 → ℝ) =
      ![![1 / 2, 1 / 2], ![3 / 2, 3 / 2]] := by
    funext i g
    fin_cases i <;> fin_cases g <;> norm_num
  have hlt1 : (cobbDouglasExchange (1 / 2) (by norm_num)).utility 0 ![1 / 2, 1 / 2] < 1 := by
    have h1 : cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 1 / 2 := by
      simp only [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    change cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] < 1
    linarith
  have hnot_pos : ¬ (cobbDouglasExchange (1 / 2) (by norm_num)).IsLogNegishiFeasible
      ![![0, 0], ![2, 2]] := by
    intro hpos
    have h0 := hpos.2 0
    simp [cobbDouglasExchange, cobbDouglasUtility_eq_prod, Fin.prod_univ_two] at h0
  rw [hx'] at hopt heq
  rw [hπ'] at heq hnot_dem
  exact ⟨hlt1, hopt, heq, hnot_pos, hnot_dem⟩

/-! ### 4. Eisenberg representative-consumer aggregation (`§6.7`, p. 155) -/

/-- Asymmetric 2-buyer linear Fisher market with normalized budgets `![1/3, 2/3]`. -/
noncomputable def normalizedLinearFisher : FisherMarket (Fin 2) (Fin 2) where
  budget := ![1 / 3, 2 / 3]
  supply := ![1, 1]
  utility := ![linearUtility ![2, 1], linearUtility ![1, 3]]
  budget_nonneg i := by fin_cases i <;> norm_num
  supply_nonneg g := by fin_cases g <;> norm_num

theorem normalizedLinearFisher_socialUtility_hom_concave :
    IsHomogeneousDegOne normalizedLinearFisher.socialUtility ∧
    ConcaveOn ℝ {s : Fin 2 → ℝ | ∀ g, 0 ≤ s g} normalizedLinearFisher.socialUtility := by
  have hbud : ∀ i : Fin 2, 0 < normalizedLinearFisher.budget i := fun i => by
    fin_cases i <;> norm_num [normalizedLinearFisher]
  have hsum : ∑ i : Fin 2, normalizedLinearFisher.budget i = 1 := by
    simp [normalizedLinearFisher, Fin.sum_univ_two]; norm_num
  have hunn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ normalizedLinearFisher.utility i b := fun i b hb => by
    fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
      linarith [hb 0, hb 1]
  have hhom : ∀ i : Fin 2, IsHomogeneousDegOne (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact isHomogeneousDegOne_linearUtility _
  have hconc : ∀ i : Fin 2, ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g}
      (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact concaveOn_linearUtility _
  have hcont : ∀ i : Fin 2, ContinuousOn (normalizedLinearFisher.utility i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := fun i => by
    fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  exact ⟨FisherMarket.isHomogeneousDegOne_socialUtility hbud hsum hunn hhom hcont,
    FisherMarket.concaveOn_socialUtility hbud hsum hunn hconc hcont⟩

theorem normalizedLinearFisher_aggregate_demand_witness :
    (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈
        demandSet normalizedLinearFisher.socialUtility ![1, 1] 1 ∧
    (![1, 0] : Fin 2 → ℝ) ∉
        demandSet normalizedLinearFisher.socialUtility ![1, 1] 1 := by
  have hbud : ∀ i : Fin 2, 0 < normalizedLinearFisher.budget i := fun i => by
    fin_cases i <;> norm_num [normalizedLinearFisher]
  have hsum : ∑ i : Fin 2, normalizedLinearFisher.budget i = 1 := by
    simp [normalizedLinearFisher, Fin.sum_univ_two]; norm_num
  have hunn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ normalizedLinearFisher.utility i b := fun i b hb => by
    fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
      linarith [hb 0, hb 1]
  have hhom : ∀ i : Fin 2, IsHomogeneousDegOne (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact isHomogeneousDegOne_linearUtility _
  have hcont : ∀ i : Fin 2, ContinuousOn (normalizedLinearFisher.utility i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := fun i => by
    fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  have hpos : ∀ i : Fin 2, ∃ b : Fin 2 → ℝ,
      (∀ g, 0 ≤ b g) ∧ 0 < normalizedLinearFisher.utility i b :=
    fun i => ⟨![1, 1], fun g => by fin_cases g <;> norm_num, by
      fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
        norm_num⟩
  have hp : ∀ g : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) g := fun g => by fin_cases g <;> norm_num
  constructor
  · rw [FisherMarket.mem_demandSet_socialUtility_iff hbud hsum hunn hhom hcont hpos hp]
    refine ⟨![![1 / 3, 0], ![0, 2 / 3]], fun i => ?_, fun g => ?_⟩
    · rw [FisherMarket.mem_demandSet, mem_demandSet]
      fin_cases i
      · refine ⟨⟨fun g => by fin_cases g <;> norm_num, by
            simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩, fun b hb => ?_⟩
        have hexp : b 0 + b 1 ≤ 1 / 3 := by
          simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using hb.2
        change linearUtility ![2, 1] b ≤ linearUtility ![2, 1] ![1 / 3, 0]
        simp only [linearUtility_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        linarith [hb.1 1]
      · refine ⟨⟨fun g => by fin_cases g <;> norm_num, by
            simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩, fun b hb => ?_⟩
        have hexp : b 0 + b 1 ≤ 2 / 3 := by
          simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using hb.2
        change linearUtility ![1, 3] b ≤ linearUtility ![1, 3] ![0, 2 / 3]
        simp only [linearUtility_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        linarith [hb.1 0]
    · fin_cases g <;> simp [Fin.sum_univ_two]
  · intro hmem
    rw [FisherMarket.mem_demandSet_socialUtility_iff hbud hsum hunn hhom hcont hpos hp] at hmem
    obtain ⟨x, hdem, hsum_x⟩ := hmem
    have hx1_opt := (mem_demandSet.1 (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).2
      ![0, 2 / 3] ⟨fun g => by fin_cases g <;> norm_num, by
        simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩
    have hx_nn0 : 0 ≤ x 0 1 := (mem_demandSet.1
      (normalizedLinearFisher.mem_demandSet.1 (hdem 0))).1.1 1
    have hx_nn1 : 0 ≤ x 1 1 := (mem_demandSet.1
      (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).1.1 1
    have hx1_1 : x 1 1 = 0 := by
      have h1 := hsum_x 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith
    have hx1_exp : x 1 0 + x 1 1 ≤ 2 / 3 := by
      simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using
        (mem_demandSet.1 (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).1.2
    simp only [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hx1_opt
    linarith

end CslibFrontierTests.GameTheory.Market.Negishi
