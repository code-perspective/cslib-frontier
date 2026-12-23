/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Mechanism.ConstructiveIroning
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Myerson ironing, discrete virtual valuations, monopoly pricing, and empirical Myerson: clients

Checked non-vacuous witnesses exercising `CslibFrontier.GameTheory.Mechanism.Ironing` and
`CslibFrontier.GameTheory.Mechanism.ConstructiveIroning` as an ordinary `module` client:

1. **Discrete 3-point irregular distributions** (`![2, 3, 10]` and `![4, 5, 12]` with probabilities
   `![1/2, 1/4, 1/4]`):
   * non-monotone discrete virtual valuations `![1, -4, 10]` and `![3, -2, 12]`;
   * discrete Lemma 13.12 converse (`not_monotone_virtualWelfareMaximizer_of_gt`);
   * constructive discrete ironing (`DiscretePrior.ironedVirtualValue`) evaluates explicitly to
     negative (`![-2/3, -2/3, 10]`) and **positive** (`![4/3, 4/3, 12]`) pooled virtual values;
   * 2-bidder i.i.d. single-item auction on `![4, 5, 12]` achieving optimal expected revenue `6`,
     strictly exceeding un-pooled Vickrey (`43/8`), verified via the unconditional
     `expectedDiscreteSumPayment_le_ironed`.
2. **Continuous bimodal irregular density on `[0, 3]`**:
   * continuous positive density `bimodalDensity` (`2/3` on `[0, 1]`, cubic trough down to `2/27` at
     `v = 2`, rising linearly to a second mode `4/27` at `v = 3`);
   * failure of regularity (`¬ IsRegular`, since `φ(1) = 1/2 > 7/16 = φ(3/2)`) and
     non-implementability of every 2-bidder un-ironed single-item virtual-welfare maximizer
     (`not_isImplementable_iid_of_virtualValue_gt`);
   * the constructed `ironedVirtualValue bimodal 3` agrees pointwise on `(0, 3)` with
     `bimodalIroned` (pooling `[1, 2]` strictly at `+1/2 > 0`, verifying strict ironing pooling);
   * unconditional single-item DSIC and Bayes–Nash / BIC optimality over the probability simplex
     `Vickrey.singleItemSimplex` (`Vickrey.integral_sum_payment_le_ironed`,
     `Vickrey.InterimOptimal.integral_sum_payment_le_ironed`),
     a strictly interim-IR (non-ex-post-IR) BIC side-payment Vickrey witness, a strictly randomized
     1-bidder `halfLottery` (`x = 1/2`, zero payment) comparator witness excluded from
     `Vickrey.singleItemFeasible` yet admitted by `Vickrey.singleItemSimplex`, and irregular
     digital-goods monopoly pricing `IsMonopolyPrice bimodal (3 / 4)`
     (`integral_sum_payment_le_postedPriceDigitalGoods`).
3. **Seller reservation value `v₀ = 1/3`** (Exercise 13.1): shifted reserve `2/3` on `U[0, 1]`
   (`Vickrey.integral_profit_le_sellerReserve`) and unconditional irregular seller-reserve
   optimality on `bimodal` (`Vickrey.integral_profit_le_ironed_sellerReserve`).
4. **Empirical Myerson (`DOP` Example 13.23 and single-item `EM` Exercise 13.4)**:
   * `k = 10` instance of `dopBadBids` (`10` bids at `$10` and `90` bids at `$1`): optimal
     single-price revenue `100` vs. `DOP` profit `10`
     (`empiricalSinglePriceRevenue_dopBadBids_opt`, `dopMechanism_sum_payment_dopBadBids`);
   * `n = 3` single-item profiles (strict winner and exact tie) verifying
     `empiricalSingleItemMechanism_allocation` and `empiricalSingleItemMechanism_payment`;
   * irregular `n = 4` empirical profile `![10, 1, 2, 10]` evaluating `empiricalDiscretePrior`
     `F_{b₋₀}` (`![1, 2, 10]`, raw virtual values `![-1, -6, 10]`, ironed `![-7/2, -7/2, 10]`)
     alongside `DiscretePrior.ironedVirtualBid` on `discreteNegPool` and top-point invariance
     (`IsDiscreteIronedVirtualValue.last_eq_and_lt`, `empiricalSingleItemAlloc`).
-/

-- Downstream leaf test module intentionally keeps declarations non-public.
set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.IronedMyerson

open MeasureTheory Set Cslib.GameTheory Cslib.GameTheory.SingleParameter
  Cslib.GameTheory.SingleParameter.Vickrey

/-! ### 1. Discrete 3-point irregular witnesses (`![2, 3, 10]` and `![4, 5, 12]`) -/

/-- Three-point irregular prior `v = ![2, 3, 10]` with probabilities `![1/2, 1/4, 1/4]`. -/
noncomputable def discreteNegPool : DiscretePrior 2 where
  val := ![2, 3, 10]
  prob := ![1 / 2, 1 / 4, 1 / 4]
  strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num
  val_zero_nonneg := by norm_num
  prob_pos k := by fin_cases k <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num

/-- Its discrete virtual valuation is `![1, -4, 10]` (strictly non-monotone across `0`), so
single-bidder virtual-surplus maximization (`![1, 0, 1]`) is non-monotone and not
DSIC-implementable, whereas `![-2/3, -2/3, 10]` satisfies `IsDiscreteIronedVirtualValue`. -/
example : discreteNegPool.virtualValue = ![1, -4, 10] ∧
    (¬ Monotone (![1, 0, 1] : Fin 3 → ℝ) ∧
      ¬ ∃ p, discreteNegPool.IsDiscreteDSIC ![1, 0, 1] p) ∧
    IsDiscreteIronedVirtualValue discreteNegPool ![-2 / 3, -2 / 3, 10] ∧
    discreteNegPool.ironedVirtualValue = ![-2 / 3, -2 / 3, 10] := by
  have hvv : discreteNegPool.virtualValue = ![1, -4, 10] := by
    ext k
    fin_cases k
    · change discreteNegPool.virtualValue (0 : Fin 2).castSucc = 1
      rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
      simp only [discreteNegPool]
      norm_num
    · change discreteNegPool.virtualValue (1 : Fin 2).castSucc = -4
      rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
      simp only [discreteNegPool]
      norm_num
    · change discreteNegPool.virtualValue (Fin.last 2) = 10
      rw [DiscretePrior.virtualValue_last]
      rfl
  refine ⟨hvv, ?_, ?_⟩
  · have hnm : ¬ Monotone (![1, 0, 1] : Fin 3 → ℝ) := by
      refine discreteNegPool.not_monotone_virtualWelfareMaximizer_of_gt (j := 0) (k := 1) (c₀ := 0)
        (by decide) (by rw [hvv]; norm_num) (by rw [hvv]; norm_num)
        (fun r => by fin_cases r <;> norm_num) fun r y hy0 hy1 => ?_
      rw [hvv]
      fin_cases r <;> { dsimp; nlinarith }
    exact ⟨hnm, fun ⟨_, hp⟩ => hnm (hp.monotone discreteNegPool)⟩
  · have his : IsDiscreteIronedVirtualValue discreteNegPool ![-2 / 3, -2 / 3, 10] :=
      ⟨fun i j hij => by
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num,
        fun k => by
          rw [hvv]
          fin_cases k <;>
            { rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
              simp only [discreteNegPool]
              norm_num },
        by
          rw [hvv, Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [discreteNegPool]
          norm_num,
        fun i hlt => by
          fin_cases i
          · rfl
          · exfalso
            rw [hvv, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
              Fin.sum_univ_three] at hlt
            revert hlt
            simp only [discreteNegPool]
            norm_num⟩
    exact ⟨his, his.eq_ironedVirtualValue.symm⟩

/-- Three-point irregular prior `v = ![4, 5, 12]` with probabilities `![1/2, 1/4, 1/4]`, where
types `0` (`v = 4`) and `1` (`v = 5`) pool at **positive** ironed virtual value `+4/3 > 0`. -/
noncomputable def discretePosPool : DiscretePrior 2 where
  val := ![4, 5, 12]
  prob := ![1 / 2, 1 / 4, 1 / 4]
  strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num
  val_zero_nonneg := by norm_num
  prob_pos k := by fin_cases k <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num

theorem virtualValue_discretePosPool : discretePosPool.virtualValue = ![3, -2, 12] := by
  ext k
  fin_cases k
  · change discretePosPool.virtualValue (0 : Fin 2).castSucc = 3
    rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
    simp only [discretePosPool]
    norm_num
  · change discretePosPool.virtualValue (1 : Fin 2).castSucc = -2
    rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
    simp only [discretePosPool]
    norm_num
  · change discretePosPool.virtualValue (Fin.last 2) = 12
    rw [DiscretePrior.virtualValue_last]
    rfl

theorem isDiscreteIroned_discretePosPool :
    IsDiscreteIronedVirtualValue discretePosPool ![4 / 3, 4 / 3, 12] where
  monotone i j hij := by
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num
  tail_le k := by
    rw [virtualValue_discretePosPool]
    fin_cases k <;>
      { rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [discretePosPool]
        norm_num }
  sum_eq := by
    rw [virtualValue_discretePosPool, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [discretePosPool]
    norm_num
  eq_of_lt i hlt := by
    fin_cases i
    · rfl
    · exfalso
      rw [virtualValue_discretePosPool, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_three] at hlt
      revert hlt
      simp only [discretePosPool]
      norm_num

/-- Negative witness: the un-ironed virtual valuation `![3, -2, 12]` fails
`IsDiscreteIronedVirtualValue`. -/
example : ¬ IsDiscreteIronedVirtualValue discretePosPool discretePosPool.virtualValue := by
  intro h
  have h01 := h.monotone (show (0 : Fin 3) ≤ 1 by decide)
  rw [virtualValue_discretePosPool] at h01
  norm_num at h01

/-- Optimal 2-bidder i.i.d. ironed single-item allocation on `discretePosPool`: pools `{4, 5}` at
`+4/3 > 0` (ties to bidder `0`). -/
noncomputable def posPoolIronedAlloc (k : Fin 2 → Fin 3) : Fin 2 → ℝ :=
  if k 0 = 2 then ![1, 0] else if k 1 = 2 then ![0, 1] else ![1, 0]

/-- Un-pooled discrete Vickrey allocation (`VA_4`, distinguishing `4 < 5`, ties to bidder `0`). -/
noncomputable def posPoolVickreyAlloc (k : Fin 2 → Fin 3) : Fin 2 → ℝ :=
  if k 1 ≤ k 0 then ![1, 0] else ![0, 1]

private theorem sum_fin2_fin3 (F : (Fin 2 → Fin 3) → ℝ) :
    (∑ k : Fin 2 → Fin 3, F k) = ∑ a : Fin 3, ∑ b : Fin 3, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg F ?_
  ext i
  fin_cases i <;> rfl

/-- Constructive discrete ironing on `discretePosPool` produces `![4/3, 4/3, 12]`. -/
theorem ironedVirtualValue_discretePosPool :
    discretePosPool.ironedVirtualValue = ![4 / 3, 4 / 3, 12] :=
  isDiscreteIroned_discretePosPool.eq_ironedVirtualValue.symm

/-- Two-bidder i.i.d. auction on `![4, 5, 12]`: pooling `{4, 5}` at `+4/3 > 0` achieves expected
revenue `6`, strictly exceeding un-pooled Vickrey (`43/8`), and dominates every discrete DSIC, IR
single-item mechanism unconditionally via `expectedDiscreteSumPayment_le_ironed`. -/
example :
    (∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
        ∑ i, discretePosPool.envelopePayment
          (fun r => posPoolVickreyAlloc (Function.update k i r) i) (k i)) = 43 / 8 ∧
    (∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
        ∑ i, discretePosPool.envelopePayment
          (fun r => posPoolIronedAlloc (Function.update k i r) i) (k i)) = 6 ∧
    (∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
        ∑ i, discretePosPool.envelopePayment
          (fun r => posPoolVickreyAlloc (Function.update k i r) i) (k i)) ≤
      ∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
        ∑ i, discretePosPool.envelopePayment
          (fun r => posPoolIronedAlloc (Function.update k i r) i) (k i) := by
  have hx_max : ∀ k : Fin 2 → Fin 3, posPoolIronedAlloc k ∈ singleItemFeasible ∧
      ∀ y ∈ singleItemFeasible,
        ∑ i : Fin 2, discretePosPool.ironedVirtualValue (k i) * y i ≤
          ∑ i : Fin 2, discretePosPool.ironedVirtualValue (k i) * posPoolIronedAlloc k i := by
    intro k
    rw [ironedVirtualValue_discretePosPool]
    refine ⟨⟨fun i => ?_, ?_⟩, fun y hy => ?_⟩
    · fin_cases i <;> { simp only [posPoolIronedAlloc]; split_ifs <;> simp }
    · simp only [Fin.sum_univ_two, posPoolIronedAlloc]
      split_ifs <;> norm_num
    · have hy0 : 0 ≤ y 0 := by rcases hy.1 0 with h | h <;> rw [h]; exact zero_le_one
      have hy1 : 0 ≤ y 1 := by rcases hy.1 1 with h | h <;> rw [h]; exact zero_le_one
      have hsum : y 0 + y 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hy.2
      simp only [Fin.sum_univ_two, posPoolIronedAlloc]
      rcases k 0 with ⟨_ | _ | _ | _, _⟩ <;> rcases k 1 with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals { dsimp; linarith }
  have hx_pool : ∀ (i : Fin 2) (k : Fin 2 → Fin 3) (r : Fin 2),
      discretePosPool.ironedVirtualValue r.castSucc = discretePosPool.ironedVirtualValue r.succ →
        posPoolIronedAlloc (Function.update k i r.castSucc) i =
          posPoolIronedAlloc (Function.update k i r.succ) i := by
    intro i k r heq
    rw [ironedVirtualValue_discretePosPool] at heq
    fin_cases r
    · fin_cases i <;> rcases k 0 with ⟨_ | _ | _ | _, _⟩ <;>
        rcases k 1 with ⟨_ | _ | _ | _, _⟩ <;> try omega
      all_goals rfl
    · norm_num at heq
  have hv_mem : ∀ k, posPoolVickreyAlloc k ∈ singleItemFeasible := fun k => by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> { simp only [posPoolVickreyAlloc]; split_ifs <;> simp }
    · simp only [Fin.sum_univ_two, posPoolVickreyAlloc]
      split_ifs <;> norm_num
  have hv_mono : ∀ (i : Fin 2) (k : Fin 2 → Fin 3),
      Monotone (fun r => posPoolVickreyAlloc (Function.update k i r) i) := by
    intro i k a b hab
    fin_cases i
    · have h0 : ∀ r : Fin 3, posPoolVickreyAlloc (Function.update k 0 r) 0 =
          if k 1 ≤ r then 1 else 0 := fun r => by
        simp only [posPoolVickreyAlloc, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        split_ifs <;> rfl
      change posPoolVickreyAlloc (Function.update k 0 a) 0 ≤
        posPoolVickreyAlloc (Function.update k 0 b) 0
      rw [h0, h0]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · norm_num
      · exact le_rfl
    · have h1 : ∀ r : Fin 3, posPoolVickreyAlloc (Function.update k 1 r) 1 =
          if r ≤ k 0 then 0 else 1 := fun r => by
        simp only [posPoolVickreyAlloc, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        split_ifs <;> rfl
      change posPoolVickreyAlloc (Function.update k 1 a) 1 ≤
        posPoolVickreyAlloc (Function.update k 1 b) 1
      rw [h1, h1]
      split_ifs with ha hb hb
      · exact le_rfl
      · norm_num
      · exact absurd (hab.trans hb) ha
      · exact le_rfl
  let pVick (k : Fin 2 → Fin 3) (i : Fin 2) : ℝ :=
    discretePosPool.envelopePayment (fun r => posPoolVickreyAlloc (Function.update k i r) i) (k i)
  have hpVick : ∀ (i : Fin 2) (k : Fin 2 → Fin 3),
      (fun r => pVick (Function.update k i r) i) =
        discretePosPool.envelopePayment fun r => posPoolVickreyAlloc (Function.update k i r) i := by
    intro i k
    ext r
    simp only [pVick, Function.update_self, Function.update_idem]
  have hv_dsic : ∀ i k, discretePosPool.IsDiscreteDSIC
      (fun r => posPoolVickreyAlloc (Function.update k i r) i)
      (fun r => pVick (Function.update k i r) i) := fun i k => by
    rw [hpVick]
    exact discretePosPool.envelopePayment_isDiscreteDSIC_iff.2 (hv_mono i k)
  have hv_ir : ∀ i k, discretePosPool.IsDiscreteIR
      (fun r => posPoolVickreyAlloc (Function.update k i r) i)
      (fun r => pVick (Function.update k i r) i) := fun i k => by
    rw [hpVick]
    exact discretePosPool.envelopePayment_isDiscreteIR fun r => by
      rcases (hv_mem (Function.update k i r)).1 i with h | h <;> rw [h]
      exact zero_le_one
  have hopt := expectedDiscreteSumPayment_le_ironed
    (fun _ : Fin 2 => discretePosPool) hx_max hx_pool (p' := pVick) hv_mem hv_dsic hv_ir
  have hrev_v : (∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
      ∑ i, pVick k i) = 43 / 8 := by
    rw [sum_fin2_fin3]
    simp only [Fin.sum_univ_three, Fin.prod_univ_two, Fin.sum_univ_two, pVick,
      DiscretePrior.envelopePayment, Finset.sum_filter, Fin.sum_univ_two, discretePosPool,
      posPoolVickreyAlloc]
    norm_num
  have hrev_ir : (∑ k : Fin 2 → Fin 3, (∏ j, discretePosPool.prob (k j)) *
      ∑ i, discretePosPool.envelopePayment
        (fun r => posPoolIronedAlloc (Function.update k i r) i) (k i)) = 6 := by
    rw [sum_fin2_fin3]
    simp only [Fin.sum_univ_three, Fin.prod_univ_two, Fin.sum_univ_two,
      DiscretePrior.envelopePayment, Finset.sum_filter, Fin.sum_univ_two, discretePosPool,
      posPoolIronedAlloc]
    norm_num
  exact ⟨hrev_v, hrev_ir, hopt⟩

/-! ### 2. Continuous bimodal irregular density on `[0, 3]` -/

/-- Positive continuous bimodal real density on `[0, 3]`: constant `2/3` on `[0, 1]`, cubic trough
`2/27 + (16/27)(2 − v)³` on `[1, 2]` down to `2/27` at `v = 2`, and rising `(2/27)(v − 1)` up to a
second mode `4/27` at `v = 3`. -/
noncomputable def bimodalDensityReal (v : ℝ) : ℝ :=
  2 / 27 + (16 / 27) * (max 0 (min 1 (2 - v))) ^ 3 + (2 / 27) * max 0 (v - 2)

noncomputable def bimodalDensity (v : ℝ) : NNReal :=
  Real.toNNReal (bimodalDensityReal v)

noncomputable def bimodal : Measure ℝ :=
  (volume.restrict (Icc 0 3)).withDensity fun v => (bimodalDensity v : ENNReal)

theorem continuous_bimodalDensityReal : Continuous bimodalDensityReal := by
  unfold bimodalDensityReal
  fun_prop

theorem bimodalDensityReal_pos (v : ℝ) : 0 < bimodalDensityReal v := by
  unfold bimodalDensityReal
  have h1 : 0 ≤ max 0 (min 1 (2 - v)) := le_max_left _ _
  have h2 : 0 ≤ max 0 (v - 2) := le_max_left _ _
  positivity

theorem continuous_bimodalDensity : Continuous bimodalDensity :=
  continuous_real_toNNReal.comp continuous_bimodalDensityReal

theorem hasValueDensity_bimodal : HasValueDensity bimodal bimodalDensity 3 where
  measurable := continuous_bimodalDensity.measurable
  eq_withDensity := rfl
  pos v _ := Real.toNNReal_pos.2 (bimodalDensityReal_pos v)

private theorem bimodalDensityReal_of_le_one {v : ℝ} (hv : v ≤ 1) :
    bimodalDensityReal v = 2 / 3 := by
  unfold bimodalDensityReal
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left (by linarith)]
  norm_num

private theorem bimodalDensityReal_of_Icc_one_two {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    bimodalDensityReal v = 2 / 27 + (16 / 27) * (2 - v) ^ 3 := by
  unfold bimodalDensityReal
  rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

private theorem bimodalDensityReal_of_two_le {v : ℝ} (hv : 2 ≤ v) :
    bimodalDensityReal v = (2 / 27) * (v - 1) := by
  unfold bimodalDensityReal
  rw [min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

private theorem intervalIntegral_bimodal_two_three {v : ℝ} (hv2 : 2 ≤ v) (hv3 : v ≤ 3) :
    ∫ z in v..3, bimodalDensityReal z = (1 / 27) * (3 - v) * (v + 1) := by
  have hcongr : ∫ z in v..3, bimodalDensityReal z = ∫ z in v..3, (2 / 27) * (z - 1) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hv3] at hz
    exact bimodalDensityReal_of_two_le (hv2.trans hz.1)
  let F : ℝ → ℝ := fun z => -((1 / 27) * (3 - z) * (z + 1))
  have hderiv : ∀ z ∈ uIcc v 3, HasDerivAt F ((2 / 27) * (z - 1)) z := fun z _ => by
    have hd := (((hasDerivAt_const z (3 : ℝ)).sub (hasDerivAt_id z)).mul
      ((hasDerivAt_id z).add (hasDerivAt_const z 1)) |>.const_mul (1 / 27 : ℝ)).neg
    have hfun : HasDerivAt F _ z :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        dsimp only [F, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]
        ring)
    convert hfun using 1
    dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
  simp only [F]
  ring

private theorem intervalIntegral_bimodal_one_two {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    ∫ z in v..2, bimodalDensityReal z =
      1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4 - 1 / 9 := by
  have hcongr : ∫ z in v..2, bimodalDensityReal z =
      ∫ z in v..2, (2 / 27 + (16 / 27) * (2 - z) ^ 3) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hv2] at hz
    exact bimodalDensityReal_of_Icc_one_two (hv1.trans hz.1) hz.2
  let F : ℝ → ℝ := fun z => -(1 / 9 + (2 / 27) * (2 - z) + (4 / 27) * (2 - z) ^ 4)
  have hderiv : ∀ z ∈ uIcc v 2, HasDerivAt F (2 / 27 + (16 / 27) * (2 - z) ^ 3) z := fun z _ => by
    have hsub := (hasDerivAt_const z (2 : ℝ)).sub (hasDerivAt_id z)
    have hd := ((hasDerivAt_const z (1 / 9 : ℝ)).add (hsub.const_mul (2 / 27))).add
      ((hsub.pow 4).const_mul (4 / 27)) |>.neg
    have hfun : HasDerivAt F _ z :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        dsimp only [F, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq])
    convert hfun using 1
    dsimp only [Pi.sub_apply, id_eq]
    ring
  have hcont : Continuous fun z : ℝ => 2 / 27 + (16 / 27) * (2 - z) ^ 3 := by fun_prop
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F]
  ring

private theorem bimodal_Ioi_eq_ofReal {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) :
    bimodal (Ioi v) = ENNReal.ofReal (∫ z in v..3, bimodalDensityReal z) := by
  have hset : Ioi v ∩ Icc (0 : ℝ) 3 = Ioc v 3 := by
    ext w
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hv0.trans h1.le, h3⟩⟩
  rw [bimodal, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hset]
  have hcoe : (fun z => (bimodalDensity z : ENNReal)) =
      fun z => ENNReal.ofReal (bimodalDensityReal z) := by
    ext z
    rfl
  rw [hcoe]
  have hint : IntegrableOn bimodalDensityReal (Ioc v 3) :=
    continuous_bimodalDensityReal.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc v 3)] bimodalDensityReal :=
    Filter.Eventually.of_forall fun z => (bimodalDensityReal_pos z).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, intervalIntegral.integral_of_le hv3]

private theorem intervalIntegral_bimodal_zero_three {v : ℝ} (hv3 : v ≤ 3) :
    ∫ z in v..3, bimodalDensityReal z =
      if v ≤ 1 then 1 - (2 / 3) * v
      else if v ≤ 2 then 1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4
      else (1 / 27) * (3 - v) * (v + 1) := by
  have hint := fun a b : ℝ => continuous_bimodalDensityReal.intervalIntegrable (μ := volume) a b
  split_ifs with hv1 hv2
  · have h01 : ∫ z in v..1, bimodalDensityReal z = (2 / 3) * (1 - v) := by
      have hc : ∫ z in v..1, bimodalDensityReal z = ∫ _ in v..1, (2 / 3 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [uIcc_of_le hv1] at hz
        exact bimodalDensityReal_of_le_one hz.2
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint v 1) (hint 1 3),
      ← intervalIntegral.integral_add_adjacent_intervals (hint 1 2) (hint 2 3),
      h01, intervalIntegral_bimodal_one_two le_rfl (by norm_num),
      intervalIntegral_bimodal_two_three le_rfl (by norm_num)]
    ring
  · push Not at hv1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint v 2) (hint 2 3),
      intervalIntegral_bimodal_one_two hv1.le hv2,
      intervalIntegral_bimodal_two_three le_rfl (by norm_num)]
    ring
  · push Not at hv2
    exact intervalIntegral_bimodal_two_three hv2.le hv3

instance : IsProbabilityMeasure bimodal := by
  refine ⟨?_⟩
  have hIoc : Ioi (0 : ℝ) ∩ Icc 0 3 = Ioc 0 3 := by
    ext w
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h1.le, h3⟩⟩
  have h0 := bimodal_Ioi_eq_ofReal (v := 0) le_rfl (by norm_num)
  rw [intervalIntegral_bimodal_zero_three (by norm_num)] at h0
  rw [bimodal, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hIoc] at h0
  rw [bimodal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← setLIntegral_congr Ioc_ae_eq_Icc, h0]
  norm_num

theorem bimodal_real_Ioi {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) :
    bimodal.real (Ioi v) =
      if v ≤ 1 then 1 - (2 / 3) * v
      else if v ≤ 2 then 1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4
      else (1 / 27) * (3 - v) * (v + 1) := by
  have hint_nonneg : 0 ≤ ∫ z in v..3, bimodalDensityReal z :=
    intervalIntegral.integral_nonneg hv3 fun z _ => (bimodalDensityReal_pos z).le
  rw [measureReal_def, bimodal_Ioi_eq_ofReal hv0 hv3, ENNReal.toReal_ofReal hint_nonneg,
    intervalIntegral_bimodal_zero_three hv3]

theorem virtualValue_bimodal_one : virtualValue bimodal bimodalDensity 1 = 1 / 2 := by
  rw [virtualValue, bimodal_real_Ioi (by norm_num) (by norm_num), bimodalDensity,
    Real.coe_toNNReal _ (bimodalDensityReal_pos 1).le, bimodalDensityReal_of_le_one le_rfl]
  norm_num

theorem virtualValue_bimodal_three_halves :
    virtualValue bimodal bimodalDensity (3 / 2) = 7 / 16 := by
  rw [virtualValue, bimodal_real_Ioi (by norm_num) (by norm_num), bimodalDensity,
    Real.coe_toNNReal _ (bimodalDensityReal_pos (3 / 2)).le,
    bimodalDensityReal_of_Icc_one_two (by norm_num) (by norm_num)]
  norm_num

/-- **Irregularity witness:** `bimodal` is **not** regular (`φ(1) = 1/2 > 7/16 = φ(3/2)`). -/
theorem not_isRegular_bimodal : ¬ IsRegular bimodal bimodalDensity 3 := by
  intro hreg
  have hlt := hreg (show (1 : ℝ) ∈ Ioo 0 3 by norm_num) (show (3 / 2 : ℝ) ∈ Ioo 0 3 by norm_num)
    (by norm_num)
  rw [virtualValue_bimodal_one, virtualValue_bimodal_three_halves] at hlt
  norm_num at hlt

/-- **Continuous Lemma 13.12 necessity witness:** for 2 i.i.d. `bimodal` bidders, **no** un-ironed
single-item virtual-welfare maximizer is implementable (`¬ IsImplementable x`). -/
example {x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hx : IsVirtualWelfareMaximizing (fun _ => virtualValue bimodal bimodalDensity)
      singleItemFeasible x) : ¬ IsImplementable x := by
  have hcont : ContinuousOn (virtualValue bimodal bimodalDensity) (Icc (3 / 2) 3) := by
    have htail_cont : ContinuousOn (fun v : ℝ => bimodal.real (Ioi v)) (Icc (3 / 2) 3) := by
      have heq : EqOn (fun v : ℝ =>
          if v ≤ 2 then 1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4
          else (1 / 27) * (3 - v) * (v + 1))
          (fun v : ℝ => bimodal.real (Ioi v)) (Icc (3 / 2) 3) := by
        intro v hv
        dsimp only
        have hv1 : ¬ v ≤ 1 := by linarith [hv.1]
        rw [bimodal_real_Ioi (by linarith [hv.1]) hv.2]
        simp only [hv1, ↓reduceIte]
      have hpiece : Continuous fun v : ℝ =>
          if v ≤ 2 then 1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4
          else (1 / 27) * (3 - v) * (v + 1) := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          fun v hv => ?_
        subst hv
        norm_num
      exact hpiece.continuousOn.congr heq.symm
    have hf_cont : ContinuousOn (fun v : ℝ => (bimodalDensity v : ℝ)) (Icc (3 / 2) 3) :=
      (NNReal.continuous_coe.comp continuous_bimodalDensity).continuousOn
    exact continuousOn_id.sub (htail_cont.div hf_cont fun v _ =>
      by rw [bimodalDensity, Real.coe_toNNReal _ (bimodalDensityReal_pos v).le]
         exact (bimodalDensityReal_pos v).ne')
  refine not_isImplementable_iid_of_virtualValue_gt (ι := Fin 2) (by decide)
    (v₁ := 1) (v₂ := 3 / 2) (h := 3) (by norm_num) (by norm_num) (by norm_num) hcont
    (virtualValue_le _ _ 0) ?_ ?_ ?_ hx
  · rw [virtualValue_bimodal_one, hasValueDensity_bimodal.virtualValue_eq_self le_rfl]
    norm_num
  · rw [virtualValue_bimodal_one, virtualValue_bimodal_three_halves]
    norm_num
  · rw [virtualValue_bimodal_one]
    norm_num

/-- Explicit continuous ironed virtual valuation on `ℝ` for `bimodal`, pooling `[1, 2]` at
`+1/2 > 0`. -/
noncomputable def bimodalIroned (v : ℝ) : ℝ :=
  if v ≤ 1 then 2 * v - 3 / 2
  else if v ≤ 2 then 1 / 2
  else if v ≤ 3 then (3 / 2) * v - 1 / 2 - 2 / (v - 1)
  else v

theorem continuous_bimodalIroned : Continuous bimodalIroned := by
  have hc23 : Continuous fun v : ℝ =>
      if v ≤ 3 then (3 / 2) * v - 1 / 2 - 2 / max 1 (v - 1) else v := by
    refine Continuous.if_le ?_ continuous_id continuous_id continuous_const fun v hv => ?_
    · refine ((continuous_const.mul continuous_id).sub continuous_const).sub
        (continuous_const.div (continuous_const.max (continuous_id.sub continuous_const)) fun z =>
          ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    · subst hv
      norm_num
  have hc13 : Continuous fun v : ℝ =>
      if v ≤ 2 then (1 / 2 : ℝ)
      else if v ≤ 3 then (3 / 2) * v - 1 / 2 - 2 / max 1 (v - 1) else v := by
    refine Continuous.if_le continuous_const hc23 continuous_id continuous_const fun v hv => ?_
    subst hv
    norm_num
  have hc_all : Continuous fun v : ℝ =>
      if v ≤ 1 then 2 * v - 3 / 2
      else if v ≤ 2 then (1 / 2 : ℝ)
      else if v ≤ 3 then (3 / 2) * v - 1 / 2 - 2 / max 1 (v - 1) else v := by
    refine Continuous.if_le (by fun_prop) hc13 continuous_id continuous_const fun v hv => ?_
    subst hv
    norm_num
  refine hc_all.congr fun v => ?_
  dsimp only [bimodalIroned]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [max_eq_right (by linarith)]
  · rfl

theorem monotone_bimodalIroned : Monotone bimodalIroned := by
  have h23_lo : ∀ x : ℝ, 2 < x → 1 / 2 ≤ (3 / 2) * x - 1 / 2 - 2 / (x - 1) := fun x hx => by
    have hd : 2 / (x - 1) ≤ 2 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) zero_lt_one (by linarith)
    linarith
  have h23_hi : ∀ x : ℝ, 2 < x → x ≤ 3 → (3 / 2) * x - 1 / 2 - 2 / (x - 1) ≤ 3 :=
    fun x hx2 hx3 => by
      have hd : 2 / 2 ≤ 2 / (x - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      linarith
  intro a b hab
  dsimp only [bimodalIroned]
  split_ifs with ha1 hb1 hb2 hb3 ha2 hb1 hb2 hb3 ha3 hb1 hb2 hb3 hb1 hb2 hb3
  · linarith
  · linarith
  · linarith [h23_lo b (by linarith)]
  · linarith
  · linarith
  · exact le_rfl
  · exact h23_lo b (by linarith)
  · linarith
  · linarith
  · linarith
  · have hd : 2 / (b - 1) ≤ 2 / (a - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  · linarith [h23_hi a (by linarith) ha3]
  · linarith
  · linarith
  · linarith
  · exact hab

private theorem virtualValue_bimodal_eq_ironed_of_Icc_zero_one {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : virtualValue bimodal bimodalDensity z = bimodalIroned z := by
  rw [virtualValue, bimodalIroned, bimodal_real_Ioi hz0 (by linarith), bimodalDensity,
    Real.coe_toNNReal _ (bimodalDensityReal_pos z).le, bimodalDensityReal_of_le_one hz1]
  simp only [hz1, ↓reduceIte]
  ring

private theorem virtualValue_bimodal_eq_ironed_of_Ioc_two_three {z : ℝ} (hz2 : 2 < z)
    (hz3 : z ≤ 3) : virtualValue bimodal bimodalDensity z = bimodalIroned z := by
  have hz1 : ¬ z ≤ 1 := by linarith
  have hz2' : ¬ z ≤ 2 := by linarith
  have hzne : z - 1 ≠ 0 := by linarith
  rw [virtualValue, bimodalIroned, bimodal_real_Ioi (by linarith) hz3, bimodalDensity,
    Real.coe_toNNReal _ (bimodalDensityReal_pos z).le, bimodalDensityReal_of_two_le hz2.le]
  simp only [hz1, hz2', hz3, ↓reduceIte]
  field_simp
  ring

private theorem integrable_bimodalIroned : Integrable bimodalIroned bimodal := by
  refine Integrable.of_bound continuous_bimodalIroned.measurable.aestronglyMeasurable 3 ?_
  filter_upwards [hasValueDensity_bimodal.ae_mem] with z hz
  have hlo : -3 / 2 ≤ bimodalIroned z := by
    have h0 : bimodalIroned 0 = -3 / 2 := by unfold bimodalIroned; norm_num
    linarith [monotone_bimodalIroned hz.1]
  have hhi : bimodalIroned z ≤ 3 := by
    have h3 : bimodalIroned 3 = 3 := by unfold bimodalIroned; norm_num
    linarith [monotone_bimodalIroned hz.2]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, hhi⟩

private theorem setIntegral_Ioi_bimodalIroned {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) :
    ∫ z in Ioi v, bimodalIroned z ∂bimodal =
      if v ≤ 1 then ∫ z in Ioi v, virtualValue bimodal bimodalDensity z ∂bimodal
      else if v ≤ 2 then (1 / 2) * bimodal.real (Ioi v) + 1 / 6
      else ∫ z in Ioi v, virtualValue bimodal bimodalDensity z ∂bimodal := by
  have hge2 : ∀ w : ℝ, 2 ≤ w → w ≤ 3 →
      ∫ z in Ioi w, bimodalIroned z ∂bimodal =
        ∫ z in Ioi w, virtualValue bimodal bimodalDensity z ∂bimodal := fun w hw2 hw3 => by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hasValueDensity_bimodal.ae_mem] with z hz hzw
    exact (virtualValue_bimodal_eq_ironed_of_Ioc_two_three (hw2.trans_lt hzw) hz.2).symm
  have h2_val : ∫ z in Ioi (2 : ℝ), bimodalIroned z ∂bimodal = 2 / 9 := by
    rw [hge2 2 le_rfl (by norm_num),
      hasValueDensity_bimodal.setIntegral_Ioi_virtualValue_eq (by norm_num),
      bimodal_real_Ioi (by norm_num) (by norm_num)]
    norm_num
  have h12 : ∀ w : ℝ, 1 ≤ w → w ≤ 2 →
      ∫ z in Ioi w, bimodalIroned z ∂bimodal = (1 / 2) * bimodal.real (Ioi w) + 1 / 6 :=
    fun w hw1 hw2 => by
      have hunion : Ioi w = Ioc w 2 ∪ Ioi 2 := by
        ext z
        simp only [mem_Ioi, mem_union, mem_Ioc]
        constructor
        · intro h
          rcases le_or_gt z 2 with h2 | h2
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr h2
        · intro h
          exact h.elim (fun h1 => h1.1) (fun h2 => hw2.trans_lt h2)
      have hdisj : Disjoint (Ioc w 2) (Ioi 2) :=
        disjoint_left.2 fun z hz1 hz2 => not_lt.2 hz1.2 hz2
      have hIoc : ∫ z in Ioc w 2, bimodalIroned z ∂bimodal = (1 / 2) * bimodal.real (Ioc w 2) := by
        have hc : ∫ z in Ioc w 2, bimodalIroned z ∂bimodal =
            ∫ _ in Ioc w 2, (1 / 2 : ℝ) ∂bimodal := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
          have hz1 : ¬ z ≤ 1 := by linarith [hz.1]
          simp only [bimodalIroned, hz1, hz.2, ↓reduceIte]
        rw [hc, setIntegral_const, smul_eq_mul, mul_comm]
      have hmeas : bimodal.real (Ioi w) = bimodal.real (Ioc w 2) + bimodal.real (Ioi 2) := by
        conv_lhs => rw [hunion]
        exact measureReal_union hdisj measurableSet_Ioi
      have hm2 : bimodal.real (Ioi (2 : ℝ)) = 1 / 9 := by
        rw [bimodal_real_Ioi (by norm_num) (by norm_num)]
        norm_num
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj measurableSet_Ioi integrable_bimodalIroned.integrableOn
        integrable_bimodalIroned.integrableOn, hIoc, h2_val]
      linarith
  split_ifs with hv1 hv2
  · have h1_eq : ∫ z in Ioi (1 : ℝ), bimodalIroned z ∂bimodal =
        ∫ z in Ioi (1 : ℝ), virtualValue bimodal bimodalDensity z ∂bimodal := by
      rw [h12 1 le_rfl (by norm_num),
        hasValueDensity_bimodal.setIntegral_Ioi_virtualValue_eq (by norm_num),
        bimodal_real_Ioi (by norm_num) (by norm_num)]
      norm_num
    have hunion : Ioi v = Ioc v 1 ∪ Ioi 1 := by
      ext z
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro h
        rcases le_or_gt z 1 with h1 | h1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr h1
      · intro h
        exact h.elim (fun h1 => h1.1) (fun h1 => hv1.trans_lt h1)
    have hdisj : Disjoint (Ioc v 1) (Ioi 1) :=
      disjoint_left.2 fun z hz1 hz2 => not_lt.2 hz1.2 hz2
    have hIoc : ∫ z in Ioc v 1, bimodalIroned z ∂bimodal =
        ∫ z in Ioc v 1, virtualValue bimodal bimodalDensity z ∂bimodal :=
      setIntegral_congr_fun measurableSet_Ioc fun z hz =>
        (virtualValue_bimodal_eq_ironed_of_Icc_zero_one (hv0.trans hz.1.le) hz.2).symm
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi integrable_bimodalIroned.integrableOn
        integrable_bimodalIroned.integrableOn,
      setIntegral_union hdisj measurableSet_Ioi
        hasValueDensity_bimodal.integrable_virtualValue.integrableOn
        hasValueDensity_bimodal.integrable_virtualValue.integrableOn,
      hIoc, h1_eq]
  · exact h12 v (le_of_not_ge hv1) hv2
  · exact hge2 v (le_of_not_ge hv2) hv3

/-- **Continuous `IsIronedVirtualValue` witness:** `bimodalIroned` satisfies every field of
`IsIronedVirtualValue bimodal bimodalDensity 3` (including positive pooling on `[1, 2]`). -/
theorem isIronedVirtualValue_bimodal :
    IsIronedVirtualValue bimodal bimodalDensity 3 bimodalIroned where
  isFiniteMeasure := inferInstance
  integrable_virtualValue := hasValueDensity_bimodal.integrable_virtualValue
  measurable := continuous_bimodalIroned.measurable
  integrable := integrable_bimodalIroned
  monotoneOn := monotone_bimodalIroned.monotoneOn _
  setIntegral_Ioi_le v hv := by
    rw [setIntegral_Ioi_bimodalIroned hv.1 hv.2]
    split_ifs with hv1 hv2
    · exact le_rfl
    · rw [hasValueDensity_bimodal.setIntegral_Ioi_virtualValue_eq hv.1,
        bimodal_real_Ioi hv.1 hv.2]
      simp only [hv1, hv2, ↓reduceIte]
      have hfac : ((1 / 2) * (1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4) + 1 / 6) -
          v * (1 / 9 + (2 / 27) * (2 - v) + (4 / 27) * (2 - v) ^ 4) =
          (2 / 27) * (2 - v) ^ 2 * (v - 1) ^ 2 * (5 - 2 * v) := by ring
      have h5 : 0 ≤ 5 - 2 * v := by linarith
      have hnn : 0 ≤ (2 / 27) * (2 - v) ^ 2 * (v - 1) ^ 2 * (5 - 2 * v) := by positivity
      linarith
    · exact le_rfl
  integral_eq := by
    have h1 : ∫ z, virtualValue bimodal bimodalDensity z ∂bimodal =
        ∫ z in Ioi (0 : ℝ), virtualValue bimodal bimodalDensity z ∂bimodal := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae
        (hasValueDensity_bimodal.ae_pos.mono fun z hz => (indicator_of_mem hz _).symm)
    have h2 : ∫ z, bimodalIroned z ∂bimodal =
        ∫ z in Ioi (0 : ℝ), bimodalIroned z ∂bimodal := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae
        (hasValueDensity_bimodal.ae_pos.mono fun z hz => (indicator_of_mem hz _).symm)
    rw [h1, h2, setIntegral_Ioi_bimodalIroned le_rfl (by norm_num)]
    norm_num
  locallyConstant_of_lt v hv hlt := by
    rw [setIntegral_Ioi_bimodalIroned hv.1.le hv.2.le] at hlt
    have hv1 : ¬ v ≤ 1 := fun h1 => by simp only [h1, ↓reduceIte, lt_self_iff_false] at hlt
    have hv2 : v < 2 := by
      by_contra hge2
      have hge2' : 2 ≤ v := le_of_not_gt hge2
      rcases hge2'.eq_or_lt with rfl | hgt2
      · rw [hasValueDensity_bimodal.setIntegral_Ioi_virtualValue_eq (by norm_num),
          bimodal_real_Ioi (by norm_num) (by norm_num)] at hlt
        norm_num at hlt
      · have hn2 : ¬ v ≤ 2 := not_le.2 hgt2
        simp only [hv1, hn2, ↓reduceIte, lt_self_iff_false] at hlt
    have hv1' : 1 < v := lt_of_not_ge hv1
    refine ⟨min (v - 1) (2 - v), lt_min (by linarith) (by linarith), fun z _ hzv => ?_⟩
    rw [abs_lt] at hzv
    have hz1 : ¬ z ≤ 1 := by linarith [min_le_left (v - 1) (2 - v)]
    have hz2 : z ≤ 2 := by linarith [min_le_right (v - 1) (2 - v)]
    simp only [bimodalIroned, hz1, hz2, hv1, hv2.le, ↓reduceIte]

/-- Negative witness: the un-ironed virtual valuation fails `IsIronedVirtualValue`. -/
example : ¬ IsIronedVirtualValue bimodal bimodalDensity 3
    (virtualValue bimodal bimodalDensity) := by
  intro h
  have hle := h.monotoneOn (show (1 : ℝ) ∈ Ioc 0 3 by norm_num)
    (show (3 / 2 : ℝ) ∈ Ioc 0 3 by norm_num) (by norm_num)
  rw [virtualValue_bimodal_one, virtualValue_bimodal_three_halves] at hle
  norm_num at hle

/-- **Constructive continuous ironing pools strictly on `[1, 2]`:** the constructed
`ironedVirtualValue bimodal 3` agrees pointwise with `bimodalIroned` on `(0, 3)`, and in
particular takes the constant pooled value `1 / 2` across `[1, 2]` (strictly above
`φ(3/2) = 7/16`). -/
theorem ironedVirtualValue_bimodal_eq {v : ℝ} (hv : v ∈ Ioo 0 3) :
    ironedVirtualValue bimodal 3 v = bimodalIroned v :=
  isIronedVirtualValue_bimodal.eq_ironedVirtualValue_of_continuousAt hasValueDensity_bimodal
    (by norm_num) hv continuous_bimodalIroned.continuousAt

example :
    ironedVirtualValue bimodal 3 1 = 1 / 2 ∧
      ironedVirtualValue bimodal 3 (3 / 2) = 1 / 2 ∧
      ironedVirtualValue bimodal 3 2 = 1 / 2 ∧
      virtualValue bimodal bimodalDensity (3 / 2) < ironedVirtualValue bimodal 3 (3 / 2) := by
  rw [ironedVirtualValue_bimodal_eq (by norm_num),
    ironedVirtualValue_bimodal_eq (by norm_num),
    ironedVirtualValue_bimodal_eq (by norm_num), virtualValue_bimodal_three_halves]
  unfold bimodalIroned
  norm_num

/-- **Unconditional optimal irregular single-item auction witness (DSIC, IR, BIC, and interim IR):**
for 2 i.i.d. `bimodal` bidders, `myerson (Vickrey.ironedOptimalAllocation (fun _ => bimodal)
(fun _ => 3))` is DSIC, IR, BIC, and interim IR, and achieves at least the expected revenue of
`Vickrey.mechanism` (and every DSIC/IR or BIC/interim-IR single-item mechanism), with zero
caller-supplied `φBar`. -/
example :
    (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => bimodal) (fun _ => 3))).IsDSIC ∧
      (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => bimodal) (fun _ => 3))).IsIR ∧
      (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => bimodal)
        (fun _ => 3))).InterimOptimal (fun _ => bimodal) (fun _ => 3) (fun _ v => v) ∧
      (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => bimodal)
        (fun _ => 3))).IsInterimIR (fun _ => bimodal) (fun _ => 3) (fun _ v => v) ∧
      ∫ v, ∑ i, (Vickrey.mechanism (ι := Fin 2)).payment v i ∂Measure.pi (fun _ => bimodal) ≤
        ∫ v, ∑ i, (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => bimodal)
          (fun _ => 3))).payment v i ∂Measure.pi (fun _ => bimodal) :=
  ⟨Vickrey.myerson_ironedSellerReserve_isDSIC (fun _ => hasValueDensity_bimodal) 0,
    Vickrey.myerson_ironedSellerReserve_isIR _ _ 0,
    Vickrey.myerson_ironedSellerReserve_interimOptimal_id (fun _ => hasValueDensity_bimodal) 0,
    Vickrey.myerson_ironedSellerReserve_isInterimIR_id (fun _ => hasValueDensity_bimodal) 0,
    Vickrey.integral_sum_payment_le_ironed (fun _ => hasValueDensity_bimodal)
      mechanism_isDSIC mechanism_isIR
      (fun v _ => singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible v))
      measurable_allocation⟩

/-- **Monopoly sale price for irregular `bimodal`:** `opt(bimodal) = 3 / 4` (with single-buyer
revenue `3 / 8`), even though `bimodal` is irregular with a second mode at `v = 3`. -/
theorem isMonopolyPrice_bimodal : IsMonopolyPrice bimodal (3 / 4) := by
  have := hasValueDensity_bimodal.nullSingletonClass
  have h34 : (3 / 4 : ℝ) * bimodal.real (Ici (3 / 4)) = 3 / 8 := by
    rw [measureReal_congr (Ioi_ae_eq_Ici (μ := bimodal) (a := 3 / 4)).symm,
      bimodal_real_Ioi (by norm_num) (by norm_num)]
    norm_num
  refine ⟨inferInstance, by norm_num, fun p hp => ?_⟩
  rw [h34, measureReal_congr (Ioi_ae_eq_Ici (μ := bimodal) (a := p)).symm]
  rcases lt_or_ge 3 p with hp3 | hp3
  · rw [measureReal_def, hasValueDensity_bimodal.measure_Ioi_eq_zero hp3.le, ENNReal.toReal_zero,
      mul_zero]
    norm_num
  · rcases le_or_gt p 1 with hp1 | hp1
    · rw [bimodal_real_Ioi hp hp3]
      simp only [hp1, ↓reduceIte]
      nlinarith [sq_nonneg (p - 3 / 4)]
    · rcases le_or_gt p 2 with hp2 | hp2
      · have hle_iron := isIronedVirtualValue_bimodal.setIntegral_Ioi_le p ⟨hp, hp3⟩
        rw [hasValueDensity_bimodal.setIntegral_Ioi_virtualValue_eq hp,
          setIntegral_Ioi_bimodalIroned hp hp3] at hle_iron
        have hn1 : ¬ p ≤ 1 := not_le.2 hp1
        simp only [hn1, hp2, ↓reduceIte] at hle_iron
        have hmono : bimodal.real (Ioi p) ≤ bimodal.real (Ioi 1) :=
          measureReal_mono (Ioi_subset_Ioi hp1.le)
        have hm1 : bimodal.real (Ioi (1 : ℝ)) = 1 / 3 := by
          rw [bimodal_real_Ioi (by norm_num) (by norm_num)]
          norm_num
        linarith
      · have hmono : bimodal.real (Ioi p) ≤ bimodal.real (Ioi 2) :=
          measureReal_mono (Ioi_subset_Ioi hp2.le)
        have hm2 : bimodal.real (Ioi (2 : ℝ)) = 1 / 9 := by
          rw [bimodal_real_Ioi (by norm_num) (by norm_num)]
          norm_num
        nlinarith [measureReal_nonneg (μ := bimodal) (s := Ioi p)]

/-- **Theorem 13.18 witness without regularity:** for 2 i.i.d. `bimodal` bidders, offering fixed
monopoly price `3 / 4` (`postedPriceDigitalGoods (fun _ => 3 / 4)`) dominates offering price `1`
(and every DSIC, IR digital-goods mechanism). -/
example :
    ∫ v, ∑ i, (postedPriceDigitalGoods (fun _ : Fin 2 => (1 : ℝ))).payment v i
        ∂Measure.pi (fun _ => bimodal) ≤
      ∫ v, ∑ i, (postedPriceDigitalGoods (fun _ : Fin 2 => (3 / 4 : ℝ))).payment v i
        ∂Measure.pi (fun _ => bimodal) :=
  integral_sum_payment_le_postedPriceDigitalGoods (fun _ => hasValueDensity_bimodal.ae_mem)
    (fun _ => isMonopolyPrice_bimodal) (postedPriceDigitalGoods_isDSIC _)
    (postedPriceDigitalGoods_isIR _)
    (fun v _ => postedPriceDigitalGoods_mem_digitalGoodsFeasible _ v)
    (measurable_postedPriceDigitalGoods_allocation _)

/-! ### 3. Seller reservation value `v₀ = 1/3` (Exercise 13.1) -/

noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Regular monopoly price witness: `opt(U[0, 1]) = 1 / 2` via
`IsRegular.isMonopolyPrice_reservePrice`. -/
example : IsMonopolyPrice unif (1 / 2) := by
  simpa only [reservePrice_uniform] using
    isRegular_uniform.isMonopolyPrice_reservePrice hasValueDensity_uniform

/-- **Exercise 13.1 witness on `U[0, 1]` with seller value `v₀ = 1 / 3`:** the shifted virtual
reserve `φ⁻¹(1/3)` equals `2 / 3`, and `VA_{2/3}` dominates reserve-free Vickrey in expected seller
profit. -/
example :
    reservePrice (fun z => virtualValue unif (fun _ => 1) z - 1 / 3) = 2 / 3 ∧
      ∫ v : Fin 2 → ℝ, ((∑ i, Vickrey.mechanism.payment v i) -
          (1 / 3) * ∑ i, Vickrey.mechanism.allocation v i)
          ∂Measure.pi (fun _ => unif) ≤
        ∫ v : Fin 2 → ℝ,
          ((∑ i, max (reservePrice fun z => virtualValue unif (fun _ => 1) z - 1 / 3)
              (highestOtherBid v i) *
            reserveAllocation (fun z => virtualValue unif (fun _ => 1) z - 1 / 3) v i) -
          (1 / 3) * ∑ i, reserveAllocation (fun z => virtualValue unif (fun _ => 1) z - 1 / 3) v i)
          ∂Measure.pi (fun _ => unif) := by
  set φ₀ : ℝ → ℝ := fun z => virtualValue unif (fun _ => 1) z - 1 / 3
  have hmono : MonotoneOn φ₀ (Ioi 0) := fun a ha b hb hab =>
    sub_le_sub_right ((isRegular_uniform.strictMonoOn_Ioi hasValueDensity_uniform).monotoneOn
      ha hb hab) (1 / 3)
  have hthresh23 : IsReserveThreshold φ₀ (2 / 3) := by
    have hiff : ∀ v : ℝ, 0 ≤ v → (0 ≤ φ₀ v ↔ 2 / 3 ≤ v) := fun v hv => by
      rcases le_total v 1 with hv1 | hv1
      · dsimp only [φ₀]
        rw [virtualValue_uniform ⟨hv, hv1⟩]
        constructor <;> intro _ <;> linarith
      · dsimp only [φ₀]
        rw [hasValueDensity_uniform.virtualValue_eq_self hv1]
        constructor <;> intro _ <;> linarith
    exact ⟨by norm_num, fun v hv => (hiff v (by linarith)).2 hv.le,
      fun v hv0 hv => (hiff v hv0.le).1 hv⟩
  have hr : reservePrice φ₀ = 2 / 3 :=
    (isReserveThreshold_reservePrice hmono ⟨2, by norm_num, hthresh23.2.1 2 (by norm_num)⟩).unique
      hthresh23
  exact ⟨hr, Vickrey.integral_profit_le_sellerReserve (ι := Fin 2) hasValueDensity_uniform
    isRegular_uniform (by norm_num) mechanism_isDSIC mechanism_isIR
    (fun v _ => singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible v))
    measurable_allocation⟩

/-- **Unconditional irregular Exercise 13.1 witness on `bimodal` with seller value `v₀ = 1 / 3`:**
instantiating `Vickrey.integral_profit_le_ironed_sellerReserve` with zero caller-supplied `φBar`. -/
example :
    ∫ v, ((∑ i, (Vickrey.mechanism (ι := Fin 2)).payment v i) -
        (1 / 3) * ∑ i, (Vickrey.mechanism (ι := Fin 2)).allocation v i)
        ∂Measure.pi (fun _ => bimodal) ≤
      ∫ v, ((∑ i, (myerson (Vickrey.ironedSellerReserveAllocation
            (fun _ : Fin 2 => bimodal) (fun _ => 3) (1 / 3))).payment v i) -
        (1 / 3) * ∑ i, Vickrey.ironedSellerReserveAllocation
          (fun _ : Fin 2 => bimodal) (fun _ => 3) (1 / 3) v i)
        ∂Measure.pi (fun _ => bimodal) :=
  Vickrey.integral_profit_le_ironed_sellerReserve (fun _ => hasValueDensity_bimodal)
    (1 / 3) mechanism_isDSIC mechanism_isIR
    (fun v _ => singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible v))
    measurable_allocation

/-- **Strictly interim-IR (non-ex-post-IR) BIC witness:** adding the zero-mean opponent transfer
`b (1 - i) - 1 / 2` to 2-bidder `U[0, 1]` Vickrey preserves `InterimOptimal` and `IsInterimIR` while
violating ex-post `IsIR` at `![0, 1]`, and is directly bounded by
`Vickrey.InterimOptimal.integral_sum_payment_le_ironed`. -/
noncomputable def sidePaymentVickrey : Mechanism (Fin 2) where
  allocation := Vickrey.mechanism.allocation
  payment b i := Vickrey.mechanism.payment b i + (b (1 - i) - 1 / 2)

example :
    ¬ sidePaymentVickrey.IsIR ∧
      sidePaymentVickrey.InterimOptimal (fun _ => unif) (fun _ => 1) (fun _ v => v) ∧
      sidePaymentVickrey.IsInterimIR (fun _ => unif) (fun _ => 1) (fun _ v => v) ∧
      ∫ v, ∑ i, sidePaymentVickrey.payment v i ∂Measure.pi (fun _ => unif) ≤
        ∫ v, ∑ i, (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => unif)
          (fun _ => 1))).payment v i ∂Measure.pi (fun _ => unif) := by
  have hnotIR : ¬ sidePaymentVickrey.IsIR := by
    intro hIR
    have h0 := hIR 0 ![0, 1] (fun i => by fin_cases i <;> norm_num)
    have hpay0 : Vickrey.mechanism.payment (![0, 1] : Fin 2 → ℝ) 0 = 0 := by
      simp only [Vickrey.mechanism, Vickrey.allocation]
      have hnot : ¬ Wins (![0, 1] : Fin 2 → ℝ) 0 := fun hw => by
        have := (hw 1 (by decide)).1; norm_num at this
      simp [hnot]
    have hall0 : Vickrey.mechanism.allocation (![0, 1] : Fin 2 → ℝ) 0 = 0 := by
      simp only [Vickrey.mechanism, Vickrey.allocation]
      have hnot : ¬ Wins (![0, 1] : Fin 2 → ℝ) 0 := fun hw => by
        have := (hw 1 (by decide)).1; norm_num at this
      simp [hnot]
    simp only [Mechanism.utility, sidePaymentVickrey, hall0, hpay0, zero_add] at h0
    norm_num at h0
  have hint_id : ∫ x : ℝ, (x - 1 / 2) ∂unif = 0 := by
    rw [unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 : ∫ x in (0 : ℝ)..1, (x - 1 / 2) =
        (∫ x in (0 : ℝ)..1, x) - ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
        intervalIntegrable_const
    rw [h1, integral_id, intervalIntegral.integral_const]
    norm_num
  have hzero_side : ∀ (i : Fin 2) (z : ℝ),
      ∫ w : Fin 2 → ℝ, (Function.update w i z (1 - i) - 1 / 2) ∂Measure.pi (fun _ => unif) = 0 := by
    intro i z
    have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have hfun : (fun w : Fin 2 → ℝ => Function.update w i z (1 - i) - 1 / 2) =
        fun w => (fun x : ℝ => x - 1 / 2) (Function.eval (1 - i) w) :=
      funext fun w => by simp [Function.update_of_ne hne]
    rw [hfun]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 => unif) (1 - i)
    rw [← integral_map (f := fun x : ℝ => x - 1 / 2) hmp.measurable.aemeasurable
        (measurable_id.sub measurable_const).aestronglyMeasurable, hmp.map_eq]
    exact hint_id
  have hint_vpay : ∀ (i : Fin 2) (z : ℝ), 0 ≤ z →
      Integrable (fun w : Fin 2 → ℝ =>
        Vickrey.mechanism.payment (Function.update w i z) i) (Measure.pi fun _ => unif) := by
    intro i z hz
    have hupd_meas : Measurable fun w : Fin 2 → ℝ => Function.update w i z :=
      Measurable.of_eval fun j => by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using measurable_const
        · simpa only [Function.update_of_ne hji] using measurable_pi_apply j
    have hpay_meas : Measurable fun w : Fin 2 → ℝ =>
        Vickrey.mechanism.payment (Function.update w i z) i :=
      ((measurable_highestOtherBid i).mul (measurable_allocation i)).comp hupd_meas
    refine Integrable.of_bound hpay_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_box (fun _ : Fin 2 => hasValueDensity_uniform)] with w hw
    have hnn : 0 ≤ highestOtherBid (Function.update w i z) i := highestOtherBid_nonneg _ i
    have hle1 : highestOtherBid (Function.update w i z) i ≤ 1 :=
      highestOtherBid_le_iff.2 ⟨zero_le_one, fun j hj => by
        rw [Function.update_of_ne hj]; exact (hw j).2⟩
    change ‖highestOtherBid (Function.update w i z) i * allocation (Function.update w i z) i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    rcases (allocation_mem_singleItemFeasible (Function.update w i z)).1 i with h0 | h1
    · rw [h0, abs_zero, mul_zero]; exact zero_le_one
    · rw [h1, abs_one, mul_one]; exact hle1
  have hint_side : ∀ (i : Fin 2) (z : ℝ),
      Integrable (fun w : Fin 2 → ℝ =>
        Function.update w i z (1 - i) - 1 / 2) (Measure.pi fun _ => unif) := by
    intro i z
    have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have hfun : (fun w : Fin 2 → ℝ => Function.update w i z (1 - i) - 1 / 2) =
        fun w => w (1 - i) - 1 / 2 := funext fun w => by rw [Function.update_of_ne hne]
    rw [hfun]
    refine Integrable.of_bound
      ((measurable_pi_apply (1 - i)).sub measurable_const).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_box (fun _ : Fin 2 => hasValueDensity_uniform)] with w hw
    have h1 := hw (1 - i)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hinterim_eq : ∀ (i : Fin 2) (z : ℝ), 0 ≤ z →
      sidePaymentVickrey.interimPayment (fun _ => unif) (fun _ v => v) i z =
        Vickrey.mechanism.interimPayment (fun _ => unif) (fun _ v => v) i z := by
    intro i z hz
    simp only [Mechanism.interimPayment, sidePaymentVickrey]
    rw [integral_add (hint_vpay i z hz) (hint_side i z), hzero_side i z, add_zero]
  have hint_valloc : ∀ (i : Fin 2) (z : ℝ), 0 ≤ z →
      Integrable (fun w : Fin 2 → ℝ =>
        Vickrey.mechanism.allocation (Function.update w i z) i) (Measure.pi fun _ => unif) := by
    intro i z _
    have hupd_meas : Measurable fun w : Fin 2 → ℝ => Function.update w i z :=
      Measurable.of_eval fun j => by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using measurable_const
        · simpa only [Function.update_of_ne hji] using measurable_pi_apply j
    refine Integrable.of_bound ((measurable_allocation i).comp hupd_meas).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun w => ?_
    change ‖allocation (Function.update w i z) i‖ ≤ 1
    rcases (allocation_mem_singleItemFeasible (Function.update w i z)).1 i with h0 | h1
    · rw [h0, norm_zero]; exact zero_le_one
    · rw [h1, norm_one]
  have hv_bne : (Vickrey.mechanism (ι := Fin 2)).InterimOptimal (fun _ => unif) (fun _ => 1)
      (fun _ v => v) :=
    mechanism_isDSIC.interimOptimal_id (fun _ => hasValueDensity_uniform.ae_mem.mono fun _ h => h.1)
      hint_valloc hint_vpay
  have hv_iir : (Vickrey.mechanism (ι := Fin 2)).IsInterimIR (fun _ => unif) (fun _ => 1)
      (fun _ v => v) :=
    mechanism_isIR.isInterimIR_id (fun _ => hasValueDensity_uniform.ae_mem.mono fun _ h => h.1)
      (fun i v hv => hint_valloc i v hv.1) (fun i v hv => hint_vpay i v hv.1)
  have hs_bne : sidePaymentVickrey.InterimOptimal (fun _ => unif) (fun _ => 1) (fun _ v => v) := by
    intro i v hv
    refine ⟨hv.1, fun z hz => ?_⟩
    rw [hinterim_eq i z hz, hinterim_eq i v hv.1]
    exact (hv_bne i v hv).2 z hz
  have hs_iir : sidePaymentVickrey.IsInterimIR (fun _ => unif) (fun _ => 1) (fun _ v => v) :=
    ⟨fun i v hv => hint_valloc i v hv.1,
     fun i v hv => (hint_vpay i v hv.1).add (hint_side i v),
     fun i v hv => (hinterim_eq i v hv.1).symm ▸ hv_iir.utility_nonneg i v hv⟩
  have hs_pay_int : ∀ i : Fin 2, Integrable (fun v => sidePaymentVickrey.payment v i)
      (Measure.pi fun _ => unif) := by
    intro i
    have h1 : Integrable (fun v => Vickrey.mechanism.payment v i) (Measure.pi fun _ => unif) := by
      refine Integrable.of_bound
        ((measurable_highestOtherBid i).mul (measurable_allocation i)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_mem_box (fun _ : Fin 2 => hasValueDensity_uniform)] with w hw
      have hnn : 0 ≤ highestOtherBid w i := highestOtherBid_nonneg w i
      have hle1 : highestOtherBid w i ≤ 1 :=
        highestOtherBid_le_iff.2 ⟨zero_le_one, fun j _ => (hw j).2⟩
      change ‖highestOtherBid w i * allocation w i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      rcases (allocation_mem_singleItemFeasible w).1 i with h0 | h1
      · rw [h0, abs_zero, mul_zero]; exact zero_le_one
      · rw [h1, abs_one, mul_one]; exact hle1
    have h2 : Integrable (fun v : Fin 2 → ℝ => v (1 - i) - 1 / 2) (Measure.pi fun _ => unif) := by
      refine Integrable.of_bound
        ((measurable_pi_apply (1 - i)).sub measurable_const).aestronglyMeasurable 1 ?_
      filter_upwards [ae_mem_box (fun _ : Fin 2 => hasValueDensity_uniform)] with w hw
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hw (1 - i)).1], by linarith [(hw (1 - i)).2]⟩
    exact h1.add h2
  exact ⟨hnotIR, hs_bne, hs_iir,
    Vickrey.InterimOptimal.integral_sum_payment_le_ironed (fun _ => hasValueDensity_uniform)
      hs_bne hs_iir
      (fun b _ => singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible b))
      hs_pay_int measurable_allocation⟩

/-- Strictly randomized single-item mechanism for `1` bidder allocating with probability `1 / 2`
at zero payment: excluded from deterministic `Vickrey.singleItemFeasible` yet admitted by the
probability simplex `Vickrey.singleItemSimplex`. -/
noncomputable def halfLottery : Mechanism (Fin 1) where
  allocation _ _ := 1 / 2
  payment _ _ := 0

/-- **Randomized-comparator witness (`halfLottery`):** confirms that the `1`-bidder lottery
allocating with probability `1 / 2` at zero payment lies outside `Vickrey.singleItemFeasible`,
lies in `Vickrey.singleItemSimplex`, satisfies DSIC, IR, Bayes–Nash (`β = id`), and interim IR on
`U[0, 1]`, and is directly bounded by the DSIC, BIC, and seller-reserve single-item optimality
theorems. -/
example :
    halfLottery.allocation 0 ∉ Vickrey.singleItemFeasible ∧
      (∀ b, 0 ≤ b → halfLottery.allocation b ∈ Vickrey.singleItemSimplex) ∧
      halfLottery.IsDSIC ∧ halfLottery.IsIR ∧
      halfLottery.InterimOptimal (fun _ => unif) (fun _ => 1) (fun _ v => v) ∧
      halfLottery.IsInterimIR (fun _ => unif) (fun _ => 1) (fun _ v => v) ∧
      (∫ v, ∑ i, halfLottery.payment v i ∂Measure.pi (fun _ => unif) ≤
        ∫ v, ∑ i, (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 1 => unif)
          (fun _ => 1))).payment v i ∂Measure.pi (fun _ => unif)) ∧
      (∫ v, ((∑ i, halfLottery.payment v i) - (1 / 3) * ∑ i, halfLottery.allocation v i)
          ∂Measure.pi (fun _ => unif) ≤
        ∫ v, ((∑ i, (myerson (Vickrey.ironedSellerReserveAllocation (fun _ : Fin 1 => unif)
              (fun _ => 1) (1 / 3))).payment v i) -
          (1 / 3) * ∑ i, Vickrey.ironedSellerReserveAllocation (fun _ : Fin 1 => unif)
            (fun _ => 1) (1 / 3) v i) ∂Measure.pi (fun _ => unif)) ∧
      (∫ v, ((∑ i, halfLottery.payment v i) - (1 / 3) * ∑ i, halfLottery.allocation v i)
          ∂Measure.pi (fun _ => unif) ≤
        ∫ v : Fin 1 → ℝ, ((∑ i, max
            (reservePrice fun z => virtualValue unif (fun _ => 1) z - 1 / 3)
            (highestOtherBid v i) *
          reserveAllocation (fun z => virtualValue unif (fun _ => 1) z - 1 / 3) v i) -
          (1 / 3) * ∑ i, reserveAllocation (fun z => virtualValue unif (fun _ => 1) z - 1 / 3) v i)
          ∂Measure.pi (fun _ => unif)) := by
  have hnot_det : halfLottery.allocation 0 ∉ Vickrey.singleItemFeasible := fun h => by
    rcases h.1 0 with h0 | h1
    · norm_num [halfLottery] at h0
    · norm_num [halfLottery] at h1
  have hsimplex : ∀ b, 0 ≤ b → halfLottery.allocation b ∈ Vickrey.singleItemSimplex :=
    fun _ _ => ⟨fun _ => by norm_num [halfLottery], by simp [halfLottery]; norm_num⟩
  have hdsic : halfLottery.IsDSIC := fun _ _ _ _ _ => le_rfl
  have hir : halfLottery.IsIR := fun i b hb => by
    simp only [halfLottery, Mechanism.utility, sub_zero]
    exact mul_nonneg (hb i) (by norm_num)
  have hbn : halfLottery.InterimOptimal (fun _ => unif) (fun _ => 1) (fun _ v => v) :=
    fun _ _ hv => ⟨hv.1, fun _ _ => le_rfl⟩
  have hiir : halfLottery.IsInterimIR (fun _ => unif) (fun _ => 1) (fun _ v => v) :=
    ⟨fun _ _ _ => integrable_const _, fun _ _ _ => integrable_zero _ _ _, fun _ _ hv => by
      simp only [Mechanism.interimAllocation, Mechanism.interimPayment, halfLottery,
        integral_zero, sub_zero]
      exact mul_nonneg hv.1 (integral_nonneg fun _ => by norm_num)⟩
  have hpay_int : ∀ i : Fin 1, Integrable (fun v : Fin 1 → ℝ => halfLottery.payment v i)
      (Measure.pi fun _ => unif) := fun _ => integrable_zero _ _ _
  have hm : ∀ i : Fin 1, Measurable fun v : Fin 1 → ℝ => halfLottery.allocation v i :=
    fun _ => measurable_const
  exact ⟨hnot_det, hsimplex, hdsic, hir, hbn, hiir,
    Vickrey.InterimOptimal.integral_sum_payment_le_ironed (fun _ => hasValueDensity_uniform)
      hbn hiir hsimplex hpay_int hm,
    Vickrey.InterimOptimal.integral_profit_le_ironed_sellerReserve
      (fun _ => hasValueDensity_uniform) (1 / 3) hbn hiir hsimplex hpay_int hm,
    Vickrey.integral_profit_le_sellerReserve (ι := Fin 1) hasValueDensity_uniform
      isRegular_uniform (by norm_num) hdsic hir hsimplex hm⟩

/-! ### 4. Empirical Myerson: `DOP` (Example 13.23) and single-item `EM` (Exercise 13.4) -/

/-- **Example 13.23 client check (`k = 10` of `dopBadBids`):** `DOP` is DSIC and IR, optimal
single-price revenue on `dopBadBids 10` (`10` bids at `$10` and `90` bids at `$1`) is `100`, and
`DOP` total revenue is `10`. -/
example :
    (dopMechanism (ι := Fin (10 ^ 2))).IsDSIC ∧
      (dopMechanism (ι := Fin (10 ^ 2))).IsIR ∧
      empiricalSinglePriceRevenue Finset.univ (dopBadBids 10)
        (empiricalMonopolyPriceOn Finset.univ (dopBadBids 10)) = 100 ∧
      ∑ i : Fin (10 ^ 2), dopMechanism.payment (dopBadBids 10) i = 10 :=
  ⟨dopMechanism_isDSIC, dopMechanism_isIR,
    by rw [empiricalSinglePriceRevenue_dopBadBids_opt (by decide)]; norm_num,
    by rw [dopMechanism_sum_payment_dopBadBids (by decide)]; norm_num⟩

/-- **Exercise 13.4 client check on `n = 3` (strict winner `![10, 1, 8]` and exact tie
`![8, 8, 2]`):** `empiricalSingleItemMechanism` matches `Vickrey.mechanism` in allocation and
payment, awarding the item to bidder `0` at price `8` in both cases. -/
example :
    empiricalSingleItemMechanism.allocation ![(10 : ℝ), 1, 8] = ![1, 0, 0] ∧
      empiricalSingleItemMechanism.payment ![(10 : ℝ), 1, 8] = ![8, 0, 0] ∧
      empiricalSingleItemMechanism.allocation ![(8 : ℝ), 8, 2] = ![1, 0, 0] ∧
      empiricalSingleItemMechanism.payment ![(8 : ℝ), 8, 2] = ![8, 0, 0] := by
  have hb1 : (0 : Fin 3 → ℝ) ≤ ![(10 : ℝ), 1, 8] := fun i => by fin_cases i <;> norm_num
  have hb2 : (0 : Fin 3 → ℝ) ≤ ![(8 : ℝ), 8, 2] := fun i => by fin_cases i <;> norm_num
  rw [empiricalSingleItemMechanism_allocation hb1, empiricalSingleItemMechanism_payment hb1,
    empiricalSingleItemMechanism_allocation hb2, empiricalSingleItemMechanism_payment hb2]
  have hw1 : Wins ![(10 : ℝ), 1, 8] 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · norm_num
    · norm_num
  have hw2 : Wins ![(8 : ℝ), 8, 2] 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨by norm_num, fun hlt => absurd hlt (by decide)⟩
    · exact ⟨by norm_num, fun hlt => absurd hlt (by decide)⟩
  have halloc1 : Vickrey.mechanism.allocation ![(10 : ℝ), 1, 8] = ![1, 0, 0] := by
    ext i
    fin_cases i
    · exact allocation_eq_one_iff.2 hw1
    · exact allocation_eq_zero_iff.2 fun h => absurd (h.unique hw1) (by decide)
    · exact allocation_eq_zero_iff.2 fun h => absurd (h.unique hw1) (by decide)
  have halloc2 : Vickrey.mechanism.allocation ![(8 : ℝ), 8, 2] = ![1, 0, 0] := by
    ext i
    fin_cases i
    · exact allocation_eq_one_iff.2 hw2
    · exact allocation_eq_zero_iff.2 fun h => absurd (h.unique hw2) (by decide)
    · exact allocation_eq_zero_iff.2 fun h => absurd (h.unique hw2) (by decide)
  have hhob1 : highestOtherBid ![(10 : ℝ), 1, 8] 0 = 8 := by
    refine le_antisymm (highestOtherBid_le_iff.2 ⟨by norm_num, fun j hj => ?_⟩) ?_
    · fin_cases j
      · exact absurd rfl hj
      · norm_num
      · norm_num
    · exact le_of_eq_of_le (by norm_num)
        (le_highestOtherBid (b := ![(10 : ℝ), 1, 8]) (i := 0) (j := 2) (by decide))
  have hhob2 : highestOtherBid ![(8 : ℝ), 8, 2] 0 = 8 := by
    refine le_antisymm (highestOtherBid_le_iff.2 ⟨by norm_num, fun j hj => ?_⟩) ?_
    · fin_cases j
      · exact absurd rfl hj
      · norm_num
      · norm_num
    · exact le_of_eq_of_le (by norm_num)
        (le_highestOtherBid (b := ![(8 : ℝ), 8, 2]) (i := 0) (j := 1) (by decide))
  refine ⟨halloc1, ?_, halloc2, ?_⟩
  · ext i
    change highestOtherBid ![(10 : ℝ), 1, 8] i *
      Vickrey.mechanism.allocation ![(10 : ℝ), 1, 8] i = (![8, 0, 0] : Fin 3 → ℝ) i
    rw [halloc1]
    fin_cases i
    all_goals simp [hhob1]
  · ext i
    change highestOtherBid ![(8 : ℝ), 8, 2] i *
      Vickrey.mechanism.allocation ![(8 : ℝ), 8, 2] i = (![8, 0, 0] : Fin 3 → ℝ) i
    rw [halloc2]
    fin_cases i
    all_goals simp [hhob2]

/-- **Concrete `DiscretePrior.ironedVirtualBid` evaluation on `discreteNegPool`**: evaluates
`discreteNegPool.ironedVirtualBid` at all support points (`2`, `3`, `10`, pooled at `-2/3` and top
point `10`), at an interior point `5 < 10`, and above the top support at `12`. -/
example :
    discreteNegPool.ironedVirtualBid 2 = -2 / 3 ∧
      discreteNegPool.ironedVirtualBid 3 = -2 / 3 ∧
      discreteNegPool.ironedVirtualBid 10 = 10 ∧
      discreteNegPool.ironedVirtualBid 5 < 10 ∧
      discreteNegPool.ironedVirtualBid 12 = 12 := by
  have his : IsDiscreteIronedVirtualValue discreteNegPool ![-2 / 3, -2 / 3, 10] := by
    have hvv : discreteNegPool.virtualValue = ![1, -4, 10] := by
      ext k
      fin_cases k
      · change discreteNegPool.virtualValue (0 : Fin 2).castSucc = 1
        rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
        norm_num [discreteNegPool]
      · change discreteNegPool.virtualValue (1 : Fin 2).castSucc = -4
        rw [DiscretePrior.virtualValue_castSucc, Finset.sum_filter, Fin.sum_univ_three]
        norm_num [discreteNegPool]
      · change discreteNegPool.virtualValue (Fin.last 2) = 10
        rw [DiscretePrior.virtualValue_last]
        rfl
    refine ⟨fun i j hij => by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num,
      fun k => ?_, ?_, fun i hlt => ?_⟩
    · rw [hvv]
      fin_cases k
      all_goals
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num [discreteNegPool]
    · rw [hvv, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [discreteNegPool]
    · fin_cases i
      · rfl
      · exfalso
        rw [hvv, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
          Fin.sum_univ_three] at hlt
        norm_num [discreteNegPool] at hlt
  have heq : discreteNegPool.ironedVirtualValue = ![-2 / 3, -2 / 3, 10] :=
    his.eq_ironedVirtualValue.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change discreteNegPool.ironedVirtualBid (discreteNegPool.val 0) = -2 / 3
    rw [discreteNegPool.ironedVirtualBid_val, heq]
    rfl
  · change discreteNegPool.ironedVirtualBid (discreteNegPool.val 1) = -2 / 3
    rw [discreteNegPool.ironedVirtualBid_val, heq]
    rfl
  · change discreteNegPool.ironedVirtualBid (discreteNegPool.val (Fin.last 2)) = 10
    rw [discreteNegPool.ironedVirtualBid_val, heq]
    rfl
  · exact discreteNegPool.ironedVirtualBid_lt_last_of_lt (z := 5) (by norm_num [discreteNegPool])
  · have htop12 : discreteNegPool.val (Fin.last 2) < 12 := by norm_num [discreteNegPool]
    rw [DiscretePrior.ironedVirtualBid]
    exact ite_eq_left htop12

/-- Opponent empirical support, uniform probabilities, and raw virtual valuations `![-1, -6, 10]`
of `![10, 1, 2, 10]` for bidder `0`. -/
private theorem empiricalPrior_ex13_4_data
    (hne : (Finset.univ.erase (0 : Fin 4)).Nonempty)
    (hb : ∀ j ∈ Finset.univ.erase (0 : Fin 4), 0 ≤ ![(10 : ℝ), 1, 2, 10] j) :
    let b : Fin 4 → ℝ := ![(10 : ℝ), 1, 2, 10]
    let D := empiricalDiscretePrior b 0 hne hb
    ∃ hcard : ((Finset.univ.erase (0 : Fin 4)).image b).card - 1 + 1 = 3,
      let e : Fin 3 ≃o Fin (((Finset.univ.erase (0 : Fin 4)).image b).card - 1 + 1) :=
        Fin.castOrderIso hcard.symm
      D.val ∘ e = ![1, 2, 10] ∧
        D.prob ∘ e = ![1 / 3, 1 / 3, 1 / 3] ∧
        D.virtualValue ∘ e = ![-1, -6, 10] := by
  let b : Fin 4 → ℝ := ![(10 : ℝ), 1, 2, 10]
  have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have himg : (Finset.univ.erase (0 : Fin 4)).image b = ({1, 2, 10} : Finset ℝ) := by
    rw [herase, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    rfl
  have hS3 : ((Finset.univ.erase (0 : Fin 4)).image b).card = 3 := by
    rw [himg, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  refine ⟨by rw [hS3], ?_⟩
  let D := empiricalDiscretePrior b 0 hne hb
  let e : Fin 3 ≃o Fin (((Finset.univ.erase (0 : Fin 4)).image b).card - 1 + 1) :=
    Fin.castOrderIso (by rw [hS3])
  have hmem : ∀ r : Fin 3, D.val (e r) = 1 ∨ D.val (e r) = 2 ∨ D.val (e r) = 10 := fun r => by
    have h1 : D.val (e r) ∈ (Finset.univ.erase (0 : Fin 4)).image b := by
      rw [empiricalDiscretePrior_val]
      exact Finset.orderEmbOfFin_mem _ _ _
    simpa [himg] using h1
  have h01 := D.strictMono (e.strictMono (by decide : (0 : Fin 3) < 1))
  have h12 := D.strictMono (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hval : D.val ∘ e = ![1, 2, 10] := by
    rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem 1 with h1 | h1 | h1 <;>
      rcases hmem 2 with h2 | h2 | h2 <;> try linarith
    ext r
    fin_cases r
    all_goals simp [h0, h1, h2]
  have hv : ∀ k : Fin 3, D.val (e k) = ![1, 2, 10] k := fun k => congrFun hval k
  have hprob : D.prob ∘ e = ![1 / 3, 1 / 3, 1 / 3] := by
    have hcard_e : (Finset.univ.erase (0 : Fin 4)).card = 3 := by decide
    have hflt : ∀ r : Fin 3,
        ((Finset.univ.erase (0 : Fin 4)).filter fun j => b j = D.val (e r)).card = 1 :=
      fun r => by
        have hset : ((Finset.univ.erase (0 : Fin 4)).filter fun j => b j = D.val (e r)) =
            {⟨r.val + 1, by omega⟩} := by
          ext j
          fin_cases r <;> fin_cases j <;> norm_num [b, hv 0, hv 1, hv 2]
        rw [hset, Finset.card_singleton]
    ext r
    change D.prob (e r) = _
    rw [empiricalDiscretePrior_prob, hcard_e, hflt r]
    fin_cases r <;> norm_num
  have hp : ∀ k : Fin 3, D.prob (e k) = 1 / 3 := fun k => by
    have hk := congrFun hprob k
    fin_cases k
    all_goals simpa using hk
  let i₀ : Fin (((Finset.univ.erase (0 : Fin 4)).image b).card - 1) := ⟨0, by omega⟩
  let i₁ : Fin (((Finset.univ.erase (0 : Fin 4)).image b).card - 1) := ⟨1, by omega⟩
  have hi₁_succ : i₁.succ = e 2 := by
    ext
    simp [e, i₁]
  have he2_last : e 2 = Fin.last _ := by
    ext
    simp [e, hS3]
  refine ⟨hval, hprob, ?_⟩
  ext r
  fin_cases r
  · change D.virtualValue (e 0) = -1
    rw [show e 0 = i₀.castSucc from rfl, DiscretePrior.virtualValue_castSucc,
      show i₀.succ = e 1 from rfl, show i₀.castSucc = e 0 from rfl,
      Finset.sum_filter, ← e.toEquiv.sum_comp]
    simp only [Fin.sum_univ_three]
    norm_num [hv 0, hv 1, hp 0, hp 1, hp 2]
  · change D.virtualValue (e 1) = -6
    rw [show e 1 = i₁.castSucc from rfl, DiscretePrior.virtualValue_castSucc,
      hi₁_succ, show i₁.castSucc = e 1 from rfl,
      Finset.sum_filter, ← e.toEquiv.sum_comp]
    simp only [Fin.sum_univ_three]
    norm_num [hv 1, hv 2, hp 0, hp 1, hp 2]
  · change D.virtualValue (e 2) = 10
    rw [he2_last, DiscretePrior.virtualValue_last, ← he2_last]
    exact hv 2

/-- **Irregular `n = 4` empirical prior `F_{b₋₀}` evaluation (`![10, 1, 2, 10]`)**: evaluates
bidder `0`'s uniform opponent empirical prior explicitly (`val = ![1, 2, 10]`,
`prob = ![1/3, 1/3, 1/3]`, raw virtual values `![-1, -6, 10]`, discrete ironed virtual values
`![-7/2, -7/2, 10]`). -/
example :
    ∃ (hne : (Finset.univ.erase (0 : Fin 4)).Nonempty)
      (hb : ∀ j ∈ Finset.univ.erase (0 : Fin 4), 0 ≤ ![(10 : ℝ), 1, 2, 10] j)
      (hcard : ((Finset.univ.erase (0 : Fin 4)).image ![(10 : ℝ), 1, 2, 10]).card - 1 + 1 = 3),
      let D := empiricalDiscretePrior ![(10 : ℝ), 1, 2, 10] 0 hne hb
      let e : Fin 3 ≃o Fin _ := Fin.castOrderIso hcard.symm
      D.val ∘ e = ![1, 2, 10] ∧
        D.prob ∘ e = ![1 / 3, 1 / 3, 1 / 3] ∧
        D.virtualValue ∘ e = ![-1, -6, 10] ∧
        D.ironedVirtualValue ∘ e = ![-7 / 2, -7 / 2, 10] := by
  let b : Fin 4 → ℝ := ![(10 : ℝ), 1, 2, 10]
  have hne : (Finset.univ.erase (0 : Fin 4)).Nonempty := ⟨1, by decide⟩
  have hb : ∀ j ∈ Finset.univ.erase (0 : Fin 4), 0 ≤ b j :=
    fun j _ => by fin_cases j <;> norm_num [b]
  obtain ⟨hcard, hval, hprob, hvv⟩ := empiricalPrior_ex13_4_data hne hb
  refine ⟨hne, hb, hcard, hval, hprob, hvv, ?_⟩
  let D := empiricalDiscretePrior b 0 hne hb
  let e : Fin 3 ≃o Fin _ := Fin.castOrderIso hcard.symm
  have hp : ∀ k : Fin 3, D.prob (e k) = 1 / 3 := fun k => by
    have hk := congrFun hprob k
    fin_cases k
    all_goals simpa [D, e] using hk
  have hv_arr : ∀ k : Fin 3, D.virtualValue (e k) = ![-1, -6, 10] k := fun k => congrFun hvv k
  have his : IsDiscreteIronedVirtualValue D (![-7 / 2, -7 / 2, 10] ∘ e.symm) := by
    have hsum_e : ∀ (f : Fin _ → ℝ) (k : Fin _),
        (∑ j with k ≤ j, f j) = ∑ r : Fin 3, if e.symm k ≤ r then f (e r) else 0 := by
      intro f k
      rw [Finset.sum_filter, ← e.toEquiv.sum_comp]
      exact Finset.sum_congr rfl fun r _ => by simp [OrderIso.symm_apply_le]
    have hmono : Monotone (![-7 / 2, -7 / 2, 10] : Fin 3 → ℝ) := fun a c hac => by
      fin_cases a <;> fin_cases c <;> (try exact absurd hac (by decide)) <;> norm_num
    refine ⟨fun i j hij => hmono (e.symm.monotone hij), fun k => ?_, ?_, fun i hlt => ?_⟩
    · obtain ⟨r, rfl⟩ := e.surjective k
      rw [hsum_e _ (e r), hsum_e _ (e r)]
      fin_cases r
      all_goals
        simp only [Function.comp_apply, e.symm_apply_apply, Fin.sum_univ_three]
        norm_num [hp 0, hp 1, hp 2, hv_arr 0, hv_arr 1, hv_arr 2]
    · rw [← e.toEquiv.sum_comp, ← e.toEquiv.sum_comp]
      simp only [Function.comp_apply, Fin.sum_univ_three]
      norm_num [hp 0, hp 1, hp 2, hv_arr 0, hv_arr 1, hv_arr 2]
    · rw [hsum_e _ i.succ, hsum_e _ i.succ] at hlt
      rcases i with ⟨_ | _ | n, hi⟩
      · rfl
      · exfalso
        have hsi : e.symm (Fin.succ ⟨1, hi⟩) = 2 := by
          ext
          rfl
        simp only [Function.comp_apply, e.symm_apply_apply, hsi, Fin.sum_univ_three] at hlt
        norm_num [hp 0, hp 1, hp 2, hv_arr 2] at hlt
      · exfalso
        dsimp only [b] at hi
        omega
  exact funext fun r => by simpa [D, e] using congrFun his.eq_ironedVirtualValue.symm (e r)

/-- **Top-point invariance check on `![10, 1, 2, 10]`**: verifies `F_{b₋₀}` top-point invariance
at bid `10` (`ironedVirtualBid 10 = 10`, `ironedVirtualBid 5 < 10`), `empiricalSingleItemAlloc`,
and `empiricalSingleItemMechanism.payment` on the tied top bid `10`. -/
example :
    ∃ (hne : (Finset.univ.erase (0 : Fin 4)).Nonempty)
      (hb : ∀ j ∈ Finset.univ.erase (0 : Fin 4), 0 ≤ ![(10 : ℝ), 1, 2, 10] j),
      (empiricalDiscretePrior ![(10 : ℝ), 1, 2, 10] 0 hne hb).ironedVirtualBid 10 = 10 ∧
      (empiricalDiscretePrior ![(10 : ℝ), 1, 2, 10] 0 hne hb).ironedVirtualBid 5 < 10 ∧
      empiricalSingleItemAlloc ![(10 : ℝ), 1, 2, 10] 0 = 1 ∧
      empiricalSingleItemAlloc ![(10 : ℝ), 1, 2, 10] 3 = 0 ∧
      empiricalSingleItemMechanism.payment ![(10 : ℝ), 1, 2, 10] 0 = 10 := by
  let b : Fin 4 → ℝ := ![(10 : ℝ), 1, 2, 10]
  have hne : (Finset.univ.erase (0 : Fin 4)).Nonempty := ⟨1, by decide⟩
  have hb : ∀ j ∈ Finset.univ.erase (0 : Fin 4), 0 ≤ b j :=
    fun j _ => by fin_cases j <;> norm_num [b]
  obtain ⟨hcard, hval, _⟩ := empiricalPrior_ex13_4_data hne hb
  let D := empiricalDiscretePrior b 0 hne hb
  let e : Fin 3 ≃o Fin _ := Fin.castOrderIso hcard.symm
  have he2_last : Fin.last _ = e 2 := by
    ext
    simp only [e, Fin.val_last, Fin.castOrderIso_apply, Fin.val_cast]
    omega
  have hv2 : D.val (Fin.last _) = 10 := by
    rw [he2_last]
    exact congrFun hval 2
  have hb0 : (0 : Fin 4 → ℝ) ≤ b := fun i => by fin_cases i <;> norm_num [b]
  have halloc := empiricalSingleItemMechanism_allocation hb0
  have hpay := empiricalSingleItemMechanism_payment hb0
  have hw0 : Wins b 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨by norm_num [b], fun hlt => absurd hlt (by decide)⟩
    · exact ⟨by norm_num [b], fun hlt => absurd hlt (by decide)⟩
    · exact ⟨by norm_num [b], fun hlt => absurd hlt (by decide)⟩
  have hnw3 : ¬ Wins b 3 := fun h => by
    have := (h 0 (by decide)).2 (by decide)
    norm_num [b] at this
  have hhigh0 : highestOtherBid b 0 = 10 := by
    refine le_antisymm (highestOtherBid_le_iff.2 ⟨by norm_num, fun j _ => by
      fin_cases j <;> norm_num [b]⟩) ?_
    simpa [b] using le_highestOtherBid (b := b) (i := 0) (j := 3) (by decide)
  refine ⟨hne, hb, ?_, ?_, ?_, ?_, ?_⟩
  · change D.ironedVirtualBid 10 = 10
    conv_lhs =>
      arg 2
      rw [← hv2]
    rw [D.ironedVirtualBid_val,
      D.isDiscreteIronedVirtualValue_ironedVirtualValue.last_eq_and_lt.1, hv2]
  · change D.ironedVirtualBid 5 < 10
    conv_rhs =>
      rw [← hv2]
    refine D.ironedVirtualBid_lt_last_of_lt (z := 5) ?_
    rw [hv2]
    norm_num
  · simpa [empiricalSingleItemMechanism, criticalBidMechanism, Vickrey.mechanism,
      Vickrey.allocation, hw0] using congrFun halloc 0
  · simpa [empiricalSingleItemMechanism, criticalBidMechanism, Vickrey.mechanism,
      Vickrey.allocation, hnw3] using congrFun halloc 3
  · simpa [Vickrey.mechanism, Vickrey.allocation, hw0, hhigh0] using congrFun hpay 0

end CslibFrontierTests.GameTheory.IronedMyerson
