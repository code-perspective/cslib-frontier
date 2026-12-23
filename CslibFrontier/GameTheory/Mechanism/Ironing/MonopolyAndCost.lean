/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.OptimalAuction
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.GameTheory.Mechanism.Ironing.Continuous
import CslibFrontier.Tactic.SumRing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Necessity of monotone virtual valuations, seller costs, and monopoly pricing

Three structural results around Myerson's optimal auction theory ([Myerson1981];
[HartlineKarlin2007]): necessity of monotone virtual valuations (Lemma 13.12), seller production
costs and reservation value `v₀ ≥ 0` (Theorem 13.10 and Exercise 13.1), and monopoly pricing
`opt(F)` / optimal Bayesian digital goods without regularity (Definition 13.17 and Theorem 13.18).

## Main definitions

* `SingleParameter.digitalGoodsFeasible`, `SingleParameter.IsMonopolyPrice`,
  `SingleParameter.postedPriceDigitalGoods`: digital-goods feasibility `[0, 1]^ι`, monopoly sale
  price `opt(F)`, and posted-price digital goods mechanism.

## Main results

* `SingleParameter.isMonotone_virtualSurplusMaximizer_iff`,
  `SingleParameter.not_isImplementable_of_isVirtualWelfareMaximizing`,
  `SingleParameter.not_isImplementable_iid_of_virtualValue_gt`: necessity of monotone virtual
  valuations ([HartlineKarlin2007], Lemma 13.12).
* `SingleParameter.Mechanism.IsDSIC.integral_profit_eq_virtualSurplus_sub_cost`,
  `SingleParameter.Mechanism.IsDSIC.integral_profit_le_virtualSurplus_sub_cost`,
  `SingleParameter.Vickrey.integral_profit_le_sellerReserve`: expected seller profit with
  production costs and optimal single-item reserve auction.
* `SingleParameter.IsRegular.isMonopolyPrice_reservePrice`,
  `SingleParameter.integral_sum_payment_le_postedPriceDigitalGoods`: optimal Bayesian digital goods
  via monopoly pricing without regularity ([HartlineKarlin2007], Theorem 13.18).

## References

* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter

/-! ### Necessity of monotone virtual valuations (Lemma 13.12) -/

/-- Feasible allocations in a single-parameter digital goods auction ([HartlineKarlin2007],
Example 13.2, p. 332): each bidder independently receives an allocation in `[0, 1]`. -/
@[expose] def digitalGoodsFeasible {ι : Type*} : Set (ι → ℝ) :=
  {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}

/-- **Truthfulness of virtual-surplus maximization across seller-cost environments**
([HartlineKarlin2007], Lemma 13.12, p. 337): maximizing `∑ᵢ (φᵢ(bᵢ) − c₀) yᵢ` over `[0, 1]^ι`
admits a monotone maximizer for every `c₀ ∈ ℝ` iff every `φᵢ` is monotone on `[0, ∞)`. -/
theorem isMonotone_virtualSurplusMaximizer_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ → ℝ) :
    (∀ c₀ : ℝ, ∃ x : (ι → ℝ) → ι → ℝ,
      IsVirtualWelfareMaximizing (fun i v => φ i v - c₀) digitalGoodsFeasible x ∧
        IsMonotone x) ↔
      ∀ i, MonotoneOn (φ i) (Ici 0) := by
  constructor
  · intro h i v₁ hv₁ v₂ hv₂ hv12
    by_contra hcon
    have hlt : φ i v₂ < φ i v₁ := lt_of_not_ge hcon
    set c₀ : ℝ := (φ i v₁ + φ i v₂) / 2
    obtain ⟨x, hx_max, hx_mono⟩ := h c₀
    have hcoord {v c : ℝ} (hv : 0 ≤ v) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
        (φ i v - c₀) * c ≤ (φ i v - c₀) * x (Function.update (0 : ι → ℝ) i v) i := by
      set b : ι → ℝ := Function.update 0 i v
      obtain ⟨hx_mem, hx_opt⟩ := hx_max b (update_nonneg le_rfl i hv)
      have hopt := hx_opt (Function.update (x b) i c) fun j => by
        rcases eq_or_ne j i with rfl | hj <;> simp [*, hx_mem j]
      rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun j val => (φ j (b j) - c₀) * val),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hopt
      simp only [b, Function.update_self] at hopt
      linarith
    have hc₀ : c₀ = (φ i v₁ + φ i v₂) / 2 := rfl
    have hx1 : x (Function.update (0 : ι → ℝ) i v₁) i = 1 := by
      nlinarith [hcoord hv₁ zero_le_one le_rfl, (hx_max _ (update_nonneg le_rfl i hv₁)).1 i]
    have hx2 : x (Function.update (0 : ι → ℝ) i v₂) i = 0 := by
      nlinarith [hcoord hv₂ le_rfl zero_le_one, (hx_max _ (update_nonneg le_rfl i hv₂)).1 i]
    linarith [hx_mono i 0 le_rfl hv₁ hv₂ hv12]
  · intro hφ c₀
    let xHat : (ι → ℝ) → ι → ℝ := fun w i => if 0 ≤ w i then 1 else 0
    have hxHat (w : ι → ℝ) : xHat w ∈ digitalGoodsFeasible ∧
        ∀ y ∈ digitalGoodsFeasible, ∑ i, w i * y i ≤ ∑ i, w i * xHat w i := by
      refine ⟨fun i => ?_, fun y hy => Finset.sum_le_sum fun i _ => ?_⟩
      · dsimp only [xHat]
        split_ifs <;> norm_num
      · dsimp only [xHat]
        split_ifs with hw
        · nlinarith [(hy i).2]
        · nlinarith [(hy i).1]
    exact ⟨ironedAllocation (fun i v => φ i v - c₀) xHat,
      isVirtualWelfareMaximizing_ironedAllocation hxHat,
      isMonotone_ironedAllocation hxHat fun i _ ha _ hb hab => sub_le_sub_right (hφ i ha hb hab) c₀⟩

private theorem zero_mem_singleItemFeasible {ι : Type*} [Fintype ι] :
    (0 : ι → ℝ) ∈ Vickrey.singleItemFeasible :=
  ⟨fun _ => Or.inl rfl, by simp only [Pi.zero_apply, Finset.sum_const_zero, zero_le_one]⟩

private theorem piSingle_mem_singleItemFeasible {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) :
    Pi.single q (1 : ℝ) ∈ Vickrey.singleItemFeasible := by
  refine ⟨fun k => ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> simp

private theorem singleItemFeasible_cases {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℝ}
    (hy : y ∈ Vickrey.singleItemFeasible) : y = 0 ∨ ∃ j, y = Pi.single j 1 := by
  by_cases hex : ∃ j, y j = 1
  · obtain ⟨j, hj⟩ := hex
    refine Or.inr ⟨j, funext fun k => ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · simp [hj]
    · rw [Pi.single_eq_of_ne hkj]
      refine (hy.1 k).resolve_right fun hk1 => ?_
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := {j, k})
        fun r => (hy.1 r).elim (· ▸ le_rfl) (· ▸ zero_le_one)
      rw [Finset.sum_pair (Ne.symm hkj), hj, hk1] at hsub
      linarith [hy.2]
  · exact Or.inl (funext fun k => (hy.1 k).resolve_right (not_exists.1 hex k))

/-- In a zero-cost single-item auction (`singleItemFeasible`), if bidder `i` has `0 ≤ v₁ < v₂` with
`φᵢ(v₂) < φᵢ(v₁)` and `0 < φᵢ(v₁)` against a suitable opponent profile `b ≥ 0`, then **no**
virtual-welfare maximizer is implementable (`¬ IsImplementable x`). -/
theorem not_isImplementable_of_isVirtualWelfareMaximizing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} {x : (ι → ℝ) → ι → ℝ}
    (hx : IsVirtualWelfareMaximizing φ Vickrey.singleItemFeasible x)
    {i : ι} {b : ι → ℝ} (hb : 0 ≤ b) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv12 : v₁ < v₂)
    (hpos : 0 < φ i v₁) (hother_le : ∀ j, j ≠ i → φ j (b j) < φ i v₁)
    (hbeat : φ i v₂ < 0 ∨ ∃ j, j ≠ i ∧ 0 < φ j (b j) ∧ φ i v₂ < φ j (b j)) :
    ¬ IsImplementable x := by
  intro himp
  set b₁ := Function.update b i v₁
  set b₂ := Function.update b i v₂
  obtain ⟨hx1_mem, hx1_opt⟩ := hx b₁ (update_nonneg hb i hv₁)
  obtain ⟨hx2_mem, hx2_opt⟩ := hx b₂ (update_nonneg hb i (hv₁.trans hv12.le))
  have hsum_s (w : ι → ℝ) (q : ι) :
      ∑ k, w k * Pi.single (M := fun _ => ℝ) q (1 : ℝ) k = w q := by
    simp [Pi.single_apply]
  have hx1_eq : x b₁ i = 1 := by
    have hcmp := hx1_opt _ (piSingle_mem_singleItemFeasible i)
    rw [hsum_s] at hcmp
    rcases singleItemFeasible_cases hx1_mem with h0 | ⟨j, hj⟩
    · simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, b₁,
        Function.update_self] at hcmp
      linarith
    · rcases eq_or_ne j i with rfl | hji
      · simp [hj]
      · rw [hj, hsum_s] at hcmp
        simp only [b₁, Function.update_self, Function.update_of_ne hji] at hcmp
        linarith [hother_le j hji]
  have hx2_eq : x b₂ i = 0 := by
    rcases singleItemFeasible_cases hx2_mem with h0 | ⟨j, hj⟩
    · simp [h0]
    · rcases eq_or_ne j i with rfl | hji
      · rcases hbeat with hneg | ⟨k, hki, _, hlt_k⟩
        · have hcmp := hx2_opt 0 zero_mem_singleItemFeasible
          rw [hj, hsum_s] at hcmp
          simp only [b₂, Function.update_self, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero] at hcmp
          linarith
        · have hcmp := hx2_opt _ (piSingle_mem_singleItemFeasible k)
          rw [hj, hsum_s, hsum_s] at hcmp
          simp only [b₂, Function.update_self, Function.update_of_ne hki] at hcmp
          linarith
      · simp [hj, Pi.single_eq_of_ne (Ne.symm hji)]
  linarith [himp.isMonotone i b hb hv₁ (hv₁.trans hv12.le) hv12.le]

/-- For at least two i.i.d. bidders with continuous `φ` on `[v₂, h]`, `φ(0) ≤ 0`, and
`φ(v₁) ≤ φ(h)`, any inversion `0 ≤ v₁ < v₂ ≤ h` with `φ(v₂) < φ(v₁)` and `0 < φ(v₁)` makes
**every** single-item virtual-welfare maximizer non-implementable ([HartlineKarlin2007],
Lemma 13.12, p. 337). -/
theorem not_isImplementable_iid_of_virtualValue_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {φ : ℝ → ℝ} {h v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv12 : v₁ < v₂)
    (hv₂h : v₂ ≤ h) (hcont : ContinuousOn φ (Icc v₂ h)) (hφ0 : φ 0 ≤ 0) (hφh : φ v₁ ≤ φ h)
    (hlt : φ v₂ < φ v₁) (hpos : 0 < φ v₁) {x : (ι → ℝ) → ι → ℝ}
    (hx : IsVirtualWelfareMaximizing (fun _ => φ) Vickrey.singleItemFeasible x) :
    ¬ IsImplementable x := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le Nat.one_lt_two hcard)
  set target : ℝ := (max 0 (φ v₂) + φ v₁) / 2
  have htarget : target = (max 0 (φ v₂) + φ v₁) / 2 := rfl
  obtain ⟨w, hw_mem, hφw⟩ := intermediate_value_Icc hv₂h hcont
    (show target ∈ Icc (φ v₂) (φ h) from
      ⟨by linarith [le_max_right 0 (φ v₂)], by linarith [max_lt hpos hlt]⟩)
  refine not_isImplementable_of_isVirtualWelfareMaximizing hx (i := i)
    (b := Function.update 0 j w) (update_nonneg le_rfl j (hv₁.trans (hv12.le.trans hw_mem.1)))
    hv₁ hv12 hpos (fun k _ => ?_) (Or.inr ⟨j, hij.symm, ?_, ?_⟩)
  · rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self, hφw]
      linarith [max_lt hpos hlt]
    · rw [Function.update_of_ne hkj]
      exact hφ0.trans_lt hpos
  all_goals
    rw [Function.update_self, hφw]
    linarith [le_max_left 0 (φ v₂), le_max_right 0 (φ v₂)]

/-! ### Seller production costs and reservation value `v₀ ≥ 0` (Theorem 13.10 & Exercise 13.1) -/

section SellerCost

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Expected profit equals expected virtual surplus** with a finite seller cost function `c(x)`
([HartlineKarlin2007], Definition 13.9 and Theorem 13.10, p. 336). -/
theorem Mechanism.IsDSIC.integral_profit_eq_virtualSurplus_sub_cost {M : Mechanism ι}
    (hM : M.IsDSIC) (hN : M.IsNormalized) (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) {B : ℝ}
    (hx : ∀ i, Measurable fun v => M.allocation v i)
    (hB : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ B) {c : (ι → ℝ) → ℝ}
    (hc : Integrable (fun v => c (M.allocation v)) (Measure.pi μ)) :
    ∫ v, ((∑ i, M.payment v i) - c (M.allocation v)) ∂Measure.pi μ =
      ∫ v, ((∑ i, virtualValue (μ i) (f i) (v i) * M.allocation v i) - c (M.allocation v))
        ∂Measure.pi μ := by
  have hint_pay : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ) :=
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_myersonPayment hμ i (hx i) fun v hv => hB v hv i).congr
      ((ae_nonneg hμ).mono fun v hv =>
        Finset.sum_congr rfl fun i _ => (hM.payment_eq_myersonPayment hN i hv).symm)
  have hint_vv : Integrable (fun v => ∑ i, virtualValue (μ i) (f i) (v i) * M.allocation v i)
      (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => integrable_virtualValue_mul hμ i (hx i) fun v hv => hB v hv i
  rw [integral_sub hint_pay hc, integral_sub hint_vv hc, hM.integral_sum_payment_eq hN hμ hx hB]

/-- **Expected profit upper bound with seller cost `c(x)`** ([HartlineKarlin2007], Theorem 13.10,
p. 336). -/
theorem Mechanism.IsDSIC.integral_profit_le_virtualSurplus_sub_cost {M : Mechanism ι}
    (hM : M.IsDSIC) (hIR : M.IsIR) (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) {B : ℝ}
    (hx : ∀ i, Measurable fun v => M.allocation v i)
    (hB : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ B)
    (hp : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ)) {c : (ι → ℝ) → ℝ}
    (hc : Integrable (fun v => c (M.allocation v)) (Measure.pi μ)) :
    ∫ v, ((∑ i, M.payment v i) - c (M.allocation v)) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, virtualValue (μ i) (f i) (v i) * M.allocation v i) - c (M.allocation v))
        ∂Measure.pi μ := by
  have hint_vv : Integrable (fun v => ∑ i, virtualValue (μ i) (f i) (v i) * M.allocation v i)
      (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => integrable_virtualValue_mul hμ i (hx i) fun v hv => hB v hv i
  rw [integral_sub hp hc, integral_sub hint_vv hc]
  exact sub_le_sub_right (hM.integral_sum_payment_le hIR hμ hx hB) _

end SellerCost

namespace Vickrey

/-- Algebraic rewrite `(∑ᵢ ψᵢ yᵢ) - v₀ ∑ᵢ yᵢ = ∑ᵢ (ψᵢ - v₀) yᵢ` for linear seller costs. -/
theorem sum_mul_sub_const_mul_sum {ι : Type*} [Fintype ι] (ψ y : ι → ℝ) (v₀ : ℝ) :
    (∑ i, ψ i * y i) - v₀ * ∑ i, y i = ∑ i, (ψ i - v₀) * y i := by
  sum_ring

private theorem integral_sub_eq_zero_of_not_integrable {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {F G : α → ℝ} (hG : Integrable G ν) (hF : ¬ Integrable F ν) :
    ∫ v, (F v - G v) ∂ν = 0 :=
  integral_undef fun hsub => hF ((hsub.add hG).congr
    (Filter.Eventually.of_forall fun _ => sub_add_cancel _ _))

/-- Integrability of the seller's reservation cost `v ↦ v₀ * ∑ i, x v i` for any measurable
allocation bounded almost everywhere by `1` in each coordinate. -/
theorem integrable_sellerCost {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (v₀ : ℝ)
    {x : (ι → ℝ) → ι → ℝ} (hx : ∀ i, Measurable fun v => x v i)
    (hB : ∀ᵐ v ∂Measure.pi μ, ∀ i, |x v i| ≤ 1) :
    Integrable (fun v : ι → ℝ => v₀ * ∑ i, x v i) (Measure.pi μ) := by
  refine Integrable.of_bound
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hx i)).aestronglyMeasurable
    (|v₀| * Fintype.card ι) (hB.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg v₀)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hv i

/-- **Optimal single-item auction with seller reservation value `v₀ ≥ 0` under regularity**
([HartlineKarlin2007], Exercise 13.1, p. 360): the deterministic Vickrey auction with shifted
reserve `r = reservePrice (fun z => virtualValue μ f z - v₀)` maximizes expected seller profit over
all DSIC, IR (possibly randomized) single-item mechanisms in `singleItemSimplex`. -/
theorem integral_profit_le_sellerReserve {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h v₀ : ℝ}
    (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h) (hv₀ : 0 ≤ v₀)
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ((∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i) ∂Measure.pi (fun _ : ι => μ) ≤
      ∫ v, ((∑ i, max (reservePrice fun z => virtualValue μ f z - v₀) (highestOtherBid v i) *
          reserveAllocation (fun z => virtualValue μ f z - v₀) v i) -
        v₀ * ∑ i, reserveAllocation (fun z => virtualValue μ f z - v₀) v i)
        ∂Measure.pi (fun _ : ι => μ) := by
  set φ₀ : ℝ → ℝ := fun z => virtualValue μ f z - v₀
  have hφ₀_mono : MonotoneOn φ₀ (Ioi 0) := fun _ ha _ hb hab =>
    sub_le_sub_right ((hreg.strictMonoOn_Ioi hμ).monotoneOn ha hb hab) v₀
  have hφ₀_zero : φ₀ 0 ≤ 0 := by linarith [virtualValue_le μ f 0]
  have hthresh : IsReserveThreshold φ₀ (reservePrice φ₀) :=
    isReserveThreshold_reservePrice hφ₀_mono ⟨max h 1 + v₀, by positivity, by
      simp only [φ₀, hμ.virtualValue_eq_self (show h ≤ max h 1 + v₀ by linarith [le_max_left h 1])]
      linarith [le_max_right h 1]⟩
  have hae := ae_nonneg fun _ : ι => hμ
  have hB_M (v : ι → ℝ) (hv : 0 ≤ v) := abs_le_one_of_mem_singleItemSimplex (hMX v hv)
  have hB_R (v : ι → ℝ) (_ : 0 ≤ v) (i : ι) : |reserveAllocation φ₀ v i| ≤ 1 := by
    obtain h | h := reserveAllocation_binary φ₀ v i <;> simp [h]
  have hRm (i : ι) : Measurable fun v : ι → ℝ => reserveAllocation φ₀ v i :=
    measurable_reserveAllocation (hμ.measurable_virtualValue.sub measurable_const) i
  have hc_M := integrable_sellerCost v₀ hMm (hae.mono hB_M)
  have hc_R := integrable_sellerCost v₀ hRm (hae.mono hB_R)
  have hint_vv {x : (ι → ℝ) → ι → ℝ} (hx : ∀ i, Measurable fun v => x v i)
      (hB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1) :=
    integrable_finsetSum Finset.univ fun i _ =>
      integrable_virtualValue_mul (fun _ => hμ) i (hx i) fun v hv => hB v hv i
  have heq_R := (myerson_isDSIC (isMonotone_reserveAllocation (ι := ι)
      hφ₀_mono)).integral_profit_eq_virtualSurplus_sub_cost
    (myerson_isNormalized _) (fun _ => hμ) hRm hB_R (c := fun y => v₀ * ∑ i, y i) hc_R
  dsimp only [myerson] at heq_R
  rw [integral_congr_ae (hae.mono fun v hv => congrArg (· - _) (Finset.sum_congr rfl fun i _ =>
      (myersonPayment_reserveAllocation hφ₀_mono hthresh hv i).symm)), heq_R]
  have hopt (v : ι → ℝ) (hv : 0 ≤ v) :=
    (isVirtualWelfareMaximizing_reserveAllocation (ι := ι) hφ₀_mono hφ₀_zero v hv).2
  by_cases hp : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi fun _ : ι => μ)
  · refine (hM.integral_profit_le_virtualSurplus_sub_cost hIR (fun _ => hμ) hMm hB_M hp
      (c := fun y => v₀ * ∑ i, y i) hc_M).trans (integral_mono_ae
      ((hint_vv hMm hB_M).sub hc_M) ((hint_vv hRm hB_R).sub hc_R) (hae.mono fun v hv => ?_))
    dsimp only
    rw [sum_mul_sub_const_mul_sum, sum_mul_sub_const_mul_sum]
    exact hopt v hv _ (hMX v hv)
  · rw [integral_sub_eq_zero_of_not_integrable hc_M hp]
    refine integral_nonneg_of_ae (hae.mono fun v hv => ?_)
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, φ₀,
      ← sum_mul_sub_const_mul_sum] using
      hopt v hv 0 (singleItemFeasible_subset_singleItemSimplex zero_mem_singleItemFeasible)

end Vickrey

/-! ### Monopoly pricing `opt(F)` and Bayesian digital goods without regularity (Theorem 13.18) -/

/-- `pStar ≥ 0` is a **monopoly sale price** (`opt(F)`) for a finite valuation measure `μ`
([HartlineKarlin2007], Definition 13.17, p. 338) if `μ` is finite and `pStar · μ([pStar, ∞))`
maximizes `p · μ([p, ∞))` over all `p ≥ 0`. Requiring `IsFiniteMeasure μ` prevents infinite tails
`μ([p, ∞)) = ⊤` from collapsing to `μ.real ([p, ∞)) = 0` via `ENNReal.toReal_top`. -/
structure IsMonopolyPrice (μ : Measure ℝ) (pStar : ℝ) : Prop where
  /-- The valuation measure is finite so `μ.real (Ici p)` never collapses `⊤` to `0`. -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- The monopoly price is nonnegative. -/
  nonneg : 0 ≤ pStar
  /-- `pStar` maximizes expected single-buyer revenue `p · μ([p, ∞))` over all `p ≥ 0`. -/
  rev_le : ∀ p, 0 ≤ p → p * μ.real (Ici p) ≤ pStar * μ.real (Ici pStar)

/-- For a regular distribution with density `f` on `[0, h]`, `reservePrice (virtualValue μ f)` is a
monopoly sale price ([HartlineKarlin2007], Example 13.16 and Theorem 13.18, p. 338). -/
theorem IsRegular.isMonopolyPrice_reservePrice {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hreg : IsRegular μ f h) (hμ : HasValueDensity μ f h) :
    IsMonopolyPrice μ (reservePrice (virtualValue μ f)) := by
  have hnull := hμ.nullSingletonClass
  set r := reservePrice (virtualValue μ f)
  have hr : IsReserveThreshold (virtualValue μ f) r := hreg.isReserveThreshold hμ
  refine ⟨inferInstance, hr.1, fun p hp => ?_⟩
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := p)).symm,
    measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := r)).symm,
    ← hμ.setIntegral_Ioi_virtualValue_eq hp, ← hμ.setIntegral_Ioi_virtualValue_eq hr.1,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_mono_ae
    (hμ.integrable_virtualValue.integrableOn.integrable_indicator measurableSet_Ioi)
    (hμ.integrable_virtualValue.integrableOn.integrable_indicator measurableSet_Ioi) ?_
  filter_upwards [hμ.ae_pos, μ.ae_ne r] with z hz0 hzr
  by_cases hpz : p < z <;> by_cases hrz : r < z <;>
    simp only [indicator_apply, mem_Ioi, hpz, hrz, ↓reduceIte, le_refl]
  · exact le_of_not_gt fun hpos =>
      not_le.2 (lt_of_le_of_ne (not_lt.1 hrz) hzr) (hr.2.2 z hz0 hpos.le)
  · exact hr.2.1 z hrz

open Classical in
/-- Fixed posted-price digital goods mechanism offering each bidder `i` take-it-or-leave-it price
`p i` ([HartlineKarlin2007], Example 13.16 and Theorem 13.18, p. 338). -/
@[expose] noncomputable def postedPriceDigitalGoods {ι : Type*} (p : ι → ℝ) : Mechanism ι where
  allocation b i := if p i ≤ b i then 1 else 0
  payment b i := if p i ≤ b i then p i else 0

theorem postedPriceDigitalGoods_mem_digitalGoodsFeasible {ι : Type*} (p : ι → ℝ) (b : ι → ℝ) :
    (postedPriceDigitalGoods p).allocation b ∈ digitalGoodsFeasible := fun i => by
  simp only [postedPriceDigitalGoods]
  split_ifs <;> norm_num

theorem postedPriceDigitalGoods_isDSIC {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    (postedPriceDigitalGoods p).IsDSIC := fun i b v _ _ => by
  simp only [Mechanism.utility, postedPriceDigitalGoods, Function.update_self]
  split_ifs with h1 h2 h2 <;> linarith

theorem postedPriceDigitalGoods_isIR {ι : Type*} (p : ι → ℝ) :
    (postedPriceDigitalGoods p).IsIR := fun i b _ => by
  simp only [Mechanism.utility, postedPriceDigitalGoods]
  split_ifs with h <;> linarith

theorem postedPriceDigitalGoods_isNormalized {ι : Type*} [DecidableEq ι] {p : ι → ℝ}
    (hp : 0 ≤ p) : (postedPriceDigitalGoods p).IsNormalized := fun i b _ => by
  simp only [postedPriceDigitalGoods, Function.update_self]
  split_ifs with h
  · exact le_antisymm h (hp i)
  · rfl

theorem measurable_postedPriceDigitalGoods_allocation {ι : Type*} (p : ι → ℝ) (i : ι) :
    Measurable fun v : ι → ℝ => (postedPriceDigitalGoods p).allocation v i :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
    measurable_const measurable_const

private theorem integrable_postedPriceDigitalGoods_payment {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (p : ι → ℝ) (i : ι) :
    Integrable (fun v : ι → ℝ => (postedPriceDigitalGoods p).payment v i) (Measure.pi μ) :=
  Integrable.of_bound
    (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const).aestronglyMeasurable |p i|
    (Filter.Eventually.of_forall fun v => by
      simp only [postedPriceDigitalGoods]
      split_ifs <;> simp)

theorem integral_postedPriceDigitalGoods_payment {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (p : ι → ℝ) (i : ι) :
    ∫ v, (postedPriceDigitalGoods p).payment v i ∂Measure.pi μ = p i * (μ i).real (Ici (p i)) := by
  classical
  rw [← integral_integral_update μ (integrable_postedPriceDigitalGoods_payment p i) i]
  have hinner : ∀ v : ι → ℝ, ∫ z, (postedPriceDigitalGoods p).payment (Function.update v i z) i
      ∂μ i = p i * (μ i).real (Ici (p i)) := fun v => by
    have hfun : (fun z => (postedPriceDigitalGoods p).payment (Function.update v i z) i) =
        (Ici (p i)).indicator fun _ => p i := funext fun z => by
      by_cases hz : p i ≤ z <;> simp [postedPriceDigitalGoods, hz]
    rw [hfun, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- Generalized inverse `θ(u) = inf ({h} ∪ {w ∈ [0, h] | u ≤ g w})` for a monotone curve `g`. -/
private noncomputable def upperLevelInv (h : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (insert h {w ∈ Icc 0 h | u ≤ g w})

private theorem upperLevelInv_bddBelow {h : ℝ} (hh : 0 ≤ h) (g : ℝ → ℝ) (u : ℝ) :
    BddBelow (insert h {w ∈ Icc 0 h | u ≤ g w}) :=
  ⟨0, fun _ hw => hw.elim (· ▸ hh) (·.1.1)⟩

private theorem upperLevelInv_bounds {h : ℝ} (hh : 0 ≤ h) (g : ℝ → ℝ) (u : ℝ) :
    0 ≤ upperLevelInv h g u ∧ upperLevelInv h g u ≤ h :=
  ⟨le_csInf ⟨h, mem_insert _ _⟩ fun _ hw => hw.elim (· ▸ hh) (·.1.1),
    csInf_le (upperLevelInv_bddBelow hh g u) (mem_insert _ _)⟩

private theorem upperLevelInv_mono {h : ℝ} (hh : 0 ≤ h) (g : ℝ → ℝ) :
    Monotone (upperLevelInv h g) := fun _ _ hu =>
  csInf_le_csInf (upperLevelInv_bddBelow hh g _) ⟨h, mem_insert _ _⟩
    fun _ hw => hw.elim Or.inl fun hw => Or.inr ⟨hw.1, hu.trans hw.2⟩

private theorem norm_upperLevelInv_le {h : ℝ} (hh : 0 ≤ h) (g : ℝ → ℝ) (u : ℝ) :
    ‖upperLevelInv h g u‖ ≤ h :=
  (Real.norm_of_nonneg (upperLevelInv_bounds hh g u).1).trans_le (upperLevelInv_bounds hh g u).2

private theorem upperLevelInv_le_of_le {h v u : ℝ} (hh : 0 ≤ h) {g : ℝ → ℝ}
    (hv : v ∈ Icc 0 h) (huv : u ≤ g v) : upperLevelInv h g u ≤ v :=
  csInf_le (upperLevelInv_bddBelow hh g u) (Or.inr ⟨hv, huv⟩)

/-- Threshold-mixture identity expressing `v * g v - ∫₀^v g` via `upperLevelInv h g`. -/
private theorem myersonCurve_eq_integral_upperLevel {h v : ℝ} (hh : 0 ≤ h) (hv : v ∈ Icc 0 h)
    {g : ℝ → ℝ} (hgm : MonotoneOn g (Ici 0)) (hg01 : ∀ z, 0 ≤ z → 0 ≤ g z ∧ g z ≤ 1) :
    v * g v - (∫ z in (0 : ℝ)..v, g z) =
      ∫ u in Ioc (0 : ℝ) 1, (Iic (g v)).indicator (upperLevelInv h g) u := by
  have hlc := integral_mul_sub_eq_setIntegral_Ioi (μ := volume.restrict (Ioc 0 v)) (a := 0) (b := 1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz => ⟨hz.1.le, hz.2.trans hv.2⟩)
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
    (hgm.mono fun _ hz => hz.1) fun z hz => hg01 z hz.1
  simp only [one_mul, sub_zero, setIntegral_const, smul_eq_mul, mul_one,
    ← intervalIntegral.integral_of_le hv.1] at hlc
  have hv_eq : v * g v = ∫ u in Ioc (0 : ℝ) 1, (Iic (g v)).indicator (fun _ => v) u := by
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioc_of_le (hg01 v hv.1).2, setIntegral_const,
      Real.volume_real_Ioc_of_le (hg01 v hv.1).1, sub_zero, smul_eq_mul, mul_comm]
  have hmeas_eq : ∀ u ∈ Ioc (0 : ℝ) 1,
      (volume.restrict (Ioc 0 v)).real (Ioi (upperLevelInv h g u)) =
        (Iic (g v)).indicator (fun u => v - upperLevelInv h g u) u := fun u _ => by
    rw [measureReal_restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      max_eq_right (upperLevelInv_bounds hh g u).1, Real.volume_real_Ioc]
    by_cases huv : u ≤ g v
    · rw [indicator_of_mem huv, max_eq_left (sub_nonneg.2 (upperLevelInv_le_of_le hh hv huv))]
    · have hv_le : v ≤ upperLevelInv h g u := le_csInf ⟨h, mem_insert _ _⟩ fun w hw =>
        hw.elim (· ▸ hv.2) fun hwU => le_of_not_gt fun hwv =>
          huv (hwU.2.trans (hgm hwU.1.1 hv.1 hwv.le))
      rw [indicator_of_notMem huv, max_eq_right (sub_nonpos.2 hv_le)]
  have hint_θ : IntegrableOn (upperLevelInv h g) (Ioc 0 1) :=
    Integrable.of_bound (upperLevelInv_mono hh g).measurable.aestronglyMeasurable h
      (Filter.Eventually.of_forall (norm_upperLevelInv_le hh g))
  have hint_c : IntegrableOn (fun _ : ℝ => v) (Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  have hint_sub : IntegrableOn (fun u => v - upperLevelInv h g u) (Ioc 0 1) := hint_c.sub hint_θ
  change ∫ z in (0 : ℝ)..v, g z =
    ∫ u in Ioc (0 : ℝ) 1, (volume.restrict (Ioc 0 v)).real (Ioi (upperLevelInv h g u)) at hlc
  rw [hv_eq, hlc, setIntegral_congr_fun measurableSet_Ioc hmeas_eq,
    ← integral_sub (hint_c.indicator measurableSet_Iic) (hint_sub.indicator measurableSet_Iic)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  by_cases huv : u ≤ g v <;> simp [indicator_of_mem, indicator_of_notMem, huv]

/-- One-dimensional monopoly-price upper bound without regularity or density. -/
private theorem integral_myersonCurve_le_monopolyPrice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h pStar : ℝ} (hμ : ∀ᵐ v ∂μ, v ∈ Icc 0 h) (hpStar : IsMonopolyPrice μ pStar) {g : ℝ → ℝ}
    (hg : Measurable g) (hgm : MonotoneOn g (Ici 0)) (hg01 : ∀ z, 0 ≤ z → 0 ≤ g z ∧ g z ≤ 1) :
    ∫ v, (v * g v - ∫ z in (0 : ℝ)..v, g z) ∂μ ≤ pStar * μ.real (Ici pStar) := by
  have hh : 0 ≤ h := (hμ.exists).elim fun _ hv => hv.1.trans hv.2
  set νu : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsFiniteMeasure νu := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set H : ℝ × ℝ → ℝ := {p | p.2 ≤ g p.1}.indicator fun p => upperLevelInv h g p.2
  have hH_int : Integrable H (μ.prod νu) :=
    Integrable.of_bound
      (((upperLevelInv_mono hh g).measurable.comp measurable_snd).indicator
        (measurableSet_le measurable_snd (hg.comp measurable_fst))).aestronglyMeasurable h
      (Filter.Eventually.of_forall fun p =>
        (norm_indicator_le_norm_self _ _).trans (norm_upperLevelInv_le hh g p.2))
  rw [integral_congr_ae (hμ.mono fun v hv => myersonCurve_eq_integral_upperLevel hh hv hgm hg01)]
  change ∫ v, (∫ u, H (v, u) ∂νu) ∂μ ≤ _
  rw [integral_integral_swap (μ := μ) (ν := νu) (f := fun v u => H (v, u)) hH_int]
  refine (setIntegral_mono_on hH_int.integral_prod_right
    (integrableOn_const (C := pStar * μ.real (Ici pStar)) measure_Ioc_lt_top.ne)
    measurableSet_Ioc fun u _ => ?_).trans ?_
  · rw [show (fun v => H (v, u)) = ({v | u ≤ g v}).indicator fun _ => upperLevelInv h g u from rfl,
      integral_indicator (measurableSet_le measurable_const hg), setIntegral_const,
      smul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hμ.mono fun _ hv huv =>
        upperLevelInv_le_of_le hh hv huv)))
      (upperLevelInv_bounds hh g u).1).trans
      (hpStar.rev_le (upperLevelInv h g u) (upperLevelInv_bounds hh g u).1)
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]

/-- **Optimal Bayesian digital goods auction without regularity** ([HartlineKarlin2007],
Definition 13.17 and Theorem 13.18, p. 338): offering each bidder their monopoly price `pStarᵢ`
achieves at least the expected revenue of every DSIC, IR digital-goods mechanism. -/
theorem integral_sum_payment_le_postedPriceDigitalGoods {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {h pStar : ι → ℝ}
    (hμ : ∀ i, ∀ᵐ v ∂μ i, v ∈ Icc 0 (h i)) (hpStar : ∀ i, IsMonopolyPrice (μ i) (pStar i))
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ digitalGoodsFeasible)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (postedPriceDigitalGoods pStar).payment v i ∂Measure.pi μ := by
  have hae_box : ∀ᵐ v ∂Measure.pi μ, ∀ i, v i ∈ Icc 0 (h i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i)
  have hae_nn : ∀ᵐ v ∂Measure.pi μ, 0 ≤ v := hae_box.mono fun _ hv i => (hv i).1
  have hint_mye (i : ι) : Integrable (fun v => myersonPayment M.allocation v i) (Measure.pi μ) :=
    Integrable.of_bound (measurable_myersonPayment i (hMm i)).aestronglyMeasurable
      (h i + h i) (hae_box.mono fun v hv => by
        have hv0 : 0 ≤ v := fun j => (hv j).1
        have h1 : ‖v i * M.allocation v i‖ ≤ h i := by
          rw [norm_mul, Real.norm_of_nonneg (hv i).1, Real.norm_of_nonneg (hMX v hv0 i).1]
          exact (mul_le_of_le_one_right (hv i).1 (hMX v hv0 i).2).trans (hv i).2
        have h2 : ‖∫ z in (0 : ℝ)..v i, M.allocation (Function.update v i z) i‖ ≤ v i := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun z hz =>
            let h01 := hMX _ (update_nonneg hv0 i ((uIoc_of_le (hv i).1 ▸ hz).1).le) i
            (Real.norm_of_nonneg h01.1).trans_le h01.2
          simpa only [one_mul, sub_zero, abs_of_nonneg (hv i).1] using hle
        exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans (hv i).2)))
  have hle_mye : ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤
      ∑ i, ∫ v, myersonPayment M.allocation v i ∂Measure.pi μ := by
    have hint_sum := integrable_finsetSum Finset.univ fun i _ => hint_mye i
    rw [← integral_finsetSum _ fun i _ => hint_mye i]
    by_cases hint : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ)
    · exact integral_mono_ae hint hint_sum (hae_nn.mono fun v hv => Finset.sum_le_sum fun i _ => by
        rw [hM.payment_eq i hv]
        linarith [hIR.payment_update_zero_nonpos i hv])
    · rw [integral_undef hint]
      exact integral_nonneg_of_ae (hae_nn.mono fun v hv =>
        Finset.sum_nonneg fun i _ => myersonPayment_nonneg hM.isMonotone hv i)
  rw [integral_finsetSum _ fun i _ => integrable_postedPriceDigitalGoods_payment pStar i]
  refine hle_mye.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_postedPriceDigitalGoods_payment pStar i, ← integral_integral_update μ (hint_mye i) i]
  refine (integral_mono_ae
    (integrable_integral_update_measure μ i (μ i)
      (by simpa only [Function.update_eq_self] using hint_mye i))
    (integrable_const _) (hae_nn.mono fun v hv => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  simpa only [myersonPayment, Function.update_self, Function.update_idem] using
    integral_myersonCurve_le_monopolyPrice (hμ i) (hpStar i)
      (g := fun z => M.allocation (Function.update v i z) i)
      ((hMm i).comp (measurable_update v)) (hM.isMonotone i v hv)
      (fun z hz => hMX _ (update_nonneg hv i hz) i)

/-! ### Regression witnesses for `IsMonopolyPrice` -/

private example : IsMonopolyPrice (volume.restrict (Icc (0 : ℝ) 1)) (1 / 2) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  simpa only [reservePrice_uniform] using
    isRegular_uniform.isMonopolyPrice_reservePrice hasValueDensity_uniform

private example (pStar : ℝ) :
    let μ : Measure ℝ := (⊤ : ENNReal) • Measure.dirac (1 : ℝ) + Measure.dirac 3
    μ (Ici 1) = ⊤ ∧ μ (Ici 3) = 1 ∧ ¬ IsMonopolyPrice μ pStar := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp [Measure.dirac_apply' _ measurableSet_Ici]
  · simp [Measure.dirac_apply' _ measurableSet_Ici]
  · exact h.isFiniteMeasure.measure_univ_lt_top.ne (by simp)

private example (pStar : ℝ) :
    (∀ p : ℝ, (volume : Measure ℝ) (Ici p) = ⊤) ∧
      ¬ IsMonopolyPrice (volume : Measure ℝ) pStar :=
  ⟨fun _ => Real.volume_Ici, fun h => h.isFiniteMeasure.measure_univ_lt_top.ne Real.volume_univ⟩

end Cslib.GameTheory.SingleParameter
