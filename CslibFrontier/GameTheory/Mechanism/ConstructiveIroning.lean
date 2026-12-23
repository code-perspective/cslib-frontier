/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.Ironing
import CslibFrontier.Foundations.Analysis.Convex.SecantSlope
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Constructive Myerson ironing and unconditional irregular and BIC optimal auctions

This module completes the constructive half of Myerson's ironing theory ([Myerson1981];
[HartlineKarlin2007], §13.2.2, p. 337; Exercise 13.1 & Exercise 13.3, p. 360) and extends
Myerson's revenue optimality from dominant-strategy (`IsDSIC`) mechanisms to arbitrary
Bayes–Nash equilibria (`InterimOptimal`, including Bayesian incentive-compatible direct mechanisms
`InterimOptimal μ h (fun _ v => v)`) satisfying interim individual rationality (`IsInterimIR`).

1. **Quantile-space upper concave envelope and right slope** (`upperConcaveEnvelope`, `rightSlope`):
   for a continuous nonnegative curve `R` on `[0, M]` with `R 0 = R M = 0`, the pointwise infimum
   `R̂` of affine majorants on `[0, M]` is continuous and concave, matches `R` at `0` and `M`, is
   locally affine on every open gap where `R q < R̂ q`, and is recovered on `[0, M]` as the
   Lebesgue integral of its antitone right slope `rightSlope R̂ M`.
2. **Constructive continuous Myerson ironing** (`quantileValue`, `revenueCurve`, `revenueEnvelope`,
   `ironedVirtualValue`, `HasValueDensity.isIronedVirtualValue_ironedVirtualValue`):
   for an arbitrary `HasValueDensity μ f h` (`[IsFiniteMeasure μ]`, `0 < h`), with no regularity or
   bounded-density hypotheses, the survival-quantile map `v ↦ μ.real (Ioi v)` pushes `μ` forward to
   `volume.restrict (Icc 0 (μ.real univ))` (`HasValueDensity.measurePreserving_measureReal_Ioi`).
   Pulling back the right slope of the upper concave envelope of the Bulow–Roberts revenue curve
   `R(q) = q · V(q)` constructs `ironedVirtualValue μ h` satisfying `IsIronedVirtualValue μ f h`
   and `MonotoneOn (ironedVirtualValue μ h) (Ioi 0)`, with exact tail-integral uniqueness
   (`IsIronedVirtualValue.setIntegral_Ioi_eq_revenueEnvelope`).
3. **Constructive discrete Myerson ironing** (`DiscretePrior.ironedVirtualValue` and
   `DiscretePrior.isDiscreteIronedVirtualValue_ironedVirtualValue` from
   `CslibFrontier.GameTheory.Mechanism.Ironing`, together with
   `expectedDiscreteSumPayment_le_ironed`): unconditional multi-bidder discrete revenue optimality.
4. **Interim IR, Bayes–Nash / BIC optimality, and unconditional irregular auctions**
   (`Mechanism.IsInterimIR`, `Mechanism.InterimOptimal.integral_sum_payment_le_ironed`,
   `integral_sum_payment_le_ironed_myerson`,
   `Mechanism.InterimOptimal.integral_sum_payment_le_ironed_myerson`,
   `Vickrey.ironedOptimalAllocation`, `Vickrey.integral_sum_payment_le_ironed`,
   `Vickrey.InterimOptimal.integral_sum_payment_le_ironed`,
   `Vickrey.ironedSellerReserveAllocation`, `Vickrey.integral_profit_le_ironed_sellerReserve`,
   `Vickrey.InterimOptimal.integral_profit_le_ironed_sellerReserve`):
   unconditional irregular Myerson optimal auctions for general feasible sets, single-item
   auctions, and arbitrary real seller reservation values `v₀`, with deterministic optimal
   allocations (`Vickrey.singleItemFeasible`) optimal across all single-item mechanisms (which may
   randomize their allocations in the probability simplex `Vickrey.singleItemSimplex`,
   `{y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}`), both for pure-strategy Bayes–Nash equilibria
   `β : ι → ℝ → ℝ` (in particular all BIC direct mechanisms) and for DSIC mechanisms.

## References

* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Cslib.GameTheory.SingleParameter

/-! ### 1. Quantile-space upper concave envelope and right slope -/

section ConcaveEnvelope

/-- An affine function `t ↦ slope * t + intercept` dominating `R` on `[0, M]`. -/
private structure AffineMajorant (R : ℝ → ℝ) (M : ℝ) where
  slope : ℝ
  intercept : ℝ
  le : ∀ t ∈ Icc 0 M, R t ≤ slope * t + intercept

/-- The **upper concave envelope** of `R` on `[0, M]`: the pointwise infimum of all affine
functions dominating `R` on `[0, M]`. -/
noncomputable def upperConcaveEnvelope (R : ℝ → ℝ) (M q : ℝ) : ℝ :=
  ⨅ p : AffineMajorant R M, p.slope * q + p.intercept

private theorem affineMajorant_nonempty {R : ℝ → ℝ} {M C : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C) :
    Nonempty (AffineMajorant R M) :=
  ⟨⟨0, C, fun t ht => by simpa only [zero_mul, zero_add] using hC t ht⟩⟩

theorem le_upperConcaveEnvelope {R : ℝ → ℝ} {M C q : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C)
    (hq : q ∈ Icc 0 M) : R q ≤ upperConcaveEnvelope R M q := by
  have := affineMajorant_nonempty hC
  exact le_ciInf fun p => p.le q hq

theorem upperConcaveEnvelope_le {R : ℝ → ℝ} {M q a b : ℝ} (hq : q ∈ Icc 0 M)
    (hL : ∀ t ∈ Icc 0 M, R t ≤ a * t + b) :
    upperConcaveEnvelope R M q ≤ a * q + b :=
  ciInf_le (f := fun p : AffineMajorant R M => p.slope * q + p.intercept)
    ⟨R q, fun _ ⟨p, hp⟩ => hp ▸ p.le q hq⟩ ⟨a, b, hL⟩

theorem concaveOn_upperConcaveEnvelope {R : ℝ → ℝ} {M C : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C) :
    ConcaveOn ℝ (Icc 0 M) (upperConcaveEnvelope R M) := by
  have := affineMajorant_nonempty hC
  refine ⟨convex_Icc 0 M, fun x hx y hy a b ha hb hab => le_ciInf fun p => ?_⟩
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (upperConcaveEnvelope_le hx p.le) ha,
    mul_le_mul_of_nonneg_left (upperConcaveEnvelope_le hy p.le) hb,
    show a * (p.slope * x + p.intercept) + b * (p.slope * y + p.intercept) =
      p.slope * (a * x + b * y) + (a + b) * p.intercept by ring,
    show (a + b) * p.intercept = p.intercept by rw [hab, one_mul]]

private theorem upperConcaveEnvelope_zero_of_continuous {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hR0 : R 0 = 0) (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    upperConcaveEnvelope R M 0 = 0 ∧
      ContinuousWithinAt (upperConcaveEnvelope R M) (Icc 0 M) 0 := by
  have ht : Tendsto (upperConcaveEnvelope R M) (𝓝[Icc 0 M] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 ⟨le_rfl, hM.le⟩)
      (ε / 2) (half_pos hε)
    set m := max B 1 / δ
    have hm : 0 < m := by positivity
    refine ⟨ε / 2 / m, by positivity, fun q hq hqdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1] at hqdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hRnn q hq).trans (le_upperConcaveEnvelope hRB hq))]
    have hL : ∀ t ∈ Icc 0 M, R t ≤ m * t + ε / 2 := fun t ht => by
      by_cases htδ : t < δ
      · have hR := hclose ht (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1])
        rw [Real.dist_eq, hR0, sub_zero, abs_of_nonneg (hRnn t ht)] at hR
        nlinarith [ht.1]
      · have h1 : max B 1 ≤ m * t := (div_mul_cancel₀ _ hδ.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (not_lt.1 htδ) hm.le)
        linarith [hRB t ht, le_max_left B 1]
    linarith [upperConcaveEnvelope_le hq hL, (lt_div_iff₀ hm).1 hqdist]
  have hval0 : upperConcaveEnvelope R M 0 = 0 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (ht.mono_left (pure_le_nhdsWithin ⟨le_rfl, hM.le⟩))
  exact ⟨hval0, by simpa only [ContinuousWithinAt, hval0] using ht⟩

private theorem upperConcaveEnvelope_reflect {R : ℝ → ℝ} {M q : ℝ} :
    upperConcaveEnvelope (fun t => R (M - t)) M (M - q) = upperConcaveEnvelope R M q := by
  let e : AffineMajorant R M ≃ AffineMajorant (fun t => R (M - t)) M :=
    { toFun := fun p => ⟨-p.slope, p.slope * M + p.intercept, fun t ht => by
        linarith [p.le (M - t) ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩]⟩
      invFun := fun p => ⟨-p.slope, p.slope * M + p.intercept, fun t ht => by
        have h := p.le (M - t) ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩
        rw [sub_sub_cancel] at h
        linarith⟩
      left_inv := fun ⟨_, _, _⟩ => by simp only [neg_neg, neg_mul, neg_add_cancel_left]
      right_inv := fun ⟨_, _, _⟩ => by simp only [neg_neg, neg_mul, neg_add_cancel_left] }
  exact (e.iInf_congr fun p => by simp only [e, Equiv.coe_fn_mk]; ring).symm

private theorem upperConcaveEnvelope_right_of_continuous {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hRM : R M = 0) (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    upperConcaveEnvelope R M M = 0 ∧
      ContinuousWithinAt (upperConcaveEnvelope R M) (Icc 0 M) M := by
  have hmaps : MapsTo (fun t : ℝ => M - t) (Icc 0 M) (Icc 0 M) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩
  have hzero := upperConcaveEnvelope_zero_of_continuous (R := fun t => R (M - t)) hM
    (hcont.comp (by fun_prop) hmaps) (by simpa only [sub_zero] using hRM)
    (fun t ht => hRnn (M - t) (hmaps ht)) (fun t ht => hRB (M - t) (hmaps ht))
  refine ⟨by simpa only [← upperConcaveEnvelope_reflect (q := M), sub_self] using hzero.1, ?_⟩
  exact ((show ContinuousWithinAt _ (Icc 0 M) (M - M) by simpa only [sub_self] using hzero.2).comp
    (show ContinuousWithinAt (fun t : ℝ => M - t) (Icc 0 M) M by fun_prop) hmaps).congr
    (fun _ _ => upperConcaveEnvelope_reflect.symm) upperConcaveEnvelope_reflect.symm

private theorem continuousOn_upperConcaveEnvelope {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hR0 : R 0 = 0) (hRM : R M = 0)
    (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t) (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    ContinuousOn (upperConcaveEnvelope R M) (Icc 0 M) := fun q hq => by
  rcases hq.1.eq_or_lt with rfl | hq0
  · exact (upperConcaveEnvelope_zero_of_continuous hM hcont hR0 hRnn hRB).2
  · rcases hq.2.eq_or_lt with rfl | hqM
    · exact (upperConcaveEnvelope_right_of_continuous hM hcont hRM hRnn hRB).2
    · exact ((concaveOn_upperConcaveEnvelope hRB).continuousOn_interior q
        ((interior_Icc (a := (0 : ℝ)) (b := M)).symm ▸ ⟨hq0, hqM⟩)).continuousAt
          ((interior_Icc (a := (0 : ℝ)) (b := M)).symm ▸ Ioo_mem_nhds hq0 hqM) |>.continuousWithinAt

/-- Inside `[a, b]`, a concave function lies above its secant line through `(a, G a)` and
`(b, G b)`. -/
private theorem secant_le_concaveOn_inside {G : ℝ → ℝ} {s : Set ℝ} {a b q : ℝ}
    (hG : ConcaveOn ℝ s G) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hq : q ∈ Icc a b) :
    G a + ((G b - G a) / (b - a)) * (q - a) ≤ G q := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h := hG.2 ha hb (div_nonneg (sub_nonneg.2 hq.2) hba.le)
    (div_nonneg (sub_nonneg.2 hq.1) hba.le) (by field)
  simp only [smul_eq_mul, show (b - q) / (b - a) * a + (q - a) / (b - a) * b = q by field] at h
  linarith [show (b - q) / (b - a) * G a + (q - a) / (b - a) * G b =
    G a + ((G b - G a) / (b - a)) * (q - a) by field]

/-- Given continuous functions `f ≤ g` on `[0, M]` that agree at `0` and `M` and satisfy
`f q₀ < g q₀` at `q₀ ∈ (0, M)`, there exist `a < q₀ < b` in `[0, M]` where `f` and `g` agree at
`a` and `b` and `f q < g q` throughout `(a, b)`. -/
private theorem exists_enclosing_eq_interval {f g : ℝ → ℝ} {M q₀ : ℝ}
    (hf : ContinuousOn f (Icc 0 M)) (hg : ContinuousOn g (Icc 0 M))
    (h0 : f 0 = g 0) (hM_eq : f M = g M) (hle : ∀ q ∈ Icc 0 M, f q ≤ g q)
    (hq₀ : q₀ ∈ Ioo 0 M) (hlt : f q₀ < g q₀) :
    ∃ a b : ℝ, a ∈ Icc 0 M ∧ b ∈ Icc 0 M ∧ a < q₀ ∧ q₀ < b ∧
      f a = g a ∧ f b = g b ∧ ∀ q ∈ Ioo a b, f q < g q := by
  have hM : 0 ≤ M := (hq₀.1.trans hq₀.2).le
  set S : Set ℝ := {q ∈ Icc 0 M | f q = g q}
  have hS : IsClosed S := by
    rw [show S = Icc 0 M ∩ (fun q => g q - f q) ⁻¹' {0} from
      Set.ext fun q => by simp [S, sub_eq_zero, eq_comm]]
    exact (hg.sub hf).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have ha : sSup (S ∩ Iic q₀) ∈ S ∩ Iic q₀ :=
    (hS.inter isClosed_Iic).csSup_mem ⟨0, ⟨⟨le_rfl, hM⟩, h0⟩, hq₀.1.le⟩ ⟨q₀, fun _ h => h.2⟩
  have hb : sInf (S ∩ Ici q₀) ∈ S ∩ Ici q₀ :=
    (hS.inter isClosed_Ici).csInf_mem ⟨M, ⟨⟨hM, le_rfl⟩, hM_eq⟩, hq₀.2.le⟩ ⟨q₀, fun _ h => h.2⟩
  refine ⟨_, _, ha.1.1, hb.1.1, ha.2.lt_of_ne fun h => hlt.ne (h ▸ ha.1.2),
    hb.2.lt_of_ne fun h => hlt.ne (h ▸ hb.1.2), ha.1.2, hb.1.2, fun q hq => ?_⟩
  have hqM : q ∈ Icc 0 M := ⟨ha.1.1.1.trans hq.1.le, hq.2.le.trans hb.1.1.2⟩
  exact (hle q hqM).lt_of_ne fun heq => (le_total q q₀).elim
    (fun h => hq.1.not_ge (le_csSup ⟨q₀, fun _ h => h.2⟩ ⟨⟨hqM, heq⟩, h⟩))
    (fun h => hq.2.not_ge (csInf_le ⟨q₀, fun _ h => h.2⟩ ⟨⟨hqM, heq⟩, h⟩))

/-- **Local affineness on strict-gap intervals**: wherever `R q₀ < upperConcaveEnvelope R M q₀`
in `(0, M)`, `upperConcaveEnvelope R M` agrees with a single affine function on an open interval
containing `q₀`. -/
private theorem upperConcaveEnvelope_locally_affine {R : ℝ → ℝ} {M B q₀ : ℝ}
    (hcont : ContinuousOn R (Icc 0 M))
    (hcontHat : ContinuousOn (upperConcaveEnvelope R M) (Icc 0 M))
    (h0 : R 0 = upperConcaveEnvelope R M 0) (hM_eq : R M = upperConcaveEnvelope R M M)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) (hq₀ : q₀ ∈ Ioo 0 M) (hlt : R q₀ < upperConcaveEnvelope R M q₀) :
    ∃ a b m c : ℝ, 0 ≤ a ∧ a < q₀ ∧ q₀ < b ∧ b ≤ M ∧
      ∀ q ∈ Icc a b, upperConcaveEnvelope R M q = m * q + c := by
  set Rhat := upperConcaveEnvelope R M
  have hconc := concaveOn_upperConcaveEnvelope hRB
  obtain ⟨a, b, haM, hbM, ha_lt, hb_gt, ha_eq, hb_eq, hgap⟩ := exists_enclosing_eq_interval hcont
    hcontHat h0 hM_eq (fun q hq => le_upperConcaveEnvelope hRB hq) hq₀ hlt
  have hab : a < b := ha_lt.trans hb_gt
  set m : ℝ := (Rhat b - Rhat a) / (b - a)
  set c : ℝ := Rhat a - m * a
  have hlin_eq : ∀ q, m * q + c = Rhat a + m * (q - a) := fun q => by simp only [c]; ring
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    ((hcont.mono (Icc_subset_Icc haM.1 hbM.2)).sub
      (by fun_prop : ContinuousOn (fun q => m * q + c) _))
  set d : ℝ := R qStar - (m * qStar + c)
  have hd_nn : 0 ≤ d := by
    linarith [show R a - (m * a + c) ≤ d from hqStar_max ⟨le_rfl, hab.le⟩, hlin_eq a, ha_eq]
  have hmaj : ∀ t ∈ Icc 0 M, R t ≤ m * t + (c + d) := fun t ht => by
    by_cases htab : t ∈ Icc a b
    · linarith [show R t - (m * t + c) ≤ d from hqStar_max htab]
    · have hsec := le_secant_outside_of_slope_anti (x := fun q => q) strictMonoOn_id
        (fun _ _ _ hu _ hw huv hvw => hconc.slope_anti_adjacent hu hw huv hvw) haM hbM ht hab
        (by grind)
      linarith [le_upperConcaveEnvelope hRB ht, hlin_eq t]
  have hd_zero : d = 0 := by
    rcases hqStar_mem.1.eq_or_lt with hqa | hlt_a
    · simp only [d, ← hqa, hlin_eq a, ha_eq, Rhat, sub_self, mul_zero, add_zero]
    · rcases hqStar_mem.2.eq_or_lt with hqb | hlt_b
      · simp only [d, hqb, hlin_eq b, m, div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel,
          hb_eq, Rhat, sub_self]
      · linarith [upperConcaveEnvelope_le ⟨haM.1.trans hlt_a.le, hlt_b.le.trans hbM.2⟩ hmaj,
          hgap qStar ⟨hlt_a, hlt_b⟩]
  exact ⟨a, b, m, c, haM.1, ha_lt, hb_gt, hbM.2, fun q hq => le_antisymm
    (by linarith [upperConcaveEnvelope_le ⟨haM.1.trans hq.1, hq.2.trans hbM.2⟩ hmaj])
    ((hlin_eq q).symm ▸ secant_le_concaveOn_inside hconc haM hbM hab hq)⟩

/-- The **right slope** (right directional derivative) of a concave function `G` on `(0, M)`:
`sSup { (G t - G q) / (t - q) | t ∈ (q, M) }`. -/
noncomputable def rightSlope (G : ℝ → ℝ) (M q : ℝ) : ℝ :=
  sSup ((fun t => (G t - G q) / (t - q)) '' Ioo q M)

private theorem rightSlope_le_left_secant {G : ℝ → ℝ} {M s q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hs : s ∈ Icc 0 M) (hq : q ∈ Ioo 0 M) (hsq : s < q) :
    rightSlope G M q ≤ (G q - G s) / (q - s) :=
  csSup_le ((nonempty_Ioo.2 hq.2).image _) fun _ ⟨_, ht, heq⟩ =>
    heq ▸ hG.slope_anti_adjacent hs ⟨(hq.1.trans ht.1).le, ht.2.le⟩ hsq ht.1

private theorem rightSlope_eq_of_hasDerivWithinAt {G : ℝ → ℝ} {M q d : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hq : q ∈ Ioo 0 M) (hd : HasDerivWithinAt G d (Ioi q) q) :
    rightSlope G M q = d := by
  have hbdd : ∀ y ∈ (fun t => (G t - G q) / (t - q)) '' Ioo q M, y ≤ d := by
    rintro _ ⟨t, ht, rfl⟩
    simpa only [slope_def_field] using hG.slope_le_of_hasDerivWithinAt_Ioi
      (Ioo_subset_Icc_self hq) ⟨(hq.1.trans ht.1).le, ht.2.le⟩ ht.1 hd
  refine le_antisymm (csSup_le ((nonempty_Ioo.2 hq.2).image _) hbdd)
    (le_of_tendsto (by simpa only [slope_fun_def_field, self_notMem_Ioi, not_false_eq_true,
      sdiff_singleton_eq_self] using hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_)
  filter_upwards [Ioo_mem_nhdsGT hq.2] with t ht
  exact le_csSup ⟨d, hbdd⟩ ⟨t, ht, rfl⟩

/-- The right slope of a concave function is its right derivative at interior points. -/
private theorem hasDerivWithinAt_rightSlope {G : ℝ → ℝ} {M q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq : q ∈ Ioo 0 M) : HasDerivWithinAt G (rightSlope G M q) (Ioi q) q := by
  have hd :=
    (hG.neg.differentiableWithinAt_Ioi_of_mem_interior (by rwa [interior_Icc])).neg.hasDerivWithinAt
  simp only [neg_neg] at hd
  rwa [rightSlope_eq_of_hasDerivWithinAt hG hq hd]

private theorem antitoneOn_rightSlope {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    AntitoneOn (rightSlope G M) (Ioo 0 M) := fun q₁ hq₁ q₂ hq₂ h12 =>
  h12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt =>
    (rightSlope_le_left_secant hG (Ioo_subset_Icc_self hq₁) hq₂ hlt).trans <| by
      simpa only [slope_def_field] using hG.slope_le_of_hasDerivWithinAt_Ioi
        (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hq₂) hlt (hasDerivWithinAt_rightSlope hG hq₁)

private theorem rightSlope_le_of_le_mul {G : ℝ → ℝ} {M h q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hG0 : G 0 = 0) (hG_le : ∀ t ∈ Icc 0 M, G t ≤ h * t) (hq : q ∈ Ioo 0 M) :
    rightSlope G M q ≤ h := by
  have h1 := rightSlope_le_left_secant hG ⟨le_rfl, (hq.1.trans hq.2).le⟩ hq hq.1
  rw [hG0, sub_zero, sub_zero] at h1
  exact h1.trans ((div_le_iff₀ hq.1).2 (hG_le q (Ioo_subset_Icc_self hq)))

private theorem rightSlope_eq_of_affine {G : ℝ → ℝ} {M a b m c q : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : 0 ≤ a) (hb : b ≤ M) (hq : q ∈ Ioo a b)
    (haff : ∀ t ∈ Icc a b, G t = m * t + c) : rightSlope G M q = m :=
  rightSlope_eq_of_hasDerivWithinAt hG ⟨ha.trans_lt hq.1, hq.2.trans_le hb⟩ <|
    (HasDerivAt.congr_of_eventuallyEq
      (by simpa only [id_eq, mul_one, add_zero] using ((hasDerivAt_id q).const_mul m).add_const c)
      (eventually_of_mem (Icc_mem_nhds hq.1 hq.2) haff)).hasDerivWithinAt

private theorem measurable_rightSlope_Ioo {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    Measurable ((Ioo 0 M).indicator (rightSlope G M)) :=
  indicator_congr (fun q hq =>
    ((hasDerivWithinAt_rightSlope hG hq).derivWithin (uniqueDiffWithinAt_Ioi q)).symm) ▸
    (measurable_derivWithin_Ioi G).indicator measurableSet_Ioo

private theorem integrableOn_rightSlope_and_setIntegral {G : ℝ → ℝ} {M h : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hcont : ContinuousOn G (Icc 0 M))
    (hG0 : G 0 = 0) (hG_le : ∀ q ∈ Icc 0 M, G q ≤ h * q) :
    IntegrableOn (rightSlope G M) (Ioo 0 M) volume ∧
      ∀ q ∈ Icc 0 M, ∫ t in Ioo 0 q, rightSlope G M t = G q := by
  -- `q ↦ h * q - G q` is continuous with nonnegative right derivative `h - rightSlope G M q`.
  have hint : IntegrableOn (rightSlope G M) (Ioc 0 M) volume :=
    ((integrableOn_const (C := h) measure_Ioc_lt_top.ne).sub
      (intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun q => h * q - G q)
        ((by fun_prop : ContinuousOn (fun q => h * q) (Icc 0 M)).sub hcont)
        (fun q hq => by
          simpa only [mul_one] using ((hasDerivAt_id' q).const_mul h).hasDerivWithinAt.fun_sub
            (hasDerivWithinAt_rightSlope hG hq))
        fun q hq => sub_nonneg.2 (rightSlope_le_of_le_mul hG hG0 hG_le hq))).congr_fun
      (fun q _ => sub_sub_cancel h _) measurableSet_Ioc
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, fun q hq => ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.1,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hq.1
      (hcont.mono (Icc_subset_Icc_right hq.2))
      (fun t ht => hasDerivWithinAt_rightSlope hG ⟨ht.1, ht.2.trans_le hq.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).2
        (hint.mono_set (Ioc_subset_Ioc_right hq.2))), hG0, sub_zero]

private theorem upperConcaveEnvelope_le_of_concaveOn {R G : ℝ → ℝ} {M : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hRG : ∀ t ∈ Icc 0 M, R t ≤ G t) {q : ℝ} (hq : q ∈ Ioo 0 M) :
    upperConcaveEnvelope R M q ≤ G q := by
  set m := rightSlope G M q
  have hmin : IsMinOn (fun t => m * t + -G t) (Icc 0 M) q :=
    (((LinearMap.mul ℝ ℝ m).convexOn (convex_Icc 0 M)).add hG.neg).isMinOn_of_rightDeriv_eq_zero
      (by rwa [interior_Icc])
      ((show HasDerivWithinAt (fun t => m * t + -G t) 0 (Ioi q) q by
        simpa only [mul_one, m, add_neg_cancel] using
          ((hasDerivAt_id' q).const_mul m).hasDerivWithinAt.fun_add
            (hasDerivWithinAt_rightSlope hG hq).fun_neg).derivWithin (uniqueDiffWithinAt_Ioi q))
  linarith [upperConcaveEnvelope_le (R := R) (a := m) (b := G q - m * q) (Ioo_subset_Icc_self hq)
    fun t ht => by linarith [hRG t ht, show m * q + -G q ≤ m * t + -G t from hmin ht]]

end ConcaveEnvelope

/-! ### 2. Survival quantile bijection and constructive continuous Myerson ironing -/

section ContinuousIroning

/-- The survival-quantile inverse `V(q) = inf {v ∈ [0, h] | μ((v, ∞)) ≤ q}` mapping quantile
`q ∈ [0, μ(ℝ)]` to the valuation `v ∈ [0, h]` with tail mass `q`. -/
noncomputable def quantileValue (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  sInf {v ∈ Icc 0 h | μ.real (Ioi v) ≤ q}

/-- The **Bulow–Roberts revenue curve** `R(q) = q · V(q)` in survival-quantile space. -/
noncomputable def revenueCurve (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  q * quantileValue μ h q

/-- The **upper concave envelope** `R̂(q)` of the Bulow–Roberts revenue curve `revenueCurve μ h` on
`[0, μ(ℝ)]`. -/
noncomputable def revenueEnvelope (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  upperConcaveEnvelope (revenueCurve μ h) (μ.real univ) q

/-- **Constructive continuous Myerson ironed virtual valuation** `φ̄(v)` ([Myerson1981];
[HartlineKarlin2007], §13.2.2, p. 337): on `(0, h)`, `φ̄(v)` is the right slope of the upper
concave envelope `revenueEnvelope μ h` evaluated at the survival quantile `μ((v, ∞))`; at and above
`h`, `φ̄(v) = v`; for `v ≤ 0`, `φ̄(v) = 0`. -/
@[expose] noncomputable def ironedVirtualValue (μ : Measure ℝ) (h v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else if v < h then rightSlope (revenueEnvelope μ h) (μ.real univ) (μ.real (Ioi v))
  else v

namespace HasValueDensity

variable {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}

private theorem ae_mem_Ioo (hμ : HasValueDensity μ f h) : ∀ᵐ v ∂μ, v ∈ Ioo 0 h := by
  have := hμ.nullSingletonClass
  filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h] with v hv hv0 hvh
  exact ⟨hv.1.lt_of_ne' hv0, hv.2.lt_of_ne hvh⟩

private theorem measure_Ioo_pos (hμ : HasValueDensity μ f h) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ h) (hab : a < b) : 0 < μ (Ioo a b) := by
  rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal,
    Measure.restrict_apply (measurableSet_support hμ.measurable.coe_nnreal_ennreal),
    inter_eq_right.2 fun v hv => by
      simpa only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero] using
        (hμ.pos v ⟨ha.trans_lt hv.1, hv.2.trans_le hb⟩).ne',
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

/-- If `μ` has a value density on `[0, h]` with `0 < h`, then `μ` has strictly positive total
mass `0 < μ.real univ`. -/
theorem measureReal_univ_pos [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 < h) :
    0 < μ.real univ :=
  ENNReal.toReal_pos
    ((hμ.measure_Ioo_pos le_rfl le_rfl hh).trans_le (measure_mono (subset_univ _))).ne'
    (measure_ne_top μ univ)

/-- The survival tail `v ↦ μ.real (Ioi v)` is strictly decreasing on `[0, h]`. -/
theorem strictAntiOn_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) :
    StrictAntiOn (fun v => μ.real (Ioi v)) (Icc 0 h) := fun v₁ hv₁ v₂ hv₂ h12 => by
  have hpos : 0 < μ.real (Ioc v₁ v₂) := ENNReal.toReal_pos
    ((hμ.measure_Ioo_pos hv₁.1 hv₂.2 h12).trans_le (measure_mono Ioo_subset_Ioc_self)).ne'
    (measure_ne_top μ _)
  have hadd : μ.real (Ioi v₁) = μ.real (Ioc v₁ v₂) + μ.real (Ioi v₂) := by
    rw [← Ioc_union_Ioi_eq_Ioi h12.le, measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  linarith

/-- The survival tail `v ↦ μ.real (Ioi v)` is continuous everywhere on `ℝ`. -/
theorem continuous_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) :
    Continuous fun v => μ.real (Ioi v) := by
  have := hμ.nullSingletonClass
  refine continuous_iff_continuousAt.2 fun v => ?_
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    ((integrable_const (1 : ℝ)).integrableOn
      (s := Ioi (v - 1))).continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds (sub_one_lt v))

theorem measureReal_Ioi_zero (hμ : HasValueDensity μ f h) :
    μ.real (Ioi 0) = μ.real univ :=
  measureReal_congr (ae_eq_univ.2 hμ.ae_pos)

theorem measureReal_Ioi_of_ge (hμ : HasValueDensity μ f h) {v : ℝ}
    (hv : h ≤ v) : μ.real (Ioi v) = 0 := by
  rw [measureReal_def, hμ.measure_Ioi_eq_zero hv, ENNReal.toReal_zero]

private theorem quantileValue_spec [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) :
    quantileValue μ h q ∈ Icc 0 h ∧ μ.real (Ioi (quantileValue μ h q)) = q := by
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := intermediate_value_Icc' hh hμ.continuous_measureReal_Ioi.continuousOn
    (by rwa [hμ.measureReal_Ioi_zero, hμ.measureReal_Ioi_of_ge le_rfl])
  have hset : {v ∈ Icc 0 h | μ.real (Ioi v) ≤ q} = Icc v₀ h := by
    ext v
    exact ⟨fun ⟨hv, hle⟩ => ⟨not_lt.1 fun hlt =>
        hle.not_gt (hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi hv hv₀ hlt), hv.2⟩,
      fun hv => ⟨⟨hv₀.1.trans hv.1, hv.2⟩,
        hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi.antitoneOn hv₀ ⟨hv₀.1.trans hv.1, hv.2⟩ hv.1⟩⟩
  rw [quantileValue, hset, csInf_Icc hv₀.2]
  exact ⟨hv₀, hv₀_eq⟩

theorem quantileValue_mem_Icc [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) : quantileValue μ h q ∈ Icc 0 h :=
  (hμ.quantileValue_spec hh hq).1

theorem measureReal_Ioi_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) : μ.real (Ioi (quantileValue μ h q)) = q :=
  (hμ.quantileValue_spec hh hq).2

theorem quantileValue_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {v : ℝ} (hv : v ∈ Icc 0 h) : quantileValue μ h (μ.real (Ioi v)) = v :=
  have hq : μ.real (Ioi v) ∈ Icc 0 (μ.real univ) :=
    ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  hμ.strictAntiOn_measureReal_Ioi.injOn (hμ.quantileValue_mem_Icc (hv.1.trans hv.2) hq) hv
    (hμ.measureReal_Ioi_quantileValue (hv.1.trans hv.2) hq)

private theorem revenueCurve_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {v : ℝ} (hv : v ∈ Icc 0 h) : v * μ.real (Ioi v) = revenueCurve μ h (μ.real (Ioi v)) := by
  rw [revenueCurve, hμ.quantileValue_measureReal_Ioi hv, mul_comm]

theorem quantileValue_zero [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    quantileValue μ h 0 = h := by
  simpa only [hμ.measureReal_Ioi_of_ge le_rfl] using
    hμ.quantileValue_measureReal_Ioi ⟨hh, le_rfl⟩

theorem quantileValue_total [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    quantileValue μ h (μ.real univ) = 0 := by
  simpa only [hμ.measureReal_Ioi_zero] using hμ.quantileValue_measureReal_Ioi ⟨le_rfl, hh⟩

theorem strictAntiOn_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    StrictAntiOn (quantileValue μ h) (Icc 0 (μ.real univ)) := fun q₁ hq₁ q₂ hq₂ h12 =>
  lt_of_not_ge fun hge => h12.not_ge <| by
    simpa only [hμ.measureReal_Ioi_quantileValue hh hq₁,
      hμ.measureReal_Ioi_quantileValue hh hq₂] using
      hμ.strictAntiOn_measureReal_Ioi.antitoneOn (hμ.quantileValue_mem_Icc hh hq₁)
        (hμ.quantileValue_mem_Icc hh hq₂) hge

private theorem quantileValue_mem_Ioo [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 ≤ h) {q : ℝ} (hq : q ∈ Ioo 0 (μ.real univ)) : quantileValue μ h q ∈ Ioo 0 h :=
  ⟨hμ.quantileValue_total hh ▸
      hμ.strictAntiOn_quantileValue hh (Ioo_subset_Icc_self hq) ⟨(hq.1.trans hq.2).le, le_rfl⟩ hq.2,
    (hμ.strictAntiOn_quantileValue hh ⟨le_rfl, (hq.1.trans hq.2).le⟩ (Ioo_subset_Icc_self hq)
      hq.1).trans_eq (hμ.quantileValue_zero hh)⟩

theorem continuousOn_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    ContinuousOn (quantileValue μ h) (Icc 0 (μ.real univ)) := by
  let e : Icc 0 h ≃ Icc 0 (μ.real univ) :=
    { toFun := fun v => ⟨μ.real (Ioi v.val), measureReal_nonneg, measureReal_mono (subset_univ _)⟩
      invFun := fun q => ⟨quantileValue μ h q.val, hμ.quantileValue_mem_Icc hh q.property⟩
      left_inv := fun v => Subtype.ext (hμ.quantileValue_measureReal_Ioi v.property)
      right_inv := fun q => Subtype.ext (hμ.measureReal_Ioi_quantileValue hh q.property) }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp
    (show Continuous e from
      (hμ.continuous_measureReal_Ioi.comp continuous_subtypeVal).subtype_mk _
    ).homeoOfEquivCompactToT2.continuous_symm

/-- **Quantile pushforward identity:** the survival-quantile map `v ↦ μ.real (Ioi v)` pushes `μ`
forward to Lebesgue measure restricted to `[0, μ(ℝ)]`. -/
theorem measurePreserving_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 ≤ h) :
    MeasurePreserving (fun v => μ.real (Ioi v)) μ (volume.restrict (Icc 0 (μ.real univ))) := by
  have hmeas : Measurable fun v => μ.real (Ioi v) := hμ.continuous_measureReal_Ioi.measurable
  refine ⟨hmeas, Measure.ext_of_Iic _ _ fun q => ?_⟩
  have hnull := hμ.nullSingletonClass
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    ← Ici_inter_Iic, inter_left_comm, Iic_inter_Iic, Ici_inter_Iic, Real.volume_Icc, sub_zero]
  rcases lt_or_ge q 0 with hq0 | hq0
  · rw [show (fun v => μ.real (Ioi v)) ⁻¹' Iic q = ∅ from
        eq_empty_of_forall_notMem fun _ hv => (hq0.trans_le measureReal_nonneg).not_ge hv,
      measure_empty, ENNReal.ofReal_eq_zero.2 (inf_le_left.trans hq0.le)]
  · rcases le_or_gt q (μ.real univ) with hqM | hqM
    · set v₀ := quantileValue μ h q
      have hv₀ := hμ.quantileValue_spec hh ⟨hq0, hqM⟩
      have hae : ((fun v => μ.real (Ioi v)) ⁻¹' Iic q : Set ℝ) =ᵐ[μ] Ioi v₀ := by
        filter_upwards [hμ.ae_mem, μ.ae_ne v₀] with v hv hvne
        exact ⟨fun hle => (lt_or_gt_of_ne hvne).resolve_left fun hlt =>
            hle.not_gt (hv₀.2 ▸ hμ.strictAntiOn_measureReal_Ioi hv hv₀.1 hlt),
          fun hgt => hv₀.2 ▸ hμ.strictAntiOn_measureReal_Ioi.antitoneOn hv₀.1 hv hgt.le⟩
      rw [measure_congr hae, inf_eq_left.2 hqM, ← hv₀.2, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · rw [show (fun v => μ.real (Ioi v)) ⁻¹' Iic q = univ from
          eq_univ_of_forall fun _ => (measureReal_mono (subset_univ _)).trans hqM.le,
        inf_eq_right.2 hqM.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private theorem revenueCurve_props [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    ContinuousOn (revenueCurve μ h) (Icc 0 (μ.real univ)) ∧
      revenueCurve μ h 0 = 0 ∧ revenueCurve μ h (μ.real univ) = 0 ∧
      (∀ q ∈ Icc 0 (μ.real univ), 0 ≤ revenueCurve μ h q) ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ h * q) ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ μ.real univ * h) :=
  ⟨continuousOn_id.mul (hμ.continuousOn_quantileValue hh),
    by simp only [revenueCurve, zero_mul],
    by simp only [revenueCurve, hμ.quantileValue_total hh, mul_zero],
    fun q hq => mul_nonneg hq.1 (hμ.quantileValue_mem_Icc hh hq).1,
    fun q hq => (mul_comm q _).trans_le <|
      mul_le_mul_of_nonneg_right (hμ.quantileValue_mem_Icc hh hq).2 hq.1,
    fun q hq => mul_le_mul hq.2 (hμ.quantileValue_mem_Icc hh hq).2
      (hμ.quantileValue_mem_Icc hh hq).1 measureReal_nonneg⟩

private theorem measureReal_Ioi_mem_Ioo [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {v : ℝ} (hv : v ∈ Ioo 0 h) : μ.real (Ioi v) ∈ Ioo 0 (μ.real univ) :=
  ⟨hμ.measureReal_Ioi_of_ge le_rfl ▸
      hμ.strictAntiOn_measureReal_Ioi (Ioo_subset_Icc_self hv) ⟨(hv.1.trans hv.2).le, le_rfl⟩ hv.2,
    hμ.measureReal_Ioi_zero ▸
      hμ.strictAntiOn_measureReal_Ioi ⟨le_rfl, (hv.1.trans hv.2).le⟩ (Ioo_subset_Icc_self hv) hv.1⟩

private theorem revenueEnvelope_props [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) :
    0 < μ.real univ ∧ ConcaveOn ℝ (Icc 0 (μ.real univ)) (revenueEnvelope μ h) ∧
      ContinuousOn (revenueEnvelope μ h) (Icc 0 (μ.real univ)) ∧
      revenueEnvelope μ h 0 = 0 ∧ revenueEnvelope μ h (μ.real univ) = 0 ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ h * q) ∧
      IntegrableOn (rightSlope (revenueEnvelope μ h) (μ.real univ)) (Ioo 0 (μ.real univ)) volume ∧
      (∀ q ∈ Icc 0 (μ.real univ),
        ∫ t in Ioo 0 q, rightSlope (revenueEnvelope μ h) (μ.real univ) t =
          revenueEnvelope μ h q) := by
  obtain ⟨hcont, hR0, hRM, hRnn, hRle_h, hRB⟩ := hμ.revenueCurve_props hh.le
  have hM := hμ.measureReal_univ_pos hh
  have hconc := concaveOn_upperConcaveEnvelope hRB
  have hcontEnv := continuousOn_upperConcaveEnvelope hM hcont hR0 hRM hRnn hRB
  have hEnv0 := (upperConcaveEnvelope_zero_of_continuous hM hcont hR0 hRnn hRB).1
  have hEnv_le : ∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ h * q := fun q hq =>
    (upperConcaveEnvelope_le (a := h) (b := 0) hq fun t ht =>
      (hRle_h t ht).trans_eq (add_zero _).symm).trans_eq (add_zero _)
  have ⟨hr_int, hr_set⟩ := integrableOn_rightSlope_and_setIntegral hconc hcontEnv hEnv0 hEnv_le
  exact ⟨hM, hconc, hcontEnv, hEnv0,
    (upperConcaveEnvelope_right_of_continuous hM hcont hRM hRnn hRB).1, hEnv_le, hr_int, hr_set⟩

/-- The constructed `ironedVirtualValue μ h` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_ironedVirtualValue_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) : MonotoneOn (ironedVirtualValue μ h) (Ioi 0) := by
  obtain ⟨_, hconc, _, hEnv0, _, hEnv_le, _, _⟩ := hμ.revenueEnvelope_props hh
  intro v₁ hv₁ v₂ hv₂ h12
  simp only [ironedVirtualValue, not_le.2 hv₁, not_le.2 hv₂, ↓reduceIte]
  split_ifs with h1h h2h h2h
  · exact antitoneOn_rightSlope hconc (hμ.measureReal_Ioi_mem_Ioo ⟨hv₂, h2h⟩)
      (hμ.measureReal_Ioi_mem_Ioo ⟨hv₁, h1h⟩)
      (hμ.strictAntiOn_measureReal_Ioi.antitoneOn ⟨hv₁.le, h1h.le⟩ ⟨hv₂.le, h2h.le⟩ h12)
  · exact (rightSlope_le_of_le_mul hconc hEnv0 hEnv_le
      (hμ.measureReal_Ioi_mem_Ioo ⟨hv₁, h1h⟩)).trans (not_lt.1 h2h)
  · linarith
  · exact h12

private theorem setIntegral_Ioi_eq_setIntegral_Ioo_quantile [IsFiniteMeasure μ]
    (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) {g ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hmatch : ∀ z ∈ Ioo 0 h, g z = ψ (μ.real (Ioi z))) {w : ℝ} (hw : w ∈ Icc 0 h) :
    ∫ z in Ioi w, g z ∂μ = ∫ t in Ioo 0 (μ.real (Ioi w)), ψ t := by
  have hmp := hμ.measurePreserving_measureReal_Ioi hh
  have hnull := hμ.nullSingletonClass
  have hae : (Ioi w).indicator g =ᵐ[μ] fun z =>
      (Ioo 0 (μ.real (Ioi w))).indicator ψ (μ.real (Ioi z)) := by
    filter_upwards [hμ.ae_mem_Ioo, μ.ae_ne w] with z hz hzw
    rcases lt_or_gt_of_ne hzw with hlt | hgt
    · rw [indicator_of_notMem (s := Ioi w) hlt.not_gt, indicator_of_notMem (s := Ioo _ _) fun hm =>
        hm.2.not_ge (hμ.strictAntiOn_measureReal_Ioi (Ioo_subset_Icc_self hz) hw hlt).le]
    · rw [indicator_of_mem (s := Ioi w) hgt, indicator_of_mem (s := Ioo _ _)
        ⟨(hμ.measureReal_Ioi_mem_Ioo hz).1,
          hμ.strictAntiOn_measureReal_Ioi hw (Ioo_subset_Icc_self hz) hgt⟩, hmatch z hz]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae,
    ← integral_map hmp.measurable.aemeasurable
      (hψ_meas.indicator measurableSet_Ioo).aestronglyMeasurable,
    hmp.map_eq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (measureReal_mono (subset_univ _))))]

/-- Tail integral of `ironedVirtualValue μ h` over `(v, ∞)` equals the upper concave envelope
`revenueEnvelope μ h (μ.real (Ioi v))`. -/
theorem setIntegral_Ioi_ironedVirtualValue_eq [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in Ioi v, ironedVirtualValue μ h z ∂μ = revenueEnvelope μ h (μ.real (Ioi v)) := by
  obtain ⟨_, hconc, _, _, _, _, _, hr_set⟩ := hμ.revenueEnvelope_props hh
  rw [hμ.setIntegral_Ioi_eq_setIntegral_Ioo_quantile hh.le (measurable_rightSlope_Ioo hconc)
    (fun z hz => by simp only [ironedVirtualValue, not_le.2 hz.1, hz.2, ↓reduceIte,
      indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hz)]) hv,
    setIntegral_congr_fun measurableSet_Ioo fun t ht => indicator_of_mem
      (show t ∈ Ioo 0 (μ.real univ) from
        ⟨ht.1, ht.2.trans_le (measureReal_mono (subset_univ _))⟩) _,
    hr_set _ ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩]

private theorem setIntegral_Ioi_zero (hμ : HasValueDensity μ f h) (g : ℝ → ℝ) :
    ∫ z in Ioi 0, g z ∂μ = ∫ z, g z ∂μ := by
  rw [Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ.ae_pos]

/-- **Constructive continuous Myerson ironing theorem** ([Myerson1981]; [HartlineKarlin2007],
§13.2.2, p. 337): for **every** finite measure `μ` with density `f` on `[0, h]` (`0 < h`),
with no regularity or bounded-density assumptions, `ironedVirtualValue μ h` satisfies
`IsIronedVirtualValue μ f h (ironedVirtualValue μ h)`. -/
theorem isIronedVirtualValue_ironedVirtualValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) : IsIronedVirtualValue μ f h (ironedVirtualValue μ h) := by
  obtain ⟨hcont, hR0, hRM, _, _, hRB⟩ := hμ.revenueCurve_props hh.le
  obtain ⟨_, hconc, hcontEnv, hEnv0, hEnvM, _, hr_int, _⟩ := hμ.revenueEnvelope_props hh
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator (rightSlope (revenueEnvelope μ h) (μ.real univ))
  have hmeas : Measurable (ironedVirtualValue μ h) := by
    rw [show ironedVirtualValue μ h = fun v =>
        if v ≤ 0 then 0 else if v < h then ψ (μ.real (Ioi v)) else v from funext fun v => by
      simp only [ironedVirtualValue]
      split_ifs with hv0 hvh
      · rfl
      · exact (indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo ⟨not_le.1 hv0, hvh⟩) _).symm
      · rfl]
    exact Measurable.ite measurableSet_Iic measurable_const <| Measurable.ite measurableSet_Iio
      ((measurable_rightSlope_Ioo hconc).comp hμ.continuous_measureReal_Ioi.measurable)
      measurable_id
  have hint : Integrable (ironedVirtualValue μ h) μ := by
    have hψ_int : IntegrableOn ψ (Icc 0 (μ.real univ)) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hr_int.congr_fun (fun q hq => (indicator_of_mem hq _).symm) measurableSet_Ioo
    refine ((hμ.measurePreserving_measureReal_Ioi hh.le).integrable_comp_of_integrable
      hψ_int).congr <| hμ.ae_mem_Ioo.mono fun v hv => by
      simp only [Function.comp_apply, ironedVirtualValue, not_le.2 hv.1, hv.2, ↓reduceIte, ψ,
        indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hv)]
  refine ⟨inferInstance, hμ.integrable_virtualValue, hmeas, hint,
    (hμ.monotoneOn_ironedVirtualValue_Ioi hh).mono Ioc_subset_Ioi_self, ?_, ?_, ?_⟩
  · intro v hv
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1, hμ.setIntegral_Ioi_ironedVirtualValue_eq hh hv,
      hμ.revenueCurve_measureReal_Ioi hv]
    exact le_upperConcaveEnvelope hRB ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  · rw [← hμ.setIntegral_Ioi_zero, ← hμ.setIntegral_Ioi_zero,
      hμ.setIntegral_Ioi_virtualValue_eq le_rfl, zero_mul,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh ⟨le_rfl, hh.le⟩,
      hμ.measureReal_Ioi_zero, hEnvM]
  · intro v hv hlt
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1.le,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh (Ioo_subset_Icc_self hv),
      hμ.revenueCurve_measureReal_Ioi (Ioo_subset_Icc_self hv)] at hlt
    obtain ⟨a, b, m, c, ha0, haq, hqb, hbM, haff⟩ :=
      upperConcaveEnvelope_locally_affine hcont hcontEnv (hR0.trans hEnv0.symm)
        (hRM.trans hEnvM.symm) hRB (hμ.measureReal_Ioi_mem_Ioo hv) hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
      (hμ.continuous_measureReal_Ioi.continuousAt.preimage_mem_nhds (Ioo_mem_nhds haq hqb))
      (Ioo_mem_nhds hv.1 hv.2)
    refine ⟨δ, hδ, fun z _ hzv => ?_⟩
    obtain ⟨hqz, hz⟩ := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hzv)
    simp only [ironedVirtualValue, not_le.2 hz.1, hz.2, not_le.2 hv.1, hv.2, ↓reduceIte,
      rightSlope_eq_of_affine hconc ha0 hbM hqz haff,
      rightSlope_eq_of_affine hconc ha0 hbM ⟨haq, hqb⟩ haff]

end HasValueDensity

/-- Shared quantile pullback of an arbitrary `IsIronedVirtualValue μ f h φBar`: measurability,
integrability on `ℝ`, and the tail-integral representation via `∫ t in 0..μ.real (Ioi w), ψ t`. -/
private theorem IsIronedVirtualValue.quantilePullback_props {μ : Measure ℝ}
    {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    (hφ : IsIronedVirtualValue μ f h φBar) :
    let ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
    Measurable ψ ∧ Integrable ψ volume ∧
      ∀ w ∈ Icc 0 h, ∫ z in Ioi w, φBar z ∂μ = ∫ t in (0 : ℝ)..(μ.real (Ioi w)), ψ t := by
  have := hφ.isFiniteMeasure
  intro ψ
  have hmp := hμ.measurePreserving_measureReal_Ioi hh
  have hmatch : ∀ z ∈ Ioo 0 h, φBar z = ψ (μ.real (Ioi z)) := fun z hz => by
    simp only [ψ, indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hz),
      hμ.quantileValue_measureReal_Ioi (Ioo_subset_Icc_self hz)]
  have hψ_meas : Measurable ψ := by
    rw [show ψ = (Ioo 0 (μ.real univ)).indicator
        (fun q => φBar (quantileValue μ h (projIcc 0 (μ.real univ) measureReal_nonneg q))) from
      indicator_congr fun q hq => by
        rw [projIcc_of_mem measureReal_nonneg (Ioo_subset_Icc_self hq)]]
    exact (hφ.measurable.comp ((hμ.continuousOn_quantileValue hh).comp_continuous (by fun_prop)
      fun _ => Subtype.prop _).measurable).indicator measurableSet_Ioo
  have hψ_int : Integrable ψ volume := by
    have hmap : Integrable ψ (volume.restrict (Icc 0 (μ.real univ))) := hmp.map_eq ▸
      (integrable_map_measure hψ_meas.aestronglyMeasurable hmp.measurable.aemeasurable).2
        (hφ.integrable.congr (hμ.ae_mem_Ioo.mono hmatch))
    simpa only [ψ, indicator_indicator, inter_self] using
      (IntegrableOn.mono_set hmap Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine ⟨hψ_meas, hψ_int, fun w hw => ?_⟩
  rw [hμ.setIntegral_Ioi_eq_setIntegral_Ioo_quantile hh hψ_meas hmatch hw,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le measureReal_nonneg]

/-- **Uniqueness of cumulative tail integrals for any continuous `IsIronedVirtualValue`:** every
`φBar` satisfying `IsIronedVirtualValue μ f h φBar` has tail integral
`∫ z in Ioi v, φBar z ∂μ = revenueEnvelope μ h (μ.real (Ioi v))` for all `v ∈ [0, h]`. -/
theorem IsIronedVirtualValue.setIntegral_Ioi_eq_revenueEnvelope {μ : Measure ℝ}
    {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h) (hh : 0 < h)
    (hφ : IsIronedVirtualValue μ f h φBar) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in Ioi v, φBar z ∂μ = revenueEnvelope μ h (μ.real (Ioi v)) := by
  have := hφ.isFiniteMeasure
  obtain ⟨_, _, _, _, _, hRB⟩ := hμ.revenueCurve_props hh.le
  obtain ⟨_, hconcEnv, hcontEnv, hEnv0, hEnvM, _, _, _⟩ := hμ.revenueEnvelope_props hh
  obtain ⟨_, hψ_int, hG_eq⟩ := hφ.quantilePullback_props hμ hh.le
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
  set G : ℝ → ℝ := fun q => ∫ t in (0 : ℝ)..q, ψ t
  have hdiff : ∀ {p q : ℝ}, p ≤ q → G q - G p = ∫ t in Ioo p q, ψ t := fun {p q} hpq => by
    rw [intervalIntegral.integral_interval_sub_left hψ_int.intervalIntegrable
      hψ_int.intervalIntegrable, intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
  have hψ_anti : AntitoneOn ψ (Ioo 0 (μ.real univ)) := fun q₁ hq₁ q₂ hq₂ h12 => by
    simp only [ψ, indicator_of_mem hq₁, indicator_of_mem hq₂]
    exact hφ.monotoneOn (Ioo_subset_Ioc_self (hμ.quantileValue_mem_Ioo hh.le hq₂))
      (Ioo_subset_Ioc_self (hμ.quantileValue_mem_Ioo hh.le hq₁))
      ((hμ.strictAntiOn_quantileValue hh.le).antitoneOn
        (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hq₂) h12)
  have hG_conc : ConcaveOn ℝ (Icc 0 (μ.real univ)) G :=
    concaveOn_of_slope_anti_adjacent (convex_Icc 0 (μ.real univ)) fun {x y z} hx hz hxy hyz => by
      have hy : y ∈ Ioo 0 (μ.real univ) := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
      rw [hdiff hyz.le, hdiff hxy.le]
      refine le_trans (b := ψ y) ((div_le_iff₀ (sub_pos.2 hyz)).2 ?_)
        ((le_div_iff₀ (sub_pos.2 hxy)).2 ?_)
      · simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hyz.le, smul_eq_mul,
          mul_comm] using
          setIntegral_mono_on hψ_int.integrableOn (integrableOn_const measure_Ioo_lt_top.ne)
            measurableSet_Ioo fun t ht => hψ_anti hy ⟨hy.1.trans ht.1, ht.2.trans_le hz.2⟩ ht.1.le
      · simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hxy.le, smul_eq_mul,
          mul_comm] using
          setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hψ_int.integrableOn
            measurableSet_Ioo fun t ht => hψ_anti ⟨hx.1.trans_lt ht.1, ht.2.trans hy.2⟩ hy ht.2.le
  have hRG : ∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ G q := fun q hq => by
    have hvq := hμ.quantileValue_mem_Icc hh.le hq
    simpa only [hμ.setIntegral_Ioi_virtualValue_eq hvq.1, hG_eq _ hvq,
      hμ.measureReal_Ioi_quantileValue hh.le hq, revenueCurve, mul_comm] using
      hφ.setIntegral_Ioi_le _ hvq
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hGM : G (μ.real univ) = 0 := by
    rw [← hμ.measureReal_Ioi_zero, show G (μ.real (Ioi 0)) = ∫ z in Ioi 0, φBar z ∂μ from
        (hG_eq 0 ⟨le_rfl, hh.le⟩).symm, hμ.setIntegral_Ioi_zero,
      ← hφ.integral_eq, ← hμ.setIntegral_Ioi_zero, hμ.setIntegral_Ioi_virtualValue_eq le_rfl,
      zero_mul]
  have hEnv_le_G : ∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ G q := fun q hq =>
    hq.1.eq_or_lt.elim (fun h => by rw [← h, hEnv0, hG0]) fun hq0 =>
      hq.2.eq_or_lt.elim (fun h => by rw [h, hEnvM, hGM]) fun hqM =>
        upperConcaveEnvelope_le_of_concaveOn hG_conc hRG ⟨hq0, hqM⟩
  rw [hG_eq v hv]
  set q₀ := μ.real (Ioi v)
  have hq₀ : q₀ ∈ Icc 0 (μ.real univ) := ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  refine le_antisymm ?_ (hEnv_le_G q₀ hq₀)
  by_contra hlt
  have hstrict : revenueEnvelope μ h q₀ < G q₀ := not_le.1 hlt
  obtain ⟨a, b, haM, hbM, ha_lt, hb_gt, ha_eq, hb_eq, hgap⟩ :=
    exists_enclosing_eq_interval hcontEnv (hψ_int.continuous_primitive 0).continuousOn
      (hEnv0.trans hG0.symm) (hEnvM.trans hGM.symm) hEnv_le_G
      ⟨hq₀.1.lt_of_ne fun h => by linarith [h ▸ hstrict],
        hq₀.2.lt_of_ne fun h => by linarith [h ▸ hstrict]⟩ hstrict
  have hψ_lc : IsLocallyConstant fun q : Ioo a b => ψ q :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun q => by
      refine (continuous_subtypeVal.continuousAt (x := q)).eventually (p := fun t => ψ t = ψ q) ?_
      have hqM : q.val ∈ Ioo 0 (μ.real univ) :=
        ⟨haM.1.trans_lt q.property.1, q.property.2.trans_le hbM.2⟩
      have hvq := hμ.quantileValue_mem_Ioo hh.le hqM
      obtain ⟨δ, hδ, hconst_v⟩ := hφ.locallyConstant_of_lt _ hvq <| by
        rw [hμ.setIntegral_Ioi_virtualValue_eq hvq.1.le, hG_eq _ (Ioo_subset_Icc_self hvq),
          hμ.measureReal_Ioi_quantileValue hh.le (Ioo_subset_Icc_self hqM), mul_comm]
        exact (le_upperConcaveEnvelope hRB (Ioo_subset_Icc_self hqM)).trans_lt
          (hgap q.val q.property)
      filter_upwards [Ioo_mem_nhds hqM.1 hqM.2,
        ((hμ.continuousOn_quantileValue hh.le).continuousAt
          (Icc_mem_nhds hqM.1 hqM.2)).eventually (Metric.ball_mem_nhds _ hδ)] with t htM hball
      simp only [ψ, indicator_of_mem htM, indicator_of_mem hqM]
      exact hconst_v _ (Ioo_subset_Ioc_self (hμ.quantileValue_mem_Ioo hh.le htM))
        (by simpa only [Metric.mem_ball, Real.dist_eq] using hball)
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hG_seg : ∀ {r : ℝ}, a < r → r ≤ b → G r - G a = ψ q₀ * (r - a) := fun {r} har hrb => by
    rw [hdiff har.le, setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      hψ_lc.apply_eq_of_preconnectedSpace ⟨t, ht.1, ht.2.trans_le hrb⟩ ⟨q₀, ha_lt, hb_gt⟩,
      setIntegral_const, Real.volume_real_Ioo_of_le har.le, smul_eq_mul, mul_comm]
  have hab := ha_lt.trans hb_gt
  have hsec := secant_le_concaveOn_inside hconcEnv haM hbM hab ⟨ha_lt.le, hb_gt.le⟩
  rw [ha_eq, hb_eq, hG_seg hab le_rfl, mul_div_cancel_right₀ _ (sub_pos.2 hab).ne'] at hsec
  linarith [hG_seg ha_lt hb_gt.le]

/-- **Pointwise uniqueness at continuity points:** if `φBar` satisfies
`IsIronedVirtualValue μ f h φBar` and is continuous at `v ∈ (0, h)`, then
`ironedVirtualValue μ h v = φBar v`. -/
theorem IsIronedVirtualValue.eq_ironedVirtualValue_of_continuousAt {μ : Measure ℝ}
    {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h) (hh : 0 < h)
    (hφ : IsIronedVirtualValue μ f h φBar) {v : ℝ} (hv : v ∈ Ioo 0 h)
    (hcont : ContinuousAt φBar v) : ironedVirtualValue μ h v = φBar v := by
  have := hφ.isFiniteMeasure
  obtain ⟨hψ_meas, hψ_int, htail_pull⟩ := hφ.quantilePullback_props hμ hh.le
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
  set q₀ : ℝ := μ.real (Ioi v)
  have hq₀ := hμ.measureReal_Ioi_mem_Ioo hv
  have hqV : quantileValue μ h q₀ = v := hμ.quantileValue_measureReal_Ioi (Ioo_subset_Icc_self hv)
  have hψ_cont : ContinuousAt ψ q₀ :=
    ((hqV.symm ▸ hcont).comp <| (hμ.continuousOn_quantileValue hh.le).continuousAt
      (Icc_mem_nhds hq₀.1 hq₀.2)).congr <|
      eventually_of_mem (Ioo_mem_nhds hq₀.1 hq₀.2) fun q hq => (indicator_of_mem hq _).symm
  have hderiv_env : HasDerivAt (revenueEnvelope μ h) (φBar v) q₀ := by
    rw [← hqV, ← indicator_of_mem hq₀ (fun t => φBar (quantileValue μ h t))]
    refine (intervalIntegral.integral_hasDerivAt_right (a := 0) hψ_int.intervalIntegrable
      hψ_meas.stronglyMeasurable.stronglyMeasurableAtFilter hψ_cont).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hq₀.1 hq₀.2] with q hq
    have hvq := hμ.quantileValue_mem_Icc hh.le (Ioo_subset_Icc_self hq)
    have heq := (hφ.setIntegral_Ioi_eq_revenueEnvelope hμ hh hvq).symm.trans (htail_pull _ hvq)
    rwa [hμ.measureReal_Ioi_quantileValue hh.le (Ioo_subset_Icc_self hq)] at heq
  simp only [ironedVirtualValue, not_le.2 hv.1, hv.2, ↓reduceIte]
  exact rightSlope_eq_of_hasDerivWithinAt
    (concaveOn_upperConcaveEnvelope (hμ.revenueCurve_props hh.le).2.2.2.2.2) hq₀
    hderiv_env.hasDerivWithinAt

end ContinuousIroning

/-! ### 3. Constructive discrete Myerson ironing (Exercise 13.3) -/

section DiscreteIroning

private theorem sum_prod_weight_apply_update_eq {ι M : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)] [CommSemiring M]
    (w : ∀ j, α j → M) (hw : ∀ i, ∑ r : α i, w i r = 1)
    (F : ∀ i, (∀ j, α j) → α i → M) :
    (∑ k : ∀ j, α j, (∏ j, w j (k j)) * ∑ i, F i k (k i)) =
      ∑ i, ∑ k : ∀ j, α j, (∏ j, w j (k j)) *
        ∑ r : α i, w i r * F i (Function.update k i r) r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinv : Function.Involutive fun p : (∀ j, α j) × α i =>
      (Function.update p.1 i p.2, p.1 i) := fun p => by simp
  calc ∑ k : ∀ j, α j, (∏ j, w j (k j)) * F i k (k i)
      = ∑ p : (∀ j, α j) × α i, (∏ j, w j (p.1 j)) * w i p.2 * F i p.1 (p.1 i) := by
        simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, hw i, mul_one]
    _ = ∑ p : (∀ j, α j) × α i,
          (∏ j, w j (p.1 j)) * (w i p.2 * F i (Function.update p.1 i p.2) p.2) :=
        (Fintype.sum_equiv hinv.toPerm _ _ fun p => by
          simp only [Function.Involutive.coe_toPerm, Function.update_self,
            Finset.prod_apply_update_of_mem (Finset.mem_univ i) w]
          rw [← Finset.mul_prod_erase _ (fun j => w j (p.1 j)) (Finset.mem_univ i)]
          ac_rfl).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- **Unconditional discrete Myerson optimal auction theorem** ([Myerson1981];
[HartlineKarlin2007], Exercise 13.3, p. 360).

Given independent finite-support priors `D : ∀ i, DiscretePrior (m i)`, if
`x : (∀ i, Fin (m i + 1)) → ι → ℝ` maximizes discrete ironed virtual welfare
`∑ᵢ (D i).ironedVirtualValue (k i) * y i` over `X` at every grid profile `k` and is constant across
every pooled adjacent step of `(D i).ironedVirtualValue`, then pairing `x` with coordinatewise
discrete envelope payments achieves at least the expected revenue of every discrete DSIC, IR
feasible mechanism `(x', p')`. -/
theorem expectedDiscreteSumPayment_le_ironed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (D : ∀ i, DiscretePrior (m i)) {X : Set (ι → ℝ)}
    {x : (∀ i, Fin (m i + 1)) → ι → ℝ}
    (hx_max : ∀ k, x k ∈ X ∧
      ∀ y ∈ X, ∑ i, (D i).ironedVirtualValue (k i) * y i ≤
        ∑ i, (D i).ironedVirtualValue (k i) * x k i)
    (hx_pool : ∀ i k (r : Fin (m i)),
      (D i).ironedVirtualValue r.castSucc = (D i).ironedVirtualValue r.succ →
        x (Function.update k i r.castSucc) i = x (Function.update k i r.succ) i)
    {x' p' : (∀ i, Fin (m i + 1)) → ι → ℝ} (hx'_mem : ∀ k, x' k ∈ X)
    (hdsic : ∀ i k, (D i).IsDiscreteDSIC (fun r => x' (Function.update k i r) i)
      (fun r => p' (Function.update k i r) i))
    (hir : ∀ i k, (D i).IsDiscreteIR (fun r => x' (Function.update k i r) i)
      (fun r => p' (Function.update k i r) i)) :
    (∑ k : ∀ i, Fin (m i + 1), (∏ j, (D j).prob (k j)) * ∑ i, p' k i) ≤
      ∑ k : ∀ i, Fin (m i + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).envelopePayment (fun r => x (Function.update k i r) i) (k i) := by
  have hprob_nn (k : ∀ j, Fin (m j + 1)) : 0 ≤ ∏ j, (D j).prob (k j) :=
    Finset.prod_nonneg fun j _ => ((D j).prob_pos (k j)).le
  have hswap := sum_prod_weight_apply_update_eq (fun j => (D j).prob) (fun i => (D i).sum_prob)
  calc (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) * ∑ i, p' k i)
      ≤ ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
          ∑ i, (D i).ironedVirtualValue (k i) * x' k i := by
        rw [hswap (fun i k _ => p' k i), hswap (fun i k r => (D i).ironedVirtualValue r * x' k i)]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ?_ (hprob_nn k)
        simp_rw [← mul_assoc]
        exact ((D i).expectedPayment_le_expectedVirtualSurplus (hdsic i k) (hir i k)).trans
          ((D i).isDiscreteIronedVirtualValue_ironedVirtualValue.sum_virtualValue_mul_le
            ((hdsic i k).monotone (D i)))
    _ ≤ ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
          ∑ i, (D i).ironedVirtualValue (k i) * x k i :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ((hx_max k).2 _ (hx'_mem k)) (hprob_nn k)
    _ = _ := by
        rw [hswap (fun i k r => (D i).ironedVirtualValue r * x k i),
          hswap (fun i k r => (D i).envelopePayment (fun s => x (Function.update k i s) i) r)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          congrArg ((∏ j, (D j).prob (k j)) * ·) ?_
        simp only [Function.update_idem, ← mul_assoc]
        exact (((D i).expectedEnvelopePayment_eq_expectedVirtualSurplus _).trans
          ((D i).isDiscreteIronedVirtualValue_ironedVirtualValue.sum_virtualValue_mul_eq
            (hx_pool i k))).symm

end DiscreteIroning

/-! ### 4. Interim IR, Bayes–Nash / BIC ironing bound, and unconditional irregular auctions -/

section UnconditionalBIC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Interim individual rationality** of a mechanism `M` under strategy profile `β` and independent
priors `μ` on `[0, hᵢ]` ([Myerson1981]; [Hartline2021], §2.4): for every bidder `i` and every type
`v ∈ [0, hᵢ]`, the interim allocation and payment integrands at bid `βᵢ(v)` are integrable under
`Measure.pi μ` and bidder `i` obtains nonnegative expected utility
`v · x̃ᵢ(βᵢ(v)) − p̃ᵢ(βᵢ(v)) ≥ 0`. -/
structure Mechanism.IsInterimIR (M : Mechanism ι) (μ : ι → Measure ℝ) (h : ι → ℝ)
    (β : ι → ℝ → ℝ) : Prop where
  /-- The interim allocation integrand is integrable for every bidder `i` and type
  `v ∈ [0, h i]`. -/
  allocation_integrable : ∀ i, ∀ v ∈ Icc 0 (h i),
    Integrable (fun w => M.allocation (Function.update (fun j => β j (w j)) i (β i v)) i)
      (Measure.pi μ)
  /-- The interim payment integrand is integrable for every bidder `i` and type
  `v ∈ [0, h i]`. -/
  payment_integrable : ∀ i, ∀ v ∈ Icc 0 (h i),
    Integrable (fun w => M.payment (Function.update (fun j => β j (w j)) i (β i v)) i)
      (Measure.pi μ)
  /-- Every bidder `i` and type `v ∈ [0, h i]` obtains nonnegative interim expected utility. -/
  utility_nonneg : ∀ i, ∀ v ∈ Icc 0 (h i),
    0 ≤ v * M.interimAllocation μ β i (β i v) - M.interimPayment μ β i (β i v)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Under interim individual rationality, bidder `i`'s zero type makes a nonpositive interim
payment. -/
theorem Mechanism.IsInterimIR.interimPayment_zero_nonpos {M : Mechanism ι} {β : ι → ℝ → ℝ}
    (hIR : M.IsInterimIR μ h β) {i : ι} (hh : 0 ≤ h i) :
    M.interimPayment μ β i (β i 0) ≤ 0 := by
  linarith [hIR.utility_nonneg i 0 ⟨le_rfl, hh⟩]

/-- Ex-post individual rationality implies interim individual rationality under truthful bidding
(`β = fun _ v => v`) whenever the interim allocation and payment integrands are integrable. -/
theorem Mechanism.IsIR.isInterimIR_id {M : Mechanism ι} (hIR : M.IsIR)
    (hμ : ∀ i, ∀ᵐ v ∂μ i, 0 ≤ v)
    (hx : ∀ i, ∀ v ∈ Icc 0 (h i),
      Integrable (fun w => M.allocation (Function.update w i v) i) (Measure.pi μ))
    (hp : ∀ i, ∀ v ∈ Icc 0 (h i),
      Integrable (fun w => M.payment (Function.update w i v) i) (Measure.pi μ)) :
    M.IsInterimIR μ h (fun _ v => v) where
  allocation_integrable := hx
  payment_integrable := hp
  utility_nonneg i v hv := by
    simp only [Mechanism.interimAllocation, Mechanism.interimPayment]
    rw [← integral_const_mul, ← integral_sub ((hx i v hv).const_mul v) (hp i v hv)]
    refine integral_nonneg_of_ae <|
      (ae_all_iff.mpr fun j =>
        (Measure.quasiMeasurePreserving_eval μ j).ae (hμ j)).mono fun w hw => ?_
    simpa only [Pi.zero_apply, Mechanism.utility, Function.update_self] using
      hIR i (Function.update w i v) (update_nonneg hw i hv.1)

private theorem myerson_integrable_update (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1)
    (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun w => x (Function.update w i z) i) (Measure.pi μ) ∧
      Integrable (fun w => myersonPayment x (Function.update w i z) i) (Measure.pi μ) := by
  refine ⟨Integrable.of_bound ((hxm i).comp measurable_update_left).aestronglyMeasurable 1
      ((ae_nonneg hμ).mono fun w hw => by
        have h01 := hx01 _ (update_nonneg hw i hz) i
        exact (Real.norm_of_nonneg h01.1).trans_le h01.2),
    Integrable.of_bound
      ((measurable_myersonPayment i (hxm i)).comp measurable_update_left).aestronglyMeasurable z
      ((ae_nonneg hμ).mono fun w hw => by
        have hwz := update_nonneg hw i hz
        have h1 := myersonPayment_le hmono hwz i (hx01 _ (update_nonneg hwz i le_rfl) i).1
        rw [Function.update_self] at h1
        exact (Real.norm_of_nonneg (myersonPayment_nonneg hmono hwz i)).trans_le <|
          h1.trans (mul_le_of_le_one_right hz (hx01 _ hwz i).2))⟩

/-- For any measurable, bounded, monotone allocation rule `x` with `0 ≤ x ≤ 1`, Myerson's mechanism
`myerson x` satisfies the interim inequalities `InterimOptimal μ h (fun _ v => v)`. -/
theorem myerson_interimOptimal_id (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1) :
    (myerson x).InterimOptimal μ h (fun _ v => v) :=
  (myerson_isDSIC hmono).interimOptimal_id (fun i => (hμ i).ae_mem.mono fun _ hv => hv.1)
    (fun i _ hz => (myerson_integrable_update hμ hmono hxm hx01 i hz).1)
    (fun i _ hz => (myerson_integrable_update hμ hmono hxm hx01 i hz).2)

/-- For any measurable, bounded, monotone allocation rule `x` with `0 ≤ x ≤ 1`, Myerson's mechanism
`myerson x` is interim individually rational under truthful bidding. -/
theorem myerson_isInterimIR_id (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1) :
    (myerson x).IsInterimIR μ h (fun _ v => v) :=
  (myerson_isIR fun b hb i => (hx01 b hb i).1).isInterimIR_id
    (fun i => (hμ i).ae_mem.mono fun _ hv => hv.1)
    (fun i _ hv => (myerson_integrable_update hμ hmono hxm hx01 i hv.1).1)
    (fun i _ hv => (myerson_integrable_update hμ hmono hxm hx01 i hv.1).2)

omit [DecidableEq ι] in
private theorem ae_pos_pi (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) :
    ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos

omit [DecidableEq ι] in
private theorem integrable_ironed_mul_ae (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (i : ι)
    {y : (ι → ℝ) → ι → ℝ} (hy : Measurable fun v => y v i) {B : ℝ}
    (hB : ∀ᵐ v ∂Measure.pi μ, |y v i| ≤ B) :
    Integrable (fun v => ironedVirtualValue (μ i) (h i) (v i) * y v i) (Measure.pi μ) := by
  have hφi := (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  refine Integrable.mono' ((integrable_comp_eval hφi.integrable).norm.mul_const B)
    ((hφi.measurable.comp (measurable_pi_apply i)).mul hy).aestronglyMeasurable
    (hB.mono fun v hv => ?_)
  rw [norm_mul, Real.norm_eq_abs (y v i)]
  gcongr

/-- **Expected revenue of any Bayes–Nash equilibrium (in particular any BIC direct mechanism) with
interim IR is at most its expected ironed virtual welfare** ([Myerson1981]). -/
theorem Mechanism.InterimOptimal.integral_sum_payment_le_ironed {M : Mechanism ι} {β : ι → ℝ → ℝ}
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (hM : M.InterimOptimal μ h β)
    (hIR : M.IsInterimIR μ h β)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hx : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ B) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * M.allocation (fun j => β j (v j)) i
        ∂Measure.pi μ := by
  have hint_ir (i : ι) := integrable_ironed_mul_ae hμ i (hx i)
    ((ae_mem_box hμ).mono fun _ hv => hB _ (fun j => hM.nonneg (hv j)) i)
  rw [integral_finsetSum _ fun i _ => hp i, integral_finsetSum _ fun i _ => hint_ir i]
  refine Finset.sum_le_sum fun i _ => ?_
  have hhi := (hμ i).h_pos
  have hg_mono : Monotone fun z => M.interimAllocation μ β i (β i (projIcc 0 (h i) hhi.le z)) :=
    fun _ _ hab => hM.monotoneOn i (Subtype.prop _) (Subtype.prop _)
      (Subtype.coe_le_coe.2 (monotone_projIcc hhi.le hab))
  have hg_ae : ∀ᵐ z ∂μ i, M.interimAllocation μ β i (β i z) =
      M.interimAllocation μ β i (β i (projIcc 0 (h i) hhi.le z)) :=
    (hμ i).ae_mem.mono fun z hz => by simp only [projIcc_of_mem hhi.le hz]
  have hiron := ((hμ i).isIronedVirtualValue_ironedVirtualValue hhi).integral_virtualValue_mul_le
    (hμ i) hg_mono.measurable (hg_mono.monotoneOn _)
  rw [← integral_integral_update_swap μ (hint_ir i) i,
    hM.integral_payment_eq_integral_interimAllocation hμ i (hp i) fun b hb => hB b hb i]
  simp_rw [Function.update_self, Function.apply_update, integral_const_mul]
  change _ + _ ≤ ∫ z, ironedVirtualValue (μ i) (h i) z * M.interimAllocation μ β i (β i z) ∂μ i
  rw [integral_congr_ae (hg_ae.mono fun z hz => congrArg (virtualValue (μ i) (f i) z * ·) hz),
    integral_congr_ae (hg_ae.mono fun z hz => congrArg (ironedVirtualValue (μ i) (h i) z * ·) hz)]
  linarith [hIR.interimPayment_zero_nonpos hhi.le]

private theorem integral_sum_ironed_mul_le_myerson
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx_max : ∀ v, (∀ i, 0 < v i) →
      ∀ y ∈ X, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y i ≤
        ∑ i, ironedVirtualValue (μ i) (h i) (v i) * x v i)
    (hmono : IsMonotone x) (hxm : ∀ i, Measurable fun v => x v i)
    (hx_mem : ∀ v, 0 ≤ v → x v ∈ X)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        x (Function.update v i z₁) i = x (Function.update v i z₂) i)
    {y : (ι → ℝ) → ι → ℝ} (hy_ae : ∀ᵐ v ∂Measure.pi μ, y v ∈ X)
    (hym : ∀ i, Measurable fun v => y v i) :
    ∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  have hφ := fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hbound : ∀ z ∈ X, ∀ i, |z i| ≤ 1 := fun z hz i =>
    (abs_of_nonneg (hX z hz i).1).trans_le (hX z hz i).2
  have hxB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1 := fun v hv => hbound _ (hx_mem v hv)
  change _ ≤ ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ
  rw [integral_sum_myersonPayment_eq_ironed hμ hφ hmono hxm hxB hpool]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul_ae hμ i (hym i) (hy_ae.mono fun _ hv => hbound _ hv i))
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul hμ hφ i (hxm i) fun v hv => hxB v hv i) ?_
  filter_upwards [hy_ae, ae_pos_pi hμ] with v hv hvpos
  exact hx_max v hvpos _ hv

/-- **Unconditional Myerson (1981) optimal irregular auction theorem over all Bayes–Nash equilibria
and BIC mechanisms** ([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337).

For independent (possibly irregular and asymmetric) valuation distributions `(μᵢ, fᵢ, hᵢ)` and
feasible set `X ⊆ [0, 1]^ι`, if `x` is a monotone, measurable, pooling-invariant allocation rule
maximizing constructed ironed virtual welfare `∑ᵢ ironedVirtualValue (μ i) (h i) (v i) * y i` over
`X` at every strictly positive profile `v`, then `myerson x` (which is DSIC, IR, BIC, and interim
IR) achieves at least the expected revenue of **every** Bayes–Nash equilibrium `(M, β)` (in
particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim IR with allocations
in `X`. -/
theorem Mechanism.InterimOptimal.integral_sum_payment_le_ironed_myerson
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx_max : ∀ v, (∀ i, 0 < v i) →
      ∀ y ∈ X, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y i ≤
        ∑ i, ironedVirtualValue (μ i) (h i) (v i) * x v i)
    (hmono : IsMonotone x) (hxm : ∀ i, Measurable fun v => x v i)
    (hx_mem : ∀ v, 0 ≤ v → x v ∈ X)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        x (Function.update v i z₁) i = x (Function.update v i z₂) i)
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ X)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ :=
  (hM.integral_sum_payment_le_ironed (B := 1) hμ hIR hp hMm fun b hb i =>
      (abs_of_nonneg (hX _ (hMX b hb) i).1).trans_le (hX _ (hMX b hb) i).2).trans
    (integral_sum_ironed_mul_le_myerson hμ hX hx_max hmono hxm hx_mem hpool
      ((ae_mem_box hμ).mono fun _ hv => hMX _ fun j => hM.nonneg (hv j)) hMm)

/-- **Unconditional Myerson (1981) optimal irregular auction theorem over DSIC, IR mechanisms**
([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337), superseding the conditional
`integral_sum_payment_le_ironed_myerson_of_isIronedVirtualValue`. -/
theorem integral_sum_payment_le_ironed_myerson
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx_max : ∀ v, (∀ i, 0 < v i) →
      ∀ y ∈ X, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y i ≤
        ∑ i, ironedVirtualValue (μ i) (h i) (v i) * x v i)
    (hmono : IsMonotone x) (hxm : ∀ i, Measurable fun v => x v i)
    (hx_mem : ∀ v, 0 ≤ v → x v ∈ X)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        x (Function.update v i z₁) i = x (Function.update v i z₂) i)
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ X) (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤ ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ :=
  (hM.integral_sum_payment_le_ironed (B := 1) hIR hμ
      (fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos) hMm fun v hv i =>
      (abs_of_nonneg (hX _ (hMX v hv) i).1).trans_le (hX _ (hMX v hv) i).2).trans
    (integral_sum_ironed_mul_le_myerson hμ hX hx_max hmono hxm hx_mem hpool
      ((ae_nonneg hμ).mono fun _ hv => hMX _ hv) hMm)

/-! ### Unconditional single-item and seller-reserve irregular + BIC optimal auctions -/

open Classical in
/-- Clamps a shifted ironed virtual valuation `φ v - t` at positive bids (`0 < v ∧ t ≤ φ v`) and
maps zero bids and sub-threshold bids to `-1`. This turns any `MonotoneOn φ (Ioi 0)` into a
function monotone on all of `[0, ∞)`, avoiding boundary artifacts when `φ(v) → -∞` as `v → 0⁺`. -/
@[expose] noncomputable def clampPosThreshold (φ : ℝ → ℝ) (t v : ℝ) : ℝ :=
  if 0 < v ∧ t ≤ φ v then φ v - t else -1

theorem monotoneOn_clampPosThreshold {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0)) (t : ℝ) :
    MonotoneOn (clampPosThreshold φ t) (Ici 0) := fun a _ b _ hab => by
  unfold clampPosThreshold
  split_ifs with h1 h2 h2
  · exact sub_le_sub_right (hφ h1.1 h2.1 hab) t
  · exact absurd ⟨h1.1.trans_le hab, h1.2.trans (hφ h1.1 (h1.1.trans_le hab) hab)⟩ h2
  · linarith [h2.2]
  · exact le_rfl

theorem measurable_clampPosThreshold {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) :
    Measurable (clampPosThreshold φ t) :=
  Measurable.ite (measurableSet_Ioi.inter (measurableSet_le measurable_const hφ))
    (hφ.sub measurable_const) measurable_const

end UnconditionalBIC

namespace Vickrey

section UnconditionalSingleItem

variable {ι : Type*} [LinearOrder ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Unconditional single-item ironed allocation rule with seller reservation value `v₀`**
([Myerson1981]; [HartlineKarlin2007], §13.2.2 & Exercise 13.1, pp. 337, 360): awards the item to
the highest positive-bid bidder whose constructed ironed virtual valuation meets `v₀` (breaking
ties by bidder index). -/
@[expose] noncomputable def ironedSellerReserveAllocation (μ : ι → Measure ℝ) (h : ι → ℝ)
    (v₀ : ℝ) : (ι → ℝ) → ι → ℝ :=
  ironedAllocation fun i => clampPosThreshold (ironedVirtualValue (μ i) (h i)) v₀

/-- **Unconditional single-item ironed optimal allocation rule** (`v₀ = 0`). -/
noncomputable abbrev ironedOptimalAllocation (μ : ι → Measure ℝ) (h : ι → ℝ) :
    (ι → ℝ) → ι → ℝ :=
  ironedSellerReserveAllocation μ h 0

theorem ironedSellerReserveAllocation_mem_singleItemFeasible [Fintype ι] (μ : ι → Measure ℝ)
    (h : ι → ℝ) (v₀ : ℝ) (b : ι → ℝ) :
    ironedSellerReserveAllocation μ h v₀ b ∈ singleItemFeasible :=
  ironedAllocation_mem_singleItemFeasible _ b

theorem isMonotone_ironedSellerReserveAllocation [Finite ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    IsMonotone (ironedSellerReserveAllocation μ h v₀) :=
  Vickrey.isMonotone_ironedAllocation fun i =>
    monotoneOn_clampPosThreshold
      ((hμ i).monotoneOn_ironedVirtualValue_Ioi (hμ i).h_pos) v₀

theorem measurable_ironedSellerReserveAllocation [Countable ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) (i : ι) :
    Measurable fun b => ironedSellerReserveAllocation μ h v₀ b i :=
  measurable_ironedAllocation (fun j => measurable_clampPosThreshold
    ((hμ j).isIronedVirtualValue_ironedVirtualValue (hμ j).h_pos).measurable
    v₀) i

theorem myerson_ironedSellerReserve_isDSIC [Finite ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsDSIC :=
  myerson_isDSIC (isMonotone_ironedSellerReserveAllocation hμ v₀)

private theorem ironedSellerReserveAllocation_nonneg_le_one
    (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) (b : ι → ℝ) (i : ι) :
    0 ≤ ironedSellerReserveAllocation μ h v₀ b i ∧
      ironedSellerReserveAllocation μ h v₀ b i ≤ 1 := by
  rcases virtualWinnerAllocation_binary
      (fun j => clampPosThreshold (ironedVirtualValue (μ j) (h j)) v₀ (b j)) i with h0 | h0 <;>
    simp only [ironedSellerReserveAllocation, ironedAllocation, SingleParameter.ironedAllocation,
      h0, le_refl, zero_le_one, and_self]

theorem myerson_ironedSellerReserve_isIR (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsIR :=
  myerson_isIR fun b _ i => (ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i).1

theorem myerson_ironedSellerReserve_isNormalized (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsNormalized :=
  myerson_isNormalized _

theorem myerson_ironedSellerReserve_interimOptimal_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).InterimOptimal μ h (fun _ v => v) :=
  myerson_interimOptimal_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i

theorem myerson_ironedSellerReserve_isInterimIR_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsInterimIR μ h (fun _ v => v) :=
  myerson_isInterimIR_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i

private theorem clampPosThreshold_max_singleItem [Fintype ι] {φ : ι → ℝ → ℝ} (t : ℝ) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {y : ι → ℝ} (hy : y ∈ singleItemSimplex) :
    ∑ i, (φ i (v i) - t) * y i ≤
      ∑ i, (φ i (v i) - t) *
        ironedAllocation (fun j => clampPosThreshold (φ j) t) v i := by
  classical
  set w : ι → ℝ := fun i => clampPosThreshold (φ i) t (v i)
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (((virtualWinnerAllocation_mem_and_max w).2 (fun i => if t ≤ φ i (v i) then y i else 0)
      ⟨fun i => by by_cases h : t ≤ φ i (v i) <;> simp [h, hy.1 i],
        (Finset.sum_le_sum fun i _ => by
          by_cases h : t ≤ φ i (v i) <;> simp [h, hy.1 i]).trans hy.2⟩).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_))
  · simp only [w, clampPosThreshold, hv i, true_and]
    split_ifs <;> nlinarith [hy.1 i]
  · change w i * virtualWinnerAllocation w i = (φ i (v i) - t) * virtualWinnerAllocation w i
    unfold virtualWinnerAllocation
    split_ifs with hwin
    · simp only [w, clampPosThreshold, hv i, true_and] at hwin ⊢
      split_ifs at hwin ⊢ <;> first | rfl | linarith [hwin.2]
    · simp only [mul_zero]

private theorem integral_profit_ironed_mul_le_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ)
    {y : (ι → ℝ) → ι → ℝ} (hy_ae : ∀ᵐ v ∂Measure.pi μ, y v ∈ singleItemSimplex)
    (hym : ∀ i, Measurable fun v => y v i) :
    (∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y v i ∂Measure.pi μ) -
        ∫ v, v₀ * ∑ i, y v i ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hφ := fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hB_I (v : ι → ℝ) (_ : 0 ≤ v) := abs_le_one_of_mem_singleItemSimplex
    (singleItemFeasible_subset_singleItemSimplex
      (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ v))
  have hIm := measurable_ironedSellerReserveAllocation hμ v₀
  have hc_I := integrable_sellerCost v₀ hIm ((ae_nonneg hμ).mono hB_I)
  have hint_ir_I := integrable_finsetSum Finset.univ fun i _ =>
    integrable_ironed_mul hμ hφ i (hIm i) fun v hv => hB_I v hv i
  have hc_y := integrable_sellerCost v₀ hym
    (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv)
  have hint_ir_y := integrable_finsetSum Finset.univ fun i _ =>
    integrable_ironed_mul_ae hμ i (hym i)
      (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv i)
  change _ ≤ ∫ v, ((∑ i, myersonPayment (ironedSellerReserveAllocation μ h v₀) v i) - _)
    ∂Measure.pi μ
  rw [integral_sub (integrable_finsetSum Finset.univ fun i _ =>
        integrable_myersonPayment hμ i (hIm i) fun v hv => hB_I v hv i) hc_I,
    integral_sum_myersonPayment_eq_ironed hμ hφ (isMonotone_ironedSellerReserveAllocation hμ v₀)
      hIm hB_I (fun i v _ z₁ hz₁ z₂ hz₂ heq => congrFun (ironedAllocation_eq_of_eq _
        virtualWinnerAllocation v i (by simp only [clampPosThreshold, hz₁.1, hz₂.1, heq])) i),
    ← integral_sub hint_ir_y hc_y, ← integral_sub hint_ir_I hc_I]
  refine integral_mono_ae (hint_ir_y.sub hc_y) (hint_ir_I.sub hc_I) ?_
  filter_upwards [hy_ae, ae_pos_pi hμ] with v hv hvpos
  rw [sum_mul_sub_const_mul_sum, sum_mul_sub_const_mul_sum]
  exact clampPosThreshold_max_singleItem (φ := fun i => ironedVirtualValue (μ i) (h i)) v₀ hvpos hv

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀`
over pure-strategy Bayes–Nash equilibria and BIC mechanisms with randomized allocations**
([Myerson1981], §3 eq. (3.3); [HartlineKarlin2007], §13.1.2 p. 334 and Exercise 13.1 p. 360).

With NO caller-supplied ironed virtual valuations and NO regularity or symmetry assumptions, the
deterministic auction `myerson (Vickrey.ironedSellerReserveAllocation μ h v₀)` is DSIC, IR,
normalized, BIC, and interim IR, and achieves expected seller profit `E[∑ᵢ pᵢ − v₀ ∑ᵢ xᵢ]` at least
that of **every** pure-strategy Bayes–Nash equilibrium `(M, β)` (`β : ι → ℝ → ℝ` assigning one bid
to each type; in particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim IR
where the competing mechanism `M` may randomize its allocation in the probability simplex
`Vickrey.singleItemSimplex` (`0 ≤ xᵢ`, `∑ᵢ xᵢ ≤ 1`), under measurable composed allocations
`v ↦ M.allocation (fun j => β j (v j)) i` and jointly integrable payments
`Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)`. -/
theorem InterimOptimal.integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ)
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ((∑ i, M.payment (fun j => β j (v j)) i) -
        v₀ * ∑ i, M.allocation (fun j => β j (v j)) i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hy_ae := (ae_mem_box hμ).mono fun _ hv => hMX _ fun j => hM.nonneg (hv j)
  rw [integral_sub (integrable_finsetSum _ fun i _ => hp i)
    (integrable_sellerCost v₀ hMm (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv))]
  exact (sub_le_sub_right (hM.integral_sum_payment_le_ironed hμ hIR hp hMm fun b hb =>
      abs_le_one_of_mem_singleItemSimplex (hMX b hb)) _).trans
    (integral_profit_ironed_mul_le_sellerReserve hμ v₀ hy_ae hMm)

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀`
over all (possibly randomized) DSIC, IR mechanisms in `Vickrey.singleItemSimplex`** ([Myerson1981];
[HartlineKarlin2007], §13.1.2 p. 334 and Exercise 13.1 p. 360), superseding
`Vickrey.integral_profit_le_ironed_sellerReserve_of_isIronedVirtualValue`. -/
theorem integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (v₀ : ℝ) {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ((∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hy_ae := (ae_nonneg hμ).mono fun _ hv => hMX _ hv
  have hc_M := integrable_sellerCost v₀ hMm
    (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv)
  by_cases hp : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ)
  · rw [integral_sub hp hc_M]
    exact (sub_le_sub_right (hM.integral_sum_payment_le_ironed hIR hμ
        (fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos) hMm fun v hv =>
        abs_le_one_of_mem_singleItemSimplex (hMX v hv)) _).trans
      (integral_profit_ironed_mul_le_sellerReserve hμ v₀ hy_ae hMm)
  · rw [integral_undef fun hsub => hp ((hsub.add hc_M).congr
        (Eventually.of_forall fun _ => sub_add_cancel _ _))]
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] using
      integral_profit_ironed_mul_le_sellerReserve hμ v₀ (y := 0)
        (Eventually.of_forall fun _ => ⟨fun _ => le_rfl, by simp⟩) fun _ => measurable_const

/-- **Unconditional Myerson (1981) optimal irregular single-item auction over pure-strategy
Bayes–Nash equilibria and BIC mechanisms with randomized allocations** ([Myerson1981], §3
eq. (3.3); [HartlineKarlin2007], §13.1.2 p. 334 and §13.2.2 p. 337).

The deterministic auction `myerson (Vickrey.ironedOptimalAllocation μ h)` achieves expected revenue
at least that of every pure-strategy Bayes–Nash equilibrium `(M, β)` (`β : ι → ℝ → ℝ` assigning one
bid to each type; in particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim
IR where the competing mechanism `M` may randomize its allocation in `Vickrey.singleItemSimplex`
(`0 ≤ xᵢ`, `∑ᵢ xᵢ ≤ 1`), under measurable composed allocations
`v ↦ M.allocation (fun j => β j (v j)) i` and jointly integrable payments
`Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)`. -/
theorem InterimOptimal.integral_sum_payment_le_ironed [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson (ironedOptimalAllocation μ h)).payment v i ∂Measure.pi μ := by
  simpa only [zero_mul, sub_zero] using
    InterimOptimal.integral_profit_le_ironed_sellerReserve hμ 0 hM hIR hMX hp hMm

/-- **Unconditional Myerson (1981) optimal irregular single-item auction over all (possibly
randomized) DSIC, IR mechanisms in `Vickrey.singleItemSimplex`** ([Myerson1981], §3 eq. (3.3);
[HartlineKarlin2007], §13.1.2 p. 334 and §13.2.2 p. 337), superseding the conditional
`Vickrey.integral_sum_payment_le_ironed_of_isIronedVirtualValue`. -/
theorem integral_sum_payment_le_ironed [Fintype ι] (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson (ironedOptimalAllocation μ h)).payment v i ∂Measure.pi μ := by
  simpa only [zero_mul, sub_zero] using
    integral_profit_le_ironed_sellerReserve hμ 0 hM hIR hMX hMm

end UnconditionalSingleItem

end Vickrey

/-! ### Regression witnesses for `Mechanism.IsInterimIR` integrability guards -/

/-- Positive regression witness: the constructed Myerson ironed optimal auction on two i.i.d.
`Uniform[0, 1]` bidders satisfies `Mechanism.IsInterimIR`. -/
private example :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    (myerson (Vickrey.ironedOptimalAllocation (fun _ : Fin 2 => μU) (fun _ => 1))).IsInterimIR
      (fun _ => μU) (fun _ => 1) (fun _ v => v) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact Vickrey.myerson_ironedSellerReserve_isInterimIR_id (fun _ => hasValueDensity_uniform) 0

/-- Negative regression witness: an always-negative-utility (`≤ −1` everywhere) 2-bidder mechanism
with non-integrable payment slices is rejected by `Mechanism.IsInterimIR`. -/
private example :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    let M : Mechanism (Fin 2) :=
      { allocation := fun _ _ => 0
        payment := fun b i => if b (1 - i) ≤ 0 then 1 else 1 + (b (1 - i))⁻¹ }
    (∀ (i : Fin 2) (v : ℝ) (b : Fin 2 → ℝ), M.utility i v b ≤ -1) ∧
      ¬ M.IsInterimIR (fun _ => μU) (fun _ => 1) (fun _ v => v) := by
  intro μU M
  have : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  refine ⟨fun i v b => ?_, fun hIR => ?_⟩
  · dsimp [Mechanism.utility, M]
    split_ifs with hle
    · norm_num
    · linarith [inv_pos.2 (lt_of_not_ge hle)]
  · have hint := hIR.payment_integrable 0 0 ⟨le_rfl, zero_le_one⟩
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 => μU) (1 : Fin 2)
    have hmeas : Measurable (fun x : ℝ => if x ≤ 0 then (1 : ℝ) else 1 + x⁻¹) :=
      Measurable.ite measurableSet_Iic measurable_const (measurable_const.add measurable_inv)
    have h1 : Integrable (fun x : ℝ => if x ≤ 0 then (1 : ℝ) else 1 + x⁻¹) μU :=
      (hmp.integrable_comp hmeas.aestronglyMeasurable).1 <|
        hint.congr (.of_forall fun _ => by simp [M])
    have hIoc : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (0 : ℝ) 1) volume :=
      ((h1.sub (integrable_const (1 : ℝ))).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr <|
          (ae_restrict_mem measurableSet_Ioc).mono fun x hx => by simp [not_le.2 hx.1]
    have hnot : ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
      simp [intervalIntegrable_inv_iff]
    exact hnot ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hIoc)

end Cslib.GameTheory.SingleParameter


