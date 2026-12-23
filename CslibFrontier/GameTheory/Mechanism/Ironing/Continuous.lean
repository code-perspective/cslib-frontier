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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous Myerson ironing and ironed allocation rules

Continuous Myerson ironing ([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337): Bulow–Roberts
tail identity, layer-cake representation, `IsIronedVirtualValue`, continuous ironing inequality and
pooling complementary slackness, multi-bidder bounds, and ironed allocation rules.

## Main definitions

* `SingleParameter.IsIronedVirtualValue`: Myerson's ironed virtual valuation on `[0, h]`.
* `SingleParameter.ironedAllocation`, `SingleParameter.Vickrey.virtualWinnerAllocation`,
  `SingleParameter.Vickrey.ironedAllocation`: pooling-invariant ironed allocation rules.

## Main results

* `SingleParameter.HasValueDensity.setIntegral_Ioi_virtualValue_eq`: Bulow–Roberts tail identity.
* `SingleParameter.integral_mul_sub_eq_setIntegral_Ioi`: layer-cake Fubini identity for monotone
  curves on `[0, h]`.
* `SingleParameter.IsIronedVirtualValue.integral_virtualValue_mul_le`,
  `SingleParameter.IsIronedVirtualValue.integral_virtualValue_mul_eq`: continuous ironing
  inequality and pooling equality.
* `SingleParameter.Mechanism.IsDSIC.integral_sum_payment_le_ironed`,
  `SingleParameter.integral_sum_myersonPayment_eq_ironed`: multi-bidder revenue bound and equality.
* `SingleParameter.isMonotone_ironedAllocation`,
  `SingleParameter.Vickrey.virtualWinnerAllocation_mem_and_max`: monotonicity and single-item
  simplex optimality.

## References

* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter

namespace HasValueDensity

variable {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}

/-- The interval `(0, ∞)` has full `μ`-measure whenever `μ` has a value density on `[0, h]`. -/
theorem ae_pos (hμ : HasValueDensity μ f h) : ∀ᵐ v ∂μ, 0 < v := by
  have := hμ.nullSingletonClass
  filter_upwards [hμ.ae_mem, μ.ae_ne 0] with v hv hv0
  exact lt_of_le_of_ne hv.1 hv0.symm

/-- **Bulow–Roberts tail identity:** `∫_{z > p} φ(z) dμ(z) = p · μ((p, ∞))` for `p ≥ 0`. -/
theorem setIntegral_Ioi_virtualValue_eq [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫ z in Ioi p, virtualValue μ f z ∂μ = p * μ.real (Ioi p) := by
  set g : ℝ → ℝ := (Ioi p).indicator fun _ => (1 : ℝ) with hg_def
  have hid := hμ.integral_payment_eq_integral_virtualValue_mul (g := g)
    (measurable_const.indicator measurableSet_Ioi) (B := 1) fun v _ => by
      by_cases hv : p < v <;> simp [hg_def, hv]
  have hLHS : ∀ᵐ v ∂μ, v * g v - (∫ z in (0 : ℝ)..v, g z) =
      (Ioi p).indicator (fun _ => p) v := hμ.ae_mem.mono fun v hv => by
    rw [intervalIntegral.integral_of_le hv.1, hg_def, integral_indicator_const _ measurableSet_Ioi,
      measureReal_restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, max_eq_right hp,
      Real.volume_real_Ioc, smul_eq_mul, mul_one]
    by_cases hpv : p < v
    · simp [hpv, max_eq_left (sub_nonneg.2 hpv.le)]
    · simp [hpv, max_eq_right (sub_nonpos.2 (not_lt.1 hpv))]
  have hRHS : (fun v => virtualValue μ f v * g v) = (Ioi p).indicator (virtualValue μ f) :=
    funext fun v => by by_cases hpv : p < v <;> simp [hg_def, hpv]
  rw [integral_congr_ae hLHS, hRHS, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm] at hid
  exact hid.symm

end HasValueDensity

/-- Layer-cake Fubini identity for an integrable weight `ψ` against a monotone curve `g` taking
values in `[a, b]` on `[0, h]`. -/
theorem integral_mul_sub_eq_setIntegral_Ioi {μ : Measure ℝ} [SFinite μ]
    [NullSingletonClass μ] {h a b : ℝ} (hμ : ∀ᵐ z ∂μ, z ∈ Icc 0 h)
    {ψ g : ℝ → ℝ} (hψ : Integrable ψ μ) (hgm : MonotoneOn g (Icc 0 h))
    (hgab : ∀ z ∈ Icc 0 h, g z ∈ Icc a b) :
    ∫ z, ψ z * (g z - a) ∂μ =
      ∫ t in Ioc a b, ∫ z in Ioi (sInf (insert h {w ∈ Icc 0 h | t ≤ g w})), ψ z ∂μ := by
  rcases lt_or_ge h 0 with hh | hh
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa [Icc_eq_empty (not_le.2 hh)] using hμ
    simp [hμ0]
  set g' : ℝ → ℝ := fun z => g (projIcc 0 h hh z)
  have hg'_eq : ∀ z ∈ Icc 0 h, g' z = g z :=
    fun z hz => congrArg (fun x : Icc 0 h => g x) (projIcc_of_mem hh hz)
  have hg'_meas : Measurable g' := Monotone.measurable fun _ _ hxy =>
    hgm (projIcc 0 h hh _).property (projIcc 0 h hh _).property (monotone_projIcc hh hxy)
  set ν : Measure ℝ := volume.restrict (Ioc a b) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ g' p.1}
  set F : ℝ × ℝ → ℝ := S.indicator (fun p => ψ p.1) with hF_def
  have hF_int : Integrable F (μ.prod ν) :=
    ((hψ.mul_prod (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun _ => mul_one _)).indicator
      (measurableSet_le measurable_snd (hg'_meas.comp measurable_fst))
  have hL : ∀ᵐ z ∂μ, ∫ t, F (z, t) ∂ν = ψ z * (g z - a) := hμ.mono fun z hz => by
    change ∫ t, (Iic (g' z)).indicator (fun _ => ψ z) t ∂ν = _
    rw [hg'_eq z hz, hν_def, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le (hgab z hz).2,
      setIntegral_const, Real.volume_real_Ioc_of_le (hgab z hz).1, smul_eq_mul, mul_comm]
  rw [← integral_congr_ae hL,
    integral_integral_swap (μ := μ) (ν := ν) (f := fun z t => F (z, t)) hF_int, hν_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  set U : Set ℝ := insert h {w ∈ Icc 0 h | t ≤ g w}
  have hU_bdd : BddBelow U := ⟨0, fun _ hw => hw.elim (· ▸ hh) (·.1.1)⟩
  have hae_ind : (fun z => F (z, t)) =ᵐ[μ] (Ioi (sInf U)).indicator ψ := by
    filter_upwards [hμ, μ.ae_ne (sInf U)] with z hz hzne
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · have hnot : (z, t) ∉ S := fun hle =>
        hlt.not_ge (csInf_le hU_bdd (Or.inr ⟨hz, hle.trans_eq (hg'_eq z hz)⟩))
      rw [hF_def, indicator_of_notMem hnot,
        indicator_of_notMem (show z ∉ Ioi _ from not_lt.2 hlt.le)]
    · obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt ⟨h, mem_insert _ _⟩ hgt
      have hwU : w ∈ Icc 0 h ∧ t ≤ g w := hw.resolve_left fun hwh => not_lt.2 hz.2 (hwh ▸ hwz)
      have hmem : (z, t) ∈ S := (hwU.2.trans (hgm hwU.1 hz hwz.le)).trans_eq (hg'_eq z hz).symm
      rw [hF_def, indicator_of_mem hmem, indicator_of_mem (show z ∈ Ioi _ from hgt)]
  rw [integral_congr_ae hae_ind, integral_indicator measurableSet_Ioi]

/-- `φBar` is an **ironed virtual valuation** for `(μ, f, h)` ([Myerson1981];
[HartlineKarlin2007], §13.2.2, p. 337). Requiring `IsFiniteMeasure μ` and
`Integrable (virtualValue μ f) μ` prevents infinite tails from collapsing `μ.real (Ioi v)` to `0`
and prevents non-integrable virtual valuations from satisfying the tail and total integral
conditions vacuously via `MeasureTheory.integral_undef`. -/
structure IsIronedVirtualValue (μ : Measure ℝ) (f : ℝ → NNReal) (h : ℝ) (φBar : ℝ → ℝ) :
    Prop where
  /-- The underlying valuation measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- The un-ironed virtual valuation is integrable against `μ`. -/
  integrable_virtualValue : Integrable (virtualValue μ f) μ
  /-- The ironed virtual valuation is measurable. -/
  measurable : Measurable φBar
  /-- The ironed virtual valuation is integrable against `μ`. -/
  integrable : Integrable φBar μ
  /-- The ironed virtual valuation is nondecreasing on `(0, h]`. -/
  monotoneOn : MonotoneOn φBar (Ioc 0 h)
  /-- Cumulative tail dominance on `[0, h]`. -/
  setIntegral_Ioi_le : ∀ v ∈ Icc 0 h,
    ∫ z in Ioi v, virtualValue μ f z ∂μ ≤ ∫ z in Ioi v, φBar z ∂μ
  /-- Total integral preservation across the support. -/
  integral_eq : ∫ z, virtualValue μ f z ∂μ = ∫ z, φBar z ∂μ
  /-- Complementary slackness: wherever tail dominance is strict on `(0, h)`, `φBar` is locally
  constant. -/
  locallyConstant_of_lt : ∀ v ∈ Ioo 0 h,
    ∫ z in Ioi v, virtualValue μ f z ∂μ < ∫ z in Ioi v, φBar z ∂μ →
      ∃ δ > 0, ∀ z ∈ Ioc 0 h, |z - v| < δ → φBar z = φBar v

/-- Every regular distribution is already ironed. -/
theorem IsRegular.isIronedVirtualValue {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hreg : IsRegular μ f h) (hμ : HasValueDensity μ f h) :
    IsIronedVirtualValue μ f h (virtualValue μ f) where
  isFiniteMeasure := inferInstance
  integrable_virtualValue := hμ.integrable_virtualValue
  measurable := hμ.measurable_virtualValue
  integrable := hμ.integrable_virtualValue
  monotoneOn := (hreg.strictMonoOn_Ioi hμ).monotoneOn.mono Ioc_subset_Ioi_self
  setIntegral_Ioi_le _ _ := le_rfl
  integral_eq := rfl
  locallyConstant_of_lt _ _ hlt := absurd hlt (lt_irrefl _)

namespace IsIronedVirtualValue

variable {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ}

private theorem upperLevel_spec {h t : ℝ} {g : ℝ → ℝ} (hh : 0 ≤ h) (ht : t ≤ g h) :
    ({z ∈ Icc 0 h | t ≤ g z}).Nonempty ∧ BddBelow {z ∈ Icc 0 h | t ≤ g z} ∧
      sInf {z ∈ Icc 0 h | t ≤ g z} ∈ Icc 0 h :=
  ⟨⟨h, ⟨hh, le_rfl⟩, ht⟩, ⟨0, fun _ hz => hz.1.1⟩,
    le_csInf ⟨h, ⟨hh, le_rfl⟩, ht⟩ fun _ hz => hz.1.1,
    csInf_le ⟨0, fun _ hz => hz.1.1⟩ ⟨⟨hh, le_rfl⟩, ht⟩⟩

private theorem integrable_mul_of_monotoneOn (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {ω g : ℝ → ℝ} (hωm : Measurable ω) (hωi : Integrable ω μ)
    (hg : Measurable g) (hgm : MonotoneOn g (Icc 0 h)) :
    Integrable (fun z => ω z * g z) μ :=
  Integrable.mono' (hωi.norm.mul_const (max |g 0| |g h|)) (hωm.mul hg).aestronglyMeasurable
    (hμ.ae_mem.mono fun z hz => by
      rw [norm_mul, Real.norm_eq_abs (g z)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
      · linarith [hgm ⟨le_rfl, hh⟩ hz hz.1, neg_abs_le (g 0), le_max_left |g 0| |g h|]
      · linarith [hgm hz ⟨hh, le_rfl⟩ hz.2, le_abs_self (g h), le_max_right |g 0| |g h|])

private theorem integral_mul_sub_eq_setIntegral_tail (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    (hφ : IsIronedVirtualValue μ f h φBar) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : MonotoneOn g (Icc 0 h)) :
    ∫ z, φBar z * g z ∂μ - ∫ z, virtualValue μ f z * g z ∂μ =
      ∫ t in Ioc (g 0) (g h),
        (∫ z in Ioi (sInf {z ∈ Icc 0 h | t ≤ g z}), φBar z ∂μ -
          ∫ z in Ioi (sInf {z ∈ Icc 0 h | t ≤ g z}), virtualValue μ f z ∂μ) := by
  have := hφ.isFiniteMeasure
  have := hμ.nullSingletonClass
  have hψ_int : Integrable (fun z => φBar z - virtualValue μ f z) μ :=
    hφ.integrable.sub hφ.integrable_virtualValue
  have hint_bar := integrable_mul_of_monotoneOn hμ hh hφ.measurable hφ.integrable hg hgm
  have hint_vv := integrable_mul_of_monotoneOn hμ hh hμ.measurable_virtualValue
    hφ.integrable_virtualValue hg hgm
  have hL : ∫ z, (φBar z - virtualValue μ f z) * (g z - g 0) ∂μ =
      ∫ z, φBar z * g z ∂μ - ∫ z, virtualValue μ f z * g z ∂μ := by
    have hint_sub : Integrable (fun z => φBar z * g z - virtualValue μ f z * g z) μ :=
      hint_bar.sub hint_vv
    rw [show (fun z => (φBar z - virtualValue μ f z) * (g z - g 0)) =
        fun z => (φBar z * g z - virtualValue μ f z * g z) -
          (φBar z - virtualValue μ f z) * g 0 from funext fun _ => by ring,
      integral_sub hint_sub (hψ_int.mul_const (g 0)), integral_mul_const,
      integral_sub hφ.integrable hφ.integrable_virtualValue, hφ.integral_eq, sub_self, zero_mul,
      sub_zero, integral_sub hint_bar hint_vv]
  rw [← hL, integral_mul_sub_eq_setIntegral_Ioi hμ.ae_mem hψ_int hgm
    fun z hz => ⟨hgm ⟨le_rfl, hh⟩ hz hz.1, hgm hz ⟨hh, le_rfl⟩ hz.2⟩]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [insert_eq_of_mem (show h ∈ {w ∈ Icc 0 h | t ≤ g w} from ⟨⟨hh, le_rfl⟩, ht.2⟩),
    integral_sub hφ.integrable.integrableOn hφ.integrable_virtualValue.integrableOn]

private theorem measure_eq_zero_of_lt (hμ : HasValueDensity μ f h) (hh : h < 0) : μ = 0 := by
  rw [hμ.eq_withDensity, Icc_eq_empty (not_le.2 hh), Measure.restrict_empty]
  ext s hs
  simp

/-- **Myerson's continuous ironing inequality** ([Myerson1981]; [HartlineKarlin2007], §13.2.2). -/
theorem integral_virtualValue_mul_le (hμ : HasValueDensity μ f h)
    (hφ : IsIronedVirtualValue μ f h φBar) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : MonotoneOn g (Icc 0 h)) :
    ∫ z, virtualValue μ f z * g z ∂μ ≤ ∫ z, φBar z * g z ∂μ := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [measure_eq_zero_of_lt hμ hh, integral_zero_measure, integral_zero_measure]
  · rw [← sub_nonneg, integral_mul_sub_eq_setIntegral_tail hμ hh hφ hg hgm]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
      sub_nonneg.2 (hφ.setIntegral_Ioi_le _ (upperLevel_spec hh ht.2).2.2)

/-- **Myerson's pooling equality (complementary slackness).** -/
theorem integral_virtualValue_mul_eq (hμ : HasValueDensity μ f h)
    (hφ : IsIronedVirtualValue μ f h φBar) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : MonotoneOn g (Icc 0 h))
    (hpool : ∀ z₁ ∈ Ioc 0 h, ∀ z₂ ∈ Ioc 0 h, φBar z₁ = φBar z₂ → g z₁ = g z₂) :
    ∫ z, virtualValue μ f z * g z ∂μ = ∫ z, φBar z * g z ∂μ := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [measure_eq_zero_of_lt hμ hh, integral_zero_measure, integral_zero_measure]
  · symm
    rw [← sub_eq_zero, integral_mul_sub_eq_setIntegral_tail hμ hh hφ hg hgm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    set U : Set ℝ := {z ∈ Icc 0 h | t ≤ g z}
    set vt : ℝ := sInf U
    obtain ⟨hU_ne, hU_bdd, hvt⟩ := upperLevel_spec hh ht.2
    change vt ∈ Icc 0 h at hvt
    rcases hvt.1.eq_or_lt with hvt0 | hvt_pos
    · rw [← hvt0, Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ.ae_pos, hφ.integral_eq,
        sub_self]
    · rcases hvt.2.eq_or_lt with hvth | hvt_lt
      · rw [hvth, Measure.restrict_eq_zero.2 (hμ.measure_Ioi_eq_zero le_rfl),
          integral_zero_measure, integral_zero_measure, sub_self]
      · rcases (hφ.setIntegral_Ioi_le vt hvt).eq_or_lt with heq | hlt
        · linarith
        · exfalso
          obtain ⟨δ, hδ, hconst⟩ := hφ.locallyConstant_of_lt vt ⟨hvt_pos, hvt_lt⟩ hlt
          set ε : ℝ := min (δ / 2) (vt / 2)
          have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hvt_pos)
          have hzl : vt - ε ∈ Ioc 0 h := ⟨by linarith [min_le_right (δ / 2) (vt / 2)], by linarith⟩
          obtain ⟨zr, hzrU, hzr_lt⟩ :=
            exists_lt_of_csInf_lt hU_ne (show vt < vt + δ / 2 by linarith)
          have hzr : zr ∈ Ioc 0 h := ⟨hvt_pos.trans_le (csInf_le hU_bdd hzrU), hzrU.1.2⟩
          have hφ_eq : φBar (vt - ε) = φBar zr :=
            (hconst _ hzl (abs_sub_lt_iff.2
              ⟨by linarith, by linarith [min_le_left (δ / 2) (vt / 2)]⟩)).trans
              (hconst _ hzr
                (abs_sub_lt_iff.2 ⟨by linarith, by linarith [csInf_le hU_bdd hzrU]⟩)).symm
          linarith [csInf_le hU_bdd
            ⟨⟨hzl.1.le, hzl.2⟩, hzrU.2.trans_eq (hpool _ hzl _ hzr hφ_eq).symm⟩]

end IsIronedVirtualValue

section IrregularAuction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ} {φBar : ι → ℝ → ℝ}

omit [DecidableEq ι] in
theorem integrable_ironed_mul (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (φBar i)) (i : ι)
    {x : (ι → ℝ) → ι → ℝ} {B : ℝ} (hx : Measurable fun v => x v i)
    (hB : ∀ v, 0 ≤ v → |x v i| ≤ B) :
    Integrable (fun v => φBar i (v i) * x v i) (Measure.pi μ) :=
  Integrable.mono' ((integrable_comp_eval (hφ i).integrable).norm.mul_const B)
    (((hφ i).measurable.comp (measurable_pi_apply i)).mul hx).aestronglyMeasurable
    ((ae_nonneg hμ).mono fun v hv => by
      rw [norm_mul, Real.norm_eq_abs (x v i)]
      exact mul_le_mul_of_nonneg_left (hB v hv) (norm_nonneg _))

/-- **Expected revenue of any DSIC, IR mechanism is at most expected ironed virtual welfare.** -/
theorem Mechanism.IsDSIC.integral_sum_payment_le_ironed {M : Mechanism ι} (hM : M.IsDSIC)
    (hIR : M.IsIR) (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (φBar i)) {B : ℝ}
    (hx : ∀ i, Measurable fun v => M.allocation v i)
    (hB : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ B) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, φBar i (v i) * M.allocation v i ∂Measure.pi μ := by
  refine (hM.integral_sum_payment_le hIR hμ hx hB).trans ?_
  have hint_vv (i : ι) := integrable_virtualValue_mul hμ i (hx i) fun v hv => hB v hv i
  have hint_ir (i : ι) := integrable_ironed_mul hμ hφ i (hx i) fun v hv => hB v hv i
  rw [integral_finsetSum _ fun i _ => hint_vv i, integral_finsetSum _ fun i _ => hint_ir i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_integral_update μ (hint_vv i) i, ← integral_integral_update μ (hint_ir i) i]
  refine integral_mono_ae
    (integrable_integral_update_measure μ i (μ i)
      (by simpa only [Function.update_eq_self] using hint_vv i))
    (integrable_integral_update_measure μ i (μ i)
      (by simpa only [Function.update_eq_self] using hint_ir i))
    ((ae_nonneg hμ).mono fun v hv => ?_)
  simpa only [Function.update_self] using
    (hφ i).integral_virtualValue_mul_le (hμ i)
      (g := fun z => M.allocation (Function.update v i z) i)
      ((hx i).comp (measurable_update v)) ((hM.isMonotone i v hv).mono fun _ hz => hz.1)

/-- **Expected Myerson revenue of a monotone pooling-invariant rule equals its expected ironed
virtual welfare.** -/
theorem integral_sum_myersonPayment_eq_ironed (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (φBar i)) {x : (ι → ℝ) → ι → ℝ} {B : ℝ}
    (hmono : IsMonotone x) (hx : ∀ i, Measurable fun v => x v i)
    (hB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ B)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      φBar i z₁ = φBar i z₂ → x (Function.update v i z₁) i = x (Function.update v i z₂) i) :
    ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ =
      ∫ v, ∑ i, φBar i (v i) * x v i ∂Measure.pi μ := by
  have hint_vv (i : ι) := integrable_virtualValue_mul hμ i (hx i) fun v hv => hB v hv i
  have hint_ir (i : ι) := integrable_ironed_mul hμ hφ i (hx i) fun v hv => hB v hv i
  rw [integral_sum_myersonPayment_eq hμ hx hB,
    integral_finsetSum _ fun i _ => hint_vv i, integral_finsetSum _ fun i _ => hint_ir i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_integral_update μ (hint_vv i) i, ← integral_integral_update μ (hint_ir i) i]
  refine integral_congr_ae ((ae_nonneg hμ).mono fun v hv => ?_)
  simpa only [Function.update_self] using
    (hφ i).integral_virtualValue_mul_eq (hμ i)
      (g := fun z => x (Function.update v i z) i)
      ((hx i).comp (measurable_update v)) ((hmono i v hv).mono fun _ hz => hz.1) (hpool i v hv)

end IrregularAuction

/-- Allocation rule obtained by composing a real-weight maximizer `xHat` with `i ↦ φBar i (b i)`. -/
@[expose] def ironedAllocation {ι : Type*} (φBar : ι → ℝ → ℝ) (xHat : (ι → ℝ) → ι → ℝ)
    (b : ι → ℝ) : ι → ℝ :=
  xHat fun i => φBar i (b i)

theorem isVirtualWelfareMaximizing_ironedAllocation {ι : Type*} [Fintype ι] {φBar : ι → ℝ → ℝ}
    {X : Set (ι → ℝ)} {xHat : (ι → ℝ) → ι → ℝ}
    (hxHat : ∀ w : ι → ℝ, xHat w ∈ X ∧ ∀ y ∈ X, ∑ i, w i * y i ≤ ∑ i, w i * xHat w i) :
    IsVirtualWelfareMaximizing φBar X (ironedAllocation φBar xHat) :=
  fun b _ => hxHat fun i => φBar i (b i)

theorem ironedAllocation_eq_of_eq {ι : Type*} [DecidableEq ι] (φBar : ι → ℝ → ℝ)
    (xHat : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) {z₁ z₂ : ℝ} (h : φBar i z₁ = φBar i z₂) :
    ironedAllocation φBar xHat (Function.update b i z₁) =
      ironedAllocation φBar xHat (Function.update b i z₂) :=
  congrArg xHat (funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*])

/-- **Ironed virtual-welfare maximization is monotone** whenever each `φBarᵢ` is nondecreasing on
`[0, ∞)`. -/
theorem isMonotone_ironedAllocation {ι : Type*} [Fintype ι] [DecidableEq ι] {φBar : ι → ℝ → ℝ}
    {X : Set (ι → ℝ)} {xHat : (ι → ℝ) → ι → ℝ}
    (hxHat : ∀ w : ι → ℝ, xHat w ∈ X ∧ ∀ y ∈ X, ∑ i, w i * y i ≤ ∑ i, w i * xHat w i)
    (hφ : ∀ i, MonotoneOn (φBar i) (Ici 0)) :
    IsMonotone (ironedAllocation φBar xHat) := by
  intro i b _ z hz z' hz' hzz'
  rcases (hφ i hz hz' hzz').eq_or_lt with heq | hlt
  · exact le_of_eq (congrFun (ironedAllocation_eq_of_eq φBar xHat b i heq) i)
  · set w := fun j => φBar j (Function.update b i z j)
    have hw_eq : (fun j => φBar j (Function.update b i z' j)) = Function.update w i (φBar i z') :=
      funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [w, *]
    have key (y : ι → ℝ) : ∑ j, Function.update w i (φBar i z') j * y j =
        (φBar i z' - φBar i z) * y i + ∑ j, w j * y j := by
      rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun j c => c * y j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [w, Function.update_self]
      ring
    change xHat w i ≤ xHat (fun j => φBar j (Function.update b i z' j)) i
    rw [hw_eq]
    have h1 := (hxHat w).2 (xHat (Function.update w i (φBar i z'))) (hxHat _).1
    have h2 := (hxHat (Function.update w i (φBar i z'))).2 (xHat w) (hxHat w).1
    rw [key, key] at h2
    nlinarith

namespace Vickrey

variable {ι : Type*} [LinearOrder ι]

open Classical in
/-- Canonical single-item real-weight welfare maximizer. -/
@[expose] noncomputable def virtualWinnerAllocation (w : ι → ℝ) (i : ι) : ℝ :=
  if Wins w i ∧ 0 ≤ w i then 1 else 0

/-- Single-item ironed allocation rule evaluating `virtualWinnerAllocation` on `j ↦ φBar j (b j)`.
-/
@[expose] noncomputable def ironedAllocation (φBar : ι → ℝ → ℝ) (b : ι → ℝ) : ι → ℝ :=
  SingleParameter.ironedAllocation φBar virtualWinnerAllocation b

theorem virtualWinnerAllocation_binary (w : ι → ℝ) (i : ι) :
    virtualWinnerAllocation w i = 0 ∨ virtualWinnerAllocation w i = 1 := by
  unfold virtualWinnerAllocation
  split_ifs <;> simp

open Classical in
theorem measurable_ironedAllocation [Countable ι] {φBar : ι → ℝ → ℝ}
    (hφ : ∀ j, Measurable (φBar j)) (i : ι) :
    Measurable fun b : ι → ℝ => ironedAllocation φBar b i :=
  Measurable.ite
    (((Measurable.of_eval fun j => (hφ j).comp (measurable_pi_apply j))
        (measurableSet_wins i)).inter
      (measurableSet_le measurable_const ((hφ i).comp (measurable_pi_apply i))))
    measurable_const measurable_const

theorem virtualWinnerAllocation_mem_singleItemFeasible [Fintype ι] (w : ι → ℝ) :
    virtualWinnerAllocation w ∈ singleItemFeasible := by
  refine ⟨virtualWinnerAllocation_binary w,
    (Finset.sum_le_sum fun i _ => ?_).trans (allocation_mem_singleItemFeasible w).2⟩
  unfold virtualWinnerAllocation allocation
  split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd h1.1 h2

/-- `virtualWinnerAllocation w` lies in `singleItemSimplex` and maximizes `∑ᵢ wᵢ yᵢ` over it. -/
theorem virtualWinnerAllocation_mem_and_max [Fintype ι] (w : ι → ℝ) :
    virtualWinnerAllocation w ∈ singleItemSimplex ∧
      ∀ y ∈ singleItemSimplex, ∑ i, w i * y i ≤ ∑ i, w i * virtualWinnerAllocation w i := by
  refine ⟨singleItemFeasible_subset_singleItemSimplex
      (virtualWinnerAllocation_mem_singleItemFeasible w), fun y hy => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  obtain ⟨k, hk⟩ := exists_wins w
  have hL : ∑ j, w j * y j ≤ max 0 (w k) := by
    have hsum : ∑ j, w j * y j ≤ max 0 (w k) * ∑ j, y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        ((eq_or_ne j k).elim (· ▸ le_max_right _ _) fun hj => (hk j hj).1.trans (le_max_right _ _))
        (hy.1 j)
    exact hsum.trans ((mul_le_mul_of_nonneg_left hy.2 (le_max_left _ _)).trans_eq (mul_one _))
  have hR : ∑ i, w i * virtualWinnerAllocation w i = max 0 (w k) := by
    rw [Fintype.sum_eq_single k fun j hj => by
      have hnw : ¬ Wins w j := fun h => hj (h.unique hk)
      simp [virtualWinnerAllocation, hnw]]
    unfold virtualWinnerAllocation
    split_ifs with h
    · rw [mul_one, max_eq_right h.2]
    · rw [mul_zero, max_eq_left (le_of_not_ge fun h0 => h ⟨hk, h0⟩)]
  exact hL.trans_eq hR.symm

theorem ironedAllocation_mem_singleItemFeasible [Fintype ι] (φBar : ι → ℝ → ℝ) (b : ι → ℝ) :
    ironedAllocation φBar b ∈ singleItemFeasible :=
  virtualWinnerAllocation_mem_singleItemFeasible _

theorem isMonotone_ironedAllocation [Finite ι] {φBar : ι → ℝ → ℝ}
    (hmono : ∀ i, MonotoneOn (φBar i) (Ici 0)) :
    IsMonotone (ironedAllocation φBar) := by
  cases nonempty_fintype ι
  exact SingleParameter.isMonotone_ironedAllocation virtualWinnerAllocation_mem_and_max hmono

end Vickrey

/-! ### Regression witnesses for `IsIronedVirtualValue` -/

private theorem not_integrableOn_inv_one_sub :
    ¬ IntegrableOn (fun z : ℝ => (1 - z)⁻¹) (Ioc 0 1) volume := by
  intro hint
  have hint_iv : IntervalIntegrable (fun z : ℝ => (1 - z)⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint
  have hsub : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using (hint_iv.comp_sub_left 1).symm
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).1 hsub with h0 | hnot
  · norm_num at h0
  · exact hnot left_mem_uIcc

private example :
    IsIronedVirtualValue (volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 1) 1
      (virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  exact isRegular_uniform.isIronedVirtualValue hasValueDensity_uniform

private example (φBar : ℝ → ℝ) :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    let f₁ : ℝ → NNReal := fun z => ((1 - z) ^ 2).toNNReal
    IsProbabilityMeasure μU ∧ ¬ IsIronedVirtualValue μU f₁ 1 φBar := by
  dsimp only
  refine ⟨⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩,
    fun hφ => ?_⟩
  set μU : Measure ℝ := volume.restrict (Icc 0 1)
  set f₁ : ℝ → NNReal := fun z => ((1 - z) ^ 2).toNNReal
  have hint : IntegrableOn (virtualValue μU f₁) (Ioc 0 1) volume := by
    simpa only [IntegrableOn, μU, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Icc_self] using
        hφ.integrable_virtualValue.integrableOn (s := Ioc 0 1)
  have hcongr : IntegrableOn (fun z : ℝ => z - (1 - z)⁻¹) (Ioc 0 1) volume := by
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne 1]
      with z hz hz1
    have hlt1 : z < 1 := lt_of_le_of_ne hz.2 hz1
    have h1z : 0 < 1 - z := sub_pos.2 hlt1
    have hμ : μU.real (Ioi z) = 1 - z := by
      have hinter : Ioi z ∩ Icc (0 : ℝ) 1 = Ioc z 1 := by
        ext x
        grind
      dsimp only [μU]
      rw [measureReal_restrict_apply measurableSet_Ioi, hinter,
        Real.volume_real_Ioc_of_le hlt1.le]
    have hf : (f₁ z : ℝ) = (1 - z) ^ 2 := by
      simp only [f₁, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [virtualValue, hμ, hf, sq, div_mul_eq_div_div, div_self h1z.ne', one_div]
  have hid : IntegrableOn (fun z : ℝ => z) (Ioc 0 1) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact not_integrableOn_inv_one_sub <|
    (hid.sub hcongr).congr (Filter.Eventually.of_forall fun z => by
      simp only [Pi.sub_apply, sub_sub_cancel])

private example (φBar : ℝ → ℝ) :
    let f₂ : ℝ → NNReal := fun z => (1 - z)⁻¹.toNNReal
    let μ₂ : Measure ℝ := (volume.restrict (Icc 0 1)).withDensity fun z => (f₂ z : ENNReal)
    HasValueDensity μ₂ f₂ 1 ∧ ¬ IsIronedVirtualValue μ₂ f₂ 1 φBar := by
  dsimp only
  set f₂ : ℝ → NNReal := fun z => (1 - z)⁻¹.toNNReal
  set μ₂ : Measure ℝ := (volume.restrict (Icc 0 1)).withDensity fun z => (f₂ z : ENNReal)
  refine ⟨⟨(measurable_const.sub measurable_id).inv.real_toNNReal, rfl, fun _ hv =>
    Real.toNNReal_pos.2 (inv_pos.2 (sub_pos.2 hv.2))⟩, fun hφ => ?_⟩
  have hfin : ∫⁻ z in Icc (0 : ℝ) 1, (f₂ z : ENNReal) ∂volume < ⊤ := by
    simpa only [μ₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      hφ.isFiniteMeasure.measure_univ_lt_top
  refine not_integrableOn_inv_one_sub
    ⟨(measurable_const.sub measurable_id).inv.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ z in Ioc (0 : ℝ) 1, ‖(1 - z)⁻¹‖ₑ ∂volume ≤
      ∫⁻ z in Icc (0 : ℝ) 1, (f₂ z : ENNReal) ∂volume := by
    have heq : ∫⁻ z in Ioc (0 : ℝ) 1, ‖(1 - z)⁻¹‖ₑ ∂volume =
        ∫⁻ z in Ioc (0 : ℝ) 1, (f₂ z : ENNReal) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      rcases lt_or_eq_of_le hz.2 with hz1 | rfl
      · rw [Real.eNorm_eq_ofReal (inv_nonneg.2 (sub_pos.2 hz1).le)]
        rfl
      · simp only [sub_self, inv_zero, eNorm_zero, f₂, Real.toNNReal_zero, ENNReal.coe_zero]
    rw [heq]
    exact lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
  exact hle.trans_lt hfin

end Cslib.GameTheory.SingleParameter
