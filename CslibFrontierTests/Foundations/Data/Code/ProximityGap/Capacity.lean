/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Client Tests for Capacity-Approaching Proximity Gaps, MDS Thresholds, and IOPP RBR Soundness

Exercises `CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity` via ordinary `module`
imports (no `import all`, no `native_decide`, zero public exports):

1. **Capacity-past-Johnson Folded-RS and multiplicity list decoding (`ZMod 1021`):** instantiates
   both `isListDecodable_multiplicityCode_capacity` (`ρ = 1/4, ε = 1/8, δ = 5/8 > 1/2`, list size
   `257`) and non-degenerate `isListDecodable_foldedRS_capacity` (`s = 99 < k = 198 < 792`,
   `ρ = 1/4, ε = 1/5, δ = 11/20 > 1/2`, list size `101`), plus exact `gw_min_folding_threshold`
   threshold sharpness (`s = 9` passes at `r = 3`, `s = 8` fails for every `1 ≤ r ≤ 8`) and the
   `k ≤ s` repetition-collapse control `multiplicityCode_blockEval_injective_of_le`.
2. **Subfield-RS & small-characteristic obstructions:** instantiates
   `not_exists_poly_proximityGap_bound_reedSolomon` (refuting `1000 * n^10 / Q`),
   `baseFieldRS_below_johnson_obstruction` on `GaloisField 3 3`,
   `reedSolomon_superpolynomial_listSize_explosion` on `GaloisField 2 4`,
   `smallChar_multiplicity_proximityGap_obstruction` (`p = 2, m = 4, d = 2, a = 1`), and
   `smallChar_hasseDeriv_ker_ge_two` on `ZMod 17` at `k = 18` (matched failing control).
3. **Sharp MDS capacity threshold (`ZMod 11`, `n = 7, k = 2`):** verifies `isMDSCode_reedSolomon`,
   instantiates `mds_capacity_threshold_lower_bound` (`3 * C(7, 3) = 105 ≤ 121`, `2 * 11 ≤ 35`)
   and `mds_proximityGap_lower_bound_of_far` (`u₀ = X^2`), alongside
   `linearCode_line_proximityGap_le`.
4. **FRI, STIR, and WHIR RBR soundness building blocks:** exercises `bundleLift_mem_degreeLT`,
   `friTreeWeight_avg_eq_pass_fraction`, `bundleFRI_query_soundness`, `bundleFRI_zeroDrift_sum_lt`,
   `bundleFRI_quasilinear_sum_lt`, `mleEval_fold_decomp`, and `whir_constraint_badSet_card_le`
   with `p = 5` simultaneous constraints.
5. **Crites–Stewart quotient-line, large-field, error-probability-1, and single-line MCA-vs-CA
   witnesses:** discharges all hypotheses of `critesStewart_listCounterexample_to_lineBadSet` on
   `ZMod 11`, instantiates `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca` at exponential
   field size `2 ^ |Fq| ≤ |K|`, `critesStewart_errorProbOne_affineLine` on `GaloisField 3 2` and
   `GaloisField 2 4`, and `exists_line_correlatedAgree_and_mcaBadSet_ge` on `GaloisField 2 4`
   alongside the negative control `¬HasLineCorrelatedAgreement Code2 13 15`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.ProximityGap.Capacity

open Cslib.Code Cslib.Code.Capacity Cslib.Code.FoldedRSProximityGaps Finset Polynomial

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

/-! ### 1. Capacity-Past-Johnson List Decoding & Folding Threshold Sharpness -/

/-- Sixteen distinct evaluation points `0, …, 15` in `ZMod 1021`. -/
private def dom16 : Finset (ZMod 1021) :=
  (Finset.univ : Finset (Fin 16)).image fun i => (i.val : ZMod 1021)

private theorem dom16_card : dom16.card = 16 := by
  have hinj : Function.Injective (fun i : Fin 16 => (i.val : ZMod 1021)) := by
    intro a b h
    have hmod : a.val % 1021 = b.val % 1021 := by
      have := congrArg ZMod.val h
      simpa only [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (by omega : a.val < 1021),
      Nat.mod_eq_of_lt (by omega : b.val < 1021)] at hmod
    exact Fin.ext hmod
  rw [dom16, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Concrete capacity-past-Johnson witness: `multiplicityCode dom16 1020 255` over `ZMod 1021` has
rate `ρ = 1/4`, Johnson bound `1 - √ρ = 1/2`, and is list-decodable up to radius `5/8 > 1/2` with
constant list size `257`. -/
private theorem mult_capacity_past_johnson_1021 :
    IsListDecodable (multiplicityCode dom16 1020 255 : Set (dom16 → Fin 255 → ZMod 1021))
      (5 / 8 : ℝ) 257 := by
  have hchar : ringChar (ZMod 1021) = 0 ∨ 1020 ≤ ringChar (ZMod 1021) :=
    Or.inr (by rw [ZMod.ringChar_zmod_n]; decide)
  have hksn : 1020 < 255 * dom16.card := by rw [dom16_card]; decide
  have hρε : ((1020 : ℕ) : ℝ) / (((255 : ℕ) : ℝ) * (dom16.card : ℝ)) + (1 / 8 : ℝ) < 1 := by
    rw [dom16_card]; norm_num
  have hceil1 : ⌈2 / (1 / 8 : ℝ)⌉₊ = 16 := by
    rw [show (2 : ℝ) / (1 / 8 : ℝ) = (16 : ℕ) by norm_num, Nat.ceil_natCast]
  have hceil2 : ⌈2 * ((16 - 1 : ℕ) : ℝ) / (1 / 8 : ℝ)⌉₊ = 240 := by
    rw [show 2 * ((16 - 1 : ℕ) : ℝ) / (1 / 8 : ℝ) = (240 : ℕ) by norm_num, Nat.ceil_natCast]
  have hs : ⌈2 * ((⌈2 / (1 / 8 : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (1 / 8 : ℝ)⌉₊ +
      (⌈2 / (1 / 8 : ℝ)⌉₊ - 1) ≤ 255 := by
    rw [hceil1, hceil2]
  have hld := isListDecodable_multiplicityCode_capacity (F := ZMod 1021) (D := dom16)
    (k := 1020) (s := 255) (ε := (1 / 8 : ℝ)) hchar (by decide) hksn (by norm_num) hρε hs
  have hrad : (1 : ℝ) - ((1020 : ℕ) : ℝ) / (((255 : ℕ) : ℝ) * (dom16.card : ℝ)) -
      (1 / 8 : ℝ) = 5 / 8 := by
    rw [dom16_card]; norm_num
  have hlist : 1 + ⌊(4 : ℝ) / (1 / 8 : ℝ) ^ 2⌋₊ = 257 := by
    rw [show (4 : ℝ) / (1 / 8 : ℝ) ^ 2 = (256 : ℕ) by norm_num, Nat.floor_natCast]
  rwa [hrad, hlist] at hld

/-- Exact asymptotic folding-threshold sharpness: `s = 9` beats the Johnson bound at `r = 3`,
while `s = 8` fails for every `1 ≤ r ≤ 8`. -/
private theorem gw_folding_threshold_sharp_9_vs_8 :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius 9 3 ρ) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 8 →
      ¬∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - Real.sqrt ρ < gwRadius 8 r ρ) := by
  refine ⟨(gw_min_folding_threshold (s := 9) (r := 3) (by decide) (by decide)).2
      ⟨by decide, by decide⟩, fun r hr1 hr8 => ?_⟩
  rw [gw_min_folding_threshold hr1 hr8]
  rintro ⟨_, hlt⟩
  interval_cases r <;> omega

/-- Repetition-collapse negative control on `ZMod 17`: when `k = 3 ≤ s = 4`, evaluating the Hasse
jet at a single point `α = 5` is already injective on `degreeLT (ZMod 17) 3`. -/
private theorem mult_repetition_collapse_zmod17 :
    Function.Injective fun f : Polynomial.degreeLT (ZMod 17) 3 =>
      hasseJet 4 (5 : ZMod 17) f.val :=
  multiplicityCode_blockEval_injective_of_le (F := ZMod 17) (k := 3) (s := 4) (by decide) 5

/-- Primitive-root order `orderOf (10 : ZMod 1021) = 1020`. -/
private theorem orderOf_ten_zmod1021 : orderOf (10 : ZMod 1021) = 1020 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide : (10 : ZMod 1021) ^ 1020 = 1)
    fun p hp hdvd => ?_
  have hfac : p ∣ 2 * 2 * 3 * 5 * 17 := by
    simpa only [show 2 * 2 * 3 * 5 * 17 = 1020 from rfl] using hdvd
  rcases hp.dvd_mul.1 hfac with h1 | h17
  · rcases hp.dvd_mul.1 h1 with h2 | h5
    · rcases hp.dvd_mul.1 h2 with h3 | h3'
      · rcases hp.dvd_mul.1 h3 with h2a | h2b
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2a; subst this; decide
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2b; subst this; decide
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 h3'
        subst this; decide
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 h5
      subst this; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 h17
    subst this; decide

/-- Eight coset anchors `10 ^ (99 * i)` (`i < 8`) in `ZMod 1021` for non-degenerate FRS. -/
private def frsDom8 : Finset (ZMod 1021) :=
  (Finset.univ : Finset (Fin 8)).image fun i => (10 : ZMod 1021) ^ (99 * i.val)

private theorem ten_pow_inj_1020 {a b : ℕ} (ha : a < 1020) (hb : b < 1020)
    (heq : (10 : ZMod 1021) ^ a = (10 : ZMod 1021) ^ b) : a = b :=
  pow_injOn_Iio_orderOf (x := (10 : ZMod 1021))
    (by rw [Set.mem_Iio, orderOf_ten_zmod1021]; exact ha)
    (by rw [Set.mem_Iio, orderOf_ten_zmod1021]; exact hb) heq

private theorem frsDom8_card : frsDom8.card = 8 := by
  have hinj : Function.Injective fun i : Fin 8 => (10 : ZMod 1021) ^ (99 * i.val) := fun a b h =>
    Fin.ext (by
      have := ten_pow_inj_1020 (by omega : 99 * a.val < 1020) (by omega : 99 * b.val < 1020) h
      omega)
  rw [frsDom8, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Non-degenerate Folded RS parameters on `ZMod 1021`: `s = 99 < k = 198 < s * n = 792`,
rate `ρ = 1/4`. -/
private def frsParams1021 : FRSParams (ZMod 1021) where
  s := 99
  k := 198
  γ := 10
  D := frsDom8
  hs := by decide
  hk := by decide
  hγ := by decide
  hD := Finset.card_pos.1 (by rw [frsDom8_card]; decide)
  hpow := fun a b h => Fin.ext (ten_pow_inj_1020 (by omega) (by omega) h)
  horb := fun p q h => by
    obtain ⟨ip, -, hip⟩ := Finset.mem_image.1 p.1.property
    obtain ⟨iq, -, hiq⟩ := Finset.mem_image.1 q.1.property
    have hpow : (10 : ZMod 1021) ^ (p.2.val + 99 * ip.val) =
        (10 : ZMod 1021) ^ (q.2.val + 99 * iq.val) := by
      simpa only [← hip, ← hiq, pow_add] using h
    have heq := ten_pow_inj_1020
      (by have := p.2.isLt; have := ip.isLt; omega)
      (by have := q.2.isLt; have := iq.isLt; omega) hpow
    have hmod : p.2.val = q.2.val := by have := p.2.isLt; have := q.2.isLt; omega
    have hdiv : ip.val = iq.val := by omega
    exact Prod.ext (Subtype.ext (hip.symm.trans (by rw [hdiv, hiq]))) (Fin.ext hmod)
  hzero := fun h0 => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h0
    exact pow_ne_zero _ (by decide : (10 : ZMod 1021) ≠ 0) hi

/-- Concrete capacity-past-Johnson Folded RS witness: `foldedRS frsParams1021` (`s = 99 < k = 198
< 792`, rate `ρ = 1/4`, `ε = 1/5`) is list-decodable up to radius `11/20 > 1/2 = 1 - √ρ` with
constant list size `101`. -/
private theorem frs_capacity_past_johnson_1021 :
    (1 : ℝ) - Real.sqrt (1 / 4 : ℝ) < 11 / 20 ∧
    IsListDecodable
      (foldedRS frsParams1021 : Set (frsParams1021.D → Fin frsParams1021.s → ZMod 1021))
      (11 / 20 : ℝ) 101 := by
  have hsqrt : (1 : ℝ) - Real.sqrt (1 / 4 : ℝ) < 11 / 20 := by
    have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hksn : frsParams1021.k < frsParams1021.s * frsParams1021.D.card := by
    change 198 < 99 * frsDom8.card; rw [frsDom8_card]; decide
  have hρε : (frsParams1021.k : ℝ) / ((frsParams1021.s : ℝ) * frsParams1021.D.card) +
      (1 / 5 : ℝ) < 1 := by
    change (198 : ℝ) / ((99 : ℝ) * frsDom8.card) + (1 / 5 : ℝ) < 1
    rw [frsDom8_card]; norm_num
  have hceil1 : ⌈2 / (1 / 5 : ℝ)⌉₊ = 10 := by
    rw [show (2 : ℝ) / (1 / 5 : ℝ) = (10 : ℕ) by norm_num, Nat.ceil_natCast]
  have hceil2 : ⌈2 * ((10 - 1 : ℕ) : ℝ) / (1 / 5 : ℝ)⌉₊ = 90 := by
    rw [show 2 * ((10 - 1 : ℕ) : ℝ) / (1 / 5 : ℝ) = (90 : ℕ) by norm_num, Nat.ceil_natCast]
  have hs : ⌈2 * ((⌈2 / (1 / 5 : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (1 / 5 : ℝ)⌉₊ +
      (⌈2 / (1 / 5 : ℝ)⌉₊ - 1) ≤ frsParams1021.s := by
    rw [hceil1, hceil2]; decide
  have hld := isListDecodable_foldedRS_capacity frsParams1021 (ε := (1 / 5 : ℝ))
    hksn (by norm_num) hρε hs
  have hrad : (1 : ℝ) - (frsParams1021.k : ℝ) / ((frsParams1021.s : ℝ) * frsParams1021.D.card) -
      (1 / 5 : ℝ) = 11 / 20 := by
    change (1 : ℝ) - (198 : ℝ) / ((99 : ℝ) * frsDom8.card) - (1 / 5 : ℝ) = 11 / 20
    rw [frsDom8_card]; norm_num
  have hlist : 1 + ⌊(4 : ℝ) / (1 / 5 : ℝ) ^ 2⌋₊ = 101 := by
    rw [show (4 : ℝ) / (1 / 5 : ℝ) ^ 2 = (100 : ℕ) by norm_num, Nat.floor_natCast]
  exact ⟨hsqrt, by rwa [hrad, hlist] at hld⟩

/-! ### 2. Subfield-RS Refutation, Base-Field Failure, List Explosion, and Small-Char Collapse -/

/-- Exact Gaussian binomial bound `2 ^ 4 < gaussianBinom 2 4 2`. -/
private theorem gaussianBinom_two_four_two :
    2 ^ (2 * (4 - 2)) < gaussianBinom 2 4 2 :=
  pow_lt_gaussianBinom (p := 2) (m := 4) (s := 2) (by decide) (by decide)

/-- Concrete unconditional refutation of the polynomial-field Reed–Solomon proximity-gap bound
`1000 * n^10 / Q` past the Johnson bound. -/
private theorem refute_poly_rs_bound_concrete :
    ∃ (F ι : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype ι)
      (α : ι → F) (_ : Function.Injective α) (k : ℕ) (u₀ u₁ : ι → F) (δ : ℝ),
      0 < k ∧ k < Fintype.card ι ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card ι) < δ ∧ δ < 1 - (k : ℝ) / Fintype.card ι ∧
      IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → F)) u₀ u₁ k ∧
      (1000 : ℝ) * (Fintype.card ι : ℝ) ^ 10 / (Fintype.card F : ℝ) <
        (Nat.card {z : F // ∃ v ∈ reedSolomon α k,
          (hammingDist (fun i => u₀ i + z * u₁ i) v : ℝ) ≤ δ * Fintype.card ι} : ℝ) /
          (Fintype.card F : ℝ) :=
  not_exists_poly_proximityGap_bound_reedSolomon 10 (fun _ _ => 1000)

/-- Concrete base-field (`d = 1`) failure strictly below the Johnson bound on `GaloisField 3 3`. -/
private theorem baseField_below_johnson_gf27 :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
    let u₀ : GaloisField 3 3 → GaloisField 3 3 := fun x => x ^ (3 ^ 2)
    let u₁ : GaloisField 3 3 → GaloisField 3 3 := fun x => x ^ (3 ^ 1)
    IsCorrelatedAgreeLe
      (reedSolomon (id : GaloisField 3 3 → GaloisField 3 3) 2 :
        Set (GaloisField 3 3 → GaloisField 3 3)) u₀ u₁ 3 ∧
    (1 : ℝ) - 1 / (3 : ℝ) < 1 - Real.sqrt ((2 : ℝ) / (3 ^ 3 : ℝ)) ∧
    (3 ^ 3 - 1) / (3 - 1) ≤
      Nat.card {z : GaloisField 3 3 //
        ∃ v ∈ reedSolomon (id : GaloisField 3 3 → GaloisField 3 3) 2,
          hammingDist (fun x => u₀ x + z * u₁ x) v ≤ 3 ^ 3 - 3 ^ 2} := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 3 (by decide)
  have h := baseFieldRS_below_johnson_obstruction (p := 3) (m := 3) (Fq := GaloisField 3 3)
    (by decide) (by decide) hcard
  simpa only [show 3 - 3 = 0 from rfl, pow_zero, show 1 + 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl, pow_one, show 3 - 1 = 2 from rfl, Nat.cast_ofNat] using h

/-- Concrete superpolynomial list-size explosion witness over `GaloisField 2 4`. -/
private theorem listSize_explosion_gf16 :
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
    let u : GaloisField 2 4 → GaloisField 2 4 := fun x => x ^ (2 ^ 2)
    ∃ L : Finset (GaloisField 2 4 → GaloisField 2 4),
      2 ^ (2 * (4 - 2)) < L.card ∧
      ∀ v ∈ L, v ∈ reedSolomon (algebraMap (GaloisField 2 4) (GaloisField 2 4)) 3 ∧
        hammingDist u v ≤ 2 ^ 4 - 2 ^ 2 := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 4 (by decide)
  obtain ⟨hgt, _, L, hLcard, hLmem⟩ := reedSolomon_superpolynomial_listSize_explosion
    (p := 2) (m := 4) (Fq := GaloisField 2 4) (K := GaloisField 2 4) (by decide) hcard
  refine ⟨L, hgt.trans_le hLcard, ?_⟩
  simpa only [show 4 / 2 = 2 from rfl, show 2 - 1 = 1 from rfl, pow_one,
    show 2 + 1 = 3 from rfl, Algebra.algebraMap_self, RingHom.id_apply] using hLmem

/-- Matched failing control over `ZMod 17` at `k = 18`: order-1 Hasse kernel has dimension `≥ 2`. -/
private theorem hasse_ker_collapse_zmod17 :
    let D1 : Polynomial.degreeLT (ZMod 17) 18 →ₗ[ZMod 17] (ZMod 17)[X] :=
      (Polynomial.hasseDeriv 1).comp (Polynomial.degreeLT (ZMod 17) 18).subtype
    2 ≤ Module.finrank (ZMod 17) (LinearMap.ker D1) :=
  smallChar_hasseDeriv_ker_ge_two (p := 17) (k := 18) (F := ZMod 17) (by decide)

/-- Non-vacuity check for `smallChar_multiplicity_proximityGap_obstruction` at
`p = 2, m = 4, d = 2, a = 1` (`s = 2, k = 4, |D| = 16, Q = 256`). -/
private theorem smallChar_mult_obstruction_gf16_nonvacuous :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Field FQ) (_ : Fintype Fq) (_ : Fintype FQ)
      (_ : DecidableEq FQ) (_ : CharP Fq 2) (_ : CharP FQ 2) (_ : Algebra Fq FQ)
      (ω : FQ),
      let D : Finset FQ := Finset.univ.image (algebraMap Fq FQ)
      let u₀p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (4 - 1 - j.val))
      let u₁p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (4 - 2 - j.val))
      let u₀ : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ 2) else 0
      let u₁ : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ 2) else 0
      IsCorrelatedAgreeLe (multiplicityCode D 4 2 : Set (D → Fin 2 → FQ)) u₀ u₁ 2 ∧
      gaussianBinom 2 4 2 ≤
        Nat.card {z : FQ // ∃ v ∈ multiplicityCode D 4 2,
          hammingDist (fun x j => u₀ x j + z * u₁ x j) v ≤ 12} + 15 := by
  classical
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hq, _, hb⟩ :=
    exists_finiteField_powerBasis 2 4 2 (by decide) (by decide)
  let _ : DecidableEq FQ := Classical.decEq FQ
  have h := smallChar_multiplicity_proximityGap_obstruction (p := 2) (m := 4) (d := 2) (a := 1)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) hq ω b hb
  exact ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ω, h⟩

/-! ### 3. Sharp MDS Capacity Threshold (`ZMod 11`, `n = 7, k = 2`) -/

/-- Seven distinct evaluation points `0, …, 6` in `ZMod 11`. -/
private def points7 : Fin 7 → ZMod 11 := fun i => (i.val : ZMod 11)

private theorem points7_inj : Function.Injective points7 := by decide

private theorem rs_zmod11_7_2_isMDS : IsMDSCode (reedSolomon points7 2) 2 :=
  isMDSCode_reedSolomon points7_inj (by decide)

/-- Concrete instantiation of `mds_capacity_threshold_lower_bound` on `[7, 2]_{11}` Reed–Solomon:
`3 * C(7, 3) = 105 ≤ 121 = 11^2` and `2 * 11 = 22 ≤ 35 = C(7, 3)` yield an affine line with
`CA ≤ 2` and close-scalar fraction `≥ 1/2` at exact capacity `δ = 4/7`. -/
private theorem mds_capacity_lower_bound_zmod11 :
    ∃ u₀ u₁ : Fin 7 → ZMod 11,
      IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 2 ∧
      (1 : ℝ) / 2 ≤
        (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) := by
  have h := mds_capacity_threshold_lower_bound rs_zmod11_7_2_isMDS
    (by decide) (by decide) (by decide)
  simpa only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, show 7 - (2 + 1) = 4 from rfl] using h

/-- Matching universal linear-code upper bound on `[7, 2]_{11}` Reed–Solomon at `a = 6` (`≤ 7`). -/
private theorem linear_upper_bound_zmod11 (u₀ u₁ : Fin 7 → ZMod 11)
    (hCA : IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 5) :
    Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
      hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 1} ≤ 7 := by
  have h := linearCode_line_proximityGap_le (reedSolomon points7 2) (a := 6)
    (by decide) (by decide) u₀ u₁ hCA
  simpa only [Fintype.card_fin, show 7 - 6 = 1 from rfl,
    show Nat.choose 7 6 = 7 from by decide] using h

/-- Concrete fixed-far-basepoint MDS lower bound on `[7, 2]_{11}` Reed–Solomon with `u₀ = X^2`. -/
private theorem mds_far_basepoint_zmod11 :
    let u₀ : Fin 7 → ZMod 11 := fun i => (points7 i) ^ 2
    ∃ u₁ : Fin 7 → ZMod 11,
      IsCorrelatedAgreeLe (reedSolomon points7 2 : Set (Fin 7 → ZMod 11)) u₀ u₁ 2 ∧
      (1 - 1 / (11 : ℝ)) * (((35 : ℝ) / 11) / ((35 : ℝ) / 11 + 1)) <
        (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
          hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) ∧
      (Nat.card {z : ZMod 11 // ∃ v ∈ reedSolomon points7 2,
        hammingDist (fun i => u₀ i + z * u₁ i) v ≤ 4} : ℝ) / (11 : ℝ) ≤ 1 - 1 / (11 : ℝ) := by
  intro u₀
  have hfar : ∀ v ∈ reedSolomon points7 2, 7 - (2 + 1) < hammingDist u₀ v := by
    intro v hv
    obtain ⟨f, hfdeg, rfl⟩ := mem_reedSolomon.1 hv
    let H : (ZMod 11)[X] := X ^ 2 - f
    have hHne : H ≠ 0 := fun h0 => by
      have := Polynomial.degree_X_pow (R := ZMod 11) 2 ▸ sub_eq_zero.1 h0 ▸ hfdeg
      exact lt_irrefl _ this
    have hHdeg : H.natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · by_cases hf0 : f = 0
        · rw [hf0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; decide
        · rw [Polynomial.natDegree_X_pow]; exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hfdeg
    have hsub : (Finset.univ.filter fun i : Fin 7 => u₀ i = f.eval (points7 i)).image points7 ⊆
        H.roots.toFinset := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hHne).2 ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        sub_eq_zero]
      exact (Finset.mem_filter.1 hi).2
    have hle : (Finset.univ.filter fun i : Fin 7 => u₀ i = f.eval (points7 i)).card ≤ 2 :=
      calc _ = ((Finset.univ.filter fun i : Fin 7 =>
            u₀ i = f.eval (points7 i)).image points7).card :=
            (Finset.card_image_of_injective _ points7_inj).symm
        _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ H.roots.card := Multiset.toFinset_card_le _
        _ ≤ H.natDegree := Polynomial.card_roots' H
        _ = 2 := hHdeg
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
      (fun i => u₀ i = f.eval (points7 i))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    rw [hammingDist]; simp only [ne_eq]; omega
  have h := mds_proximityGap_lower_bound_of_far (t := 1) rs_zmod11_7_2_isMDS le_rfl (by decide)
    u₀ (by simpa only [Fintype.card_fin] using hfar)
  simpa only [Fintype.card_fin, ZMod.card, mdsOverlapBound_one, pow_one,
    show Nat.choose 7 3 = 35 from by decide, Nat.cast_ofNat, show 7 - (2 + 1) = 4 from rfl] using h

/-! ### 4. Bundle-Preserving FRI, STIR, and WHIR RBR Building Blocks -/

private theorem bundleLift_degree_test (v : Fin 2 → (ZMod 17)[X])
    (hv : ∀ c, v c ∈ Polynomial.degreeLT (ZMod 17) 4) :
    bundleLift 2 v ∈ Polynomial.degreeLT (ZMod 17) 8 := by
  simpa only [show 2 * 4 = 8 from rfl] using bundleLift_mem_degreeLT v hv

private theorem mleEval_fold_test (f₀ f₁ : (ZMod 17)[X]) (w : Fin 3 → ZMod 17) :
    mleEval 3 (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) w =
      (1 - w 0) * mleEval 2 f₀ (w ∘ Fin.succ) + w 0 * mleEval 2 f₁ (w ∘ Fin.succ) :=
  mleEval_fold_decomp 2 f₀ f₁ w

private theorem whir_five_constraints_independent_of_p
    (w : Fin 5 → Fin 3 → ZMod 17) (a₀ a₁ : Fin 5 → ZMod 17)
    (Lfin : Finset (Fin 2 → (ZMod 17)[X])) (U : Finset (ZMod 17)) :
    (U.filter fun z => ∃ g ∈ Lfin,
      (∃ t : Fin 5, mleEvalLinear 3 (w t) (g 0) ≠ a₀ t ∨
        mleEvalLinear 3 (w t) (g 1) ≠ a₁ t) ∧
      (∀ t : Fin 5, mleEvalLinear 3 (w t) (g 0 + C z * g 1) = a₀ t + z * a₁ t)).card ≤
      Lfin.card :=
  whir_constraint_badSet_card_le (fun t => mleEvalLinear 3 (w t)) a₀ a₁ Lfin U

private theorem fri_telescoping_sums_concrete :
    (∑ i ∈ Finset.range 4,
      (((2 * (2 - 1) * (2 ^ (4 - (i + 1)) * 4) +
        2 ^ (i + 1) * (2 ^ (4 - (i + 1)) * 8) *
          (2 * (2 - 1) * (2 ^ (4 - (i + 1)) * 4) + (2 - 1)) : ℕ) : ℝ) / (1 * 1000 : ℝ)) <
      (5 * ((2 ^ 4 * 8) * (2 ^ 4 * 4) : ℕ) : ℝ) / (1 * 1000 : ℝ)) ∧
    (∑ i ∈ Finset.range 4,
      ((2 * ((2 : ℝ) - 1) * ((2 ^ (4 - (i + 1)) * 4 : ℕ) : ℝ) +
        (2 * ((2 : ℝ) - 1) * ((2 ^ (4 - (i + 1)) * 4 : ℕ) : ℝ) + ((2 : ℝ) - 1)) *
          (2 * (4 : ℝ) / (1 / 2 : ℝ))) / (1 * 1000 : ℝ)) <
      (8 * (4 : ℝ) * ((2 ^ 4 * 4 : ℕ) : ℝ)) / ((1 / 2 : ℝ) * 1 * 1000)) :=
  ⟨bundleFRI_zeroDrift_sum_lt (m := 2) (R := 4) (nR := 8) (kR := 4)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
   bundleFRI_quasilinear_sum_lt (m := 2) (R := 4) (kR := 4)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem fri_query_tree_concrete
    (pass : ∀ i : Fin 2, Fin (2 ^ i.val * 2) → Bool)
    (hlt : (∑ u : Fin 2, friTreeWeight 2 2 2 pass u) / (2 : ℝ) < 1 / 2) :
    let allPass (x : Fin (2 ^ 2 * 2)) : Prop :=
      ∀ i : Fin 2,
        have hi : x.val % (2 ^ i.val * 2) < 2 ^ i.val * 2 :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos (by decide) _) (by decide))
        pass i ⟨x.val % (2 ^ i.val * 2), hi⟩ = true
    ((∑ x : Fin (2 ^ 2 * 2), if allPass x then (1 : ℝ) else 0) / ((2 ^ 2 * 2 : ℕ) : ℝ)) ^ 3 <
      (1 / 2 : ℝ) ^ 3 :=
  bundleFRI_query_soundness 2 2 2 3 (by decide) (by decide) (by decide) pass hlt

/-! ### 5. Crites–Stewart Quotient-Line, Large-Field, Error-1, and Single-Line MCA Witnesses -/

/-- Concrete `(X - β)` quotient-line witness over `ZMod 11` (`n = 5, k = 1, e = 2`):
`u = ![0, 1, 2, 0, 0]` agrees on `3` points with both `0` and `X` in `reedSolomon alpha5_11 2`. -/
private theorem zmod11_critesStewart_listCounterexample :
    let alpha5 : Fin 5 → ZMod 11 := fun i => (i.val : ZMod 11)
    ∃ β : ZMod 11, (∀ i : Fin 5, alpha5 i ≠ β) ∧
      let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
      let u₀ := quotientLineBase alpha5 β u
      let u₁ := quotientLineDir alpha5 β
      IsCorrelatedAgreeLe (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) u₀ u₁ 1 ∧
      mcaBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ =
        lineBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ ∧
      2 ≤ (lineBadSet (reedSolomon alpha5 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁).card := by
  intro alpha5
  have hinj : Function.Injective alpha5 := by
    intro a b h
    have hmod : a.val % 11 = b.val % 11 := by
      have := congrArg ZMod.val h
      simpa only [alpha5, ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (by omega : a.val < 11), Nat.mod_eq_of_lt (by omega : b.val < 11)] at hmod
    exact Fin.ext hmod
  let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
  let c₀ : Fin 5 → ZMod 11 := fun _ => 0
  let c₁ : Fin 5 → ZMod 11 := fun i => alpha5 i
  have hc₀_mem : c₀ ∈ reedSolomon alpha5 2 := (reedSolomon alpha5 2).zero_mem
  have hc₁_mem : c₁ ∈ reedSolomon alpha5 2 := by
    have hdeg : (X : (ZMod 11)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X]; decide
    simpa [c₁] using eval_mem_reedSolomon alpha5 hdeg
  have hne : c₀ ≠ c₁ := fun h => by
    have := congrFun h 1
    simp [c₀, c₁, alpha5] at this
  have hd₀ : hammingDist u c₀ ≤ 2 := by decide
  have hd₁ : hammingDist u c₁ ≤ 2 := by decide
  let L : Finset (Fin 5 → ZMod 11) := {c₀, c₁}
  have hL_card : L.card = 2 := Finset.card_pair hne
  obtain ⟨β, hβ_ne, hca, hmca, hbound⟩ :=
    critesStewart_listCounterexample_to_lineBadSet hinj (k := 1) (e := 2)
      (by decide) (by decide) u L fun c hc => by
        simp only [L, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨hc₀_mem, hd₀⟩
        · exact ⟨hc₁_mem, hd₁⟩
  rw [hL_card, Fintype.card_fin, ZMod.card] at hbound
  dsimp only [u] at hbound
  exact ⟨β, hβ_ne, hca, hmca, by omega⟩

/-- Concrete `𝔽₉ = GaloisField 3 2` (`q = 3, r = 1`) error-probability-1 affine-line witness. -/
private theorem gf9_critesStewart_errorProbOne :
    let F := GaloisField 3 2
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    lineBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ ∧
    mcaBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ := by
  classical
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (3 ^ 1) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]; decide
  obtain ⟨_, _, _, hline, hmca, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 3) (a := 1) (r := 1)
      hcard le_rfl (by decide) (by decide)
  exact ⟨hline, hmca⟩

-- Concrete `𝔽₁₆ = GaloisField 2 4` (`q = 4`) higher-dimension error-1 witness, single-line
-- CA-consequent vs. MCA-bad-set witness, and negative control showing `Code2` itself fails
-- `HasLineCorrelatedAgreement Code2 13 15`.
example :
    let F := GaloisField 2 4
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code3 : Set (F → F) := (reedSolomon (id : F → F) 3 : Set (F → F))
    let Code2 : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    mcaBadSet Code3 11 (frobPowerBase 4 2) (frobPowerDir 4 2) = univ ∧
    (∃ u₀' u₁' : F → F,
      (∃ (T : Finset F) (v₀ v₁ : F → F),
        v₀ ∈ Code2 ∧ v₁ ∈ Code2 ∧ 3 ≤ T.card ∧ ∀ x ∈ T, u₀' x = v₀ x ∧ u₁' x = v₁ x) ∧
      (∀ z : F, z ≠ 0 → z ∈ mcaBadSet Code2 13 u₀' u₁') ∧
      15 ≤ (mcaBadSet Code2 13 u₀' u₁').card) ∧
    ¬HasLineCorrelatedAgreement Code2 13 15 := by
  classical
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (2 ^ 2) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]; decide
  obtain ⟨_, _, _, _, hmca3, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 2) (a := 2) (r := 2)
      hcard (by decide) (by decide) (by decide)
  obtain ⟨_, u₀', u₁', hca2, hmca2_nz, hmca2⟩ :=
    exists_line_correlatedAgree_and_mcaBadSet_ge (F := F) (p := 2) (a := 2) hcard (by decide)
  have hnot_ca : ¬HasLineCorrelatedAgreement (reedSolomon (id : F → F) 2 : Set (F → F)) 13 15 := by
    intro hca_contract
    obtain ⟨_, _, hca1, hline11, _, _⟩ :=
      critesStewart_errorProbOne_affineLine (F := F) (p := 2) (a := 2) (r := 1)
        hcard le_rfl (by decide) (by decide)
    have hline13 :
        lineBadSet (reedSolomon (id : F → F) 2 : Set (F → F)) 13
          (frobPowerBase (2 ^ 2) 1) (frobPowerDir (2 ^ 2) 1) = univ :=
      Finset.eq_univ_iff_forall.2 fun z => by
        obtain ⟨c, hc, hd⟩ := mem_lineBadSet.1 (hline11.symm ▸ mem_univ z)
        exact mem_lineBadSet.2 ⟨c, hc, hd.trans (by decide)⟩
    have hle := hca_contract.card_lineBadSet_le (by rw [hcard]; decide)
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca1 T v₀ v₁ hv₀ hv₁ hT).trans (by rw [hcard]; decide))
    rw [hline13, Finset.card_univ, hcard] at hle
    omega
  exact ⟨hmca3, ⟨u₀', u₁', hca2, hmca2_nz, hmca2⟩, hnot_ca⟩

-- Exponential-field-size instantiation of
-- `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca` at `C₀ = 1, c = 2` with
-- `Q_min := 2 ^ (2 ^ m)`, refuting any `|K| ≥ 2 ^ |Fq|`-guarded `n ^ 2` CA/MCA bound on a fixed
-- subfield domain.
example :
    ∃ (m k e : ℕ) (Fq K : Type) (_ : Field Fq) (_ : Fintype Fq)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra Fq K),
      Fintype.card Fq = 2 ^ m ∧
      2 ^ Fintype.card Fq ≤ Fintype.card K ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card Fq) < (e : ℝ) / Fintype.card Fq ∧
      (e : ℝ) / Fintype.card Fq < 1 - (k : ℝ) / Fintype.card Fq ∧
      ¬HasLineCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
          ((2 ^ m) ^ 2) ∧
      ¬HasLineMutualCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
          ((2 ^ m) ^ 2) := by
  obtain ⟨m, k, e, _, _, hke, hlo, hhi, hQ⟩ :=
    critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca 1 2
  obtain ⟨Fq, K, _, _, _, _, _, _, u₀, u₁, hcardq, hcardK, hca_line, hmca_eq, hgt, _⟩ :=
    hQ (2 ^ (2 ^ m))
  have hnot_ca :
      ¬HasLineCorrelatedAgreement (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e
        ((2 ^ m) ^ 2) := by
    intro hca_contract
    have hle := hca_contract.card_lineBadSet_le (by omega)
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca_line T v₀ v₁ hv₀ hv₁ hT).trans (by omega))
    rw [← hmca_eq] at hle
    have hleR :
        ((mcaBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁).card : ℝ) ≤
          (1 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
      simpa only [one_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ).2 hle)
    linarith
  exact ⟨m, k, e, Fq, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hcardq, hcardq.symm ▸ hcardK, by rwa [hcardq], by rwa [hcardq],
    hnot_ca, fun hmca => hnot_ca hmca.to_correlatedAgreement⟩

end CslibFrontierTests.Foundations.Data.Code.ProximityGap.Capacity
