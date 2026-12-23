/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardCore
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized `ℓ_p`-Norm Hardcore Lemma and `ℓ_1`-Witness XOR Lemma (Chen–Lyu)

This module formalizes the generalized `ℓ_p`-norm witness framework of Chen and Lyu
[ChenLyu2021], covering the `ℓ_1`-witness proof of Yao's XOR lemma (`p = 1` / `q = ∞`) [Yao1982],
the `ℓ_{4/3}`-norm witness regime (`p = 4/3` / `q = 4`) used in Chen and Lyu's derandomized XOR
lemma [ChenLyu2021], and a one-way bridge from pointwise-bounded `ℓ_∞`-witnesses (`p = ∞` /
`q = 1`) to Impagliazzo's `IsHardCoreMeasure` [Impagliazzo1995] (see
`CslibFrontier.Computability.Circuit.Boolean.HardCore` for Impagliazzo's hardcore lemma from mild
hardness).

## Mathematical summary and source mapping ([ChenLyu2021])

Fix a finite nonempty domain `X` equipped with the uniform expectation inner product
`expectInner u v = 𝔼 x, u x * v x` and the extended normalized `L^p` norm `extLpNorm p u`
for `p ∈ [1, ∞]` (agreeing with `Cslib.lpNorm p.toReal u` for finite `p` and `max_x |u x|`
for `p = ⊤`).

1. **Finite `L^p` duality (`1 ≤ p ≤ ∞`):**
   - Minkowski's triangle inequality (`extLpNorm_add_le`), exponent monotonicity
     (`extLpNorm_le_of_le`), tensor-power multiplicativity (`extLpNorm_tensorPow`),
     compactness and convexity of closed `L^p` balls (`isCompact_extLpNorm_le`,
     `convex_extLpNorm_le`),
   - Hölder's inequality (`abs_expectInner_le_mul_extLpNorm`) for any Hölder conjugate pair
     `p.HolderConjugate q`, and exact dual-norm attainment
     (`exists_extLpNorm_eq_one_expectInner_eq`).

2. **`(δ, ε)`-`ℓ_p`-witnesses and exact convex duality:**
   A function `h : X → ℝ` is a `(δ, ε)`-`ℓ_p`-witness (`IsLpWitness p f F δ ε h`) for `f`
   against a function class `F` if `extLpNorm p h ≤ 1 - δ` and `|expectInner (f - h) g| ≤ ε`
   for every `g ∈ F`.
   - **Weak duality (`expectInner_sub_le_of_isLpWitness`):** any witness forces
     `expectInner f C.eval - ε * C.weightL1 ≤ 1 - δ` for every `Sum ∘ F` function `C` with
     `extLpNorm q C.eval ≤ 1`.
   - **Strong convex duality (`exists_isLpWitness_or_exists_nonneg_linearSum`):** for any
     finite negation-closed `F` and `δ ≤ 1`, `ε > 0`, combining Hahn–Banach compact-closed
     separation (`geometric_hahn_banach_compact_closed`) with the Affine Farkas lemma
     (`Matrix.exists_dual_le_of_forall_le`) shows that either a `(δ, ε)`-`ℓ_p`-witness exists
     or there is a nonnegative linear combination `C` of `F` with `extLpNorm q C = 1` and
     `1 - δ + ε * ∑ w < expectInner f C` (hence `∑ w < δ / ε` whenever `extLpNorm p f ≤ 1`).

3. **Inapproximability-to-Witness Lemma ([ChenLyu2021]):**
   `exists_isLpWitness_of_forall_sumComplexity_lt` sparsifies the dual linear combination via
   finite-PMF Hoeffding sampling (`Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`, for
   `n ≥ 2`) and Carathéodory's theorem (`convexHull_eq_union`, for `n = 1`): for every `n ≥ 1`,
   finite negation-closed family `F` of `[-1, 1]`-bounded functions on `BitString n`, Hölder
   conjugates `p, q ∈ [1, ∞]`, `[-1, 1]`-bounded `f`, `δ < 1`, and `ε > 0`, if every `Sum ∘ F`
   function `C` with at most `⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms, `C.weightL1 ≤ δ / ε`, and
   `extLpNorm q C.eval ≤ 1` satisfies `expectInner f C.eval < 1 - δ`, then `f` admits a
   `(δ, ε)`-`ℓ_p`-witness against `F`.

4. **`ℓ_1`-witness XOR Lemma and specializations (`p = 1`, `p = ∞`, `p = 4/3`):**
   - **`p = 1, q = ∞` (`ℓ_1`-witness XOR lemma):**
     `abs_expectInner_tensorPow_le_of_isL1Witness` proves by block induction that any
     `(δ, ε)`-`ℓ_1`-witness bounds `|expectInner (tensorPow f k) G|` by
     `ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k` whenever every single-block restriction of `G`
     lies in `F`. Pairing with `exists_isLpWitness_of_forall_sumComplexity_lt` at `(1, ⊤)` gives
     the class-generic XOR lemma on `Cslib.Circuits.Boolean.xorPower`
     (`abs_expectInner_xorPower_le_of_forall_sumLinf_lt`,
     `card_eq_xorPower_div_le_of_forall_sumLinf_lt`), requiring no closure of `F` under majority.
   - **`p = ∞, q = 1` (one-way bridge to `IsHardCoreMeasure`):**
     `isHardCoreMeasure_of_isLinfWitness` converts a pointwise-bounded `ℓ_∞`-witness
     (`extLpNorm ⊤ h ≤ 1 - δ`, which forces `M x ≥ δ / 2` on every input `x`) into a
     `Cslib.Circuits.Boolean.IsHardCoreMeasure` of density `δ / 2` and advantage `ε / (2 * δ)`.
     Because a general Impagliazzo hard-core measure may vanish on an easy `F`-recognizable region,
     `IsLpWitness ⊤` is strictly stronger than `IsHardCoreMeasure` and does not recover
     Impagliazzo's hardcore lemma from mild `(1 - δ)`-hardness (see `HardCore.lean`).
   - **`p = 4/3, q = 4`:**
     `exists_isL43Witness_of_forall_sumL4_lt` instantiates the witness lemma for the
     `ℓ_{4/3}`-norm regime of [ChenLyu2021].

## Main definitions

* `Cslib.Circuits.Boolean.expectInner`: uniform expectation inner product `𝔼 x, u x * v x`.
* `Cslib.Circuits.Boolean.extLpNorm`: normalized `L^p` norm for `p : ℝ≥0∞` (`1 ≤ p ≤ ⊤`).
* `Cslib.Circuits.Boolean.tensorPow`: `k`-fold tensor product `∏ i, h (t i)`.
* `Cslib.Circuits.Boolean.LinearSum`: `T`-term weighted linear combination `∑ i, w i * g i`.
* `Cslib.Circuits.Boolean.IsLpWitness`: `(δ, ε)`-`ℓ_p`-witness for `f` against `F`.

## Main results

* `Cslib.Circuits.Boolean.abs_expectInner_le_mul_extLpNorm`: finite `L^p`–`L^q` Hölder inequality.
* `Cslib.Circuits.Boolean.exists_extLpNorm_eq_one_expectInner_eq`: dual norm attainment.
* `Cslib.Circuits.Boolean.expectInner_sub_le_of_isLpWitness`: weak duality for `IsLpWitness`.
* `Cslib.Circuits.Boolean.exists_isLpWitness_or_exists_nonneg_linearSum`: exact convex duality.
* `Cslib.Circuits.Boolean.exists_isLpWitness_of_forall_sumComplexity_lt`: inapproximability-to-
  witness lemma [ChenLyu2021].
* `Cslib.Circuits.Boolean.abs_expectInner_tensorPow_le_of_isL1Witness`,
  `Cslib.Circuits.Boolean.abs_expectInner_xorPower_le_of_forall_sumLinf_lt`,
  `Cslib.Circuits.Boolean.card_eq_xorPower_div_le_of_forall_sumLinf_lt`: `ℓ_1`-witness XOR lemma
  for arbitrary function classes [ChenLyu2021, Yao1982].
* `Cslib.Circuits.Boolean.isHardCoreMeasure_of_isLinfWitness`,
  `Cslib.Circuits.Boolean.exists_isL43Witness_of_forall_sumL4_lt`: one-way `ℓ_∞`-witness to
  `IsHardCoreMeasure` bridge [Impagliazzo1995] and `ℓ_{4/3}` specialization [ChenLyu2021].

## References

* [L. Chen, X. Lyu, *Inverse-Exponential Correlation Bounds and Extremely Rigid Matrices from a
  New Derandomized XOR Lemma*][ChenLyu2021]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Uniform expectation inner product and extended `L^p` norms (`1 ≤ p ≤ ∞`) -/

section ExpectInner

variable {X : Type*} [Fintype X]

/-- The uniform expectation inner product `⟨u, v⟩ = 𝔼_{x ∈ X} [u x * v x]`. -/
@[expose] noncomputable def expectInner (u v : X → ℝ) : ℝ :=
  𝔼 x, u x * v x

theorem expectInner_comm (u v : X → ℝ) : expectInner u v = expectInner v u :=
  expect_congr rfl fun _ _ => mul_comm _ _

theorem expectInner_add_left (u₁ u₂ v : X → ℝ) :
    expectInner (u₁ + u₂) v = expectInner u₁ v + expectInner u₂ v := by
  simp only [expectInner, Pi.add_apply, add_mul, expect_add_distrib]

theorem expectInner_add_right (u v₁ v₂ : X → ℝ) :
    expectInner u (v₁ + v₂) = expectInner u v₁ + expectInner u v₂ := by
  simp only [expectInner, Pi.add_apply, mul_add, expect_add_distrib]

theorem expectInner_sub_left (u₁ u₂ v : X → ℝ) :
    expectInner (u₁ - u₂) v = expectInner u₁ v - expectInner u₂ v := by
  simp only [expectInner, Pi.sub_apply, sub_mul, expect_sub_distrib]

theorem expectInner_sub_right (u v₁ v₂ : X → ℝ) :
    expectInner u (v₁ - v₂) = expectInner u v₁ - expectInner u v₂ := by
  simp only [expectInner, Pi.sub_apply, mul_sub, expect_sub_distrib]

theorem expectInner_smul_left (c : ℝ) (u v : X → ℝ) :
    expectInner (c • u) v = c * expectInner u v := by
  simp only [expectInner, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_expect]

theorem expectInner_smul_right (c : ℝ) (u v : X → ℝ) :
    expectInner u (c • v) = c * expectInner u v := by
  rw [expectInner_comm, expectInner_smul_left, expectInner_comm]

theorem expectInner_neg_left (u v : X → ℝ) :
    expectInner (-u) v = -expectInner u v := by
  simp only [expectInner, Pi.neg_apply, neg_mul, expect_neg_distrib]

theorem expectInner_neg_right (u v : X → ℝ) :
    expectInner u (-v) = -expectInner u v := by
  simp only [expectInner, Pi.neg_apply, mul_neg, expect_neg_distrib]

theorem expectInner_zero_left (v : X → ℝ) : expectInner 0 v = 0 := by
  simp only [expectInner, Pi.zero_apply, zero_mul, expect_const_zero]

theorem expectInner_zero_right (u : X → ℝ) : expectInner u 0 = 0 := by
  simp only [expectInner, Pi.zero_apply, mul_zero, expect_const_zero]

theorem expectInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → X → ℝ) (v : X → ℝ) :
    expectInner (fun x => ∑ i ∈ s, u i x) v = ∑ i ∈ s, expectInner (u i) v := by
  simp only [expectInner, sum_mul, expect_sum_comm]

theorem expectInner_sum_right {ι : Type*} (s : Finset ι) (u : X → ℝ) (v : ι → X → ℝ) :
    expectInner u (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, expectInner u (v i) := by
  simp only [expectInner, mul_sum, expect_sum_comm]

end ExpectInner

section ExpectInnerAndLp

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The extended normalized `L^p` norm on a finite nonempty domain `X`, for `p ∈ [1, ∞]`:
`max_{x ∈ X} |u x|` when `p = ⊤`, and `Cslib.lpNorm p.toReal u` when `p ≠ ⊤`. -/
@[expose] noncomputable def extLpNorm (p : ℝ≥0∞) (u : X → ℝ) : ℝ :=
  if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty (fun x => |u x|)
  else Cslib.lpNorm p.toReal u

theorem extLpNorm_top (u : X → ℝ) :
    extLpNorm ⊤ u = Finset.univ.sup' Finset.univ_nonempty (fun x => |u x|) := by
  simp only [extLpNorm, ↓reduceIte]

theorem extLpNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (u : X → ℝ) :
    extLpNorm p u = Cslib.lpNorm p.toReal u := by
  simp only [extLpNorm, hp, ↓reduceIte]

theorem extLpNorm_one (u : X → ℝ) : extLpNorm 1 u = 𝔼 x, |u x| := by
  rw [extLpNorm_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one, Cslib.lpNorm_one]

theorem extLpNorm_nonneg (p : ℝ≥0∞) (u : X → ℝ) : 0 ≤ extLpNorm p u := by
  by_cases hp : p = ⊤
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [hp, extLpNorm_top]
    exact (abs_nonneg (u x₀)).trans (le_sup' (fun x => |u x|) (mem_univ x₀))
  · exact extLpNorm_of_ne_top hp u ▸ Cslib.lpNorm_nonneg _ _

theorem abs_apply_le_extLpNorm_top (u : X → ℝ) (x : X) : |u x| ≤ extLpNorm ⊤ u := by
  rw [extLpNorm_top]
  exact le_sup' (fun y => |u y|) (mem_univ x)

theorem extLpNorm_top_le_iff {u : X → ℝ} {c : ℝ} :
    extLpNorm ⊤ u ≤ c ↔ ∀ x, |u x| ≤ c := by
  rw [extLpNorm_top, sup'_le_iff]
  simp only [mem_univ, true_implies]

theorem extLpNorm_zero {p : ℝ≥0∞} (hp : p ≠ 0) : extLpNorm p (0 : X → ℝ) = 0 := by
  by_cases htop : p = ⊤
  · exact htop ▸ le_antisymm (extLpNorm_top_le_iff.2 fun _ => by simp) (extLpNorm_nonneg ⊤ 0)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    simp [extLpNorm_of_ne_top htop, Cslib.lpNorm, hpos.ne']

theorem extLpNorm_const {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) :
    extLpNorm p (fun _ : X => c) = |c| := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top]
    exact sup'_const _ _
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, Cslib.lpNorm, Fintype.expect_const,
      Real.rpow_rpow_inv (abs_nonneg c) hpos.ne']

theorem extLpNorm_smul {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (u : X → ℝ) :
    extLpNorm p (c • u) = |c| * extLpNorm p u := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top, extLpNorm_top]
    obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun y => |u y|)
    refine le_antisymm (sup'_le _ _ fun x _ => ?_) ?_
    · simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (le_sup' (fun y => |u y|) (mem_univ x)) (abs_nonneg c)
    · rw [hx₀]
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        le_sup' (fun y => |(c • u) y|) (mem_univ x₀)
  · rw [extLpNorm_of_ne_top htop, extLpNorm_of_ne_top htop]
    exact Cslib.lpNorm_const_mul (ENNReal.toReal_pos hp htop).ne' c u

theorem extLpNorm_neg (p : ℝ≥0∞) (u : X → ℝ) : extLpNorm p (-u) = extLpNorm p u := by
  by_cases htop : p = ⊤
  · simp only [htop, extLpNorm_top, Pi.neg_apply, abs_neg]
  · simp only [extLpNorm_of_ne_top htop, Cslib.lpNorm, Pi.neg_apply, abs_neg]

theorem extLpNorm_le_extLpNorm_top {p : ℝ≥0∞} (hp : p ≠ 0) (u : X → ℝ) :
    extLpNorm p u ≤ extLpNorm ⊤ u := by
  by_cases htop : p = ⊤
  · exact htop ▸ le_rfl
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [extLpNorm_of_ne_top htop, Cslib.lpNorm]
    calc (𝔼 x, |u x| ^ p.toReal) ^ p.toReal⁻¹
        ≤ (𝔼 _x : X, extLpNorm ⊤ u ^ p.toReal) ^ p.toReal⁻¹ :=
          Real.rpow_le_rpow (Cslib.expect_abs_rpow_nonneg _ _)
            (expect_le_expect fun x _ =>
              Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_extLpNorm_top u x) hpos.le)
            (inv_nonneg.2 hpos.le)
      _ = extLpNorm ⊤ u := by
          rw [Fintype.expect_const, Real.rpow_rpow_inv (extLpNorm_nonneg ⊤ u) hpos.ne']

/-- Monotonicity of `extLpNorm` in the exponent `p ∈ (0, ∞]`. -/
theorem extLpNorm_le_of_le {p₁ p₂ : ℝ≥0∞} (hp₁ : p₁ ≠ 0) (hle : p₁ ≤ p₂) (u : X → ℝ) :
    extLpNorm p₁ u ≤ extLpNorm p₂ u := by
  by_cases htop₂ : p₂ = ⊤
  · exact htop₂ ▸ extLpNorm_le_extLpNorm_top hp₁ u
  · have htop₁ : p₁ ≠ ⊤ := fun h => htop₂ (top_unique (h ▸ hle))
    rw [extLpNorm_of_ne_top htop₁, extLpNorm_of_ne_top htop₂]
    exact Cslib.lpNorm_le_lpNorm_of_exponent_le (ENNReal.toReal_pos hp₁ htop₁)
      (ENNReal.toReal_mono htop₂ hle) u

theorem extLpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) (u : X → ℝ) :
    extLpNorm p u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ extLpNorm_zero hp⟩
  by_cases htop : p = ⊤
  · exact funext fun x => abs_nonpos_iff.1 ((abs_apply_le_extLpNorm_top u x).trans_eq (htop ▸ h))
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    have hpow : (𝔼 x, |u x| ^ p.toReal) = 0 := by
      rw [← Cslib.lpNorm_rpow hpos.ne' u, ← extLpNorm_of_ne_top htop, h, Real.zero_rpow hpos.ne']
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hpow
    have hpt := (sum_eq_zero_iff_of_nonneg fun x _ =>
      Real.rpow_nonneg (abs_nonneg (u x)) p.toReal).1
      (hpow.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    exact funext fun x => abs_eq_zero.1
      ((Real.rpow_eq_zero (abs_nonneg (u x)) hpos.ne').1 (hpt x (mem_univ x)))

/-- **Minkowski's triangle inequality** for `extLpNorm p` (`1 ≤ p ≤ ∞`). -/
theorem extLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : X → ℝ) :
    extLpNorm p (u + v) ≤ extLpNorm p u + extLpNorm p v := by
  by_cases htop : p = ⊤
  · rw [htop, extLpNorm_top_le_iff]
    exact fun x => (abs_add_le _ _).trans
      (add_le_add (abs_apply_le_extLpNorm_top u x) (abs_apply_le_extLpNorm_top v x))
  · have hp1 : 1 ≤ p.toReal := by ennreal_to_real using hp
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    have hlp (w : X → ℝ) : extLpNorm p w =
        (∑ x, |w x| ^ p.toReal) ^ (1 / p.toReal) / (Fintype.card X : ℝ) ^ (1 / p.toReal) := by
      rw [extLpNorm_of_ne_top htop, Cslib.lpNorm, Fintype.expect_eq_sum_div_card, ← one_div,
        Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hN.le]
    rw [hlp (u + v), hlp u, hlp v, ← add_div]
    exact div_le_div_of_nonneg_right (Real.Lp_add_le Finset.univ u v hp1) (Real.rpow_nonneg hN.le _)

/-- Closed `L^p` balls are convex for `1 ≤ p ≤ ∞`. -/
theorem convex_extLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ {h : X → ℝ | extLpNorm p h ≤ r} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  intro u hu v hv a b ha hb hab
  have h := extLpNorm_add_le hp (a • u) (b • v)
  rw [extLpNorm_smul hp0, extLpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb] at h
  exact h.trans <| by
    have : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show extLpNorm p u ≤ r from hu) ha,
      mul_le_mul_of_nonneg_left (show extLpNorm p v ≤ r from hv) hb]

/-- `extLpNorm p` is `1`-Lipschitz on `X → ℝ` (under the sup norm) for `1 ≤ p ≤ ∞`. -/
theorem lipschitzWith_extLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    LipschitzWith 1 (extLpNorm p : (X → ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 := extLpNorm_add_le hp (u - v) v
  have h2 := extLpNorm_add_le hp (v - u) u
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel, ← neg_sub u v, extLpNorm_neg] at h2
  refine (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩).trans <|
    (extLpNorm_le_extLpNorm_top (zero_lt_one.trans_le hp).ne' (u - v)).trans ?_
  rw [extLpNorm_top_le_iff]
  exact fun x => by simpa only [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist u v x

/-- Closed `L^p` balls in `X → ℝ` are compact for `1 ≤ p ≤ ∞`. -/
theorem isCompact_extLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact {h : X → ℝ | extLpNorm p h ≤ r} := by
  refine (isCompact_closedBall (0 : X → ℝ) (max r 0 * Fintype.card X)).of_isClosed_subset
    (isClosed_le (lipschitzWith_extLpNorm hp).continuous continuous_const) fun h hh => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h1 : |h x| ≤ (Fintype.card X : ℝ) * extLpNorm 1 h := by
    rw [extLpNorm_one, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hN.ne']
    exact single_le_sum (fun y _ => abs_nonneg (h y)) (mem_univ x)
  rw [Real.norm_eq_abs, mul_comm (max r 0)]
  exact h1.trans <| mul_le_mul_of_nonneg_left
    ((extLpNorm_le_of_le one_ne_zero hp h).trans (hh.trans (le_max_left _ _))) hN.le

/-- **Hölder's inequality** for `expectInner` and `extLpNorm` across all Hölder conjugate
exponents `p, q ∈ [1, ∞]`. -/
theorem abs_expectInner_le_mul_extLpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (u v : X → ℝ) :
    |expectInner u v| ≤ extLpNorm p u * extLpNorm q v := by
  have habs : |expectInner u v| ≤ 𝔼 x, |u x| * |v x| := by
    simpa only [expectInner, abs_mul] using
      abs_expect_le (s := (Finset.univ : Finset X)) (f := fun x => u x * v x)
  refine habs.trans ?_
  by_cases hp1 : p = 1
  · have hqtop : q = ⊤ :=
      @ENNReal.HolderConjugate.unique 1 q (hp1 ▸ hpq) ⊤ ENNReal.HolderConjugate.one_top
    rw [hp1, hqtop, extLpNorm_one, expect_mul]
    exact expect_le_expect fun x _ =>
      mul_le_mul_of_nonneg_left (abs_apply_le_extLpNorm_top v x) (abs_nonneg _)
  · by_cases hptop : p = ⊤
    · have hq1 : q = 1 :=
        @ENNReal.HolderConjugate.unique ⊤ q (hptop ▸ hpq) 1 ENNReal.HolderConjugate.top_one
      rw [hptop, hq1, extLpNorm_one, mul_expect]
      exact expect_le_expect fun x _ =>
        mul_le_mul_of_nonneg_right (abs_apply_le_extLpNorm_top u x) (abs_nonneg _)
    · have hqtop : q ≠ ⊤ := fun hq => hp1 <|
        @ENNReal.HolderConjugate.unique ⊤ p (hq ▸ hpq.symm) 1 ENNReal.HolderConjugate.top_one
      rw [extLpNorm_of_ne_top hptop, extLpNorm_of_ne_top hqtop, Cslib.lpNorm, Cslib.lpNorm,
        ← one_div, ← one_div]
      exact Fintype.expect_mul_le_rpow_mul_rpow (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
        (ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop)

/-- **Dual norm attainment:** for every Hölder conjugate pair `p, q ∈ [1, ∞]` and every nonzero
`C : X → ℝ`, there exists `h : X → ℝ` with `extLpNorm p h = 1` and
`expectInner C h = extLpNorm q C`. -/
theorem exists_extLpNorm_eq_one_expectInner_eq {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {C : X → ℝ} (hC : C ≠ 0) :
    ∃ h : X → ℝ, extLpNorm p h = 1 ∧ expectInner C h = extLpNorm q C := by
  classical
  have hsgn_abs (a : ℝ) : |if 0 ≤ a then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hsgn_mul (a : ℝ) : a * (if 0 ≤ a then (1 : ℝ) else -1) = |a| := by
    split_ifs with h0
    · rw [mul_one, abs_of_nonneg h0]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
  by_cases hp1 : p = 1
  · have hqtop : q = ⊤ :=
      @ENNReal.HolderConjugate.unique 1 q (hp1 ▸ hpq) ⊤ ENNReal.HolderConjugate.one_top
    rw [hp1, hqtop]
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun x => |C x|)
    refine ⟨fun x => if x = x₀ then (if 0 ≤ C x₀ then 1 else -1) * Fintype.card X else 0, ?_, ?_⟩
    · rw [extLpNorm_one, Fintype.expect_eq_sum_div_card]
      simp [apply_ite abs, abs_of_pos hN]
    rw [extLpNorm_top, hx₀, expectInner, Fintype.expect_eq_sum_div_card]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_assoc,
      mul_div_cancel_right₀ _ hN.ne']
    exact (mul_ite _ _ _ _).symm.trans (hsgn_mul (C x₀))
  · by_cases hptop : p = ⊤
    · have hq1 : q = 1 :=
        @ENNReal.HolderConjugate.unique ⊤ q (hptop ▸ hpq) 1 ENNReal.HolderConjugate.top_one
      rw [hptop, hq1]
      refine ⟨fun x => if 0 ≤ C x then 1 else -1, by simp [extLpNorm_top, hsgn_abs], ?_⟩
      rw [extLpNorm_one, expectInner]
      exact expect_congr rfl fun x _ => hsgn_mul (C x)
    · have hqtop : q ≠ ⊤ := fun hq => hp1 <|
        @ENNReal.HolderConjugate.unique ⊤ p (hq ▸ hpq.symm) 1 ENNReal.HolderConjugate.top_one
      have hreal : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
      set M : ℝ := extLpNorm q C
      have hM_pos : 0 < M :=
        (extLpNorm_nonneg q C).lt_of_ne' (mt (extLpNorm_eq_zero_iff hq0 C).1 hC)
      have hM_rpow : (𝔼 x, |C x| ^ q.toReal) = M ^ q.toReal := by
        rw [← Cslib.lpNorm_rpow hreal.symm.pos.ne' C, ← extLpNorm_of_ne_top hqtop]
      refine ⟨fun x => (if 0 ≤ C x then 1 else -1) * (|C x| / M) ^ (q.toReal - 1), ?_, ?_⟩
      · rw [extLpNorm_of_ne_top hptop, Cslib.lpNorm]
        have hpt (x : X) :
            |(if 0 ≤ C x then (1 : ℝ) else -1) * (|C x| / M) ^ (q.toReal - 1)| ^ p.toReal =
              |C x| ^ q.toReal / M ^ q.toReal := by
          rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), hreal.symm.sub_one_mul_conj,
            Real.div_rpow (abs_nonneg _) hM_pos.le]
        simp_rw [hpt, ← expect_div, hM_rpow, div_self (Real.rpow_pos_of_pos hM_pos _).ne',
          Real.one_rpow]
      · rw [expectInner]
        have hpt (x : X) :
            C x * ((if 0 ≤ C x then 1 else -1) * (|C x| / M) ^ (q.toReal - 1)) =
              |C x| ^ q.toReal / M ^ (q.toReal - 1) := by
          rw [← mul_assoc, hsgn_mul, Real.div_rpow (abs_nonneg _) hM_pos.le, mul_div_assoc',
            ← Real.rpow_one_add' (abs_nonneg (C x)) (by linarith [hreal.symm.lt] :
              1 + (q.toReal - 1) ≠ 0), add_sub_cancel]
        simp_rw [hpt, ← expect_div, hM_rpow]
        rw [← Real.rpow_sub hM_pos, sub_sub_cancel, Real.rpow_one]

/-- The `k`-fold tensor product `h^{\otimes k}(t) = ∏ i, h (t i)`. -/
@[expose] def tensorPow (h : X → ℝ) (k : ℕ) : (Fin k → X) → ℝ :=
  fun t => ∏ i, h (t i)

/-- The `L^p` norm of a `k`-fold tensor product is the `k`-th power of the `L^p` norm, for every
`p ∈ (0, ∞]`. -/
theorem extLpNorm_tensorPow {p : ℝ≥0∞} (hp : p ≠ 0) (h : X → ℝ) :
    ∀ k : ℕ, extLpNorm p (tensorPow h k) = extLpNorm p h ^ k
  | 0 => by
    rw [show tensorPow h 0 = fun _ => 1 from funext fun _ => by simp [tensorPow],
      extLpNorm_const hp, abs_one, pow_zero]
  | k + 1 => by
    by_cases htop : p = ⊤
    · rw [htop]
      refine le_antisymm (extLpNorm_top_le_iff.2 fun t => ?_) ?_
      · rw [tensorPow, abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
          abs_apply_le_extLpNorm_top h (t i)).trans_eq (by simp)
      · obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (fun x => |h x|)
        rw [extLpNorm_top, hx₀]
        simpa only [tensorPow, prod_const, card_univ, Fintype.card_fin, abs_pow] using
          abs_apply_le_extLpNorm_top (tensorPow h (k + 1)) (fun _ => x₀)
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp htop
      rw [extLpNorm_of_ne_top htop, extLpNorm_of_ne_top htop]
      have heq : tensorPow h (k + 1) =
          (fun p : X × (Fin k → X) => h p.1 * tensorPow h k p.2) ∘
            (Fin.consEquiv fun _ : Fin (k + 1) => X).symm :=
        funext fun t => by
          simp only [Function.comp_apply, tensorPow, Fin.prod_univ_succ]
          rfl
      rw [heq, Cslib.lpNorm_equiv, Cslib.lpNorm_prod]
      simp_rw [Cslib.lpNorm_const_mul hpos.ne', mul_comm |h _|]
      rw [Cslib.lpNorm_const_mul hpos.ne', abs_of_nonneg (Cslib.lpNorm_nonneg _ _),
        show Cslib.lpNorm p.toReal (fun a => |h a|) = Cslib.lpNorm p.toReal h by
          simp only [Cslib.lpNorm, abs_abs],
        ← extLpNorm_of_ne_top htop, extLpNorm_tensorPow hp h k, extLpNorm_of_ne_top htop, pow_succ]

end ExpectInnerAndLp

/-! ### Section 2: `Sum ∘ F` linear sums and `(δ, ε)`-`ℓ_p`-witnesses ([ChenLyu2021]) -/

section WitnessDefs

variable {X : Type*} [Fintype X] [Nonempty X]

/-- A `T`-term weighted linear combination `∑ i : Fin T, weight i * term i` (`Sum ∘ F`). -/
structure LinearSum (X : Type*) (T : ℕ) where
  /-- The real weights of the linear combination. -/
  weight : Fin T → ℝ
  /-- The summand functions from the base class. -/
  term : Fin T → (X → ℝ)

/-- Pointwise evaluation of a `LinearSum`. -/
@[expose] def LinearSum.eval {T : ℕ} (C : LinearSum X T) (x : X) : ℝ :=
  ∑ i : Fin T, C.weight i * C.term i x

/-- The `ℓ₁` weight `∑ i, |weight i|` of a `LinearSum`. -/
@[expose] def LinearSum.weightL1 {T : ℕ} (C : LinearSum X T) : ℝ :=
  ∑ i : Fin T, |C.weight i|

/-- All summands of `C` belong to the function family `F`. -/
@[expose] def LinearSum.AllMem {T : ℕ} (C : LinearSum X T) (F : Set (X → ℝ)) : Prop :=
  ∀ i : Fin T, C.term i ∈ F

/-- A **`(δ, ε)`-`ℓ_p`-witness** for `f : X → ℝ` against a class `F` [ChenLyu2021]: a function
`h : X → ℝ` satisfying `‖h‖_p ≤ 1 - δ` that is `ε`-indistinguishable from `f` by every test
function `g ∈ F`, i.e. `|⟨f - h, g⟩| ≤ ε`. -/
@[expose] def IsLpWitness (p : ℝ≥0∞) (f : X → ℝ) (F : Set (X → ℝ)) (δ ε : ℝ)
    (h : X → ℝ) : Prop :=
  extLpNorm p h ≤ 1 - δ ∧ ∀ g ∈ F, |expectInner (f - h) g| ≤ ε

/-- **Weak duality (soundness of `IsLpWitness`):** if `h` is a `(δ, ε)`-`ℓ_p`-witness for `f`
against `F` and `p, q` are Hölder conjugates, then every `Sum ∘ F` linear combination `C` with
`‖C‖_q ≤ 1` satisfies `⟨f, C⟩ - ε * weightL1(C) ≤ 1 - δ`. -/
theorem expectInner_sub_le_of_isLpWitness {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {f : X → ℝ} {F : Set (X → ℝ)} {δ ε : ℝ} {h : X → ℝ}
    (hh : IsLpWitness p f F δ ε h) {T : ℕ} (C : LinearSum X T)
    (hmem : C.AllMem F) (hnorm : extLpNorm q C.eval ≤ 1) :
    expectInner f C.eval - ε * C.weightL1 ≤ 1 - δ := by
  have h1 : expectInner h C.eval ≤ 1 - δ :=
    (le_abs_self _).trans <| (abs_expectInner_le_mul_extLpNorm hpq h C.eval).trans <|
      (mul_le_mul_of_nonneg_left hnorm (extLpNorm_nonneg p h)).trans <| (mul_one _).le.trans hh.1
  have h2 : expectInner (f - h) C.eval ≤ ε * C.weightL1 := by
    rw [show C.eval = fun x => ∑ i : Fin T, C.weight i * C.term i x from rfl,
      expectInner_sum_right, LinearSum.weightL1, mul_sum]
    refine sum_le_sum fun i _ => ?_
    change expectInner (f - h) (C.weight i • C.term i) ≤ _
    rw [expectInner_smul_right, mul_comm ε]
    exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
      mul_le_mul_of_nonneg_left (hh.2 _ (hmem i)) (abs_nonneg _)
  have hsplit : expectInner f C.eval = expectInner h C.eval + expectInner (f - h) C.eval := by
    rw [expectInner_sub_left]
    ring
  linarith

end WitnessDefs

/-! ### Section 3: Strong Convex Duality, Sparsification, and Inapproximability-to-Witness -/

section StrongDualityAndWitnessLemma

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Exact convex duality for `(δ, ε)`-`ℓ_p`-witnesses:** for any finite negation-closed family
`F`, Hölder conjugates `p, q ∈ [1, ∞]`, `δ ≤ 1`, and `ε > 0`, either `f` has a
`(δ, ε)`-`ℓ_p`-witness against `F`, or there exist nonnegative weights `w : F → ℝ` such that
`C(x) = ∑ g : F, w g * g(x)` satisfies `‖C‖_q = 1` and `1 - δ + ε * ∑ g, w g < ⟨f, C⟩`. -/
theorem exists_isLpWitness_or_exists_nonneg_linearSum
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (f : X → ℝ) (F : Finset (X → ℝ))
    (hneg : ∀ g ∈ F, -g ∈ F) {δ ε : ℝ} (hδ : δ ≤ 1) (hε : 0 < ε) :
    (∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h) ∨
      ∃ w : F → ℝ, (∀ g, 0 ≤ w g) ∧
        extLpNorm q (fun x => ∑ g : F, w g * g.val x) = 1 ∧
        1 - δ + ε * (∑ g : F, w g) < expectInner f (fun x => ∑ g : F, w g * g.val x) := by
  classical
  refine or_iff_not_imp_left.2 fun hwit => ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hpq.one_le).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  let K₂ : Set (X → ℝ) := {h | ∀ g ∈ F, expectInner (f - h) g ≤ ε}
  obtain ⟨L, a, b, hLa, hab, hbL⟩ := geometric_hahn_banach_compact_closed (t := K₂)
    (convex_extLpNorm_le hpq.one_le (1 - δ)) (isCompact_extLpNorm_le hpq.one_le (1 - δ))
    (fun h₁ hh₁ h₂ hh₂ a b ha hb hab g hg => by
      rw [show f - (a • h₁ + b • h₂) = a • (f - h₁) + b • (f - h₂) by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
        expectInner_add_left, expectInner_smul_left, expectInner_smul_left]
      nlinarith [hh₁ g hg, hh₂ g hg])
    (by
      rw [show K₂ = ⋂ g ∈ F, {h | expectInner (f - h) g ≤ ε} from Set.ext fun _ => by simp [K₂]]
      refine isClosed_biInter fun g _ => isClosed_le ?_ continuous_const
      simp only [expectInner, Fintype.expect_eq_sum_div_card]
      fun_prop)
    (Set.disjoint_left.2 fun h hh₁ hh₂ => hwit ⟨h, hh₁, fun g hg =>
      abs_le.2 ⟨by linarith [expectInner_neg_right (f - h) g ▸ hh₂ (-g) (hneg g hg)], hh₂ g hg⟩⟩)
  let C : X → ℝ := fun x => (Fintype.card X : ℝ) * L (Pi.single x 1)
  have hL_eq (v : X → ℝ) : L v = expectInner C v := by
    have hv : v = ∑ x, v x • Pi.single x (1 : ℝ) := funext fun _ => by simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp_rw [map_smul, smul_eq_mul, expectInner, Fintype.expect_eq_sum_div_card, C, mul_assoc,
      ← mul_sum, mul_div_cancel_left₀ _ hN.ne', mul_comm (v _)]
  have hC_ne : C ≠ 0 := fun hC0 =>
    ((by simpa only [map_zero] using hLa 0 (by simp [extLpNorm_zero hp0, hδ]) : 0 < a).trans
      (hab.trans (hbL f fun _ _ => by simp [expectInner_zero_left, hε.le]))).ne'
      (by simp [hL_eq, hC0, expectInner_zero_left])
  have hdual_lt : (1 - δ) * extLpNorm q C < b := by
    obtain ⟨h₀, hh₀_norm, hh₀_inner⟩ := exists_extLpNorm_eq_one_expectInner_eq hpq hC_ne
    simpa only [hL_eq, expectInner_smul_right, hh₀_inner] using (hLa ((1 - δ) • h₀)
      (by simp [extLpNorm_smul hp0, abs_of_nonneg (sub_nonneg.2 hδ), hh₀_norm])).trans hab
  have hCq : 0 < extLpNorm q C :=
    (extLpNorm_nonneg q C).lt_of_ne' (mt (extLpNorm_eq_zero_iff hq0 C).1 hC_ne)
  have hdot (v u : X → ℝ) : (fun x => v x / Fintype.card X) ⬝ᵥ u = expectInner v u := by
    simp only [dotProduct, expectInner, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, sum_div]
  obtain ⟨α, hα_nonneg, hαA, hαb⟩ := Matrix.exists_dual_le_of_forall_le
    (Matrix.of fun (g : F) (x : X) => g.val x / Fintype.card X) (fun _ => ε)
    (fun x => C x / Fintype.card X) (expectInner C f - b)
    ⟨0, fun g => by simpa only [Matrix.mulVec_zero, Pi.zero_apply] using hε.le⟩
    fun u hu => by
      have hlt := hbL (f - u) fun g hg => by
        simpa only [sub_sub_cancel, expectInner_comm g u, Matrix.mulVec, Matrix.of_apply, hdot]
          using hu ⟨g, hg⟩
      linarith [hL_eq (f - u), expectInner_sub_right C f u, hdot C u]
  let w : F → ℝ := fun g => α g / extLpNorm q C
  have hCw : (fun x => ∑ g : F, w g * g.val x) = (extLpNorm q C)⁻¹ • C := funext fun x => by
    simp only [w, Pi.smul_apply, smul_eq_mul, ((div_left_inj₀ hN.ne').1 <| by
      simpa only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_div_assoc', ← sum_div]
        using congrFun hαA x).symm, div_eq_inv_mul, mul_assoc, ← mul_sum]
  refine ⟨w, fun g => div_nonneg (hα_nonneg g) hCq.le,
    by rw [hCw, extLpNorm_smul hq0, abs_of_pos (inv_pos.2 hCq), inv_mul_cancel₀ hCq.ne'], ?_⟩
  rw [hCw, expectInner_smul_right, expectInner_comm, ← div_eq_inv_mul,
    show ∑ g : F, w g = (∑ g : F, α g) / extLpNorm q C by simp only [w, ← sum_div]]
  simpa only [add_div, mul_div_cancel_right₀ _ hCq.ne', mul_div_assoc] using
    div_lt_div_of_pos_right (by
      linarith [(show α ⬝ᵥ (fun _ => ε) = ε * ∑ g, α g by rw [dotProduct, ← sum_mul, mul_comm])] :
      (1 - δ) * extLpNorm q C + ε * ∑ g : F, α g < expectInner C f) hCq

omit [Nonempty X] in
/-- **Finite-domain Hoeffding / Maurey sparsification:** given a probability distribution `μ` on
`ι` and `[-1, 1]`-bounded functions `g : ι → X → ℝ`, if `2 * |X| * exp (-T * η² / 2) < 1`, then
there exist `T` samples whose uniform average approximates `∑ i, μ i * g i` within `η`
everywhere on `X`. -/
private theorem exists_hoeffding_sample {ι : Type*} [Fintype ι]
    (g : ι → X → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    {T : ℕ} (hT : 0 < T) {η : ℝ} (hη : 0 < η)
    (hprob : 2 * (Fintype.card X : ℝ) * Real.exp (-(T : ℝ) * η ^ 2 / 2) < 1) :
    ∃ idx : Fin T → ι, ∀ x : X,
      |(∑ t : Fin T, g (idx t) x) / T - ∑ i, μ i * g i x| ≤ η := by
  classical
  let q : PMF ι := ⟨fun i => ENNReal.ofReal (μ i), by
    simpa [← ENNReal.ofReal_sum_of_nonneg fun i _ => hμ0 i, hμ1] using
      hasSum_fintype fun i : ι => ENNReal.ofReal (μ i)⟩
  let P : PMF (Fin T → ι) := Cslib.Probability.PMF.pi fun _ : Fin T => q
  let bad (x : X) : Set (Fin T → ι) :=
    {idx | η < |(∑ t : Fin T, g (idx t) x) / T - ∑ i, μ i * g i x|}
  have hbad (x : X) :
      P.toOuterMeasure (bad x) ≤ ENNReal.ofReal (2 * Real.exp (-(T : ℝ) * η ^ 2 / 2)) :=
    (P.toOuterMeasure.mono (s₁ := bad x) (s₂ := {idx | η ≤ |(∑ t : Fin T, g (idx t) x) / T -
        ∑ i, (q i).toReal * g i x|}) fun _ hidx => by
      simpa only [Set.mem_ofPred_eq,
          show ∀ i, (q i).toReal = μ i from fun i => ENNReal.toReal_ofReal (hμ0 i)]
        using (show η < _ from hidx).le).trans <|
      (Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := T) hT q
        (fun i => g i x) (fun i => hg i x) hη.le).trans_eq (by
        congr 3
        ring)
  have hunion : P.toOuterMeasure (⋃ x : X, bad x) < 1 := by
    have hle : P.toOuterMeasure (⋃ x : X, bad x) ≤
        ∑ _x : X, ENNReal.ofReal (2 * Real.exp (-(T : ℝ) * η ^ 2 / 2)) :=
      (MeasureTheory.measure_iUnion_le bad).trans <|
        (tsum_fintype _).le.trans (Finset.sum_le_sum fun x _ => hbad x)
    ennreal_to_real at hle ⊢
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    linarith
  obtain ⟨idx, hidx⟩ : (⋃ x : X, bad x)ᶜ.Nonempty := Set.nonempty_compl.2 fun h =>
    (h ▸ (by simpa only [PMF.toOuterMeasure_apply, Set.indicator_univ] using P.tsum_coe :
      P.toOuterMeasure Set.univ = 1) ▸ hunion).false
  exact ⟨idx, fun x => not_lt.1 fun hlt => hidx (Set.mem_iUnion.2 ⟨x, hlt⟩)⟩

omit [Nonempty X] in
/-- Carathéodory reduction for nonnegative linear combinations in `X → ℝ`: any nonnegative
linear combination of `F` with total weight `W > 0` equals a combination of at most
`Fintype.card X + 1` elements of `F` with `ℓ₁`-weight at most `W`. -/
private theorem exists_caratheodory_linearSum (F : Finset (X → ℝ)) (w : F → ℝ)
    (hw0 : ∀ g, 0 ≤ w g) {W : ℝ} (hW : W = ∑ g : F, w g) (hWpos : 0 < W) :
    ∃ T : ℕ, T ≤ Fintype.card X + 1 ∧
      ∃ C : LinearSum X T, C.AllMem (F : Set (X → ℝ)) ∧ C.weightL1 ≤ W ∧
        C.eval = fun x => ∑ g : F, w g * g.val x := by
  classical
  let avg : X → ℝ := fun x => ∑ g : F, (w g / W) * g.val x
  have hmem_hull : avg ∈ convexHull ℝ (F : Set (X → ℝ)) := by
    rw [Finset.mem_convexHull']
    refine ⟨fun g => if hg : g ∈ F then w ⟨g, hg⟩ / W else 0,
      fun g hg => by simp [hg, div_nonneg (hw0 _) hWpos.le], ?_, funext fun x => ?_⟩
    · rw [← Finset.sum_attach F]
      simp only [Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta, ← sum_div, ← Finset.univ_eq_attach,
        ← hW, div_self hWpos.ne']
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, avg]
      rw [← Finset.sum_attach F]
      simp only [Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta, Finset.univ_eq_attach]
  rw [convexHull_eq_union] at hmem_hull
  obtain ⟨t, ht_sub, ht_indep, havg_t⟩ :
      ∃ t : Finset (X → ℝ), (t : Set (X → ℝ)) ⊆ (F : Set (X → ℝ)) ∧
        AffineIndependent ℝ ((↑) : t → X → ℝ) ∧ avg ∈ convexHull ℝ (t : Set (X → ℝ)) := by
    simpa only [Set.mem_iUnion, exists_prop] using hmem_hull
  obtain ⟨μ, hμ0, hμ1, hμ_eq⟩ := Finset.mem_convexHull'.1 havg_t
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, by
    simpa only [Fintype.card_coe, Module.finrank_pi] using
      (AffineIndependent.card_le_finrank_succ ht_indep).trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    ⟨fun i => W * μ (e i).val, fun i => (e i).val⟩,
    fun i => ht_sub (e i).property, ?_, funext fun x => ?_⟩
  · rw [LinearSum.weightL1,
      sum_congr rfl fun i _ => abs_of_nonneg (mul_nonneg hWpos.le (hμ0 _ (e i).property)),
      ← mul_sum, Equiv.sum_comp e (fun g : t => μ g.val), Finset.sum_coe_sort t μ, hμ1, mul_one]
  · simp only [LinearSum.eval, mul_assoc, ← mul_sum]
    rw [Equiv.sum_comp e (fun g : t => μ g.val * g.val x),
      Finset.sum_coe_sort t (fun g => μ g * g x),
      show ∑ g ∈ t, μ g * g x = avg x by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hμ_eq x,
      mul_sum]
    exact sum_congr rfl fun g _ => by field_simp [hWpos.ne']

private theorem abs_expectInner_le_of_abs_le_one {f w : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hw : ∀ x, |w x| ≤ M) :
    |expectInner f w| ≤ M :=
  (abs_expectInner_le_mul_extLpNorm ENNReal.HolderConjugate.one_top f w).trans <|
    (mul_le_mul_of_nonneg_right (extLpNorm_le_extLpNorm_top one_ne_zero f)
      (extLpNorm_nonneg ⊤ w)).trans <|
      (mul_le_mul (extLpNorm_top_le_iff.2 hf) (extLpNorm_top_le_iff.2 hw)
        (extLpNorm_nonneg ⊤ w) zero_le_one).trans_eq (one_mul M)

private theorem isLpWitness_zero_of_one_le_eps {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (F : Finset (X → ℝ)) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ ≤ 1) (hε1 : 1 ≤ ε) :
    IsLpWitness p f (F : Set (X → ℝ)) δ ε 0 :=
  ⟨by linarith [extLpNorm_zero (X := X) hp0],
    fun g hg => by
      simpa only [sub_zero] using (abs_expectInner_le_of_abs_le_one hf (hFbdd g hg)).trans hε1⟩

private theorem exists_sparse_linearSum_of_hoeffding {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (X → ℝ)) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε) {B : ℕ} (hBpos : 0 < B)
    (hBprob : 2 * (Fintype.card X : ℝ) * Real.exp (-(B : ℝ) * ε ^ 2 / 8) < 1)
    (w : F → ℝ) (hw0 : ∀ g, 0 ≤ w g)
    (hWpos : 0 < ∑ g : F, w g)
    (hCnorm : extLpNorm q (fun x => ∑ g : F, w g * g.val x) = 1)
    (hCcorr : 1 - δ + ε * (∑ g : F, w g) < expectInner f (fun x => ∑ g : F, w g * g.val x)) :
    ∃ Cs : LinearSum X B, Cs.AllMem (F : Set (X → ℝ)) ∧ Cs.weightL1 ≤ ∑ g : F, w g ∧
      extLpNorm q Cs.eval ≤ 1 ∧ 1 - δ < expectInner f Cs.eval := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set C : X → ℝ := fun x => ∑ g : F, w g * g.val x
  set W : ℝ := ∑ g : F, w g
  obtain ⟨idx, hidx⟩ := exists_hoeffding_sample (fun g : F => g.val)
    (fun g x => hFbdd g.val g.property x) (fun g => w g / W)
    (fun g => div_nonneg (hw0 g) hWpos.le) (by rw [← sum_div, div_self hWpos.ne'])
    hBpos (half_pos hε) (by
      convert hBprob using 3
      ring)
  let S : X → ℝ := fun x => (W / B) * ∑ t : Fin B, (idx t).val x
  have hdiff (x : X) : |S x - C x| ≤ ε * W / 2 := by
    have hSC : S x - C x =
        W * ((∑ t : Fin B, (idx t).val x) / B - ∑ g : F, (w g / W) * g.val x) := by
      rw [mul_sub, mul_sum, show W * ((∑ t : Fin B, (idx t).val x) / B) = S x from by
        dsimp only [S]
        ring]
      simp only [C, ← mul_assoc, mul_div_cancel₀ _ hWpos.ne']
    rw [hSC, abs_mul, abs_of_pos hWpos]
    nlinarith [hidx x]
  have hdenom_pos : 0 < 1 + ε * W / 2 := by positivity
  let Cs : LinearSum X B := ⟨fun _ => W / (B * (1 + ε * W / 2)), fun t => (idx t).val⟩
  have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.2 hBpos).ne'
  have hCs_eval : Cs.eval = (1 + ε * W / 2)⁻¹ • S := funext fun x => by
    simp only [LinearSum.eval, Cs, Pi.smul_apply, smul_eq_mul, S, ← mul_sum]
    field_simp [hdenom_pos.ne', hBne]
  refine ⟨Cs, fun t => (idx t).property, ?_, ?_, ?_⟩
  · rw [LinearSum.weightL1, sum_congr rfl fun _ _ => abs_of_nonneg (by positivity), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_div_mul_left _ _ hBne]
    exact div_le_self hWpos.le (by linarith [show 0 < ε * W / 2 by positivity])
  · rw [hCs_eval, extLpNorm_smul hq0, abs_of_pos (inv_pos.2 hdenom_pos), ← div_eq_inv_mul,
      div_le_one hdenom_pos]
    linarith [add_sub_cancel C S ▸ extLpNorm_add_le hq1 C (S - C),
      (extLpNorm_le_extLpNorm_top hq0 (S - C)).trans (extLpNorm_top_le_iff.2 hdiff)]
  · rw [hCs_eval, expectInner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hdenom_pos]
    have hge := (abs_le.1 (abs_expectInner_le_of_abs_le_one (w := S - C) hf hdiff)).1
    rw [expectInner_sub_right] at hge
    nlinarith [show 0 < ε * W / 2 by positivity]

/-- **Generalized `ℓ_p`-Norm Hardcore Lemma (domain-parametric form):** for any finite nonempty
domain `X`, finite negation-closed family `F` of `[-1, 1]`-bounded functions, Hölder conjugates
`p, q ∈ [1, ∞]`, `[-1, 1]`-bounded `f`, `δ < 1`, `ε > 0`, and any sparsity budget `B` satisfying
either `Fintype.card X + 1 ≤ B` or (`1 ≤ B` and `2 * |X| * exp (-B * ε² / 8) < 1`), if every
`Sum ∘ F` linear combination `C` with at most `B` terms, `C.weightL1 ≤ δ / ε`, and `‖C‖_q ≤ 1`
has `⟨f, C⟩ < 1 - δ`, then `f` admits a `(δ, ε)`-`ℓ_p`-witness against `F`. -/
theorem exists_isLpWitness_of_forall_sumComplexity_lt_general
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (X → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ < 1) (hε : 0 < ε) {B : ℕ}
    (hB : Fintype.card X + 1 ≤ B ∨
      (0 < B ∧ 2 * (Fintype.card X : ℝ) * Real.exp (-(B : ℝ) * ε ^ 2 / 8) < 1))
    (hno : ∀ (T : ℕ), T ≤ B → ∀ (C : LinearSum X T),
      C.AllMem (F : Set (X → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm q C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : X → ℝ, IsLpWitness p f (F : Set (X → ℝ)) δ ε h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hpq.one_le).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  by_cases hδ0 : δ ≤ 0
  · exact ⟨f,
      (extLpNorm_le_extLpNorm_top hp0 f).trans ((extLpNorm_top_le_iff.2 hf).trans (by linarith)),
      fun _ _ => by simpa only [sub_self, expectInner_zero_left, abs_zero] using hε.le⟩
  push Not at hδ0
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, isLpWitness_zero_of_one_le_eps hp0 f hf F hFbdd hδ1.le hε1⟩
  rcases exists_isLpWitness_or_exists_nonneg_linearSum hpq f F hneg hδ1.le hε with
    hwit | ⟨w, hw0, hCnorm, hCcorr⟩
  · exact hwit
  exfalso
  have hWpos : 0 < ∑ g : F, w g := (sum_nonneg fun g _ => hw0 g).lt_of_ne' fun hWeq => by
    have hall0 : ∀ g : F, w g = 0 := fun g =>
      (sum_eq_zero_iff_of_nonneg fun g' _ => hw0 g').1 hWeq g (mem_univ g)
    have hC0 : (fun x => ∑ g : F, w g * g.val x) = 0 := funext fun _ => by simp [hall0]
    rw [hC0, extLpNorm_zero hq0] at hCnorm
    norm_num at hCnorm
  have hW_le : ∑ g : F, w g ≤ δ / ε := by
    have hcorr1 : expectInner f (fun x => ∑ g : F, w g * g.val x) ≤ 1 :=
      (le_abs_self _).trans <| (abs_expectInner_le_mul_extLpNorm hpq f _).trans <| by
        rw [hCnorm, mul_one]
        exact (extLpNorm_le_extLpNorm_top hp0 f).trans (extLpNorm_top_le_iff.2 hf)
    exact (le_div_iff₀ hε).2 (by nlinarith)
  rcases hB with hCar | ⟨hBpos, hBprob⟩
  · obtain ⟨T, hTB, Cs, hmem, hwt, heval⟩ := exists_caratheodory_linearSum F w hw0 rfl hWpos
    have hlt := hno T (hTB.trans hCar) Cs hmem (hwt.trans hW_le) (heval.symm ▸ hCnorm.le)
    rw [heval] at hlt
    nlinarith
  · obtain ⟨Cs, hmem, hwt, hnorm, hcorr⟩ := exists_sparse_linearSum_of_hoeffding hpq.symm.one_le
      f hf F hFbdd hδ0 hε hBpos hBprob w hw0 hWpos hCnorm hCcorr
    linarith [hno B le_rfl Cs hmem (hwt.trans hW_le) hnorm]

/-- **Inapproximability-to-Witness Lemma** [ChenLyu2021]: let `n ≥ 1`, let `F` be a finite
negation-closed collection of `[-1, 1]`-bounded functions on `BitString n`, and let `p, q ∈ [1, ∞]`
be Hölder conjugates. For every `[-1, 1]`-bounded function `f : BitString n → ℝ`, `δ < 1`, and
`ε > 0`, if `⟨f, C⟩ < 1 - δ` for every `Sum ∘ F` linear combination `C` with at most
`⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms, `C.weightL1 ≤ δ / ε`, and `‖C‖_q ≤ 1`, then there exists a
`(δ, ε)`-`ℓ_p`-witness `h` for `f` against `F`. -/
theorem exists_isLpWitness_of_forall_sumComplexity_lt {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : BitString n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ < 1) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm q C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ, IsLpWitness p f (F : Set (BitString n → ℝ)) δ ε h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hpq.one_le).ne'
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, isLpWitness_zero_of_one_le_eps hp0 f hf F hFbdd hδ1.le hε1⟩
  push Not at hε1
  refine exists_isLpWitness_of_forall_sumComplexity_lt_general hpq f hf F hneg hFbdd hδ1 hε ?_ hno
  set B : ℕ := ⌊10 * (n : ℝ) / ε ^ 2⌋₊
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  by_cases hn1 : n = 1
  · left
    subst hn1
    rw [BitString.card]
    refine Nat.le_floor ((le_div_iff₀ hε2_pos).2 ?_)
    push_cast
    nlinarith
  · right
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    refine ⟨Nat.floor_pos.2 ((one_le_div hε2_pos).2 (by nlinarith)), ?_⟩
    rw [BitString.card, ← Real.log_lt_log_iff (by positivity) zero_lt_one, Real.log_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul two_ne_zero (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hBmul : 10 * (n : ℝ) < (B : ℝ) * ε ^ 2 + ε ^ 2 := by
      have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (10 * (n : ℝ) / ε ^ 2)) hε2_pos
      rwa [add_mul, div_mul_cancel₀ _ hε2_pos.ne', one_mul] at this
    nlinarith [Real.log_two_lt_d9, Real.log_pos one_lt_two]

/-- Boolean-function form of the inapproximability-to-witness lemma [ChenLyu2021] using the
`±1` encoding `Cslib.BitString.signVal`. -/
theorem exists_isLpWitness_signVal_of_forall_sumComplexity_lt {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : BooleanFunction n)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ < 1) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm q C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ,
      IsLpWitness p (fun x => BitString.signVal (f x)) (F : Set (BitString n → ℝ)) δ ε h :=
  exists_isLpWitness_of_forall_sumComplexity_lt hn hpq _
    (fun x => by cases f x <;> simp [BitString.signVal]) F hneg hFbdd hδ1 hε hno

end StrongDualityAndWitnessLemma

/-! ### Section 4: `ℓ_1`-Witness XOR Lemma (`p = 1`) and Specializations (`p = ∞`, `4/3`) -/

section XORLemmaAndSpecializations

private theorem expectInner_tensorPow_succ_split {X : Type*} [Fintype X]
    (f h : X → ℝ) (k : ℕ) (G : (Fin (k + 1) → X) → ℝ) :
    expectInner (tensorPow f (k + 1)) G =
      (𝔼 t : Fin k → X, tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))) +
      𝔼 y : X, h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t)) := by
  rw [expectInner,
    Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (k + 1) => X).symm
      (fun u => tensorPow f (k + 1) u * G u)
      (fun p => f p.1 * tensorPow f k p.2 * G (Fin.cons p.1 p.2))
      (fun u => by
        simp only [tensorPow, Fin.prod_univ_succ, Fin.consEquiv_symm_apply]
        change (f (u 0) * ∏ i : Fin k, f (u i.succ)) * G u =
          (f (u 0) * ∏ i : Fin k, f (Fin.tail u i)) * G (Fin.cons (u 0) (Fin.tail u))
        rw [Fin.cons_self_tail]
        rfl),
    Fintype.expect_prod_type]
  simp_rw [mul_expect]
  rw [expect_comm (s := univ) (t := univ)
    (f := fun (t : Fin k → X) (y : X) => tensorPow f k t * ((f y - h y) * G (Fin.cons y t))),
    ← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  rw [← expect_add_distrib]
  exact expect_congr rfl fun t _ => by ring

private theorem abs_expect_tensorPow_sub_le {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ}
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) {k : ℕ} (G : (Fin (k + 1) → X) → ℝ)
    (hF : ∀ (i : Fin (k + 1)) (t : Fin (k + 1) → X), (fun y => G (Function.update t i y)) ∈ F) :
    |𝔼 t : Fin k → X, tensorPow f k t * (𝔼 y : X, (f y - h y) * G (Fin.cons y t))| ≤ ε := by
  obtain ⟨z⟩ := ‹Nonempty X›
  refine (abs_expect_le _ _).trans <|
    (expect_le_expect fun t _ => ?_).trans_eq (Fintype.expect_const ε)
  have htf : |tensorPow f k t| ≤ 1 := by
    rw [tensorPow, abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hf (t i)).trans_eq
      prod_const_one
  have hind : |𝔼 y : X, (f y - h y) * G (Fin.cons y t)| ≤ ε :=
    hh.2 _ (by simpa only [Fin.update_cons_zero] using hF 0 (Fin.cons z t))
  rw [abs_mul]
  exact (mul_le_mul htf hind (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)

/-- **`ℓ_1`-witness tensor XOR bound** [ChenLyu2021]: if `h` is a `(δ, ε)`-`ℓ_1`-witness for a
`[-1, 1]`-bounded function `f` against `F`, then every `[-1, 1]`-bounded function `G` on `k`-tuples
whose single-coordinate restrictions lie in `F` has correlation at most
`ε * ∑_{j < k} (1 - δ)^j + (1 - δ)^k` with `f^{\otimes k}`. -/
theorem abs_expectInner_tensorPow_le_sum_of_isL1Witness {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ}
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) :
    ∀ (k : ℕ) (G : (Fin k → X) → ℝ),
      (∀ t, |G t| ≤ 1) →
      (∀ (i : Fin k) (t : Fin k → X), (fun y => G (Function.update t i y)) ∈ F) →
      |expectInner (tensorPow f k) G| ≤
        ε * (∑ j ∈ Finset.range k, (1 - δ) ^ j) + (1 - δ) ^ k
  | 0, G, hG, _ => by
    simpa [expectInner, tensorPow, Subsingleton.elim _ Fin.elim0] using hG Fin.elim0
  | k + 1, G, hG, hF => by
    obtain ⟨z⟩ := ‹Nonempty X›
    let B : ℝ := ε * (∑ j ∈ Finset.range k, (1 - δ) ^ j) + (1 - δ) ^ k
    have hB_nonneg : 0 ≤ B := by
      have : 0 ≤ ε := (abs_nonneg _).trans (hh.2 _ (hF 0 (fun _ => z)))
      have : 0 ≤ 1 - δ := (extLpNorm_nonneg 1 h).trans hh.1
      positivity
    have hterm2 : |𝔼 y : X, h y * (𝔼 t : Fin k → X, tensorPow f k t * G (Fin.cons y t))| ≤
        (1 - δ) * B :=
      (abs_expect_le _ _).trans <|
        (expect_le_expect (g := fun y => |h y| * B) fun y _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_expectInner_tensorPow_le_sum_of_isL1Witness hf hh k (fun t => G (Fin.cons y t))
              (fun t => hG (Fin.cons y t))
              (fun i t => by simpa only [Fin.cons_update] using hF i.succ (Fin.cons y t)))
            (abs_nonneg _)).trans <| by
          rw [← expect_mul, ← extLpNorm_one]
          exact mul_le_mul_of_nonneg_right hh.1 hB_nonneg
    have hsum_eq :
        ε + (1 - δ) * B = ε * (∑ j ∈ Finset.range (k + 1), (1 - δ) ^ j) + (1 - δ) ^ (k + 1) := by
      dsimp only [B]
      rw [Finset.sum_range_succ', pow_zero, pow_succ', mul_add, ← mul_assoc, mul_comm (1 - δ) ε,
        mul_assoc, mul_sum]
      simp_rw [← pow_succ']
      ring
    rw [expectInner_tensorPow_succ_split f h k G, ← hsum_eq]
    exact (abs_add_le _ _).trans (add_le_add (abs_expect_tensorPow_sub_le hf hh G hF) hterm2)

/-- Closed-form geometric-series version of `abs_expectInner_tensorPow_le_sum_of_isL1Witness`:
`|⟨f^{\otimes k}, G⟩| ≤ ε * (1 - (1 - δ)^k) / δ + (1 - δ)^k`. -/
theorem abs_expectInner_tensorPow_le_of_isL1Witness {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) {F : Set (X → ℝ)} {δ ε : ℝ} (hδ0 : 0 < δ)
    {h : X → ℝ} (hh : IsLpWitness 1 f F δ ε h) (k : ℕ) (G : (Fin k → X) → ℝ)
    (hG : ∀ t, |G t| ≤ 1)
    (hF : ∀ (i : Fin k) (t : Fin k → X), (fun y => G (Function.update t i y)) ∈ F) :
    |expectInner (tensorPow f k) G| ≤ ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k := by
  have hgeom : ∑ j ∈ Finset.range k, (1 - δ) ^ j = (1 - (1 - δ) ^ k) / δ :=
    eq_div_of_mul_eq hδ0.ne' (by simpa [sub_sub_cancel] using geom_sum_mul_neg (1 - δ) k)
  simpa only [hgeom, ← mul_div_assoc] using
    abs_expectInner_tensorPow_le_sum_of_isL1Witness hf hh k G hG hF

/-- `signVal (xorPower f k x)` equals the `k`-fold tensor product of `signVal ∘ f` on the
`k` input blocks. -/
theorem signVal_xorPower_eq_tensorPow {n : ℕ} (f : BooleanFunction n) (k : ℕ)
    (x : BitString (k * n)) :
    BitString.signVal (xorPower f k x) =
      tensorPow (fun y => BitString.signVal (f y)) k (BitString.blocksEquiv x) := by
  rw [xorPower_apply, BitString.signVal_sum]
  rfl

/-- **Class-generic XOR Lemma from bounded-`ℓ_∞` linear sums** [ChenLyu2021, Yao1982]:
let `n ≥ 1`, let `F` be a finite negation-closed class of `[-1, 1]`-bounded functions on
`BitString n`, and let `0 < δ < 1`, `ε > 0`. If `signVal ∘ f` has correlation `< 1 - δ` with
every `Sum ∘ F` linear combination `C` of at most `⌊10 * (n : ℝ) / ε ^ 2⌋₊` terms satisfying
`C.weightL1 ≤ δ / ε` and `‖C‖_∞ ≤ 1`, then for every `k : ℕ` and every `[-1, 1]`-bounded
`G : BitString (k * n) → ℝ` whose single-block restrictions lie in `F`,
`|⟨signVal ∘ xorPower f k, G⟩| ≤ ε * (1 - (1 - δ)^k) / δ + (1 - δ)^k`. -/
theorem abs_expectInner_xorPower_le_of_forall_sumLinf_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (F : Finset (BitString n → ℝ))
    (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm ⊤ C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ)
    (k : ℕ) (G : BitString (k * n) → ℝ) (hG : ∀ x, |G x| ≤ 1)
    (hF : ∀ (i : Fin k) (t : Fin k → BitString n),
      (fun y => G (BitString.blocksEquiv.symm (Function.update t i y))) ∈ F) :
    |expectInner (fun x => BitString.signVal (xorPower f k x)) G| ≤
      ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k := by
  obtain ⟨h, hh⟩ := exists_isLpWitness_signVal_of_forall_sumComplexity_lt hn
    ENNReal.HolderConjugate.one_top f F hneg hFbdd hδ1 hε hno
  rw [show expectInner (fun x => BitString.signVal (xorPower f k x)) G =
      expectInner (tensorPow (fun y => BitString.signVal (f y)) k)
        (fun t => G (BitString.blocksEquiv.symm t)) from
    Fintype.expect_equiv BitString.blocksEquiv _ _ fun x => by
      simp only [signVal_xorPower_eq_tensorPow, Equiv.symm_apply_apply]]
  exact abs_expectInner_tensorPow_le_of_isL1Witness
    (fun x => by cases f x <;> simp [BitString.signVal]) hδ0 hh k _ (fun _ => hG _) hF

/-- Agreement-fraction form of `abs_expectInner_xorPower_le_of_forall_sumLinf_lt` for a Boolean
predictor `g : BooleanFunction (k * n)`. -/
theorem card_eq_xorPower_div_le_of_forall_sumLinf_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (F : Finset (BitString n → ℝ))
    (hneg : ∀ h ∈ F, -h ∈ F) (hFbdd : ∀ h ∈ F, ∀ x, |h x| ≤ 1)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm ⊤ C.eval ≤ 1 →
      expectInner (fun x => BitString.signVal (f x)) C.eval < 1 - δ)
    (k : ℕ) (g : BooleanFunction (k * n))
    (hF : ∀ (i : Fin k) (t : Fin k → BitString n),
      (fun y => BitString.signVal (g (BitString.blocksEquiv.symm (Function.update t i y)))) ∈ F) :
    (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤
      1 / 2 + (ε * (1 - (1 - δ) ^ k) / δ + (1 - δ) ^ k) / 2 := by
  have hcorr := abs_expectInner_xorPower_le_of_forall_sumLinf_lt hn f F hneg hFbdd hδ0 hδ1 hε hno
    k (fun x => BitString.signVal (g x)) (fun x => by cases g x <;> simp [BitString.signVal]) hF
  have hrel : (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) =
      (1 + expectInner (fun x => BitString.signVal (xorPower f k x))
        (fun x => BitString.signVal (g x))) / 2 := by
    rw [natCast_card_filter,
      show (2 : ℝ) ^ (k * n) = (Fintype.card (BitString (k * n)) : ℝ) by simp,
      ← Fintype.expect_eq_sum_div_card,
      expect_congr rfl fun x _ => show (if g x = xorPower f k x then (1 : ℝ) else 0) =
        (1 + BitString.signVal (xorPower f k x) * BitString.signVal (g x)) / 2 by
        cases g x <;> cases xorPower f k x <;> simp [BitString.signVal],
      ← expect_div, expect_add_distrib, Fintype.expect_const]
    rfl
  linarith [(abs_le.1 hcorr).2]

/-- **One-way bridge from pointwise-bounded `ℓ_∞`-witnesses to `IsHardCoreMeasure`**
[Impagliazzo1995]: any `(δ, ε)`-`ℓ_∞`-witness `h` (`0 < δ`) for `signVal ∘ f` against all De Morgan
circuits of size at most `s` produces an explicit hard-core measure
`M x = (1 - signVal (f x) * h x) / 2` of density `δ / 2` and advantage `ε / (2 * δ)`.

Note that `IsLpWitness ⊤` enforces the pointwise bound `|h x| ≤ 1 - δ`, hence `M x ≥ δ / 2` on
every input `x`. This is strictly stronger than a general Impagliazzo hard-core measure (which may
vanish on an easy `F`-recognizable region), so this lemma is a one-way bridge and does not derive
`IsHardCoreMeasure` from mild `(1 - δ)`-hardness; see
`CslibFrontier.Computability.Circuit.Boolean.HardCore` for Impagliazzo's hardcore lemma. -/
theorem isHardCoreMeasure_of_isLinfWitness {n s : ℕ} {f : BooleanFunction n}
    {F : Set (BitString n → ℝ)} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hF : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ s →
      (fun x => BitString.signVal (g x)) ∈ F)
    {h : BitString n → ℝ}
    (hh : IsLpWitness ⊤ (fun x => BitString.signVal (f x)) F δ ε h) :
    IsHardCoreMeasure f s (δ / 2) (ε / (2 * δ))
      (fun x => (1 - BitString.signVal (f x) * h x) / 2) := by
  have hprod_abs (x : BitString n) : |BitString.signVal (f x) * h x| ≤ 1 - δ := by
    rw [abs_mul, show |BitString.signVal (f x)| = 1 by cases f x <;> simp [BitString.signVal],
      one_mul]
    exact extLpNorm_top_le_iff.1 hh.1 x
  have hM_ge (x : BitString n) : δ / 2 ≤ (1 - BitString.signVal (f x) * h x) / 2 := by
    linarith [(abs_le.1 (hprod_abs x)).2]
  have hsum_ge :
      (δ / 2) * (2 : ℝ) ^ n ≤ ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 :=
    (by simp [mul_comm] : (δ / 2) * (2 : ℝ) ^ n = ∑ _x : BitString n, (δ / 2)).le.trans
      (sum_le_sum fun x _ => hM_ge x)
  refine ⟨fun x => ⟨by linarith [hM_ge x], by linarith [(abs_le.1 (hprod_abs x)).1]⟩,
    hsum_ge, fun g hg => ?_⟩
  have hind := (abs_le.1 (hh.2 _ (hF g hg))).2
  rw [expectInner, Fintype.expect_eq_sum_div_card, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ (by positivity)] at hind
  simp only [Pi.sub_apply] at hind
  have hagree (x : BitString n) :
      (if g x = f x then (1 - BitString.signVal (f x) * h x) / 2 else 0) =
        ((1 - BitString.signVal (f x) * h x) / 2) / 2 +
          ((BitString.signVal (f x) - h x) * BitString.signVal (g x)) / 4 := by
    cases hgx : g x <;> cases hfx : f x <;> simp [BitString.signVal] <;> ring
  rw [sum_filter]
  simp_rw [hagree, sum_add_distrib, ← sum_div]
  have hsum_div :
      (∑ x : BitString n, (BitString.signVal (f x) - h x) * BitString.signVal (g x)) / 4 ≤
        (ε / (2 * δ)) * ((∑ x : BitString n, (1 - BitString.signVal (f x) * h x)) / 2) :=
    calc _ ≤ (ε * (2 : ℝ) ^ n) / 4 := by linarith
      _ = (ε / (2 * δ)) * ((δ / 2) * (2 : ℝ) ^ n) := by
          field_simp [hδ0.ne']
          ring
      _ ≤ (ε / (2 * δ)) * ∑ x : BitString n, (1 - BitString.signVal (f x) * h x) / 2 :=
          mul_le_mul_of_nonneg_left hsum_ge
            (div_nonneg ((abs_nonneg _).trans (hh.2 _ (hF g hg))) (by positivity))
      _ = _ := by rw [← sum_div]
  linarith

/-- `4 / 3` and `4` are Hölder conjugates in `ℝ≥0∞`. -/
theorem holderConjugate_four_thirds_four : ((4 : ℝ≥0∞) / 3).HolderConjugate 4 := by
  have h := (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ :
    ((4 : ℝ) / 3).HolderConjugate 4).ennrealOfReal
  simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)] using h

/-- **`ℓ_{4/3}`-witness specialization (`p = 4/3, q = 4`)** [ChenLyu2021]: from weak
inapproximability against `Sum ∘ F` linear combinations with `C.weightL1 ≤ δ / ε`, `‖C‖_4 ≤ 1`,
and complexity at most `⌊10 * n / ε²⌋₊` (`δ < 1`), yields a `(δ, ε)`-`ℓ_{4/3}`-witness `h` (whose
`k`-fold tensor power has `‖h^{\otimes k}‖_{4/3} ≤ (1 - δ)^k`). -/
theorem exists_isL43Witness_of_forall_sumL4_lt {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (F : Finset (BitString n → ℝ)) (hneg : ∀ g ∈ F, -g ∈ F) (hFbdd : ∀ g ∈ F, ∀ x, |g x| ≤ 1)
    {δ ε : ℝ} (hδ1 : δ < 1) (hε : 0 < ε)
    (hno : ∀ (T : ℕ), T ≤ ⌊10 * (n : ℝ) / ε ^ 2⌋₊ → ∀ (C : LinearSum (BitString n) T),
      C.AllMem (F : Set (BitString n → ℝ)) → C.weightL1 ≤ δ / ε → extLpNorm 4 C.eval ≤ 1 →
      expectInner f C.eval < 1 - δ) :
    ∃ h : BitString n → ℝ,
      IsLpWitness ((4 : ℝ≥0∞) / 3) f (F : Set (BitString n → ℝ)) δ ε h :=
  exists_isLpWitness_of_forall_sumComplexity_lt hn holderConjugate_four_thirds_four
    f hf F hneg hFbdd hδ1 hε hno

end XORLemmaAndSpecializations

end Cslib.Circuits.Boolean
