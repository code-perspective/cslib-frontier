/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.HardCore.LpWitness
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Chen–Lyu Generalized `ℓ_p`-Norm Hardcore Lemma and `ℓ_1`-Witness XOR Lemma

Ordinary-`import` client tests (zero exported public declarations) verifying non-vacuity, tight
positive and negative boundary witnesses, norm separations (`ℓ_1` vs `ℓ_∞` vs `ℓ_{4/3}`), the
inapproximability-to-witness lemma at both `n = 1` (Carathéodory branch) and `n = 2` (Hoeffding
branch), the `ℓ_1`-witness XOR lemma on `xorPower`, and the `IsHardCoreMeasure` bridge.
-/

set_option linter.privateModule false

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators ENNReal

/-- Helper expansion of `expectInner` on `BitString 2` across all four 2-bit inputs. -/
private theorem expectInner_bitString2_test (u v : BitString 2 → ℝ) :
    expectInner u v =
      (u (fun _ => false) * v (fun _ => false) +
       u (fun i => decide (i = 0)) * v (fun i => decide (i = 0)) +
       u (fun i => decide (i = 1)) * v (fun i => decide (i = 1)) +
       u (fun _ => true) * v (fun _ => true)) / 4 := by
  rw [expectInner, Fintype.expect_eq_sum_div_card, BitString.card]
  let b00 : BitString 2 := fun _ => false
  let b10 : BitString 2 := fun i => decide (i = 0)
  let b01 : BitString 2 := fun i => decide (i = 1)
  let b11 : BitString 2 := fun _ => true
  have huniv : (Finset.univ : Finset (BitString 2)) = {b00, b10, b01, b11} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · left
      funext i
      fin_cases i <;> simp [b00, h0, h1]
    · right
      right
      left
      funext i
      fin_cases i <;> simp [b01, h0, h1]
    · right
      left
      funext i
      fin_cases i <;> simp [b10, h0, h1]
    · right
      right
      right
      funext i
      fin_cases i <;> simp [b11, h0, h1]
  have hne01 : b00 ≠ b10 := fun h => by
    have := congrFun h 0
    simp [b00, b10] at this
  have hne02 : b00 ≠ b01 := fun h => by
    have := congrFun h 1
    simp [b00, b01] at this
  have hne03 : b00 ≠ b11 := fun h => by
    have := congrFun h 0
    simp [b00, b11] at this
  have hne12 : b10 ≠ b01 := fun h => by
    have := congrFun h 0
    simp [b10, b01] at this
  have hne13 : b10 ≠ b11 := fun h => by
    have := congrFun h 1
    simp [b10, b11] at this
  have hne23 : b01 ≠ b11 := fun h => by
    have := congrFun h 0
    simp [b01, b11] at this
  rw [huniv]
  simp only [mem_insert, mem_singleton, hne01, hne02, hne03, hne12, hne13, hne23, or_self,
    not_false_eq_true, sum_insert, sum_singleton]
  norm_num
  ring

/-- Concrete non-vacuity witness: `xor2` (`x 0 ^^ x 1`) is orthogonal to all constant and
coordinate signs on `BitString 2`, so `h = 0` is an exact `(1, 0)`-`ℓ_p`-witness simultaneously
for `p = 1`, `4/3`, `2`, and `∞`. -/
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    let F : Set (BitString 2 → ℝ) :=
      {fun _ => 1, fun _ => -1,
       fun x => BitString.signVal (x 0), fun x => -BitString.signVal (x 0),
       fun x => BitString.signVal (x 1), fun x => -BitString.signVal (x 1)}
    IsLpWitness 1 (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness ((4 : ℝ≥0∞) / 3) (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness 2 (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness ⊤ (fun x => BitString.signVal (xor2 x)) F 1 0 0 := by
  intro xor2 F
  have horth : ∀ g ∈ F,
      |expectInner ((fun x => BitString.signVal (xor2 x)) - 0) g| ≤ 0 := by
    intro g hg
    rw [sub_zero]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
  have h43 : ((4 : ℝ≥0∞) / 3) ≠ 0 :=
    (zero_lt_one.trans_le holderConjugate_four_thirds_four.one_le).ne'
  refine ⟨⟨?_, horth⟩, ⟨?_, horth⟩, ⟨?_, horth⟩, ⟨?_, horth⟩⟩
  · rw [extLpNorm_zero one_ne_zero]
    norm_num
  · rw [extLpNorm_zero h43]
    norm_num
  · rw [extLpNorm_zero two_ne_zero]
    norm_num
  · rw [extLpNorm_zero ENNReal.top_ne_zero]
    norm_num

/-- Concrete sharp threshold and negative boundary witness on `and2` vs `{±1}`:
1. Positive witness at the exact threshold `(δ, ε) = (1/2, 0)`: `h = 1/2` satisfies
   `IsLpWitness p (signVal ∘ and2) {±1} (1/2) 0 (fun _ => 1/2)` for `p = 1` and `p = ∞`.
2. Negative boundary at `(δ, ε) = (3/4, 1/8)`: no `(3/4, 1/8)`-`ℓ_p`-witness can exist for any
   `p ∈ [1, ∞]` (checked via weak duality against `C = +1`). -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let F : Set (BitString 2 → ℝ) := {fun _ => 1, fun _ => -1}
    IsLpWitness 1 (fun x => BitString.signVal (and2 x)) F (1 / 2) 0 (fun _ => 1 / 2) ∧
    IsLpWitness ⊤ (fun x => BitString.signVal (and2 x)) F (1 / 2) 0 (fun _ => 1 / 2) ∧
    (∀ p q : ℝ≥0∞, p.HolderConjugate q →
      ¬ ∃ h : BitString 2 → ℝ,
        IsLpWitness p (fun x => BitString.signVal (and2 x)) F (3 / 4) (1 / 8) h) := by
  intro and2 F
  have hind : ∀ g ∈ F,
      |expectInner ((fun x => BitString.signVal (and2 x)) - fun _ => (1 / 2 : ℝ)) g| ≤ 0 := by
    intro g hg
    rcases hg with rfl | rfl <;>
      simp only [expectInner_bitString2_test, and2, BitString.signVal, Pi.sub_apply] <;> norm_num
  refine ⟨⟨?_, hind⟩, ⟨?_, hind⟩, ?_⟩
  · rw [extLpNorm_const one_ne_zero]
    norm_num
  · rw [extLpNorm_const ENNReal.top_ne_zero]
    norm_num
  · intro p q hpq ⟨h, hh⟩
    let C1 : LinearSum (BitString 2) 1 := ⟨fun _ => 1, fun _ => (fun _ => 1)⟩
    have hC1_eval : C1.eval = fun _ => (1 : ℝ) := by
      funext x
      simp only [LinearSum.eval, C1, Fin.sum_univ_one, one_mul]
    have hC1_norm : extLpNorm q C1.eval ≤ 1 := by
      rw [hC1_eval, extLpNorm_const (zero_lt_one.trans_le hpq.symm.one_le).ne']
      norm_num
    have hweak := expectInner_sub_le_of_isLpWitness hpq hh C1 (fun _ => Or.inl rfl) hC1_norm
    have hcorr : expectInner (fun x => BitString.signVal (and2 x)) C1.eval = 1 / 2 := by
      rw [hC1_eval]
      simp only [expectInner_bitString2_test, and2, BitString.signVal]
      norm_num
    have hwt : C1.weightL1 = 1 := by
      simp only [LinearSum.weightL1, C1, Fin.sum_univ_one, abs_one]
    linarith

/-- Concrete norm-regime separation on `BitString 2`: the spike function `h` taking value `2` on
`00` and `0` elsewhere has `‖h‖_1 = 1 / 2` yet `‖h‖_∞ = 2`, separating `ℓ_1`-witnesses from
`ℓ_∞`-witnesses. -/
example :
    let h : BitString 2 → ℝ := fun x => if x = fun _ => false then 2 else 0
    extLpNorm 1 h = 1 / 2 ∧ extLpNorm ⊤ h = 2 := by
  intro h
  constructor
  · have hsum : expectInner (fun x => |h x|) (fun _ => (1 : ℝ)) = 1 / 2 := by
      simp only [expectInner_bitString2_test, h]
      have h1 : (fun i : Fin 2 => decide (i = 0)) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 0
        simp at this
      have h2 : (fun i : Fin 2 => decide (i = 1)) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 1
        simp at this
      have h3 : (fun _ : Fin 2 => true) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 0
        simp at this
      simp only [↓reduceIte, h1, h2, h3]
      norm_num
    rw [extLpNorm_one]
    simpa only [expectInner, mul_one] using hsum
  · refine le_antisymm ?_ ?_
    · rw [extLpNorm_top_le_iff]
      intro x
      simp only [h]
      split_ifs <;> norm_num
    · calc (2 : ℝ) = |h (fun _ => false)| := by
            simp only [h, ↓reduceIte]
            norm_num
        _ ≤ extLpNorm ⊤ h := abs_apply_le_extLpNorm_top h (fun _ => false)

/-- Concrete non-vacuity check of `exists_isLpWitness_of_forall_sumComplexity_lt` at `n = 1`
(Carathéodory branch) and `n = 2` (Hoeffding branch, `p = 4/3, q = 4`), plus the `ℓ_1`-witness
XOR lemma on `xorPower` (`k = 2`). -/
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    let F2set : Set (BitString 2 → ℝ) :=
      {fun _ => 1, fun _ => -1,
       fun x => BitString.signVal (x 0), fun x => -BitString.signVal (x 0),
       fun x => BitString.signVal (x 1), fun x => -BitString.signVal (x 1)}
    (∃ h : BitString 1 → ℝ,
      IsLpWitness 1 (fun x => BitString.signVal (x 0)) ({fun _ => (1 : ℝ), fun _ => -1} : Set _)
        (1 / 2) (1 / 2) h) ∧
    (∃ h : BitString 2 → ℝ,
      IsLpWitness ((4 : ℝ≥0∞) / 3) (fun x => BitString.signVal (xor2 x))
        F2set (1 / 2) (1 / 4) h) ∧
    (|expectInner (fun x => BitString.signVal (xorPower xor2 2 x)) (fun _ => (1 : ℝ))| ≤
      0 * (1 - (1 - 1) ^ 2) / 1 + (1 - 1) ^ 2) := by
  classical
  intro xor2 F2set
  have h1 : ∃ h : BitString 1 → ℝ,
      IsLpWitness 1 (fun x => BitString.signVal (x 0)) ({fun _ => (1 : ℝ), fun _ => -1} : Set _)
        (1 / 2) (1 / 2) h := by
    let F1 : Finset (BitString 1 → ℝ) := {fun _ => (1 : ℝ), fun _ => -1}
    have hF1_coe : (F1 : Set (BitString 1 → ℝ)) = {fun _ => (1 : ℝ), fun _ => -1} := by
      simp [F1]
    rw [← hF1_coe]
    refine exists_isLpWitness_of_forall_sumComplexity_lt (n := 1) le_rfl
      ENNReal.HolderConjugate.one_top
      (fun x => BitString.signVal (x 0)) (fun x => by cases x 0 <;> simp [BitString.signVal])
      F1 ?_ ?_ (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) ?_
    · intro g hg
      simp only [F1, mem_insert, mem_singleton] at hg ⊢
      rcases hg with rfl | rfl
      · right
        funext _
        norm_num
      · left
        funext _
        norm_num
    · intro g hg x
      simp only [F1, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl <;> norm_num
    · intro T _ C hmem _ _
      have horth1 (g : BitString 1 → ℝ) (hg : g ∈ F1) :
          expectInner (fun x => BitString.signVal (x 0)) g = 0 := by
        have huniv1 : (Finset.univ : Finset (BitString 1)) =
            {(fun _ => false), (fun _ => true)} := by
          ext x
          simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          cases hx : x 0
          · left
            funext i
            fin_cases i
            exact hx
          · right
            funext i
            fin_cases i
            exact hx
        have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
          have := congrFun h 0
          simp at this
        rw [expectInner, Fintype.expect_eq_sum_div_card, BitString.card, huniv1,
          sum_insert (by simp [hne]), sum_singleton]
        simp only [F1, mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl <;> simp [BitString.signVal]
      have hzero : expectInner (fun x => BitString.signVal (x 0)) C.eval = 0 := by
        change expectInner (fun x => BitString.signVal (x 0))
          (fun x => ∑ i : Fin T, C.weight i * C.term i x) = 0
        rw [expectInner_sum_right]
        refine sum_eq_zero fun i _ => ?_
        rw [show (fun x => C.weight i * C.term i x) = C.weight i • C.term i from rfl,
          expectInner_smul_right, horth1 _ (hmem i), mul_zero]
      rw [hzero]
      norm_num
  have h2 : ∃ h : BitString 2 → ℝ,
      IsLpWitness ((4 : ℝ≥0∞) / 3) (fun x => BitString.signVal (xor2 x))
        F2set (1 / 2) (1 / 4) h := by
    let F2 : Finset (BitString 2 → ℝ) :=
      {fun _ => 1, fun _ => -1,
       fun x => BitString.signVal (x 0), fun x => -BitString.signVal (x 0),
       fun x => BitString.signVal (x 1), fun x => -BitString.signVal (x 1)}
    have hF2_coe : (F2 : Set (BitString 2 → ℝ)) = F2set := by
      simp [F2, F2set]
    rw [← hF2_coe]
    refine exists_isL43Witness_of_forall_sumL4_lt (n := 2) (by decide)
      (fun x => BitString.signVal (xor2 x)) (fun x => by cases xor2 x <;> simp [BitString.signVal])
      F2 ?_ ?_ (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4) ?_
    · intro g hg
      simp only [F2, mem_insert, mem_singleton] at hg ⊢
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · right
        left
        funext _
        norm_num
      · left
        funext _
        norm_num
      · right
        right
        right
        left
        funext _
        simp
      · right
        right
        left
        funext _
        simp
      · right
        right
        right
        right
        right
        funext _
        simp
      · right
        right
        right
        right
        left
        funext _
        simp
    · intro g hg x
      simp only [F2, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · cases hx : x 0 <;> simp [BitString.signVal, hx]
      · cases hx : x 0 <;> simp [BitString.signVal, hx]
      · cases hx : x 1 <;> simp [BitString.signVal, hx]
      · cases hx : x 1 <;> simp [BitString.signVal, hx]
    · intro T _ C hmem _ _
      have horth2 (g : BitString 2 → ℝ) (hg : g ∈ F2) :
          expectInner (fun x => BitString.signVal (xor2 x)) g = 0 := by
        simp only [F2, mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
      have hzero : expectInner (fun x => BitString.signVal (xor2 x)) C.eval = 0 := by
        change expectInner (fun x => BitString.signVal (xor2 x))
          (fun x => ∑ i : Fin T, C.weight i * C.term i x) = 0
        rw [expectInner_sum_right]
        refine sum_eq_zero fun i _ => ?_
        rw [show (fun x => C.weight i * C.term i x) = C.weight i • C.term i from rfl,
          expectInner_smul_right, horth2 _ (hmem i), mul_zero]
      rw [hzero]
      norm_num
  have h3 : |expectInner (fun x => BitString.signVal (xorPower xor2 2 x)) (fun _ => (1 : ℝ))| ≤
      0 * (1 - (1 - 1) ^ 2) / 1 + (1 - 1) ^ 2 := by
    have hw : IsLpWitness 1 (fun x => BitString.signVal (xor2 x))
        ({fun _ => (1 : ℝ), fun _ => -1} : Set _) 1 0 0 := by
      refine ⟨?_, fun g hg => ?_⟩
      · rw [extLpNorm_zero one_ne_zero]
        norm_num
      · rw [sub_zero]
        rcases hg with rfl | rfl <;>
          simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
    have heq : expectInner (fun x => BitString.signVal (xorPower xor2 2 x)) (fun _ => (1 : ℝ)) =
        expectInner (tensorPow (fun y => BitString.signVal (xor2 y)) 2) (fun _ => (1 : ℝ)) := by
      rw [expectInner, expectInner]
      exact Fintype.expect_equiv BitString.blocksEquiv _ _ fun x => by
        rw [signVal_xorPower_eq_tensorPow]
    rw [heq]
    exact abs_expectInner_tensorPow_le_of_isL1Witness
      (fun x => by cases xor2 x <;> simp [BitString.signVal])
      zero_lt_one hw 2 (fun _ => (1 : ℝ)) (fun _ => by norm_num)
      (fun _ _ => Or.inl rfl)
  exact ⟨h1, h2, h3⟩

/-- End-to-end test of the Boolean-agreement XOR headline
`card_eq_xorPower_div_le_of_forall_sumLinf_lt` on `xor2` (`n = 2`, `k = 2`) against the constant
predictor `fun _ => false`. -/
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    (#{x : BitString (2 * 2) | false = xorPower xor2 2 x} : ℝ) / 2 ^ (2 * 2) ≤
      1 / 2 + ((1 / 4 : ℝ) * (1 - (1 - 1 / 2) ^ 2) / (1 / 2) + (1 - 1 / 2) ^ 2) / 2 := by
  classical
  intro xor2
  let F : Finset (BitString 2 → ℝ) := {fun _ => (1 : ℝ), fun _ => -1}
  refine card_eq_xorPower_div_le_of_forall_sumLinf_lt (n := 2) (by decide) xor2 F ?_ ?_
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) ?_ 2 (fun _ => false) ?_
  · intro g hg
    simp only [F, mem_insert, mem_singleton] at hg ⊢
    rcases hg with rfl | rfl
    · right
      funext _
      norm_num
    · left
      funext _
      norm_num
  · intro g hg x
    simp only [F, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl <;> norm_num
  · intro T _ C hmem _ _
    have horth (g : BitString 2 → ℝ) (hg : g ∈ F) :
        expectInner (fun x => BitString.signVal (xor2 x)) g = 0 := by
      simp only [F, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl <;>
        simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
    have hzero : expectInner (fun x => BitString.signVal (xor2 x)) C.eval = 0 := by
      change expectInner (fun x => BitString.signVal (xor2 x))
        (fun x => ∑ i : Fin T, C.weight i * C.term i x) = 0
      rw [expectInner_sum_right]
      refine sum_eq_zero fun i _ => ?_
      rw [show (fun x => C.weight i * C.term i x) = C.weight i • C.term i from rfl,
        expectInner_smul_right, horth _ (hmem i), mul_zero]
    rw [hzero]
    norm_num
  · intro _ _
    simp only [F, BitString.signVal, mem_insert, mem_singleton]
    left
    rfl

/-- Concrete non-vacuity check of the `IsHardCoreMeasure` bridge: `h = 0` for `xor2` against
size-`0` De Morgan circuits (each of which outputs a single input bit) yields an explicit
`IsHardCoreMeasure xor2 0 (1 / 2) 0 M` with `M (fun _ => false) = 1 / 2`. -/
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    ∃ M : BitString 2 → ℝ,
      IsHardCoreMeasure xor2 0 (1 / 2) 0 M ∧ M (fun _ => false) = 1 / 2 := by
  intro xor2
  let F0 : Set (BitString 2 → ℝ) :=
    {g | ∃ h : BooleanFunction 2,
      complexity interpretation (single h) ≤ 0 ∧ g = fun x => BitString.signVal (h x)}
  have hw : IsLpWitness ⊤ (fun x => BitString.signVal (xor2 x)) F0 1 0 0 := by
    refine ⟨?_, ?_⟩
    · rw [extLpNorm_zero ENNReal.top_ne_zero]
      norm_num
    · rintro g ⟨h, hh, rfl⟩
      rw [sub_zero]
      have hvar : ∃ i : Fin 2, h = fun x => x i := by
        obtain ⟨c, hc_comp, hc_size⟩ := complexity_le_iff.1 hh
        have hc0 : c.size = 0 := Nat.eq_zero_of_le_zero hc_size
        cases c with
        | mk program outputs =>
          dsimp only at hc0
          subst hc0
          cases hwire : outputs 0 with
          | input i =>
            refine ⟨i, funext fun x => ?_⟩
            have hx := congrFun (hc_comp x) 0
            simpa [single, Circuit.eval, hwire] using hx.symm
          | gate j => exact Fin.elim0 j
      obtain ⟨i, rfl⟩ := hvar
      fin_cases i <;>
        simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
  have hM := isHardCoreMeasure_of_isLinfWitness (n := 2) (s := 0) (f := xor2) (F := F0)
    (δ := 1) (ε := 0) zero_lt_one (fun g hg => ⟨g, hg, rfl⟩) hw
  refine ⟨fun x => (1 - BitString.signVal (xor2 x) * (0 : BitString 2 → ℝ) x) / 2, ?_, ?_⟩
  · simpa only [zero_div] using hM
  · simp

-- Positive `(⊤, 1)` witness and negative 2-term spike witness on `BitString 2`:
-- with `F = {±1, ±signVal(and2)}` (`δ = 1/4, ε = 1/2`, so `δ / ε = 1/2 < 4 = 2^2`),
-- (1) `exists_isLpWitness_signVal_of_forall_sumComplexity_lt` produces a `(1/4, 1/2)`-`ℓ_∞`-witness
-- for `xor2` thanks to the `C.weightL1 ≤ δ / ε` bound;
-- (2) the 2-term spike `2 • 1 - 2 • signVal(and2)` has `‖C‖_1 = 1` and `⟨xor2, C⟩ = 1 ≥ 3/4`,
-- but `C.weightL1 = 4 > δ / ε`, showing the weight bound is essential at `(⊤, 1)`.
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let Fset : Set (BitString 2 → ℝ) :=
      {fun _ => 1, fun _ => -1,
       fun x => BitString.signVal (and2 x), fun x => -BitString.signVal (and2 x)}
    (∃ h : BitString 2 → ℝ,
      IsLpWitness ⊤ (fun x => BitString.signVal (xor2 x)) Fset (1 / 4) (1 / 2) h) ∧
    (∃ C : LinearSum (BitString 2) 2,
      C.AllMem Fset ∧ extLpNorm 1 C.eval = 1 ∧
      expectInner (fun x => BitString.signVal (xor2 x)) C.eval = 1 ∧
      (1 / 4 : ℝ) / (1 / 2) < C.weightL1) := by
  classical
  intro xor2 and2 Fset
  let F : Finset (BitString 2 → ℝ) :=
    {fun _ => 1, fun _ => -1,
     fun x => BitString.signVal (and2 x), fun x => -BitString.signVal (and2 x)}
  have hF_coe : (F : Set (BitString 2 → ℝ)) = Fset := by simp [F, Fset]
  constructor
  · rw [← hF_coe]
    refine exists_isLpWitness_signVal_of_forall_sumComplexity_lt (n := 2) (by decide)
      ENNReal.HolderConjugate.top_one xor2 F ?_ ?_ (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) ?_
    · intro g hg
      simp only [F, mem_insert, mem_singleton] at hg ⊢
      rcases hg with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (funext fun _ => by norm_num))
      · exact Or.inl (funext fun _ => by norm_num)
      · exact Or.inr (Or.inr (Or.inr (funext fun _ => rfl)))
      · exact Or.inr (Or.inr (Or.inl (funext fun _ => by simp)))
    · intro g hg x
      simp only [F, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · cases hax : and2 x <;> simp [BitString.signVal, hax]
      · cases hax : and2 x <;> simp [BitString.signVal, hax]
    · intro T _ C hmem hwt _
      have hg_le (g : BitString 2 → ℝ) (hg : g ∈ F) :
          |expectInner (fun x => BitString.signVal (xor2 x)) g| ≤ 1 / 2 := by
        simp only [F, mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl <;>
          simp only [expectInner_bitString2_test, xor2, and2, BitString.signVal] <;> norm_num
      have hcorr : expectInner (fun x => BitString.signVal (xor2 x)) C.eval ≤
          (1 / 2 : ℝ) * C.weightL1 := by
        change expectInner (fun x => BitString.signVal (xor2 x))
          (fun x => ∑ i : Fin T, C.weight i * C.term i x) ≤ _
        rw [expectInner_sum_right, LinearSum.weightL1, mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [show (fun x => C.weight i * C.term i x) = C.weight i • C.term i from rfl,
          expectInner_smul_right, mul_comm (1 / 2 : ℝ)]
        exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
          mul_le_mul_of_nonneg_left (hg_le _ (hmem i)) (abs_nonneg _)
      linarith
  · let C : LinearSum (BitString 2) 2 :=
      ⟨![2, -2], ![fun _ => 1, fun x => BitString.signVal (and2 x)]⟩
    have hC_eval (x : BitString 2) : C.eval x = 2 - 2 * BitString.signVal (and2 x) := by
      simp only [LinearSum.eval, C, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨C, fun i => by fin_cases i <;> simp [C, Fset], ?_, ?_, ?_⟩
    · rw [extLpNorm_one]
      have hsum : expectInner (fun x => |C.eval x|) (fun _ => (1 : ℝ)) = 1 := by
        simp only [expectInner_bitString2_test, hC_eval, and2, BitString.signVal]
        norm_num
      simpa only [expectInner, mul_one] using hsum
    · simp only [expectInner_bitString2_test, hC_eval, xor2, and2, BitString.signVal]
      norm_num
    · have hwt : C.weightL1 = 4 := by
        simp only [LinearSum.weightL1, C, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
      linarith

-- Negative witness for `IsLpWitness ⊤` on a mildly hard function with an easy region:
-- `f x = x 0 && (x 1 ^^ x 2)` on `BitString 3` has an easy `x 0 = false` half recognized by
-- size-`≤ 1` De Morgan circuits (`const false` and input wire `0`), so no `(δ, ε)`-`ℓ_∞`-witness
-- can exist whenever `2 * ε < δ`.
example {F : Set (BitString 3 → ℝ)}
    (hF : ∀ g : BooleanFunction 3, complexity interpretation (single g) ≤ 1 →
      (fun x => BitString.signVal (g x)) ∈ F)
    {δ ε : ℝ} (hδε : 2 * ε < δ) :
    let f : BooleanFunction 3 := fun x => x 0 && (x 1 ^^ x 2)
    ¬ ∃ h : BitString 3 → ℝ, IsLpWitness ⊤ (fun x => BitString.signVal (f x)) F δ ε h := by
  intro f ⟨h, hh⟩
  have hmem1 : (fun _ : BitString 3 => (1 : ℝ)) ∈ F := by
    simpa [BitString.signVal] using hF (fun _ => false) <| complexity_le_iff.2
      ⟨({ size := 1, program := Program.empty.gate ⟨.const false, Fin.elim0⟩,
          outputs := fun _ => .gate 0 } : Circuit Boolean.signature 3 1),
        Circuit.computes_single_iff.2 fun _ => rfl, le_rfl⟩
  have hmem2 : (fun x : BitString 3 => BitString.signVal (x 0)) ∈ F :=
    hF (fun x => x 0) <| complexity_le_iff.2
      ⟨({ size := 0, program := Program.empty, outputs := fun _ => .input 0 } :
          Circuit Boolean.signature 3 1),
        Circuit.computes_single_iff.2 fun _ => rfl, Nat.zero_le 1⟩
  let C : LinearSum (BitString 3) 2 :=
    ⟨![1, 1], ![fun _ => 1, fun x => BitString.signVal (x 0)]⟩
  have hC_eval (x : BitString 3) : C.eval x = 1 + BitString.signVal (x 0) := by
    simp only [LinearSum.eval, C, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
  have hexp0 : 𝔼 x : BitString 3, BitString.signVal (x 0) = 0 := by
    have hinv : Function.LeftInverse (fun x : BitString 3 => Function.update x 0 (!x 0))
        (fun x : BitString 3 => Function.update x 0 (!x 0)) := fun x => by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    let flip0 : BitString 3 ≃ BitString 3 :=
      ⟨fun x => Function.update x 0 (!x 0), fun x => Function.update x 0 (!x 0), hinv, hinv⟩
    have heq : 𝔼 x : BitString 3, BitString.signVal (x 0) =
        𝔼 x : BitString 3, -BitString.signVal (x 0) :=
      Fintype.expect_equiv flip0 _ _ fun x => by
        cases hx : x 0 <;> simp [flip0, BitString.signVal, hx]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_neg_distrib,
      neg_div] at heq
    rw [Fintype.expect_eq_sum_div_card]
    linarith
  have hC_norm : extLpNorm 1 C.eval = 1 := by
    rw [extLpNorm_one]
    have hpt : (fun x : BitString 3 => |C.eval x|) = fun x => 1 + BitString.signVal (x 0) :=
      funext fun x => by rw [hC_eval]; cases x 0 <;> simp [BitString.signVal]
    rw [hpt, expect_add_distrib, Fintype.expect_const, hexp0, add_zero]
  have hC_corr : expectInner (fun x => BitString.signVal (f x)) C.eval = 1 := by
    rw [expectInner]
    have hpt : (fun x : BitString 3 => BitString.signVal (f x) * C.eval x) =
        fun x => 1 + BitString.signVal (x 0) :=
      funext fun x => by rw [hC_eval]; dsimp only [f]; cases x 0 <;> simp [BitString.signVal]
    rw [hpt, expect_add_distrib, Fintype.expect_const, hexp0, add_zero]
  have hC_wt : C.weightL1 = 2 := by
    simp only [LinearSum.weightL1, C, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_one]
    norm_num
  have hweak := expectInner_sub_le_of_isLpWitness ENNReal.HolderConjugate.top_one hh C
    (fun i => by
      fin_cases i
      · simpa [C] using hmem1
      · simpa [C] using hmem2) hC_norm.le
  rw [hC_corr, hC_wt] at hweak
  linarith
