/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal
import CslibFrontier.Probability.SmallBias.Fooling

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal`

Concrete closed non-vacuity witnesses for
`Cslib.Circuits.Boolean.Unbounded.MultiShallow`,
`Cslib.Circuits.Boolean.Unbounded.card_filter_not_multiShallow_le`,
`Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_hastad2014`,
`Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal`,
`Cslib.Circuits.Boolean.Unbounded.fools_ac0_of_isKWiseIndependent_linearExp`, and
`Cslib.Circuits.Boolean.Unbounded.isSandwiched_ac0_linearExp`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL
  Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators

/-! ### 1. Concrete witness for `MultiShallow` on a non-trivial 2-function family -/

private def sampleFamily : Fin 2 → BitString 2 → Bool
  | ⟨0, _⟩ => fun x => x 0 && x 1
  | ⟨1, _⟩ => fun x => x 0 || x 1

private theorem sampleFamily_shallow_of_bit (b : Bool) :
    let ρ : PartialAssignment (Fin 2) := Function.update PartialAssignment.empty 0 (some b)
    ∀ i : Fin 2, DecisionTree.complexity (fun y => sampleFamily i (ρ.fill y)) < 2 := by
  intro ρ i
  have h0 : ρ 0 = some b := Function.update_self (0 : Fin 2) (some b) PartialAssignment.empty
  have h1 : ρ 1 = none := by
    change Function.update PartialAssignment.empty (0 : Fin 2) (some b) 1 = none
    rw [Function.update_of_ne (by decide)]
    rfl
  fin_cases i <;> cases b
  · exact (complexity_le_depth (t := .leaf false) fun y => by
      simp [sampleFamily, PartialAssignment.fill_of_eq_some h0]).trans_lt (by decide)
  · exact (complexity_le_depth (t := .node 1 (.leaf false) (.leaf true)) fun y => by
      simp only [sampleFamily, PartialAssignment.fill_of_eq_some h0,
        PartialAssignment.fill_of_eq_none h1, Bool.true_and]
      cases hy1 : y 1 <;> simp [eval_node, hy1]).trans_lt (by decide)
  · exact (complexity_le_depth (t := .node 1 (.leaf false) (.leaf true)) fun y => by
      simp only [sampleFamily, PartialAssignment.fill_of_eq_some h0,
        PartialAssignment.fill_of_eq_none h1, Bool.false_or]
      cases hy1 : y 1 <;> simp [eval_node, hy1]).trans_lt (by decide)
  · exact (complexity_le_depth (t := .leaf true) fun y => by
      simp [sampleFamily, PartialAssignment.fill_of_eq_some h0]).trans_lt (by decide)

example :
    sampleFamily 0 ![true, true] = true ∧ sampleFamily 0 ![true, false] = false ∧
      sampleFamily 1 ![false, true] = true ∧ sampleFamily 1 ![false, false] = false ∧
      MultiShallow 1 2 PartialAssignment.empty sampleFamily := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  let ρ (b : Bool) : PartialAssignment (Fin 2) := Function.update PartialAssignment.empty 0 (some b)
  refine ⟨.node 0 (.leaf (ρ false)) (.leaf (ρ true)), le_rfl, fun x => ?_⟩
  have hT : (DecisionTree.node 0 (.leaf (ρ false)) (.leaf (ρ true))).eval
      (PartialAssignment.empty.fill x) = ρ (x 0) := by
    cases hx0 : x 0 <;> simp [PartialAssignment.fill_empty, hx0]
  rw [hT]
  refine ⟨PartialAssignment.extends_empty _, funext fun j => ?_, sampleFamily_shallow_of_bit (x 0)⟩
  fin_cases j
  · simp [ρ, PartialAssignment.fill]
  · have h1 : ρ (x 0) 1 = none := by
      change Function.update PartialAssignment.empty 0 (some (x 0)) 1 = none
      rw [Function.update_of_ne (by decide)]
      rfl
    simp [PartialAssignment.fill_of_eq_none h1, PartialAssignment.fill_empty]

/-! ### 2. Concrete non-trivial witness for `card_filter_not_multiShallow_le` -/

private def sampleDNFs : Fin 2 → DNF (Fin 715)
  | ⟨0, _⟩ => List.ofFn fun j : Fin 11 =>
      [(⟨2 * j.val, by omega⟩, true), (⟨2 * j.val + 1, by omega⟩, true)]
  | ⟨1, _⟩ => List.ofFn fun j : Fin 3 =>
      [(⟨22 + 2 * j.val, by omega⟩, true), (⟨22 + 2 * j.val + 1, by omega⟩, false)]

private def badRestriction : PartialAssignment (Fin 715) := fun i =>
  if i.val < 22 then if i.val % 2 = 0 then none else some true else some false

private theorem badRestriction_free_eq :
    badRestriction.free =
      (univ : Finset (Fin 11)).image (fun j : Fin 11 => (⟨2 * j.val, by omega⟩ : Fin 715)) := by
  ext i
  simp only [PartialAssignment.mem_free, badRestriction, mem_image, mem_univ, true_and]
  constructor
  · intro hi
    split_ifs at hi with hlt hev
    exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · rintro ⟨j, rfl⟩
    have hlt : 2 * j.val < 22 := by omega
    have hev : (2 * j.val) % 2 = 0 := by omega
    simp only [hlt, hev, ↓reduceIte]

private theorem badRestriction_mem_extensions :
    badRestriction ∈ (PartialAssignment.empty : PartialAssignment (Fin 715)).extensions 11 := by
  refine PartialAssignment.mem_extensions.2 ⟨PartialAssignment.extends_empty _, ?_⟩
  rw [badRestriction_free_eq, card_image_of_injective _ (fun j₁ j₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
    card_univ, Fintype.card_fin]

private theorem sampleDNFs0_eval_badRestriction_false :
    (sampleDNFs 0).eval (badRestriction.fill fun _ => false) = false := by
  rw [Bool.eq_false_iff, ne_eq, DNF.eval_eq_true_iff]
  rintro ⟨t, ht, hteval⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
  have hlit := (Term.eval_eq_true_iff _ _).1 hteval (⟨2 * k.val, by omega⟩, true) List.mem_cons_self
  have hnone : badRestriction ⟨2 * k.val, by omega⟩ = none := by
    have hlt : 2 * k.val < 22 := by omega
    have hev : (2 * k.val) % 2 = 0 := by omega
    simp only [badRestriction, hlt, hev, ↓reduceIte]
  simp only [PartialAssignment.fill_of_eq_none hnone, Bool.false_eq_true] at hlit

private theorem sampleDNFs0_eval_badRestriction_update (j : Fin 11) :
    let v₀ : Fin 715 := ⟨2 * j.val, by omega⟩
    (sampleDNFs 0).eval
      (badRestriction.fill (Function.update (fun _ => false) v₀ true)) = true := by
  intro v₀
  rw [DNF.eval_eq_true_iff]
  refine ⟨[(v₀, true), (⟨2 * j.val + 1, by omega⟩, true)],
    List.mem_ofFn.2 ⟨j, rfl⟩, (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · have hnone : badRestriction v₀ = none := by
      have hlt : 2 * j.val < 22 := by omega
      have hev : (2 * j.val) % 2 = 0 := by omega
      simp only [badRestriction, v₀, hlt, hev, ↓reduceIte]
    simp only [PartialAssignment.fill_of_eq_none hnone, Function.update_self]
  · have hsome : badRestriction ⟨2 * j.val + 1, by omega⟩ = some true := by
      have hlt : 2 * j.val + 1 < 22 := by omega
      have hodd : (2 * j.val + 1) % 2 ≠ 0 := by omega
      simp only [badRestriction, hlt, hodd, ↓reduceIte]
    simp only [PartialAssignment.fill_of_eq_some hsome]

private theorem not_multiShallow_badRestriction :
    ¬ MultiShallow 4 3 badRestriction (fun i x => (sampleDNFs i).eval x) := by
  rintro ⟨T, hTd, hT⟩
  set z₀ : BitString 715 := fun _ => false
  obtain ⟨-, hfill₀, hsh₀⟩ := hT z₀
  obtain ⟨T_leaf, hleaf_comp, hleaf_lt⟩ := (hsh₀ 0).exists_tree
  set σ := T.eval (badRestriction.fill z₀)
  set Q := T.queries (badRestriction.fill z₀) ∪ T_leaf.queries z₀
  have hQcard : #Q < #badRestriction.free := by
    have h1 : #Q ≤ #(T.queries (badRestriction.fill z₀)) + #(T_leaf.queries z₀) :=
      card_union_le _ _
    have h2 := (T.card_queries_le_depth (badRestriction.fill z₀)).trans hTd
    have h3 := (T_leaf.card_queries_le_depth z₀).trans (by omega : T_leaf.depth ≤ 2)
    have hfree11 : #badRestriction.free = 11 :=
      (PartialAssignment.mem_extensions.1 badRestriction_mem_extensions).2
    omega
  obtain ⟨v, hv_free, hv_notQ⟩ := exists_mem_notMem_of_card_lt_card hQcard
  rw [badRestriction_free_eq] at hv_free
  obtain ⟨j, -, rfl⟩ := mem_image.1 hv_free
  set v₀ : Fin 715 := ⟨2 * j.val, by omega⟩
  set z₁ : BitString 715 := Function.update z₀ v₀ true
  have hT_eq : T.eval (badRestriction.fill z₁) = σ :=
    DecisionTree.eval_eq_of_forall_mem_queries T fun i hi => by
      have hiv : i ≠ v₀ := fun h => hv_notQ (mem_union_left _ (h ▸ hi))
      simp only [PartialAssignment.fill, z₁, Function.update_of_ne hiv]
  have hfill₁ : σ.fill z₁ = badRestriction.fill z₁ := by
    obtain ⟨-, hfill, -⟩ := hT z₁
    rwa [hT_eq] at hfill
  have hL_eq : T_leaf.eval z₁ = T_leaf.eval z₀ :=
    DecisionTree.eval_eq_of_forall_mem_queries T_leaf fun i hi => by
      have hiv : i ≠ v₀ := fun h => hv_notQ (mem_union_right _ (h ▸ hi))
      simp only [z₁, Function.update_of_ne hiv]
  have h0 : T_leaf.eval z₀ = false := by
    rw [hleaf_comp z₀, hfill₀]
    exact sampleDNFs0_eval_badRestriction_false
  have h1 : T_leaf.eval z₁ = true := by
    rw [hleaf_comp z₁, hfill₁]
    exact sampleDNFs0_eval_badRestriction_update j
  rw [hL_eq, h0] at h1
  cases h1

-- Multi-round (`a = 2`), width-`2` (`k = 2`, `L = 2 > 0`) witness at `m = 3, M = 2, ℓ = 11,
-- n = 715`: `sampleDNFs 0` has `11` disjoint width-`2` terms, `sampleDNFs 1` has `3` disjoint
-- width-`2` terms, the bad filter is provably nonempty (`badRestriction` fails
-- `(4, 3)`-multi-shallowness), and the failure fraction is at most `8 / 64 = 1 / 8 < 1`.
open scoped Classical in
example :
    0 < #(((PartialAssignment.empty : PartialAssignment (Fin 715)).extensions 11).filter fun ρ =>
        ¬ MultiShallow 4 3 ρ (fun i x => (sampleDNFs i).eval x)) ∧
      64 * #(((PartialAssignment.empty : PartialAssignment (Fin 715)).extensions 11).filter fun ρ =>
          ¬ MultiShallow 4 3 ρ (fun i x => (sampleDNFs i).eval x)) ≤
        8 * #((PartialAssignment.empty : PartialAssignment (Fin 715)).extensions 11) := by
  refine ⟨card_pos.2 ⟨badRestriction, mem_filter.2
    ⟨badRestriction_mem_extensions, not_multiShallow_badRestriction⟩⟩, ?_⟩
  have h := card_filter_not_multiShallow_le (n := 715) (M := 2) (k := 2) (m := 3) (a := 2) (ℓ := 11)
    sampleDNFs PartialAssignment.empty (by omega) (by omega)
    (fun i c hc => by
      fin_cases i <;> (
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
        simp only [List.length_cons, List.length_nil, le_rfl]))
    (fun i c hc => by
      fin_cases i <;>
        (obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
         simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
           List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, Fin.ext_iff]
         omega))
    (by omega)
    (by rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin])
  norm_num at h
  exact h

/-! ### 3. Depth-1 witnesses (`Circuit.oneGate` AND: parity correlation & Tal Fourier tail) -/

/-- Concrete depth-1 parity witness (`n = 272, d = 1, M = 1, r = 2`): correlation `≤ 1 / 4`. -/
example :
    |𝔼 x : BitString 272,
      signVal ((Circuit.oneGate (σ := signature) (.and 2)
          (Fin.castLE (by omega : 2 ≤ 272))).eval interpretation x 0) *
        signVal (Cslib.parity 272 x)| ≤ (1 : ℝ) / 4 := by
  let h2 : 2 ≤ 272 := by omega
  let C : Circuit signature 272 1 := Circuit.oneGate (σ := signature) (.and 2) (Fin.castLE h2)
  have h := abs_expect_signVal_mul_parity_le_hastad2014 (n := 272) (M := 1) (d := 1) (r := 2)
    C le_rfl
    ((C.depthWith_le_depth andOrCost_le_one).trans
      (Circuit.depth_oneGate (σ := signature) (.and 2) (Fin.castLE h2)).le)
    ((card_filter_le _ _).trans (by
      rw [card_univ, Fintype.card_fin]
      exact (Circuit.size_oneGate (σ := signature) (.and 2) (Fin.castLE h2)).le))
    (by decide)
  norm_num at h
  exact h

/-- Concrete depth-1 Tal Fourier tail witness (`n = 1100, d = 1, M = 1, r = 2, t = 1087 < n`):
tail weight above level `1087` is at most `1 / 2`. -/
example :
    ∑ U with 1087 < #U,
      fourierCoeff (fun x : BitString 1100 =>
        signVal ((Circuit.oneGate (σ := signature) (.and 2)
          (Fin.castLE (by omega : 2 ≤ 1100))).eval interpretation x 0)) U ^ 2 ≤ (1 : ℝ) / 2 := by
  let h2 : 2 ≤ 1100 := by omega
  let C : Circuit signature 1100 1 := Circuit.oneGate (σ := signature) (.and 2) (Fin.castLE h2)
  have h := sum_fourierCoeff_sq_le_tal (n := 1100) (M := 1) (d := 1) (r := 2) (t := 1087)
    C le_rfl
    ((C.depthWith_le_depth andOrCost_le_one).trans
      (Circuit.depth_oneGate (σ := signature) (.and 2) (Fin.castLE h2)).le)
    (Circuit.size_oneGate (σ := signature) (.and 2) (Fin.castLE h2)).le (by decide)
  norm_num at h
  exact h

/-! ### 4. Depth-2 OR-of-ANDs witnesses: parity, Tal tail, sub-ambient fooling & sandwiching -/

private def depthTwoOrOfAnds (n : ℕ) (hn : 4 ≤ n) : Circuit signature n 1 where
  size := 3
  program :=
    (((Program.empty : Program signature n 0).gate
        ⟨Op.and 2, fun a : Fin 2 => .input ⟨a.val, by omega⟩⟩).gate
      ⟨Op.and 2, fun a : Fin 2 => .input ⟨a.val + 2, by omega⟩⟩).gate
      ⟨Op.or 2, fun a : Fin 2 => .gate ⟨a.val, by omega⟩⟩
  outputs := fun _ => .gate ⟨2, by omega⟩

private theorem depth_depthTwoOrOfAnds_le (n : ℕ) (hn : 4 ≤ n) :
    (depthTwoOrOfAnds n hn).depth ≤ 2 := by
  rw [Circuit.depth_le_iff]
  intro o
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  simp only [Circuit.outputDepths, Function.comp_apply, depthTwoOrOfAnds,
    Program.wireDepths_gateWire]
  have hd : (((((Program.empty : Program signature n 0).gate
        ⟨Op.and 2, fun a : Fin 2 => Wire.input ⟨a.val, by omega⟩⟩).gate
      ⟨Op.and 2, fun a : Fin 2 => Wire.input ⟨a.val + 2, by omega⟩⟩).gate
      ⟨Op.or 2, fun a : Fin 2 => Wire.gate ⟨a.val, by omega⟩⟩).depths (Fin.last 2)) = 2 := by
    rw [Program.depths_gate_last]
    rfl
  exact hd.le

/-- Concrete depth-2 (`3`-gate OR-of-ANDs `(x 0 && x 1) || (x 2 && x 3)`) witnesses across all four
circuit-level theorems: truth-table checks, parity correlation (`n = 277440`), Tal Fourier tail
(`n = 1294800, t = 1294719 < n`), and strictly sub-ambient (`K < K + 1 = n`), strictly non-uniform
(`¬ IsKWiseIndependent (K + 1) (evenParityGen K).outputDist`) linear-exponent fooling and
sandwiching (`d = 2, q = 2, K = (65536 * 2) ^ 22`). -/
example :
    let K := (65536 * 2) ^ (4 * 2 + 14)
    have h4K : 4 ≤ K + 1 :=
      Nat.succ_le_succ ((by omega : 3 ≤ 65536 * 2).trans (Nat.le_self_pow (by omega) _))
    (depthTwoOrOfAnds 4 le_rfl).eval interpretation ![true, true, false, false] 0 = true ∧
      (depthTwoOrOfAnds 4 le_rfl).eval interpretation ![false, false, true, true] 0 = true ∧
      (depthTwoOrOfAnds 4 le_rfl).eval interpretation ![true, false, true, false] 0 = false ∧
      |𝔼 x : BitString 277440,
        signVal ((depthTwoOrOfAnds 277440 (by omega)).eval interpretation x 0) *
          signVal (Cslib.parity 277440 x)| ≤ (1 : ℝ) / 2 ∧
      (∑ U with 1294719 < #U,
        fourierCoeff (fun x : BitString 1294800 =>
          signVal ((depthTwoOrOfAnds 1294800 (by omega)).eval interpretation x 0)) U ^ 2 ≤
          (1 : ℝ) / 2) ∧
      K < K + 1 ∧ ¬ IsKWiseIndependent (K + 1) (evenParityGen K).outputDist ∧
      Fools (evenParityGen K).outputDist (1 / (4 : ℝ))
        (fun x => bitVal ℝ ((depthTwoOrOfAnds (K + 1) h4K).eval interpretation x 0)) ∧
      IsSandwiched K (1 / (4 : ℝ))
        (fun x => bitVal ℝ ((depthTwoOrOfAnds (K + 1) h4K).eval interpretation x 0)) := by
  dsimp only
  have hfan (n : ℕ) (hn : 4 ≤ n) : (depthTwoOrOfAnds n hn).FanInAtMost 3 :=
    ⟨⟨⟨trivial, show 2 ≤ 3 by omega⟩, show 2 ≤ 3 by omega⟩, show 2 ≤ 3 by omega⟩
  set K := (65536 * 2) ^ (4 * 2 + 14)
  have h4K : 4 ≤ K + 1 :=
    Nat.succ_le_succ ((by omega : 3 ≤ 65536 * 2).trans (Nat.le_self_pow (by omega) _))
  have hnotk : ¬ IsKWiseIndependent (K + 1) (evenParityGen K).outputDist := fun h => by
    have h' := h univ univ_nonempty (by rw [card_univ, Fintype.card_fin])
    rw [Crypto.PRG.Generator.outputDist, bias_uniformOfFintype_map] at h'
    have hchi (s : BitString K) : chi ℝ univ (evenParityGen K s) = 1 := by
      rw [chi_eq_signVal_parityOn]
      change signVal (parity (K + 1) (evenParityGen K s)) = 1
      rw [parity_evenParityGen, signVal_false]
    rw [expect_congr rfl fun s _ => hchi s, Fintype.expect_const (1 : ℝ), abs_one] at h'
    norm_num at h'
  refine ⟨by decide, by decide, by decide, ?_, ?_, Nat.lt_succ_self K, hnotk, ?_, ?_⟩
  · have h := abs_expect_signVal_mul_parity_le_hastad2014 (n := 277440) (M := 3) (d := 2) (r := 2)
      (depthTwoOrOfAnds 277440 (by omega)) (by omega)
      (((depthTwoOrOfAnds 277440 (by omega)).depthWith_le_depth andOrCost_le_one).trans
        (depth_depthTwoOrOfAnds_le 277440 (by omega)))
      ((card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _)))
      (by decide)
    norm_num at h
    exact h
  · have h := sum_fourierCoeff_sq_le_tal (n := 1294800) (M := 3) (d := 2) (r := 3) (t := 1294719)
      (depthTwoOrOfAnds 1294800 (by omega)) (by omega)
      (((depthTwoOrOfAnds 1294800 (by omega)).depthWith_le_depth andOrCost_le_one).trans
        (depth_depthTwoOrOfAnds_le 1294800 (by omega)))
      le_rfl (by decide)
    norm_num at h
    exact h
  · have h := fools_ac0_of_isKWiseIndependent_linearExp (n := K + 1) (d := 2) (q := 2) (k := K)
      (by omega) (depthTwoOrOfAnds (K + 1) h4K) (hfan (K + 1) h4K) (show 3 ≤ 2 ^ 2 by omega)
      (depth_depthTwoOrOfAnds_le (K + 1) h4K) le_rfl (isKWiseIndependent_outputDist_evenParityGen K)
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  · have h := isSandwiched_ac0_linearExp (n := K + 1) (d := 2) (q := 2) (by omega)
      (depthTwoOrOfAnds (K + 1) h4K) (hfan (K + 1) h4K) (show 3 ≤ 2 ^ 2 by omega)
      (depth_depthTwoOrOfAnds_le (K + 1) h4K)
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-! ### 5. Depth-0 boundary witness (`d = 0`, 0-gate input-wire circuit) -/

/-- Concrete depth-0 (`d = 0, q = 2`) strictly sub-ambient fooling witness on a 0-gate input-wire
circuit, exercising the `d = 0` boundary. -/
example :
    let K := (65536 * 2) ^ (4 * 0 + 14)
    Fools (evenParityGen K).outputDist (1 / (4 : ℝ))
      (fun x => bitVal ℝ ((Circuit.wiring signature
        (fun _ : Fin 1 => ⟨0, Nat.zero_lt_succ K⟩)).eval interpretation x 0)) := by
  dsimp only
  set K := (65536 * 2) ^ (4 * 0 + 14)
  let C0 : Circuit signature (K + 1) 1 :=
    Circuit.wiring signature (fun _ : Fin 1 => ⟨0, Nat.zero_lt_succ K⟩)
  have h := fools_ac0_of_isKWiseIndependent_linearExp (n := K + 1) (d := 0) (q := 2) (k := K)
    (by omega) C0 trivial (show 0 ≤ 2 ^ 2 by omega)
    ((Circuit.depth_le_iff C0).2 fun o => by
      have ho : o = 0 := Subsingleton.elim o 0
      subst ho
      rfl)
    le_rfl (isKWiseIndependent_outputDist_evenParityGen K)
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-! ### 6. Optimal-threshold `d = 2` witnesses beyond `M = 2 ^ √n` and at `t = O(log M)` -/

/-- Optimal-threshold `d = 2` witnesses confirming elimination of the `+ 2 * log₂ M` prefactor:
(1) for `M = 2 ^ 1000000`, `n = 46240000000 < (log₂ M) ^ 2` (so `M > 2 ^ √n`), `r = 2`,
`abs_expect_signVal_mul_parity_le_hastad2014` gives parity correlation `≤ 1 / 2`;
(2) for `M = 2 ^ 1000000`, `r = 3`, `t = 277439999999` (`t + 1 = O(log₂ M) < (log₂ M) ^ 2`),
`sum_fourierCoeff_sq_le_tal` gives Fourier tail weight `≤ 1 / 2`. -/
example :
    let L := 1000000
    46240000000 < L ^ 2 ∧
      277439999999 + 1 < L ^ 2 ∧
      |𝔼 x : BitString 46240000000,
        signVal ((depthTwoOrOfAnds 46240000000 (by omega)).eval interpretation x 0) *
          signVal (Cslib.parity 46240000000 x)| ≤ (1 : ℝ) / 2 ∧
      ∑ U with 277439999999 < #U,
        fourierCoeff (fun x : BitString 277440000000 =>
          signVal ((depthTwoOrOfAnds 277440000000 (by omega)).eval interpretation x 0)) U ^ 2 ≤
          (1 : ℝ) / 2 := by
  dsimp only
  have hpow3 (k : ℕ) (hk : 2 ≤ k) : 3 ≤ 2 ^ k :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.two_pos hk)
  have h3le : 3 ≤ 2 ^ 1000000 := hpow3 1000000 (by omega)
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h := abs_expect_signVal_mul_parity_le_hastad2014 (n := 46240000000) (M := 2 ^ 1000000)
      (d := 2) (r := 2) (depthTwoOrOfAnds 46240000000 (by omega)) (by omega)
      (((depthTwoOrOfAnds 46240000000 (by omega)).depthWith_le_depth andOrCost_le_one).trans
        (depth_depthTwoOrOfAnds_le 46240000000 (by omega)))
      (((card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))).trans h3le)
      (by rw [Nat.clog_pow 2 1000000 Nat.one_lt_two]; norm_num)
    norm_num at h
    exact h
  · have h := sum_fourierCoeff_sq_le_tal (n := 277440000000) (M := 2 ^ 1000000) (d := 2) (r := 3)
      (t := 277439999999) (depthTwoOrOfAnds 277440000000 (by omega)) (by omega)
      (((depthTwoOrOfAnds 277440000000 (by omega)).depthWith_le_depth andOrCost_le_one).trans
        (depth_depthTwoOrOfAnds_le 277440000000 (by omega)))
      h3le (by rw [Nat.clog_pow 2 1000000 Nat.one_lt_two]; norm_num)
    norm_num at h
    exact h

end CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal
