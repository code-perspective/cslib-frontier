/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevAverage
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSharp
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSignCoherent
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocks
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocksLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoInputs
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
import CslibFrontier.Foundations.Combinatorics.ApproximateMajority
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Weighted threshold circuit, LTF, depth-two, and Andreev tests

Concrete witnesses for weighted threshold semantics (nullary gates, repeated-wire cancellation,
free-input counterexample), LTF ties/ranks/forcing, depth-two top-input XOR, sign coherence,
corner cutting, and concrete Andreev circuits (`andreevCircuit`, `andreevWindowedCircuit`,
`andreevSharpCircuit`, `andreevTwoBlocksCircuit`, and `andreevOneOne`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WeightedThreshold

open Cslib Cslib.Circuits Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Combinatorics Finset

/-! ### Core weighted-threshold semantics and LTF boundaries -/

example (x₀ : Fin 0 → Bool) (x₁ : Fin 1 → Bool) :
    interpretation ⟨0, Fin.elim0, 0⟩ x₀ = true ∧
    interpretation ⟨0, Fin.elim0, 1⟩ x₀ = false ∧
    interpretation ⟨1, fun _ => 0, 0⟩ x₁ = true ∧
    interpretation ⟨1, fun _ => -1, 0⟩ x₁ = !x₁ 0 :=
  ⟨by norm_num [interpretation], by norm_num [interpretation],
   by norm_num [interpretation], by cases hx : x₁ 0 <;> norm_num [interpretation, hx]⟩

private def cancelLine : Line signature 1 0 := ⟨⟨2, ![3, -3], 0⟩, fun _ => .input 0⟩
private def cancelled : Program signature 1 1 := Program.empty.gate cancelLine
private def repeated : Line signature 1 0 := ⟨⟨2, ![1, 2], 3⟩, fun _ => .input 0⟩

example (x : Fin 1 → Bool) :
    lineWeight cancelLine (.input 0) = 0 ∧
    inputGates cancelled = ∅ ∧
    cancelled.eval interpretation x 0 = true ∧
    lineWeight repeated (.input 0) = 3 ∧
    repeated.eval interpretation x Fin.elim0 = x 0 := by
  have hcancel (gate input : Fin 1) : inputWeight cancelled gate input = 0 := by
    fin_cases gate; fin_cases input
    change lineWeight ((Program.empty.gate cancelLine).lines (Fin.last 0)) (.input 0) = 0
    rw [Program.lines_gate_last]
    dsimp only [lineWeight, Line.mapWires, cancelLine]
    norm_num [Fin.sum_univ_two]
  refine ⟨by dsimp only [lineWeight, cancelLine]; norm_num [Fin.sum_univ_two],
    by ext gate; simp [hcancel], ?_,
    by dsimp only [lineWeight, repeated]; norm_num [Fin.sum_univ_two],
    by cases hx : x 0 <;>
        dsimp only [repeated, Line.eval, interpretation, Function.comp_apply, Wire.elim] <;>
        norm_num [Fin.sum_univ_two, hx]⟩
  change (Program.empty.gate cancelLine).eval interpretation x (Fin.last 0) = true
  rw [Program.eval_gate_last]
  dsimp only [Line.eval, interpretation, cancelLine, Function.comp_apply, Wire.elim]
  norm_num [Fin.sum_univ_two]

/-- Free original-input output counterexample without the gate-output premise. -/
example : ∃ x y : Fin 1 → Bool,
    transcript (Circuit.id signature 1).program x =
      transcript (Circuit.id signature 1).program y ∧
    (Circuit.id signature 1).eval interpretation x ≠
      (Circuit.id signature 1).eval interpretation y := by
  refine ⟨fun _ => false, fun _ => true, funext fun gate => gate.val.elim0,
    fun h => Bool.false_ne_true (congrFun h 0)⟩

/-- LTF ties are accepted, opposite nonzero coefficients share rank, and zero weight is excluded. -/
example :
    let a : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
    ltfEval a 0 (fun _ => true) = true ∧
      ltfWeightRank a 0 = 2 ∧ ltfWeightRank a 1 = 2 ∧ (2 : Fin 3) ∉ ltfSupport a := by
  norm_num [ltfEval, ltfWeightRank, ltfSupport, Fin.sum_univ_succ, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton]

private theorem ltfEval_or (w : Fin 2 → Bool) :
    ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1 w = (w 0 || w 1) := by
  cases h₀ : w 0 <;> cases h₁ : w 1 <;> norm_num [ltfEval, Fin.sum_univ_two, h₀, h₁]

private theorem ltfEval_zero_weight (w : Fin 2 → Bool) :
    ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1 w = w 0 := by
  cases h : w 0 <;> norm_num [ltfEval, Fin.sum_univ_two, h]

example :
    ForcedToConst (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => true) ∧
    ¬ ForcedToConst (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => false) ∧
    ForcedToAtMostOne (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => false) ∧
    ¬ ForcedToAtMostOne (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) univ (fun _ => false) := by
  simp only [funext ltfEval_or, ForcedToAtMostOne, ForcedToConst, restrictUpdate]
  decide

example :
    ForcedToConst (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      {1} (fun _ => false) ∧
    ForcedToAtMostOne (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      univ (fun _ => false) ∧
    ¬ ForcedToConst (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      univ (fun _ => false) := by
  simp only [funext ltfEval_zero_weight, ForcedToAtMostOne, ForcedToConst, restrictUpdate]
  decide

/-! ### Depth-two top-input circuits, sign coherence, and corner cutting -/

private noncomputable def xorCircuit : Circuit signature 2 1 :=
  depthTwoInputs (G := 1) (fun _ => ⟨2, fun _ => 1, 2⟩) (fun _ => id) (fun _ => -2) (fun _ => 1) 1

example (x : Fin 2 → Bool) : xorCircuit.eval interpretation x 0 = (x 0 ^^ x 1) := by
  rw [xorCircuit, eval_depthTwoInputs]
  simp only [interpretation, Fin.sum_univ_two, Fin.sum_univ_one, id_eq]
  cases x 0 <;> cases x 1 <;> norm_num

example : argWeight (n := 1) ⟨2, ![1, 2], 0⟩ (fun _ => 0) 0 = 3 := by
  simp only [argWeight, lineWeight, inputLine]
  change ∑ a : Fin 2, ![(1 : ℝ), 2] a = 3
  simp [Fin.sum_univ_two]
  norm_num

/-- Mixed signs inside one block fail `IsSignCoherent`; `CubeSplits` holds and fails on corners. -/
example :
    ¬ IsSignCoherent (n := 2) (b := 1) (m := 2) (fun _ t => t) ![1, -1] ∧
    CubeSplits (m := 2) (fun _ s => (s : ℝ)) (3 / 2) ![0, 1] ∧
    CubeSplits (m := 2) (fun _ s => -(s : ℝ)) (-1 / 2) ![0, 0] ∧
    ¬ CubeSplits (m := 2) (fun _ s => -(s : ℝ)) (-1 / 2) ![1, 1] := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · rcases h 0 with h | h
    · have := h 1; norm_num at this
    · have := h 0; norm_num at this
  · rw [cubeSplits_iff]
    exact ⟨![false, false], ![true, true], by simp [Fin.sum_univ_two]; norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  · rw [cubeSplits_iff]
    exact ⟨![true, true], ![false, false], by simp [Fin.sum_univ_two]; norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  · rw [cubeSplits_iff]
    rintro ⟨-, z', -, h⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one] at h
    push_cast at h
    have h₀ : (0 : ℝ) ≤ (z' 0).toNat := Nat.cast_nonneg _
    have h₁ : (0 : ℝ) ≤ (z' 1).toNat := Nat.cast_nonneg _
    linarith

example :
    CutsCorner (fun i j => decide (1 ≤ i ∧ 1 ≤ j)) 0 0 ∧
    ¬ CutsCorner (fun i _ => decide (1 ≤ i)) 0 0 ∧
    CutsCorner (fun i j => decide (3 ≤ i + j)) 1 1 ∧
    strictMajority 2 ![true, false] = false ∧
    ¬ 2 < 2 * #{i | ![true, false] i = false} := by decide

/-! ### Concrete Andreev circuit constructions and evaluations -/

example :
    ((Boolean.Threshold.parityCircuit 2).mapOp ofThreshold).size = 4 ∧
    ((Boolean.Threshold.parityCircuit 2).mapOp ofThreshold).eval interpretation
      ![true, false] 0 = true ∧
    (andreevCircuit 2 2).size = 49 ∧
    (andreevCircuit 2 2).eval interpretation
      (fun i => decide (i = 1 ∨ i = 2 ∨ i = 4)) 0 = true ∧
    (andreevCircuit 2 2).eval interpretation
      (fun i => decide (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5)) 0 = false ∧
    (andreevSharpCircuit 2 2).size = 35 ∧
    (andreevSharpCircuit 3 2).size = 88 ∧
    (andreevSharpCircuit 4 4).size = 375 ∧
    (andreevTwoBlocksCircuit 4).size = 13 ∧
    (andreevTwoBlocksCircuit 8).size < (andreevSharpCircuit 2 8).size ∧
    andreevSharpThreshold 4 4 (.inr (.inl ⟨53, by decide⟩)) = 54 ∧
    andreevSharpRange 4 4 = 54 := by
  refine ⟨by decide, by
      calc _ = (Boolean.Threshold.parityCircuit 2).eval Boolean.Threshold.interpretation
            ![true, false] 0 := congrFun (Circuit.eval_mapOp _ _) 0
        _ = true := by decide,
    size_andreevCircuit_two_two,
    by rw [eval_andreevCircuit_eq_evalInt]; exact andreevCircuitEvalInt_two_two_mixed.1,
    by rw [eval_andreevCircuit_eq_evalInt]; exact andreevCircuitEvalInt_two_two_mixed.2,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevTwoBlocksCircuit],
    by rw [size_andreevTwoBlocksCircuit, size_andreevSharpCircuit]; decide,
    by decide, by decide⟩

example : andreevSharpTopTable 2 6 (Pi.single 0 true) = 24 := by
  have h : BitString.IsSingle (Pi.single (0 : Fin 2) true) := ⟨0, rfl⟩
  have h0 : (Pi.single (0 : Fin 2) true : BitString 2) ≠ 0 := by decide
  simp [andreevSharpTopTable, h, h0, andreevSharpAmp]

example :
    (andreevWindowedCircuit 2 2 1 4).size = 33 ∧
    (andreevWindowedCircuit 2 2 1 4).eval interpretation
      (fun i => decide (i = 1 ∨ i = 4)) 0 = true ∧
    (andreevWindowedCircuit 2 2 1 4).eval interpretation
      (fun i => decide (i = 1 ∨ i = 4 ∨ i = 5)) 0 = false ∧
    2 * #{w : BitString (2 ^ 2 + 2 * 2) |
      (andreevWindowedCircuit 2 2 1 5).eval interpretation w 0 =
        Boolean.andreev 2 2 w} = 384 := by
  have hin (w : BitString (2 ^ 2 + 2 * 2)) : andreevInWindow 2 2 1 5 w := by
    intro S hS τ
    have hcard : #S ≤ 1 :=
      (Finset.card_le_card ((mem_andreevPrefixSubsets S).mp hS)).trans
        (by rw [card_andreevPrefixCoords (by decide : 1 ≤ 2)])
    have hX := andreevTableScore_bounds 2 2 S w
    have ht := andreevBlockSum_bounds 2 2 S w
    cases τ <;>
      simp only [andreevWindowLower, andreevWindowCenter, andreevStairForm, ↓reduceIte,
        Bool.false_eq_true, Nat.cast_mul, Nat.cast_ofNat] <;>
      omega
  refine ⟨by rw [size_andreevWindowedCircuit (by decide)]; rfl,
    by rw [eval_andreevWindowedCircuit_eq_evalInt]; decide,
    by rw [eval_andreevWindowedCircuit_eq_evalInt]; decide, by
      simp_rw [fun w => eval_andreevWindowedCircuit_eq_subcubeEval_of_inWindow (hin w) 0]
      exact (two_mul_card_andreevSubcubeEval_eq_andreev (by decide) 2).trans (by decide)⟩

/-- Concrete sign-coherent depth-two circuit for `andreev 1 1` with two bottom gates. -/
private noncomputable def andreevOneOne : Circuit signature (2 ^ 1 + 1 * 1) 1 :=
  depthTwoInputs (G := 2) (fun j => ⟨2, ![![1, 1], ![1, -1]] j, ![2, 1] j⟩)
    (fun j => ![![1, 2], ![0, 2]] j) ![1, 1] 0 1

example :
    andreevOneOne.Computes interpretation (single (Boolean.andreev 1 1)) ∧
      (∀ k ∈ outputBottomGates andreevOneOne 0,
        IsSignCoherent (Boolean.andreevBlockVar 1 1) (inputWeight andreevOneOne.program k)) := by
  have h11 (x : BitString (2 ^ 1 + 1 * 1)) :
      Boolean.andreev 1 1 x = if x 2 then x 1 else x 0 := by
    rw [andreev_eq_table_parities]
    have hp : andreevParities 1 1 x = fun _ => x 2 := by
      funext j
      fin_cases j
      have huniv : (univ : Finset (Fin 1)) = {0} := rfl
      simp only [andreevParities, parity, huniv, parityOn_singleton]
      rfl
    rw [hp]
    cases x 2 <;> rfl
  refine ⟨fun x => funext fun o => ?_, ?_⟩
  · fin_cases o
    change andreevOneOne.eval interpretation x 0 = Boolean.andreev 1 1 x
    rw [andreevOneOne, eval_depthTwoInputs, h11]
    simp only [interpretation, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    have key (a b c : Bool) :
        decide ((1 : ℝ) ≤ 1 * ((decide ((2 : ℝ) ≤ 1 * (b.toNat : ℝ) + 1 * (c.toNat : ℝ))).toNat : ℝ)
          + 1 * ((decide ((1 : ℝ) ≤ 1 * (a.toNat : ℝ) + -1 * (c.toNat : ℝ))).toNat : ℝ)) =
          if c = true then b else a := by
      cases a <;> cases b <;> cases c <;> norm_num
    exact key (x 0) (x 1) (x 2)
  · obtain ⟨top, htop⟩ : ∃ top, andreevOneOne.outputs 0 = .gate top := ⟨_, rfl⟩
    intro k hk
    rw [outputBottomGates_of_gate htop] at hk
    refine isSignCoherent_inputWeight_depthTwoInputs _ _ _ _ _ (fun j i => ?_) htop hk
    rcases le_total 0 (argWeight _ _ (Boolean.andreevBlockVar 1 1 i 0)) with h | h
    · exact Or.inl fun t => by fin_cases t; exact h
    · exact Or.inr fun t => by fin_cases t; exact h

/-- Shared bottom gate `x 0 + x 1 + x 2 ≥ 2` on four inputs. -/
private abbrev sharedSplitBottom : Line signature 4 0 :=
  ⟨⟨3, ![1, 1, 1], 2⟩, ![.input 0, .input 1, .input 2]⟩

/-- Three-gate program for a two-output depth-two circuit sharing `sharedSplitBottom`. -/
private def sharedSplitProg : Program signature 4 3 :=
  ((Program.empty.gate sharedSplitBottom).gate
    (⟨⟨2, ![1, 1], 2⟩, ![.gate 0, .input 3]⟩ : Line signature 4 1)).gate
    (⟨⟨2, ![-1, 1], 0⟩, ![.gate 0, .input 3]⟩ : Line signature 4 2)

/-- Two-output depth-two circuit sharing one bottom gate on inputs `0, 1, 2`. -/
private abbrev sharedSplitCircuit : Circuit signature 4 2 :=
  ⟨sharedSplitProg, ![.gate 1, .gate 2]⟩

private theorem sharedSplitCircuit_depth_le : sharedSplitCircuit.depth ≤ 2 := by
  have hd0 : (Program.empty.gate sharedSplitBottom).depths (Fin.last 0) ≤ 1 :=
    (Program.depths_gate_last _ _).trans_le ((Line.depth_le_add_one_iff _ _).mpr fun j => by
      fin_cases j <;> rfl)
  refine (Circuit.depth_le_iff _).mpr fun o => ?_
  fin_cases o
  · change sharedSplitProg.depths (Fin.castSucc (Fin.last 1)) ≤ 2
    rw [sharedSplitProg, Program.depths_gate_castSucc, Program.depths_gate_last,
      Line.depth_le_add_one_iff]
    exact fun j => by fin_cases j <;> [exact hd0; exact Nat.zero_le _]
  · change sharedSplitProg.depths (Fin.last 2) ≤ 2
    rw [sharedSplitProg, Program.depths_gate_last, Line.depth_le_add_one_iff]
    exact fun j => by
      fin_cases j <;>
        [exact (Program.depths_gate_castSucc _ _ (Fin.last 0)).trans_le hd0; exact Nat.zero_le _]

private theorem sharedSplitCircuit_bottomGates :
    circuitBottomGates sharedSplitCircuit = {0} := by
  rw [circuitBottomGates_eq_biUnion]
  have hg (o : Fin 2) : outputBottomGates sharedSplitCircuit o = {0} := by
    fin_cases o
    · rw [outputBottomGates_of_gate (top := (1 : Fin 3)) rfl]
      ext j
      rw [mem_gateSupport, mem_singleton]
      change gateWeight sharedSplitProg (Fin.castSucc (Fin.last 1)) j ≠ 0 ↔ j = 0
      rw [gateWeight, sharedSplitProg, Program.lines_gate_castSucc, Program.lines_gate_last,
        lineWeight, sum_filter]
      change (∑ a : Fin 2, _) ≠ 0 ↔ j = 0
      rw [Fin.sum_univ_two]
      fin_cases j <;> simp [Line.mapWires, Wire.Renaming.castSucc, Wire.Renaming.apply]
    · rw [outputBottomGates_of_gate (top := (2 : Fin 3)) rfl]
      ext j
      rw [mem_gateSupport, mem_singleton]
      change gateWeight sharedSplitProg (Fin.last 2) j ≠ 0 ↔ j = 0
      rw [gateWeight, sharedSplitProg, Program.lines_gate_last, lineWeight, sum_filter]
      change (∑ a : Fin 2, _) ≠ 0 ↔ j = 0
      rw [Fin.sum_univ_two]
      fin_cases j <;> simp [Line.mapWires, Wire.Renaming.castSucc, Wire.Renaming.apply]
  ext k
  simp [hg]

private theorem sharedSplitBottom_eval (x : Fin 4 → Bool) :
    (Program.empty.gate sharedSplitBottom).eval interpretation x (Fin.last 0) =
      decide ((2 : ℝ) ≤ (x 0).toNat + (x 1).toNat + (x 2).toNat) := by
  rw [Program.eval_gate_last, Line.eval, interpretation, decide_eq_decide, Fin.sum_univ_three]
  simp only [Function.comp_apply, Wire.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]

private theorem sharedSplitCircuit_ltf (x : Fin 4 → Bool) :
    ltfEval (inputWeight sharedSplitCircuit.program 0)
        (sharedSplitCircuit.program.lines 0).op.threshold x =
      decide ((2 : ℝ) ≤ (x 0).toNat + (x 1).toNat + (x 2).toNat) := by
  have hd0 : sharedSplitProg.depths (0 : Fin 3) ≤ 1 := by
    change sharedSplitProg.depths (Fin.castSucc (Fin.castSucc (Fin.last 0))) ≤ 1
    rw [sharedSplitProg, Program.depths_gate_castSucc, Program.depths_gate_castSucc,
      Program.depths_gate_last, Line.depth_le_add_one_iff]
    exact fun j => by fin_cases j <;> rfl
  rw [← eval_eq_ltfEval_inputWeight_of_depths_le_one sharedSplitCircuit.program x hd0]
  change sharedSplitProg.eval interpretation x (Fin.castSucc (Fin.castSucc (Fin.last 0))) = _
  simpa only [sharedSplitProg, Program.eval_gate_castSucc] using sharedSplitBottom_eval x

/-- External-module non-vacuity and separation witness for `card_image_eval_embedUpdate_vector_le`:
a two-output depth-two circuit with one shared splitting bottom gate on two live inputs yields
shared bound `75 < 225 < 256` while realizing at least two distinct restricted vector functions. -/
example :
    let emb : Fin 2 → Fin 4 := Fin.castLE (by decide)
    let img := (univ : Finset (Fin 4 → Bool)).image fun w u =>
      sharedSplitCircuit.eval interpretation (embedUpdate emb w u)
    2 ≤ #img ∧ #img ≤ 75 ∧
      (#(circuitBottomGates sharedSplitCircuit)).choose 1 * (2 ^ #(univ.image emb) - 1) ^ 1 *
        (2 ^ #(univ.image emb) + 1) ^ 2 = 75 ∧
      75 < ((#(circuitBottomGates sharedSplitCircuit)).choose 1 * (2 ^ #(univ.image emb) - 1) ^ 1 *
        (2 ^ #(univ.image emb) + 1)) ^ 2 := by
  intro emb img
  have himg : #(univ.image emb) = 2 := by
    rw [card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin]
  have hsplit (w : Fin 4 → Bool) :
      circuitBottomUnforcedConstCount sharedSplitCircuit (univ.image emb) w = 1 := by
    rw [circuitBottomUnforcedConstCount, sharedSplitCircuit_bottomGates, filter_singleton]
    have hnf : ¬ ForcedToConst (ltfEval (inputWeight sharedSplitCircuit.program 0)
        (sharedSplitCircuit.program.lines 0).op.threshold) (univ.image emb) w := by
      rintro ⟨b, hb⟩
      have hlo := hb (fun _ => false)
      have hhi := hb (fun _ => true)
      rw [sharedSplitCircuit_ltf] at hlo hhi
      cases hw2 : w 2 <;> simp [restrictUpdate, emb, hw2] at hlo hhi <;>
        norm_num at hlo hhi <;> cases b <;> simp_all
    simp [hnf]
  have hle := card_image_eval_embedUpdate_vector_le sharedSplitCircuit
    sharedSplitCircuit_depth_le emb univ 1 fun w _ => hsplit w
  have hbound : (#(circuitBottomGates sharedSplitCircuit)).choose 1 *
      (2 ^ #(univ.image emb) - 1) ^ 1 * (2 ^ #(univ.image emb) + 1) ^ 2 = 75 := by
    rw [sharedSplitCircuit_bottomGates, card_singleton, himg]
    norm_num
  have hne :
      (fun u => sharedSplitCircuit.eval interpretation (embedUpdate emb (fun _ => false) u)) ≠
      fun u => sharedSplitCircuit.eval interpretation (embedUpdate emb (fun _ => true) u) := by
    intro h
    have hpt := congrFun (congrFun h fun _ => true) 0
    have hev (w : Fin 4 → Bool) :
        sharedSplitCircuit.eval interpretation (embedUpdate emb w fun _ => true) 0 =
        decide ((2 : ℝ) ≤ (decide ((2 : ℝ) ≤ 1 + 1 + (w 2).toNat)).toNat + (w 3).toNat) := by
      have hemb : embedUpdate emb w (fun _ => true) = ![true, true, w 2, w 3] := by
        funext i
        fin_cases i <;>
          [exact embedUpdate_emb (Fin.castLE_injective _) w _ 0;
           exact embedUpdate_emb (Fin.castLE_injective _) w _ 1;
           exact embedUpdate_of_notMem w _ (by decide);
           exact embedUpdate_of_notMem w _ (by decide)]
      change sharedSplitProg.eval interpretation _ (Fin.castSucc (Fin.last 1)) = _
      rw [hemb, sharedSplitProg, Program.eval_gate_castSucc, Program.eval_gate_last,
        Line.eval, interpretation, decide_eq_decide, Fin.sum_univ_two]
      dsimp only [Function.comp_apply, Wire.elim, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (2 : ℝ) ≤ 1 * ((Program.empty.gate _).eval interpretation _ (Fin.last 0)).toNat +
        1 * (w 3).toNat ↔ _
      rw [sharedSplitBottom_eval, one_mul, one_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Bool.toNat_true, Nat.cast_one]
    rw [hev, hev] at hpt
    norm_num at hpt
  have htwo : 2 ≤ #img :=
    (card_pair hne).symm.le.trans (card_le_card fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_singleton.mp hx ▸ mem_image_of_mem _ (mem_univ _))
  refine ⟨htwo, hle.trans_eq hbound, hbound, ?_⟩
  rw [sharedSplitCircuit_bottomGates, card_singleton, himg]
  norm_num

/-- Positive-denominator regression witnesses (`#12650`): exact tightness of
`card_mem_blockLiveSet_le` on nonempty `Fin 2`, a strictly non-trivial (`2 * exp (-1) < 1`, beating
the `2 ^ 4` universe size) positive-tail witness for `card_filter_le_abs_andreevBlockSum_sub_half`,
and exact evaluation of `andreevCubeSplitBound` at both `b = 0` and `b = 4, G = 0`. -/
example :
    #{σ : Fin 1 → Fin 2 | (0 : Fin 2) ∈ LittlewoodOfford.blockLiveSet (fun _ t => t) σ} = 1 ∧
    (0 : ℝ) < #{w : BitString (2 ^ 1 + 1 * 2) |
      (1 : ℝ) ≤ |(andreevBlockSum 1 2 {0} w : ℝ) - (#({0} : Finset (Fin 1)) * 2 : ℝ) / 2|} ∧
    (#{w : BitString (2 ^ 1 + 1 * 2) |
      (1 : ℝ) ≤ |(andreevBlockSum 1 2 {0} w : ℝ) - (#({0} : Finset (Fin 1)) * 2 : ℝ) / 2|} : ℝ) <
      2 ^ (2 ^ 1 + 1 * 2) ∧
    andreevCubeSplitBound 0 0 = 0 ∧
    andreevCubeSplitBound 4 0 = 11 / 4 := by
  refine ⟨?_, ?_, ?_, by simp [andreevCubeSplitBound], ?_⟩
  · have hle : (#{σ : Fin 1 → Fin 2 |
        (0 : Fin 2) ∈ LittlewoodOfford.blockLiveSet (fun (_ : Fin 1) (t : Fin 2) => t) σ} : ℝ) ≤
        1 := by
      simpa using LittlewoodOfford.card_mem_blockLiveSet_le (fun (_ : Fin 1) (t : Fin 2) => t)
        (fun j₁ _ j₂ _ h => ⟨Subsingleton.elim j₁ j₂, h⟩) (0 : Fin 2)
    have hmem : (fun _ : Fin 1 => (0 : Fin 2)) ∈
        ({σ : Fin 1 → Fin 2 |
          (0 : Fin 2) ∈ LittlewoodOfford.blockLiveSet (fun (_ : Fin 1) (t : Fin 2) => t) σ} :
          Finset _) := by
      simp [LittlewoodOfford.blockLiveSet]
    exact le_antisymm (by exact_mod_cast hle) (Finset.card_pos.mpr ⟨_, hmem⟩)
  · exact_mod_cast Finset.card_pos.mpr ⟨fun _ => false, by simp [andreevBlockSum]⟩
  · have htail := card_filter_le_abs_andreevBlockSum_sub_half 1 2 {0}
      (Finset.singleton_nonempty 0) Nat.two_pos (t := 1) zero_le_one
    have h2exp : 2 * Real.exp (-(2 * (1 : ℝ) ^ 2 / (#({0} : Finset (Fin 1)) * (2 : ℕ)))) < 1 := by
      rw [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]
      norm_num only
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1), one_mul]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpos : (0 : ℝ) < 2 ^ (2 ^ 1 + 1 * 2) := by positivity
    exact htail.trans_lt (by
      rw [mul_right_comm]
      simpa only [one_mul] using mul_lt_mul_of_pos_right h2exp hpos)
  · simp only [andreevCubeSplitBound, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_zero, zero_add,
      Real.logb_one, sub_zero, add_zero]
    norm_num

/-- Positive and negative soundness witnesses for `exists_depthTwo_computes_andreev` and
`lines_andreevCircuit_bottom_or_top`: at `b = 2, m = 2`, the existential certifies injective wire
maps, bounded integer weights, odd top weights, and integer thresholds, and every line of
`andreevCircuit 2 2` has injective wire connections and an integer threshold; conversely, a
half-integer weighted gate fails the integer-weight predicate and a line with duplicated input wires
fails injectivity. -/
example :
    (∃ (top : Op) (bottom : Fin top.arity → Op)
      (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ 2 + 2 * 2)),
      top.arity = 48 ∧
      (∀ j, Function.Injective (args j)) ∧
      (∀ j a, ∃ z : ℤ, |z| ≤ 2 ∧ (bottom j).weight a = z) ∧
      (∀ j, ∃ t : ℤ, (bottom j).threshold = t) ∧
      (∀ j, ∃ z : ℤ, Odd z ∧ |z| ≤ 15 ∧ top.weight j = z) ∧
      (∃ t : ℤ, top.threshold = t)) ∧
    (∀ k : Fin (andreevCircuit 2 2).size,
      Function.Injective ((andreevCircuit 2 2).program.lines k).wires ∧
      ∃ t : ℤ, ((andreevCircuit 2 2).program.lines k).op.threshold = t) ∧
    (¬ ∃ z : ℤ, |z| ≤ 2 ∧ (⟨1, fun _ => (1 / 2 : ℝ), 0⟩ : Op).weight 0 = z) ∧
    (¬ Function.Injective
      (⟨⟨2, fun _ => (1 : ℝ), 0⟩, fun _ => .input 0⟩ : Line signature 1 0).wires) := by
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · obtain ⟨top, bottom, args, harity, -, -, -, hinj, hbot, hbt, htop, htt⟩ :=
      exists_depthTwo_computes_andreev 2 2
    exact ⟨top, bottom, args, harity, hinj, hbot, hbt, htop, htt⟩
  · rcases lines_andreevCircuit_bottom_or_top 2 2 k with h | h <;> exact ⟨h.1, h.2.2.2⟩
  · rintro ⟨z, -, hz⟩
    have h2 : (2 : ℝ) * (z : ℝ) = 1 := by linarith
    have h2z : (2 : ℤ) * z = 1 := by exact_mod_cast h2
    omega
  · intro hinj
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)

end CslibFrontierTests.WeightedThreshold
