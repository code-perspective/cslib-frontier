/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Matching
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Support
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CubicMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted pair-node layouts and effective-cut bounds on cubic multigraphs

Extends `CslibFrontier.Computability.Circuit.Frontier.Layouts.Matching` to fractional `(1, 1)`
straddle weights `λ ∈ [0, 1]` on a clean sub-matching `M_clean ⊆ M` of a loopless cubic multigraph:

* Lifting `Cslib.ForMathlib.SimpleGraph.exists_isMatching_mul_eight_ge` to loopless edge-simple
  cubic multigraphs (`Multigraph.exists_isMatching_seven_eighths`).
* An exact natural-number prefix slack bound (`ncard_edgeCut_add_inactive_le_matchingCost`) showing
  that every clean `(1, 1)` pair whose high-score outer edges do *not* both stay on the prefix cut
  already saves at least `1` cut edge below `matchingCost`.
* Grouping equal-key clean pairs into `PairNode`s and sorting by `pairNodeKey`, bounding the
  `(1 - λ)`-discounted effective cut at every prefix across a score grid
  (`exists_u2_pairNode_layout`), packaged at `λ = log₂ 3 - 1` as `U2CubicPairBound`.

The fractional prefix-slack reduction (`ncard_edgeCut_add_inactive_le_matchingCost`) and
equal-key `PairNode` layout (`exists_u2_pairNode_layout`) are original to this library.

## Main definitions

* `Cslib.Circuits.Frontier.Multigraph.outerLow`,
  `Cslib.Circuits.Frontier.Multigraph.outerHigh`: ordered outer incident edges at a cubic endpoint.
* `Cslib.Circuits.Frontier.Multigraph.activeCleanPairs`: clean matched pairs in a prefix `P` whose
  two high-score outer edges both cross `G.edgeCut P`.
* `Cslib.Circuits.Frontier.Multigraph.weightedMatchingCost`: threshold cost assigning weight `λ` to
  `PairStraddlesBoth` on `M_clean` and `1` on `M \ M_clean`.
* `Cslib.Circuits.Frontier.Multigraph.PairNode`,
  `Cslib.Circuits.Frontier.Multigraph.pairNodeVerts`: equal-key pair/singleton quotient nodes and
  their expanded vertex sets.
* `Cslib.Circuits.Frontier.U2CubicPairBound`: cubic pair-node effective-cut layout hypothesis at
  `1 - λ = 2 - log₂ 3`.

## Main results

* `Cslib.Circuits.Frontier.Multigraph.ncard_matchedVertices_eq_two_mul`,
  `Cslib.Circuits.Frontier.Multigraph.exists_isMatching_seven_eighths`: `7/8` vertex-coverage and
  `7/16` edge-count matching bounds on loopless edge-simple cubic multigraphs.
* `Cslib.Circuits.Frontier.Multigraph.ncard_edgeCut_add_inactive_le_matchingCost`,
  `Cslib.Circuits.Frontier.Multigraph.ncard_edgeCut_sub_active_le_weightedMatchingCost`:
  natural-number prefix slack and real effective-cut bounds.
* `Cslib.Circuits.Frontier.Multigraph.exists_u2_pairNode_layout`: grid reduction for `PairNode`
  threshold layouts.
* `Cslib.Circuits.Frontier.Multigraph.ncard_matching_touching_le`: original vertex-boundary bound
  on the matching edges touching a marked vertex set.
-/

public section

namespace Cslib.Circuits.Frontier.Multigraph

open Set
open Cslib.ForMathlib.SimpleGraph (exists_isMatching_mul_eight_ge)

section CubicMatching

variable {V E : Type*} (G : Multigraph V E)

/-- A matching `M` in a loopless multigraph covers `2 * M.ncard` vertices. -/
theorem ncard_matchedVertices_eq_two_mul (hloop : G.Loopless) {M : Set E} (hM : G.IsMatching M) :
    (G.matchedVertices M).ncard = 2 * M.ncard := by
  classical
  let f : M × Bool → G.matchedVertices M := fun ⟨e, b⟩ =>
    if b then ⟨G.src e.val, e.val, e.property, Or.inl rfl⟩
    else ⟨G.tgt e.val, e.val, e.property, Or.inr rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ heq => ?_, fun ⟨v, e, heM, hev⟩ =>
      hev.elim (fun h => ⟨⟨⟨e, heM⟩, true⟩, Subtype.ext h⟩)
        (fun h => ⟨⟨⟨e, heM⟩, false⟩, Subtype.ext h⟩)⟩
    have hval := congrArg Subtype.val heq
    have he_eq : e₁ = e₂ := by_contra fun hne =>
      Set.disjoint_left.mp (hM e₁.property e₂.property fun h => hne (Subtype.ext h))
        (show (f ⟨e₁, b₁⟩).val ∈ ({G.src e₁.val, G.tgt e₁.val} : Set V) by cases b₁ <;> simp [f])
        (show (f ⟨e₁, b₁⟩).val ∈ ({G.src e₂.val, G.tgt e₂.val} : Set V) by
          rw [hval]
          cases b₂ <;> simp [f])
    subst he_eq
    cases b₁ <;> cases b₂
    · rfl
    · exact (hloop e₁.val (by simpa [f] using hval.symm)).elim
    · exact (hloop e₁.val (by simpa [f] using hval)).elim
    · rfl
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_coe_set_eq, mul_comm] using (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- **The `7 / 8` matching bound for simple cubic multigraphs.** Every finite loopless multigraph
without parallel edges in which every vertex has degree three has a matching `M` covering at least
`7 / 8` of the vertices (`7 * Nat.card V ≤ 8 * (G.matchedVertices M).ncard`, equivalently
`7 * Nat.card V ≤ 16 * M.ncard`). -/
theorem exists_isMatching_seven_eighths [Finite V] (hloop : G.Loopless)
    (hinj : Function.Injective G.ends) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) :
    ∃ M : Set E, G.IsMatching M ∧
      7 * Nat.card V ≤ 8 * (G.matchedVertices M).ncard ∧
      7 * Nat.card V ≤ 16 * M.ncard := by
  classical
  let otherEnd (v : V) (e : E) : V := if G.src e = v then G.tgt e else G.src e
  have hends_other {v : V} {e : E} (he : e ∈ G.incidenceSet v) :
      G.ends e = s(v, otherEnd v e) := by
    rcases he with rfl | rfl
    · simp [otherEnd, ends]
    · simp [otherEnd, ends, hloop e, Sym2.eq_swap]
  have h3_simple (v : V) : (G.toSimpleGraph.neighborSet v).ncard = 3 := by
    rw [← h3 v]
    symm
    refine Set.ncard_congr (fun e _ => otherEnd v e) (fun e he => ?_)
      (fun e₁ e₂ he₁ he₂ h => hinj ((hends_other he₁).trans (h ▸ (hends_other he₂).symm)))
      fun w hw => ?_
    · rw [SimpleGraph.mem_neighborSet, toSimpleGraph_adj]
      refine ⟨?_, e, hends_other he⟩
      rcases he with rfl | rfl
      · simpa [otherEnd] using hloop e
      · simpa [otherEnd, hloop e] using (hloop e).symm
    · obtain ⟨hvw, e, he⟩ := toSimpleGraph_adj.mp hw
      rcases Sym2.eq_iff.mp he with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨e, Or.inl hs, by simp [otherEnd, hs, ht]⟩
      · exact ⟨e, Or.inr ht, by simp [otherEnd, hs, hvw.symm]⟩
  obtain ⟨M_sg, hM_sg, h78⟩ := exists_isMatching_mul_eight_ge G.toSimpleGraph h3_simple
  let M : Set E := {e | M_sg.Adj (G.src e) (G.tgt e)}
  have hM : G.IsMatching M := fun e₁ he₁ e₂ he₂ hne =>
    Set.disjoint_left.mpr fun v hv₁ hv₂ => hne <| by
      have hadj {e : E} (he : M_sg.Adj (G.src e) (G.tgt e)) (hv : v = G.src e ∨ v = G.tgt e) :
          M_sg.Adj v (otherEnd v e) ∧ e ∈ G.incidenceSet v := by
        rcases hv with rfl | rfl
        · exact ⟨by simpa only [otherEnd, ↓reduceIte] using he, Or.inl rfl⟩
        · exact ⟨by simpa only [otherEnd, hloop e, ↓reduceIte] using M_sg.symm.symm _ _ he,
            Or.inr rfl⟩
      have heq := hM_sg.eq_of_adj_left (hadj he₁ hv₁).1 (hadj he₂ hv₂).1
      exact hinj ((hends_other (hadj he₁ hv₁).2).trans (heq ▸ (hends_other (hadj he₂ hv₂).2).symm))
  have hverts : G.matchedVertices M = M_sg.verts := by
    ext v
    refine ⟨fun ⟨e, heM, hv⟩ =>
        hv.elim (fun h => h ▸ M_sg.edge_vert heM)
          (fun h => h ▸ M_sg.edge_vert (M_sg.symm.symm _ _ heM)),
      fun hv => ?_⟩
    obtain ⟨w, hvw, -⟩ := hM_sg hv
    obtain ⟨_, e, he⟩ := toSimpleGraph_adj.mp (M_sg.adj_sub hvw)
    rcases Sym2.eq_iff.mp he with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨e, show M_sg.Adj _ _ by rwa [hs, ht], Or.inl hs⟩
    · exact ⟨e, show M_sg.Adj _ _ by rw [hs, ht]; exact M_sg.symm.symm _ _ hvw, Or.inr ht⟩
  rw [← hverts] at h78
  refine ⟨M, hM, h78, ?_⟩
  rw [G.ncard_matchedVertices_eq_two_mul hloop hM] at h78
  omega

/-- **Vertex-boundary bound on matching loss** (original to this library). In a loopless
multigraph, the matching edges touching a finite marked set `D` with finite outside vertex
boundary `G.matchedVertices (G.edgeCut D) \ D` number at most
`min D.ncard ((D.ncard + (G.matchedVertices (G.edgeCut D) \ D).ncard) / 2)`: each dropped edge
covers a distinct vertex of `D`, and counting both endpoints covers two vertices inside the union
of `D` and its outside neighbours. -/
theorem ncard_matching_touching_le (hloop : G.Loopless) {M : Set E} (hM : G.IsMatching M)
    (D : Set V) (hD : D.Finite := by toFinite_tac)
    (hB : (G.matchedVertices (G.edgeCut D) \ D).Finite := by toFinite_tac) :
    (M ∩ G.touching D).ncard ≤ min D.ncard
      ((D.ncard + (G.matchedVertices (G.edgeCut D) \ D).ncard) / 2) := by
  classical
  let L := M ∩ G.touching D
  have hL : G.IsMatching L := hM.mono inter_subset_left
  refine le_min ?_ ?_
  · let f (e : E) := if G.src e ∈ D then G.src e else G.tgt e
    have hf (e : E) : f e ∈ ({G.src e, G.tgt e} : Set V) := by
      by_cases h : G.src e ∈ D <;> simp [f, h]
    refine ncard_le_ncard_of_injOn f (fun e ⟨_, he⟩ => by
        by_cases h : G.src e ∈ D <;> simp [f, h, he.resolve_left])
      (fun e he e' he' heq => by_contra fun hne =>
        disjoint_left.mp (hL he he' hne) (hf e) (heq.symm ▸ hf e')) hD
  · have hsub : G.matchedVertices L ⊆ D ∪ (G.matchedVertices (G.edgeCut D) \ D) := by
      rintro v ⟨e, ⟨_, ht⟩, hv⟩
      by_cases h : v ∈ D
      · exact Or.inl h
      refine Or.inr ⟨⟨e, fun heq => ?_, hv⟩, h⟩
      have hs : G.src e ∈ D := ht.elim id heq.mpr
      rcases hv with rfl | rfl
      exacts [h hs, h (heq.mp hs)]
    have h := (ncard_le_ncard hsub (hD.union hB)).trans (ncard_union_le _ _)
    rw [G.ncard_matchedVertices_eq_two_mul hloop hL] at h
    change L.ncard ≤ _
    omega

end CubicMatching

/-! ### Weighted matching cost and prefix slack on `(1, 1)` matched pairs -/

section WeightedMatching

variable {V E : Type*}

/-- Lower-scoring outer edge at `v` excluding `e` (falling back to `e` outside degree `3`). -/
noncomputable def outerLow (G : Multigraph V E) (score : E → ℝ) (v : V) (e : E) : E :=
  letI := Classical.dec
  if hs : (G.incidenceSet v \ {e}).ncard = 2 then
    let p := (ncard_eq_two.mp hs).choose
    let q := (ncard_eq_two.mp hs).choose_spec.choose
    if score p ≤ score q then p else q
  else e

/-- Higher-scoring outer edge at `v` excluding `e` (falling back to `e` outside degree `3`). -/
noncomputable def outerHigh (G : Multigraph V E) (score : E → ℝ) (v : V) (e : E) : E :=
  letI := Classical.dec
  if hs : (G.incidenceSet v \ {e}).ncard = 2 then
    let p := (ncard_eq_two.mp hs).choose
    let q := (ncard_eq_two.mp hs).choose_spec.choose
    if score p ≤ score q then q else p
  else e

/-- Clean matched edges `e ∈ M_clean` whose endpoints share their `matchingKey`, both lie in `P`,
and whose two high-score outer edges both cross `G.edgeCut P`. -/
@[expose]
def activeCleanPairs (G : Multigraph V E) (M M_clean : Set E) (score : E → ℝ) (P : Set V) :
    Set E :=
  {e | e ∈ M_clean ∧ G.matchingKey M score (G.src e) = G.matchingKey M score (G.tgt e) ∧
    G.src e ∈ P ∧ G.tgt e ∈ P ∧
    G.outerHigh score (G.src e) e ∈ G.edgeCut P ∧
    G.outerHigh score (G.tgt e) e ∈ G.edgeCut P}

/-- Weighted matching cost at threshold `t`: unpaired straddling vertices pay `1`, matched edges
satisfying `PairStraddlesAny` pay `1`, dirty matched edges (`M \ M_clean`) satisfying
`PairStraddlesBoth` pay `1`, and clean edges in `M_clean ∩ M` satisfying `PairStraddlesBoth` pay
`lam`. -/
@[expose]
noncomputable def weightedMatchingCost (G : Multigraph V E)
    (M M_clean : Set E) (lam : ℝ)
    (score : E → ℝ) (t : ℝ) : ℝ :=
  ({v | v ∉ G.matchedVertices M ∧ G.EdgeStraddles score t v}.ncard : ℝ) +
    ({e | e ∈ M ∧ G.PairStraddlesAny score t e}.ncard : ℝ) +
    ({e | e ∈ M \ M_clean ∧ G.PairStraddlesBoth score t e}.ncard : ℝ) +
    lam * ({e | e ∈ M_clean ∩ M ∧ G.PairStraddlesBoth score t e}.ncard : ℝ)

/-- The two non-`e` incident edges at a degree-`3` vertex `v` are `{outerLow, outerHigh}` in
nondecreasing `score` order. -/
theorem outerLow_outerHigh_spec [Finite E] {G : Multigraph V E}
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (score : E → ℝ) {v : V} {e : E}
    (hev : e ∈ G.incidenceSet v) :
    G.outerLow score v e ≠ G.outerHigh score v e ∧
      G.incidenceSet v \ {e} = {G.outerLow score v e, G.outerHigh score v e} ∧
      score (G.outerLow score v e) ≤ score (G.outerHigh score v e) := by
  have hs : (G.incidenceSet v \ {e}).ncard = 2 := by
    have := ncard_sdiff_singleton_add_one hev (s := G.incidenceSet v)
    have := h3 v
    omega
  set p := (ncard_eq_two.mp hs).choose
  set q := (ncard_eq_two.mp hs).choose_spec.choose
  have hspec : p ≠ q ∧ G.incidenceSet v \ {e} = {p, q} :=
    (ncard_eq_two.mp hs).choose_spec.choose_spec
  dsimp only [outerLow, outerHigh]
  rw [dite_eq_left hs, dite_eq_left hs]
  by_cases hpq : score p ≤ score q
  · rw [ite_eq_left hpq, ite_eq_left hpq]
    exact ⟨hspec.1, hspec.2, hpq⟩
  · rw [ite_eq_right hpq, ite_eq_right hpq]
    exact ⟨hspec.1.symm, hspec.2.trans (pair_comm p q), le_of_not_ge hpq⟩

/-- High-score outer edge pairs `{b_e, d_e}` of `activeCleanPairs` have `2` distinct edges each. -/
theorem outerHigh_src_ne_tgt [Finite E] {G : Multigraph V E} (hloop : G.Loopless)
    (hinj : Function.Injective G.ends) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    (score : E → ℝ) (e : E) :
    G.outerHigh score (G.src e) e ≠ G.outerHigh score (G.tgt e) e := by
  intro heq
  have hb_mem : G.outerHigh score (G.src e) e ∈ G.incidenceSet (G.src e) \ {e} := by
    rw [(outerLow_outerHigh_spec h3 score (v := G.src e) (Or.inl rfl)).2.1]
    simp
  have hd_mem : G.outerHigh score (G.src e) e ∈ G.incidenceSet (G.tgt e) \ {e} := by
    rw [heq, (outerLow_outerHigh_spec h3 score (v := G.tgt e) (Or.inr rfl)).2.1]
    simp
  rcases hb_mem.1 with hs | ht <;> rcases hd_mem.1 with hs' | ht'
  · exact hloop e (hs.symm.trans hs')
  · exact hb_mem.2 (hinj (by simp [ends, hs, ht']))
  · exact hb_mem.2 (hinj (by simp [ends, ht, hs', Sym2.eq_swap]))
  · exact hloop e (ht.symm.trans ht')

/-- High-score outer edge pairs `{b_e, d_e}` of `activeCleanPairs` are pairwise disjoint across
distinct active pairs. -/
theorem pairwiseDisjoint_activeCleanPairs [Finite E] {G : Multigraph V E}
    {M M_clean : Set E} (hM : G.IsMatching M) (hclean : M_clean ⊆ M)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (score : E → ℝ) (P : Set V) :
    (G.activeCleanPairs M M_clean score P).PairwiseDisjoint fun e =>
      ({G.outerHigh score (G.src e) e, G.outerHigh score (G.tgt e) e} : Set E) := by
  intro e₁ he₁ e₂ he₂ hne
  refine Set.disjoint_left.mpr fun f hf₁ hf₂ => ?_
  have hf_cut : f ∈ G.edgeCut P := hf₁.elim (· ▸ he₁.2.2.2.2.1) (· ▸ he₁.2.2.2.2.2)
  have end_in {e : E} (he : e ∈ G.activeCleanPairs M M_clean score P)
      (hf : f ∈ ({G.outerHigh score (G.src e) e, G.outerHigh score (G.tgt e) e} : Set E)) :
      ∃ u ∈ ({G.src e, G.tgt e} : Set V), u ∈ P ∧ f ∈ G.incidenceSet u := by
    rcases hf with rfl | rfl
    · exact ⟨G.src e, Or.inl rfl, he.2.2.1,
        (show _ ∈ G.incidenceSet (G.src e) \ {e} by
          rw [(outerLow_outerHigh_spec h3 score (v := G.src e) (Or.inl rfl)).2.1]
          simp).1⟩
    · exact ⟨G.tgt e, Or.inr rfl, he.2.2.2.1,
        (show _ ∈ G.incidenceSet (G.tgt e) \ {e} by
          rw [(outerLow_outerHigh_spec h3 score (v := G.tgt e) (Or.inr rfl)).2.1]
          simp).1⟩
  obtain ⟨u₁, hu₁_end, hu₁_P, hu₁_inc⟩ := end_in he₁ hf₁
  obtain ⟨u₂, hu₂_end, hu₂_P, hu₂_inc⟩ := end_in he₂ hf₂
  have hu_ne : u₁ ≠ u₂ := fun h =>
    Set.disjoint_left.mp (hM (hclean he₁.1) (hclean he₂.1) hne) hu₁_end (h ▸ hu₂_end)
  rcases hu₁_inc with rfl | rfl <;> rcases hu₂_inc with h2 | h2
  · exact hu_ne h2
  · exact hf_cut (iff_of_true hu₁_P (h2 ▸ hu₂_P))
  · exact hf_cut (iff_of_true (h2 ▸ hu₂_P) hu₁_P)
  · exact hu_ne h2

/-- Refined subset cut inequality: edges in `G.edgeCut P₀ \ G.edgeCut P` yield `2` units of slack
against `3 * (P \ P₀).ncard`. -/
private theorem ncard_edgeCut_add_two_mul_sdiff_le [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {P₀ P : Set V} (hsub : P₀ ⊆ P) :
    (G.edgeCut P).ncard + 2 * (G.edgeCut P₀ \ G.edgeCut P).ncard ≤
      (G.edgeCut P₀).ncard + 3 * (P \ P₀).ncard := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have hinc_sum : ∑ f : E, ((if G.src f ∈ P \ P₀ then 1 else 0) +
      (if G.tgt f ∈ P \ P₀ then 1 else 0)) = 3 * (P \ P₀).ncard := by
    rw [← G.sum_ncard_incidenceSet_mul hloop (fun v => if v ∈ P \ P₀ then (1 : ℕ) else 0)]
    simp only [Nat.cast_id, h3, ← Finset.mul_sum, Finset.sum_boole, ← Set.ncard_coe_finset,
      Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  have hcard_eq (S : Set E) [DecidablePred (· ∈ S)] :
      S.ncard = ∑ f : E, if f ∈ S then 1 else 0 := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun _ => by simp)
  rw [hcard_eq (G.edgeCut P), hcard_eq (G.edgeCut P₀ \ G.edgeCut P), hcard_eq (G.edgeCut P₀),
    ← hinc_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hs₀ : G.src f ∈ P₀ <;> by_cases hs : G.src f ∈ P <;>
    by_cases ht₀ : G.tgt f ∈ P₀ <;> by_cases ht : G.tgt f ∈ P
  all_goals first
    | exact (hs (hsub hs₀)).elim
    | exact (ht (hsub ht₀)).elim
    | (simp only [mem_edgeCut, mem_sdiff, hs₀, hs, ht₀, ht, not_true_eq_false, not_false_eq_true,
        and_self, and_true, and_false, iff_self, iff_true, iff_false, ↓reduceIte]; omega)

private theorem matchingKey_outer [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {M : Set E} (hM : G.IsMatching M) (score : E → ℝ) {e : E} (heM : e ∈ M) :
    let a := G.outerLow score (G.src e) e
    let b := G.outerHigh score (G.src e) e
    let c := G.outerLow score (G.tgt e) e
    let d := G.outerHigh score (G.tgt e) e
    G.matchingKey M score (G.src e) = pairKey (score a) (score b) (score c) (score d) ∧
      G.matchingKey M score (G.tgt e) = pairKey (score c) (score d) (score a) (score b) :=
  matchingKey_matched hM hloop h3 score heM
    (outerLow_outerHigh_spec h3 score (Or.inl rfl)).2.1
    (outerLow_outerHigh_spec h3 score (Or.inr rfl)).2.1

/-- On a `(1, 1)`-straddling matched edge `e ∈ M`, both endpoints' outer pairs satisfy
`score outerLow < t ≤ score outerHigh`, and both endpoints share equal `matchingKey < t`. -/
private theorem pairStraddlesBoth_spec [Finite E] {G : Multigraph V E} (hloop : G.Loopless)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) {M : Set E} (hM : G.IsMatching M)
    (score : E → ℝ) (t : ℝ) {e : E} (heM : e ∈ M) (hboth : G.PairStraddlesBoth score t e) :
    (score (G.outerLow score (G.src e) e) < t ∧ t ≤ score (G.outerHigh score (G.src e) e)) ∧
    (score (G.outerLow score (G.tgt e) e) < t ∧ t ≤ score (G.outerHigh score (G.tgt e) e)) ∧
    G.matchingKey M score (G.src e) = G.matchingKey M score (G.tgt e) ∧
    G.matchingKey M score (G.src e) < t ∧ G.matchingKey M score (G.tgt e) < t := by
  have hbs := outerLow_outerHigh_spec h3 score (v := G.src e) (Or.inl rfl)
  have hdt := outerLow_outerHigh_spec h3 score (v := G.tgt e) (Or.inr rfl)
  have hstr {p q : E} (hpq : score p ≤ score q) {S : Set E} (hS : S = {p, q})
      (hex : (∃ f ∈ S, score f < t) ∧ (∃ f ∈ S, t ≤ score f)) :
      score p < t ∧ t ≤ score q := by
    obtain ⟨⟨f₁, hf₁, _⟩, ⟨f₂, hf₂, _⟩⟩ := hex
    rw [hS] at hf₁ hf₂
    rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl <;> constructor <;> linarith
  have hstr_s := hstr hbs.2.2 hbs.2.1 hboth.1
  have hstr_t := hstr hdt.2.2 hdt.2.1 hboth.2
  obtain ⟨hks, hkt⟩ := matchingKey_outer hloop h3 hM score heM
  have hpkey {x y z w : ℝ} (hxy : x ≤ y) (hzw : z ≤ w) (hzy : z ≤ y) :
      pairKey x y z w = max x z := by
    simp only [pairKey, min_eq_left hxy, min_eq_left hzw, max_eq_right hxy]
    exact min_eq_right (max_le hxy hzy)
  have hks' := hks.trans (hpkey hbs.2.2 hdt.2.2 (hstr_t.1.le.trans hstr_s.2))
  have hkt' := hkt.trans ((hpkey hdt.2.2 hbs.2.2 (hstr_s.1.le.trans hstr_t.2)).trans (max_comm _ _))
  exact ⟨hstr_s, hstr_t, hks'.trans hkt'.symm, hks'.trans_lt (max_lt hstr_s.1 hstr_t.1),
    hkt'.trans_lt (max_lt hstr_s.1 hstr_t.1)⟩

/-- **Exact natural-number prefix slack.** For `P₀ = {v | matchingKey v < t} ⊆ P`, every clean
`(1, 1)` pair `e ∈ M_clean` whose two high-score outer edges do *not* both lie in `G.edgeCut P`
contributes at least `1` unit of slack below `G.matchingCost M score t + 3 * (P \ P₀).ncard`. -/
theorem ncard_edgeCut_add_inactive_le_matchingCost [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {M M_clean : Set E} (hM : G.IsMatching M) (hclean : M_clean ⊆ M) (score : E → ℝ) (t : ℝ)
    {P : Set V} (hP₀ : {v | G.matchingKey M score v < t} ⊆ P) :
    let P₀ := {v | G.matchingKey M score v < t}
    (G.edgeCut P).ncard +
      {e | e ∈ M_clean ∧ G.PairStraddlesBoth score t e ∧
        ¬(G.outerHigh score (G.src e) e ∈ G.edgeCut P ∧
          G.outerHigh score (G.tgt e) e ∈ G.edgeCut P)}.ncard ≤
      G.matchingCost M score t + 3 * (P \ P₀).ncard := by
  classical
  intro P₀
  set A_set : Set E := G.edgeCut P₀ \ G.edgeCut P
  set B_set : Set E := {f | f ∉ M ∧ G.src f ∈ P₀ ∧ G.tgt f ∈ P₀ ∧ t ≤ score f}
  set S₂ : Set E := {e | e ∈ M_clean ∧ G.PairStraddlesBoth score t e ∧
    ¬(G.outerHigh score (G.src e) e ∈ G.edgeCut P ∧
      G.outerHigh score (G.tgt e) e ∈ G.edgeCut P)}
  have hAB : (G.edgeCut P).ncard + 2 * A_set.ncard +
      ((G.edgeCut P₀).ncard + 2 * B_set.ncard) ≤
      (G.edgeCut P₀).ncard + 3 * (P \ P₀).ncard + G.matchingCost M score t :=
    Nat.add_le_add (ncard_edgeCut_add_two_mul_sdiff_le hloop h3 hP₀)
      (ncard_edgeCut_threshold_add_slack_le_matchingCost hloop h3 hM score t)
  have hS₂_witness : ∀ e ∈ S₂, ∃ f ∈ A_set ∪ B_set,
      G.src f ∈ ({G.src e, G.tgt e} : Set V) ∨ G.tgt f ∈ ({G.src e, G.tgt e} : Set V) := by
    intro e ⟨he_cl, hboth, hnot_act⟩
    have heM : e ∈ M := hclean he_cl
    obtain ⟨hstr_s, hstr_t, -, hks_lt, hkt_lt⟩ :=
      pairStraddlesBoth_spec hloop h3 hM score t heM hboth
    have check_outer {u : V} (huP₀ : u ∈ P₀) (hu_end : u ∈ ({G.src e, G.tgt e} : Set V))
        (he_inc : e ∈ G.incidenceSet u) (hf_ge : t ≤ score (G.outerHigh score u e))
        (hf_not_cut : G.outerHigh score u e ∉ G.edgeCut P) :
        G.outerHigh score u e ∈ A_set ∪ B_set ∧
          (G.src (G.outerHigh score u e) ∈ ({G.src e, G.tgt e} : Set V) ∨
            G.tgt (G.outerHigh score u e) ∈ ({G.src e, G.tgt e} : Set V)) := by
      have hf_mem : G.outerHigh score u e ∈ G.incidenceSet u \ {e} := by
        rw [(outerLow_outerHigh_spec h3 score he_inc).2.1]
        simp
      have hf_notM : G.outerHigh score u e ∉ M := fun hfM => hf_mem.2 <| by_contra fun hfe =>
        Set.disjoint_left.mp (hM hfM heM hfe) (hf_mem.1.imp Eq.symm Eq.symm) hu_end
      refine ⟨?_, hf_mem.1.imp (fun h => by rwa [h]) (fun h => by rwa [h])⟩
      by_cases hallP₀ : G.src (G.outerHigh score u e) ∈ P₀ ∧ G.tgt (G.outerHigh score u e) ∈ P₀
      · exact Or.inr ⟨hf_notM, hallP₀.1, hallP₀.2, hf_ge⟩
      · exact Or.inl ⟨fun hiff => hallP₀ <| hf_mem.1.elim
          (fun h => ⟨by rwa [h], hiff.mp (by rwa [h])⟩)
          (fun h => ⟨hiff.mpr (by rwa [h]), by rwa [h]⟩),
          hf_not_cut⟩
    by_cases hb_cut : G.outerHigh score (G.src e) e ∈ G.edgeCut P
    · exact ⟨_, check_outer hkt_lt (Or.inr rfl) (Or.inr rfl) hstr_t.2 fun h => hnot_act ⟨hb_cut, h⟩⟩
    · exact ⟨_, check_outer hks_lt (Or.inl rfl) (Or.inl rfl) hstr_s.2 hb_cut⟩
  choose f_of hf_mem hf_end using fun e : S₂ => hS₂_witness e.val e.property
  let side (e : S₂) : Bool := decide (G.src (f_of e) ∈ ({G.src e.val, G.tgt e.val} : Set V))
  have hinj_S₂ : Function.Injective fun e : S₂ =>
      ((⟨f_of e, hf_mem e⟩ : ↑(A_set ∪ B_set)), side e) := fun e₁ e₂ hpair => by
    obtain ⟨hf_eq, hs_eq⟩ := Prod.mk.inj hpair
    have hf_val : f_of e₁ = f_of e₂ := congrArg Subtype.val hf_eq
    by_contra hne
    have hdisj := hM (hclean e₁.property.1) (hclean e₂.property.1) fun h => hne (Subtype.ext h)
    have hs_iff := decide_eq_decide.mp hs_eq
    by_cases hs₁ : G.src (f_of e₁) ∈ ({G.src e₁.val, G.tgt e₁.val} : Set V)
    · exact Set.disjoint_left.mp hdisj hs₁ (hf_val ▸ hs_iff.mp hs₁)
    · exact Set.disjoint_left.mp hdisj ((hf_end e₁).resolve_left hs₁)
        (hf_val ▸ (hf_end e₂).resolve_left (hs_iff.not.mp hs₁))
  have hS₂_le : S₂.ncard ≤ 2 * (A_set.ncard + B_set.ncard) := by
    have h1 := Nat.card_le_card_of_injective _ hinj_S₂
    rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm] at h1
    exact h1.trans (Nat.mul_le_mul_left 2 (ncard_union_le A_set B_set))
  omega

/-- **Effective real cut bound.** For `0 ≤ lam ≤ 1` and `P₀ = {v | matchingKey v < t} ⊆ P`,
`|edgeCut P| - (1 - lam) |activeCleanPairs P| ≤ weightedMatchingCost + 3 |P \ P₀|`. -/
theorem ncard_edgeCut_sub_active_le_weightedMatchingCost [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {M M_clean : Set E} (hM : G.IsMatching M) (hclean : M_clean ⊆ M)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (score : E → ℝ) (t : ℝ)
    {P : Set V} (hP₀ : {v | G.matchingKey M score v < t} ⊆ P) :
    let P₀ := {v | G.matchingKey M score v < t}
    ((G.edgeCut P).ncard : ℝ) - (1 - lam) * ((G.activeCleanPairs M M_clean score P).ncard : ℝ) ≤
      G.weightedMatchingCost M M_clean lam score t + 3 * ((P \ P₀).ncard : ℝ) := by
  classical
  intro P₀
  set S_both : Set E := {e | e ∈ M_clean ∧ G.PairStraddlesBoth score t e}
  set S₁ : Set E := {e | e ∈ M_clean ∧ G.PairStraddlesBoth score t e ∧
    G.outerHigh score (G.src e) e ∈ G.edgeCut P ∧
    G.outerHigh score (G.tgt e) e ∈ G.edgeCut P}
  set S₂ : Set E := {e | e ∈ M_clean ∧ G.PairStraddlesBoth score t e ∧
    ¬(G.outerHigh score (G.src e) e ∈ G.edgeCut P ∧
      G.outerHigh score (G.tgt e) e ∈ G.edgeCut P)}
  have hS₁_sub : S₁ ⊆ G.activeCleanPairs M M_clean score P := fun e ⟨he_cl, hboth, hb, hd⟩ =>
    let ⟨_, _, hkey_eq, hks_lt, hkt_lt⟩ :=
      pairStraddlesBoth_spec hloop h3 hM score t (hclean he_cl) hboth
    ⟨he_cl, hkey_eq, hP₀ hks_lt, hP₀ hkt_lt, hb, hd⟩
  have hS_part : S₁.ncard + S₂.ncard = S_both.ncard := by
    rw [← ncard_union_eq (s := S₁) (t := S₂) (Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2)]
    exact congrArg Set.ncard (Set.ext fun _ => by
      simp only [S₁, S₂, S_both, mem_union, mem_ofPred_eq]
      tauto)
  have hM_part : {e | e ∈ M ∧ G.PairStraddlesBoth score t e}.ncard =
      {e | e ∈ M \ M_clean ∧ G.PairStraddlesBoth score t e}.ncard + S_both.ncard := by
    rw [← ncard_union_eq (s := {e | e ∈ M \ M_clean ∧ G.PairStraddlesBoth score t e}) (t := S_both)
      (Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2 h2.1)]
    exact congrArg Set.ncard (Set.ext fun e => by
      simp only [S_both, mem_union, mem_ofPred_eq, mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => ⟨h1.1.1, h1.2⟩) (fun h2 => ⟨hclean h2.1, h2.2⟩),
        fun ⟨heM, hb⟩ => (em (e ∈ M_clean)).elim (fun hc => Or.inr ⟨hc, hb⟩)
          fun hc => Or.inl ⟨⟨heM, hc⟩, hb⟩⟩).symm
  have hnatR : ((G.edgeCut P).ncard : ℝ) + (S₂.ncard : ℝ) ≤
      (G.matchingCost M score t : ℝ) + 3 * ((P \ P₀).ncard : ℝ) := by
    exact_mod_cast ncard_edgeCut_add_inactive_le_matchingCost hloop h3 hM hclean score t hP₀
  have hS₁R : (S₁.ncard : ℝ) ≤ ((G.activeCleanPairs M M_clean score P).ncard : ℝ) := by
    exact_mod_cast ncard_le_ncard hS₁_sub
  have hpartR : (S₁.ncard : ℝ) + (S₂.ncard : ℝ) = (S_both.ncard : ℝ) := by
    exact_mod_cast hS_part
  have hcost_eq : (G.matchingCost M score t : ℝ) - (1 - lam) * (S_both.ncard : ℝ) =
      G.weightedMatchingCost M M_clean lam score t := by
    unfold matchingCost weightedMatchingCost
    rw [Set.inter_eq_left.mpr hclean, hM_part]
    push_cast
    ring
  nlinarith [Nat.cast_nonneg (α := ℝ) S₂.ncard]

/-- Clean matched edges whose endpoints share the same `matchingKey`. -/
@[expose]
def equalKeyPairs (G : Multigraph V E) (M M_clean : Set E) (score : E → ℝ) : Set E :=
  {e | e ∈ M_clean ∧ G.matchingKey M score (G.src e) = G.matchingKey M score (G.tgt e)}

/-- Super-nodes contracting each equal-key clean matched edge into one node while keeping all
remaining vertices individual. -/
abbrev PairNode (G : Multigraph V E) (M M_clean : Set E) (score : E → ℝ) : Type _ :=
  {v : V // v ∉ G.matchedVertices (G.equalKeyPairs M M_clean score)} ⊕
    ↑(G.equalKeyPairs M M_clean score)

/-- Key assigned to each `PairNode`: `matchingKey` on individual vertices and the shared endpoint
`matchingKey` on equal-key clean pairs. -/
noncomputable def pairNodeKey (G : Multigraph V E) (M M_clean : Set E) (score : E → ℝ) :
    G.PairNode M M_clean score → ℝ
  | .inl v => G.matchingKey M score v.val
  | .inr e => G.matchingKey M score (G.src e.val)

/-- Vertex subset of `V` expanded from a set of `PairNode`s. -/
@[expose]
def pairNodeVerts (G : Multigraph V E) (M M_clean : Set E) (score : E → ℝ)
    (S : Set (G.PairNode M M_clean score)) : Set V :=
  {v | (∃ hv : v ∉ G.matchedVertices (G.equalKeyPairs M M_clean score), .inl ⟨v, hv⟩ ∈ S) ∨
    ∃ e : G.equalKeyPairs M M_clean score, (G.src e.val = v ∨ G.tgt e.val = v) ∧ .inr e ∈ S}

theorem mem_pairNodeVerts_of_notMem {G : Multigraph V E} {M M_clean : Set E} {score : E → ℝ}
    {S : Set (G.PairNode M M_clean score)} {v : V}
    (hv : v ∉ G.matchedVertices (G.equalKeyPairs M M_clean score)) :
    v ∈ G.pairNodeVerts M M_clean score S ↔ .inl ⟨v, hv⟩ ∈ S := by
  simp only [pairNodeVerts, mem_ofPred_eq]
  exact ⟨fun h =>
      h.elim (fun ⟨_, hm⟩ => hm) (fun ⟨e, hev, _⟩ => (hv ⟨e.val, e.property, hev⟩).elim),
    fun hm => Or.inl ⟨hv, hm⟩⟩

theorem mem_pairNodeVerts_of_mem {G : Multigraph V E} {M M_clean : Set E}
    (hM : G.IsMatching M) (hclean : M_clean ⊆ M) {score : E → ℝ}
    {S : Set (G.PairNode M M_clean score)} (e : G.equalKeyPairs M M_clean score) {v : V}
    (hev : G.src e.val = v ∨ G.tgt e.val = v) :
    v ∈ G.pairNodeVerts M M_clean score S ↔ .inr e ∈ S := by
  simp only [pairNodeVerts, mem_ofPred_eq]
  refine ⟨fun h => h.elim (fun ⟨hnot, _⟩ => (hnot ⟨e.val, e.property, hev⟩).elim)
    fun ⟨e', he'v, hm⟩ => ?_, fun hm => Or.inr ⟨e, hev, hm⟩⟩
  have h_eq : e' = e := by_contra fun hne =>
    disjoint_left.mp (hM (hclean e'.property.1) (hclean e.property.1) fun h => hne (Subtype.ext h))
      (he'v.imp Eq.symm Eq.symm) (hev.imp Eq.symm Eq.symm)
  rwa [h_eq] at hm

/-- **Grid bound on `PairNode` prefixes.** Sorting `PairNode G M M_clean score` by `pairNodeKey`
yields a layout `σ` whose every expanded prefix `P = pairNodeVerts (σ.initial s)` satisfies
`|edgeCut P| - (1 - lam) |activeCleanPairs P| ≤ B` over any grid `a, a + δ, ..., a + K δ`. -/
theorem exists_u2_pairNode_layout [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {M M_clean : Set E} (hM : G.IsMatching M) (hclean : M_clean ⊆ M)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (score : E → ℝ)
    {a δ : ℝ} (hδ : 0 < δ) (K : ℕ) {B : ℝ}
    (low : 12 * ({e | score e < a}.ncard : ℝ) ≤ B)
    (high : 12 * ({e | a + K * δ ≤ score e}.ncard : ℝ) ≤ B)
    (mid : ∀ i < K, G.weightedMatchingCost M M_clean lam score (a + i * δ) +
      12 * ({e | a + i * δ ≤ score e ∧ score e < a + (i + 1) * δ}.ncard : ℝ) ≤ B) :
    ∃ σ : Layout (G.PairNode M M_clean score), ∀ s : ℕ,
      let P := G.pairNodeVerts M M_clean score (σ.initial s)
      ((G.edgeCut P).ncard : ℝ) - (1 - lam) * ((G.activeCleanPairs M M_clean score P).ncard : ℝ) ≤
        B := by
  have := Finite.of_injective
    (fun x : {v : V // v ∉ G.matchedVertices (G.equalKeyPairs M M_clean score)} => x.val)
    Subtype.val_injective
  obtain ⟨σ, hσ⟩ := Layout.exists_threshold (G.pairNodeKey M M_clean score)
  refine ⟨σ, fun s => ?_⟩
  intro P
  have node_of (v : V) : ∃ u : G.PairNode M M_clean score,
      G.pairNodeKey M M_clean score u = G.matchingKey M score v ∧
      ∀ S, v ∈ G.pairNodeVerts M M_clean score S ↔ u ∈ S := by
    by_cases hv_mat : v ∈ G.matchedVertices (G.equalKeyPairs M M_clean score)
    · obtain ⟨e, he_eq, hev⟩ := hv_mat
      exact ⟨.inr ⟨e, he_eq⟩, hev.elim (· ▸ rfl) (· ▸ he_eq.2),
        fun _ => mem_pairNodeVerts_of_mem hM hclean ⟨e, he_eq⟩ hev⟩
    · exact ⟨.inl ⟨v, hv_mat⟩, rfl, fun _ => mem_pairNodeVerts_of_notMem hv_mat⟩
  rcases lt_or_ge s (Nat.card (G.PairNode M M_clean score)) with hs | hs
  · obtain ⟨m, hm_le, hm_ge⟩ := hσ s hs
    exact G.le_of_matchingKey_separated_grid hloop h3 hM score
      (fun v hv => let ⟨u, hk, hm⟩ := node_of v; hk ▸ hm_le u ((hm _).mp hv))
      (fun v hv => let ⟨u, hk, hm⟩ := node_of v; hk ▸ hm_ge u (mt (hm _).mpr hv))
      (sub_le_self _ (mul_nonneg (by linarith) (Nat.cast_nonneg _))) hδ
      (G.weightedMatchingCost M M_clean lam score)
      (fun t hP₀ =>
        ncard_edgeCut_sub_active_le_weightedMatchingCost hloop h3 hM hclean hlam0 hlam1 score t hP₀)
      low high mid
  · have hP_univ : P = univ := Set.eq_univ_of_forall fun v =>
      let ⟨u, _, hm⟩ := node_of v
      (hm _).mpr (σ.initial_of_card_le hs ▸ mem_univ u)
    have hcut0 : G.edgeCut P = ∅ := Set.ext fun _ => by simp [hP_univ]
    have hact0 : G.activeCleanPairs M M_clean score P = ∅ :=
      Set.ext fun _ => by simp [activeCleanPairs, hcut0]
    simpa only [hcut0, hact0, ncard_empty, Nat.cast_zero, mul_zero, sub_zero] using
      le_trans (by positivity) low

end WeightedMatching

end Cslib.Circuits.Frontier.Multigraph

namespace Cslib.Circuits.Frontier

/-- **`U₂` cubic pair-node layout hypothesis** with unmatched per-vertex cost `p` and per-matched
clean-pair cost `B_pair` at weight `λ = log₂ 3 - 1` (`1 - λ = 2 - log₂ 3`). -/
@[expose]
def U2CubicPairBound (p B_pair : ℝ) : Prop :=
  ∀ ξ > 0, ∃ N₀ : ℕ, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
    G.Loopless → G.ends.Injective → (∀ v, (G.incidenceSet v).ncard = 3) →
    N₀ < Nat.card V → ∀ (M M_clean : Set E), G.IsMatching M → M_clean ⊆ M →
      ∃ (score : E → ℝ) (σ : Layout (G.PairNode M M_clean score)),
        ∀ t : ℕ,
          let P := G.pairNodeVerts M M_clean score (σ.initial t)
          ((G.edgeCut P).ncard : ℝ) -
              (2 - Real.logb 2 3) * ((G.activeCleanPairs M M_clean score P).ncard : ℝ) ≤
            ((Nat.card V : ℝ) - 2 * M_clean.ncard) * p + (M_clean.ncard : ℝ) * B_pair +
              ξ * Nat.card V


end Cslib.Circuits.Frontier
