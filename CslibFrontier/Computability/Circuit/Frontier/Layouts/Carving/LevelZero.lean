/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Coefficient
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.Straddle
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.OffMedian
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.OffMedian
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Foundations.Probability.WeightedSecondMoment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Level-zero off-median cut, greedy flips, and single-threshold identities

At a single threshold `t₀ ∈ [-3 / 10, 0]`, define `lowSide G score t₀` as the set of vertices
incident to at least two edges scoring strictly below `t₀`. Without grid windows, charging low cut
edges to their endpoint outside `lowSide` and high cut edges to their endpoint inside `lowSide`
injects every cut edge into a straddling vertex (`ncard_edgeCut_inter_le_straddling`). Combined
with the exact half-edge identity `2 * #{e | score e < t₀} + k₂ = 3 |A₀| + k₁`, the off-median
vertex excess cancels inside the Lyapunov potential
`lyap μ G S = μ |S| + (1 / 2 - μ) |G.edgeCut S|`, bounding both `lyap p G A₀` and `lyap p G A₀ᶜ`
by `(carvingAt t₀ + o(1)) |V|`. Greedy `1`-vertex flips then move every vertex with at least two
incident cut edges across the boundary without increasing the cut, either side's Lyapunov
potential, or either side's `|X| + |G.edgeCut X|`, yielding a `LevelZeroPartition`.

## Main definitions

* `Cslib.Circuits.Frontier.Carving.lowSide`: vertices with at least two incident edges scoring
  strictly below a threshold `t`.
* `Cslib.Circuits.Frontier.Carving.endIn`: canonical endpoint inside `Y` of an edge in
  `G.edgeCut Y`.
* `Cslib.Circuits.Frontier.Carving.BoundedBisection`: a disjoint partition `X = left ⊔ right`
  with uniform cardinality and cut upper bounds on both parts.
* `Cslib.Circuits.Frontier.Carving.lyap`: the depth-one Lyapunov potential
  `μ * |S| + (1 / 2 - μ) * |G.edgeCut S|`.
* `Cslib.Circuits.Frontier.Carving.LevelZeroPartition`: a level-zero partition `V = left ⊔ right`
  with bounded sizes, cuts, Lyapunov potentials, and at most one incident cut edge per vertex.

## Main results

* `Cslib.Circuits.Frontier.Carving.ncard_edgeCut_inter_le_straddling`: restricted single-threshold
  cut-to-straddle injection on degree-`3` vertices.
* `Cslib.Circuits.Frontier.Carving.ncard_edgeCut_sub_cast_eq`: real-cast decomposition of
  `G.edgeCut Y₁` for `Y₁ ⊆ Y` into internal cut edges of `G.induce Y` and boundary edges of `Y`
  landing in `Y₁`.
* `Cslib.Circuits.Frontier.Carving.measureReal_lowSide_zero_eq_half`: symmetry at `t = 0` giving
  probability `1 / 2` for `lowSide` at every degree-`3` vertex.
* `Cslib.Circuits.Frontier.Carving.exists_levelZero_partition`: existence of a `LevelZeroPartition`
  on every sufficiently large finite loopless cubic multigraph.

## Implementation notes

`lowSide`, `endIn`, and `lyap` are kept unexposed with small interface lemmas (`mem_lowSide`,
`endIn_mem`, `mem_incidenceSet_endIn`, `eq_endIn`, `endIn_eq_src_or_tgt`, `lyap_def`) so downstream
bisection modules (`Carving.DepthOne`, `Carving.Subtree`) never need to unfold their definitions.
`BoundedBisection` and `LevelZeroPartition` bundle the multi-conjunct partition invariants as
`Prop`-valued structures, avoiding chained `.2.1` projections.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory Real Set
open scoped RealInnerProductSpace

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Carving

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-! ### Single-threshold cuts and the exact half-edge identity -/

section SingleThreshold

variable {V E : Type*}

/-- Vertices with at least two incident edges scoring strictly below `t`. -/
def lowSide (G : Multigraph V E) (score : E → ℝ) (t : ℝ) : Set V :=
  {v : V | 2 ≤ {e ∈ G.incidenceSet v | score e < t}.ncard}

/-- Characterization of membership in `lowSide`. -/
@[simp] theorem mem_lowSide {G : Multigraph V E} {score : E → ℝ} {t : ℝ} {v : V} :
    v ∈ lowSide G score t ↔ 2 ≤ {e ∈ G.incidenceSet v | score e < t}.ncard := by
  rfl

/-- At a degree-`3` vertex `v`, the counts of incident edges `< t` and `≥ t` sum to `3`. -/
private theorem ncard_lt_add_ncard_ge [Finite E] {G : Multigraph V E} {v : V}
    (hv : (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ) :
    {e ∈ G.incidenceSet v | score e < t}.ncard +
      {e ∈ G.incidenceSet v | t ≤ score e}.ncard = 3 := by
  classical
  have := Fintype.ofFinite E
  set s := (G.incidenceSet v).toFinset
  have hs : s.card = 3 := by rw [← Set.ncard_eq_toFinset_card', hv]
  have h1 : {e ∈ G.incidenceSet v | score e < t}.ncard = (s.filter (score · < t)).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext e
    simp [s]
  have h2 : {e ∈ G.incidenceSet v | t ≤ score e}.ncard = (s.filter (¬score · < t)).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext e
    simp [s, not_lt]
  rw [h1, h2, Finset.card_filter_add_card_filter_not, hs]

/-- At a degree-`3` vertex `v`, `G.EdgeStraddles score t v` iff `1 ≤ #{< t} ≤ 2`. -/
private theorem edgeStraddles_iff_ncard [Finite E] {G : Multigraph V E} {v : V}
    (hv : (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ) :
    G.EdgeStraddles score t v ↔
      1 ≤ {e ∈ G.incidenceSet v | score e < t}.ncard ∧
        {e ∈ G.incidenceSet v | score e < t}.ncard ≤ 2 := by
  have hsum := ncard_lt_add_ncard_ge hv score t
  constructor
  · rintro ⟨⟨e, he, hlt⟩, ⟨e', he', hge⟩⟩
    have h1 : 1 ≤ {f ∈ G.incidenceSet v | score f < t}.ncard :=
      (ncard_pos (toFinite _)).mpr ⟨e, he, hlt⟩
    have h2 : 1 ≤ {f ∈ G.incidenceSet v | t ≤ score f}.ncard :=
      (ncard_pos (toFinite _)).mpr ⟨e', he', hge⟩
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he, hlt⟩ := (ncard_pos (toFinite _)).mp
      (by omega : 0 < {f ∈ G.incidenceSet v | score f < t}.ncard)
    obtain ⟨e', he', hge⟩ := (ncard_pos (toFinite _)).mp
      (by omega : 0 < {f ∈ G.incidenceSet v | t ≤ score f}.ncard)
    exact ⟨⟨e, he, hlt⟩, ⟨e', he', hge⟩⟩

/-- Every edge in `G.edgeCut Y` has a canonical endpoint inside `Y`. -/
noncomputable def endIn (G : Multigraph V E) (Y : Set V) (e : E) : V :=
  open Classical in
  if G.src e ∈ Y then G.src e else G.tgt e

/-- `endIn G Y e` is always either `G.src e` or `G.tgt e`. -/
theorem endIn_eq_src_or_tgt (G : Multigraph V E) (Y : Set V) (e : E) :
    endIn G Y e = G.src e ∨ endIn G Y e = G.tgt e := by
  dsimp only [endIn]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For `e ∈ G.edgeCut Y`, `endIn G Y e` lies in `Y`. -/
theorem endIn_mem {G : Multigraph V E} {Y : Set V} {e : E} (he : e ∈ G.edgeCut Y) :
    endIn G Y e ∈ Y := by
  rw [mem_edgeCut] at he
  dsimp only [endIn]
  split_ifs with hs
  · exact hs
  · tauto

/-- `e` is incident to `endIn G Y e`. -/
theorem mem_incidenceSet_endIn (G : Multigraph V E) (Y : Set V) (e : E) :
    e ∈ G.incidenceSet (endIn G Y e) := by
  rcases endIn_eq_src_or_tgt G Y e with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- For `e ∈ G.edgeCut Y`, `endIn G Y e` is the unique endpoint of `e` lying in `Y`. -/
theorem eq_endIn {G : Multigraph V E} {Y : Set V} {e : E} (he : e ∈ G.edgeCut Y)
    {v : V} (hv : v ∈ Y) (hvinc : e ∈ G.incidenceSet v) : v = endIn G Y e := by
  rw [mem_edgeCut] at he
  dsimp only [endIn]
  split_ifs with hs
  · rcases hvinc with rfl | rfl
    · rfl
    · exact absurd (iff_of_true hs hv) he
  · rcases hvinc with rfl | rfl
    · exact absurd hv hs
    · rfl

/-- Inject cut edges satisfying a predicate `p` into their `T`-endpoints whenever every vertex in
`D ∩ T` has at most one incident edge satisfying `p`. -/
private theorem ncard_edgeCut_inter_le_of_ncard_le_one [Finite V] [Finite E] {G : Multigraph V E}
    {D T : Set V} (p : E → Prop)
    (hle : ∀ v ∈ D, v ∈ T → {f ∈ G.incidenceSet v | p f}.ncard ≤ 1) :
    {e ∈ G.edgeCut T | G.src e ∈ D ∧ G.tgt e ∈ D ∧ p e}.ncard ≤
      {v ∈ D | v ∈ T ∧ 1 ≤ {f ∈ G.incidenceSet v | p f}.ncard}.ncard := by
  refine ncard_le_ncard_of_injOn (endIn G T) ?_ ?_ (toFinite _)
  · rintro e ⟨he, hsD, htD, hp⟩
    have hwT := endIn_mem he
    have hwinc := mem_incidenceSet_endIn G T e
    have hwD : endIn G T e ∈ D := by
      rcases hwinc with h | h <;> rw [← h] <;> assumption
    exact ⟨hwD, hwT, (ncard_pos (toFinite _)).mpr ⟨e, hwinc, hp⟩⟩
  · rintro e₁ ⟨he₁, hs₁, ht₁, hp₁⟩ e₂ ⟨he₂, -, -, hp₂⟩ heq
    have hwT := endIn_mem he₁
    have hwinc₁ := mem_incidenceSet_endIn G T e₁
    have hwD : endIn G T e₁ ∈ D := by
      rcases hwinc₁ with h | h <;> rw [← h] <;> assumption
    have hwinc₂ : e₂ ∈ G.incidenceSet (endIn G T e₁) := by
      rw [heq]
      exact mem_incidenceSet_endIn G T e₂
    exact (ncard_le_one (toFinite _)).mp (hle _ hwD hwT) _ ⟨hwinc₁, hp₁⟩ _ ⟨hwinc₂, hp₂⟩

/-- **Restricted single-threshold cut-to-straddle injection.** Let `D : Set V` consist of vertices
of degree `3` in `G`, and let `S : Set V` agree with `lowSide G score t` on `D`. Every cut edge of
`S` with both endpoints in `D` maps injectively to a straddling endpoint in `D \ S` (if
`score e < t`) or in `D ∩ S` (if `t ≤ score e`). -/
private theorem ncard_edgeCut_inter_le_straddles [Finite V] [Finite E] {G : Multigraph V E}
    {D S : Set V} (hD : ∀ v ∈ D, (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ)
    (hS : ∀ v ∈ D, v ∈ S ↔ v ∈ lowSide G score t) :
    {e ∈ G.edgeCut S | G.src e ∈ D ∧ G.tgt e ∈ D}.ncard ≤
      {v ∈ D | v ∉ S ∧ G.EdgeStraddles score t v}.ncard +
        {v ∈ D | v ∈ S ∧ G.EdgeStraddles score t v}.ncard := by
  set Ec := {e ∈ G.edgeCut S | G.src e ∈ D ∧ G.tgt e ∈ D}
  have hpart : Ec ⊆ {e ∈ G.edgeCut Sᶜ | G.src e ∈ D ∧ G.tgt e ∈ D ∧ score e < t} ∪
      {e ∈ G.edgeCut S | G.src e ∈ D ∧ G.tgt e ∈ D ∧ t ≤ score e} := by
    intro e ⟨he, hsD, htD⟩
    rcases lt_or_ge (score e) t with h | h
    · exact Or.inl ⟨by rwa [G.edgeCut_compl], hsD, htD, h⟩
    · exact Or.inr ⟨he, hsD, htD, h⟩
  have hlo : ∀ v ∈ D, v ∈ Sᶜ → {f ∈ G.incidenceSet v | score f < t}.ncard ≤ 1 := by
    intro v hv hns
    have hlt := mt (hS v hv).mpr hns
    simp only [mem_lowSide, not_le] at hlt
    omega
  have hhi : ∀ v ∈ D, v ∈ S → {f ∈ G.incidenceSet v | t ≤ score f}.ncard ≤ 1 := by
    intro v hv hs
    have hsum := ncard_lt_add_ncard_ge (hD v hv) score t
    have hge2 : 2 ≤ {f ∈ G.incidenceSet v | score f < t}.ncard := (hS v hv).mp hs
    omega
  refine ((ncard_le_ncard hpart (toFinite _)).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add ?_ ?_)
  · refine (ncard_edgeCut_inter_le_of_ncard_le_one (fun e => score e < t) hlo).trans
      (ncard_le_ncard (fun v ⟨hv, hns, hpos⟩ => ?_) (toFinite _))
    exact ⟨hv, hns, (edgeStraddles_iff_ncard (hD v hv) score t).mpr
      ⟨hpos, (hlo v hv hns).trans (by decide)⟩⟩
  · refine (ncard_edgeCut_inter_le_of_ncard_le_one (fun e => t ≤ score e) hhi).trans
      (ncard_le_ncard (fun v ⟨hv, hs, hpos⟩ => ?_) (toFinite _))
    have hsum := ncard_lt_add_ncard_ge (hD v hv) score t
    have hge2 : 2 ≤ {f ∈ G.incidenceSet v | score f < t}.ncard := (hS v hv).mp hs
    exact ⟨hv, hs, (edgeStraddles_iff_ncard (hD v hv) score t).mpr ⟨by omega, by omega⟩⟩

/-- Combined form of `ncard_edgeCut_inter_le_straddles`: cut edges with both endpoints in `D` are
at most the number of straddling vertices in `D`. -/
theorem ncard_edgeCut_inter_le_straddling [Finite V] [Finite E] {G : Multigraph V E}
    {D S : Set V} (hD : ∀ v ∈ D, (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ)
    (hS : ∀ v ∈ D, v ∈ S ↔ v ∈ lowSide G score t) :
    {e ∈ G.edgeCut S | G.src e ∈ D ∧ G.tgt e ∈ D}.ncard ≤
      {v ∈ D | G.EdgeStraddles score t v}.ncard := by
  have hdisj : Disjoint
      {v ∈ D | v ∉ S ∧ G.EdgeStraddles score t v}
      {v ∈ D | v ∈ S ∧ G.EdgeStraddles score t v} :=
    disjoint_left.mpr fun _ ⟨_, hns, _⟩ ⟨_, hs, _⟩ => hns hs
  refine (ncard_edgeCut_inter_le_straddles hD score t hS).trans ?_
  rw [← ncard_union_eq hdisj (toFinite _) (toFinite _)]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ (⟨hD, _, hst⟩ | ⟨hD, _, hst⟩) <;> exact ⟨hD, hst⟩

/-- **Zero-window single-threshold cut bound.** On a cubic multigraph, the cut of
`lowSide G score t` is at most the number of vertices straddling `t`. -/
private theorem ncard_edgeCut_lowSide_le [Finite V] [Finite E] {G : Multigraph V E}
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ) :
    (G.edgeCut (lowSide G score t)).ncard ≤
      {v : V | v ∉ lowSide G score t ∧ G.EdgeStraddles score t v}.ncard +
        {v : V | v ∈ lowSide G score t ∧ G.EdgeStraddles score t v}.ncard := by
  simpa using ncard_edgeCut_inter_le_straddles (D := univ) (S := lowSide G score t)
    (fun v _ => h3 v) score t (fun _ _ => Iff.rfl)

/-- Disjoint partition of straddling vertices across any set `P`. -/
private theorem ncard_straddle_split [Finite V] {G : Multigraph V E} (P : Set V)
    (score : E → ℝ) (t : ℝ) :
    {v : V | v ∉ P ∧ G.EdgeStraddles score t v}.ncard +
      {v : V | v ∈ P ∧ G.EdgeStraddles score t v}.ncard =
        {v : V | G.EdgeStraddles score t v}.ncard := by
  have hd : Disjoint {v : V | v ∉ P ∧ G.EdgeStraddles score t v}
      {v : V | v ∈ P ∧ G.EdgeStraddles score t v} :=
    disjoint_left.mpr fun _ h1 h2 => h1.1 h2.1
  rw [← ncard_union_eq hd (toFinite _) (toFinite _)]
  congr 1
  ext v
  simp only [mem_union, mem_ofPred_eq]
  tauto

open Classical in
/-- Count incidences with edges in `S` either at the indexed vertices or at the edges. -/
private theorem sum_ncard_incidence_inter {W : Type*} [Fintype W]
    (G : Multigraph V E) (vertex : W → V) (S : Set E) [Fintype S] :
    ∑ x, (G.incidenceSet (vertex x) ∩ S).ncard =
      ∑ e ∈ S.toFinset, (Finset.univ.filter fun x => e ∈ G.incidenceSet (vertex x)).card := by
  simpa only [coe_toFinset, Nat.cast_id, mul_one, Finset.sum_const, Nat.nsmul_eq_mul] using
    Set.sum_ncard_inter_mul (fun x => G.incidenceSet (vertex x)) S.toFinset (fun _ => (1 : ℕ))

/-- **Exact half-edge identity at threshold `t`.** On a loopless cubic multigraph,
`2 * #{e | score e < t} + #{v ∈ lowSide | straddles t}` equals
`3 * |lowSide| + #{v ∉ lowSide | straddles t}`. -/
private theorem two_mul_ncard_score_lt_eq [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (score : E → ℝ) (t : ℝ) :
    2 * {e : E | score e < t}.ncard +
        {v : V | v ∈ lowSide G score t ∧ G.EdgeStraddles score t v}.ncard =
      3 * (lowSide G score t).ncard +
        {v : V | v ∉ lowSide G score t ∧ G.EdgeStraddles score t v}.ncard := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set P := lowSide G score t
  have hpt (v : V) :
      {e ∈ G.incidenceSet v | score e < t}.ncard +
        (if v ∈ P ∧ G.EdgeStraddles score t v then 1 else 0) =
      3 * (if v ∈ P then 1 else 0) +
        (if v ∉ P ∧ G.EdgeStraddles score t v then 1 else 0) := by
    have hiff := edgeStraddles_iff_ncard (h3 v) score t
    have hsub : {e ∈ G.incidenceSet v | score e < t} ⊆ G.incidenceSet v := fun _ h => h.1
    have hle3 : {e ∈ G.incidenceSet v | score e < t}.ncard ≤ 3 :=
      (ncard_le_ncard hsub (toFinite _)).trans_eq (h3 v)
    simp only [P, mem_lowSide, hiff]
    interval_cases {e ∈ G.incidenceSet v | score e < t}.ncard <;> simp
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hpt v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcard (q : V → Prop) [DecidablePred q] :
      (∑ v : V, if q v then 1 else 0) = {v : V | q v}.ncard := by
    rw [← Finset.card_filter, ← ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [hcard, hcard, hcard] at hsum
  simp only [ofPred_mem_eq] at hsum
  have hdouble : (∑ v : V, {e ∈ G.incidenceSet v | score e < t}.ncard) =
      2 * {e : E | score e < t}.ncard := by
    let low := {e : E | score e < t}
    change (∑ v : V, (G.incidenceSet v ∩ low).ncard) = 2 * low.ncard
    rw [sum_ncard_incidence_inter G (fun v : V => v) low, ncard_eq_toFinset_card']
    calc
      _ = ∑ _e ∈ low.toFinset, 2 := Finset.sum_congr rfl fun e _ => by
        rw [G.filter_incident_vertices, Finset.card_pair (hloop e)]
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  omega

/-- Handshaking lemma on a finite loopless cubic multigraph: `2 * |E| = 3 * |V|`. -/
theorem two_mul_card_edges_eq_cubic [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) :
    2 * Nat.card E = 3 * Nat.card V := by
  have := Fintype.ofFinite V
  have hsum := G.sum_ncard_incidenceSet hloop
  simp only [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hsum
  omega

end SingleThreshold

/-! ### Induced-subgraph boundary identities and bisection structure -/

section InducedCut

variable {V E : Type*}

/-- A partition `X = left ⊔ right` whose parts satisfy uniform upper bounds on vertex cardinality
and cut size in `G`. -/
structure BoundedBisection (G : Multigraph V E) (X : Set V)
    (sizeCap cutCap : ℝ) (left right : Set V) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint left right
  /-- The two parts cover `X`. -/
  union_eq : left ∪ right = X
  /-- Vertex bound on the first part. -/
  left_card_le : (left.ncard : ℝ) ≤ sizeCap
  /-- Vertex bound on the second part. -/
  right_card_le : (right.ncard : ℝ) ≤ sizeCap
  /-- Cut bound on the first part. -/
  left_edgeCut_le : ((G.edgeCut left).ncard : ℝ) ≤ cutCap
  /-- Cut bound on the second part. -/
  right_edgeCut_le : ((G.edgeCut right).ncard : ℝ) ≤ cutCap

/-- Decompose `G.edgeCut Y₁` for a subset `Y₁ ⊆ Y` into internal edges of `Y` crossing `Y₁` and
boundary edges of `Y` whose `Y`-endpoint lies in `Y₁`. -/
private theorem ncard_edgeCut_sub_eq [Finite E] {G : Multigraph V E} {Y Y₁ : Set V} (hY₁ : Y₁ ⊆ Y) :
    (G.edgeCut Y₁).ncard =
      ((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard +
        {e ∈ G.edgeCut Y | endIn G Y e ∈ Y₁}.ncard := by
  classical
  set A := Subtype.val '' (G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}
  set B := {e ∈ G.edgeCut Y | endIn G Y e ∈ Y₁}
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨e, hsY, htY⟩, -, rfl⟩ ⟨heCut, -⟩
    exact heCut (iff_of_true hsY htY)
  have hunion : G.edgeCut Y₁ = A ∪ B := by
    ext e
    constructor
    · intro he₁
      by_cases heY : e ∈ G.edgeCut Y
      · right
        refine ⟨heY, ?_⟩
        rw [mem_edgeCut] at he₁ heY
        dsimp only [endIn]
        split_ifs with hs
        · by_contra hs₁
          have ht₁ : G.tgt e ∈ Y₁ := by tauto
          exact heY (iff_of_true hs (hY₁ ht₁))
        · by_contra ht₁
          have hs₁ : G.src e ∈ Y₁ := by tauto
          exact hs (hY₁ hs₁)
      · left
        rw [mem_edgeCut, not_not] at heY
        by_cases hsY : G.src e ∈ Y
        · have htY : G.tgt e ∈ Y := heY.mp hsY
          exact ⟨⟨e, hsY, htY⟩, he₁, rfl⟩
        · exfalso
          have htY : G.tgt e ∉ Y := fun h => hsY (heY.mpr h)
          have hs₁ : G.src e ∉ Y₁ := fun h => hsY (hY₁ h)
          have ht₁ : G.tgt e ∉ Y₁ := fun h => htY (hY₁ h)
          exact he₁ (iff_of_false hs₁ ht₁)
    · rintro (⟨⟨e, hsY, htY⟩, he₁, rfl⟩ | ⟨heY, hend₁⟩)
      · exact he₁
      · rw [mem_edgeCut] at heY ⊢
        dsimp only [endIn] at hend₁
        split_ifs at hend₁ with hs
        · exact fun h => heY (iff_of_true hs (hY₁ (h.mp hend₁)))
        · exact fun h => hs (hY₁ (h.mpr hend₁))
  rw [hunion, ncard_union_eq hdisj (toFinite _) (toFinite _),
    ncard_image_of_injective _ Subtype.val_injective]

/-- Real-cast decomposition of `G.edgeCut Y₁` for a subset `Y₁ ⊆ Y`. -/
theorem ncard_edgeCut_sub_cast_eq [Finite E] {G : Multigraph V E} {Y Y₁ : Set V}
    (hY₁ : Y₁ ⊆ Y) :
    ((G.edgeCut Y₁).ncard : ℝ) =
      (((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard : ℝ) +
        ({e ∈ G.edgeCut Y | endIn G Y e ∈ Y₁}.ncard : ℝ) := by
  exact_mod_cast ncard_edgeCut_sub_eq (G := G) hY₁

/-- Summing boundary incidences over vertices in `X` counts `G.edgeCut X` exactly once per edge. -/
theorem sum_ncard_incidence_edgeCut [Finite E] {G : Multigraph V E} (X : Set V) [Fintype X] :
    ∑ x : X, (G.incidenceSet x.val ∩ G.edgeCut X).ncard = (G.edgeCut X).ncard := by
  classical
  have := Fintype.ofFinite E
  rw [sum_ncard_incidence_inter G Subtype.val (G.edgeCut X), ncard_eq_toFinset_card']
  calc
    _ = ∑ _e ∈ (G.edgeCut X).toFinset, 1 := Finset.sum_congr rfl fun e he => by
      have heCut := mem_toFinset.mp he
      have hm := endIn_mem heCut
      have hinc := mem_incidenceSet_endIn G X e
      have hsingleton : (Finset.univ.filter fun x : X => e ∈ G.incidenceSet x.val) =
          {⟨endIn G X e, hm⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
        exact ⟨fun hx => eq_endIn heCut x.property hx, fun h => h ▸ hinc⟩
      rw [hsingleton, Finset.card_singleton]
    _ = _ := by simp

/-- The second part of a partition `S = T ∪ U` has the remaining cardinality. -/
theorem ncard_eq_sub_of_union {α : Type*} [Finite α] {S T U : Set α}
    (hTU : Disjoint T U) (h : T ∪ U = S) : (U.ncard : ℝ) = S.ncard - T.ncard := by
  rw [← h, ncard_union_eq hTU (toFinite _) (toFinite _)]
  push_cast
  ring

/-- Splitting `X = X₁ ⊔ X₂` splits the cut edges of `X` by the part containing their end in
`X`. -/
theorem ncard_edgeCut_endIn_eq_sub [Finite E] {G : Multigraph V E}
    {X X₁ X₂ : Set V} (hd : Disjoint X₁ X₂) (hu : X₁ ∪ X₂ = X) :
    ({e ∈ G.edgeCut X | endIn G X e ∈ X₂}.ncard : ℝ) =
      (G.edgeCut X).ncard - ({e ∈ G.edgeCut X | endIn G X e ∈ X₁}.ncard : ℝ) := by
  refine ncard_eq_sub_of_union (disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp hd h1.2 h2.2) ?_
  ext e
  refine ⟨by rintro (h | h) <;> exact h.1, fun he => ?_⟩
  have hmem : endIn G X e ∈ X₁ ∪ X₂ := by
    rw [hu]
    exact endIn_mem he
  rcases hmem with h | h
  exacts [Or.inl ⟨he, h⟩, Or.inr ⟨he, h⟩]

/-- Two complementary parts summing to `t` with `|a - t / 2| < c` are each at most
`t / 2 + c`. -/
theorem le_half_add_of_abs_lt {a b t c : ℝ} (hb : b = t - a) (habs : |a - 1 / 2 * t| < c) :
    a ≤ 1 / 2 * t + c ∧ b ≤ 1 / 2 * t + c := by
  have ⟨h1, h2⟩ := abs_lt.mp habs
  exact ⟨by linarith only [h2], by linarith only [h1, hb]⟩

end InducedCut

/-! ### Gaussian projection symmetry and `lowSide` measurability -/

section GaussianLowSide

variable {V E : Type*}

/-- Under `Measure.pi (gaussianReal 0 1)`, `{ω | ⟪u, ω⟫ < t}` has probability `Φ(t)`. -/
private theorem measureReal_inner_lt_eq_cdf {ι : Type*} [Fintype ι] {u : EuclideanSpace ℝ ι}
    (hu : ‖u‖ = 1) (t : ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {ω | ⟪u, WithLp.toLp 2 ω⟫ < t} =
      cdf (gaussianReal 0 1) t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hpre : {ω : ι → ℝ | ⟪u, WithLp.toLp 2 ω⟫ < t} =
      (fun ω => ⟪u, WithLp.toLp 2 ω⟫) ⁻¹' Iio t := rfl
  rw [hpre, (measurePreserving_inner_toLp_pi_gaussianReal_of_norm_eq_one hu).measureReal_preimage
    measurableSet_Iio.nullMeasurableSet, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]

/-- Negation preserves the product standard Gaussian measure. -/
private theorem measurePreserving_neg_pi_gaussianReal {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun ω : ι → ℝ => -ω)
      (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  change MeasurePreserving (fun (ω : ι → ℝ) i => -ω i) _ _
  refine ⟨by fun_prop, ?_⟩
  simpa [gaussianReal_zero_map_neg] using
    (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) fun _ => measurable_neg.aemeasurable)

/-- Edge scores are odd functions of the Gaussian sample `ω`. -/
private theorem edgeScore_neg [Fintype V] (G : Multigraph V E) (q : ℝ) (R : ℕ) (ω : V → ℝ)
    (e : E) : edgeScore G q R (-ω) e = -edgeScore G q R ω e := by
  simp only [edgeScore]
  have hlp : WithLp.toLp 2 (-ω) = -WithLp.toLp 2 ω := rfl
  rw [hlp, inner_neg_right]

/-- Measurability of `lowSide` at any threshold `t`. -/
theorem measurableSet_lowSide [Fintype V] [Finite E]
    (G : Multigraph V E) (q : ℝ) (R : ℕ) (t : ℝ) (v : V) :
    MeasurableSet {ω : V → ℝ | v ∈ lowSide G (edgeScore G q R ω) t} := by
  classical
  have := Fintype.ofFinite E
  let s := (G.incidenceSet v).toFinset
  have heq : {ω : V → ℝ | v ∈ lowSide G (edgeScore G q R ω) t} =
      ⋃ p ∈ s.offDiag,
        {ω | edgeScore G q R ω p.1 < t} ∩ {ω | edgeScore G q R ω p.2 < t} := by
    ext ω
    have hcard_eq : {e ∈ G.incidenceSet v | edgeScore G q R ω e < t}.ncard =
        (s.filter fun e => edgeScore G q R ω e < t).card := by
      rw [← ncard_coe_finset]
      congr 1
      ext e
      simp [s]
    simp only [mem_lowSide, mem_ofPred_eq, hcard_eq, mem_iUnion, mem_inter_iff, Finset.mem_offDiag]
    constructor
    · intro h2
      obtain ⟨e₁, e₂, he₁, he₂, hne⟩ :=
        Finset.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
      obtain ⟨h1s, ht1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨h2s, ht2⟩ := Finset.mem_filter.mp he₂
      exact ⟨(e₁, e₂), ⟨h1s, h2s, hne⟩, ht1, ht2⟩
    · rintro ⟨⟨e₁, e₂⟩, ⟨h1s, h2s, hne⟩, ht1, ht2⟩
      have hsub : ({e₁, e₂} : Finset E) ⊆ s.filter fun e => edgeScore G q R ω e < t := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he2
        · exact Finset.mem_filter.mpr ⟨h1s, ht1⟩
        · rw [Finset.mem_singleton.mp he2]
          exact Finset.mem_filter.mpr ⟨h2s, ht2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle
      exact hle
  rw [heq]
  exact s.offDiag.measurableSet_biUnion fun p _ =>
    (measurableSet_lt (measurable_edgeScore q R p.1) measurable_const).inter
      (measurableSet_lt (measurable_edgeScore q R p.2) measurable_const)

/-- Locality of `lowSide`: depends only on `closedBall G.toSimpleGraph v (R + 1)`. -/
theorem dependsOn_lowSide [Fintype V] (G : Multigraph V E) (q : ℝ) (R : ℕ)
    (t : ℝ) (v : V) :
    DependsOn (fun ω : V → ℝ => v ∈ lowSide G (edgeScore G q R ω) t)
      (closedBall G.toSimpleGraph v (R + 1)) := by
  intro ω₁ ω₂ hω
  simp only [mem_lowSide]
  have hset : {e ∈ G.incidenceSet v | edgeScore G q R ω₁ e < t} =
      {e ∈ G.incidenceSet v | edgeScore G q R ω₂ e < t} := by
    ext e
    exact and_congr_right fun he => by rw [edgeScore_congr he hω]
  rw [hset]

/-- At a degree-`3` vertex `v` of a loopless subcubic multigraph `G`, `v` belongs to
`lowSide G (edgeScore G q R ·) 0` with probability `1 / 2`. -/
theorem measureReal_lowSide_zero_eq_half [Fintype V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (hdeg : G.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : -1 < ρ₀) (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    {v : V} (hv : (G.incidenceSet v).ncard = 3) :
    (Measure.pi fun _ : V => gaussianReal 0 1).real
      {ω | v ∈ lowSide G (edgeScore G q R ω) 0} = 1 / 2 := by
  classical
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  obtain ⟨e₀, e₁, e₂, h01, h02, h12, hinc⟩ := ncard_eq_three.mp hv
  set A : Set (V → ℝ) := {ω | v ∈ lowSide G (edgeScore G q R ω) 0}
  have hcount (ω : V → ℝ) (p : E → Prop) [DecidablePred p] :
      {e ∈ G.incidenceSet v | p e}.ncard =
        (if p e₀ then 1 else 0) + (if p e₁ then 1 else 0) + (if p e₂ then 1 else 0) := by
    have hs : {e ∈ G.incidenceSet v | p e} = ↑(({e₀, e₁, e₂} : Finset E).filter p) := by
      ext e
      simp [hinc]
    rw [hs, ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton, add_assoc]
  -- `A` and `-A` are disjoint with equal measure, and together cover the complement of a null set.
  have hAm : MeasurableSet A := measurableSet_lowSide G q R 0 v
  have hmap_eq : P.real ((fun ω : V → ℝ => -ω) ⁻¹' A) = P.real A :=
    measurePreserving_neg_pi_gaussianReal.measureReal_preimage hAm.nullMeasurableSet
  set Z : Set (V → ℝ) :=
    {ω | edgeScore G q R ω e₀ = 0} ∪ {ω | edgeScore G q R ω e₁ = 0} ∪
      {ω | edgeScore G q R ω e₂ = 0}
  have hZ0 : P.real Z = 0 := by
    have hz (e : E) : P.real {ω | edgeScore G q R ω e = 0} = 0 :=
      measureReal_pi_gaussianReal_inner_eq_zero (norm_edgeVector hloop hdeg hq hρ₀ hρ e)
    have hle : P.real Z ≤ P.real {ω | edgeScore G q R ω e₀ = 0} +
        P.real {ω | edgeScore G q R ω e₁ = 0} + P.real {ω | edgeScore G q R ω e₂ = 0} :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    rw [hz e₀, hz e₁, hz e₂] at hle
    exact le_antisymm (by linarith) measureReal_nonneg
  have hdisj : Disjoint A ((fun ω : V → ℝ => -ω) ⁻¹' A) := by
    refine disjoint_left.mpr fun ω h1 h2 => ?_
    rw [mem_preimage] at h2
    simp only [A, mem_lowSide, mem_ofPred_eq, edgeScore_neg, neg_lt_zero] at h1 h2
    rw [hcount ω] at h1
    rw [hcount ω] at h2
    split_ifs at h1 h2 <;> linarith
  have hcover : (Set.univ : Set (V → ℝ)) ⊆ A ∪ ((fun ω : V → ℝ => -ω) ⁻¹' A) ∪ Z := by
    intro ω _
    by_cases hZ : ω ∈ Z
    · exact Or.inr hZ
    · left
      simp only [Z, mem_union, mem_ofPred_eq, not_or] at hZ
      obtain ⟨⟨hne0, hne1⟩, hne2⟩ := hZ
      simp only [A, mem_lowSide, mem_union, mem_preimage, mem_ofPred_eq, edgeScore_neg, neg_lt_zero]
      rw [hcount ω, hcount ω]
      rcases lt_or_gt_of_ne hne0 with h0 | h0 <;>
        rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
        rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
        (split_ifs <;> omega)
  have hunion_eq : P.real (A ∪ (fun ω : V → ℝ => -ω) ⁻¹' A) = 2 * P.real A := by
    rw [measureReal_union hdisj (hAm.preimage (by fun_prop)), hmap_eq]
    ring
  have hle1 : 2 * P.real A ≤ 1 := hunion_eq ▸ measureReal_le_one
  have hge1 : 1 ≤ 2 * P.real A := by
    have h2 : P.real Set.univ ≤ P.real (A ∪ (fun ω : V → ℝ => -ω) ⁻¹' A) + P.real Z :=
      (measureReal_mono hcover (measure_lt_top P _).ne).trans (measureReal_union_le _ _)
    rw [probReal_univ, hunion_eq, hZ0, add_zero] at h2
    exact h2
  linarith

end GaussianLowSide

/-! ### Lyapunov potential and greedy `1`-vertex flips -/

section GreedyFlips

variable {V E : Type*}

/-- The depth-one Lyapunov potential `μ * |S| + (1 / 2 - μ) * |G.edgeCut S|`. -/
noncomputable def lyap (μ : ℝ) (G : Multigraph V E) (S : Set V) : ℝ :=
  μ * (S.ncard : ℝ) + (1 / 2 - μ) * ((G.edgeCut S).ncard : ℝ)

/-- Defining formula for `lyap`. -/
theorem lyap_def (μ : ℝ) (G : Multigraph V E) (S : Set V) :
    lyap μ G S = μ * (S.ncard : ℝ) + (1 / 2 - μ) * ((G.edgeCut S).ncard : ℝ) := by
  rfl

/-- Lyapunov potential of the complement `Sᶜ`, using `G.edgeCut Sᶜ = G.edgeCut S`. -/
private theorem lyap_compl (μ : ℝ) (G : Multigraph V E) (S : Set V) :
    lyap μ G Sᶜ = μ * ((Sᶜ).ncard : ℝ) + (1 / 2 - μ) * ((G.edgeCut S).ncard : ℝ) := by
  rw [lyap_def, G.edgeCut_compl]

/-- Moving a vertex `v ∉ A` into `A` changes `G.edgeCut` according to
`|∂(insert v A)| + 2 |inc(v) ∩ ∂A| = 3 + |∂A|`. -/
private theorem ncard_edgeCut_insert_add [Finite E] {G : Multigraph V E} (hloop : G.Loopless)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) {A : Set V} {v : V} (hv : v ∉ A) :
    (G.edgeCut (insert v A)).ncard + 2 * (G.incidenceSet v ∩ G.edgeCut A).ncard =
      3 + (G.edgeCut A).ncard := by
  have hdisj : Disjoint ({v} : Set V) A := disjoint_singleton_left.mpr hv
  have hu := G.ncard_edgeCut_union_add hdisj (toFinite _) (toFinite _)
  rw [singleton_union, G.edgeCut_singleton hloop v, h3 v] at hu
  exact hu

/-- `FlipLe μ G T S` records that `T` is no worse than `S` in cut size, both Lyapunov potentials,
and both `|X| + |∂X|` totals. -/
private structure FlipLe (μ : ℝ) (G : Multigraph V E) (T S : Set V) : Prop where
  cut_le : (G.edgeCut T).ncard ≤ (G.edgeCut S).ncard
  lyap_le : lyap μ G T ≤ lyap μ G S
  lyap_compl_le : lyap μ G Tᶜ ≤ lyap μ G Sᶜ
  card_add_cut_le : T.ncard + (G.edgeCut T).ncard ≤ S.ncard + (G.edgeCut S).ncard
  compl_card_add_cut_le : (Tᶜ).ncard + (G.edgeCut T).ncard ≤ (Sᶜ).ncard + (G.edgeCut S).ncard

private theorem FlipLe.refl {μ : ℝ} {G : Multigraph V E} (S : Set V) : FlipLe μ G S S :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem FlipLe.trans {μ : ℝ} {G : Multigraph V E} {U T S : Set V}
    (hUT : FlipLe μ G U T) (hTS : FlipLe μ G T S) : FlipLe μ G U S :=
  ⟨hUT.cut_le.trans hTS.cut_le,
    hUT.lyap_le.trans hTS.lyap_le,
    hUT.lyap_compl_le.trans hTS.lyap_compl_le,
    hUT.card_add_cut_le.trans hTS.card_add_cut_le,
    hUT.compl_card_add_cut_le.trans hTS.compl_card_add_cut_le⟩

private theorem FlipLe.compl {μ : ℝ} {G : Multigraph V E} {T S : Set V}
    (h : FlipLe μ G T S) : FlipLe μ G Tᶜ Sᶜ where
  cut_le := by simpa only [G.edgeCut_compl] using h.cut_le
  lyap_le := h.lyap_compl_le
  lyap_compl_le := by simpa only [compl_compl] using h.lyap_le
  card_add_cut_le := by simpa only [G.edgeCut_compl] using h.compl_card_add_cut_le
  compl_card_add_cut_le := by simpa only [compl_compl, G.edgeCut_compl] using h.card_add_cut_le

/-- Result of greedy `1`-vertex flips starting from `A₀`: preserves all five `FlipLe` quantities
and leaves at most one incident cut edge at every vertex on either side. -/
private structure GreedyFlipped (μ : ℝ) (G : Multigraph V E) (A₀ A : Set V) : Prop
    extends FlipLe μ G A A₀ where
  cut_deg_le_one : ∀ v ∈ A, (G.incidenceSet v ∩ G.edgeCut A).ncard ≤ 1
  compl_cut_deg_le_one : ∀ v ∈ Aᶜ, (G.incidenceSet v ∩ G.edgeCut A).ncard ≤ 1

/-- **Greedy `1`-vertex flips.** Starting from any subset `A₀` of a finite loopless cubic
multigraph `G` and any `μ ≤ 3 / 20`, repeatedly moving vertices with at least two incident cut
edges to the opposite side yields `A*` satisfying `GreedyFlipped μ G A₀ A*`. -/
private theorem exists_greedy_flipped [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) {μ : ℝ}
    (hμ : μ ≤ 3 / 20) (A₀ : Set V) :
    ∃ A : Set V, GreedyFlipped μ G A₀ A := by
  obtain ⟨A, hA, hmin⟩ := (measure fun S : Set V => (G.edgeCut S).ncard).wf.has_min
    {S | FlipLe μ G S A₀} ⟨A₀, FlipLe.refl A₀⟩
  have hno {T : Set V} (hT : FlipLe μ G T A) (hlt : (G.edgeCut T).ncard < (G.edgeCut A).ncard) :
      False :=
    hmin T (hT.trans hA) hlt
  -- Flipping `v ∉ S` into `S` when `2 ≤ |inc(v) ∩ ∂S|` strictly reduces the cut and keeps `FlipLe`.
  have step_insert {S : Set V} {v : V} (hv : v ∉ S)
      (h2 : 2 ≤ (G.incidenceSet v ∩ G.edgeCut S).ncard) :
      (G.edgeCut (insert v S)).ncard < (G.edgeCut S).ncard ∧ FlipLe μ G (insert v S) S := by
    have hcut := ncard_edgeCut_insert_add hloop h3 hv
    have hins : (insert v S).ncard = S.ncard + 1 := ncard_insert_of_notMem hv (toFinite S)
    have hcompl : (Sᶜ).ncard = ((insert v S)ᶜ).ncard + 1 := by
      have hv_not : v ∉ (insert v S)ᶜ := by simp
      rw [← ncard_insert_of_notMem hv_not (toFinite _)]
      congr 1
      ext x
      by_cases hx : x = v <;> simp [hx, hv]
    have hlt : (G.edgeCut (insert v S)).ncard + 1 ≤ (G.edgeCut S).ncard := by omega
    refine ⟨by omega, ⟨by omega, ?_, ?_, by omega, by omega⟩⟩
    · simp only [lyap_def, hins]
      cast_nlinarith only [hμ, hlt]
    · simp only [lyap_compl, hcompl]
      cast_nlinarith only [hμ, hlt]
  refine ⟨A, ⟨hA, fun v hv => ?_, fun v hv => ?_⟩⟩ <;>
    by_contra hgt
  · have h2 : 2 ≤ (G.incidenceSet v ∩ G.edgeCut Aᶜ).ncard := by
      rw [G.edgeCut_compl]
      omega
    obtain ⟨hlt, hle⟩ := step_insert (S := Aᶜ) (v := v) (by simpa using hv) h2
    rw [G.edgeCut_compl] at hlt
    exact hno (by simpa only [compl_compl] using hle.compl) (by rwa [G.edgeCut_compl])
  · obtain ⟨hlt, hle⟩ := step_insert hv (by omega)
    exact hno hle hlt

end GreedyFlips

/-! ### Level-zero off-median cut + greedy flips -/

section LevelZeroPartition

variable {V E : Type*}

/-- A level-zero partition `V = left ⊔ right` of a cubic multigraph whose parts have bounded size,
cut, Lyapunov potential `lyap gaussianCoefficient G`, and at most one cut edge incident to every
vertex on either side. -/
structure LevelZeroPartition (G : Multigraph V E) (t₀ δ : ℝ)
    (left right : Set V) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint left right
  /-- The two parts cover all vertices. -/
  union_eq_univ : left ∪ right = Set.univ
  /-- Vertex bound on the first part. -/
  left_card_le : (left.ncard : ℝ) ≤ 43 / 50 * Nat.card V
  /-- Vertex bound on the second part. -/
  right_card_le : (right.ncard : ℝ) ≤ 43 / 50 * Nat.card V
  /-- Cut bound on the first part (and hence on the second by complementation). -/
  edgeCut_left_le : ((G.edgeCut left).ncard : ℝ) ≤ (carvingAt t₀ + δ) * Nat.card V
  /-- Lyapunov bound on the first part. -/
  lyap_left_le : lyap gaussianCoefficient G left ≤ (carvingAt t₀ + δ / 4) * Nat.card V
  /-- Lyapunov bound on the second part. -/
  lyap_right_le : lyap gaussianCoefficient G right ≤ (carvingAt t₀ + δ / 4) * Nat.card V
  /-- Every vertex in `left` has at most one incident cut edge. -/
  left_cut_deg_le_one : ∀ v ∈ left, (G.incidenceSet v ∩ G.edgeCut left).ncard ≤ 1
  /-- Every vertex in `right` has at most one incident cut edge. -/
  right_cut_deg_le_one : ∀ v ∈ right, (G.incidenceSet v ∩ G.edgeCut right).ncard ≤ 1

/-- The right part of a `LevelZeroPartition` has the same cut bound as the left part. -/
theorem LevelZeroPartition.edgeCut_right_le {G : Multigraph V E} {t₀ δ : ℝ}
    {left right : Set V} (h : LevelZeroPartition G t₀ δ left right) :
    ((G.edgeCut right).ncard : ℝ) ≤ (carvingAt t₀ + δ) * Nat.card V := by
  have hr : right = leftᶜ := (IsCompl.of_eq h.disjoint.eq_bot h.union_eq_univ).compl_eq.symm
  rw [hr, G.edgeCut_compl]
  exact h.edgeCut_left_le

/-- Probabilistic concentration step for level zero: there exists a Gaussian sample `ω` whose edge
scores simultaneously concentrate `E_{< t₀}` around `(3 / 2) Φ(t₀) |V|` and bound the straddling
vertex count `S_{t₀}` by `(exp (-t₀ ^ 2 / 2) * gaussianCoefficient + 3 δ / 16) |V|`. -/
private theorem exists_levelZero_sample [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {t₀ δ : ℝ} (hδ : 0 < δ) {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (hstrad : straddleBound ρ₀ ≤ gaussianCoefficient + δ / 8)
    (large : 3 * (vertexOverlap 3 R : ℝ) / (δ / 16) ^ 2 < Nat.card V) :
    ∃ score : E → ℝ,
      |({e : E | score e < t₀}.ncard : ℝ) -
          3 / 2 * (Nat.card V : ℝ) * cdf (gaussianReal 0 1) t₀| < δ / 16 * Nat.card V ∧
      ({v : V | G.EdgeStraddles score t₀ v}.ncard : ℝ) ≤
        (exp (-t₀ ^ 2 / 2) * gaussianCoefficient + 3 * δ / 16) * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set h : ℝ := (Nat.card V : ℝ)
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  have hdeg : G.MaxDegreeLE 3 := fun v => (h3 v).le
  set η₀ := δ / 16
  set c : ℝ := η₀ * h
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  set D := vertexOverlap 3 R
  -- Second-moment deviation bounds for `E_{< t₀}` and `S_{t₀}`.
  let Ae : E → Set (V → ℝ) := fun e => {ω | edgeScore G q R ω e < t₀}
  let As : V → Set (V → ℝ) := fun v => straddleEvent G q R t₀ v
  have hdevE : P.real (deviation Ae c) ≤ (Fintype.card E : ℝ) * D / c ^ 2 :=
    measureReal_deviation_le
      (fun e => measurableSet_lt (measurable_edgeScore q R e) measurable_const)
      (fun e => closedBall G.toSimpleGraph (G.src e) (R + 1))
      (fun _ _ _ hω => by simp only [mem_ofPred_eq, edgeScore_congr (Or.inl rfl) hω])
      (fun e => card_not_disjoint_closedBall_src_le hdeg R e) (by positivity)
  have hdevS : P.real (deviation As c) ≤ (Fintype.card V : ℝ) * D / c ^ 2 :=
    measureReal_deviation_le (fun v => measurableSet_straddleEvent q R t₀ v)
      (fun v => closedBall G.toSimpleGraph v (R + 1)) (fun v => dependsOn_straddleEvent q R t₀ v)
      (fun v => card_not_disjoint_closedBall_le hdeg (by norm_num) R v) (by positivity)
  have hE_card : (Fintype.card E : ℝ) = 3 / 2 * h := by
    have hr := two_mul_card_edges_eq_cubic hloop h3
    rw [Nat.card_eq_fintype_card (α := E)] at hr
    cast_linarith only [hr, (rfl : h = (Nat.card V : ℝ))]
  have hV_card : (Fintype.card V : ℝ) = h := by rw [← Nat.card_eq_fintype_card]
  rw [hE_card] at hdevE
  rw [hV_card] at hdevS
  have h52 : 5 / 2 * (D : ℝ) / η₀ ^ 2 < h :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      (sq_nonneg _)).trans_lt large
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one
    (((measureReal_union_le _ _).trans (add_le_add hdevE hdevS)).trans_lt
      (by
        calc _ = 5 / 2 * D * h / c ^ 2 := by ring
          _ < 1 := mul_div_mul_sq_lt_one (by positivity : η₀ ≠ 0) hh_pos h52))
  obtain ⟨hωE, hωS⟩ := not_or.mp hω
  refine ⟨edgeScore G q R ω, ?_, ?_⟩
  -- Two-sided bound on `E_{< t₀}` and upper bound on `S_{t₀}`.
  · have hpe (e : E) : P.real (Ae e) = cdf (gaussianReal 0 1) t₀ :=
      measureReal_inner_lt_eq_cdf
        (norm_edgeVector hloop hdeg hq (by linarith only [hρ₀]) hρ e) t₀
    have hmean_E : ∑ e : E, P.real (Ae e) = 3 / 2 * h * cdf (gaussianReal 0 1) t₀ := by
      simp_rw [hpe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card]
    have hnot : ¬c ≤ |∑ e : E, (Ae e).indicator 1 ω - ∑ e : E, P.real (Ae e)| := hωE
    rwa [not_le, ← ncard_eq_sum_indicator, hmean_E] at hnot
  · have hexp_le1 : exp (-t₀ ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only)
    have hmean_S : ∑ v : V, P.real (As v) ≤ h * (exp (-t₀ ^ 2 / 2) * straddleBound ρ₀) :=
      (Finset.sum_le_sum fun v _ =>
        measureReal_straddleEvent_le_exp_mul hloop h3 hq hρ₀ hρ t₀ v).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV_card])
    have hprod : exp (-t₀ ^ 2 / 2) * straddleBound ρ₀ ≤
        exp (-t₀ ^ 2 / 2) * gaussianCoefficient + δ / 8 := by
      linarith only [mul_le_mul_of_nonneg_left hstrad (exp_pos (-t₀ ^ 2 / 2)).le,
        mul_le_mul_of_nonneg_right hexp_le1 (by positivity : (0 : ℝ) ≤ δ / 8)]
    have h1 : ({v : V | G.EdgeStraddles (edgeScore G q R ω) t₀ v}.ncard : ℝ) <
        ∑ v : V, P.real (As v) + c := ncard_lt_of_notMem_deviation (A := As) hωS
    have hc_eq : c = δ / 16 * h := rfl
    linarith only [h1, hmean_S, mul_le_mul_of_nonneg_left hprod hh_pos.le, hc_eq]

/-- Algebraic cancellation step for the level-zero Lyapunov bound: expressing a side's size as
`base + kIn / 3 - kOut / 3` cancels the straddling terms inside `μ * sCard + (1 / 2 - μ) * bCard`
against `carvingAt t₀`. -/
private theorem lyap_side_le_carvingAt {t₀ δ h sCard bCard kOut kIn sTot : ℝ} (base : ℝ)
    (hδ : 0 < δ) (hh_pos : 0 < h) (hkOut0 : 0 ≤ kOut)
    (hcut_b : bCard ≤ kOut + kIn) (hksum : kOut + kIn = sTot)
    (hs_eq : sCard = base + 1 / 3 * kIn - 1 / 3 * kOut)
    (hbase : base ≤ (1 - cdf (gaussianReal 0 1) t₀) * h + δ / 16 * h)
    (hS_upper : sTot ≤ (exp (-t₀ ^ 2 / 2) * gaussianCoefficient + 3 * δ / 16) * h) :
    gaussianCoefficient * sCard + (1 / 2 - gaussianCoefficient) * bCard ≤
      (carvingAt t₀ + δ / 4) * h := by
  set μ := gaussianCoefficient
  have hμ_pos : 0 < μ := gaussianCoefficient_pos
  have hμ_lt : μ < 3 / 20 := gaussianCoefficient_lt_three_twentieths
  have hδh_nonneg : 0 ≤ δ * h := mul_nonneg hδ.le hh_pos.le
  have hμ_δ : μ * (δ / 16 * h) ≤ 3 / 20 * (δ / 16 * h) :=
    mul_le_mul_of_nonneg_right hμ_lt.le (by positivity)
  have hcoef_δ : (1 / 2 - 2 / 3 * μ) * (3 * δ / 16 * h) ≤ 1 / 2 * (3 * δ / 16 * h) :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ_pos]) (by positivity)
  have hcarv_r : (μ * (1 - cdf (gaussianReal 0 1) t₀) +
      (1 / 2 - 2 / 3 * μ) * (exp (-t₀ ^ 2 / 2) * μ)) * h ≤ carvingAt t₀ * h :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le
  have h4 : (1 / 2 - 2 / 3 * μ) * sTot ≤
      (1 / 2 - 2 / 3 * μ) * (exp (-t₀ ^ 2 / 2) * μ * h) + 1 / 2 * (3 * δ / 16 * h) := by
    have hm := mul_le_mul_of_nonneg_left hS_upper
      (by linarith only [hμ_lt] : 0 ≤ 1 / 2 - 2 / 3 * μ)
    linarith only [hm, hcoef_δ]
  have hcut_m : (1 / 2 - μ) * bCard ≤ (1 / 2 - μ) * (kOut + kIn) :=
    mul_le_mul_of_nonneg_left hcut_b (by linarith only [hμ_lt])
  have hk_m : μ * (1 / 3 * kIn - 1 / 3 * kOut) + (1 / 2 - μ) * (kOut + kIn) ≤
      (1 / 2 - 2 / 3 * μ) * (kOut + kIn) := by
    have hp : 0 ≤ μ * kOut := mul_nonneg hμ_pos.le hkOut0
    linarith only [hp]
  have hbase_m : μ * base ≤
      μ * ((1 - cdf (gaussianReal 0 1) t₀) * h) + 3 / 20 * (δ / 16 * h) := by
    have hm := mul_le_mul_of_nonneg_left hbase hμ_pos.le
    linarith only [hm, hμ_δ]
  have hsplit : μ * sCard = μ * base + μ * (1 / 3 * kIn - 1 / 3 * kOut) := by
    rw [hs_eq]
    ring
  rw [hsplit]
  have hm_eq : (1 / 2 - 2 / 3 * μ) * (kOut + kIn) = (1 / 2 - 2 / 3 * μ) * sTot := by
    rw [hksum]
  linarith only [hcut_m, hk_m, hm_eq, hbase_m, h4, hcarv_r, hδh_nonneg]

/-- **Level-zero off-median cut and greedy `1`-vertex flips.** For `t₀ ∈ [-3 / 10, 0]` and
`0 < δ ≤ 1 / 1000`, some sample `ω` followed by greedy flips partitions `V = A* ⊔ R*` satisfying
`LevelZeroPartition G t₀ δ A* R*`. -/
theorem exists_levelZero_partition [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-3 / 10 : ℝ) 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ_small : δ ≤ 1 / 1000)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (hstrad : straddleBound ρ₀ ≤ gaussianCoefficient + δ / 8)
    (large : 3 * (vertexOverlap 3 R : ℝ) / (δ / 16) ^ 2 < Nat.card V) :
    ∃ A Rset : Set V, LevelZeroPartition G t₀ δ A Rset := by
  classical
  set h : ℝ := (Nat.card V : ℝ)
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  obtain ⟨score, hE_abs, hS_upper⟩ :=
    exists_levelZero_sample hloop h3 hδ hq hρ₀ hρ hstrad large
  -- Combinatorial identities for `A₀ = lowSide G score t₀`.
  set A₀ := lowSide G score t₀
  set E_lt := {e : E | score e < t₀}.ncard
  set k₁ := {v : V | v ∉ A₀ ∧ G.EdgeStraddles score t₀ v}.ncard
  set k₂ := {v : V | v ∈ A₀ ∧ G.EdgeStraddles score t₀ v}.ncard
  set S_tot := {v : V | G.EdgeStraddles score t₀ v}.ncard
  have hk_sum_r : (k₁ : ℝ) + (k₂ : ℝ) = (S_tot : ℝ) := by
    exact_mod_cast ncard_straddle_split A₀ score t₀
  have hcut_r : ((G.edgeCut A₀).ncard : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by
    exact_mod_cast ncard_edgeCut_lowSide_le h3 score t₀
  have hhalf_r : 2 * (E_lt : ℝ) + (k₂ : ℝ) = 3 * (A₀.ncard : ℝ) + (k₁ : ℝ) := by
    exact_mod_cast two_mul_ncard_score_lt_eq hloop h3 score t₀
  have hcompl_r : (A₀.ncard : ℝ) + ((A₀ᶜ).ncard : ℝ) = h := by
    rw [← Nat.cast_add, ncard_add_ncard_compl]
  -- Bounds on `A₀` and `A₀ᶜ` before greedy flips.
  set μ := gaussianCoefficient
  have hμ_pos : 0 < μ := gaussianCoefficient_pos
  have hμ_lt : μ < 3 / 20 := gaussianCoefficient_lt_three_twentieths
  have hcdf_half : cdf (gaussianReal 0 1) t₀ ≤ 1 / 2 := by
    have h0 : cdf (gaussianReal 0 1) 0 = 2⁻¹ := cdf_gaussianReal_zero_zero one_ne_zero
    have hm := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ht₀.2
    linarith only [h0, hm]
  have hcdf_13_20 : 1 - cdf (gaussianReal 0 1) t₀ ≤ 13 / 20 :=
    one_sub_cdf_le_13_twentieths ht₀.1
  have hk1_0 : 0 ≤ (k₁ : ℝ) := Nat.cast_nonneg _
  have hk2_0 : 0 ≤ (k₂ : ℝ) := Nat.cast_nonneg _
  obtain ⟨hE_lo, hE_hi⟩ := abs_lt.mp hE_abs
  have hδh_nonneg : 0 ≤ δ * h := mul_nonneg hδ.le hh_pos.le
  have hcomm : h * cdf (gaussianReal 0 1) t₀ = cdf (gaussianReal 0 1) t₀ * h := mul_comm _ _
  have hlyap_A₀ : lyap μ G A₀ ≤ (carvingAt t₀ + δ / 4) * h := by
    have hcdf_le : cdf (gaussianReal 0 1) t₀ * h ≤ (1 - cdf (gaussianReal 0 1) t₀) * h :=
      mul_le_mul_of_nonneg_right (by linarith only [hcdf_half]) hh_pos.le
    exact lyap_side_le_carvingAt (2 / 3 * (E_lt : ℝ)) hδ hh_pos hk1_0 hcut_r hk_sum_r
      (by linarith only [hhalf_r]) (by linarith only [hE_hi, hcdf_le, hcomm, hδh_nonneg]) hS_upper
  have hlyap_R₀ : lyap μ G A₀ᶜ ≤ (carvingAt t₀ + δ / 4) * h := by
    rw [lyap_compl]
    exact lyap_side_le_carvingAt (h - 2 / 3 * (E_lt : ℝ)) hδ hh_pos hk2_0
      (by linarith only [hcut_r]) (by linarith only [hk_sum_r])
      (by linarith only [hcompl_r, hhalf_r])
      (by linarith only [hE_lo, hcomm, hδh_nonneg]) hS_upper
  have hexp_le1 : exp (-t₀ ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only)
  have hδh : δ * h ≤ 1 / 1000 * h := mul_le_mul_of_nonneg_right hδ_small hh_pos.le
  have hS_151 : (S_tot : ℝ) ≤ 151 / 1000 * h := by
    linarith only [hS_upper, hδh, mul_le_mul_of_nonneg_right
      (mul_le_mul hexp_le1 hμ_lt.le hμ_pos.le zero_le_one) hh_pos.le]
  have hsum_A₀_b : (A₀.ncard : ℝ) + ((G.edgeCut A₀).ncard : ℝ) ≤ 43 / 50 * h := by
    linarith only [hhalf_r, hk_sum_r, hcut_r, hk1_0, hk2_0, hE_hi, hδh, hS_151,
      mul_le_mul_of_nonneg_left hcdf_half hh_pos.le]
  have hsum_R₀_b : ((A₀ᶜ).ncard : ℝ) + ((G.edgeCut A₀).ncard : ℝ) ≤ 43 / 50 * h := by
    have hcdf_h : (1 - cdf (gaussianReal 0 1) t₀) * h ≤ 13 / 20 * h :=
      mul_le_mul_of_nonneg_right hcdf_13_20 hh_pos.le
    linarith only [hcompl_r, hhalf_r, hk_sum_r, hcut_r, hk1_0, hk2_0, hE_lo, hcdf_h, hδh, hS_151]
  have hcut_carv : ((G.edgeCut A₀).ncard : ℝ) ≤ (carvingAt t₀ + δ) * h := by
    have hcarv1 : exp (-t₀ ^ 2 / 2) * μ ≤ carvingAt t₀ := le_max_left _ _
    have hcarv_h := mul_le_mul_of_nonneg_right hcarv1 hh_pos.le
    linarith only [hcut_r, hk_sum_r, hS_upper, hcarv_h, hδh_nonneg]
  -- Apply greedy `1`-vertex flips to `A₀`.
  obtain ⟨A, hA⟩ := exists_greedy_flipped hloop h3 hμ_lt.le A₀
  exact ⟨A, Aᶜ,
    { disjoint := disjoint_compl_right
      union_eq_univ := union_compl_self A
      left_card_le := by cast_linarith only [hA.card_add_cut_le, hsum_A₀_b]
      right_card_le := by cast_linarith only [hA.compl_card_add_cut_le, hsum_R₀_b]
      edgeCut_left_le := (Nat.cast_le.mpr hA.cut_le).trans hcut_carv
      lyap_left_le := hA.lyap_le.trans hlyap_A₀
      lyap_right_le := hA.lyap_compl_le.trans hlyap_R₀
      left_cut_deg_le_one := hA.cut_deg_le_one
      right_cut_deg_le_one := by simpa only [G.edgeCut_compl] using hA.compl_cut_deg_le_one }⟩

end LevelZeroPartition

end Cslib.Circuits.Frontier.Carving
