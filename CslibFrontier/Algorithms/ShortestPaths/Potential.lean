/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# Arc Graphs, Feasible Potentials, and Certifying Bellman–Ford

Shared weighted directed multigraph (`ArcGraph`) infrastructure for feasible vertex potentials and
certifying Bellman–Ford negative-cycle / potential search, extracted from
`CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`.

## Model

A weighted directed multigraph is an `ArcGraph V E W` with vertex type `V`, arc identifier type `E`,
endpoint maps `src, dst : E → V`, and weights `weight : E → W`. Separating arc identifiers `E`
from vertex pairs `V × V` accommodates parallel edges, self-loops, and tagged residual arcs
(`ResArc V` in `MinCostFlow`).

Active edges are selected by a predicate `p : E → Prop` (with finite active arc list `arcs : List E`
and vertex enumeration `vs : List V` for the executable algorithm).

* **Feasible potentials (`ArcGraph.IsFeasiblePotential`):** a vertex potential `π : V → W` satisfies
  `π (G.dst e) ≤ π (G.src e) + G.weight e` for every active arc `e`.
* **Certifying Bellman–Ford (`ArcGraph.findNegCycleOrPotential`):** runs `|vs| - 1` synchronous
  relaxation rounds from `(0, [])` at every vertex, tracking `(bestWeight, arcTrail)`. If no active
  arc relaxes on the next pass, the estimates form a feasible potential `π`; otherwise simple-cycle
  peeling on the improved trail extracts an explicit simple directed cycle of negative weight
  (`ArcGraph.findNegCycleOrPotential_spec`).

## Main definitions

* `Cslib.Algorithms.ShortestPaths.ArcGraph`: weighted directed multigraph with separate arc
  identifiers.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.walkWeight`, `ArcGraph.IsWalk`,
  `ArcGraph.IsSimpleCycle`: arc walks, simple directed cycles, and walk weights.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.IsFeasiblePotential`: feasible vertex potentials.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.findNegCycleOrPotential`: certifying Bellman–Ford
  negative-cycle / potential solver.

## Main results

* `Cslib.Algorithms.ShortestPaths.ArcGraph.IsFeasiblePotential.le_add_walkWeight`: a feasible
  potential grows along a walk by at most the weight of the walk.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.findNegCycleOrPotential_spec`: `findNegCycleOrPotential`
  returns either a negative-weight simple directed cycle or a feasible vertex potential.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`
  characterizes when a finite weighted arc graph admits a feasible vertex potential (if and only if
  it contains no negative-weight simple directed cycle).
-/

public section

namespace Cslib.Algorithms.ShortestPaths

/-! ### Weighted directed multigraphs, walks, and simple cycles -/

/-- A directed arc-weighted multigraph with vertex type `V`, arc identifier type `E`, endpoint
maps `src` and `dst`, and edge weights in `W`. Supports parallel arcs and self-loops. -/
structure ArcGraph (V E W : Type*) where
  /-- Tail (source) vertex of an arc. -/
  src : E → V
  /-- Head (destination) vertex of an arc. -/
  dst : E → V
  /-- Weight (cost) of an arc. -/
  weight : E → W

/-- Internal decomposition `pre ++ cyc ++ post` of an arc walk extracting a simple directed cycle
`cyc` (exposed for kernel reduction of `ArcGraph.findNegCycleOrPotential`). -/
structure CycleSplit (E : Type*) where
  /-- Prefix walk before the extracted cycle. -/
  pre : List E
  /-- Nonempty simple directed cycle. -/
  cyc : List E
  /-- Suffix walk after the extracted cycle. -/
  post : List E

namespace ArcGraph

section Walks

variable {V E W : Type*}

/-- Total weight of a list of arcs in `G`. -/
@[expose] def walkWeight [AddCommMonoid W] (G : ArcGraph V E W) (arcs : List E) : W :=
  (arcs.map G.weight).sum

@[simp] theorem walkWeight_nil [AddCommMonoid W] (G : ArcGraph V E W) :
    G.walkWeight [] = 0 := rfl

@[simp] theorem walkWeight_cons [AddCommMonoid W] (G : ArcGraph V E W) (a : E) (as : List E) :
    G.walkWeight (a :: as) = G.weight a + G.walkWeight as := by
  simp [walkWeight]

@[simp] theorem walkWeight_append [AddCommMonoid W] (G : ArcGraph V E W) (as bs : List E) :
    G.walkWeight (as ++ bs) = G.walkWeight as + G.walkWeight bs := by
  simp [walkWeight]

/-- A walk from `u` to `v` in `G` whose arcs satisfy `p`. -/
@[expose] def IsWalk (G : ArcGraph V E W) (p : E → Prop) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => G.src a = u ∧ p a ∧ G.IsWalk p (G.dst a) v rest

/-- A nonempty simple directed cycle in `G` whose arcs satisfy `p` (distinct start vertices,
allowing self-loops `[a]` and 2-cycles `[a, b]`). -/
@[expose] def IsSimpleCycle (G : ArcGraph V E W) (p : E → Prop) : List E → Prop
  | [] => False
  | a :: rest => G.IsWalk p (G.src a) (G.src a) (a :: rest) ∧ ((a :: rest).map G.src).Nodup

instance instDecidableIsWalk [DecidableEq V] (G : ArcGraph V E W) (p : E → Prop)
    [DecidablePred p] (u v : V) : ∀ arcs : List E, Decidable (G.IsWalk p u v arcs)
  | [] => inferInstanceAs (Decidable (u = v))
  | a :: rest =>
    let _ := instDecidableIsWalk G p (G.dst a) v rest
    inferInstanceAs (Decidable (G.src a = u ∧ p a ∧ G.IsWalk p (G.dst a) v rest))

instance instDecidableIsSimpleCycle [DecidableEq V] (G : ArcGraph V E W) (p : E → Prop)
    [DecidablePred p] : ∀ arcs : List E, Decidable (G.IsSimpleCycle p arcs)
  | [] => inferInstanceAs (Decidable False)
  | a :: rest =>
    let _ := instDecidableIsWalk G p (G.src a) (G.src a) (a :: rest)
    inferInstanceAs (Decidable (G.IsWalk p (G.src a) (G.src a) (a :: rest) ∧
      ((a :: rest).map G.src).Nodup))

/-- A walk along a concatenation is a walk along each part. -/
theorem isWalk_append {G : ArcGraph V E W} {p : E → Prop} {w : V} {as bs : List E} :
    ∀ {u : V}, G.IsWalk p u w (as ++ bs) ↔ ∃ v, G.IsWalk p u v as ∧ G.IsWalk p v w bs := by
  induction as with
  | nil => simp [IsWalk]
  | cons a as ih => simp [IsWalk, ih, and_assoc]

private theorem isWalk_split_append {G : ArcGraph V E W} {p : E → Prop} {u w : V} {as : List E}
    {b : E} : G.IsWalk p u w (as ++ [b]) ↔ G.IsWalk p u (G.src b) as ∧ p b ∧ G.dst b = w := by
  simp [isWalk_append, IsWalk]

theorem IsWalk.mem {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E}, G.IsWalk p u v arcs → ∀ a ∈ arcs, p a
  | [], _, _, ha => by simp at ha
  | _ :: _, ⟨_, hp, hr⟩, a, ha =>
    (List.mem_cons.mp ha).elim (fun h => h ▸ hp) (hr.mem a)

/-- A walk whose arcs satisfy `q` is a walk along `q`. -/
theorem IsWalk.mono {G : ArcGraph V E W} {p q : E → Prop} {v : V} :
    ∀ {u : V} {arcs : List E}, G.IsWalk p u v arcs → (∀ a ∈ arcs, q a) → G.IsWalk q u v arcs
  | _, [], h, _ => h
  | _, _ :: _, ⟨h, _, hr⟩, hq => ⟨h, hq _ List.mem_cons_self,
      hr.mono fun a ha => hq a (List.mem_cons_of_mem _ ha)⟩

/-- Two walks that meet form a walk. -/
theorem IsWalk.append {G : ArcGraph V E W} {p : E → Prop} {u v w : V} :
    ∀ {as bs : List E}, G.IsWalk p u v as → G.IsWalk p v w bs → G.IsWalk p u w (as ++ bs)
  | [], _, huv, hb => by
    simp only [IsWalk] at huv
    subst huv
    exact hb
  | _ :: _, _, ⟨hsrc, hp, hrest⟩, hb => ⟨hsrc, hp, hrest.append hb⟩

theorem IsSimpleCycle.nodup {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) : arcs.Nodup := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact List.Nodup.of_map G.src h.2

theorem IsSimpleCycle.ne_nil {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) : arcs ≠ [] := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact List.cons_ne_nil _ _

theorem IsSimpleCycle.mem {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) {a : E} (ha : a ∈ arcs) : p a := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact h.1.mem a ha

end Walks

/-! ### Feasible potentials -/

section Potentials

variable {V E W : Type*}

/-- A vertex potential `π : V → W` is **feasible** for active arcs `p` in `G` if
`π (G.dst e) ≤ π (G.src e) + G.weight e` for every active arc `e`. -/
@[expose] def IsFeasiblePotential [AddMonoid W] [LE W] (G : ArcGraph V E W) (p : E → Prop)
    (π : V → W) : Prop :=
  ∀ e, p e → π (G.dst e) ≤ π (G.src e) + G.weight e

/-- A feasible potential grows along a walk by at most the weight of the walk. -/
theorem IsFeasiblePotential.le_add_walkWeight [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {π : V → W}
    (hπ : G.IsFeasiblePotential p π) :
    ∀ {u v : V} {arcs : List E}, G.IsWalk p u v arcs → π v ≤ π u + G.walkWeight arcs
  | u, v, [], huv => by
    subst huv
    simp
  | u, v, a :: rest, ⟨hsrc, hpa, hrest⟩ => by
    have ih := hπ.le_add_walkWeight hrest
    have ha := hπ a hpa
    rw [hsrc] at ha
    rw [walkWeight_cons, ← add_assoc]
    exact ih.trans (add_le_add ha le_rfl)

/-- A graph with a feasible potential has no closed walk of negative weight. -/
theorem IsFeasiblePotential.walkWeight_nonneg [AddCommMonoid W] [PartialOrder W]
    [IsOrderedCancelAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {π : V → W}
    (hπ : G.IsFeasiblePotential p π) {u : V} {arcs : List E} (h : G.IsWalk p u u arcs) :
    0 ≤ G.walkWeight arcs :=
  (le_add_iff_nonneg_right (π u)).mp (hπ.le_add_walkWeight h)

end Potentials

/-! ### Simple cycle extraction and cycle peeling -/

section CycleExtraction

variable {V E W : Type*} [DecidableEq V]

/-- Split `arcs` right after the first arc whose `dst` equals `target`. -/
@[expose] def splitAtDst (G : ArcGraph V E W) (target : V) : List E → List E × List E
  | [] => ([], [])
  | b :: rest =>
    if G.dst b = target then ([b], rest)
    else
      let p := G.splitAtDst target rest
      (b :: p.1, p.2)

private theorem splitAtDst_spec {G : ArcGraph V E W} {p : E → Prop} {target u₀ v : V} :
    ∀ {arcs : List E},
      G.IsWalk p u₀ v arcs → u₀ ≠ target → (arcs.map G.src ++ [v]).Nodup →
      target ∈ arcs.map G.src ++ [v] →
        let q := G.splitAtDst target arcs
        q.1 ≠ [] ∧ q.1 ++ q.2 = arcs ∧ G.IsWalk p u₀ target q.1 ∧
          G.IsWalk p target v q.2 ∧ target ∉ q.1.map G.src
  | [], huv, hne, _, hmem => by
    simp only [IsWalk, List.map_nil, List.nil_append, List.mem_singleton] at huv hmem
    exact absurd (huv.trans hmem.symm) hne
  | b :: rest, ⟨hsrc, hpb, hrest⟩, hne, hnodup, hmem => by
    simp only [splitAtDst]
    by_cases hbd : G.dst b = target
    · simp only [hbd, ↓reduceIte]
      refine ⟨List.cons_ne_nil b [], rfl, ⟨hsrc, hpb, hbd⟩, hbd ▸ hrest, ?_⟩
      simp [hsrc, Ne.symm hne]
    · simp only [hbd, ↓reduceIte]
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_cons, hsrc]
        at hnodup hmem
      have ih := splitAtDst_spec (G := G) (p := p) hrest hbd hnodup.2
        (hmem.resolve_left (Ne.symm hne))
      dsimp only at ih ⊢
      refine ⟨List.cons_ne_nil b _, congrArg (b :: ·) ih.2.1, ⟨hsrc, hpb, ih.2.2.1⟩,
        ih.2.2.2.1, ?_⟩
      simp [hsrc, Ne.symm hne, ih.2.2.2.2]

/-- Extract a simple directed cycle `(pre, cyc, post)` from an arc walk ending at `v`, scanning
right-to-left, or `none` when `arcs.map G.src ++ [v]` has no duplicate vertices. -/
@[expose] def extractSimpleCycleTo (G : ArcGraph V E W) (v : V) : List E → Option (CycleSplit E)
  | [] => none
  | a :: rest =>
    match G.extractSimpleCycleTo v rest with
    | some r => some ⟨a :: r.pre, r.cyc, r.post⟩
    | none =>
      if G.src a ∈ rest.map G.src ++ [v] then
        if G.src a = G.dst a then
          some ⟨[], [a], rest⟩
        else
          let (q1, q2) := G.splitAtDst (G.src a) rest
          some ⟨[], a :: q1, q2⟩
      else none

private theorem extractSimpleCycleTo_none {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E},
      G.IsWalk p u v arcs → G.extractSimpleCycleTo v arcs = none →
        (arcs.map G.src ++ [v]).Nodup
  | [], _, _ => by simp
  | a :: rest, ⟨hsrc, _, hrest⟩, hres => by
    simp only [extractSimpleCycleTo] at hres
    cases hex : G.extractSimpleCycleTo v rest with
    | some r => rw [hex] at hres; cases hres
    | none =>
      rw [hex] at hres
      dsimp only at hres
      split_ifs at hres with hm
      · simpa [List.nodup_cons, hm] using extractSimpleCycleTo_none hrest hex

private theorem extractSimpleCycleTo_some {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E} {r : CycleSplit E},
      G.IsWalk p u v arcs → G.extractSimpleCycleTo v arcs = some r →
        r.cyc ≠ [] ∧ r.pre ++ r.cyc ++ r.post = arcs ∧
          (∃ x, G.IsWalk p u x r.pre ∧ G.IsWalk p x x r.cyc ∧ (r.cyc.map G.src).Nodup) ∧
          G.IsWalk p u v (r.pre ++ r.post) ∧ (r.pre ++ r.post).length < arcs.length
  | [], r, _, hres => by simp [extractSimpleCycleTo] at hres
  | a :: rest, r, ⟨hsrc, hpa, hrest⟩, hres => by
    simp only [extractSimpleCycleTo] at hres
    cases hex : G.extractSimpleCycleTo v rest with
    | some r' =>
      rw [hex] at hres
      obtain ⟨rfl⟩ := Option.some.inj hres
      obtain ⟨hne', heq', ⟨x, hpre', hwx, hnd'⟩, hw', hlt'⟩ :=
        extractSimpleCycleTo_some hrest hex
      refine ⟨hne', by simp [← heq'], ⟨x, ⟨hsrc, hpa, hpre'⟩, hwx, hnd'⟩,
        ⟨hsrc, hpa, hw'⟩, by simpa using hlt'⟩
    | none =>
      rw [hex] at hres
      dsimp only at hres
      have hnd_rest : (rest.map G.src ++ [v]).Nodup := extractSimpleCycleTo_none hrest hex
      split_ifs at hres with hmem had
      · obtain ⟨rfl⟩ := Option.some.inj hres
        refine ⟨List.cons_ne_nil a [], rfl,
          ⟨G.src a, hsrc.symm, ⟨rfl, hpa, had.symm⟩, by simp⟩, ?_, by simp⟩
        rwa [List.nil_append, ← hsrc, had]
      · obtain ⟨rfl⟩ := Option.some.inj hres
        obtain ⟨hq_ne, hq_eq, hw_q1, hw_q2, hnotin⟩ :=
          splitAtDst_spec hrest (Ne.symm had) hnd_rest hmem
        rw [← hq_eq, List.map_append, List.append_assoc] at hnd_rest
        refine ⟨List.cons_ne_nil a _, by simp [hq_eq],
          ⟨G.src a, hsrc.symm, ⟨rfl, hpa, hw_q1⟩,
            List.nodup_cons.mpr ⟨hnotin, (List.nodup_append.mp hnd_rest).1⟩⟩,
          hsrc ▸ hw_q2, ?_⟩
        have hlen := congrArg List.length hq_eq
        have hpos := List.length_pos_iff_ne_nil.mpr hq_ne
        simp only [List.nil_append, List.length_cons, List.length_append] at hlen ⊢
        omega

/-- Structural-fuel helper for `peelNegCycle`. -/
@[expose] def peelNegCycleAux [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (v : V) :
    ℕ → List E → List E
  | 0, _ => []
  | fuel + 1, arcs =>
    match G.extractSimpleCycleTo v arcs with
    | none => []
    | some r =>
      if G.walkWeight r.cyc < 0 then r.cyc
      else G.peelNegCycleAux v fuel (r.pre ++ r.post)

/-- Peel simple cycles from `arcs` (ending at `v`) until returning the first negative-weight
simple cycle. -/
@[expose] def peelNegCycle [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (v : V)
    (arcs : List E) : List E :=
  G.peelNegCycleAux v arcs.length arcs

private theorem peelNegCycleAux_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : ArcGraph V E W) {p : E → Prop} {u v : V} {bound : W}
    (hbound : ∀ w arcs, G.IsWalk p w v arcs → (arcs.map G.src ++ [v]).Nodup →
      bound ≤ G.walkWeight arcs) :
    ∀ (fuel : ℕ) {arcs : List E},
      arcs.length ≤ fuel → G.IsWalk p u v arcs → G.walkWeight arcs < bound →
        let cyc := G.peelNegCycleAux v fuel arcs
        G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0
  | 0, arcs, hlen, hw, hlt => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd hlt (not_lt.mpr (hbound u [] hw (by simp)))
  | fuel + 1, arcs, hlen, hw, hlt => by
    unfold peelNegCycleAux
    cases h : G.extractSimpleCycleTo v arcs with
    | none =>
      dsimp only
      have hnd := extractSimpleCycleTo_none hw h
      exact absurd hlt (not_lt.mpr (hbound u arcs hw hnd))
    | some r =>
      dsimp only
      obtain ⟨hne, heq, ⟨x, _, hx, hnd⟩, hw', hlt_len⟩ := extractSimpleCycleTo_some hw h
      split_ifs with hneg
      · obtain ⟨c, cs, hcyc⟩ := List.exists_cons_of_ne_nil hne
        rw [hcyc] at hx hnd hneg ⊢
        exact ⟨⟨hx.1 ▸ hx, hnd⟩, hneg⟩
      · have hsplit_cost :
            G.walkWeight arcs = G.walkWeight r.cyc + G.walkWeight (r.pre ++ r.post) := by
          rw [← heq, walkWeight_append, walkWeight_append, walkWeight_append, add_assoc,
            add_left_comm (G.walkWeight r.pre), ← add_assoc]
        have hge : 0 ≤ G.walkWeight r.cyc := not_lt.mp hneg
        have hlt' : G.walkWeight (r.pre ++ r.post) < bound := by
          calc G.walkWeight (r.pre ++ r.post)
              ≤ G.walkWeight r.cyc + G.walkWeight (r.pre ++ r.post) := le_add_of_nonneg_left hge
            _ = G.walkWeight arcs := hsplit_cost.symm
            _ < bound := hlt
        exact peelNegCycleAux_spec G hbound fuel (by omega) hw' hlt'

private theorem peelNegCycle_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : ArcGraph V E W) {p : E → Prop} {u v : V} {bound : W}
    (hbound : ∀ w arcs, G.IsWalk p w v arcs → (arcs.map G.src ++ [v]).Nodup →
      bound ≤ G.walkWeight arcs)
    {arcs : List E} (hw : G.IsWalk p u v arcs) (hlt : G.walkWeight arcs < bound) :
    G.IsSimpleCycle p (G.peelNegCycle v arcs) ∧ G.walkWeight (G.peelNegCycle v arcs) < 0 :=
  peelNegCycleAux_spec G hbound arcs.length le_rfl hw hlt

end CycleExtraction

/-! ### Certifying Bellman–Ford and potential / negative-cycle duality -/

section CertifyingBellmanFord

variable {V E W : Type*} [DecidableEq V]

/-- Synchronous one-round Bellman–Ford relaxation storing `(bestWeight, arcTrail)` per vertex. -/
@[expose] def dpStep [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (arcs : List E)
    (prev : V → W × List E) (v : V) : W × List E :=
  arcs.foldl
    (fun best a =>
      if G.dst a = v ∧ (prev (G.src a)).1 + G.weight a < best.1 then
        ((prev (G.src a)).1 + G.weight a, (prev (G.src a)).2 ++ [a])
      else best)
    (prev v)

/-- `k`-round synchronous Bellman–Ford relaxation from `(0, [])` at every vertex. -/
@[expose] def dpRelax [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (arcs : List E)
    (k : ℕ) : V → W × List E :=
  (G.dpStep arcs)^[k] (fun _ => (0, []))

private def DpInv [AddCommMonoid W] (G : ArcGraph V E W) (p : E → Prop) (k : ℕ)
    (st : V → W × List E) : Prop :=
  ∀ v, (∃ u, G.IsWalk p u v (st v).2) ∧ G.walkWeight (st v).2 = (st v).1 ∧ (st v).2.length ≤ k

private theorem dpStep_preserves [AddCommMonoid W] [LinearOrder W] {G : ArcGraph V E W}
    {p : E → Prop} {arcs : List E} (harcs : ∀ a ∈ arcs, p a) {k : ℕ} {st : V → W × List E}
    (hst : DpInv G p k st) : DpInv G p (k + 1) (G.dpStep arcs st) := by
  intro v
  unfold dpStep
  refine List.foldlRecOn (motive := fun best : W × List E =>
      (∃ u, G.IsWalk p u v best.2) ∧ G.walkWeight best.2 = best.1 ∧ best.2.length ≤ k + 1)
    arcs _ ?_ ?_
  · obtain ⟨⟨u, hw⟩, hc, hl⟩ := hst v
    exact ⟨⟨u, hw⟩, hc, Nat.le_succ_of_le hl⟩
  · intro best ih a ha
    split_ifs with h
    · obtain ⟨hdst, _⟩ := h
      obtain ⟨⟨u, hw⟩, hc, _⟩ := hst (G.src a)
      refine ⟨⟨u, isWalk_split_append.mpr ⟨hw, harcs a ha, hdst⟩⟩, ?_, ?_⟩
      · simp [hc]
      · simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ (hst (G.src a)).2.2
    · exact ih

private theorem dpRelax_inv [AddCommMonoid W] [LinearOrder W] {G : ArcGraph V E W} {p : E → Prop}
    {arcs : List E} (harcs : ∀ a ∈ arcs, p a) (k : ℕ) :
    DpInv G p k (G.dpRelax arcs k) := by
  induction k with
  | zero => exact fun v => ⟨⟨v, by simp [dpRelax, IsWalk]⟩, rfl, le_rfl⟩
  | succ k ih =>
    rw [dpRelax, Function.iterate_succ_apply']
    exact dpStep_preserves harcs ih

private theorem dpStep_foldl_le_init [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (prev : V → W × List E) (v : V) (l : List E) (init : W × List E) :
    (l.foldl
      (fun best a =>
        if G.dst a = v ∧ (prev (G.src a)).1 + G.weight a < best.1 then
          ((prev (G.src a)).1 + G.weight a, (prev (G.src a)).2 ++ [a])
        else best)
      init).1 ≤ init.1 :=
  List.foldlRecOn (motive := fun best : W × List E => best.1 ≤ init.1) l _ le_rfl
    fun _ hb _ _ => by
      split_ifs with h
      · exact h.2.le.trans hb
      · exact hb

private theorem dpStep_foldl_le_of_mem [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (prev : V → W × List E) {v : V} {a : E} (ha_dst : G.dst a = v) :
    ∀ (l : List E) (init : W × List E), a ∈ l →
      (l.foldl
        (fun best b =>
          if G.dst b = v ∧ (prev (G.src b)).1 + G.weight b < best.1 then
            ((prev (G.src b)).1 + G.weight b, (prev (G.src b)).2 ++ [b])
          else best)
        init).1 ≤ (prev (G.src a)).1 + G.weight a
  | [], _, ha => by simp at ha
  | b :: bs, init, ha => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine (dpStep_foldl_le_init G prev v bs _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp fun hc => h ⟨ha_dst, hc⟩
    · exact dpStep_foldl_le_of_mem G prev ha_dst bs _ ha'

private theorem dpRelax_le_walkWeight [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (hall : ∀ a, p a → a ∈ arcs) :
    ∀ (k : ℕ) {u v : V} (l : List E),
      G.IsWalk p u v l → l.length ≤ k → (G.dpRelax arcs k v).1 ≤ G.walkWeight l
  | 0, _, _, l, _, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rfl
  | k + 1, u, v, l, hw, hlen => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, a, rfl⟩
    · have hk : ∀ m, (G.dpRelax arcs m v).1 ≤ 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [dpRelax, Function.iterate_succ_apply']
          exact (dpStep_foldl_le_init G (G.dpRelax arcs m) v arcs (G.dpRelax arcs m v)).trans ihm
      exact hk (k + 1)
    · rw [List.concat_eq_append] at hw hlen ⊢
      obtain ⟨hw₀, ha_pos, ha_dst⟩ := isWalk_split_append.mp hw
      have hl₀ : l₀.length ≤ k := by simpa using hlen
      have ih := dpRelax_le_walkWeight hall k l₀ hw₀ hl₀
      have hstep : (G.dpRelax arcs (k + 1) v).1 ≤ (G.dpRelax arcs k (G.src a)).1 + G.weight a := by
        rw [dpRelax, Function.iterate_succ_apply']
        exact dpStep_foldl_le_of_mem G (G.dpRelax arcs k) ha_dst arcs _ (hall a ha_pos)
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero]
      exact hstep.trans (add_le_add ih le_rfl)

/-- Run `|vs| - 1` synchronous Bellman–Ford relaxation rounds from `(0, [])` at every vertex and
return either an explicit negative-weight simple directed cycle (`Sum.inl cyc`) or a feasible
vertex potential (`Sum.inr π`). -/
@[expose] def findNegCycleOrPotential [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (vs : List V) (arcs : List E) : List E ⊕ (V → W) :=
  let d := G.dpRelax arcs (vs.length - 1)
  match arcs.find? fun a => decide ((d (G.src a)).1 + G.weight a < (d (G.dst a)).1) with
  | none => Sum.inr fun v => (d v).1
  | some a => Sum.inl (G.peelNegCycle (G.dst a) ((d (G.src a)).2 ++ [a]))

/-- Given a vertex enumeration `vs` covering `V` and an arc list `arcs` matching `p`,
`findNegCycleOrPotential` returns either a negative-weight simple directed cycle or a feasible
vertex potential. -/
theorem findNegCycleOrPotential_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) :
    match G.findNegCycleOrPotential vs arcs with
    | Sum.inl cyc => G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0
    | Sum.inr π => G.IsFeasiblePotential p π := by
  dsimp only [findNegCycleOrPotential]
  set d := G.dpRelax arcs (vs.length - 1)
  cases hfind : arcs.find? (fun a => decide ((d (G.src a)).1 + G.weight a < (d (G.dst a)).1)) with
  | none =>
    intro e he
    have hnone := List.find?_eq_none.mp hfind e (hall e he)
    exact not_lt.mp (by simpa only [decide_eq_true_eq] using hnone)
  | some a =>
    have ha_lt : (d (G.src a)).1 + G.weight a < (d (G.dst a)).1 := by
      simpa only [decide_eq_true_eq] using List.find?_some hfind
    obtain ⟨⟨u, hw_src⟩, hcost_src, _⟩ := dpRelax_inv (G := G) harcs (vs.length - 1) (G.src a)
    have htrail : G.IsWalk p u (G.dst a) ((d (G.src a)).2 ++ [a]) :=
      isWalk_split_append.mpr ⟨hw_src, harcs a (List.mem_of_find?_eq_some hfind), rfl⟩
    have htrail_cost : G.walkWeight ((d (G.src a)).2 ++ [a]) < (d (G.dst a)).1 := by
      rwa [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hcost_src]
    have hbound : ∀ w q, G.IsWalk p w (G.dst a) q → (q.map G.src ++ [G.dst a]).Nodup →
        (d (G.dst a)).1 ≤ G.walkWeight q := fun w q hwq hnd => by
      have hq_len := (hnd.subperm fun x _ => hvs x).length_le
      simp only [List.length_append, List.length_map, List.length_singleton] at hq_len
      exact dpRelax_le_walkWeight hall (vs.length - 1) q hwq (by omega)
    exact peelNegCycle_spec G hbound htrail htrail_cost

omit [DecidableEq V] in
/-- A finite weighted arc graph admits a feasible vertex potential if and only if it contains no
negative-weight simple directed cycle. -/
theorem exists_isFeasiblePotential_iff_not_exists_negSimpleCycle [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) :
    (∃ π : V → W, G.IsFeasiblePotential p π) ↔
      ¬ ∃ cyc : List E, G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0 := by
  classical
  constructor
  · rintro ⟨π, hπ⟩ ⟨cyc, hcyc, hlt⟩
    cases cyc with
    | nil => exact hcyc.elim
    | cons a rest =>
      exact (hπ.walkWeight_nonneg hcyc.1).not_gt hlt
  · intro hno
    have hspec := findNegCycleOrPotential_spec (G := G) hvs harcs hall
    rcases hfind : G.findNegCycleOrPotential vs arcs with cyc | π <;> rw [hfind] at hspec
    · exact absurd ⟨cyc, hspec⟩ hno
    · exact ⟨π, hspec⟩

/-! ### Materialized vector Bellman-Ford for compiled execution -/

private def findIdxAux {α : Type*} [DecidableEq α] (arr : Array α) (x : α) (i : ℕ) :
    Option (Fin arr.size) :=
  if hi : i < arr.size then
    if arr[i] = x then some ⟨i, hi⟩
    else findIdxAux arr x (i + 1)
  else none
termination_by arr.size - i

private theorem findIdxAux_sound {α : Type*} [DecidableEq α] (arr : Array α) (x : α) :
    ∀ {i : ℕ} {idx : Fin arr.size}, findIdxAux arr x i = some idx → arr[idx] = x := by
  intro i idx h
  fun_induction findIdxAux arr x i with
  | case1 i hi heq =>
    cases Option.some.inj h
    exact heq
  | case2 _ _ _ ih => exact ih h
  | case3 => cases h

private theorem findIdxAux_none {α : Type*} [DecidableEq α] (arr : Array α) (x : α) :
    ∀ {i : ℕ}, findIdxAux arr x i = none →
      ∀ j (hj : j < arr.size), i ≤ j → arr[j] ≠ x := by
  intro i h
  fun_induction findIdxAux arr x i with
  | case1 => cases h
  | case2 i hi hne ih =>
    intro j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hne
    · exact ih h j hj hlt
  | case3 i hni =>
    intro j hj hij
    omega

private theorem findIdxAux_eq_some_of_mem {α : Type*} [DecidableEq α] (arr : Array α) {x : α}
    (hx : x ∈ arr.toList) : ∃ idx : Fin arr.size, findIdxAux arr x 0 = some idx := by
  cases h : findIdxAux arr x 0 with
  | some idx => exact ⟨idx, rfl⟩
  | none =>
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    exact absurd hjx (findIdxAux_none arr x h j hj (Nat.zero_le j))

private def arcEndpoints (G : ArcGraph V E W) (arcs : List E) : Array V :=
  (arcs.flatMap fun a => [G.src a, G.dst a]).eraseDups.toArray

private def indexArcs (G : ArcGraph V E W) (verts : Array V) (arcs : List E) :
    List (Fin verts.size × Fin verts.size × W × E) :=
  arcs.filterMap fun a =>
    match findIdxAux verts (G.src a) 0, findIdxAux verts (G.dst a) 0 with
    | some si, some di => some (si, di, G.weight a, a)
    | _, _ => none

private theorem indexArcs_spec (G : ArcGraph V E W) (verts : Array V) :
    ∀ arcs : List E,
      (∀ a ∈ arcs, G.src a ∈ verts.toList ∧ G.dst a ∈ verts.toList) →
      (indexArcs G verts arcs).map (fun t => t.2.2.2) = arcs ∧
        ∀ t ∈ indexArcs G verts arcs,
          verts[t.1] = G.src t.2.2.2 ∧ verts[t.2.1] = G.dst t.2.2.2 ∧
            t.2.2.1 = G.weight t.2.2.2
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | a :: rest, hmem => by
    obtain ⟨hsrc, hdst⟩ := hmem a List.mem_cons_self
    obtain ⟨si, hsi⟩ := findIdxAux_eq_some_of_mem verts hsrc
    obtain ⟨di, hdi⟩ := findIdxAux_eq_some_of_mem verts hdst
    obtain ⟨hmap, hall⟩ := indexArcs_spec G verts rest fun b hb =>
      hmem b (List.mem_cons_of_mem a hb)
    simp only [indexArcs, List.filterMap_cons, hsi, hdi] at hmap hall ⊢
    refine ⟨congrArg (a :: ·) hmap, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨findIdxAux_sound verts _ hsi, findIdxAux_sound verts _ hdi, rfl⟩
    · exact hall t ht'

private def dpStepVec [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (iarcs : List (Fin n × Fin n × W × E))
    (prev : Vector (W × List E) n) : Vector (W × List E) n :=
  iarcs.foldl
    (fun next t =>
      let ps := prev[t.1]
      let cand := ps.1 + t.2.2.1
      if cand < next[t.2.1].1 then
        next.set t.2.1 (cand, t.2.2.2 :: ps.2)
      else next)
    prev

private def dpRelaxVec [AddCommMonoid W] [LinearOrder W] {n : ℕ}
    (iarcs : List (Fin n × Fin n × W × E)) : ℕ → Vector (W × List E) n
  | 0 => Vector.replicate n (0, [])
  | k + 1 => dpStepVec iarcs (dpRelaxVec iarcs k)

private theorem dpRelax_of_notMem_dst [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (arcs : List E) {v : V} (hv : ∀ a ∈ arcs, G.dst a ≠ v) :
    ∀ k, G.dpRelax arcs k v = (0, [])
  | 0 => rfl
  | k + 1 => by
    rw [dpRelax, Function.iterate_succ_apply', dpStep]
    refine List.foldlRecOn (motive := fun best => best = (0, [])) arcs _
      (dpRelax_of_notMem_dst G arcs hv k) fun best hb a ha => ?_
    simp [hv a ha, hb]

private theorem dpStepVec_foldl_eq [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (verts : Array V) (hnodup : verts.toList.Nodup) (prev : Vector (W × List E) verts.size)
    (f : V → W × List E)
    (hprev : ∀ idx : Fin verts.size, (prev[idx].1, prev[idx].2.reverse) = f verts[idx]) :
    ∀ (iarcs : List (Fin verts.size × Fin verts.size × W × E)),
      (∀ t ∈ iarcs,
        verts[t.1] = G.src t.2.2.2 ∧ verts[t.2.1] = G.dst t.2.2.2 ∧
          t.2.2.1 = G.weight t.2.2.2) →
      ∀ (init : Vector (W × List E) verts.size) (idx : Fin verts.size),
        let res := iarcs.foldl
          (fun next t =>
            let ps := prev[t.1]
            let cand := ps.1 + t.2.2.1
            if cand < next[t.2.1].1 then
              next.set t.2.1 (cand, t.2.2.2 :: ps.2)
            else next)
          init
        (res[idx].1, res[idx].2.reverse) =
          (iarcs.map (fun t => t.2.2.2)).foldl
            (fun best a =>
              if G.dst a = verts[idx] ∧ (f (G.src a)).1 + G.weight a < best.1 then
                ((f (G.src a)).1 + G.weight a, (f (G.src a)).2 ++ [a])
              else best)
            (init[idx].1, init[idx].2.reverse)
  | [], _, init, idx => rfl
  | t :: rest, ht, init, idx => by
    obtain ⟨hsrc, hdst, hw⟩ := ht t List.mem_cons_self
    have ih := dpStepVec_foldl_eq G verts hnodup prev f hprev rest
      (fun u hu => ht u (List.mem_cons_of_mem t hu))
    simp only [List.foldl_cons, List.map_cons]
    have hps : (prev[t.1].1, prev[t.1].2.reverse) = f (G.src t.2.2.2) := hsrc ▸ hprev t.1
    have hps1 : prev[t.1].1 = (f (G.src t.2.2.2)).1 := by simpa using congrArg Prod.fst hps
    have hps2 : prev[t.1].2.reverse = (f (G.src t.2.2.2)).2 := by simpa using congrArg Prod.snd hps
    have hdst_iff : G.dst t.2.2.2 = verts[idx] ↔ t.2.1 = idx := by
      rw [← hdst]
      exact ⟨fun h => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 h),
        fun h => by cases h; rfl⟩
    rw [ih _ idx]
    congr 1
    by_cases heq : t.2.1 = idx
    · cases heq
      simp only [hdst_iff, true_and, hps1, hw]
      split_ifs with hlt
      · have hget :
            (init.set t.2.1.val ((f (G.src t.2.2.2)).1 + G.weight t.2.2.2,
              t.2.2.2 :: prev[t.1].2))[t.2.1.val] =
            ((f (G.src t.2.2.2)).1 + G.weight t.2.2.2, t.2.2.2 :: prev[t.1].2) :=
          Vector.getElem_set_self t.2.1.isLt
        change ((init.set t.2.1.val _)[t.2.1.val].1,
          (init.set t.2.1.val _)[t.2.1.val].2.reverse) = _
        rw [hget]
        exact congrArg (Prod.mk _) (by rw [List.reverse_cons, hps2])
      · rfl
    · have hne : G.dst t.2.2.2 ≠ verts[idx] := fun h => heq (hdst_iff.1 h)
      simp only [hne, false_and, ↓reduceIte]
      split_ifs with hlt
      · have hget :
            (init.set t.2.1.val (prev[t.1].1 + t.2.2.1, t.2.2.2 :: prev[t.1].2))[idx.val] =
            init[idx.val] :=
          Vector.getElem_set_ne t.2.1.isLt idx.isLt (fun h => heq (Fin.ext h))
        change ((init.set t.2.1.val _)[idx.val].1,
          (init.set t.2.1.val _)[idx.val].2.reverse) = _
        rw [hget]
        rfl
      · rfl

private theorem arcEndpoints_mem (G : ArcGraph V E W) (arcs : List E) {a : E} (ha : a ∈ arcs) :
    G.src a ∈ (arcEndpoints G arcs).toList ∧ G.dst a ∈ (arcEndpoints G arcs).toList := by
  simp only [arcEndpoints, List.toList_toArray, List.mem_eraseDups, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨a, ha, Or.inl rfl⟩, ⟨a, ha, Or.inr rfl⟩⟩

private theorem dpRelaxVec_spec [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (arcs : List E) :
    let verts := arcEndpoints G arcs
    let iarcs := indexArcs G verts arcs
    ∀ (k : ℕ) (idx : Fin verts.size),
      let res := dpRelaxVec iarcs k
      (res[idx].1, res[idx].2.reverse) = G.dpRelax arcs k verts[idx] := by
  intro verts iarcs k
  obtain ⟨hmap, hall⟩ := indexArcs_spec G verts arcs (fun _ ha => arcEndpoints_mem G arcs ha)
  have hnodup : verts.toList.Nodup := by
    simpa [verts, arcEndpoints] using List.nodup_eraseDups
  induction k with
  | zero => intro idx; simp [dpRelaxVec, dpRelax]
  | succ k ih =>
    intro idx
    have hrec : G.dpRelax arcs (k + 1) verts[idx] =
        G.dpStep arcs (G.dpRelax arcs k) verts[idx] := by
      rw [dpRelax, dpRelax, Function.iterate_succ_apply']
    have hstep := dpStepVec_foldl_eq G verts hnodup (dpRelaxVec iarcs k) (G.dpRelax arcs k) ih
      iarcs hall (dpRelaxVec iarcs k) idx
    have hmap' : iarcs.map (fun t => t.2.2.2) = arcs := hmap
    rw [hmap', ih idx] at hstep
    simpa only [dpRelaxVec, dpStepVec, hrec, dpStep] using hstep

/-- Materialized vector compiler implementation of `dpRelax`. -/
def dpRelaxImpl [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (arcs : List E)
    (k : ℕ) : V → W × List E :=
  let verts := arcEndpoints G arcs
  let table := dpRelaxVec (indexArcs G verts arcs) k
  fun v =>
    match findIdxAux verts v 0 with
    | some idx => (table[idx].1, table[idx].2.reverse)
    | none => (0, [])

private theorem dpRelax_eq_dpRelaxImpl_apply [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (arcs : List E) (k : ℕ) (v : V) : G.dpRelax arcs k v = G.dpRelaxImpl arcs k v := by
  dsimp only [dpRelaxImpl]
  cases h : findIdxAux (arcEndpoints G arcs) v 0 with
  | some idx =>
    exact (findIdxAux_sound (arcEndpoints G arcs) v h ▸ dpRelaxVec_spec G arcs k idx).symm
  | none =>
    refine dpRelax_of_notMem_dst G arcs (fun a ha hdst => ?_) k
    obtain ⟨idx, hidx⟩ := findIdxAux_eq_some_of_mem (arcEndpoints G arcs)
      (hdst ▸ (arcEndpoints_mem G arcs ha).2)
    rw [h] at hidx
    cases hidx

/-- Compiled code replaces `dpRelax` with `dpRelaxImpl`, avoiding exponential closure nesting. -/
@[csimp] theorem dpRelax_eq_dpRelaxImpl : @dpRelax = @dpRelaxImpl := by
  funext V E W _ _ _ G arcs k v
  exact dpRelax_eq_dpRelaxImpl_apply G arcs k v

/-- Materialized vector compiler implementation of `findNegCycleOrPotential`, executing all
`vs.length - 1` relaxation rounds in `O(|V| * |E|)` on a single pre-indexed vector table. -/
def findNegCycleOrPotentialImpl [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (vs : List V) (arcs : List E) : List E ⊕ (V → W) :=
  let verts := arcEndpoints G arcs
  let iarcs := indexArcs G verts arcs
  let table := dpRelaxVec iarcs (vs.length - 1)
  match iarcs.find? fun ⟨si, di, w, _⟩ => decide (table[si].1 + w < table[di].1) with
  | none =>
    let dists : Vector W verts.size := table.map Prod.fst
    Sum.inr fun v =>
      match findIdxAux verts v 0 with
      | some idx => dists[idx]
      | none => 0
  | some ⟨si, _, _, a⟩ =>
    Sum.inl (G.peelNegCycle (G.dst a) (table[si].2.reverse ++ [a]))

private theorem find?_map_congr {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q (f x)) →
      (l.find? p).map f = (l.map f).find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, List.map_cons, h x List.mem_cons_self]
    cases q (f x) with
    | true => rfl
    | false => exact find?_map_congr f p q xs fun y hy => h y (List.mem_cons_of_mem x hy)

/-- Compiled code replaces `findNegCycleOrPotential` with `findNegCycleOrPotentialImpl`, keeping
kernel reduction unchanged while running Bellman-Ford in `O(|V| * |E|)` time. -/
@[csimp] theorem findNegCycleOrPotential_eq_findNegCycleOrPotentialImpl :
    @findNegCycleOrPotential = @findNegCycleOrPotentialImpl := by
  funext V E W _ _ _ G vs arcs
  dsimp only [findNegCycleOrPotential, findNegCycleOrPotentialImpl]
  let verts := arcEndpoints G arcs
  let iarcs := indexArcs G verts arcs
  let k := vs.length - 1
  let table := dpRelaxVec iarcs k
  obtain ⟨hmap, hall⟩ := indexArcs_spec G verts arcs (fun _ ha => arcEndpoints_mem G arcs ha)
  have hspec := dpRelaxVec_spec G arcs k
  have hfind :
      (iarcs.find? fun ⟨si, di, w, _⟩ => decide (table[si].1 + w < table[di].1)).map
        (fun ⟨_, _, _, a⟩ => a) =
      arcs.find? fun a => decide ((G.dpRelax arcs k (G.src a)).1 + G.weight a <
        (G.dpRelax arcs k (G.dst a)).1) := by
    have hfm := find?_map_congr
      (fun (t : Fin verts.size × Fin verts.size × W × E) => match t with | ⟨_, _, _, a⟩ => a)
      (fun t => match t with | ⟨si, di, w, _⟩ => decide (table[si].1 + w < table[di].1))
      (fun a => decide ((G.dpRelax arcs k (G.src a)).1 + G.weight a <
        (G.dpRelax arcs k (G.dst a)).1))
      iarcs fun t ht => by
        rcases t with ⟨si, di, w, a⟩
        obtain ⟨hsrc, hdst, hw⟩ := hall _ ht
        have h1 : table[si].1 = (G.dpRelax arcs k (G.src a)).1 := by
          have := congrArg Prod.fst (hspec si)
          rwa [hsrc] at this
        have h2 : table[di].1 = (G.dpRelax arcs k (G.dst a)).1 := by
          have := congrArg Prod.fst (hspec di)
          rwa [hdst] at this
        dsimp only at hw ⊢
        rw [h1, h2, hw]
    rwa [show iarcs.map (fun ⟨_, _, _, a⟩ => a) = arcs from hmap] at hfm
  cases hf : iarcs.find? (fun ⟨si, di, w, _⟩ => decide (table[si].1 + w < table[di].1)) with
  | none =>
    rw [hf, Option.map_none] at hfind
    rw [← hfind]
    refine congrArg Sum.inr (funext fun v => ?_)
    have hdp := congrArg Prod.fst (dpRelax_eq_dpRelaxImpl_apply G arcs k v)
    dsimp only [dpRelaxImpl] at hdp
    rw [hdp]
    cases findIdxAux verts v 0 <;> simp [k]
  | some t =>
    rcases t with ⟨si, di, w, a⟩
    rw [hf, Option.map_some] at hfind
    rw [← hfind]
    obtain ⟨hsrc, _, _⟩ := hall _ (List.mem_of_find?_eq_some hf)
    have htr : table[si].2.reverse = (G.dpRelax arcs k (G.src a)).2 := by
      have := congrArg Prod.snd (hspec si)
      rwa [hsrc] at this
    exact congrArg Sum.inl (congrArg (G.peelNegCycle (G.dst a)) (congrArg (· ++ [a]) htr.symm))

end CertifyingBellmanFord

end ArcGraph

end Cslib.Algorithms.ShortestPaths
