/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
import Batteries.Data.Vector.Lemmas

/-!
# Simple temporal networks and path consistency

A simple temporal network (STN) constrains the times `t : V → G` of its time-points by
inequalities `t j ≤ t i + w`. It is given here by its distance matrix `D : V → V → WithTop G`:
the entry `D i j = w` is the constraint `t j ≤ t i + w`, and `⊤` constrains nothing. Its
*distance graph* (`distanceGraph`) has an arc `i → j` of weight `w` for each finite entry, and a
schedule of the network is a feasible potential of that graph
(`isFeasiblePotential_distanceGraph_iff`).

Path consistency closes the matrix under the triangle inequality by Floyd–Warshall rounds
(`relax`), one through each pivot of a list in turn (`close`). Before the round through a pivot
`k`, the run stops if the current entry `D k k` is negative. Through every time-point, this
decides consistency, and it certifies the answer either way:

* a stop at `k` comes with a closed walk at `k` of negative weight in the original distance
  graph (`exists_isWalk_walkWeight_neg_of_close_eq_inl`), so the network has no schedule;
* a closed matrix satisfies the triangle inequality through every pivot
  (`le_add_of_close_eq_inr`) and lies below the original (`le_of_close_eq_inr`). When the pivots
  include every time-point, reading each time-point off as `0` or the least entry into it,
  whichever is smaller (`schedule`), gives a schedule (`isFeasiblePotential_schedule`).

The name follows [DechterMeiriPearl1991], Theorem 5.2 (p. 77): applying the path-consistency
algorithm PC-1 to an STP is identical to applying Floyd–Warshall to its distance graph.

The proof has no paths in it beyond single arcs and their concatenation. While `D k k` is not
negative, a round through `k` leaves row and column `k` alone, so each new entry is the old one or
a sum of two old ones. From that the triangle inequality through `k` follows, and the ones already
established survive.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.distanceGraph`: the distance graph of a distance matrix.
* `Cslib.Algorithms.TemporalNetworks.relax`: one Floyd–Warshall round through a time-point; the
  semiring round `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`).
* `Cslib.Algorithms.TemporalNetworks.close`: path consistency, stopping at a negative diagonal
  entry; `Cslib.Algorithms.TemporalNetworks.closeWith` is its loop on any representation of the
  matrix, such as an array.
* `Cslib.Algorithms.TemporalNetworks.schedule`: the schedule read off a closed matrix.

## Main results

* `Cslib.Algorithms.TemporalNetworks.exists_isWalk_walkWeight_neg_of_close_eq_inl`: a stop is a
  negative closed walk.
* `Cslib.Algorithms.TemporalNetworks.le_add_of_close_eq_inr`,
  `Cslib.Algorithms.TemporalNetworks.le_of_close_eq_inr`: a closed matrix satisfies the triangle
  inequality through every pivot and lies below the original.
* `Cslib.Algorithms.TemporalNetworks.exists_isWalk_walkWeight_eq_of_close_eq_inr`: a finite entry
  of a closed matrix is the weight of a walk of the original distance graph.
* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_schedule`: the times read off a closed
  matrix are a schedule.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_iff_close_eq_inr`: path
  consistency through every time-point decides whether a network has a schedule.

## References

* [Dechter, Meiri and Pearl, *Temporal constraint networks*][DechterMeiriPearl1991], Section 3:
  Theorem 3.1, Corollary 3.2 and Fig. 4; Section 5: Theorem 5.2.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G]

/-! ### Distance matrices and their graphs -/

/-- The distance graph of a distance matrix: an arc `i → j` of weight `w` for each finite entry
`D i j = w`, read as the constraint `t j ≤ t i + w`. -/
@[expose] def distanceGraph (D : V → V → WithTop G) :
    ArcGraph V {e : V × V // D e.1 e.2 ≠ ⊤} G where
  src e := e.val.1
  dst e := e.val.2
  weight e := (D e.val.1 e.val.2).untop e.property

omit [LinearOrder G] [AddCommMonoid G] in
/-- The weight of an arc is the entry of the matrix. -/
theorem coe_distanceGraph_weight (D : V → V → WithTop G) (e : {e : V × V // D e.1 e.2 ≠ ⊤}) :
    ((distanceGraph D).weight e : WithTop G) = D e.val.1 e.val.2 :=
  WithTop.coe_untop _ _

/-- A matrix closed under the triangle inequality has no negative diagonal entry. -/
theorem zero_le_diag [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}
    (hD : ∀ i j k, D i j ≤ D i k + D k j) (i : V) : 0 ≤ D i i := by
  have h := hD i i i
  cases hi : D i i with
  | top => exact le_top
  | coe w =>
    rw [hi] at h
    norm_cast at h ⊢
    exact (le_add_iff_nonneg_left w).mp h

/-- The triangle inequality survives setting the diagonal to `0`. -/
theorem triangle_zero_diag [IsOrderedCancelAddMonoid G] [DecidableEq V] {D : V → V → WithTop G}
    (tri : ∀ i j k, D i j ≤ D i k + D k j) (i j k : V) :
    (if i = j then 0 else D i j) ≤
      (if i = k then 0 else D i k) + (if k = j then 0 else D k j) := by
  by_cases hik : i = k
  · simp [hik]
  by_cases hkj : k = j
  · simp [hkj]
  simp only [hik, hkj, ite_false]
  split_ifs with e
  · exact e ▸ (zero_le_diag tri i).trans (tri i i k)
  · exact tri i j k

/-- Distances that satisfy the triangle inequality and lie below the entries of `D` lie below the
weights of its walks. -/
theorem le_walkWeight_of_triangle [IsOrderedAddMonoid G] {D d : V → V → WithTop G}
    (self : ∀ i, d i i = 0) (le : ∀ i j, d i j ≤ D i j) (tri : ∀ i j k, d i j ≤ d i k + d k j)
    {y : V} : ∀ {x : V} {p}, (distanceGraph D).IsWalk (fun _ => True) x y p →
      d x y ≤ ((distanceGraph D).walkWeight p : G)
  | _, [], h => by
    obtain rfl : _ = y := h
    simp [self]
  | _, a :: p, ⟨h, _, hp⟩ => by
    subst h
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    exact (tri _ _ _).trans (add_le_add (le _ _) (le_walkWeight_of_triangle self le tri hp))

/-- A schedule of a network is a feasible potential of its distance graph: times that meet every
entry. -/
theorem isFeasiblePotential_distanceGraph_iff {D : V → V → WithTop G} {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i j, (s j : WithTop G) ≤ s i + D i j := by
  constructor
  · intro hs i j
    cases hD : D i j with
    | top => simp
    | coe w =>
      have := hs ⟨(i, j), by simp [hD]⟩ trivial
      simp only [distanceGraph, hD, WithTop.untop_coe] at this
      exact_mod_cast this
  · intro hs e _
    obtain ⟨⟨i, j⟩, he⟩ := e
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp he
    have := hs i j
    simp only [distanceGraph, ← hw, WithTop.untop_coe] at this ⊢
    exact_mod_cast this

/-! ### Path consistency -/

/-- One Floyd–Warshall round through `k`: every entry becomes the shorter of itself and the walk
through `k`.

This is `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`), kept on `WithTop G` itself:
the stop rule compares a diagonal entry with `0` and its proofs add inequalities in `G`. Stated
over `MinTropical`, the same rule reads `D k k < 1`, with `+` as `min` and `*` as addition. -/
@[expose] def relax (D : V → V → WithTop G) (k : V) : V → V → WithTop G :=
  fun i j => min (D i j) (D i k + D k j)

/-- A round is the semiring Floyd–Warshall round over the min-tropical semiring. -/
theorem relax_eq_fwStep (D : V → V → WithTop G) (k : V) :
    relax D k = fun i j =>
      MinTropical.untrop (fwStep (fun i j => MinTropical.trop (D i j)) k i j) := by
  funext i j
  simp [relax, fwStep, MinTropical.untrop_add]

/-- The loop of path consistency, on any representation `M` of a matrix that has its entries and its
round given by `entry` and `step`: rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. -/
@[expose] def closeWith {M : Type*} (entry : M → V → V → WithTop G) (step : M → V → M) :
    M → List V → V ⊕ M
  | D, [] => .inr D
  | D, k :: ks => if entry D k k < 0 then .inl k else closeWith entry step (step D k) ks

/-- Path consistency: Floyd–Warshall rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. Pivots may come in any order
and may repeat. -/
@[expose] def close : (V → V → WithTop G) → List V → V ⊕ (V → V → WithTop G) :=
  closeWith (fun D => D) relax

/-- Evaluates one closed entry `(i, j)` by replaying precomputed pivot rows and columns without
re-entering earlier closures. -/
private def evalClosedSteps {m : ℕ}
    (steps : List (Fin m × Vector (WithTop G) m × Vector (WithTop G) m))
    (val : WithTop G) (row col : Vector (WithTop G) m) : WithTop G :=
  match steps with
  | [] => val
  | (idx, rowP, colP) :: rest =>
    let rt := row.get idx
    let ct := col.get idx
    let val' := min val (rt + ct)
    let row' := Vector.ofFn fun a => min (row.get a) (rt + rowP.get a)
    let col' := Vector.ofFn fun b => min (col.get b) (colP.get b + ct)
    evalClosedSteps rest val' row' col'

/-- Runs Floyd–Warshall rounds on the materialized `m × m` pivot matrix, returning either the first
pivot whose diagonal entry is negative or the saved pivot rows and columns for each round. -/
private def closeStepsAux {m : ℕ} (kv : Vector V m) (t : ℕ)
    (P : Vector (Vector (WithTop G) m) m) :
    V ⊕ List (Fin m × Vector (WithTop G) m × Vector (WithTop G) m) :=
  if ht : t < m then
    let idx : Fin m := ⟨t, ht⟩
    if (P.get idx).get idx < 0 then
      .inl (kv.get idx)
    else
      let rowP := P.get idx
      let colP := Vector.ofFn fun b => (P.get b).get idx
      let P' := Vector.ofFn fun a =>
        let rowA := P.get a
        let ca := colP.get a
        Vector.ofFn fun b => min (rowA.get b) (ca + rowP.get b)
      (closeStepsAux kv (t + 1) P').map id ((idx, rowP, colP) :: ·)
  else
    .inr []
termination_by m - t

private theorem closeStepsAux_spec {m : ℕ} (kv : Vector V m) (t : ℕ) (ht : t ≤ m)
    (D : V → V → WithTop G) (P : Vector (Vector (WithTop G) m) m)
    (hP : ∀ a b : Fin m, (P.get a).get b = D (kv.get a) (kv.get b)) :
    (closeStepsAux kv t P).map id (fun steps i j =>
      evalClosedSteps steps (D i j)
        (Vector.ofFn fun a => D i (kv.get a))
        (Vector.ofFn fun b => D (kv.get b) j)) =
      close D (kv.toList.drop t) := by
  unfold closeStepsAux
  by_cases hlt : t < m
  · rw [dite_eq_left hlt]
    set idx : Fin m := ⟨t, hlt⟩
    have hdrop : kv.toList.drop t = kv.get idx :: kv.toList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp only [Vector.getElem_toList]
      rfl
    by_cases hneg : (P.get idx).get idx < 0
    · have hdiag : D (kv.get idx) (kv.get idx) < 0 := by simpa only [hP idx idx] using hneg
      rw [ite_eq_left hneg, hdrop, close, closeWith, ite_eq_left hdiag]
      rfl
    · have hdiag : ¬ D (kv.get idx) (kv.get idx) < 0 := by simpa only [hP idx idx] using hneg
      set rowP := P.get idx
      set colP : Vector (WithTop G) m := Vector.ofFn fun b => (P.get b).get idx
      set P' : Vector (Vector (WithTop G) m) m := Vector.ofFn fun a =>
        let rowA := P.get a
        let ca := colP.get a
        Vector.ofFn fun b => min (rowA.get b) (ca + rowP.get b)
      have hP' : ∀ a b : Fin m, (P'.get a).get b = relax D (kv.get idx) (kv.get a) (kv.get b) :=
        fun a b => by simp [P', colP, rowP, relax, hP]
      have ih := closeStepsAux_spec kv (t + 1) hlt (relax D (kv.get idx)) P' hP'
      rw [ite_eq_right hneg, hdrop, close, closeWith, ite_eq_right hdiag, ← close, ← ih,
        Sum.map_map]
      congr 1
      funext steps i j
      simp only [Function.comp_apply, evalClosedSteps, Vector.get_ofFn, relax, hP]
  · rw [dite_eq_right hlt]
    have hdrop : kv.toList.drop t = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hdrop, close, closeWith, evalClosedSteps]
termination_by m - t

/-- Compiler implementation of `close`, materializing the pivot matrix at each round. -/
def closeImpl (D : V → V → WithTop G) (ks : List V) : V ⊕ (V → V → WithTop G) :=
  let kv : Vector V ks.length := ⟨ks.toArray, List.size_toArray⟩
  let P₀ := Vector.ofFn fun a : Fin ks.length => Vector.ofFn fun b : Fin ks.length =>
    D (kv.get a) (kv.get b)
  (closeStepsAux kv 0 P₀).map id fun steps i j =>
    evalClosedSteps steps (D i j)
      (Vector.ofFn fun a => D i (kv.get a))
      (Vector.ofFn fun b => D (kv.get b) j)

/-- Proved compiler replacement of `close` by `closeImpl`. -/
@[csimp] theorem close_eq_closeImpl : @close = @closeImpl := by
  funext V G _ _ D ks
  let kv : Vector V ks.length := ⟨ks.toArray, List.size_toArray⟩
  let P₀ := Vector.ofFn fun a : Fin ks.length => Vector.ofFn fun b : Fin ks.length =>
    D (kv.get a) (kv.get b)
  have h := closeStepsAux_spec kv 0 (Nat.zero_le _) D P₀ (fun a b => by simp [P₀])
  simpa [closeImpl, kv, P₀] using h.symm

/-- If its rounds are those of `relax`, then a representation of a matrix is closed exactly as the
matrix is. -/
theorem map_closeWith {M : Type*} {entry : M → V → V → WithTop G} {step : M → V → M}
    (h : ∀ D k, entry (step D k) = relax (entry D) k) (D : M) (ks : List V) :
    (closeWith entry step D ks).map id entry = close (entry D) ks := by
  induction ks generalizing D with
  | nil => rfl
  | cons k ks ih =>
    simp only [close, closeWith]
    split
    · rfl
    · rw [ih, h, close]

/-- The times read off a matrix: each time-point at `0`, or at the least entry into it if that is
negative. -/
def schedule [Fintype V] (D : V → V → WithTop G) (j : V) : G :=
  (min (Finset.univ.inf fun i => D i j) 0).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

/-- The read-off time as an entry: `0` or the least entry into the time-point, whichever is
smaller. -/
theorem coe_schedule [Fintype V] (D : V → V → WithTop G) (j : V) :
    ((schedule D j : G) : WithTop G) = min (Finset.univ.inf fun i => D i j) 0 :=
  WithTop.coe_untop _ _

/-- The read-off time is at most every entry into the time-point. -/
theorem schedule_le [Fintype V] (D : V → V → WithTop G) (i j : V) :
    ((schedule D j : G) : WithTop G) ≤ D i j := by
  rw [coe_schedule]
  exact (min_le_left _ _).trans (Finset.inf_le (Finset.mem_univ i))

/-- The read-off time is `0` or one of the entries into the time-point. -/
theorem schedule_eq_zero_or_exists [Fintype V] (D : V → V → WithTop G) (j : V) :
    schedule D j = 0 ∨ ∃ i, D i j = schedule D j := by
  have hj : (Finset.univ : Finset V).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf _ hj fun i => D i j
  have h := coe_schedule D j
  rcases min_choice (Finset.univ.inf fun i => D i j) 0 with e | e
  · exact Or.inr ⟨i, by rw [h, e, hi]⟩
  · left
    exact_mod_cast h.trans e

/-! ### What a round keeps -/

/-- Every finite entry is the weight of some walk of `D₀`'s distance graph. -/
private def Sound (D₀ D : V → V → WithTop G) : Prop :=
  ∀ i j (w : G), D i j = w → ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) i j arcs ∧
    (distanceGraph D₀).walkWeight arcs = w

/-- The triangle inequality through `k`. -/
private def Through (D : V → V → WithTop G) (k : V) : Prop :=
  ∀ i j, D i j ≤ D i k + D k j

omit [LinearOrder G] in
private theorem sound_self (D : V → V → WithTop G) : Sound D D := by
  intro i j w h
  refine ⟨[⟨(i, j), by simp [h]⟩], ⟨rfl, trivial, rfl⟩, ?_⟩
  simp [distanceGraph, ArcGraph.walkWeight, h]

private theorem sound_relax {D₀ D : V → V → WithTop G} (h : Sound D₀ D) (k : V) :
    Sound D₀ (relax D k) := by
  intro i j w hw
  rcases min_choice (D i j) (D i k + D k j) with e | e
  · exact h i j w (by rw [← e]; exact hw)
  · simp only [TemporalNetworks.relax, e] at hw
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hw
    obtain ⟨as, has, haw⟩ := h i k a ha.symm
    obtain ⟨bs, hbs, hbw⟩ := h k j b hb.symm
    refine ⟨as ++ bs, has.append hbs, ?_⟩
    rw [ArcGraph.walkWeight_append, ← hab, haw, hbw]

variable [IsOrderedAddMonoid G]

private theorem relax_row {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (j : V) :
    relax D k k j = D k j :=
  min_eq_left (le_add_of_nonneg_left hk)

private theorem relax_col {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (i : V) :
    relax D k i k = D i k :=
  min_eq_left (le_add_of_nonneg_right hk)

private theorem through_relax {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) :
    Through (relax D k) k := by
  intro i j
  rw [relax_col hk, relax_row hk]
  exact min_le_right _ _

private theorem through_relax_of {D : V → V → WithTop G} {k k' : V} (hk : 0 ≤ D k k)
    (h : Through D k') : Through (relax D k) k' := by
  intro i j
  have hij : relax D k i j ≤ D i j := min_le_left _ _
  have hvia : relax D k i j ≤ D i k + D k j := min_le_right _ _
  rcases min_choice (D i k') (D i k + D k k') with e1 | e1 <;>
    rcases min_choice (D k' j) (D k' k + D k j) with e2 | e2 <;>
    simp only [TemporalNetworks.relax] at e1 e2 ⊢ <;> rw [e1, e2]
  · exact hij.trans (h i j)
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k' + D k' k + D k j := add_le_add_left (h i k) _
      _ = _ := add_assoc _ _ _
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k' + D k' j) := add_le_add_right (h k j) _
      _ = _ := (add_assoc _ _ _).symm
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k + D k j) := add_le_add_right (le_add_of_nonneg_left hk) _
      _ ≤ D i k + (D k k' + D k' k + D k j) := add_le_add_right (add_le_add_left (h k k) _) _
      _ = _ := by simp only [add_assoc]

private theorem close_spec (D₀ : V → V → WithTop G) :
    ∀ (ks : List V) (D : V → V → WithTop G) (done : List V),
      Sound D₀ D → (∀ i j, D i j ≤ D₀ i j) → (∀ k ∈ done, Through D k) →
        match close D ks with
        | .inl k => ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) k k arcs ∧
            (distanceGraph D₀).walkWeight arcs < 0
        | .inr D' => (∀ i j, D' i j ≤ D₀ i j) ∧ (∀ k ∈ done ++ ks, Through D' k) ∧ Sound D₀ D'
  | [], D, done, hs, hle, hdone => by simpa [close, closeWith] using ⟨hle, hdone, hs⟩
  | k :: ks, D, done, hs, hle, hdone => by
    by_cases hneg : D k k < 0
    · simp only [close, closeWith, hneg, ↓reduceIte]
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hneg le_top).ne
      obtain ⟨arcs, harcs, hweight⟩ := hs k k w hw.symm
      refine ⟨arcs, harcs, hweight.trans_lt ?_⟩
      rw [← hw] at hneg
      exact_mod_cast hneg
    · have hk : 0 ≤ D k k := not_lt.mp hneg
      have := close_spec D₀ ks (relax D k) (done ++ [k]) (sound_relax hs k)
        (fun i j => (min_le_left _ _).trans (hle i j)) (by
          intro k' hk'
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact through_relax_of hk (hdone k' hk')
          · rw [List.mem_singleton.mp hk']
            exact through_relax hk)
      simp only [close, closeWith, hneg, ↓reduceIte]
      simpa [close] using this

/-! ### Path consistency decides consistency -/

/-- **A stop is a certificate**: when path consistency stops at `k`, the original distance graph
has a closed walk at `k` of negative weight. -/
theorem exists_isWalk_walkWeight_neg_of_close_eq_inl {D : V → V → WithTop G} {ks : List V} {k : V}
    (h : close D ks = .inl k) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) k k arcs ∧
      (distanceGraph D).walkWeight arcs < 0 := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this

/-- **A closed matrix** satisfies the triangle inequality through every pivot. -/
theorem le_add_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) (i j : V) : D' i j ≤ D' i k + D' k j := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.2.1 k (by simpa using hk) i j

/-- **Closed entries are walk weights**: a finite entry of a closed matrix is the weight of a walk
in the original distance graph. The pivots need not include every time-point. -/
theorem exists_isWalk_walkWeight_eq_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {i j : V} {w : G} (hw : D' i j = w) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) i j arcs ∧
      (distanceGraph D).walkWeight arcs = w := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.2.2 i j w hw

/-- **A closed matrix** lies below the original. -/
theorem le_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') (i j : V) : D' i j ≤ D i j := by
  have := close_spec D ks D [] (sound_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.1 i j

omit [IsOrderedAddMonoid G] in
/-- On a matrix closed under the triangle inequality, times that are at most every entry into
them, and are each `0` or one of those entries, meet every entry. -/
private theorem le_add_of_triangle {D : V → V → WithTop G} (hD : ∀ i j k, D i j ≤ D i k + D k j)
    {s : V → G} (hle : ∀ i j, (s j : WithTop G) ≤ D i j)
    (hsrc : ∀ j, s j = 0 ∨ ∃ i, D i j = s j) (i j : V) :
    (s j : WithTop G) ≤ s i + D i j := by
  rcases hsrc i with h0 | ⟨f, hf⟩
  · rw [h0, WithTop.coe_zero, zero_add]
    exact hle i j
  · rw [← hf]
    exact (hle f j).trans (hD f j i)

/-- **The times read off a closed matrix are a schedule** of the original network. -/
theorem isFeasiblePotential_schedule [Fintype V]
    {D D' : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (schedule D') := by
  rw [isFeasiblePotential_distanceGraph_iff]
  intro i j
  have hs := le_add_of_triangle (fun i j k => le_add_of_close_eq_inr h (hks k) i j) (schedule_le D')
    (schedule_eq_zero_or_exists D')
  exact (hs i j).trans (add_le_add_right (le_of_close_eq_inr h i j) _)

omit [IsOrderedAddMonoid G] in
/-- **Path consistency decides consistency**: a network has a schedule exactly when path
consistency through every time-point closes its matrix.

This combines [DechterMeiriPearl1991], Theorem 3.1 (p. 69: an STP is consistent iff its distance
graph has no negative cycle, credited there to Shostak, Liao and Wong, and Leiserson and Saxe)
with the consistency test in the paragraph before Fig. 4 (p. 72): Floyd–Warshall, with a negative
cycle detected by the sign of a diagonal entry. The negative-cycle form of Theorem 3.1 for any
arc graph is `exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`.

The setting differs from the source in these ways:

* Times lie in any linearly ordered cancellative commutative monoid rather than the reals. Only
  this theorem needs cancellation: the certificates hold in any linearly ordered commutative
  monoid.
* The run stops before the round through the first pivot whose current diagonal entry is
  negative, instead of a scan of the diagonal at the end; pivots may come in any order and repeat.
* The diagonal is neither reset to `0` first nor `0` after closing, so a negative self-loop, which
  the source's model has no room for, is kept and found.
* The source's networks contain a reference time-point `X₀`; here there is none. The schedule
  read off puts each time-point at `0` or at the least entry into it. It plays the role of the
  scenario `S₁` of Corollary 3.2 for the network extended by a fresh `X₀` with an arc of weight
  `0` to every time-point, not of a network that already contains `X₀`; that correspondence, and
  whether the schedule is the latest of its kind, are not proved here. -/
theorem exists_isFeasiblePotential_iff_close_eq_inr [IsOrderedCancelAddMonoid G]
    {D : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) :
    (∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ↔
      ∃ D', close D ks = .inr D' := by
  constructor
  · rintro ⟨s, hs⟩
    cases h : close D ks with
    | inl k =>
      obtain ⟨arcs, harcs, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl h
      exact absurd (hs.walkWeight_nonneg harcs) (not_le.mpr hneg)
    | inr D' => exact ⟨D', rfl⟩
  · rintro ⟨D', h⟩
    classical
    have := Fintype.ofList ks hks
    exact ⟨_, isFeasiblePotential_schedule hks h⟩

/-! A negative self-loop stops the run at once; two constraints that agree close the matrix, and
two that contradict each other stop it at the second pivot, once the round through the
first has found the cycle. Without that second pivot the run closes the matrix of the same
inconsistent network, which is why the headline asks for every time-point among the pivots. -/

private def selfLoop : Fin 2 → Fin 2 → WithTop ℤ := fun i j => if i = 0 ∧ j = 0 then ((-1 : ℤ) :
    WithTop ℤ) else ⊤

private example : (close selfLoop [0, 1]).isLeft = true := by decide

private def agree : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 5 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close agree [0, 1]).isRight = true := by decide

private def contradict : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close contradict [0, 1]).getLeft? = some 1 := by decide

private example : (close contradict [0]).isRight = true := by decide

end Cslib.Algorithms.TemporalNetworks
