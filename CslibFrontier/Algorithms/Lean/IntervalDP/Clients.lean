/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.OptimalBST.Knuth

/-!
# Interval dynamic programming: matrix-chain multiplication and polygon triangulation

This module generalizes the `k`-independent interval recurrence of
`CslibFrontier.Algorithms.Lean.OptimalBST.Basic` to split-dependent weights `w : ℕ → ℕ → ℕ → β`:
```
c(i, j) = 0                                                   for j ≤ i + 1,
c(i, j) = min_{i < k < j} (w i k j + c(i, k) + c(k, j))       for i + 1 < j.
```
A split tree `t : BinaryTree ℕ` satisfying `IsSplitTree i j t` decomposes the interval `[i, j]`
(`i < j`) into atomic unit segments `[a, a + 1]` (leaves) by splitting each `[a, b]` at some
`a < k < b`. Shifting the right endpoint by one identifies `IsSplitTree i j` with
`OptimalBST.IsBST i (j - 1)` (`isSplitTree_iff_isBST`), and `intervalOptCost` specializes to
`OptimalBST.optCost` when `w` is independent of `k` (`intervalOptCost_eq_optimalBST`).

Reusing the table and scan infrastructure of `CslibFrontier.Algorithms.Lean.OptimalBST.Knuth`,
`intervalDP` computes `intervalOptCost w 0 n` and an attaining split tree `intervalOptTree w 0 n`
bottom-up by increasing interval length (`intervalDP_eq`).

Two classical clients instantiate the recurrence:

1. **Matrix-chain multiplication** ([CLRS2009], Section 15.2): `n` matrices `A₁, …, Aₙ` where
   `Aₜ` has dimensions `dims (t - 1) × dims t`, with split weight
   `matrixChainWeight dims i k j = dims i * dims k * dims j`. `isLeast_matrixChainCost` proves
   that `intervalOptCost (matrixChainWeight dims) i j` is the minimum scalar-multiplication cost
   over all full parenthesizations of `A_{i + 1} ⋯ A_j`.
2. **Optimal polygon triangulation**: a convex `(j - i + 1)`-gon on vertices `i, …, j`, where a
   split tree encodes its dual triangulation into `j - i - 1` triangles (`triangles`,
   `length_triangles`) and `j - i - 2` pairwise non-crossing internal chords (`diagonals`,
   `length_diagonals`, `diagonals_nonCrossing`). `isLeast_triangulationCost` proves optimality
   for any triangle weight `w : Triangle → β`.

Unlike Knuth's weight for optimal binary search trees, general matrix-chain multiplication fails
both the quadrangle inequality (`OptimalBST.QuadrangleIneq`) on its optimal cost table and
monotonicity of optimal split points under every tie-breaking rule
(`exists_matrixChain_not_quadrangleIneq_and_not_split_mono`, witnessed by `[1, 1, 2, 5, 1]`).

## Main definitions

* `Cslib.Algorithms.Lean.IntervalDP.IsSplitTree`: full binary split trees of `[i, j]` (`i < j`).
* `Cslib.Algorithms.Lean.IntervalDP.splitTreeCost`: split-weighted cost of a split tree.
* `Cslib.Algorithms.Lean.IntervalDP.intervalOptCost`, `intervalOptSplit`, `intervalOptTree`:
  the `k`-dependent interval recurrence, largest optimal split, and attaining tree.
* `Cslib.Algorithms.Lean.IntervalDP.intervalDP`: bottom-up cubic dynamic program returning the
  optimal cost and tree.
* `Cslib.Algorithms.Lean.IntervalDP.matrixChainWeight`: scalar-multiplication split weight
  `dims i * dims k * dims j`.
* `Cslib.Algorithms.Lean.IntervalDP.Triangle`, `triangles`, `diagonals`, `ChordsCross`,
  `triangulationCost`: triangle decomposition, non-crossing internal chords, and polygon
  triangulation cost.

## Main results

* `Cslib.Algorithms.Lean.IntervalDP.isSplitTree_iff_isBST`,
  `Cslib.Algorithms.Lean.IntervalDP.intervalOptCost_eq_optimalBST`: specialization to
  `Cslib.Algorithms.Lean.OptimalBST`.
* `Cslib.Algorithms.Lean.IntervalDP.isLeast_intervalOptCost`,
  `Cslib.Algorithms.Lean.IntervalDP.intervalDP_eq`: optimality of the recurrence and correctness
  of the bottom-up dynamic program.
* `Cslib.Algorithms.Lean.IntervalDP.isLeast_matrixChainCost`: optimality for matrix-chain
  multiplication.
* `Cslib.Algorithms.Lean.IntervalDP.length_triangles`,
  `Cslib.Algorithms.Lean.IntervalDP.length_diagonals`,
  `Cslib.Algorithms.Lean.IntervalDP.diagonals_nonCrossing`,
  `Cslib.Algorithms.Lean.IntervalDP.isLeast_triangulationCost`: geometric validity and optimality
  for convex polygon triangulation.
* `Cslib.Algorithms.Lean.IntervalDP.exists_matrixChain_not_quadrangleIneq_and_not_split_mono`:
  checked counterexample where matrix-chain optimal cost fails `QuadrangleIneq` and every optimal
  split violates split monotonicity.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 15.2][CLRS2009]
-/

public section

namespace Cslib.Algorithms.Lean.IntervalDP

open Finset
open Cslib.Algorithms.Lean.OptimalBST
  (Entry Table Solution setCell foldl_setCell scan ScanInv scanInv_scan QuadrangleIneq)

variable {β : Type*}

/-! ### Full binary split trees on `[i, j]` -/

/-- `IsSplitTree i j t`: `t` is a full binary split tree of the interval `[i, j]` (`i < j`),
whose leaves are unit segments `[a, a + 1]` and whose internal nodes split `[a, b]` at `k`
(`a < k < b`) into `[a, k]` and `[k, b]`. -/
inductive IsSplitTree : ℕ → ℕ → BinaryTree ℕ → Prop
  | leaf (i : ℕ) : IsSplitTree i (i + 1) .nil
  | split {i j k : ℕ} {l r : BinaryTree ℕ} (hik : i < k) (hkj : k < j) :
      IsSplitTree i k l → IsSplitTree k j r → IsSplitTree i j (.node k l r)

theorem IsSplitTree.lt {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) : i < j := by
  induction h <;> omega

/-- Shifting the right endpoint by one identifies split trees on `[i, j]` with binary search trees
on the keys `i + 1, …, j - 1`. -/
theorem isSplitTree_iff_isBST {i j : ℕ} {t : BinaryTree ℕ} :
    IsSplitTree i j t ↔ i < j ∧ OptimalBST.IsBST i (j - 1) t := by
  constructor
  · intro h
    induction h with
    | leaf i => exact ⟨Nat.lt_succ_self i, Nat.add_sub_cancel i 1 ▸ .nil i⟩
    | split hik hkj _ _ ihl ihr => exact ⟨hik.trans hkj, .node hik (by omega) ihl.2 ihr.2⟩
  · rintro ⟨hij, hbst⟩
    generalize hj' : j - 1 = j' at hbst
    induction hbst generalizing j with
    | nil i => exact (by omega : j = i + 1) ▸ .leaf i
    | @node i j' k l r hik hkj _ _ ihl ihr =>
      exact .split hik (by omega) (ihl (by omega) rfl) (ihr (by omega) hj')

/-! ### Split-dependent interval recurrence -/

section Cost

variable [AddCommMonoid β]

/-- Total split cost of a split tree `t` on `[i, j]`: leaves cost `0`, and a node splitting
`[a, b]` at `k` charges `w a k b` plus the costs of its left and right subtrees. -/
@[expose] def splitTreeCost (w : ℕ → ℕ → ℕ → β) : ℕ → ℕ → BinaryTree ℕ → β
  | _, _, .nil => 0
  | i, j, .node k l r => w i k j + splitTreeCost w i k l + splitTreeCost w k j r

/-- For a `k`-independent interval weight, `splitTreeCost` agrees with `OptimalBST.treeCost` after
shifting the right endpoint by one. -/
theorem splitTreeCost_eq_treeCost (w : ℕ → ℕ → β) {i j : ℕ} {t : BinaryTree ℕ}
    (h : IsSplitTree i j t) :
    splitTreeCost (fun a _ b => w a (b - 1)) i j t = OptimalBST.treeCost w i (j - 1) t := by
  induction h with
  | leaf _ => rfl
  | split _ _ _ _ ihl ihr => rw [splitTreeCost, OptimalBST.treeCost, ihl, ihr]

end Cost

section Recurrence

variable [AddCommMonoid β] [LinearOrder β]

/-- Fuel-bounded evaluator for the `k`-dependent interval recurrence. -/
@[expose] def intervalOptCostAux (w : ℕ → ℕ → ℕ → β) : ℕ → ℕ → ℕ → β
  | 0, _, _ => 0
  | f + 1, i, j =>
    if h : i + 1 < j then
      (Ioo i j).inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ fun k =>
        w i k j + intervalOptCostAux w f i k + intervalOptCostAux w f k j
    else 0

/-- The optimal cost `c(i, j)` of the `k`-dependent interval recurrence
`c(i, j) = min_{i < k < j} (w i k j + c(i, k) + c(k, j))`, with `c(i, j) = 0` for `j ≤ i + 1`. -/
@[expose] def intervalOptCost (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : β :=
  intervalOptCostAux w (j - i) i j

private theorem intervalOptCostAux_eq (w : ℕ → ℕ → ℕ → β) :
    ∀ {f g i j : ℕ}, j - i ≤ f → j - i ≤ g →
      intervalOptCostAux w f i j = intervalOptCostAux w g i j
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, _, _, hf, _ => by
      rw [intervalOptCostAux, intervalOptCostAux, dite_eq_right (by omega)]
  | _ + 1, 0, _, _, _, hg => by
      rw [intervalOptCostAux, intervalOptCostAux, dite_eq_right (by omega)]
  | _ + 1, g + 1, i, j, hf, hg => by
    simp only [intervalOptCostAux]
    split_ifs with h
    · exact inf'_congr _ rfl fun k hk => by
        rw [intervalOptCostAux_eq w (i := i) (j := k) (g := g) (by grind) (by grind),
          intervalOptCostAux_eq w (i := k) (j := j) (g := g) (by grind) (by grind)]
    · rfl

/-- The total cost of splitting `[i, j]` at `k` using optimal subproblems on `[i, k]` and
`[k, j]`. -/
@[expose] def intervalSplitCost (w : ℕ → ℕ → ℕ → β) (i j k : ℕ) : β :=
  w i k j + intervalOptCost w i k + intervalOptCost w k j

theorem intervalOptCost_of_le (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : j ≤ i + 1) :
    intervalOptCost w i j = 0 := by
  rw [intervalOptCost, intervalOptCostAux_eq w le_rfl (by omega : j - i ≤ 1)]
  exact dite_eq_right (by omega)

/-- The recurrence equation for `intervalOptCost`. -/
theorem intervalOptCost_eq (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptCost w i j =
      (Ioo i j).inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ (intervalSplitCost w i j) := by
  rw [intervalOptCost, intervalOptCostAux_eq w le_rfl (Nat.le_succ _), intervalOptCostAux,
    dite_eq_left h]
  exact inf'_congr _ rfl fun k hk => by
    rw [intervalSplitCost, intervalOptCost, intervalOptCost,
      intervalOptCostAux_eq w (i := i) (j := k) (by grind) le_rfl,
      intervalOptCostAux_eq w (i := k) (j := j) (by grind) le_rfl]

/-- The largest optimal split point of `[i, j]` (and `0` when `j ≤ i + 1`). -/
@[expose] def intervalOptSplit (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : ℕ :=
  ((Ioo i j).filter fun k =>
    ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k').sup id

theorem intervalOptSplit_spec (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptSplit w i j ∈ Ioo i j ∧
      ∀ k ∈ Ioo i j,
        intervalSplitCost w i j (intervalOptSplit w i j) ≤ intervalSplitCost w i j k := by
  obtain ⟨k, hk, hkeq⟩ :=
    exists_mem_eq_inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ (intervalSplitCost w i j)
  obtain ⟨r, hr, hreq⟩ := exists_mem_eq_sup
    ((Ioo i j).filter fun k =>
      ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k')
    ⟨k, mem_filter.2 ⟨hk, fun k' hk' => hkeq ▸ inf'_le _ hk'⟩⟩ id
  rw [intervalOptSplit, hreq]
  exact mem_filter.1 hr

theorem intervalOptSplit_mem (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptSplit w i j ∈ Ioo i j :=
  (intervalOptSplit_spec w h).1

theorem le_intervalOptSplit (w : ℕ → ℕ → ℕ → β) {i j k : ℕ} (hk : k ∈ Ioo i j)
    (hopt : ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k') :
    k ≤ intervalOptSplit w i j :=
  le_sup (f := id) (mem_filter.2 ⟨hk, hopt⟩)

theorem intervalOptSplit_of_le (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : j ≤ i + 1) :
    intervalOptSplit w i j = 0 := by
  simp [intervalOptSplit, show Ioo i j = ∅ from eq_empty_of_forall_notMem fun _ => by grind]

theorem intervalOptCost_eq_optSplit (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptCost w i j = intervalSplitCost w i j (intervalOptSplit w i j) := by
  have hspec := intervalOptSplit_spec w h
  exact (intervalOptCost_eq w h).trans (le_antisymm (inf'_le _ hspec.1) (le_inf' _ _ hspec.2))

/-- Build a split tree from a split-point table `R` with explicit fuel. -/
@[expose] def buildSplitTree (R : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → BinaryTree ℕ
  | 0, _, _ => .nil
  | f + 1, i, j =>
    if i + 1 < j then
      .node (R i j) (buildSplitTree R f i (R i j)) (buildSplitTree R f (R i j) j)
    else .nil

/-- An optimal split tree on `[i, j]`, read off the largest optimal splits. -/
@[expose] def intervalOptTree (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : BinaryTree ℕ :=
  buildSplitTree (intervalOptSplit w) (j - i) i j

private theorem buildSplitTree_congr {R R' : ℕ → ℕ → ℕ} :
    ∀ {f i j : ℕ}, (∀ a b, i ≤ a → a + 1 < b → b ≤ j → R a b = R' a b) →
      (∀ a b, i ≤ a → a + 1 < b → b ≤ j → R a b ∈ Ioo a b) →
      buildSplitTree R f i j = buildSplitTree R' f i j
  | 0, _, _, _, _ => rfl
  | _ + 1, i, j, hR, hmem => by
    simp only [buildSplitTree]
    split_ifs with h
    · have := hmem i j le_rfl h le_rfl
      rw [← hR i j le_rfl h le_rfl]
      exact congrArg₂ (BinaryTree.node _) (buildSplitTree_congr (by grind) (by grind))
        (buildSplitTree_congr (by grind) (by grind))
    · rfl

private theorem buildSplitTree_optSplit_spec (w : ℕ → ℕ → ℕ → β) :
    ∀ {f i j : ℕ}, j - i ≤ f → i < j →
      IsSplitTree i j (buildSplitTree (intervalOptSplit w) f i j) ∧
        splitTreeCost w i j (buildSplitTree (intervalOptSplit w) f i j) = intervalOptCost w i j
  | 0, _, _, hf, hij => by omega
  | f + 1, i, j, hf, hij => by
    by_cases h : i + 1 < j
    · have hm := mem_Ioo.1 (intervalOptSplit_mem w h)
      obtain ⟨hl, hlc⟩ := buildSplitTree_optSplit_spec w (f := f) (by omega) hm.1
      obtain ⟨hr, hrc⟩ := buildSplitTree_optSplit_spec w (f := f) (by omega) hm.2
      exact ⟨by simpa only [buildSplitTree, ite_eq_left h] using .split hm.1 hm.2 hl hr,
        by simp [buildSplitTree, h, splitTreeCost, hlc, hrc,
          intervalOptCost_eq_optSplit w h, intervalSplitCost]⟩
    · obtain rfl : j = i + 1 := by omega
      simp [buildSplitTree, splitTreeCost, intervalOptCost_of_le w le_rfl, IsSplitTree.leaf]

theorem isSplitTree_intervalOptTree (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    IsSplitTree i j (intervalOptTree w i j) :=
  (buildSplitTree_optSplit_spec w le_rfl hij).1

theorem splitTreeCost_intervalOptTree (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    splitTreeCost w i j (intervalOptTree w i j) = intervalOptCost w i j :=
  (buildSplitTree_optSplit_spec w le_rfl hij).2

theorem intervalOptCost_le (w : ℕ → ℕ → ℕ → β) {i j k : ℕ} (hk : k ∈ Ioo i j) :
    intervalOptCost w i j ≤ intervalSplitCost w i j k :=
  intervalOptCost_eq w (lt_of_le_of_lt (mem_Ioo.1 hk).1 (mem_Ioo.1 hk).2) ▸ inf'_le _ hk

section Ordered

variable [IsOrderedAddMonoid β]

/-- The recurrence is at most the cost of every split tree on `[i, j]`. -/
theorem intervalOptCost_le_splitTreeCost (w : ℕ → ℕ → ℕ → β) {i j : ℕ} {t : BinaryTree ℕ}
    (h : IsSplitTree i j t) : intervalOptCost w i j ≤ splitTreeCost w i j t := by
  induction h with
  | leaf i => simp [intervalOptCost_of_le w le_rfl, splitTreeCost]
  | split hik hkj _ _ ihl ihr =>
    exact (intervalOptCost_le w (mem_Ioo.2 ⟨hik, hkj⟩)).trans
      (add_le_add (add_le_add le_rfl ihl) ihr)

/-- **Optimality of the `k`-dependent interval recurrence**: for `i < j`, `intervalOptCost w i j`
is the least cost over all split trees on `[i, j]`, attained by `intervalOptTree w i j`. -/
theorem isLeast_intervalOptCost (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ splitTreeCost w i j t = c} (intervalOptCost w i j) :=
  ⟨⟨intervalOptTree w i j, isSplitTree_intervalOptTree w hij, splitTreeCost_intervalOptTree w hij⟩,
    fun _ ⟨_, ht, hc⟩ => hc ▸ intervalOptCost_le_splitTreeCost w ht⟩

/-- **Specialization to `OptimalBST.optCost`**: for a `k`-independent interval weight,
`intervalOptCost` recovers `OptimalBST.optCost` with the right endpoint shifted by one. -/
theorem intervalOptCost_eq_optimalBST (w : ℕ → ℕ → β) (i j : ℕ) :
    intervalOptCost (fun a _ b => w a (b - 1)) i j = OptimalBST.optCost w i (j - 1) := by
  by_cases h : i + 1 < j
  · rw [intervalOptCost_eq _ h, OptimalBST.optCost_eq w (by omega),
      apply_inf'_eq_inf'_comp _ (w i (j - 1) + ·) fun _ _ =>
        Monotone.map_min (fun _ _ hle => add_le_add le_rfl hle)]
    refine inf'_congr _ (Finset.ext fun _ => by grind) fun k hk => ?_
    have := mem_Ioo.1 hk
    simp only [intervalSplitCost, Function.comp_apply, OptimalBST.splitCost,
      intervalOptCost_eq_optimalBST w i k, intervalOptCost_eq_optimalBST w k j, add_assoc]
  · rw [intervalOptCost_of_le _ (by omega), OptimalBST.optCost_of_le w (by omega)]
termination_by j - i

end Ordered

/-! ### Bottom-up cubic dynamic program -/

/-- Candidate split cost for `[i, j]` at `k`, read from a dynamic-programming table `T`. -/
@[expose] def intervalCand (w : ℕ → ℕ → ℕ → β) (T : Table β) (i j k : ℕ) : β :=
  w i k j + (T i k).cost + (T k j).cost

/-- Fill the diagonal of intervals `[i, i + d]` (`d ≥ 2`, `i + d ≤ n`), reading only `T`. -/
@[expose] def intervalDiag (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (T : Table β) : Table β :=
  (List.range (n + 1 - d)).foldl
    (fun U i => setCell d U i (scan (intervalCand w T i (i + d)) (i + 1) (i + d - 1))) T

/-- The bottom-up table after filling diagonals up to length `d`. -/
@[expose] def intervalTable (w : ℕ → ℕ → ℕ → β) (n : ℕ) : ℕ → Table β
  | 0 => fun _ _ => ⟨0, 0⟩
  | 1 => fun _ _ => ⟨0, 0⟩
  | d + 2 => intervalDiag w n (d + 2) (intervalTable w n (d + 1))

/-- Bottom-up cubic dynamic program computing the optimal cost and an attaining split tree on
`[0, n]`. -/
@[expose] def intervalDP (w : ℕ → ℕ → ℕ → β) (n : ℕ) : Solution β :=
  let T := intervalTable w n n
  ⟨(T 0 n).cost, buildSplitTree (fun i j => (T i j).root) n 0 n⟩

private def TableAgrees (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (T : Table β) : Prop :=
  ∀ a b, b ≤ n → b - a ≤ d → T a b = ⟨intervalOptCost w a b, intervalOptSplit w a b⟩

private theorem intervalCell_eq_opt {w : ℕ → ℕ → ℕ → β} {n d : ℕ} {T : Table β}
    (hT : TableAgrees w n (d + 1) T) {i : ℕ} (hj : i + (d + 2) ≤ n) :
    scan (intervalCand w T i (i + (d + 2))) (i + 1) (i + (d + 2) - 1) =
      ⟨intervalOptCost w i (i + (d + 2)), intervalOptSplit w i (i + (d + 2))⟩ := by
  set j := i + (d + 2)
  have hij : i + 1 < j := by omega
  have hcand (k : ℕ) (hk : k ∈ Ioo i j) : intervalCand w T i j k = intervalSplitCost w i j k := by
    rw [intervalCand, intervalSplitCost, hT i k (by grind) (by grind), hT k j hj (by grind)]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := scanInv_scan (intervalCand w T i j) (by omega : i + 1 ≤ j - 1)
  set e := scan (intervalCand w T i j) (i + 1) (j - 1)
  have hopt := intervalOptSplit_spec w hij
  have her : e.root ∈ Ioo i j := by grind
  have hecost : e.cost = intervalSplitCost w i j e.root := e₃.trans (hcand _ her)
  have heq : e.root = intervalOptSplit w i j := le_antisymm
    (le_intervalOptSplit w her fun k hk =>
      hecost ▸ (e₄ _ (by grind) (by grind)).trans ((hcand _ hopt.1).le.trans (hopt.2 k hk)))
    (not_lt.1 fun hlt => (hecost ▸ hcand _ hopt.1 ▸ e₅ _ hlt (by grind)).not_ge (hopt.2 _ her))
  exact Entry.ext (by rw [intervalOptCost_eq_optSplit w hij, ← heq, hecost]) heq

private theorem agrees_intervalTable (w : ℕ → ℕ → ℕ → β) (n : ℕ) :
    ∀ d, TableAgrees w n d (intervalTable w n d)
  | 0 | 1 => fun _ _ _ hab => by
    rw [intervalTable, intervalOptCost_of_le w (by omega), intervalOptSplit_of_le w (by omega)]
  | d + 2 => fun a b hb hab => by
    rw [intervalTable, intervalDiag, foldl_setCell]
    split_ifs with h
    · obtain ⟨_, rfl⟩ := h
      exact intervalCell_eq_opt (agrees_intervalTable w n (d + 1)) hb
    · exact agrees_intervalTable w n (d + 1) a b hb (by grind)

/-- **Correctness of the bottom-up interval DP**: `intervalDP w n` computes `intervalOptCost w 0 n`
and `intervalOptTree w 0 n`. -/
theorem intervalDP_eq (w : ℕ → ℕ → ℕ → β) (n : ℕ) :
    intervalDP w n = ⟨intervalOptCost w 0 n, intervalOptTree w 0 n⟩ := by
  have hT := agrees_intervalTable w n n
  have hR (a b : ℕ) (_ : 0 ≤ a) (_ : a + 1 < b) (hb : b ≤ n) :=
    congrArg Entry.root (hT a b hb ((Nat.sub_le b a).trans hb))
  simp only [intervalDP, hT 0 n le_rfl le_rfl, intervalOptTree, Nat.sub_zero,
    buildSplitTree_congr hR fun a b ha hab hb => hR a b ha hab hb ▸ intervalOptSplit_mem w hab]

/-! ### Materialized array implementation for compiled execution -/

private def readTable (n : ℕ) (arr : Array (Entry β)) (i j : ℕ) : Entry β :=
  if h : i ≤ n ∧ j ≤ n ∧ i * (n + 1) + j < arr.size then arr[i * (n + 1) + j] else ⟨0, 0⟩

private def intervalDiagArr (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (arr : Array (Entry β)) :
    Array (Entry β) :=
  (List.range (n + 1 - d)).foldl
    (fun acc i =>
      let e := scan
        (fun k =>
          w i k (i + d) + (readTable n acc i k).cost + (readTable n acc k (i + d)).cost)
        (i + 1) (i + d - 1)
      acc.setIfInBounds (i * (n + 1) + (i + d)) e)
    arr

private def intervalTableArr (w : ℕ → ℕ → ℕ → β) (n : ℕ) : ℕ → Array (Entry β)
  | 0 => Array.replicate ((n + 1) * (n + 1)) ⟨0, 0⟩
  | 1 => Array.replicate ((n + 1) * (n + 1)) ⟨0, 0⟩
  | d + 2 => intervalDiagArr w n (d + 2) (intervalTableArr w n (d + 1))

private theorem flatIdx_inj {n a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ ≤ n) (hb₂ : b₂ ≤ n)
    (h : a₁ * (n + 1) + b₁ = a₂ * (n + 1) + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (a₁ * (n + 1) + b₁) / (n + 1) = a₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have h2 : (a₂ * (n + 1) + b₂) / (n + 1) = a₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have ha : a₁ = a₂ := h1.symm.trans ((congrArg (· / (n + 1)) h).trans h2)
  subst ha
  exact ⟨rfl, by omega⟩

private theorem flatIdx_lt {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    i * (n + 1) + j < (n + 1) * (n + 1) := by
  calc i * (n + 1) + j < i * (n + 1) + (n + 1) := by omega
    _ = (i + 1) * (n + 1) := by rw [Nat.succ_mul]
    _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)

omit [LinearOrder β] in
private theorem readTable_setIfInBounds {n i j a b : ℕ} {arr : Array (Entry β)} {e : Entry β}
    (hsz : arr.size = (n + 1) * (n + 1)) (hi : i ≤ n) (hj : j ≤ n) :
    readTable n (arr.setIfInBounds (i * (n + 1) + j) e) a b =
      if a = i ∧ b = j then e else readTable n arr a b := by
  have hlt := hsz ▸ flatIdx_lt hi hj
  unfold readTable
  by_cases hab : a ≤ n ∧ b ≤ n
  · have hlt' := hsz ▸ flatIdx_lt hab.1 hab.2
    simp only [hab, hlt', Array.size_setIfInBounds, and_self, ↓reduceDIte,
      Array.getElem_setIfInBounds]
    by_cases hidx : i * (n + 1) + j = a * (n + 1) + b
    · obtain ⟨rfl, rfl⟩ := flatIdx_inj hj hab.2 hidx
      simp
    · have hne : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hidx rfl
      simp [hidx, hne]
  · have hne : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hab ⟨hi, hj⟩
    have hneg : ¬ (a ≤ n ∧ b ≤ n ∧ a * (n + 1) + b < arr.size) := fun h => hab ⟨h.1, h.2.1⟩
    simp [hneg, hne]

omit [AddCommMonoid β] in
private theorem scan_congr {c₁ c₂ : ℕ → β} {lo hi : ℕ} (hle : lo ≤ hi)
    (h : ∀ k, lo ≤ k → k ≤ hi → c₁ k = c₂ k) :
    scan c₁ lo hi = scan c₂ lo hi := by
  have aux : ∀ m, lo + m ≤ hi →
      (List.range' (lo + 1) m).foldl (OptimalBST.bestStep c₁) ⟨c₁ lo, lo⟩ =
        (List.range' (lo + 1) m).foldl (OptimalBST.bestStep c₂) ⟨c₂ lo, lo⟩ := by
    intro m hm
    induction m with
    | zero => simp [h lo le_rfl hle]
    | succ m ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_append, List.foldl_cons,
        List.foldl_cons, List.foldl_nil, List.foldl_nil, ih (by omega)]
      simp [OptimalBST.bestStep, h (lo + 1 + m) (by omega) (by omega)]
  exact aux (hi - lo) (by omega)

private theorem intervalDiagArr_spec (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (hd : 2 ≤ d)
    (arr : Array (Entry β)) (hsz : arr.size = (n + 1) * (n + 1)) :
    ∀ k ≤ n + 1 - d,
      let res := (List.range k).foldl
        (fun acc i =>
          let e := scan
            (fun m =>
              w i m (i + d) + (readTable n acc i m).cost + (readTable n acc m (i + d)).cost)
            (i + 1) (i + d - 1)
          acc.setIfInBounds (i * (n + 1) + (i + d)) e)
        arr
      res.size = (n + 1) * (n + 1) ∧
        ∀ a b, readTable n res a b =
          if a < k ∧ b = a + d then
            scan (intervalCand w (readTable n arr) a (a + d)) (a + 1) (a + d - 1)
          else readTable n arr a b := by
  intro k hk
  set step : Array (Entry β) → ℕ → Array (Entry β) := fun acc i =>
    let e := scan
      (fun m =>
        w i m (i + d) + (readTable n acc i m).cost + (readTable n acc m (i + d)).cost)
      (i + 1) (i + d - 1)
    acc.setIfInBounds (i * (n + 1) + (i + d)) e
  induction k with
  | zero => exact ⟨hsz, fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨hsz_k, hread_k⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hscan :
        scan (fun m =>
            w k m (k + d) + (readTable n ((List.range k).foldl step arr) k m).cost +
              (readTable n ((List.range k).foldl step arr) m (k + d)).cost)
          (k + 1) (k + d - 1) =
          scan (intervalCand w (readTable n arr) k (k + d)) (k + 1) (k + d - 1) := by
      refine scan_congr (by omega) fun m hm₁ hm₂ => ?_
      rw [hread_k k m, hread_k m (k + d), ite_eq_right (by omega), ite_eq_right (by omega),
        intervalCand]
    refine ⟨by simpa [step, Array.size_setIfInBounds] using hsz_k, fun a b => ?_⟩
    dsimp only [step]
    rw [hscan, readTable_setIfInBounds hsz_k (by omega) (by omega), hread_k a b]
    split_ifs <;> grind

private theorem intervalTableArr_spec (w : ℕ → ℕ → ℕ → β) (n : ℕ) :
    ∀ d, (intervalTableArr w n d).size = (n + 1) * (n + 1) ∧
      ∀ a b, readTable n (intervalTableArr w n d) a b = intervalTable w n d a b
  | 0 => ⟨Array.size_replicate, fun a b => by
      simp [intervalTableArr, intervalTable, readTable]⟩
  | 1 => ⟨Array.size_replicate, fun a b => by
      simp [intervalTableArr, intervalTable, readTable]⟩
  | d + 2 => by
    obtain ⟨hsz, hread⟩ := intervalTableArr_spec w n (d + 1)
    obtain ⟨hsz', hread'⟩ := intervalDiagArr_spec w n (d + 2) (by omega) _ hsz (n + 1 - (d + 2))
      le_rfl
    refine ⟨hsz', fun a b => ?_⟩
    rw [intervalTableArr, intervalDiagArr, hread' a b, intervalTable, intervalDiag, foldl_setCell]
    have hT : readTable n (intervalTableArr w n (d + 1)) = intervalTable w n (d + 1) :=
      funext fun x => funext fun y => hread x y
    simp only [List.mem_range, hT]

/-- Direct lookup compiler implementation of `intervalDiag`. -/
def intervalDiagImpl (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (T : Table β) : Table β :=
  fun a b =>
    if a < n + 1 - d ∧ b = a + d then
      scan (intervalCand w T a (a + d)) (a + 1) (a + d - 1)
    else T a b

/-- Compiled code replaces `intervalDiag` with `intervalDiagImpl`. -/
@[csimp] theorem intervalDiag_eq_intervalDiagImpl : @intervalDiag = @intervalDiagImpl := by
  funext β _ _ w n d T a b
  simp [intervalDiag, intervalDiagImpl, foldl_setCell]

/-- Materialized flat-array compiler implementation of `intervalTable`. -/
def intervalTableImpl (w : ℕ → ℕ → ℕ → β) (n d : ℕ) : Table β :=
  readTable n (intervalTableArr w n d)

/-- Compiled code replaces `intervalTable` with `intervalTableImpl`, computing the table in
`O(n³)` using a flat array instead of nested closures. -/
@[csimp] theorem intervalTable_eq_intervalTableImpl : @intervalTable = @intervalTableImpl := by
  funext β _ _ w n d a b
  exact ((intervalTableArr_spec w n d).2 a b).symm

/-- Materialized flat-array compiler implementation of `intervalDP`, building the table once and
reading both optimal cost and split points in `O(1)` per lookup. -/
def intervalDPImpl (w : ℕ → ℕ → ℕ → β) (n : ℕ) : Solution β :=
  let arr := intervalTableArr w n n
  ⟨(readTable n arr 0 n).cost, buildSplitTree (fun i j => (readTable n arr i j).root) n 0 n⟩

/-- Compiled code replaces `intervalDP` with `intervalDPImpl`, computing the DP table once in
`O(n³)` time while leaving kernel reduction unchanged. -/
@[csimp] theorem intervalDP_eq_intervalDPImpl : @intervalDP = @intervalDPImpl := by
  funext β _ _ w n
  have hT : readTable n (intervalTableArr w n n) = intervalTable w n n :=
    funext fun a => funext fun b => (intervalTableArr_spec w n n).2 a b
  simp only [intervalDP, intervalDPImpl, hT]

end Recurrence

/-! ### Client 1: Matrix-chain multiplication (CLRS Section 15.2) -/

/-- Scalar-multiplication cost of multiplying a `dims i × dims k` matrix by a
`dims k × dims j` matrix. -/
@[expose] def matrixChainWeight (dims : ℕ → ℕ) (i k j : ℕ) : ℕ :=
  dims i * dims k * dims j

/-- **Optimality of matrix-chain multiplication** ([CLRS2009], Section 15.2): for a chain of
matrices `A_{i + 1}, …, A_j` where `Aₜ` has dimensions `dims (t - 1) × dims t`, the interval
recurrence `intervalOptCost (matrixChainWeight dims) i j` is the least scalar-multiplication cost
over all full parenthesizations (`IsSplitTree i j`). -/
theorem isLeast_matrixChainCost (dims : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ splitTreeCost (matrixChainWeight dims) i j t = c}
      (intervalOptCost (matrixChainWeight dims) i j) :=
  isLeast_intervalOptCost (matrixChainWeight dims) hij

/-! ### Client 2: Optimal polygon triangulation -/

/-- A triangle `(a, b, c)` in a triangulation of a convex polygon with ordered vertices
`a < b < c`. -/
@[ext]
structure Triangle where
  /-- First vertex index. -/
  a : ℕ
  /-- Apex (middle) vertex index. -/
  b : ℕ
  /-- Last vertex index. -/
  c : ℕ
  deriving DecidableEq

/-- The list of triangles in the triangulation represented by split tree `t` on vertices
`i, …, j`: each internal split of `[a, b]` at `k` produces triangle `⟨a, k, b⟩`. -/
@[expose] def triangles : ℕ → ℕ → BinaryTree ℕ → List Triangle
  | _, _, .nil => []
  | i, j, .node k l r => ⟨i, k, j⟩ :: (triangles i k l ++ triangles k j r)

/-- An internal chord `(u, v)` (`u + 1 < v`) of a convex polygon triangulation. -/
@[ext]
structure Chord where
  /-- Smaller endpoint index. -/
  u : ℕ
  /-- Larger endpoint index. -/
  v : ℕ
  deriving DecidableEq

/-- Two chords `(u₁, v₁)` and `(u₂, v₂)` cross if their endpoints alternate strictly in cyclic
order. -/
@[expose] def ChordsCross (e₁ e₂ : Chord) : Prop :=
  (e₁.u < e₂.u ∧ e₂.u < e₁.v ∧ e₁.v < e₂.v) ∨ (e₂.u < e₁.u ∧ e₁.u < e₂.v ∧ e₂.v < e₁.v)

/-- The internal diagonals (chords strictly separating non-adjacent vertices) of the triangulation
represented by split tree `t` on vertices `i, …, j`. -/
@[expose] def diagonals : ℕ → ℕ → BinaryTree ℕ → List Chord
  | _, _, .nil => []
  | i, j, .node k l r =>
    (if i + 1 < k then [⟨i, k⟩] else []) ++ (if k + 1 < j then [⟨k, j⟩] else []) ++
      diagonals i k l ++ diagonals k j r

/-- A convex `(j - i + 1)`-gon triangulates into exactly `j - i - 1` triangles. -/
theorem length_triangles {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    (triangles i j t).length = j - i - 1 := by
  induction h <;>
    simp only [triangles, List.length_nil, List.length_cons, List.length_append, *] <;> omega

/-- Every triangle of a split tree on `[i, j]` has strictly ordered vertices inside `[i, j]`. -/
theorem mem_triangles_bounds {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t)
    {T : Triangle} (hT : T ∈ triangles i j t) :
    i ≤ T.a ∧ T.a < T.b ∧ T.b < T.c ∧ T.c ≤ j := by
  induction h with
  | leaf _ => cases hT
  | split hik hkj _ _ ihl ihr => grind [triangles]

/-- A convex `(j - i + 1)`-gon triangulation has `j - i - 2` internal diagonals. -/
theorem length_diagonals {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    (diagonals i j t).length = j - i - 2 := by
  induction h with
  | leaf _ => simp [diagonals]
  | split hik hkj _ _ ihl ihr => grind [diagonals]

/-- Every internal diagonal of a split tree on `[i, j]` connects non-adjacent vertices inside
`[i, j]`. -/
theorem mem_diagonals_bounds {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t)
    {e : Chord} (he : e ∈ diagonals i j t) :
    i ≤ e.u ∧ e.u + 1 < e.v ∧ e.v ≤ j := by
  induction h with
  | leaf _ => cases he
  | @split i j k _ _ hik hkj _ _ ihl ihr =>
    simp only [diagonals, List.mem_append] at he
    rcases he with ((h1 | h2) | h3) | h4
    · by_cases hlt : i + 1 < k
      · exact (List.mem_singleton.1 (ite_eq_left hlt ▸ h1)) ▸ ⟨le_rfl, hlt, hkj.le⟩
      · exact (List.not_mem_nil (ite_eq_right hlt ▸ h1)).elim
    · by_cases hlt : k + 1 < j
      · exact (List.mem_singleton.1 (ite_eq_left hlt ▸ h2)) ▸ ⟨hik.le, hlt, le_rfl⟩
      · exact (List.not_mem_nil (ite_eq_right hlt ▸ h2)).elim
    · exact ⟨(ihl h3).1, (ihl h3).2.1, (ihl h3).2.2.trans hkj.le⟩
    · exact ⟨hik.le.trans (ihr h4).1, (ihr h4).2.1, (ihr h4).2.2⟩

/-- **Non-crossing property**: no two internal diagonals of a split-tree triangulation cross. -/
theorem diagonals_nonCrossing {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    ∀ e₁ ∈ diagonals i j t, ∀ e₂ ∈ diagonals i j t, ¬ ChordsCross e₁ e₂ := by
  induction h with
  | leaf _ => exact fun _ he => (List.not_mem_nil he).elim
  | split hik hkj hl hr ihl ihr =>
    have := @mem_diagonals_bounds _ _ _ hl
    have := @mem_diagonals_bounds _ _ _ hr
    grind [diagonals, ChordsCross]

section TriangulationCost

variable [AddCommMonoid β]

/-- Total weight of a polygon triangulation: the sum of triangle weights over `triangles i j t`. -/
@[expose] def triangulationCost (w : Triangle → β) (i j : ℕ) (t : BinaryTree ℕ) : β :=
  ((triangles i j t).map w).sum

theorem triangulationCost_eq_splitTreeCost (w : Triangle → β) (i j : ℕ) (t : BinaryTree ℕ) :
    triangulationCost w i j t = splitTreeCost (fun a b c => w ⟨a, b, c⟩) i j t := by
  induction t generalizing i j <;>
    simp_all [triangulationCost, triangles, splitTreeCost, add_assoc]

/-- **Optimality of polygon triangulation**: for any triangle weight `w : Triangle → β`,
`intervalOptCost (fun a b c => w ⟨a, b, c⟩) i j` is the least triangulation weight over all
split-tree triangulations of the convex `(j - i + 1)`-gon on vertices `i, …, j`. -/
theorem isLeast_triangulationCost [LinearOrder β] [IsOrderedAddMonoid β] (w : Triangle → β)
    {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ triangulationCost w i j t = c}
      (intervalOptCost (fun a b c => w ⟨a, b, c⟩) i j) := by
  simpa only [triangulationCost_eq_splitTreeCost] using
    isLeast_intervalOptCost (fun a b c => w ⟨a, b, c⟩) hij

end TriangulationCost

/-! ### Failure of quadrangle inequality and split monotonicity for matrix-chain multiplication -/

/-- Four-matrix counterexample dimensions `[1, 1, 2, 5, 1]`. -/
private def counterexampleDims (i : ℕ) : ℕ :=
  [1, 1, 2, 5, 1].getD i 0

/-- **Failure of Yao's quadrangle inequality and optimal-split monotonicity for matrix-chain
multiplication**: there exists a dimension chain whose optimal cost table violates
`OptimalBST.QuadrangleIneq` and whose unique optimal splits satisfy `K(0, 3) = 2 > 1 = K(0, 4)`,
so optimal split points are non-monotone under every tie-breaking rule. -/
theorem exists_matrixChain_not_quadrangleIneq_and_not_split_mono :
    ∃ dims : ℕ → ℕ,
      ¬ QuadrangleIneq (intervalOptCost (matrixChainWeight dims)) ∧
      ∀ k₁ ∈ Ioo 0 3,
        (∀ k' ∈ Ioo 0 3,
          intervalSplitCost (matrixChainWeight dims) 0 3 k₁ ≤
            intervalSplitCost (matrixChainWeight dims) 0 3 k') →
      ∀ k₂ ∈ Ioo 0 4,
        (∀ k' ∈ Ioo 0 4,
          intervalSplitCost (matrixChainWeight dims) 0 4 k₂ ≤
            intervalSplitCost (matrixChainWeight dims) 0 4 k') →
        k₂ < k₁ :=
  ⟨counterexampleDims, fun hqi =>
    absurd (hqi (show 0 ≤ 1 by decide) (show 1 ≤ 3 by decide) (show 3 ≤ 4 by decide)) (by decide),
    by decide +kernel⟩

end Cslib.Algorithms.Lean.IntervalDP
