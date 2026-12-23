/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.IntervalCases

/-!
# Carving decompositions, branch decompositions, and binary partition trees

A *carving decomposition* of a multigraph `G : Multigraph V E`
([Seymour and Thomas][SeymourThomas1994]) is an
unrooted tree `T` of maximum degree at most `3` whose leaves (`deg ≤ 1`) are in bijection with `V`.
Deleting an oriented edge `(u, v)` of `T` splits `T` into two subtrees
(`SimpleGraph.IsTree.treeSide`) and induces a vertex cut of `G`; the width of the decomposition is
the largest size of an induced edge cut `G.edgeCut S`, and `G.carvingWidth` is the minimum width
over finite index trees.

A *branch decomposition* of `G` ([Robertson and Seymour][RobertsonSeymour1991]) is an unrooted
subcubic tree `T` whose leaves are in bijection with the edge set `E`. Deleting an edge of `T`
splits `E` into `(A, Aᶜ)` and induces the *middle set* `G.middleSet A` of vertices incident to both
`A` and `Aᶜ`; the minimum width is `G.branchwidth`.

Recursive separator constructions build rooted binary partition trees (`BinTree α`). We prove the
exact equivalence between unrooted `SubcubicLeafTree α` decompositions and rooted `BinTree α`
partitions for any symmetric cut cost (`cost Sᶜ = cost S` with `cost ∅ = 0`), and deduce the
classical inequality `G.branchwidth ≤ G.carvingWidth` on every finite loopless cubic multigraph.

## Main definitions

* `Cslib.Circuits.Frontier.Carving.SubcubicLeafTree`: an unrooted subcubic tree whose degree-`≤ 1`
  nodes are in bijection with `α`.
* `Cslib.Circuits.Frontier.Multigraph.CarvingDecomposition`,
  `Cslib.Circuits.Frontier.Multigraph.ecarvingWidth`,
  `Cslib.Circuits.Frontier.Multigraph.carvingWidth`: carving decompositions and carving-width.
* `Cslib.Circuits.Frontier.Multigraph.middleSet`,
  `Cslib.Circuits.Frontier.Multigraph.BranchDecomposition`,
  `Cslib.Circuits.Frontier.Multigraph.ebranchwidth`,
  `Cslib.Circuits.Frontier.Multigraph.branchwidth`: middle sets, branch decompositions, and
  branchwidth.
* `Cslib.Circuits.Frontier.Carving.BinTree`: rooted binary partition trees over `α`.

## Main results

* `Cslib.Circuits.Frontier.Multigraph.carvingWidth_le_of_binTree`,
  `Cslib.Circuits.Frontier.Multigraph.exists_binTree_carvingWidth`: equivalence between carving
  decompositions and binary partition trees of `V`.
* `Cslib.Circuits.Frontier.Multigraph.branchwidth_le_of_binTree`: constructing a branch
  decomposition from a binary partition tree of `E`.
* `Cslib.Circuits.Frontier.Multigraph.branchwidth_le_carvingWidth`: on a finite loopless cubic
  multigraph, `G.branchwidth ≤ G.carvingWidth`.

## References

* [N. Robertson and P. D. Seymour, *Graph Minors. X. Obstructions to
  Tree-Decomposition*][RobertsonSeymour1991]
* [P. D. Seymour and R. Thomas, *Call routing and the ratcatcher*][SeymourThomas1994]
-/

public section

open Set

namespace Cslib.Circuits.Frontier

/-! ### Unrooted subcubic leaf-labeled trees -/

namespace Carving

/-- An unrooted subcubic tree on `ι` whose leaves (vertices of degree at most `1`) are in bijection
with `α`. When `|ι| = 1` the unique vertex has degree `0 ≤ 1`, accommodating singleton `α`. -/
structure SubcubicLeafTree (α : Type*) (ι : Type*) where
  /-- The underlying simple graph. -/
  tree : SimpleGraph ι
  /-- The graph is a tree. -/
  isTree : tree.IsTree
  /-- A degree bound expressed with `ncard` requires finite neighborhoods. -/
  finite_neighbors : ∀ t : ι, (tree.neighborSet t).Finite
  /-- Every node has degree at most `3`. -/
  degree_le_three : ∀ t : ι, (tree.neighborSet t).ncard ≤ 3
  /-- Bijection between `α` and the nodes of degree at most `1`. -/
  leaf : α ≃ {t : ι // (tree.neighborSet t).ncard ≤ 1}

namespace SubcubicLeafTree

variable {α ι κ : Type*} (D : SubcubicLeafTree α ι)

/-- The subset of `α` on the `u`-side of `(u, v)`. -/
def cutSet (u v : ι) : Set α :=
  {a : α | (D.leaf a).val ∈ D.isTree.treeSide u v}

/-- Reversing an edge of `D.tree` complements the induced subset of `α`. -/
theorem cutSet_compl_of_adj {u v : ι} (huv : D.tree.Adj u v) :
    D.cutSet v u = (D.cutSet u v)ᶜ := by
  ext a
  simp [cutSet, D.isTree.treeSide_compl_of_adj huv]

/-- A finite index tree implies `Finite α`. -/
theorem finite [Finite ι] (D : SubcubicLeafTree α ι) : Finite α :=
  Finite.of_equiv {t : ι // (D.tree.neighborSet t).ncard ≤ 1} D.leaf.symm

private theorem neighborSet_comap_symm (e : ι ≃ κ) (k : κ) :
    (D.tree.comap e.symm).neighborSet k = e '' D.tree.neighborSet (e.symm k) := by
  ext x
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj]
  exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

private theorem ncard_neighborSet_comap_symm (e : ι ≃ κ) (k : κ) :
    ((D.tree.comap e.symm).neighborSet k).ncard = (D.tree.neighborSet (e.symm k)).ncard := by
  rw [D.neighborSet_comap_symm, ncard_image_of_injective _ e.injective]

/-- Transport a `SubcubicLeafTree` along an equivalence of index types. -/
def reindex (e : ι ≃ κ) : SubcubicLeafTree α κ where
  tree := D.tree.comap e.symm
  isTree := (SimpleGraph.Iso.comap e.symm D.tree).symm.isTree_iff.1 D.isTree
  finite_neighbors k := by
    rw [D.neighborSet_comap_symm]
    exact (D.finite_neighbors _).image e
  degree_le_three k := (D.ncard_neighborSet_comap_symm e k).trans_le (D.degree_le_three _)
  leaf := D.leaf.trans
    { toFun := fun t => ⟨e t.val, by
        rw [D.ncard_neighborSet_comap_symm, e.symm_apply_apply]; exact t.property⟩
      invFun := fun k => ⟨e.symm k.val, by
        rw [← D.ncard_neighborSet_comap_symm]; exact k.property⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_apply t.val)
      right_inv := fun k => Subtype.ext (e.apply_symm_apply k.val) }

private theorem pathTo_reindex_length (e : ι ≃ κ) (w u : ι) :
    ((D.reindex e).isTree.pathTo (e w) (e u)).length = (D.isTree.pathTo w u).length := by
  let iso : D.tree ≃g (D.reindex e).tree := (SimpleGraph.Iso.comap e.symm D.tree).symm
  have hq : ((D.isTree.pathTo w u).map iso.toHom).IsPath :=
    (D.isTree.isPath_pathTo w u).map iso.injective
  have heq := (D.reindex e).isTree.eq_pathTo (iso.toHom w) hq
  exact (congrArg SimpleGraph.Walk.length heq.symm).trans (SimpleGraph.Walk.length_map _ _)

@[simp] theorem cutSet_reindex (e : ι ≃ κ) (u v : κ) :
    (D.reindex e).cutSet u v = D.cutSet (e.symm u) (e.symm v) := by
  ext a
  simp only [cutSet, SimpleGraph.IsTree.treeSide, mem_ofPred_eq]
  change ((D.reindex e).isTree.pathTo (e (D.leaf a).val) u).length <
    ((D.reindex e).isTree.pathTo (e (D.leaf a).val) v).length ↔ _
  conv_lhs => rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
  rw [D.pathTo_reindex_length, D.pathTo_reindex_length]

/-- Width of a `SubcubicLeafTree` with respect to any cut cost `cost : Set α → ℕ`. -/
noncomputable def costWidth [Fintype ι] (cost : Set α → ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun p : ι × ι => D.tree.Adj p.1 p.2).sup fun p => cost (D.cutSet p.1 p.2)

theorem costWidth_le_iff [Fintype ι] {cost : Set α → ℕ} {k : ℕ} :
    D.costWidth cost ≤ k ↔ ∀ u v, D.tree.Adj u v → cost (D.cutSet u v) ≤ k := by
  classical
  rw [costWidth, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

theorem cost_cutSet_le [Fintype ι] (cost : Set α → ℕ) {u v : ι} (huv : D.tree.Adj u v) :
    cost (D.cutSet u v) ≤ D.costWidth cost :=
  (D.costWidth_le_iff.mp le_rfl) u v huv

@[simp] theorem costWidth_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) (cost : Set α → ℕ) :
    (D.reindex e).costWidth cost = D.costWidth cost :=
  le_antisymm
    ((D.reindex e).costWidth_le_iff.mpr fun u v huv =>
      D.cutSet_reindex e u v ▸ D.cost_cutSet_le cost huv)
    (D.costWidth_le_iff.mpr fun u v huv => by
      simpa [D.cutSet_reindex] using (D.reindex e).cost_cutSet_le cost (u := e u) (v := e v)
        (show D.tree.Adj (e.symm (e u)) (e.symm (e v)) by simpa using huv))

end SubcubicLeafTree

/-! ### Binary partition trees and equivalence with `SubcubicLeafTree` -/

/-- A rooted binary tree with leaves labeled in `α`. -/
inductive BinTree (α : Type*) where
  | leaf (a : α) : BinTree α
  | node (left right : BinTree α) : BinTree α

namespace BinTree

variable {α : Type*}

/-- The ordered list of leaf labels of a `BinTree`. -/
def leaves : BinTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- The set of leaf labels of a `BinTree`. -/
def leafSet (t : BinTree α) : Set α :=
  {a | a ∈ t.leaves}

@[simp] theorem leafSet_leaf (a : α) : (BinTree.leaf a).leafSet = {a} := by
  ext x; simp [leafSet, leaves]

@[simp] theorem leafSet_node (l r : BinTree α) :
    (BinTree.node l r).leafSet = l.leafSet ∪ r.leafSet := by
  ext x; simp [leafSet, leaves]

/-- `t` partitions `X` cleanly: each element of `X` appears at a unique leaf of `t`. -/
@[expose] def IsPartition (t : BinTree α) (X : Set α) : Prop :=
  t.leaves.Nodup ∧ t.leafSet = X

theorem isPartition_leaf (a : α) : (BinTree.leaf a).IsPartition {a} :=
  ⟨List.nodup_singleton a, leafSet_leaf a⟩

theorem isPartition_node {l r : BinTree α} {X Y : Set α} (hl : l.IsPartition X)
    (hr : r.IsPartition Y) (hd : Disjoint X Y) : (BinTree.node l r).IsPartition (X ∪ Y) :=
  ⟨List.nodup_append.mpr ⟨hl.1, hr.1, fun _ hx _ hy h =>
      Set.disjoint_left.mp hd (by rwa [← hl.2]) (by rwa [← hr.2, h])⟩,
    by rw [leafSet_node, hl.2, hr.2]⟩

/-- Sets of leaf labels realized by subtrees of `t`. -/
inductive IsSubtreeSet : BinTree α → Set α → Prop where
  | here (t : BinTree α) : IsSubtreeSet t t.leafSet
  | left {l r : BinTree α} {S : Set α} : IsSubtreeSet l S → IsSubtreeSet (.node l r) S
  | right {l r : BinTree α} {S : Set α} : IsSubtreeSet r S → IsSubtreeSet (.node l r) S

theorem IsSubtreeSet.subset_leafSet {t : BinTree α} {S : Set α} (h : t.IsSubtreeSet S) :
    S ⊆ t.leafSet := by
  induction h with
  | here _ => exact Subset.rfl
  | left _ ih => exact ih.trans (leafSet_node _ _ ▸ subset_union_left)
  | right _ ih => exact ih.trans (leafSet_node _ _ ▸ subset_union_right)

theorem IsSubtreeSet.singleton_of_mem {t : BinTree α} {a : α} (ha : a ∈ t.leaves) :
    t.IsSubtreeSet {a} := by
  induction t with
  | leaf b =>
    cases List.mem_singleton.mp ha
    simpa using IsSubtreeSet.here (.leaf a)
  | node l r ihl ihr =>
    exact (List.mem_append.mp ha).elim (fun h => .left (ihl h)) (fun h => .right (ihr h))

/-- Combine two optional binary trees, skipping `none` branches. -/
def joinOpt : Option (BinTree α) → Option (BinTree α) → Option (BinTree α)
  | none, o₂ => o₂
  | some t₁, none => some t₁
  | some t₁, some t₂ => some (.node t₁ t₂)

theorem joinOpt_spec {o₁ o₂ : Option (BinTree α)} {X₁ X₂ : Set α} (hd : Disjoint X₁ X₂)
    (h₁ : match o₁ with | none => X₁ = ∅ | some t₁ => t₁.IsPartition X₁)
    (h₂ : match o₂ with | none => X₂ = ∅ | some t₂ => t₂.IsPartition X₂) :
    match joinOpt o₁ o₂ with
    | none => X₁ ∪ X₂ = ∅
    | some t => t.IsPartition (X₁ ∪ X₂) ∧ ∀ S, t.IsSubtreeSet S →
        S = X₁ ∪ X₂ ∨ (∃ t₁, o₁ = some t₁ ∧ t₁.IsSubtreeSet S) ∨
          (∃ t₂, o₂ = some t₂ ∧ t₂.IsSubtreeSet S) := by
  cases o₁ with
  | none => cases o₂ <;> simp_all [joinOpt]
  | some t₁ =>
    cases o₂ with
    | none => simp_all [joinOpt]
    | some t₂ =>
      refine ⟨isPartition_node h₁ h₂ hd, fun S hS => ?_⟩
      cases hS with
      | here _ => exact .inl (by rw [leafSet_node, h₁.2, h₂.2])
      | left hs => exact .inr (.inl ⟨t₁, rfl, hs⟩)
      | right hs => exact .inr (.inr ⟨t₂, rfl, hs⟩)

/-- Build a caterpillar `BinTree` from a nonempty duplicate-free list. -/
def ofNonemptyList : (l : List α) → l ≠ [] → BinTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ => .node (.leaf a) (ofNonemptyList (b :: rest) (List.cons_ne_nil b rest))

theorem isPartition_ofNonemptyList (l : List α) (hne : l ≠ []) (hnodup : l.Nodup) :
    (ofNonemptyList l hne).IsPartition {x | x ∈ l} := by
  match l with
  | [a] => simpa [ofNonemptyList] using isPartition_leaf a
  | a :: b :: rest =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hnodup
    have hset : ({a} : Set α) ∪ {x | x ∈ b :: rest} = {x | x ∈ a :: b :: rest} :=
      Set.ext fun _ => by simp
    exact hset ▸ isPartition_node (isPartition_leaf a)
      (isPartition_ofNonemptyList (b :: rest) (List.cons_ne_nil b rest) hnd)
      (Set.disjoint_singleton_left.mpr ha)

/-- Build an optional caterpillar `BinTree` on any finite set `X : Set α`. -/
noncomputable def ofSet (X : Set α) (hX : X.Finite := by toFinite_tac) : Option (BinTree α) :=
  let l := hX.toFinset.toList
  if h : l = [] then none else some (ofNonemptyList l h)

theorem ofSet_spec (X : Set α) (hX : X.Finite := by toFinite_tac) :
    match ofSet X hX with
    | none => X = ∅
    | some t => t.IsPartition X := by
  dsimp only [ofSet]
  split_ifs with h
  · exact eq_empty_of_forall_notMem fun x hx => by
      simpa [h] using Finset.mem_toList.mpr (hX.mem_toFinset.mpr hx)
  · dsimp only
    have hset : {x | x ∈ hX.toFinset.toList} = X := Set.ext fun _ => by simp
    have hp := isPartition_ofNonemptyList hX.toFinset.toList h (Finset.nodup_toList _)
    rwa [hset] at hp

/-! #### From `BinTree` to `SubcubicLeafTree` -/

/-- Vertices of the rooted subtree corresponding to `s : BinTree α`. -/
@[reducible] private def Node : BinTree α → Type
  | .leaf _ => Unit
  | .node l r => Unit ⊕ l.Node ⊕ r.Node

private instance instFintypeNode : (s : BinTree α) → Fintype s.Node
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r =>
    letI := instFintypeNode l
    letI := instFintypeNode r
    inferInstanceAs (Fintype (Unit ⊕ l.Node ⊕ r.Node))

private instance instDecidableEqNode : (s : BinTree α) → DecidableEq s.Node
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
    letI := instDecidableEqNode l
    letI := instDecidableEqNode r
    inferInstanceAs (DecidableEq (Unit ⊕ l.Node ⊕ r.Node))

private def nodeRoot : (s : BinTree α) → s.Node
  | .leaf _ => ()
  | .node _ _ => Sum.inl ()

@[simp] private def nodeDepth : (s : BinTree α) → s.Node → ℕ
  | .leaf _, () => 0
  | .node _ _, Sum.inl () => 0
  | .node l _, Sum.inr (Sum.inl x) => l.nodeDepth x + 1
  | .node _ r, Sum.inr (Sum.inr y) => r.nodeDepth y + 1

@[simp] private theorem nodeDepth_nodeRoot (s : BinTree α) : s.nodeDepth s.nodeRoot = 0 := by
  cases s <;> rfl

@[simp] private noncomputable def nodeParent : (s : BinTree α) → s.Node → s.Node
  | .leaf _, () => ()
  | .node _ _, Sum.inl () => Sum.inl ()
  | .node l _, Sum.inr (Sum.inl x) =>
    open Classical in
    if x = l.nodeRoot then Sum.inl () else Sum.inr (Sum.inl (l.nodeParent x))
  | .node _ r, Sum.inr (Sum.inr y) =>
    open Classical in
    if y = r.nodeRoot then Sum.inl () else Sum.inr (Sum.inr (r.nodeParent y))

@[simp] private theorem nodeParent_nodeRoot (s : BinTree α) :
    s.nodeParent s.nodeRoot = s.nodeRoot := by
  cases s <;> rfl

private theorem nodeDepth_nodeParent_lt (s : BinTree α) {x : s.Node} (hx : x ≠ s.nodeRoot) :
    s.nodeDepth (s.nodeParent x) < s.nodeDepth x := by
  fun_induction s.nodeParent x with
  | case1 | case2 => exact absurd rfl hx -- the root
  | case3 | case5 => simp -- child is the root of its subtree
  | case4 l r x hxr ih => simp [ih hxr] -- left subtree, x ≠ its root
  | case6 l r y hyr ih => simp [ih hyr] -- right subtree, y ≠ its root

@[reducible] private def LeafIdx : BinTree α → Type
  | .leaf _ => Unit
  | .node l r => l.LeafIdx ⊕ r.LeafIdx

@[simp] private def leafLabel : (s : BinTree α) → s.LeafIdx → α
  | .leaf a, () => a
  | .node l _, Sum.inl i => l.leafLabel i
  | .node _ r, Sum.inr j => r.leafLabel j

@[simp] private def leafToNode : (s : BinTree α) → s.LeafIdx → s.Node
  | .leaf _, () => ()
  | .node l _, Sum.inl i => Sum.inr (Sum.inl (l.leafToNode i))
  | .node _ r, Sum.inr j => Sum.inr (Sum.inr (r.leafToNode j))

private theorem leafToNode_injective (s : BinTree α) : Function.Injective s.leafToNode := by
  induction s with
  | leaf _ => rintro ⟨⟩ ⟨⟩ _; rfl
  | node l r ihl ihr =>
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (ihl (Sum.inl.inj (Sum.inr.inj h)))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (ihr (Sum.inr.inj (Sum.inr.inj h)))

private theorem range_leafLabel (s : BinTree α) : range s.leafLabel = s.leafSet := by
  induction s with
  | leaf a =>
    ext x
    simp [eq_comm]
  | node l r ihl ihr =>
    ext x
    simp [← ihl, ← ihr, Sum.exists]

private theorem leafLabel_injective (s : BinTree α) (hnd : s.leaves.Nodup) :
    Function.Injective s.leafLabel := by
  induction s with
  | leaf _ => rintro ⟨⟩ ⟨⟩ _; rfl
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hdisj⟩ := List.nodup_append.mp hnd
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (ihl hl h)
    · exact absurd h (hdisj _ (show l.leafLabel i₁ ∈ l.leafSet from
        l.range_leafLabel ▸ mem_range_self i₁) _ (show r.leafLabel j₂ ∈ r.leafSet from
        r.range_leafLabel ▸ mem_range_self j₂))
    · exact absurd h.symm (hdisj _ (show l.leafLabel i₂ ∈ l.leafSet from
        l.range_leafLabel ▸ mem_range_self i₂) _ (show r.leafLabel j₁ ∈ r.leafSet from
        r.range_leafLabel ▸ mem_range_self j₁))
    · exact congrArg Sum.inr (ihr hr h)

@[simp] private def subtreeLeafSet : (s : BinTree α) → s.Node → Set α
  | .leaf a, () => {a}
  | .node l r, Sum.inl () => l.leafSet ∪ r.leafSet
  | .node l _, Sum.inr (Sum.inl x) => l.subtreeLeafSet x
  | .node _ r, Sum.inr (Sum.inr y) => r.subtreeLeafSet y

private theorem isSubtreeSet_subtreeLeafSet (s : BinTree α) (x : s.Node) :
    s.IsSubtreeSet (s.subtreeLeafSet x) := by
  induction s with
  | leaf a => simpa using IsSubtreeSet.here (.leaf a)
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · simpa using IsSubtreeSet.here (.node l r)
    · exact .left (ihl x)
    · exact .right (ihr y)

@[simp] private def isLeafNode : (s : BinTree α) → s.Node → Bool
  | .leaf _, () => true
  | .node _ _, Sum.inl () => false
  | .node l _, Sum.inr (Sum.inl x) => l.isLeafNode x
  | .node _ r, Sum.inr (Sum.inr y) => r.isLeafNode y

private theorem isLeafNode_iff_mem_range (s : BinTree α) (x : s.Node) :
    s.isLeafNode x = true ↔ x ∈ range s.leafToNode := by
  induction s with
  | leaf _ => simp
  | node l r ihl ihr => rcases x with ⟨⟩ | x | y <;> simp [ihl, ihr, Sum.exists]

@[simp] private noncomputable def nodeChildren : (s : BinTree α) → s.Node → Finset s.Node
  | .leaf _, () => ∅
  | .node l r, Sum.inl () =>
    open Classical in
    {Sum.inr (Sum.inl l.nodeRoot), Sum.inr (Sum.inr r.nodeRoot)}
  | .node l _, Sum.inr (Sum.inl x) =>
    (l.nodeChildren x).map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
  | .node _ r, Sum.inr (Sum.inr y) =>
    (r.nodeChildren y).map ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩

private theorem mem_nodeChildren_iff (s : BinTree α) {x c : s.Node} :
    c ∈ s.nodeChildren x ↔ c ≠ s.nodeRoot ∧ s.nodeParent c = x := by
  classical
  induction s with
  | leaf _ => rcases x with ⟨⟩; rcases c with ⟨⟩; dsimp only [nodeRoot]; simp
  | node l r ihl ihr =>
    have hr : (BinTree.node l r).nodeRoot = Sum.inl () := rfl
    rcases x with ⟨⟩ | x | y <;> rcases c with ⟨⟩ | cx | cy <;>
      simp only [nodeChildren, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
        Function.Embedding.coeFn_mk, Function.comp_apply, ne_eq, hr, nodeParent, ihl, ihr] <;>
      (try split_ifs) <;> simp_all

private theorem nodeParent_notMem_nodeChildren (s : BinTree α) (x : s.Node) :
    s.nodeParent x ∉ s.nodeChildren x := fun h => by
  obtain ⟨hpr, hpp⟩ := s.mem_nodeChildren_iff.1 h
  have h1 := s.nodeDepth_nodeParent_lt hpr
  rw [hpp] at h1
  exact (s.nodeDepth_nodeParent_lt fun hx => hpr (by rw [hx, nodeParent_nodeRoot])).asymm h1

private theorem card_nodeChildren (s : BinTree α) (x : s.Node) :
    (s.nodeChildren x).card = if s.isLeafNode x then 0 else 2 := by
  classical
  induction s with
  | leaf _ => rcases x with ⟨⟩; rfl
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · simp only [nodeChildren, isLeafNode, Bool.false_eq_true, ↓reduceIte]
      exact Finset.card_pair (by simp)
    · rw [nodeChildren, Finset.card_map, ihl x]; rfl
    · rw [nodeChildren, Finset.card_map, ihr y]; rfl

private theorem subtreeLeafSet_eq_children (s : BinTree α) (x : s.Node) :
    s.subtreeLeafSet x =
      (s.leafLabel '' {i : s.LeafIdx | s.leafToNode i = x}) ∪
        ⋃ c ∈ s.nodeChildren x, s.subtreeLeafSet c := by
  classical
  have hroot (t : BinTree α) : t.subtreeLeafSet t.nodeRoot = t.leafSet := by
    cases t <;> simp [nodeRoot]
  induction s with
  | leaf a =>
    ext b
    simp [eq_comm]
  | node l r ihl ihr =>
    rcases x with ⟨⟩ | x | y
    · ext b
      simp [Sum.exists, hroot]
    · ext b
      simp [ihl x, Sum.exists]
    · ext b
      simp [ihr y, Sum.exists]

/-- **Every `BinTree α` partitioning `Set.univ` realizes an unrooted `SubcubicLeafTree α`.** -/
theorem exists_subcubicLeafTree_of_binTree (t : BinTree α) (hp : t.IsPartition Set.univ) :
    ∃ (ι : Type) (_ : Fintype ι) (D : SubcubicLeafTree α ι),
      ∀ u v, D.tree.Adj u v →
        t.IsSubtreeSet (D.cutSet u v) ∨ t.IsSubtreeSet (D.cutSet u v)ᶜ := by
  classical
  -- The tree on `t.Node` joining every node to its parent; the root has degree `≤ 2`.
  let T := SimpleGraph.parentGraph t.nodeParent
  have hadj {x y : t.Node} : T.Adj x y ↔
      (x ≠ t.nodeRoot ∧ t.nodeParent x = y) ∨ (y ≠ t.nodeRoot ∧ t.nodeParent y = x) :=
    SimpleGraph.parentGraph_adj_of_rank t.nodeParent_nodeRoot fun _ => t.nodeDepth_nodeParent_lt
  have hT : T.IsTree :=
    SimpleGraph.parentGraph_isTree_of_rank t.nodeParent_nodeRoot fun _ => t.nodeDepth_nodeParent_lt
  -- The neighbours of `z` are its parent (unless `z` is the root) and its children.
  have hdeg (z : t.Node) : (T.neighborSet z).ncard =
      (if z = t.nodeRoot then 0 else 1) + if t.isLeafNode z then 0 else 2 := by
    have hnbr : T.neighborFinset z =
        ({t.nodeParent z} : Finset t.Node).filter (fun _ => z ≠ t.nodeRoot) ∪
          t.nodeChildren z := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, hadj, t.mem_nodeChildren_iff, Finset.mem_union,
        Finset.mem_filter, Finset.mem_singleton]
      tauto
    rw [← SimpleGraph.coe_neighborFinset, ncard_coe_finset, hnbr,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_singleton_left.2 (t.nodeParent_notMem_nodeChildren z))),
      t.card_nodeChildren, Finset.filter_singleton]
    split_ifs <;> simp_all
  have hdeg_le_one (z : t.Node) : (T.neighborSet z).ncard ≤ 1 ↔ t.isLeafNode z = true := by
    rw [hdeg z]
    split_ifs <;> simp_all
  have hidx : Function.Bijective fun i : t.LeafIdx =>
      (⟨t.leafToNode i, (hdeg_le_one _).2 ((t.isLeafNode_iff_mem_range _).2 ⟨i, rfl⟩)⟩ :
        {z // (T.neighborSet z).ncard ≤ 1}) :=
    ⟨fun _ _ h => t.leafToNode_injective (congrArg Subtype.val h), fun ⟨z, hz⟩ =>
      let ⟨i, hi⟩ := (t.isLeafNode_iff_mem_range z).1 ((hdeg_le_one z).1 hz)
      ⟨i, Subtype.ext hi⟩⟩
  have hlbl : Function.Bijective t.leafLabel :=
    ⟨t.leafLabel_injective hp.1, range_eq_univ.mp (t.range_leafLabel.trans hp.2)⟩
  let D : SubcubicLeafTree α t.Node :=
    { tree := T, isTree := hT, finite_neighbors := fun _ => Set.toFinite _
      degree_le_three := fun z => by
        rw [hdeg z]
        split_ifs <;> omega
      leaf := (Equiv.ofBijective _ hlbl).symm.trans (Equiv.ofBijective _ hidx) }
  have hcut (u v : t.Node) : D.cutSet u v = t.leafLabel '' (t.leafToNode ⁻¹' hT.treeSide u v) := by
    ext a
    obtain ⟨i, rfl⟩ := hlbl.2 a
    change t.leafToNode ((Equiv.ofBijective _ hlbl).symm (t.leafLabel i)) ∈ hT.treeSide u v ↔ _
    rw [Equiv.ofBijective_symm_apply_apply, hlbl.1.mem_set_image, mem_preimage]
  have hcut_parent (z : t.Node) (hz : z ≠ t.nodeRoot) :
      D.cutSet z (t.nodeParent z) = t.subtreeLeafSet z := by
    induction z using
      (measure fun z => Finset.univ.sup t.nodeDepth - t.nodeDepth z).wf.induction with
    | h z ih =>
      have hch : {c | T.Adj z c ∧ c ≠ t.nodeParent z} = t.nodeChildren z := by
        ext c
        simp only [mem_ofPred_eq, hadj, Finset.mem_coe, t.mem_nodeChildren_iff]
        exact ⟨fun ⟨h, hne⟩ => h.resolve_left fun ⟨_, hp⟩ => hne hp.symm, fun h =>
          ⟨.inr h, fun hc => t.nodeParent_notMem_nodeChildren z (hc ▸ t.mem_nodeChildren_iff.2 h)⟩⟩
      rw [hcut, hT.treeSide_eq_insert_biUnion (hadj.2 (.inl ⟨hz, rfl⟩)), hch,
        t.subtreeLeafSet_eq_children, insert_eq, preimage_union, image_union, preimage_iUnion₂,
        image_iUnion₂]
      refine congrArg _ (iUnion₂_congr fun c hc => ?_)
      obtain ⟨hcr, rfl⟩ := t.mem_nodeChildren_iff.1 hc
      rw [← hcut, ih c (Nat.sub_lt_sub_left (Finset.le_sup (f := t.nodeDepth) (Finset.mem_univ c)
        |> Nat.lt_of_lt_of_le (t.nodeDepth_nodeParent_lt hcr)) (t.nodeDepth_nodeParent_lt hcr)) hcr]
  refine ⟨t.Node, inferInstance, D, fun u v huv => ?_⟩
  rcases hadj.1 huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact .inl (hcut_parent u hu ▸ t.isSubtreeSet_subtreeLeafSet u)
  · exact .inr (D.cutSet_compl_of_adj huv ▸ hcut_parent v hv ▸ t.isSubtreeSet_subtreeLeafSet v)

/-! #### From `SubcubicLeafTree` to `BinTree` -/

/-- **Every finite `SubcubicLeafTree α` with `Nonempty α` yields a `BinTree α` partitioning
`Set.univ` whose subtree sets are either `Set.univ` or edge cuts of `D`.** -/
theorem exists_binTree_of_subcubicLeafTree {ι : Type*} [Finite ι] [Nonempty α]
    (D : SubcubicLeafTree α ι) :
    ∃ t : BinTree α, t.IsPartition Set.univ ∧
      ∀ S, t.IsSubtreeSet S → S = Set.univ ∨ ∃ u v, D.tree.Adj u v ∧ D.cutSet u v = S := by
  classical
  -- `Good X`: some `BinTree` partitions `X`, and its subtree sets other than `X` are edge cuts.
  let Good (X : Set α) : Prop := ∃ t : BinTree α, t.IsPartition X ∧
    ∀ S, t.IsSubtreeSet S → S = X ∨ ∃ u v, D.tree.Adj u v ∧ D.cutSet u v = S
  have hleaf (a : α) : Good {a} :=
    ⟨.leaf a, isPartition_leaf a, fun S hS => by cases hS; exact .inl (leafSet_leaf a)⟩
  -- Two disjoint edge cuts with `Good` trees combine under a new root.
  have hjoin {u₁ v₁ u₂ v₂ : ι} (h₁ : D.tree.Adj u₁ v₁) (h₂ : D.tree.Adj u₂ v₂)
      (hd : Disjoint (D.cutSet u₁ v₁) (D.cutSet u₂ v₂)) (g₁ : Good (D.cutSet u₁ v₁))
      (g₂ : Good (D.cutSet u₂ v₂)) : Good (D.cutSet u₁ v₁ ∪ D.cutSet u₂ v₂) := by
    obtain ⟨l, hl, hlS⟩ := g₁
    obtain ⟨r, hr, hrS⟩ := g₂
    refine ⟨.node l r, isPartition_node hl hr hd, fun S hS => ?_⟩
    cases hS with
    | here _ => exact .inl (by rw [leafSet_node, hl.2, hr.2])
    | left hs => exact .inr ((hlS S hs).elim (fun h => ⟨u₁, v₁, h₁, h.symm⟩) id)
    | right hs => exact .inr ((hrS S hs).elim (fun h => ⟨u₂, v₂, h₂, h.symm⟩) id)
  -- Every edge cut is `Good`, by induction on the size of its tree side.
  have hcut (q : ι × ι) (hq : D.tree.Adj q.1 q.2) : Good (D.cutSet q.1 q.2) := by
    induction q using (measure fun q : ι × ι => (D.isTree.treeSide q.1 q.2).ncard).wf.induction
      with | h q ih =>
    obtain ⟨t, p⟩ := q
    -- The children of `t` away from `p`; each has a strictly smaller side.
    let ch : Set ι := {c | D.tree.Adj t c ∧ c ≠ p}
    have hdeg : ch.ncard + 1 = (D.tree.neighborSet t).ncard :=
      ncard_sdiff_singleton_add_one (s := D.tree.neighborSet t) hq
    have hch {c : ι} (hc : c ∈ ch) : Good (D.cutSet c t) :=
      ih (c, t) (ncard_lt_ncard (D.isTree.treeSide_ssubset_of_adj hq hc.1 hc.2)) hc.1.symm
    have hcut_eq : D.cutSet t p = {a | (D.leaf a).val = t} ∪ ⋃ c ∈ ch, D.cutSet c t := by
      ext a
      simp only [SubcubicLeafTree.cutSet, mem_ofPred_eq, D.isTree.treeSide_eq_insert_biUnion hq,
        mem_insert_iff, mem_iUnion, mem_union, ch]
    have hinner (hpos : 1 ≤ ch.ncard) : {a : α | (D.leaf a).val = t} = ∅ :=
      eq_empty_of_forall_notMem fun a hat => by
        have := hat ▸ (D.leaf a).property
        omega
    have : ch.ncard ≤ 2 := by
      have := D.degree_le_three t
      omega
    interval_cases hn : ch.ncard
    · convert hleaf (D.leaf.symm ⟨t, by omega⟩)
      rw [hcut_eq, (ncard_eq_zero).1 hn]
      ext b
      simp [Equiv.eq_symm_apply, Subtype.ext_iff]
    · obtain ⟨c, hc⟩ := ncard_eq_one.1 hn
      rw [hcut_eq, hinner (by omega), hc]
      simpa using hch (hc ▸ rfl)
    · obtain ⟨c₁, c₂, hne, hc⟩ := ncard_eq_two.1 hn
      have h₁ : c₁ ∈ ch := hc ▸ Or.inl rfl
      have h₂ : c₂ ∈ ch := hc ▸ Or.inr rfl
      rw [hcut_eq, hinner (by omega), hc, empty_union, biUnion_pair]
      exact hjoin h₁.1.symm h₂.1.symm
        ((D.isTree.disjoint_treeSide_of_adj h₁.1 h₂.1 hne).preimage _) (hch h₁) (hch h₂)
  by_cases he : ∃ u v, D.tree.Adj u v
  · obtain ⟨u, v, huv⟩ := he
    simpa [D.cutSet_compl_of_adj huv] using
      hjoin huv huv.symm (D.cutSet_compl_of_adj huv ▸ disjoint_compl_right)
        (hcut (u, v) huv) (hcut (v, u) huv.symm)
  · have : Subsingleton α := ⟨fun a b => D.leaf.injective <| Subtype.ext <| by_contra fun hne =>
      he ⟨_, _, SimpleGraph.Walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne
        (p := D.isTree.pathTo (D.leaf b).val (D.leaf a).val) hne)⟩⟩
    obtain ⟨a⟩ := ‹Nonempty α›
    exact subsingleton_of_subsingleton.eq_singleton_of_mem (mem_univ a) ▸ hleaf a

/-- Convert a `BinTree` cut bound into a `SubcubicLeafTree` with bounded symmetric `costWidth`. -/
private theorem exists_costWidth_le {t : BinTree α} (hp : t.IsPartition Set.univ)
    {cost : Set α → ℕ} (hcompl : ∀ S, cost Sᶜ = cost S) {k : ℕ}
    (hk : ∀ S, t.IsSubtreeSet S → cost S ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (D : SubcubicLeafTree α ι), D.costWidth cost ≤ k := by
  obtain ⟨ι, hfin, D, hD⟩ := t.exists_subcubicLeafTree_of_binTree hp
  exact ⟨ι, hfin, D, D.costWidth_le_iff.mpr fun u v huv =>
    (hD u v huv).elim (hk _) fun hSc => hcompl _ ▸ hk _ hSc⟩

end BinTree

end Carving

/-! ### Carving decompositions and branch decompositions of multigraphs -/

namespace Multigraph

open Carving

variable {V E ι κ : Type*}

/-- Edge cuts are invariant under vertex complement. -/
@[simp] theorem edgeCut_compl (G : Multigraph V E) (S : Set V) : G.edgeCut Sᶜ = G.edgeCut S := by
  ext e
  simp only [mem_edgeCut, mem_compl_iff]
  tauto

/-- A *carving decomposition* of `G` indexed by `ι`: an unrooted subcubic tree whose leaves are in
bijection with `V`. -/
@[nolint unusedArguments]
structure CarvingDecomposition (_G : Multigraph V E) (ι : Type*) extends SubcubicLeafTree V ι

/-- Width of a carving decomposition on finitely many tree nodes. -/
noncomputable def CarvingDecomposition.width {G : Multigraph V E} [Fintype ι]
    (D : G.CarvingDecomposition ι) : ℕ :=
  D.toSubcubicLeafTree.costWidth fun S => (G.edgeCut S).ncard

/-- Reindex a carving decomposition along an equivalence of tree vertices. -/
def CarvingDecomposition.reindex {G : Multigraph V E} (D : G.CarvingDecomposition ι) (e : ι ≃ κ) :
    G.CarvingDecomposition κ :=
  ⟨D.toSubcubicLeafTree.reindex e⟩

@[simp] theorem CarvingDecomposition.width_reindex {G : Multigraph V E}
    [Fintype ι] [Fintype κ]
    (D : G.CarvingDecomposition ι) (e : ι ≃ κ) :
    (D.reindex e).width = D.width :=
  D.toSubcubicLeafTree.costWidth_reindex e _

/-- Extended carving-width of `G`: minimum width over `Fin n`-indexed carving decompositions, or
`⊤` when none exists (i.e. when `V` is empty or infinite). -/
noncomputable def ecarvingWidth (G : Multigraph V E) : ℕ∞ :=
  ⨅ D : (Σ n : ℕ, G.CarvingDecomposition (Fin n)), (D.2.width : ℕ∞)

/-- Carving-width of a finite graph. By convention the empty vertex set has width zero.
Use `ecarvingWidth` to distinguish absence of a finite decomposition from zero width. -/
noncomputable def carvingWidth (G : Multigraph V E) : ℕ :=
  G.ecarvingWidth.toNat

theorem ecarvingWidth_le_width (G : Multigraph V E) [Fintype ι]
    (D : G.CarvingDecomposition ι) : G.ecarvingWidth ≤ D.width := by
  refine (iInf_le _ ⟨_, D.reindex (Fintype.equivFin ι)⟩).trans_eq ?_
  simp

/-- Bound `G.carvingWidth` from a `BinTree V` partitioning `Set.univ`. -/
theorem carvingWidth_le_of_binTree (G : Multigraph V E) {t : BinTree V}
    (hp : t.IsPartition Set.univ) {k : ℕ} (hk : ∀ S, t.IsSubtreeSet S → (G.edgeCut S).ncard ≤ k) :
    G.carvingWidth ≤ k := by
  obtain ⟨ι, _, D, hw⟩ := t.exists_costWidth_le hp (fun S => by rw [G.edgeCut_compl]) hk
  exact ENat.toNat_le_of_le_natCast
    ((G.ecarvingWidth_le_width ⟨D⟩).trans (ENat.natCast_le_natCast.mpr hw))

theorem ecarvingWidth_ne_top (G : Multigraph V E) [Finite V] [Nonempty V] :
    G.ecarvingWidth ≠ ⊤ := by
  generalize h : BinTree.ofSet (Set.univ : Set V) Set.finite_univ = o
  have hspec := h ▸ BinTree.ofSet_spec (Set.univ : Set V) Set.finite_univ
  cases o with
  | none => exact absurd hspec Set.univ_nonempty.ne_empty
  | some t =>
    obtain ⟨ι, _, D, -⟩ := t.exists_subcubicLeafTree_of_binTree hspec
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.ecarvingWidth_le_width ⟨D⟩)

/-- Every nonempty finite multigraph admits a `BinTree V` partitioning `Set.univ` of maximum cut
at most `G.carvingWidth`. -/
theorem exists_binTree_carvingWidth (G : Multigraph V E) [Finite V] [Nonempty V] :
    ∃ t : BinTree V, t.IsPartition Set.univ ∧
      ∀ S, t.IsSubtreeSet S → (G.edgeCut S).ncard ≤ G.carvingWidth := by
  have : Nonempty (Σ n : ℕ, G.CarvingDecomposition (Fin n)) :=
    not_isEmpty_iff.mp fun _ => G.ecarvingWidth_ne_top (iInf_of_empty _)
  obtain ⟨⟨n, D⟩, hD⟩ := ciInf_mem fun D : (Σ n : ℕ, G.CarvingDecomposition (Fin n)) =>
    (D.2.width : ℕ∞)
  have hwidth : D.width = G.carvingWidth := by
    rw [carvingWidth, ecarvingWidth, ← hD, ENat.toNat_natCast]
  obtain ⟨t, hp, ht⟩ := BinTree.exists_binTree_of_subcubicLeafTree D.toSubcubicLeafTree
  refine ⟨t, hp, fun S hS => (ht S hS).elim (fun h => by simp [h]) fun ⟨u, v, huv, h⟩ => ?_⟩
  exact h ▸ hwidth ▸ D.toSubcubicLeafTree.cost_cutSet_le (fun X => (G.edgeCut X).ncard) huv

/-! #### Middle sets and branchwidth -/

/-- The *middle set* of an edge set `A ⊆ E`: the vertices incident to both `A` and `Aᶜ`. -/
def middleSet (G : Multigraph V E) (A : Set E) : Set V :=
  {v : V | (G.incidenceSet v ∩ A).Nonempty ∧ (G.incidenceSet v ∩ Aᶜ).Nonempty}

@[simp] theorem middleSet_empty (G : Multigraph V E) : G.middleSet ∅ = ∅ := by
  ext v; simp [middleSet]

@[simp] theorem middleSet_univ (G : Multigraph V E) : G.middleSet Set.univ = ∅ := by
  ext v; simp [middleSet]

@[simp] theorem middleSet_compl (G : Multigraph V E) (A : Set E) :
    G.middleSet Aᶜ = G.middleSet A := by
  ext v
  simp [middleSet, and_comm]

/-- A *branch decomposition* of `G` indexed by `ι`: an unrooted subcubic tree whose leaves are in
bijection with `E`. -/
@[nolint unusedArguments]
structure BranchDecomposition (_G : Multigraph V E) (ι : Type*) extends SubcubicLeafTree E ι

/-- Width of a branch decomposition on finitely many tree nodes. -/
noncomputable def BranchDecomposition.width {G : Multigraph V E} [Fintype ι]
    (D : G.BranchDecomposition ι) : ℕ :=
  D.toSubcubicLeafTree.costWidth fun A => (G.middleSet A).ncard

/-- Reindex a branch decomposition along an equivalence of tree vertices. -/
def BranchDecomposition.reindex {G : Multigraph V E} (D : G.BranchDecomposition ι) (e : ι ≃ κ) :
    G.BranchDecomposition κ :=
  ⟨D.toSubcubicLeafTree.reindex e⟩

@[simp] theorem BranchDecomposition.width_reindex {G : Multigraph V E} [Fintype ι]
    [Fintype κ] (D : G.BranchDecomposition ι) (e : ι ≃ κ) :
    (D.reindex e).width = D.width :=
  D.toSubcubicLeafTree.costWidth_reindex e _

/-- Extended branchwidth of `G`: minimum width over `Fin n`-indexed branch decompositions, or `⊤`
when `E` is empty or infinite. -/
noncomputable def ebranchwidth (G : Multigraph V E) : ℕ∞ :=
  ⨅ D : (Σ n : ℕ, G.BranchDecomposition (Fin n)), (D.2.width : ℕ∞)

/-- Branchwidth of a finite-edge graph. By convention the empty edge set has width zero.
Use `ebranchwidth` to distinguish absence of a finite decomposition from zero width. -/
noncomputable def branchwidth (G : Multigraph V E) : ℕ :=
  G.ebranchwidth.toNat

theorem ebranchwidth_le_width (G : Multigraph V E) [Fintype ι]
    (D : G.BranchDecomposition ι) : G.ebranchwidth ≤ D.width := by
  refine (iInf_le _ ⟨_, D.reindex (Fintype.equivFin ι)⟩).trans_eq ?_
  simp

/-- Bound `G.branchwidth` from a `BinTree E` partitioning `Set.univ`. -/
theorem branchwidth_le_of_binTree (G : Multigraph V E) {t : BinTree E}
    (hp : t.IsPartition Set.univ) {k : ℕ} (hk : ∀ A, t.IsSubtreeSet A → (G.middleSet A).ncard ≤ k) :
    G.branchwidth ≤ k := by
  obtain ⟨ι, _, D, hw⟩ := t.exists_costWidth_le hp (fun A => by rw [G.middleSet_compl]) hk
  exact ENat.toNat_le_of_le_natCast
    ((G.ebranchwidth_le_width ⟨D⟩).trans (ENat.natCast_le_natCast.mpr hw))

/-- Grouping edges by their source vertex: every vertex in the middle set of `{e | G.src e ∈ X}` is
the target of an edge in `G.edgeCut X`. -/
private theorem middleSet_src_preimage_subset (G : Multigraph V E) (X : Set V) :
    G.middleSet {e : E | G.src e ∈ X} ⊆ G.tgt '' G.edgeCut X := by
  rintro w ⟨⟨e₁, he₁w, he₁X⟩, ⟨e₂, he₂w, he₂X⟩⟩
  simp only [mem_ofPred_eq, mem_compl_iff] at he₁X he₂X
  by_cases hw : w ∈ X
  · have htgt : G.tgt e₂ = w := he₂w.resolve_left fun h => he₂X (h ▸ hw)
    exact ⟨e₂, mem_edgeCut.mpr fun h => he₂X (h.mpr (htgt.symm ▸ hw)), htgt⟩
  · have htgt : G.tgt e₁ = w := he₁w.resolve_left fun h => hw (h ▸ he₁X)
    exact ⟨e₁, mem_edgeCut.mpr fun h => hw (htgt ▸ h.mp he₁X), htgt⟩

/-- Expand a vertex `BinTree V` into an optional edge `BinTree E` by replacing each leaf `v` with a
caterpillar over `{e : E | G.src e = v}`. -/
private noncomputable def expandSrcEdges (G : Multigraph V E) [Finite E] :
    BinTree V → Option (BinTree E)
  | .leaf v => BinTree.ofSet {e : E | G.src e = v}
  | .node l r => BinTree.joinOpt (G.expandSrcEdges l) (G.expandSrcEdges r)

private theorem expandSrcEdges_spec (G : Multigraph V E) [Finite E] (t : BinTree V) {X : Set V}
    (hp : t.IsPartition X) :
    match G.expandSrcEdges t with
    | none => {e : E | G.src e ∈ X} = ∅
    | some te => te.IsPartition {e : E | G.src e ∈ X} ∧
        ∀ A, te.IsSubtreeSet A →
          (∃ Y, t.IsSubtreeSet Y ∧ A = {e : E | G.src e ∈ Y}) ∨
          ∃ v : V, A ⊆ {e : E | G.src e = v} := by
  induction t generalizing X with
  | leaf v =>
    have hX : X = {v} := by simpa using hp.2.symm
    subst hX
    dsimp only [expandSrcEdges]
    generalize h : BinTree.ofSet {e : E | G.src e = v} = o
    have hspec := h ▸ BinTree.ofSet_spec {e : E | G.src e = v}
    cases o with
    | none => simpa using hspec
    | some te =>
      exact ⟨by simpa using hspec, fun A hA => .inr ⟨v, hA.subset_leafSet.trans hspec.2.le⟩⟩
  | node l r ihl ihr =>
    obtain ⟨hnl, hnr, hdisj⟩ := List.nodup_append.mp hp.1
    have hdisjE : Disjoint {e : E | G.src e ∈ l.leafSet} {e : E | G.src e ∈ r.leafSet} :=
      Set.disjoint_left.mpr fun e hx hy => hdisj _ hx _ hy rfl
    have hX : X = l.leafSet ∪ r.leafSet := hp.2.symm.trans (BinTree.leafSet_node l r)
    subst hX
    have ihl' := ihl ⟨hnl, rfl⟩
    have ihr' := ihr ⟨hnr, rfl⟩
    have hjoin := BinTree.joinOpt_spec hdisjE
      (o₁ := G.expandSrcEdges l) (o₂ := G.expandSrcEdges r)
      (by cases h1 : G.expandSrcEdges l <;> simp_all)
      (by cases h2 : G.expandSrcEdges r <;> simp_all)
    have hunion : {e : E | G.src e ∈ l.leafSet} ∪ {e : E | G.src e ∈ r.leafSet} =
        {e : E | G.src e ∈ l.leafSet ∪ r.leafSet} := Set.ext fun _ => by simp
    dsimp only [expandSrcEdges]
    generalize hj : BinTree.joinOpt (G.expandSrcEdges l) (G.expandSrcEdges r) = o
    rw [hj, hunion] at hjoin
    cases o with
    | none => exact hjoin
    | some te =>
      refine ⟨hjoin.1, fun A hA => ?_⟩
      rcases hjoin.2 A hA with rfl | ⟨t₁, ht₁, hs₁⟩ | ⟨t₂, ht₂, hs₂⟩
      · exact .inl ⟨_, by simpa using BinTree.IsSubtreeSet.here (.node l r), rfl⟩
      · rw [ht₁] at ihl'
        exact (ihl'.2 A hs₁).imp (fun ⟨Y, hY, h⟩ => ⟨Y, .left hY, h⟩) id
      · rw [ht₂] at ihr'
        exact (ihr'.2 A hs₂).imp (fun ⟨Y, hY, h⟩ => ⟨Y, .right hY, h⟩) id

/-- **Branchwidth is at most carving-width on finite loopless cubic multigraphs.** -/
theorem branchwidth_le_carvingWidth (G : Multigraph V E) [Finite V] [Finite E] (hloop : G.Loopless)
    (h3 : ∀ v : V, (G.incidenceSet v).ncard = 3) :
    G.branchwidth ≤ G.carvingWidth := by
  classical
  by_cases hV : Nonempty V
  · have := hV
    obtain ⟨v₀⟩ := hV
    obtain ⟨t, hp, hcw⟩ := G.exists_binTree_carvingWidth
    have hsing (v : V) : t.IsSubtreeSet {v} :=
      BinTree.IsSubtreeSet.singleton_of_mem (show v ∈ t.leafSet from hp.2 ▸ trivial)
    have hmid (Y : Set V) (hY : t.IsSubtreeSet Y) :
        (G.middleSet {e : E | G.src e ∈ Y}).ncard ≤ G.carvingWidth :=
      ((ncard_le_ncard (G.middleSet_src_preimage_subset Y)).trans
        (ncard_image_le (toFinite _))).trans (hcw Y hY)
    have hcw_ge_three : 3 ≤ G.carvingWidth := by
      have hsub := hcw {v₀} (hsing v₀)
      rwa [G.edgeCut_singleton hloop v₀, h3 v₀] at hsub
    obtain ⟨e₀, _⟩ : (G.incidenceSet v₀).Nonempty :=
      (ncard_pos (toFinite _)).mp (by rw [h3 v₀]; omega)
    generalize hexp : G.expandSrcEdges t = o
    have hspec := hexp ▸ G.expandSrcEdges_spec t hp
    cases o with
    | none => exact (eq_empty_iff_forall_notMem.mp hspec e₀ trivial).elim
    | some te =>
      have huniv : {e : E | G.src e ∈ (Set.univ : Set V)} = Set.univ := Set.ext fun _ => by simp
      rw [huniv] at hspec
      refine G.branchwidth_le_of_binTree hspec.1 fun A hA => ?_
      rcases hspec.2 A hA with ⟨Y, hY, rfl⟩ | ⟨v, hv⟩
      · exact hmid Y hY
      · by_cases hfull : A = {e : E | G.src e = v}
        · exact hfull ▸ hmid {v} (hsing v)
        · have hcard_lt : A.ncard < 3 :=
            (ncard_lt_ncard (ssubset_of_subset_of_ne hv hfull)).trans_le
              ((ncard_le_ncard fun _ he => Or.inl he).trans_eq (h3 v))
          have hmid_sub : G.middleSet A ⊆ insert v (G.tgt '' A) := by
            rintro w ⟨⟨e, rfl | rfl, heA⟩, -⟩
            · exact .inl (hv heA)
            · exact .inr ⟨e, heA, rfl⟩
          have h1 := ncard_insert_le v (G.tgt '' A)
          have h2 := ncard_image_le (f := G.tgt) (toFinite A)
          exact ((ncard_le_ncard hmid_sub).trans (by omega)).trans hcw_ge_three
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty E := ⟨fun e => isEmptyElim (G.src e)⟩
    have : IsEmpty (Σ n : ℕ, G.BranchDecomposition (Fin n)) := ⟨fun ⟨n, D⟩ => by
      obtain ⟨w₀⟩ := D.isTree.connected.nonempty
      have := w₀.isLt
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges D.tree
      have hcard := D.isTree.card_edgeFinset
      have hge : ∑ _ : Fin n, 2 ≤ ∑ v : Fin n, (D.tree.neighborFinset v).card :=
        Finset.sum_le_sum fun v _ => by_contra fun h => isEmptyElim (D.leaf.symm ⟨v, by
          rw [← SimpleGraph.coe_neighborFinset, ncard_coe_finset]
          omega⟩)
      simp only [SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hge hcard
      omega⟩
    simp [branchwidth, ebranchwidth]

end Multigraph

end Cslib.Circuits.Frontier
