import CslibFrontier.Crypto.Protocols.Messaging.MLS
import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM
import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Dragonfly
import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol
import SpecEquiv.Basic
import Standards.Rfc9420
import Standards.Rfc7664

/-!
# Specification Equivalence: RFC 9420 (MLS / TreeKEM) and RFC 7664 (Dragonfly / WPA3 SAE)

Formal comparison between:
1. `CslibFrontier/Crypto/Protocols/Messaging/{TreeKEM,MLS}.lean` and `Standards.Rfc9420` (RFC 9420,
   The Messaging Layer Security Protocol, July 2023);
2. `CslibFrontier/Crypto/Protocols/PAKE/WPA3SAE/{Dragonfly,Protocol}.lean` and `Standards.Rfc7664`
   (RFC 7664, Dragonfly Key Exchange, November 2015, with verified errata 5455 and 5754).

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

namespace SpecEquiv.Rfc9420MlsRfc7664Dragonfly

open Cslib.Crypto
open Cslib.Crypto.Protocols.Messaging
open Cslib.Crypto.Protocols.PAKE
open Cslib.Crypto.Protocols.PAKE.CPace
open Cslib.Crypto.Protocols.PAKE.WPA3SAE

/-! ============================================================================
    PART 1: RFC 9420 (MLS & TreeKEM)
    ============================================================================ -/

section Rfc9420

private abbrev StdPlace := Standards.Rfc9420.Place
private abbrev StdAnyPlace := Standards.Rfc9420.AnyPlace
private abbrev StdLeaf := Standards.Rfc9420.Leaf
private abbrev StdStep := Standards.Rfc9420.Step
private abbrev StdTree := Standards.Rfc9420.Tree

private abbrev stdAscii (s : String) : Standards.Bytes := Standards.Rfc8032.ascii s

/-! ### 1.1 Ratchet Tree Coordinate Bijection (`Place` / `AnyPlace` / `Leaf` <-> `NodePos` / `LeafIndex`) -/

/-- Every `Place d k` satisfies `k ≤ d`. -/
theorem place_level_le {d k : Nat} : (P : StdPlace d k) → k ≤ d
  | .root => Nat.le_refl d
  | .left P => Nat.le_of_succ_le (place_level_le P)
  | .right P => Nat.le_of_succ_le (place_level_le P)

/-- Every `Place d k` has horizontal index strictly below `2 ^ (d - k)`. -/
theorem place_index_lt {d k : Nat} : (P : StdPlace d k) → P.index < 2 ^ (d - k)
  | .root => by simp [Standards.Rfc9420.Place.index]
  | .left (k := k) P => by
      have hle := place_level_le P
      have ih := place_index_lt P
      have hsub : d - k = (d - (k + 1)) + 1 := by omega
      simp only [Standards.Rfc9420.Place.index, hsub, Nat.pow_succ]
      omega
  | .right (k := k) P => by
      have hle := place_level_le P
      have ih := place_index_lt P
      have hsub : d - k = (d - (k + 1)) + 1 := by omega
      simp only [Standards.Rfc9420.Place.index, hsub, Nat.pow_succ]
      omega

/-- Map a `Standards.Rfc9420.Place d k` to its `TreeKEM.NodePos d`. -/
def placeToNodePos {d k : Nat} (P : StdPlace d k) : TreeKEM.NodePos d :=
  ⟨k, P.index, place_level_le P, place_index_lt P⟩

/-- Map a `Standards.Rfc9420.AnyPlace d` to its `TreeKEM.NodePos d`. -/
def anyPlaceToNodePos {d : Nat} (x : StdAnyPlace d) : TreeKEM.NodePos d :=
  placeToNodePos x.place

/-- Map a `Standards.Rfc9420.Leaf d` to its `TreeKEM.LeafIndex d`. -/
def leafToLeafIndex {d : Nat} (L : StdLeaf d) : TreeKEM.LeafIndex d :=
  ⟨L.index, by simpa using place_index_lt L⟩

@[simp] theorem placeToNodePos_level {d k : Nat} (P : StdPlace d k) :
    (placeToNodePos P).level = k := rfl

@[simp] theorem placeToNodePos_offset {d k : Nat} (P : StdPlace d k) :
    (placeToNodePos P).offset = P.index := rfl

@[simp] theorem leafToLeafIndex_val {d : Nat} (L : StdLeaf d) :
    (leafToLeafIndex L).val = L.index := rfl

/-- Recursive inverse constructing `Place d k` from depth-from-root `m = d - k` and offset `< 2 ^ m`. -/
def nodePosToPlaceAux {d : Nat} :
    (m k off : Nat) → k + m = d → off < 2 ^ m → StdPlace d k
  | 0, k, _, hkm, _ => (show k = d by omega) ▸ Standards.Rfc9420.Place.root
  | m + 1, k, off, hkm, hoff =>
      let P := nodePosToPlaceAux m (k + 1) (off / 2) (by omega) (by
        rw [Nat.pow_succ] at hoff; omega)
      if off % 2 = 0 then P.left else P.right

/-- Inverse map from `TreeKEM.NodePos d` to `Standards.Rfc9420.Place d p.level`. -/
def nodePosToPlace {d : Nat} (p : TreeKEM.NodePos d) : StdPlace d p.level :=
  nodePosToPlaceAux (d - p.level) p.level p.offset (by have := p.level_le; omega) p.offset_lt

/-- Inverse map from `TreeKEM.NodePos d` to `Standards.Rfc9420.AnyPlace d`. -/
def nodePosToAnyPlace {d : Nat} (p : TreeKEM.NodePos d) : StdAnyPlace d :=
  ⟨nodePosToPlace p⟩

/-- Inverse map from `TreeKEM.LeafIndex d` to `Standards.Rfc9420.Leaf d`. -/
def leafIndexToLeaf {d : Nat} (ℓ : TreeKEM.LeafIndex d) : StdLeaf d :=
  nodePosToPlace (TreeKEM.leafPos ℓ)

private theorem index_nodePosToPlaceAux {d : Nat} :
    ∀ (m k off : Nat) (hkm : k + m = d) (hoff : off < 2 ^ m),
      (nodePosToPlaceAux m k off hkm hoff).index = off
  | 0, k, off, hkm, hoff => by
      have h0 : off = 0 := by simpa using hoff
      subst h0
      have hkd : k = d := by omega
      subst hkd
      rfl
  | m + 1, k, off, hkm, hoff => by
      simp only [nodePosToPlaceAux]
      split_ifs with heven
      · simp only [Standards.Rfc9420.Place.index, index_nodePosToPlaceAux]
        omega
      · simp only [Standards.Rfc9420.Place.index, index_nodePosToPlaceAux]
        omega

private theorem nodePosToPlaceAux_place {d : Nat} :
    ∀ {k : Nat} (P : StdPlace d k) (m : Nat) (hkm : k + m = d) (hoff : P.index < 2 ^ m),
      nodePosToPlaceAux m k P.index hkm hoff = P
  | _, .root, m, hkm, _ => by
      have hm : m = 0 := by omega
      subst hm
      rfl
  | k, .left P, m, hkm, hoff => by
      cases m with
      | zero =>
        have := place_level_le P
        omega
      | succ m =>
        have hmod : (2 * P.index) % 2 = 0 := by omega
        simp only [Standards.Rfc9420.Place.index, nodePosToPlaceAux, hmod, ↓reduceIte]
        congr 1
        have hlt : P.index < 2 ^ m := by
          rw [Standards.Rfc9420.Place.index, Nat.pow_succ] at hoff; omega
        have haux := nodePosToPlaceAux_place P m (by omega) hlt
        convert haux using 2
        omega
  | k, .right P, m, hkm, hoff => by
      cases m with
      | zero =>
        have := place_level_le P
        omega
      | succ m =>
        have hmod : (2 * P.index + 1) % 2 ≠ 0 := by omega
        simp only [Standards.Rfc9420.Place.index, nodePosToPlaceAux, hmod, ↓reduceIte]
        congr 1
        have hlt : P.index < 2 ^ m := by
          rw [Standards.Rfc9420.Place.index, Nat.pow_succ] at hoff; omega
        have haux := nodePosToPlaceAux_place P m (by omega) hlt
        convert haux using 2
        omega

/-- Right-inverse of `anyPlaceToNodePos`: `anyPlaceToNodePos (nodePosToAnyPlace p) = p`. -/
@[simp] theorem anyPlaceToNodePos_nodePosToAnyPlace {d : Nat} (p : TreeKEM.NodePos d) :
    anyPlaceToNodePos (nodePosToAnyPlace p) = p := by
  apply TreeKEM.NodePos.ext
  · rfl
  · exact index_nodePosToPlaceAux (d - p.level) p.level p.offset _ p.offset_lt

/-- Left-inverse of `anyPlaceToNodePos`: `nodePosToAnyPlace (anyPlaceToNodePos x) = x`. -/
@[simp] theorem nodePosToAnyPlace_anyPlaceToNodePos {d : Nat} (x : StdAnyPlace d) :
    nodePosToAnyPlace (anyPlaceToNodePos x) = x := by
  rcases x with ⟨P⟩
  simp only [nodePosToAnyPlace, anyPlaceToNodePos, nodePosToPlace, placeToNodePos]
  congr 1
  exact nodePosToPlaceAux_place P _ _ _

/-- `anyPlaceToNodePos` is injective. -/
theorem anyPlaceToNodePos_injective {d : Nat} :
    Function.Injective (anyPlaceToNodePos (d := d)) :=
  Function.LeftInverse.injective nodePosToAnyPlace_anyPlaceToNodePos

/-- `placeToNodePos` is injective at fixed level `k`. -/
theorem placeToNodePos_injective {d k : Nat} {P Q : StdPlace d k}
    (h : placeToNodePos P = placeToNodePos Q) : P = Q := by
  have h1 : (⟨P⟩ : StdAnyPlace d) = ⟨Q⟩ := anyPlaceToNodePos_injective h
  cases h1
  rfl

/-- Right-inverse of `leafToLeafIndex`. -/
@[simp] theorem leafToLeafIndex_leafIndexToLeaf {d : Nat} (ℓ : TreeKEM.LeafIndex d) :
    leafToLeafIndex (leafIndexToLeaf ℓ) = ℓ := by
  apply TreeKEM.LeafIndex.ext
  exact index_nodePosToPlaceAux d 0 ℓ.val (by omega) (by simpa using ℓ.isLt)

/-- Left-inverse of `leafToLeafIndex`. -/
@[simp] theorem leafIndexToLeaf_leafToLeafIndex {d : Nat} (L : StdLeaf d) :
    leafIndexToLeaf (leafToLeafIndex L) = L := by
  simp only [leafIndexToLeaf, TreeKEM.leafPos, leafToLeafIndex, nodePosToPlace]
  exact nodePosToPlaceAux_place L _ _ _

/-- `Place.root` maps to `TreeKEM.rootPos d`. -/
@[simp] theorem placeToNodePos_root (d : Nat) :
    placeToNodePos (Standards.Rfc9420.Place.root (d := d)) = TreeKEM.rootPos d := rfl

/-- Any `Leaf d` maps to `TreeKEM.leafPos (leafToLeafIndex L)`. -/
@[simp] theorem placeToNodePos_leaf {d : Nat} (L : StdLeaf d) :
    placeToNodePos L = TreeKEM.leafPos (leafToLeafIndex L) := rfl

/-- `Place.left` commutes with `TreeKEM.leftChild`. -/
theorem placeToNodePos_left {d k : Nat} (P : StdPlace d (k + 1)) :
    placeToNodePos P.left = TreeKEM.leftChild (placeToNodePos P) (Nat.succ_pos k) := by
  apply TreeKEM.NodePos.ext <;> simp [placeToNodePos, TreeKEM.leftChild, Standards.Rfc9420.Place.index]

/-- `Place.right` commutes with `TreeKEM.rightChild`. -/
theorem placeToNodePos_right {d k : Nat} (P : StdPlace d (k + 1)) :
    placeToNodePos P.right = TreeKEM.rightChild (placeToNodePos P) (Nat.succ_pos k) := by
  apply TreeKEM.NodePos.ext <;> simp [placeToNodePos, TreeKEM.rightChild, Standards.Rfc9420.Place.index]

/-- `TreeKEM.parent` of `placeToNodePos P.left` is `placeToNodePos P`. -/
theorem parent_placeToNodePos_left {d k : Nat} (P : StdPlace d (k + 1)) :
    TreeKEM.parent (placeToNodePos P.left) (by have := place_level_le P; simp; omega) =
      placeToNodePos P := by
  apply TreeKEM.NodePos.ext
  · rfl
  · simp [TreeKEM.parent, placeToNodePos, Standards.Rfc9420.Place.index]

/-- `TreeKEM.parent` of `placeToNodePos P.right` is `placeToNodePos P`. -/
theorem parent_placeToNodePos_right {d k : Nat} (P : StdPlace d (k + 1)) :
    TreeKEM.parent (placeToNodePos P.right) (by have := place_level_le P; simp; omega) =
      placeToNodePos P := by
  apply TreeKEM.NodePos.ext
  · rfl
  · simp only [TreeKEM.parent, placeToNodePos, Standards.Rfc9420.Place.index]
    omega

/-- `TreeKEM.sibling` of `placeToNodePos P.left` is `placeToNodePos P.right`. -/
theorem sibling_placeToNodePos_left {d k : Nat} (P : StdPlace d (k + 1)) :
    TreeKEM.sibling (placeToNodePos P.left) (by have := place_level_le P; simp; omega) =
      placeToNodePos P.right := by
  apply TreeKEM.NodePos.ext
  · rfl
  · simp [TreeKEM.sibling, merkleSibling, placeToNodePos, Standards.Rfc9420.Place.index]

/-- `TreeKEM.sibling` of `placeToNodePos P.right` is `placeToNodePos P.left`. -/
theorem sibling_placeToNodePos_right {d k : Nat} (P : StdPlace d (k + 1)) :
    TreeKEM.sibling (placeToNodePos P.right) (by have := place_level_le P; simp; omega) =
      placeToNodePos P.left := by
  apply TreeKEM.NodePos.ext
  · rfl
  · simp [TreeKEM.sibling, merkleSibling, placeToNodePos, Standards.Rfc9420.Place.index]

/-- `Standards.Rfc9420.Place.subtree` membership is equivalent to `TreeKEM.isAncestor`. -/
theorem mem_subtree_iff_isAncestor {d k : Nat} (P : StdPlace d k) (x : StdAnyPlace d) :
    x ∈ P.subtree ↔ TreeKEM.isAncestor (placeToNodePos P) (anyPlaceToNodePos x) := by
  induction k with
  | zero =>
    simp only [Standards.Rfc9420.Place.subtree, List.mem_singleton]
    constructor
    · rintro rfl
      exact TreeKEM.isAncestor_refl _
    · intro hanc
      rcases x with ⟨Q⟩
      have hq0 : (anyPlaceToNodePos ⟨Q⟩).level = 0 := by
        have := hanc.1
        simp only [placeToNodePos_level, anyPlaceToNodePos] at this ⊢
        omega
      have hoff : (anyPlaceToNodePos ⟨Q⟩).offset = (placeToNodePos P).offset := by
        simpa [hq0] using hanc.2
      exact anyPlaceToNodePos_injective (TreeKEM.NodePos.ext hq0 hoff)
  | succ k ih =>
    simp only [Standards.Rfc9420.Place.subtree, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro ((hL | rfl) | hR)
      · exact TreeKEM.isAncestor_trans
          ⟨by simp [placeToNodePos], by simp [placeToNodePos, Standards.Rfc9420.Place.index]⟩ hL
      · exact TreeKEM.isAncestor_refl _
      · exact TreeKEM.isAncestor_trans
          ⟨by simp [placeToNodePos], by
            simp only [placeToNodePos, Standards.Rfc9420.Place.index, Nat.add_sub_cancel_left,
              Nat.pow_one]
            omega⟩ hR
    · intro hanc
      by_cases hlt : (anyPlaceToNodePos x).level < k + 1
      · rcases TreeKEM.isAncestor_child_of_lt (by simp : 0 < (placeToNodePos P).level) hanc hlt with
          hL | hR
        · rw [← placeToNodePos_left P] at hL
          exact Or.inl (Or.inl hL)
        · rw [← placeToNodePos_right P] at hR
          exact Or.inr hR
      · have heqLvl : (anyPlaceToNodePos x).level = k + 1 := by
          have := hanc.1; simp only [placeToNodePos_level] at this; omega
        have heqOff : (anyPlaceToNodePos x).offset = P.index := by
          simpa [heqLvl] using hanc.2
        have hxP : x = ⟨P⟩ := anyPlaceToNodePos_injective (TreeKEM.NodePos.ext heqLvl heqOff)
        exact Or.inl (Or.inr hxP)

/-- `Standards.Rfc9420.Place.leaves` membership is equivalent to `TreeKEM.isAncestor` on leaves. -/
theorem mem_leaves_iff_isAncestor {d k : Nat} (P : StdPlace d k) (L : StdLeaf d) :
    L ∈ P.leaves ↔ TreeKEM.isAncestor (placeToNodePos P) (TreeKEM.leafPos (leafToLeafIndex L)) := by
  induction k with
  | zero =>
    simp only [Standards.Rfc9420.Place.leaves, List.mem_singleton]
    constructor
    · rintro rfl; exact TreeKEM.isAncestor_refl _
    · intro hanc
      have hoff : L.index = P.index := by simpa [TreeKEM.isAncestor] using hanc.2
      exact placeToNodePos_injective (TreeKEM.NodePos.ext rfl hoff)
  | succ k ih =>
    simp only [Standards.Rfc9420.Place.leaves, List.mem_append, ih]
    constructor
    · rintro (hL | hR)
      · exact TreeKEM.isAncestor_trans
          ⟨by simp [placeToNodePos], by simp [placeToNodePos, Standards.Rfc9420.Place.index]⟩ hL
      · exact TreeKEM.isAncestor_trans
          ⟨by simp [placeToNodePos], by
            simp only [placeToNodePos, Standards.Rfc9420.Place.index, Nat.add_sub_cancel_left,
              Nat.pow_one]
            omega⟩ hR
    · intro hanc
      rcases TreeKEM.isAncestor_child_of_lt (by simp : 0 < (placeToNodePos P).level) hanc
        (by simp : (TreeKEM.leafPos (leafToLeafIndex L)).level < (placeToNodePos P).level) with
        hL | hR
      · rw [← placeToNodePos_left P] at hL; exact Or.inl hL
      · rw [← placeToNodePos_right P] at hR; exact Or.inr hR

/-- Length of `Place.leaves P` is `2 ^ k`. -/
theorem length_place_leaves {d k : Nat} (P : StdPlace d k) : P.leaves.length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [Standards.Rfc9420.Place.leaves, ih, Nat.pow_succ, Nat.mul_two]

private theorem place_leaves_getElem_aux {d k : Nat} (P : StdPlace d k) (i : Nat)
    (hi : i < 2 ^ k) :
    ((P.leaves)[i]'(by rw [length_place_leaves]; exact hi)).index = P.index * 2 ^ k + i := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [Standards.Rfc9420.Place.leaves]
  | succ k ih =>
    simp only [Standards.Rfc9420.Place.leaves]
    by_cases hlt : i < 2 ^ k
    · rw [List.getElem_append_left (by rw [length_place_leaves]; exact hlt), ih P.left i hlt,
        Standards.Rfc9420.Place.index, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc,
        Nat.mul_comm P.index 2]
    · have hi' : i - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
      rw [List.getElem_append_right (by rw [length_place_leaves]; omega)]
      have heq : i - P.left.leaves.length = i - 2 ^ k := by rw [length_place_leaves]
      simp only [heq]
      rw [ih P.right (i - 2 ^ k) hi', Standards.Rfc9420.Place.index, Nat.pow_succ,
        Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm P.index 2]
      omega

/-- Exact leaf lookup equivalence: `Standards.Rfc9420.Place.leaf d idx` matches `leafIndexToLeaf`
whenever `idx.toNat < 2 ^ d`. -/
theorem place_leaf_equiv (d : Nat) (idx : Standards.Rfc9846.uint32) (h : idx.toNat < 2 ^ d) :
    Standards.Rfc9420.Place.leaf d idx = some (leafIndexToLeaf ⟨idx.toNat, h⟩) := by
  unfold Standards.Rfc9420.Place.leaf
  rw [List.getElem?_eq_getElem (by rw [length_place_leaves]; exact h)]
  congr 1
  apply placeToNodePos_injective
  apply TreeKEM.NodePos.ext
  · rfl
  · simp only [placeToNodePos_offset]
    rw [place_leaves_getElem_aux .root idx.toNat h, Standards.Rfc9420.Place.index]
    have hidx : (leafIndexToLeaf ⟨idx.toNat, h⟩).index = idx.toNat :=
      congrArg TreeKEM.LeafIndex.val (leafToLeafIndex_leafIndexToLeaf ⟨idx.toNat, h⟩)
    omega

/-- Length of `Place.steps P` is `d - k`. -/
theorem length_place_steps {d k : Nat} (P : StdPlace d k) : P.steps.length = d - k := by
  induction P with
  | root => simp [Standards.Rfc9420.Place.steps]
  | left P ih =>
    have hle := place_level_le P
    simp [Standards.Rfc9420.Place.steps, ih]; omega
  | right P ih =>
    have hle := place_level_le P
    simp [Standards.Rfc9420.Place.steps, ih]; omega

private theorem place_steps_getElem_aux {d k : Nat} (P : StdPlace d k) (i : Nat)
    (hi : i < d - k) :
    let s := (P.steps)[i]'(by rw [length_place_steps]; exact hi)
    anyPlaceToNodePos ⟨s.node⟩ =
      ⟨k + i + 1, P.index / 2 ^ (i + 1), by omega, by
        have hlt := place_index_lt P
        have hdiv := div_two_pow_lt (h := d - k) (l := i + 1) hlt
        simpa [show d - k - (i + 1) = d - (k + i + 1) by omega] using hdiv⟩ ∧
    anyPlaceToNodePos ⟨s.copathChild⟩ =
      ⟨k + i, merkleSibling (P.index / 2 ^ i), by omega, by
        have hlt := place_index_lt P
        have hdiv := div_two_pow_lt (h := d - k) (l := i) hlt
        have hsib := merkleSibling_lt (h := d - k) (l := i) hi hdiv
        simpa [show d - k - i = d - (k + i) by omega] using hsib⟩ := by
  induction P generalizing i with
  | root => omega
  | left P ih =>
    rename_i k
    cases i with
    | zero =>
      have h1 : (⟨(P.left.steps[0]'(by rw [length_place_steps]; exact hi)).node⟩ : StdAnyPlace d) =
          ⟨P⟩ := rfl
      have h2 : (⟨(P.left.steps[0]'(by rw [length_place_steps]; exact hi)).copathChild⟩ : StdAnyPlace d) =
          ⟨P.right⟩ := rfl
      dsimp only
      rw [h1, h2]
      refine ⟨TreeKEM.NodePos.ext (by simp [anyPlaceToNodePos, placeToNodePos])
          (by simp [anyPlaceToNodePos, placeToNodePos, Standards.Rfc9420.Place.index]),
        TreeKEM.NodePos.ext (by simp [anyPlaceToNodePos, placeToNodePos])
          (by simp [anyPlaceToNodePos, placeToNodePos, Standards.Rfc9420.Place.index, merkleSibling])⟩
    | succ i =>
      have hle := place_level_le P
      have hi' : i < d - (k + 1) := by omega
      obtain ⟨h1, h2⟩ := ih i hi'
      constructor
      · refine h1.trans (TreeKEM.NodePos.ext (by dsimp; omega) ?_)
        dsimp only [Standards.Rfc9420.Place.index]
        conv_rhs => rw [show i + 1 + 1 = 1 + (i + 1) by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul]
        have : 2 * P.index / 2 = P.index := by omega
        rw [this]
      · refine h2.trans (TreeKEM.NodePos.ext (by dsimp; omega) ?_)
        dsimp only [Standards.Rfc9420.Place.index]
        conv_rhs => rw [show i + 1 = 1 + i by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul]
        have : 2 * P.index / 2 = P.index := by omega
        rw [this]
  | right P ih =>
    rename_i k
    cases i with
    | zero =>
      have h1 : (⟨(P.right.steps[0]'(by rw [length_place_steps]; exact hi)).node⟩ : StdAnyPlace d) =
          ⟨P⟩ := rfl
      have h2 : (⟨(P.right.steps[0]'(by rw [length_place_steps]; exact hi)).copathChild⟩ : StdAnyPlace d) =
          ⟨P.left⟩ := rfl
      dsimp only
      rw [h1, h2]
      refine ⟨TreeKEM.NodePos.ext (by simp [anyPlaceToNodePos, placeToNodePos])
          (by simp [anyPlaceToNodePos, placeToNodePos, Standards.Rfc9420.Place.index]; omega),
        TreeKEM.NodePos.ext (by simp [anyPlaceToNodePos, placeToNodePos])
          (by simp [anyPlaceToNodePos, placeToNodePos, Standards.Rfc9420.Place.index, merkleSibling])⟩
    | succ i =>
      have hle := place_level_le P
      have hi' : i < d - (k + 1) := by omega
      obtain ⟨h1, h2⟩ := ih i hi'
      constructor
      · refine h1.trans (TreeKEM.NodePos.ext (by dsimp; omega) ?_)
        dsimp only [Standards.Rfc9420.Place.index]
        conv_rhs => rw [show i + 1 + 1 = 1 + (i + 1) by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul]
        have : (2 * P.index + 1) / 2 = P.index := by omega
        rw [this]
      · refine h2.trans (TreeKEM.NodePos.ext (by dsimp; omega) ?_)
        dsimp only [Standards.Rfc9420.Place.index]
        conv_rhs => rw [show i + 1 = 1 + i by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul]
        have : (2 * P.index + 1) / 2 = P.index := by omega
        rw [this]

/-- **Exact Copath Equivalence (RFC 9420 Section 4.1.2):** `Standards.Rfc9420.Place.copath L`
maps identically to `TreeKEM.copath (leafToLeafIndex L)`. -/
theorem copath_equiv {d : Nat} (L : StdLeaf d) :
    L.copath.map anyPlaceToNodePos = TreeKEM.copath (leafToLeafIndex L) := by
  apply List.ext_getElem
  · simp [Standards.Rfc9420.Place.copath, length_place_steps]
  · intro i hi1 hi2
    have hid : i < d := by simpa using hi2
    simp only [Standards.Rfc9420.Place.copath, List.getElem_map, TreeKEM.copath, List.getElem_ofFn]
    have h2 := (place_steps_getElem_aux L i (by simpa using hid)).2
    refine h2.trans (TreeKEM.NodePos.ext (by simp) (by simp))

/-- **Exact Direct Path Equivalence (RFC 9420 Section 4.1.2):** `Standards.Rfc9420.Place.directPath L`
(strict ancestors from parent to root, excluding leaf `L`) maps identically to
`(TreeKEM.directPath (leafToLeafIndex L)).tail` (since `TreeKEM.directPath` prepends `leafPos`). -/
theorem directPath_equiv_tail {d : Nat} (L : StdLeaf d) :
    L.directPath.map anyPlaceToNodePos = (TreeKEM.directPath (leafToLeafIndex L)).tail := by
  apply List.ext_getElem
  · simp [Standards.Rfc9420.Place.directPath, length_place_steps]
  · intro i hi1 hi2
    have hid : i < d := by simpa [Standards.Rfc9420.Place.directPath, length_place_steps] using hi1
    simp only [Standards.Rfc9420.Place.directPath, List.getElem_map, List.getElem_tail,
      TreeKEM.directPath, List.getElem_ofFn]
    have h1 := (place_steps_getElem_aux L i (by simpa using hid)).1
    refine h1.trans (TreeKEM.NodePos.ext (by simp) (by simp))

/-- **Exact LCA Level Equivalence (RFC 9420 Sections 4.1.2, 7.5, 12.4.3.1):** for distinct leaves
`L₁ ≠ L₂`, `TreeKEM.lcaLevel` is the unique index `k < d` in `L₁.steps` whose `copathChild`
subtree contains `L₂`. -/
theorem lcaLevel_equiv {d : Nat} {L₁ L₂ : StdLeaf d} (hne : L₁ ≠ L₂) :
    let ℓ₁ := leafToLeafIndex L₁
    let ℓ₂ := leafToLeafIndex L₂
    have hne' : ℓ₁ ≠ ℓ₂ := fun h => hne (by
      have h1 := congrArg leafIndexToLeaf h
      simpa only [ℓ₁, ℓ₂, leafIndexToLeaf_leafToLeafIndex] using h1)
    let k := TreeKEM.lcaLevel ℓ₁ ℓ₂
    have hk : k < L₁.steps.length := by
      rw [length_place_steps]; simpa using TreeKEM.lcaLevel_lt hne'
    L₂ ∈ (L₁.steps[k]'hk).copathChild.leaves ∧
    ∀ j (hj : j < L₁.steps.length), j ≠ k → L₂ ∉ (L₁.steps[j]'hj).copathChild.leaves := by
  intro ℓ₁ ℓ₂ hne' k hk
  have hkd : k < d := TreeKEM.lcaLevel_lt hne'
  have hstepK := (place_steps_getElem_aux L₁ k (by simpa using hkd)).2
  have hcopK : placeToNodePos (L₁.steps[k]'hk).copathChild = TreeKEM.copathNode ℓ₁ k hkd := by
    exact hstepK.trans (TreeKEM.NodePos.ext (by simp) (by simp [ℓ₁]))
  constructor
  · rw [mem_leaves_iff_isAncestor, hcopK, ← TreeKEM.directNode_eq_copathNode_lcaLevel hne']
    exact TreeKEM.isAncestor_directNode_leafPos ℓ₂ k (Nat.le_of_lt hkd)
  · intro j hj hjne hmem
    have hjd : j < d := by rwa [length_place_steps, Nat.sub_zero] at hj
    have hstepJ := (place_steps_getElem_aux L₁ j (by simpa using hjd)).2
    have hcopJ : placeToNodePos (L₁.steps[j]'hj).copathChild = TreeKEM.copathNode ℓ₁ j hjd := by
      exact hstepJ.trans (TreeKEM.NodePos.ext (by simp) (by simp [ℓ₁]))
    rw [mem_leaves_iff_isAncestor, hcopJ] at hmem
    have hdirEq := TreeKEM.eq_directNode_of_isAncestor_leafPos hmem
    simp only [TreeKEM.copathNode_level] at hdirEq
    by_cases hlt : k < j
    · have hsame := (TreeKEM.directNode_eq_iff_lcaLevel_lt hne' (Nat.le_of_lt hjd)).mpr hlt
      rw [← hsame] at hdirEq
      have hoff := congrArg TreeKEM.NodePos.offset hdirEq
      simp only [TreeKEM.copathNode_offset, TreeKEM.directNode_offset, merkleSibling] at hoff
      split_ifs at hoff <;> omega
    · have hjk : j < k := by omega
      have hparentEq :
          TreeKEM.parent (TreeKEM.copathNode ℓ₁ j hjd) hjd =
            TreeKEM.parent (TreeKEM.directNode ℓ₂ j (Nat.le_of_lt hjd)) hjd := by
        apply TreeKEM.NodePos.ext
        · rfl
        · simp only [TreeKEM.parent]
          exact congrArg (· / 2) (congrArg TreeKEM.NodePos.offset hdirEq)
      have hparent1 : TreeKEM.parent (TreeKEM.copathNode ℓ₁ j hjd) hjd =
          TreeKEM.directNode ℓ₁ (j + 1) hjd := by
        apply TreeKEM.NodePos.ext
        · rfl
        · simp only [TreeKEM.parent, TreeKEM.copathNode_offset, TreeKEM.directNode_offset,
            merkleSibling, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
          generalize ℓ₁.val / 2 ^ j = q
          split_ifs <;> omega
      have hparent2 : TreeKEM.parent (TreeKEM.directNode ℓ₂ j (Nat.le_of_lt hjd)) hjd =
          TreeKEM.directNode ℓ₂ (j + 1) hjd := TreeKEM.parent_directNode ℓ₂ j hjd
      have hEqSucc : TreeKEM.directNode ℓ₁ (j + 1) hjd = TreeKEM.directNode ℓ₂ (j + 1) hjd :=
        hparent1.symm.trans (hparentEq.trans hparent2)
      have hgt : k < j + 1 := (TreeKEM.directNode_eq_iff_lcaLevel_lt hne' hjd).mp hEqSucc
      omega

/-! ### 1.2 Public Ratchet Tree Projection, Resolution, Remove, Add, and UpdatePath -/

/-- Project a `Standards.Rfc9420.Tree d` to a `TreeKEM.PublicRatchetTree d HPKEPublicKey`. -/
def stdTreeToPublic {d : Nat} (t : StdTree d) :
    TreeKEM.PublicRatchetTree d Standards.Rfc9420.HPKEPublicKey :=
  ⟨fun p => ⟨t.encryption_key (nodePosToAnyPlace p)⟩⟩

/-- Predicate stating that no populated parent node in `t` carries `unmerged_leaves`. -/
def NoUnmergedLeaves {d : Nat} (t : StdTree d) : Prop :=
  ∀ {k : Nat} (P : StdPlace d (k + 1)) (node : Standards.Rfc9420.ParentNode),
    t.parentNode P = some node → node.unmerged_leaves = []

/-- **Exact Resolution Equivalence (RFC 9420 Section 4.1.1):** when no populated parent node has
`unmerged_leaves`, `Standards.Rfc9420.Tree.resolution` maps identically to `TreeKEM.resolution`. -/
theorem resolution_equiv_of_noUnmerged {d k : Nat} (t : StdTree d) (hno : NoUnmergedLeaves t)
    (P : StdPlace d k) :
    (t.resolution P).map anyPlaceToNodePos =
      TreeKEM.resolution (stdTreeToPublic t) (placeToNodePos P) := by
  induction k with
  | zero =>
    have hkey : (stdTreeToPublic t).node (placeToNodePos P) = ⟨t.encryption_key ⟨P⟩⟩ := by
      simp only [stdTreeToPublic]
      have hpos : nodePosToAnyPlace (placeToNodePos P) = ⟨P⟩ :=
        nodePosToAnyPlace_anyPlaceToNodePos ⟨P⟩
      rw [hpos]
    simp only [Standards.Rfc9420.Tree.resolution, TreeKEM.resolution, TreeKEM.resolutionAux,
      placeToNodePos_level, hkey, TreeKEM.PublicTreeNode.isBlank, Standards.Rfc9420.Tree.encryption_key]
    cases hleaf : t.leafNode P <;> simp [anyPlaceToNodePos]
  | succ k ih =>
    have hkey : (stdTreeToPublic t).node (placeToNodePos P) = ⟨t.encryption_key ⟨P⟩⟩ := by
      simp only [stdTreeToPublic]
      have hpos : nodePosToAnyPlace (placeToNodePos P) = ⟨P⟩ :=
        nodePosToAnyPlace_anyPlaceToNodePos ⟨P⟩
      rw [hpos]
    simp only [Standards.Rfc9420.Tree.resolution, TreeKEM.resolution, TreeKEM.resolutionAux,
      placeToNodePos_level, hkey, TreeKEM.PublicTreeNode.isBlank, Standards.Rfc9420.Tree.encryption_key]
    cases hpar : t.parentNode P with
    | none =>
      simp only [List.map_append]
      have hL := ih P.left
      have hR := ih P.right
      rw [placeToNodePos_left P] at hL
      rw [placeToNodePos_right P] at hR
      simpa [TreeKEM.resolution, TreeKEM.leftChild, TreeKEM.rightChild] using congrArg₂ (· ++ ·) hL hR
    | some node =>
      have hunm : node.unmerged_leaves = [] := hno P node hpar
      simp [hunm, anyPlaceToNodePos]

/-- **Exact Filtered Direct Path Equivalence (RFC 9420 Section 4.1.2):** when every copath node
of `L` has non-empty resolution, `filteredDirectPath L` equals `L.steps`, matching
`(TreeKEM.directPath).tail` and `TreeKEM.copath`. -/
theorem filteredDirectPath_equiv_of_nonempty {d : Nat} (t : StdTree d) (L : StdLeaf d)
    (hnonempty : ∀ s ∈ L.steps, t.resolution s.copathChild ≠ []) :
    t.filteredDirectPath L = L.steps ∧
    (t.filteredDirectPath L).map (fun s => anyPlaceToNodePos ⟨s.node⟩) =
      (TreeKEM.directPath (leafToLeafIndex L)).tail ∧
    (t.filteredDirectPath L).map (fun s => anyPlaceToNodePos ⟨s.copathChild⟩) =
      TreeKEM.copath (leafToLeafIndex L) := by
  have hfilt : t.filteredDirectPath L = L.steps := by
    unfold Standards.Rfc9420.Tree.filteredDirectPath
    exact List.filter_eq_self.mpr fun s hs => by simp [hnonempty s hs]
  refine ⟨hfilt, ?_, ?_⟩
  · rw [hfilt]
    simpa [Standards.Rfc9420.Place.directPath, List.map_map, Function.comp_def] using
      directPath_equiv_tail L
  · rw [hfilt]
    simpa [Standards.Rfc9420.Place.copath, List.map_map, Function.comp_def] using
      copath_equiv L

/-! #### Helpers for `Tree.replace`, `setLeaf`, `setParent`, and `blankDirectPath` -/

private def placeUnder {d k : Nat} (P : StdPlace d k) : {m : Nat} → StdPlace k m → StdPlace d m
  | _, .root => P
  | _, .left Q => (placeUnder P Q).left
  | _, .right Q => (placeUnder P Q).right

private def liftLeft {k : Nat} : {m : Nat} → StdPlace k m → StdPlace (k + 1) m
  | _, .root => .left .root
  | _, .left Q => (liftLeft Q).left
  | _, .right Q => (liftLeft Q).right

private def liftRight {k : Nat} : {m : Nat} → StdPlace k m → StdPlace (k + 1) m
  | _, .root => .right .root
  | _, .left Q => (liftRight Q).left
  | _, .right Q => (liftRight Q).right

private theorem placeUnder_liftLeft {d k m : Nat} (P : StdPlace d (k + 1)) (Q : StdPlace k m) :
    placeUnder P (liftLeft Q) = placeUnder P.left Q := by
  induction Q with
  | root => rfl
  | left Q ih => simp [liftLeft, placeUnder, ih]
  | right Q ih => simp [liftLeft, placeUnder, ih]

private theorem placeUnder_liftRight {d k m : Nat} (P : StdPlace d (k + 1)) (Q : StdPlace k m) :
    placeUnder P (liftRight Q) = placeUnder P.right Q := by
  induction Q with
  | root => rfl
  | left Q ih => simp [liftRight, placeUnder, ih]
  | right Q ih => simp [liftRight, placeUnder, ih]

private theorem subtree_placeUnder {d k m : Nat} (t : StdTree d) (P : StdPlace d k)
    (Q : StdPlace k m) :
    t.subtree (placeUnder P Q) = (t.subtree P).subtree Q := by
  induction Q with
  | root => rfl
  | left Q ih => simp [placeUnder, Standards.Rfc9420.Tree.subtree, ih]
  | right Q ih => simp [placeUnder, Standards.Rfc9420.Tree.subtree, ih]

private theorem subtree_parent_liftLeft {k m : Nat} (node : Option Standards.Rfc9420.ParentNode)
    (l r : StdTree k) (Q : StdPlace k m) :
    (Standards.Rfc9420.Tree.parent node l r).subtree (liftLeft Q) = l.subtree Q := by
  induction Q with
  | root => rfl
  | left Q ih => simp [liftLeft, Standards.Rfc9420.Tree.subtree, ih]
  | right Q ih => simp [liftLeft, Standards.Rfc9420.Tree.subtree, ih]

private theorem subtree_parent_liftRight {k m : Nat} (node : Option Standards.Rfc9420.ParentNode)
    (l r : StdTree k) (Q : StdPlace k m) :
    (Standards.Rfc9420.Tree.parent node l r).subtree (liftRight Q) = r.subtree Q := by
  induction Q with
  | root => rfl
  | left Q ih => simp [liftRight, Standards.Rfc9420.Tree.subtree, ih]
  | right Q ih => simp [liftRight, Standards.Rfc9420.Tree.subtree, ih]

private theorem mem_subtree_exists_placeUnder {d k : Nat} (P : StdPlace d k) (x : StdAnyPlace d)
    (hx : x ∈ P.subtree) : ∃ Q : StdPlace k x.k, placeUnder P Q = x.place := by
  induction k with
  | zero =>
    simp only [Standards.Rfc9420.Place.subtree, List.mem_singleton] at hx
    rcases x with ⟨R⟩
    cases hx
    exact ⟨.root, rfl⟩
  | succ k ih =>
    simp only [Standards.Rfc9420.Place.subtree, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hL | hEq) | hR
    · obtain ⟨Q, hQ⟩ := ih P.left hL
      exact ⟨liftLeft Q, by rw [placeUnder_liftLeft, hQ]⟩
    · rcases x with ⟨R⟩
      cases hEq
      exact ⟨.root, rfl⟩
    · obtain ⟨Q, hQ⟩ := ih P.right hR
      exact ⟨liftRight Q, by rw [placeUnder_liftRight, hQ]⟩

private theorem encryption_key_of_subtree_eq {d₁ d₂ m : Nat} {t₁ : StdTree d₁} {t₂ : StdTree d₂}
    {P₁ : StdPlace d₁ m} {P₂ : StdPlace d₂ m} (h : t₁.subtree P₁ = t₂.subtree P₂) :
    t₁.encryption_key ⟨P₁⟩ = t₂.encryption_key ⟨P₂⟩ := by
  cases m with
  | zero => simp [Standards.Rfc9420.Tree.encryption_key, Standards.Rfc9420.Tree.leafNode, h]
  | succ m => simp [Standards.Rfc9420.Tree.encryption_key, Standards.Rfc9420.Tree.parentNode, h]

private theorem encryption_key_replace_aux {d k : Nat} (t : StdTree d) (P : StdPlace d k)
    (s : StdTree k) :
    (∀ {m : Nat} (Q : StdPlace k m),
      (t.replace P s).encryption_key ⟨placeUnder P Q⟩ = s.encryption_key ⟨Q⟩) ∧
    (∀ (x : StdAnyPlace d), x ∉ P.subtree → (t.replace P s).encryption_key x = t.encryption_key x) := by
  induction P with
  | root =>
    refine ⟨fun Q => ?_, fun x hx => ?_⟩
    · have hplace : ∀ {m : Nat} (Q : StdPlace d m), placeUnder .root Q = Q := by
        intro m Q; induction Q with
        | root => rfl
        | left _ ih => simp [placeUnder, ih]
        | right _ ih => simp [placeUnder, ih]
      simp [Standards.Rfc9420.Tree.replace, hplace]
    · exfalso
      have hanc : TreeKEM.isAncestor (placeToNodePos (.root : StdPlace d d)) (anyPlaceToNodePos x) := by
        refine ⟨(anyPlaceToNodePos x).level_le, ?_⟩
        simp only [placeToNodePos_level, placeToNodePos_offset, Standards.Rfc9420.Place.index]
        exact Nat.div_eq_of_lt (anyPlaceToNodePos x).offset_lt
      exact hx ((mem_subtree_iff_isAncestor .root x).mpr hanc)
  | left P ih =>
    let s' := Standards.Rfc9420.Tree.parent (t.parentNode P) s (t.subtree P).right
    obtain ⟨hIn, hOut⟩ := ih s'
    refine ⟨fun Q => ?_, fun x hx => ?_⟩
    · simp only [Standards.Rfc9420.Tree.replace]
      rw [← placeUnder_liftLeft, hIn (liftLeft Q)]
      exact encryption_key_of_subtree_eq (subtree_parent_liftLeft _ _ _ Q)
    · simp only [Standards.Rfc9420.Tree.replace]
      by_cases hxP : x ∈ P.subtree
      · simp only [Standards.Rfc9420.Place.subtree, List.mem_append, List.mem_singleton] at hxP
        rcases hxP with (hL | rfl) | hR
        · exact absurd hL hx
        · have h := hIn .root
          simpa [placeUnder, s', Standards.Rfc9420.Tree.encryption_key,
            Standards.Rfc9420.Tree.parentNode, Standards.Rfc9420.Tree.subtree] using h
        · obtain ⟨Q, hQ⟩ := mem_subtree_exists_placeUnder P.right x hR
          rcases x with ⟨R⟩
          simp only at hQ
          rw [← hQ, ← placeUnder_liftRight, hIn (liftRight Q)]
          refine (encryption_key_of_subtree_eq (subtree_parent_liftRight _ _ _ Q)).trans ?_
          apply encryption_key_of_subtree_eq
          rw [placeUnder_liftRight, subtree_placeUnder t P.right Q, Standards.Rfc9420.Tree.subtree]
      · exact hOut x hxP
  | right P ih =>
    let s' := Standards.Rfc9420.Tree.parent (t.parentNode P) (t.subtree P).left s
    obtain ⟨hIn, hOut⟩ := ih s'
    refine ⟨fun Q => ?_, fun x hx => ?_⟩
    · simp only [Standards.Rfc9420.Tree.replace]
      rw [← placeUnder_liftRight, hIn (liftRight Q)]
      exact encryption_key_of_subtree_eq (subtree_parent_liftRight _ _ _ Q)
    · simp only [Standards.Rfc9420.Tree.replace]
      by_cases hxP : x ∈ P.subtree
      · simp only [Standards.Rfc9420.Place.subtree, List.mem_append, List.mem_singleton] at hxP
        rcases hxP with (hL | rfl) | hR
        · obtain ⟨Q, hQ⟩ := mem_subtree_exists_placeUnder P.left x hL
          rcases x with ⟨R⟩
          simp only at hQ
          rw [← hQ, ← placeUnder_liftLeft, hIn (liftLeft Q)]
          refine (encryption_key_of_subtree_eq (subtree_parent_liftLeft _ _ _ Q)).trans ?_
          apply encryption_key_of_subtree_eq
          rw [placeUnder_liftLeft, subtree_placeUnder t P.left Q, Standards.Rfc9420.Tree.subtree]
        · have h := hIn .root
          simpa [placeUnder, s', Standards.Rfc9420.Tree.encryption_key,
            Standards.Rfc9420.Tree.parentNode, Standards.Rfc9420.Tree.subtree] using h
        · exact absurd hR hx
      · exact hOut x hxP

/-- `setLeaf` updates `encryption_key` only at leaf `L`. -/
theorem encryption_key_setLeaf {d : Nat} (t : StdTree d) (L : StdLeaf d)
    (node : Option Standards.Rfc9420.LeafNode) (x : StdAnyPlace d) :
    (t.setLeaf L node).encryption_key x =
      if x = ⟨L⟩ then (·.encryption_key) <$> node else t.encryption_key x := by
  obtain ⟨hIn, hOut⟩ := encryption_key_replace_aux t L (.leaf node)
  by_cases hx : x = ⟨L⟩
  · subst hx
    simpa [Standards.Rfc9420.Tree.setLeaf, placeUnder, Standards.Rfc9420.Tree.encryption_key,
      Standards.Rfc9420.Tree.leafNode, Standards.Rfc9420.Tree.subtree] using hIn .root
  · simp only [hx, ↓reduceIte, Standards.Rfc9420.Tree.setLeaf]
    exact hOut x (by simpa [Standards.Rfc9420.Place.subtree] using hx)

/-- `setParent` updates `encryption_key` only at parent `P`. -/
theorem encryption_key_setParent {d k : Nat} (t : StdTree d) (P : StdPlace d (k + 1))
    (node : Option Standards.Rfc9420.ParentNode) (x : StdAnyPlace d) :
    (t.setParent P node).encryption_key x =
      if x = ⟨P⟩ then (·.encryption_key) <$> node else t.encryption_key x := by
  obtain ⟨hIn, hOut⟩ :=
    encryption_key_replace_aux t P (.parent node (t.subtree P).left (t.subtree P).right)
  by_cases hx : x = ⟨P⟩
  · subst hx
    simpa [Standards.Rfc9420.Tree.setParent, placeUnder, Standards.Rfc9420.Tree.encryption_key,
      Standards.Rfc9420.Tree.parentNode, Standards.Rfc9420.Tree.subtree] using hIn .root
  · simp only [hx, ↓reduceIte, Standards.Rfc9420.Tree.setParent]
    by_cases hxP : x ∈ P.subtree
    · simp only [Standards.Rfc9420.Place.subtree, List.mem_append, List.mem_singleton] at hxP
      rcases hxP with (hL | hEq) | hR
      · obtain ⟨Q, hQ⟩ := mem_subtree_exists_placeUnder P.left x hL
        rcases x with ⟨R⟩; simp only at hQ
        rw [← hQ, ← placeUnder_liftLeft, hIn (liftLeft Q)]
        refine (encryption_key_of_subtree_eq (subtree_parent_liftLeft _ _ _ Q)).trans ?_
        apply encryption_key_of_subtree_eq
        rw [placeUnder_liftLeft, subtree_placeUnder t P.left Q, Standards.Rfc9420.Tree.subtree]
      · exact absurd hEq hx
      · obtain ⟨Q, hQ⟩ := mem_subtree_exists_placeUnder P.right x hR
        rcases x with ⟨R⟩; simp only at hQ
        rw [← hQ, ← placeUnder_liftRight, hIn (liftRight Q)]
        refine (encryption_key_of_subtree_eq (subtree_parent_liftRight _ _ _ Q)).trans ?_
        apply encryption_key_of_subtree_eq
        rw [placeUnder_liftRight, subtree_placeUnder t P.right Q, Standards.Rfc9420.Tree.subtree]
    · exact hOut x hxP

private theorem encryption_key_foldl_blank {d : Nat} (t : StdTree d)
    (steps : List (StdStep d)) (x : StdAnyPlace d) :
    (steps.foldl (·.setParent ·.node none) t).encryption_key x =
      if ∃ s ∈ steps, x = ⟨s.node⟩ then none else t.encryption_key x := by
  induction steps generalizing t with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, ih, encryption_key_setParent]
    by_cases h1 : ∃ s' ∈ ss, x = ⟨s'.node⟩
    · simp [h1]
    · by_cases hxs : x = ⟨s.node⟩
      · simp [hxs]
      · simp [h1, hxs]

/-- **Exact Pre-Truncation Remove Equivalence (RFC 9420 Section 12.1.3):** blanking leaf `L` and
its direct path (`(t.setLeaf L none).blankDirectPath L`, i.e., `Remove.apply` prior to `truncateAll`)
projects identically to `TreeKEM.applyRemovePublic`. -/
theorem remove_preTruncate_equiv {d : Nat} (t : StdTree d) (L : StdLeaf d) :
    stdTreeToPublic ((t.setLeaf L none).blankDirectPath L) =
      TreeKEM.applyRemovePublic (stdTreeToPublic t) (leafToLeafIndex L) := by
  cases hpub : stdTreeToPublic ((t.setLeaf L none).blankDirectPath L) with
  | mk f =>
    cases hrem : TreeKEM.applyRemovePublic (stdTreeToPublic t) (leafToLeafIndex L) with
    | mk g =>
      congr 1
      funext p
      have hf : f p = ⟨((t.setLeaf L none).blankDirectPath L).encryption_key (nodePosToAnyPlace p)⟩ := by
        have := congrArg (fun x => x.node p) hpub; exact this.symm
      have hg : g p = if p = TreeKEM.directNode (leafToLeafIndex L) p.level p.level_le then
          TreeKEM.PublicTreeNode.blank else (stdTreeToPublic t).node p := by
        have := congrArg (fun x => x.node p) hrem; exact this.symm
      rw [hf, hg]
      unfold Standards.Rfc9420.Tree.blankDirectPath
      rw [encryption_key_foldl_blank, encryption_key_setLeaf]
      have hiff : (nodePosToAnyPlace p = ⟨L⟩ ∨ ∃ s ∈ L.steps, nodePosToAnyPlace p = ⟨s.node⟩) ↔
          p = TreeKEM.directNode (leafToLeafIndex L) p.level p.level_le := by
        constructor
        · rintro (h0 | ⟨s, hs, hEq⟩)
          · have hpL : p = TreeKEM.leafPos (leafToLeafIndex L) := by
              have h1 := congrArg anyPlaceToNodePos h0
              rw [anyPlaceToNodePos_nodePosToAnyPlace] at h1
              simpa only [anyPlaceToNodePos, placeToNodePos_leaf] using h1
            rw [hpL]; simp
          · have hmem : p ∈ (TreeKEM.directPath (leafToLeafIndex L)).tail := by
              rw [← directPath_equiv_tail L]
              refine List.mem_map.mpr ⟨⟨s.node⟩, ?_, by
                simpa using (congrArg anyPlaceToNodePos hEq).symm⟩
              exact List.mem_map.mpr ⟨s, hs, rfl⟩
            have hmemFull : p ∈ TreeKEM.directPath (leafToLeafIndex L) :=
              List.mem_of_mem_tail hmem
            simp only [TreeKEM.directPath, List.mem_ofFn] at hmemFull
            obtain ⟨i, rfl⟩ := hmemFull
            simp
        · intro hdir
          cases hlvl : p.level with
          | zero =>
            left
            apply anyPlaceToNodePos_injective
            rw [anyPlaceToNodePos_nodePosToAnyPlace, hdir]
            apply TreeKEM.NodePos.ext
            · simp [hlvl, anyPlaceToNodePos, placeToNodePos]
            · simp [hlvl, anyPlaceToNodePos, placeToNodePos, leafToLeafIndex]
          | succ m =>
            right
            have hmd : m < d := by have := p.level_le; omega
            have hmemTail : p ∈ (TreeKEM.directPath (leafToLeafIndex L)).tail := by
              have hlen : (TreeKEM.directPath (leafToLeafIndex L)).tail.length = d := by simp
              refine List.mem_iff_getElem.mpr ⟨m, by omega, ?_⟩
              simp only [List.getElem_tail, TreeKEM.directPath, List.getElem_ofFn]
              rw [hdir]
              apply TreeKEM.NodePos.ext <;> simp [hlvl]
            rw [← directPath_equiv_tail L] at hmemTail
            obtain ⟨x, hx, hxp⟩ := List.mem_map.mp hmemTail
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
            exact ⟨s, hs, anyPlaceToNodePos_injective (by simpa using hxp.symm)⟩
      by_cases hdir : p = TreeKEM.directNode (leafToLeafIndex L) p.level p.level_le
      · have hite : (if p = TreeKEM.directNode (leafToLeafIndex L) p.level p.level_le then
            TreeKEM.PublicTreeNode.blank else (stdTreeToPublic t).node p) =
            TreeKEM.PublicTreeNode.blank := by split_ifs; rfl
        rw [hite]
        simp only [TreeKEM.PublicTreeNode.blank]
        rcases hiff.mpr hdir with h0 | hstep
        · split_ifs <;> simp
        · simp [hstep]
      · have hite : (if p = TreeKEM.directNode (leafToLeafIndex L) p.level p.level_le then
            TreeKEM.PublicTreeNode.blank else (stdTreeToPublic t).node p) =
            (stdTreeToPublic t).node p := by split_ifs; rfl
        rw [hite]
        have hnot : ¬ (nodePosToAnyPlace p = ⟨L⟩ ∨ ∃ s ∈ L.steps, nodePosToAnyPlace p = ⟨s.node⟩) :=
          mt hiff.mp hdir
        push Not at hnot
        have hnotEx : ¬ ∃ s ∈ L.steps, nodePosToAnyPlace p = ⟨s.node⟩ := by
          rintro ⟨s, hs, hEq⟩; exact hnot.2 s hs hEq
        simp [hnot.1, hnotEx, stdTreeToPublic]

private theorem encryption_key_setDirectPath_loop {d : Nat}
    (nextPh : StdStep d → Standards.Rfc9420.HPKEPublicKey → StdTree d → Standards.Bytes →
      Option Standards.Bytes)
    (pairs : List (StdStep d × Standards.Rfc9420.HPKEPublicKey))
    (t0 : StdTree d) (ph0 : Standards.Bytes) (t' : StdTree d) (ph' : Standards.Bytes)
    (hnodup : (pairs.map (fun p => (⟨p.1.node⟩ : StdAnyPlace d))).Nodup)
    (hloop : (forIn pairs (t0, ph0) fun x __s => do
      let __x ← nextPh x.1 x.2 __s.1 __s.2
      pure (ForInStep.yield (__s.1.setParent x.1.node
        (some { encryption_key := x.2, parent_hash := __s.2, unmerged_leaves := [] }), __x))) = some (t', ph')) :
    ∀ (x : StdAnyPlace d),
      t'.encryption_key x =
        match pairs.find? (fun p => decide ((⟨p.1.node⟩ : StdAnyPlace d) = x)) with
        | some (_, key) => some key
        | none => t0.encryption_key x := by
  induction pairs generalizing t0 ph0 with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl⟩ := hloop
    intro x; rfl
  | cons p ps ih =>
    rcases p with ⟨step, key⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotin, hnodup_ps⟩ := hnodup
    simp only [List.forIn_cons, Bind.bind] at hloop
    let P : Standards.Rfc9420.ParentNode := {
      encryption_key := key, parent_hash := ph0, unmerged_leaves := []
    }
    cases hph : nextPh step key t0 ph0 with
    | none =>
      rw [hph] at hloop
      simp at hloop
    | some next =>
      rw [hph] at hloop
      simp only [Option.bind_some, Pure.pure] at hloop
      have hrec := ih (t0.setParent step.node (some P)) next hnodup_ps hloop
      intro x
      rw [hrec x]
      cases hfind : ps.find? (fun q => decide ((⟨q.1.node⟩ : StdAnyPlace d) = x)) with
      | some q =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hEq : (⟨q.1.node⟩ : StdAnyPlace d) = x :=
          decide_eq_true_eq.mp (List.find?_some
            (p := fun (q : StdStep d × Standards.Rfc9420.HPKEPublicKey) =>
              decide ((⟨q.1.node⟩ : StdAnyPlace d) = x)) hfind)
        have hne : (⟨step.node⟩ : StdAnyPlace d) ≠ x := by
          intro hstep
          apply hnotin
          exact ⟨q, hmem, hEq.trans hstep.symm⟩
        simp [hne, hfind]
      | none =>
        rw [encryption_key_setParent]
        by_cases hx : x = ⟨step.node⟩
        · subst hx
          simp [P]
        · have hx' : (⟨step.node⟩ : StdAnyPlace d) ≠ x := Ne.symm hx
          simp [hx', hfind, hx]

/-- **Exact Public UpdatePath Equivalence (RFC 9420 Section 7.5):** when `sender`'s direct path is
unfiltered (`t.filteredDirectPath sender = sender.steps`) and `setDirectPath` succeeds with public
keys matching `upd.pathPublicKeys` on levels `1..d` and `leaf_node.encryption_key` at level `0`,
the resulting public ratchet tree is identical to `TreeKEM.applyUpdatePathPublic`. -/
theorem updateDirectPath_public_equiv {d : Nat} {CT : Type} (C : Standards.Rfc9420.Suite)
    (t t' : StdTree d) (sender : StdLeaf d) (leaf_node : Standards.Rfc9420.LeafNode)
    (keys : List Standards.Rfc9420.HPKEPublicKey) (ph : Standards.Bytes)
    (upd : TreeKEM.UpdatePath d Standards.Rfc9420.HPKEPublicKey CT)
    (hunfilt : t.filteredDirectPath sender = sender.steps)
    (hset : Standards.Rfc9420.setDirectPath C t sender keys = some (t', ph))
    (hsender : upd.sender = leafToLeafIndex sender)
    (hleafKey : upd.pathPublicKeys 0 (Nat.zero_le d) = leaf_node.encryption_key)
    (hnodeKeys : ∀ i (hi : i < d),
      keys[i]'(by
        unfold Standards.Rfc9420.setDirectPath at hset
        simp only [hunfilt, Bind.bind] at hset
        cases hguard : (guard (keys.length = sender.steps.length) : Option Unit) with
        | none => simp [hguard] at hset
        | some u =>
          have hlen : keys.length = sender.steps.length := by
            unfold guard at hguard; split at hguard <;> simp_all
          rw [hlen, length_place_steps]; omega) =
      upd.pathPublicKeys (i + 1) hi) :
    stdTreeToPublic (t'.setLeaf sender leaf_node) =
      TreeKEM.applyUpdatePathPublic (stdTreeToPublic t) upd := by
  unfold Standards.Rfc9420.setDirectPath at hset
  simp only [hunfilt] at hset
  have hlen : keys.length = sender.steps.length := by
    by_contra hne
    have : (guard (keys.length = sender.steps.length) : Option Unit) = none := by
      unfold guard; simp [hne, failure]
    change Option.bind (guard (keys.length = sender.steps.length)) _ = some (t', ph) at hset
    rw [this] at hset; simp at hset
  have hguard : (guard (keys.length = sender.steps.length) : Option Unit) = some () := by
    unfold guard; simp [hlen]
  change Option.bind (guard (keys.length = sender.steps.length)) _ = some (t', ph) at hset
  rw [hguard, Option.bind_some] at hset
  have hnodup_steps : (sender.steps.map (fun s => (⟨s.node⟩ : StdAnyPlace d))).Nodup := by
    refine List.nodup_iff_injective_getElem.mpr fun i j hEq => ?_
    have hi' : i.val < d := by simpa [length_place_steps] using i.isLt
    have hj' : j.val < d := by simpa [length_place_steps] using j.isLt
    simp only [List.getElem_map] at hEq
    have hposEq := congrArg anyPlaceToNodePos hEq
    have h1 := (place_steps_getElem_aux sender i.val (by simpa using hi')).1
    have h2 := (place_steps_getElem_aux sender j.val (by simpa using hj')).1
    rw [h1, h2] at hposEq
    have hlvl := congrArg TreeKEM.NodePos.level hposEq
    simp only at hlvl
    exact Fin.ext (by omega)
  have hnodup_zip :
      ((sender.steps.zip keys).reverse.map (fun p => (⟨p.1.node⟩ : StdAnyPlace d))).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]
    have hmap : (sender.steps.zip keys).map (fun p => (⟨p.1.node⟩ : StdAnyPlace d)) =
        sender.steps.map (fun s => (⟨s.node⟩ : StdAnyPlace d)) := by
      change (sender.steps.zip keys).map
          ((fun s : StdStep d => (⟨s.node⟩ : StdAnyPlace d)) ∘ Prod.fst) = _
      rw [← List.map_map, List.map_fst_zip (by omega)]
    rw [hmap]
    exact hnodup_steps
  have hforEq : ∀ (o : Option (StdTree d × Standards.Bytes)),
      (do let __s ← o; pure (__s.1, __s.2)) = some (t', ph) → o = some (t', ph) := by
    rintro (_ | ⟨t1, ph1⟩) h
    · simp [Bind.bind] at h
    · simpa [Bind.bind, Pure.pure] using h
  have hloop := hforEq _ hset
  have hkeyEq := encryption_key_setDirectPath_loop
    (fun s k tr p => do
      let a ← Standards.Rfc9420.parentHash C
        (tr.setParent s.node (some { encryption_key := k, parent_hash := p, unmerged_leaves := [] }))
        { encryption_key := k, parent_hash := p, unmerged_leaves := [] } s.copathChild
      pure a.toList)
    (sender.steps.zip keys).reverse
    (t.blankDirectPath sender) (Standards.Rfc8032.ascii "") t' ph hnodup_zip hloop
  cases hpub : stdTreeToPublic (t'.setLeaf sender leaf_node) with
  | mk f =>
    cases hupd : TreeKEM.applyUpdatePathPublic (stdTreeToPublic t) upd with
    | mk g =>
      congr 1
      funext p
      have hf : f p = ⟨(t'.setLeaf sender leaf_node).encryption_key (nodePosToAnyPlace p)⟩ := by
        have := congrArg (fun x => x.node p) hpub; exact this.symm
      have hg : g p = if p = TreeKEM.directNode upd.sender p.level p.level_le then
          ⟨some (upd.pathPublicKeys p.level p.level_le)⟩ else (stdTreeToPublic t).node p := by
        have := congrArg (fun x => x.node p) hupd; exact this.symm
      rw [hf, hg, hsender, encryption_key_setLeaf]
      rcases p with ⟨lvl, off, hle, hoff⟩
      by_cases hp : (⟨lvl, off, hle, hoff⟩ : TreeKEM.NodePos d) =
          TreeKEM.directNode (leafToLeafIndex sender) lvl hle
      · have hite : (if (⟨lvl, off, hle, hoff⟩ : TreeKEM.NodePos d) =
              TreeKEM.directNode (leafToLeafIndex sender) lvl hle then
            TreeKEM.PublicTreeNode.mk (some (upd.pathPublicKeys lvl hle))
            else (stdTreeToPublic t).node ⟨lvl, off, hle, hoff⟩) =
            ⟨some (upd.pathPublicKeys lvl hle)⟩ := by split_ifs; rfl
        rw [hite]
        cases lvl with
        | zero =>
          have hx : nodePosToAnyPlace ⟨0, off, hle, hoff⟩ = ⟨sender⟩ := by
            apply anyPlaceToNodePos_injective
            rw [anyPlaceToNodePos_nodePosToAnyPlace, hp]
            apply TreeKEM.NodePos.ext
            · simp [anyPlaceToNodePos, placeToNodePos]
            · simp [anyPlaceToNodePos, placeToNodePos, leafToLeafIndex]
          simp [hx, hleafKey]
        | succ m =>
          have hmd : m < d := by omega
          have hxne : nodePosToAnyPlace ⟨m + 1, off, hle, hoff⟩ ≠ ⟨sender⟩ := by
            intro hEq
            have := congrArg (fun y => (anyPlaceToNodePos y).level) hEq
            simp [anyPlaceToNodePos, placeToNodePos, nodePosToAnyPlace] at this
          simp only [hxne, ↓reduceIte, hkeyEq]
          have hstepM := (place_steps_getElem_aux sender m (by simpa using hmd)).1
          have hnodeM : (⟨(sender.steps[m]'(by rw [length_place_steps]; omega)).node⟩ : StdAnyPlace d) =
              nodePosToAnyPlace ⟨m + 1, off, hle, hoff⟩ := by
            apply anyPlaceToNodePos_injective
            rw [anyPlaceToNodePos_nodePosToAnyPlace, hstepM, hp]
            apply TreeKEM.NodePos.ext <;> simp
          have hmemPair : (sender.steps[m]'(by rw [length_place_steps]; omega),
              keys[m]'(by rw [hlen, length_place_steps]; omega)) ∈ (sender.steps.zip keys).reverse := by
            rw [List.mem_reverse]
            refine List.mem_iff_getElem.mpr ⟨m, by simp [hlen, length_place_steps]; omega, ?_⟩
            simp
          cases hfind : (sender.steps.zip keys).reverse.find?
              (fun q => decide ((⟨q.1.node⟩ : StdAnyPlace d) = nodePosToAnyPlace ⟨m + 1, off, hle, hoff⟩)) with
          | none =>
            exfalso
            have hall := List.find?_eq_none.mp hfind _ hmemPair
            simp [hnodeM] at hall
          | some q =>
            have hqMem := List.mem_of_find?_eq_some hfind
            have hqNode : (⟨q.1.node⟩ : StdAnyPlace d) = nodePosToAnyPlace ⟨m + 1, off, hle, hoff⟩ :=
              decide_eq_true_eq.mp (List.find?_some
                (p := fun (q : StdStep d × Standards.Rfc9420.HPKEPublicKey) =>
                  decide ((⟨q.1.node⟩ : StdAnyPlace d) = nodePosToAnyPlace ⟨m + 1, off, hle, hoff⟩))
                hfind)
            rw [List.mem_reverse] at hqMem
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hqMem
            have hjd : j < d := by simp [hlen, length_place_steps] at hj; omega
            have hq1 : q.1 = sender.steps[j]'(by rw [length_place_steps]; omega) := by
              simpa using congrArg Prod.fst hjEq.symm
            have hq2 : q.2 = keys[j]'(by rw [hlen, length_place_steps]; omega) := by
              simpa using congrArg Prod.snd hjEq.symm
            have hjEqM : j = m := by
              have h1 := (place_steps_getElem_aux sender j (by simpa using hjd)).1
              have hposJ : anyPlaceToNodePos ⟨q.1.node⟩ = ⟨m + 1, off, hle, hoff⟩ := by
                rw [hqNode, anyPlaceToNodePos_nodePosToAnyPlace]
              rw [hq1] at hposJ
              have := congrArg TreeKEM.NodePos.level (h1.symm.trans hposJ)
              simp at this
              omega
            subst hjEqM
            dsimp only
            rw [hq2, hnodeKeys j hmd]
      · have hite : (if (⟨lvl, off, hle, hoff⟩ : TreeKEM.NodePos d) =
              TreeKEM.directNode (leafToLeafIndex sender) lvl hle then
            TreeKEM.PublicTreeNode.mk (some (upd.pathPublicKeys lvl hle))
            else (stdTreeToPublic t).node ⟨lvl, off, hle, hoff⟩) =
            (stdTreeToPublic t).node ⟨lvl, off, hle, hoff⟩ := by split_ifs; rfl
        rw [hite]
        set p : TreeKEM.NodePos d := ⟨lvl, off, hle, hoff⟩
        have hxne : nodePosToAnyPlace p ≠ ⟨sender⟩ := by
          intro hEq
          apply hp
          have h1 := congrArg anyPlaceToNodePos hEq
          rw [anyPlaceToNodePos_nodePosToAnyPlace] at h1
          simp only [anyPlaceToNodePos, placeToNodePos_leaf] at h1
          have hlvl0 : lvl = 0 := congrArg TreeKEM.NodePos.level h1
          subst hlvl0
          simpa [p] using h1
        simp only [hxne, ↓reduceIte, hkeyEq]
        have hnotstep : ∀ s ∈ sender.steps, nodePosToAnyPlace p ≠ ⟨s.node⟩ := by
          intro s hs hEq
          apply hp
          have hmemTail : p ∈ (TreeKEM.directPath (leafToLeafIndex sender)).tail := by
            rw [← directPath_equiv_tail sender]
            exact List.mem_map.mpr ⟨⟨s.node⟩, List.mem_map.mpr ⟨s, hs, rfl⟩,
              by simpa using (congrArg anyPlaceToNodePos hEq).symm⟩
          have hmemFull := List.mem_of_mem_tail hmemTail
          simp only [TreeKEM.directPath, List.mem_ofFn] at hmemFull
          obtain ⟨i, hiEq⟩ := hmemFull
          have hlvlEq : (i : Nat) = lvl := congrArg TreeKEM.NodePos.level hiEq
          rw [← hiEq]
          apply TreeKEM.NodePos.ext <;> simp [hlvlEq]
        have hfindNone : (sender.steps.zip keys).reverse.find?
            (fun q => decide ((⟨q.1.node⟩ : StdAnyPlace d) = nodePosToAnyPlace p)) = none := by
          refine List.find?_eq_none.mpr fun q hq => ?_
          rw [List.mem_reverse] at hq
          have hs : q.1 ∈ sender.steps := (List.of_mem_zip hq).1
          simp [Ne.symm (hnotstep q.1 hs)]
        rw [hfindNone]
        unfold Standards.Rfc9420.Tree.blankDirectPath
        rw [encryption_key_foldl_blank]
        have hnotex : ¬ ∃ s ∈ sender.steps, nodePosToAnyPlace p = ⟨s.node⟩ := by
          rintro ⟨s, hs, hEq⟩; exact hnotstep s hs hEq
        simp [hnotex, stdTreeToPublic]

/-! ### 1.3 Instantiating `TreeKEMScheme` and `MLSSchedule` with `Standards.Rfc9420.Suite` -/

/-- Instantiate `TreeKEM.TreeKEMScheme` with RFC 9420 Section 7.4 `DeriveSecret` (`"path"`) and
`nodeKeyPair` (`DeriveSecret(·, "node")` followed by `KEM.DeriveKeyPair`). -/
def stdTreeKEMScheme (C : Standards.Rfc9420.Suite) :
    TreeKEM.TreeKEMScheme
      (Option Standards.Rfc9420.HPKEPublicKey)
      (Option C.KEM.PrivateKey)
      (Option Standards.Rfc9420.HPKECiphertext)
      (Option Standards.Bytes) where
  derivePathSecret s := do
    let bs ← s
    return (← Standards.Rfc9420.DeriveSecret C bs (stdAscii "path")).toList
  deriveKeyPair s :=
    (s >>= fun bs => (Standards.Rfc9420.nodeKeyPair C bs).map Prod.snd,
     s >>= fun bs => (Standards.Rfc9420.nodeKeyPair C bs).map Prod.fst)
  deriveCommitSecret s := do
    let bs ← s
    return (← Standards.Rfc9420.DeriveSecret C bs (stdAscii "path")).toList
  encryptPathSecret _ _ := pure none
  decryptPathSecret _ _ := none

/-- **Exact Path-Secret Chain Equivalence (RFC 9420 Section 7.4 / Figure 14):** when `p0` is
`DeriveSecret C s0 "path"`, `TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) (m + 1)` equals
`Standards.Rfc9420.path_secret C p0.toList m` for all `m : Nat`. -/
theorem pathSecretAt_equiv (C : Standards.Rfc9420.Suite) (s0 : Standards.Bytes) (p0 : C.Secret)
    (hp0 : Standards.Rfc9420.DeriveSecret C s0 (stdAscii "path") = some p0) (m : Nat) :
    TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) (m + 1) =
      Standards.Rfc9420.path_secret C p0.toList m := by
  induction m with
  | zero =>
    simp [TreeKEM.pathSecretAt, stdTreeKEMScheme, Standards.Rfc9420.path_secret, hp0]
  | succ m ih =>
    rw [TreeKEM.pathSecretAt, Function.iterate_succ_apply']
    change (stdTreeKEMScheme C).derivePathSecret
      (TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) (m + 1)) = _
    rw [ih, Standards.Rfc9420.path_secret]
    rfl

/-- **Exact Commit-Secret Equivalence (RFC 9420 Sections 7.4, 12.4.1):** on any tree where
`sender`'s filtered direct path has length `d`, `stdTreeKEMScheme.deriveCommitSecret` at level `d`
equals `Standards.Rfc9420.commit_secret C t sender (some p0)`. -/
theorem commitSecret_equiv {d : Nat} (C : Standards.Rfc9420.Suite) (t : StdTree d)
    (sender : StdLeaf d) (s0 : Standards.Bytes) (p0 : C.Secret)
    (hp0 : Standards.Rfc9420.DeriveSecret C s0 (stdAscii "path") = some p0)
    (hlen : (t.filteredDirectPath sender).length = d) :
    (stdTreeKEMScheme C).deriveCommitSecret (TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) d) =
      Standards.Rfc9420.commit_secret C t sender (some p0) := by
  have h1 : (stdTreeKEMScheme C).deriveCommitSecret
      (TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) d) =
      TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) (d + 1) := by
    symm
    rw [TreeKEM.pathSecretAt, Function.iterate_succ_apply']
    rfl
  rw [h1, pathSecretAt_equiv C s0 p0 hp0 d, Standards.Rfc9420.commit_secret, hlen]

/-- **Exact Node Key-Pair Equivalence (RFC 9420 Section 7.4):** at parent level `m + 1`,
`stdTreeKEMScheme.deriveKeyPair` matches `Standards.Rfc9420.nodeKeyPair`. -/
theorem nodeKeyPair_equiv (C : Standards.Rfc9420.Suite) (s0 : Standards.Bytes) (p0 : C.Secret)
    (hp0 : Standards.Rfc9420.DeriveSecret C s0 (stdAscii "path") = some p0) (m : Nat) :
    (stdTreeKEMScheme C).deriveKeyPair (TreeKEM.pathSecretAt (stdTreeKEMScheme C) (some s0) (m + 1)) =
      ((Standards.Rfc9420.path_secret C p0.toList m >>= Standards.Rfc9420.nodeKeyPair C).map Prod.snd,
       (Standards.Rfc9420.path_secret C p0.toList m >>= Standards.Rfc9420.nodeKeyPair C).map Prod.fst) := by
  rw [pathSecretAt_equiv C s0 p0 hp0 m]
  simp only [stdTreeKEMScheme]
  cases Standards.Rfc9420.path_secret C p0.toList m with
  | none => rfl
  | some bs =>
    cases Standards.Rfc9420.nodeKeyPair C bs <;> rfl

/-- Instantiate `MLS.MLSSchedule` with `Standards.Rfc9420` (for fixed `psk_secret`), storing
`Extract(init_secret, commit_secret)` in `extractJoiner` and composing `"joiner"` + `"epoch"`
expansion inside `extractEpoch`. -/
def stdMLSSchedule (C : Standards.Rfc9420.Suite) (psk_secret : Standards.Bytes) :
    MLS.MLSSchedule (Option Standards.Bytes) Standards.Rfc9420.GroupContext where
  extractJoiner init commit := do
    let i ← init
    let c ← commit
    return (← C.Extract i c).toList
  extractEpoch inter ctx := do
    let x ← inter
    let enc ← Standards.Rfc9420.write ctx
    let js ← Standards.Rfc9420.ExpandWithLabel C x (stdAscii "joiner") enc C.KDF.Nh
    return (← Standards.Rfc9420.epoch_secret C js.toList psk_secret ctx).toList
  deriveApplication es := do
    let e ← es
    return (← Standards.Rfc9420.DeriveSecret C e (stdAscii "encryption")).toList
  deriveConfirmation es := do
    let e ← es
    return (← Standards.Rfc9420.DeriveSecret C e (stdAscii "confirm")).toList
  deriveNextInit es := do
    let e ← es
    return (← Standards.Rfc9420.DeriveSecret C e (stdAscii "init")).toList

/-- **Exact MLS Epoch Secret Derivation Equivalence (RFC 9420 Section 8, Figure 22, Table 4):**
under `stdMLSSchedule`, `MLS.MLSSchedule.deriveEpoch` agrees identically with `Standards.Rfc9420`
on `epoch_secret`, `encryption_secret` (modeled as `applicationSecret`), `confirmation_key`, and
next `init_secret`. -/
theorem mlsSchedule_deriveEpoch_equiv (C : Standards.Rfc9420.Suite)
    (init commit psk : Standards.Bytes) (ctx : Standards.Rfc9420.GroupContext)
    (js es : C.Secret) (secs : Standards.Rfc9420.EpochSecrets C)
    (hjs : Standards.Rfc9420.joiner_secret C init commit ctx = some js)
    (hes : Standards.Rfc9420.epoch_secret C js.toList psk ctx = some es)
    (hsecs : Standards.Rfc9420.deriveSecrets C es = some secs) :
    let out := (stdMLSSchedule C psk).deriveEpoch (some init) (some commit) ctx
    out.epochSecret = some es.toList ∧
    out.applicationSecret = some secs.encryption_secret.toList ∧
    out.confirmationKey = some secs.confirmation_key.toList ∧
    out.nextInitSecret = some secs.init_secret.toList := by
  unfold Standards.Rfc9420.joiner_secret at hjs
  simp only [Bind.bind] at hjs
  obtain ⟨inter, hinter, hjs'⟩ := Option.bind_eq_some_iff.mp hjs
  obtain ⟨enc, henc, hexp⟩ := Option.bind_eq_some_iff.mp hjs'
  have hEpoch : ((stdMLSSchedule C psk).deriveEpoch (some init) (some commit) ctx).epochSecret =
      some es.toList := by
    simp only [MLS.MLSSchedule.deriveEpoch_epochSecret, stdMLSSchedule, Bind.bind, Pure.pure,
      Option.bind_some, hinter, henc]
    have hexp' : Standards.Rfc9420.ExpandWithLabel C inter.toList (stdAscii "joiner") enc C.KDF.Nh =
        some js := hexp
    simp [hexp', hes]
  unfold Standards.Rfc9420.deriveSecrets at hsecs
  simp only [Bind.bind, Pure.pure] at hsecs
  obtain ⟨s1, _, h1⟩ := Option.bind_eq_some_iff.mp hsecs
  obtain ⟨s2, hs2, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨s3, _, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨s4, _, h4⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨s5, hs5, h5⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨s6, _, h6⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨s7, _, h7⟩ := Option.bind_eq_some_iff.mp h6
  obtain ⟨s8, _, h8⟩ := Option.bind_eq_some_iff.mp h7
  obtain ⟨s9, hs9, h9⟩ := Option.bind_eq_some_iff.mp h8
  cases Option.some.inj h9
  refine ⟨hEpoch, ?_, ?_, ?_⟩
  · change (stdMLSSchedule C psk).deriveApplication
      (((stdMLSSchedule C psk).deriveEpoch (some init) (some commit) ctx).epochSecret) = _
    rw [hEpoch]
    have hs2' : Standards.Rfc9420.DeriveSecret C es.toList (stdAscii "encryption") = some s2 := hs2
    simp [stdMLSSchedule, hs2']
  · change (stdMLSSchedule C psk).deriveConfirmation
      (((stdMLSSchedule C psk).deriveEpoch (some init) (some commit) ctx).epochSecret) = _
    rw [hEpoch]
    have hs5' : Standards.Rfc9420.DeriveSecret C es.toList (stdAscii "confirm") = some s5 := hs5
    simp [stdMLSSchedule, hs5']
  · change (stdMLSSchedule C psk).deriveNextInit
      (((stdMLSSchedule C psk).deriveEpoch (some init) (some commit) ctx).epochSecret) = _
    rw [hEpoch]
    have hs9' : Standards.Rfc9420.DeriveSecret C es.toList (stdAscii "init") = some s9 := hs9
    simp [stdMLSSchedule, hs9']

/-! ### 1.4 Concrete RFC 9420 Divergence Witnesses -/

/-- **Structural Impossibility (RFC 9420 Section 8):** in `MLS.MLSSchedule`,
`extractJoiner : Key → Key → Key` omits `GroupContext`, so `joinerSecret` is unconditionally
identical across any two distinct contexts `ctx₁ ≠ ctx₂`. -/
theorem mlsSchedule_joinerSecret_independent_of_context {Key Context : Type}
    (sched : MLS.MLSSchedule Key Context) (init commit : Key) (ctx₁ ctx₂ : Context) :
    (sched.deriveEpoch init commit ctx₁).joinerSecret =
      (sched.deriveEpoch init commit ctx₂).joinerSecret := rfl

/-- **Concrete RFC 9420 Section 8 Witness (`joiner_secret` depends on `GroupContext`):** under
the mandatory-to-implement RFC 9420 Table 7 cipher suite
`MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519`, epoch 0 and epoch 1 produce distinct
`joiner_secret` values from the same `(init_secret, commit_secret)`. -/
theorem rfc9420_joiner_secret_depends_on_context :
    let C := Standards.Rfc9420.MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain
    let ctx₀ : Standards.Rfc9420.GroupContext :=
      { cipher_suite := C.value, group_id := [], epoch := 0,
        tree_hash := [], confirmed_transcript_hash := [], extensions := [] }
    let ctx₁ : Standards.Rfc9420.GroupContext := { ctx₀ with epoch := 1 }
    let z := (Standards.Rfc9420.zero C).toList
    (Standards.Rfc9420.joiner_secret C z z ctx₀).isSome = true ∧
    (Standards.Rfc9420.joiner_secret C z z ctx₁).isSome = true ∧
    Standards.Rfc9420.joiner_secret C z z ctx₀ ≠ Standards.Rfc9420.joiner_secret C z z ctx₁ := by
  decide +kernel

private def dummyCaps : Standards.Rfc9420.Capabilities := ⟨[1], [1], [], [], [1]⟩

private def dummyLeafNode (pk : Standards.Bytes) : Standards.Rfc9420.LeafNode :=
  { encryption_key := pk, signature_key := [], credential := ⟨.basic, []⟩,
    capabilities := dummyCaps, leaf_node_source := .update, select := (),
    extensions := [], signature := [] }

private def dummyKeyPackage (pk : Standards.Bytes) : Standards.Rfc9420.KeyPackage :=
  { version := 1, cipher_suite := 1, init_key := [0xFF],
    leaf_node := dummyLeafNode pk, extensions := [], signature := [] }

/-- **Concrete RFC 9420 Section 4.1.1 Divergence Witness (`unmerged_leaves` in `resolution`):**
a depth-1 tree whose populated root has `unmerged_leaves = [1]` has 2 nodes in
`Standards.Rfc9420.Tree.resolution`, whereas `TreeKEM.resolution` (lacking `unmerged_leaves`)
returns only the root (1 node). -/
theorem resolution_divergence_unmerged_leaves :
    let rootNode : Standards.Rfc9420.ParentNode :=
      { encryption_key := [0xAA], parent_hash := [], unmerged_leaves := [1] }
    let t : StdTree 1 :=
      .parent (some rootNode) (.leaf (some (dummyLeafNode [0x01]))) (.leaf (some (dummyLeafNode [0x02])))
    (t.resolution .root).length = 2 ∧
    (TreeKEM.resolution (stdTreeToPublic t) (TreeKEM.rootPos 1)).length = 1 := by
  decide

/-- **Concrete RFC 9420 Section 4.1.2 Divergence Witness (blank copath filtering):** on a depth-1
tree with leaf 0 populated and leaf 1 blank, `Standards.Rfc9420.Tree.filteredDirectPath` is empty
(length 0), whereas `TreeKEM.copath` has length 1 and `TreeKEM.directPath` has length 2. -/
theorem filteredDirectPath_divergence_blank_copath :
    let t : StdTree 1 :=
      .parent none (.leaf (some (dummyLeafNode [0x01]))) (.leaf none)
    let L0 : StdLeaf 1 := .left .root
    (t.filteredDirectPath L0).length = 0 ∧
    (TreeKEM.copath (leafToLeafIndex L0)).length = 1 ∧
    (TreeKEM.directPath (leafToLeafIndex L0)).length = 2 := by
  decide

/-- **Concrete RFC 9420 Section 12.1.1 Divergence Witness (`Add` blanking vs `unmerged_leaves`):**
adding a member into blank leaf 1 of a depth-1 tree with populated root keeps the root non-blank
(adding `1` to `unmerged_leaves`) in `Standards.Rfc9420.Add.apply`, whereas `TreeKEM.applyAddPublic`
blanks the root. -/
theorem add_divergence_blanking_vs_unmerged :
    let rootNode : Standards.Rfc9420.ParentNode :=
      { encryption_key := [0xAA], parent_hash := [], unmerged_leaves := [] }
    let t : StdTree 1 :=
      .parent (some rootNode) (.leaf (some (dummyLeafNode [0x01]))) (.leaf none)
    let addProp : Standards.Rfc9420.Add := ⟨dummyKeyPackage [0x02]⟩
    (∃ rt' idx, Standards.Rfc9420.Add.apply addProp ⟨t⟩ = some (rt', idx) ∧
      idx = 1 ∧
      (rt'.tree.encryption_key ⟨.root⟩) = some [0xAA]) ∧
    (TreeKEM.applyAddPublic (stdTreeToPublic t) ⟨1, by decide⟩ [0x02]).node (TreeKEM.rootPos 1) =
      TreeKEM.PublicTreeNode.blank := by
  constructor
  · refine ⟨_, 1, rfl, rfl, rfl⟩
  · decide

/-- **Concrete RFC 9420 Section 12.1.3 Witness (`truncateAll` depth reduction):** removing the sole
right-half member (leaf 1) of a depth-1 tree shrinks the `RatchetTree` depth from `1` to `0` in
`Standards.Rfc9420.Remove.apply`, whereas `TreeKEM.applyRemovePublic` preserves fixed height `1`. -/
theorem remove_truncate_depth_witness :
    let t : StdTree 1 :=
      .parent none (.leaf (some (dummyLeafNode [0x01]))) (.leaf (some (dummyLeafNode [0x02])))
    ∃ rt', Standards.Rfc9420.Remove.apply ⟨1⟩ ⟨t⟩ = some rt' ∧ rt'.d = 0 :=
  ⟨⟨.leaf (some (dummyLeafNode [0x01]))⟩, rfl, rfl⟩

/-! #### Non-Vacuity Witnesses for RFC 9420 Preconditions -/

/-- Non-vacuity witness for `resolution_equiv_of_noUnmerged`, `filteredDirectPath_equiv_of_nonempty`,
and `remove_preTruncate_equiv`. -/
example :
    ∃ (t : StdTree 1) (L : StdLeaf 1),
      NoUnmergedLeaves t ∧
      (∀ s ∈ L.steps, t.resolution s.copathChild ≠ []) ∧
      (t.resolution .root).map anyPlaceToNodePos =
        TreeKEM.resolution (stdTreeToPublic t) (placeToNodePos .root) ∧
      stdTreeToPublic ((t.setLeaf L none).blankDirectPath L) =
        TreeKEM.applyRemovePublic (stdTreeToPublic t) (leafToLeafIndex L) := by
  let t : StdTree 1 :=
    .parent none (.leaf (some (dummyLeafNode [0x01]))) (.leaf (some (dummyLeafNode [0x02])))
  let L : StdLeaf 1 := .left .root
  have hno : NoUnmergedLeaves t := by
    intro k P node hpar
    cases k with
    | zero =>
      cases P with
      | root => simp [t, Standards.Rfc9420.Tree.parentNode, Standards.Rfc9420.Tree.subtree] at hpar
      | left Q => have := place_level_le Q; omega
      | right Q => have := place_level_le Q; omega
    | succ k => have := place_level_le P; omega
  have hne : ∀ s ∈ L.steps, t.resolution s.copathChild ≠ [] := by
    intro s hs
    simp only [L, Standards.Rfc9420.Place.steps, List.mem_singleton] at hs
    subst hs
    decide
  exact ⟨t, L, hno, hne,
    resolution_equiv_of_noUnmerged t hno .root,
    remove_preTruncate_equiv t L⟩

/-- Non-vacuity witness for `pathSecretAt_equiv`, `commitSecret_equiv`, and
`mlsSchedule_deriveEpoch_equiv` on the mandatory-to-implement RFC 9420 Table 7 suite. -/
example :
    let C := Standards.Rfc9420.MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain
    let z := (Standards.Rfc9420.zero C).toList
    let ctx : Standards.Rfc9420.GroupContext :=
      { cipher_suite := C.value, group_id := [], epoch := 0,
        tree_hash := [], confirmed_transcript_hash := [], extensions := [] }
    ∃ p0 js es secs,
      Standards.Rfc9420.DeriveSecret C z (stdAscii "path") = some p0 ∧
      Standards.Rfc9420.joiner_secret C z z ctx = some js ∧
      Standards.Rfc9420.epoch_secret C js.toList z ctx = some es ∧
      Standards.Rfc9420.deriveSecrets C es = some secs := by
  let C := Standards.Rfc9420.MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain
  let z := (Standards.Rfc9420.zero C).toList
  let ctx : Standards.Rfc9420.GroupContext :=
    { cipher_suite := C.value, group_id := [], epoch := 0,
      tree_hash := [], confirmed_transcript_hash := [], extensions := [] }
  have hp0 : (Standards.Rfc9420.DeriveSecret C z (stdAscii "path")).isSome = true := by
    decide +kernel
  obtain ⟨p0, hp0Eq⟩ := Option.isSome_iff_exists.mp hp0
  have hjs : (Standards.Rfc9420.joiner_secret C z z ctx).isSome = true := by decide +kernel
  obtain ⟨js, hjsEq⟩ := Option.isSome_iff_exists.mp hjs
  have hes : (Standards.Rfc9420.epoch_secret C js.toList z ctx).isSome = true := by
    have : ((Standards.Rfc9420.joiner_secret C z z ctx).bind fun j =>
        Standards.Rfc9420.epoch_secret C j.toList z ctx).isSome = true := by decide +kernel
    simpa [hjsEq] using this
  obtain ⟨es, hesEq⟩ := Option.isSome_iff_exists.mp hes
  have hsecs : (Standards.Rfc9420.deriveSecrets C es).isSome = true := by
    have : (((Standards.Rfc9420.joiner_secret C z z ctx).bind fun j =>
        Standards.Rfc9420.epoch_secret C j.toList z ctx).bind
        (Standards.Rfc9420.deriveSecrets C)).isSome = true := by decide +kernel
    simpa [hjsEq, hesEq] using this
  obtain ⟨secs, hsecsEq⟩ := Option.isSome_iff_exists.mp hsecs
  exact ⟨p0, js, es, secs, hp0Eq, hjsEq, hesEq, hsecsEq⟩

end Rfc9420

/-! ============================================================================
    PART 2: RFC 7664 (Dragonfly Key Exchange / WPA3 SAE)
    ============================================================================ -/

section Rfc7664

/-! ### 2.1 Canonical Peer Ordering (`WPA3SAE.sortedMacPair` vs `Standards.Rfc7664.{max, min}`) -/

/-- Convert `List Cslib.Crypto.Byte` to `Standards.Bits` in MSB-first bit order per byte. -/
def bytesToStdBits (bs : List Byte) : Standards.Bits :=
  Standards.bitsOfBytesMsb (cslibBytesToStd bs)

theorem bytesToStdBits_injective : Function.Injective bytesToStdBits := by
  intro a b h
  exact cslibBytesToStd_injective (Standards.bitsOfBytesMsb_inj h)

private theorem list_lt_append_iff {α : Type} [LT α] {u v x y : List α} (hlen : u.length = v.length) :
    u ++ x < v ++ y ↔ u < v ∨ (u = v ∧ x < y) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append]
      change List.Lex (· < ·) (a :: (u ++ x)) (b :: (v ++ y)) ↔
        List.Lex (· < ·) (a :: u) (b :: v) ∨ (a :: u = b :: v ∧ List.Lex (· < ·) x y)
      constructor
      · intro h
        cases h with
        | rel hlt => exact Or.inl (List.Lex.rel hlt)
        | cons hrest =>
          rcases (ih hlen).mp hrest with huv | ⟨rfl, hxy⟩
          · exact Or.inl (List.Lex.cons huv)
          · exact Or.inr ⟨rfl, hxy⟩
      · rintro (h | ⟨hEq, hxy⟩)
        · cases h with
          | rel hlt => exact List.Lex.rel hlt
          | cons huv => exact List.Lex.cons ((ih hlen).mpr (Or.inl huv))
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
          exact List.Lex.cons ((ih hlen).mpr (Or.inr ⟨rfl, hxy⟩))

private theorem bitsMsb_succ {w : Nat} (x : BitVec (w + 1)) :
    (Standards.bitsMsb x).toList = x[w] :: (Standards.bitsMsb (x.setWidth w)).toList := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp [Standards.bitsMsb, Standards.bitsLsb]
    | succ i =>
      have hiw : i < w := by simp at hi1; omega
      simp only [List.getElem_cons_succ, Vector.getElem_toList, Standards.bitsMsb,
        Standards.bitsLsb, Vector.getElem_reverse, Vector.getElem_ofFn]
      change x.getLsbD (w + 1 - 1 - (i + 1)) = (x.setWidth w).getLsbD (w - 1 - i)
      simp only [BitVec.getLsbD_setWidth, show w - 1 - i < w by omega, decide_true, Bool.true_and]
      congr 1; omega

private theorem bitvec_toNat_succ {w : Nat} (x : BitVec (w + 1)) :
    x.toNat = x[w].toNat * 2 ^ w + (x.setWidth w).toNat := by
  have h1 : (x.setWidth w).toNat = x.toNat % 2 ^ w := by simp
  have h2 : x[w] = decide ((x.toNat / 2 ^ w) % 2 = 1) := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat / 2 ^ w < 2 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact x.isLt)
  rw [h1, h2]
  cases hq : x.toNat / 2 ^ w with
  | zero =>
    have := Nat.div_add_mod x.toNat (2 ^ w)
    simp [hq] at this ⊢; omega
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    have := Nat.div_add_mod x.toNat (2 ^ w)
    simp [hq] at this ⊢; omega

private theorem bitvec_lt_iff_bitsMsb_lt {w : Nat} (a b : BitVec w) :
    a.toNat < b.toNat ↔ (Standards.bitsMsb a).toList < (Standards.bitsMsb b).toList := by
  induction w with
  | zero =>
    have ha : a.toNat = 0 := by have := a.isLt; omega
    have hb : b.toNat = 0 := by have := b.isLt; omega
    have hla : (Standards.bitsMsb a).toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    have hlb : (Standards.bitsMsb b).toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    simp [ha, hb, hla, hlb]
  | succ w ih =>
    rw [bitsMsb_succ a, bitsMsb_succ b, bitvec_toNat_succ a, bitvec_toNat_succ b]
    have haLt : (a.setWidth w).toNat < 2 ^ w := (a.setWidth w).isLt
    have hbLt : (b.setWidth w).toNat < 2 ^ w := (b.setWidth w).isLt
    change _ ↔ List.Lex (· < ·) (a[w] :: (Standards.bitsMsb (a.setWidth w)).toList)
      (b[w] :: (Standards.bitsMsb (b.setWidth w)).toList)
    cases haw : a[w] <;> cases hbw : b[w]
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add, ih (a.setWidth w) (b.setWidth w)]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hlt => cases hlt
        | cons hrest => exact hrest
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact ⟨fun _ => List.Lex.rel (by decide), fun _ => by omega⟩
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      constructor
      · intro h; omega
      · intro h; cases h with
        | rel hlt => cases hlt
    · simp only [Bool.toNat_true, Nat.one_mul, Nat.add_lt_add_iff_left,
        ih (a.setWidth w) (b.setWidth w)]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hlt => cases hlt
        | cons hrest => exact hrest

private theorem byte_lt_iff_bitsMsb_lt (a b : Byte) :
    a < b ↔ (Standards.bitsMsb (cslibByteToStd a)).toList <
      (Standards.bitsMsb (cslibByteToStd b)).toList := by
  have h := bitvec_lt_iff_bitsMsb_lt (cslibByteToStd a) (cslibByteToStd b)
  rw [toNat_cslibByteToStd, toNat_cslibByteToStd] at h
  exact h

/-- Exact order bridge: `CPace.lexGreater a b = true` iff `bytesToStdBits b < bytesToStdBits a`
in Lean's lexicographic `List Bool` order (`false < true`). -/
theorem lexGreater_iff_bits_lt (a b : List Byte) :
    lexGreater a b = true ↔ bytesToStdBits b < bytesToStdBits a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexGreater, bytesToStdBits, Standards.bitsOfBytesMsb]
    | cons y ys =>
      simp only [lexGreater, Bool.false_eq_true, false_iff]
      intro hlt
      change List.Lex (· < ·) (bytesToStdBits (y :: ys)) [] at hlt
      generalize bytesToStdBits (y :: ys) = l at hlt
      cases hlt
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [lexGreater, true_iff]
      change List.Lex (· < ·) [] ((Standards.bitsMsb (cslibByteToStd x)).toList ++ bytesToStdBits xs)
      cases hbits : (Standards.bitsMsb (cslibByteToStd x)).toList with
      | nil =>
        have : (Standards.bitsMsb (cslibByteToStd x)).toList.length = 8 := by simp
        rw [hbits] at this; simp at this
      | cons hd tl =>
        exact List.Lex.nil
    | cons y ys =>
      simp only [lexGreater]
      have hlen : (Standards.bitsMsb (cslibByteToStd y)).toList.length =
          (Standards.bitsMsb (cslibByteToStd x)).toList.length := by simp
      have happ : bytesToStdBits (y :: ys) < bytesToStdBits (x :: xs) ↔
          (Standards.bitsMsb (cslibByteToStd y)).toList <
            (Standards.bitsMsb (cslibByteToStd x)).toList ∨
          ((Standards.bitsMsb (cslibByteToStd y)).toList =
            (Standards.bitsMsb (cslibByteToStd x)).toList ∧
            bytesToStdBits ys < bytesToStdBits xs) := by
        simpa [bytesToStdBits, Standards.bitsOfBytesMsb_cons] using
          list_lt_append_iff (x := bytesToStdBits ys) (y := bytesToStdBits xs) hlen
      rw [happ]
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · have hgt : x > y := hyx
        simp only [hgt, ↓reduceIte, true_iff]
        exact Or.inl ((byte_lt_iff_bitsMsb_lt y x).mp hyx)
      · have hngt : ¬ y > y := lt_irrefl y
        simp only [hngt, lt_self_iff_false, ↓reduceIte, ih ys, true_and, false_or]
      · have hngt : ¬ x > y := not_lt_of_gt hxy
        simp only [hngt, hxy, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (h | ⟨heq, _⟩)
        · exact absurd (lt_trans hxy ((byte_lt_iff_bitsMsb_lt y x).mpr h)) (lt_irrefl x)
        · have hxyEq : y = x := by
            have h1 : ([y] : List Byte) = [x] := bytesToStdBits_injective (by
              simpa [bytesToStdBits, Standards.bitsOfBytesMsb] using heq)
            exact (List.cons.inj h1).1
          exact lt_irrefl x (hxyEq ▸ hxy)

/-- **Exact Canonical Ordering Equivalence (RFC 7664 Section 1.2.1):** for all distinct peer
identities `macA ≠ macB`, `WPA3SAE.sortedMacPair macA macB` agrees identically with
`(Standards.Rfc7664.max, Standards.Rfc7664.min)`. -/
theorem sortedMacPair_equiv_of_ne {macA macB : List Byte} (hne : macA ≠ macB) :
    (bytesToStdBits (sortedMacPair macA macB).1, bytesToStdBits (sortedMacPair macA macB).2) =
      (Standards.Rfc7664.max (bytesToStdBits macA) (bytesToStdBits macB),
       Standards.Rfc7664.min (bytesToStdBits macA) (bytesToStdBits macB)) := by
  have hneBits : bytesToStdBits macA ≠ bytesToStdBits macB := fun h => hne (bytesToStdBits_injective h)
  unfold sortedMacPair Standards.Rfc7664.max Standards.Rfc7664.min
  simp only [hneBits, ↓reduceIte]
  rcases lexGreater_or_eq_or_symm macA macB with hAB | rfl | hBA
  · have hlt : ¬ (bytesToStdBits macA < bytesToStdBits macB) := by
      rw [← lexGreater_iff_bits_lt]
      simp [lexGreater_asymm hAB]
    simp [hAB, hlt]
  · exact absurd rfl hne
  · have hnotAB : lexGreater macA macB = false := lexGreater_asymm hBA
    have hlt : bytesToStdBits macA < bytesToStdBits macB := (lexGreater_iff_bits_lt macB macA).mp hBA
    simp [hnotAB, hlt]

/-- **Concrete RFC 7664 Section 1.2.1 Divergence Witness (`macA = macB`):** RFC 7664 Section 1.2.1
defines `max(a, a) = min(a, a) = 0`, whereas `WPA3SAE.sortedMacPair mac mac = (mac, mac)`
(matching `hostap` `sae_max_min_addr`). -/
theorem sortedMacPair_self_divergence :
    let mac : List Byte := [0x01]
    bytesToStdBits (sortedMacPair mac mac).1 ≠
      Standards.Rfc7664.max (bytesToStdBits mac) (bytesToStdBits mac) := by
  dsimp only
  intro h
  have hlen := congrArg List.length h
  simp [sortedMacPair, bytesToStdBits, Standards.Rfc7664.max] at hlen

/-! ### 2.2 Generic Group Homomorphism Bridge (`Standards.Rfc7664.Group` <-> `ZMod q`-Module) -/

/-- Structure witnessing that an additive `ZMod StdG.q`-module `G` embeds homomorphically into a
`Standards.Rfc7664.Group` `StdG` with matching wire serialization and non-identity validation. -/
structure DragonflyGroupHom (StdG : Standards.Rfc7664.Group) (G : Type)
    [DecidableEq G] [AddCommGroup G] [Module (ZMod StdG.q) G] where
  /-- Group embedding `G → StdG.Element`. -/
  ι : G → StdG.Element
  /-- Homomorphism on group operation (`+` <-> `element_op`). -/
  ι_add : ∀ x y : G, ι (x + y) = StdG.element_op (ι x) (ι y)
  /-- Homomorphism on group inverse (`-` <-> `inverse`). -/
  ι_neg : ∀ x : G, ι (-x) = StdG.inverse (ι x)
  /-- Homomorphism on scalar multiplication (`(n : ZMod q) • ·` <-> `scalar_op n`). -/
  ι_smul : ∀ (n : Nat) (x : G), ι ((n : ZMod StdG.q) • x) = StdG.scalar_op n (ι x)
  /-- Wire numbers serialization is injective on `G`. -/
  numbers_ι_inj : Function.Injective (fun x : G => StdG.numbers (ι x))
  /-- `StdG.validate` accepts non-identity embedded elements and rejects `0`. -/
  validate_ι_iff : ∀ x : G,
    StdG.validate (StdG.numbers (ι x)) = if x = 0 then none else some (ι x)

/-- Convert a `WPA3SAE.CommitMsg StdG.q G` into a `Standards.Rfc7664.Commit StdG`. -/
def commitToStd {StdG : Standards.Rfc7664.Group} {G : Type} [DecidableEq G] [AddCommGroup G]
    [Module (ZMod StdG.q) G] (hom : DragonflyGroupHom StdG G) (m : CommitMsg StdG.q G) :
    Standards.Rfc7664.Commit StdG :=
  { scalar := m.scalar.val, Element := StdG.numbers (hom.ι m.element) }

/-- Construct a `Standards.Rfc7664.Group` directly from any `DragonflyParams q G` (with
`F` returning `none` on the neutral element `0` and `some (os2ip (encodeShared x))` otherwise). -/
abbrev moduleToStdGroup (p q : Nat) [NeZero q] (G : Type) [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (params : DragonflyParams q G) : Standards.Rfc7664.Group where
  Element := G
  Numbers := List Byte
  p := p
  q := q
  scalar_op n x := (n : ZMod q) • x
  element_op x y := x + y
  inverse x := -x
  F x := if x = 0 then none else some (os2ip (params.encodeShared x))
  numbers := params.encode
  validate bs :=
    match params.decode bs with
    | none => none
    | some g => if g = 0 then none else some g

/-- Canonical `DragonflyGroupHom` for `moduleToStdGroup`. -/
def moduleToStdGroupHom (p q : Nat) [NeZero q] (G : Type) [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (params : DragonflyParams q G) :
    DragonflyGroupHom (moduleToStdGroup p q G params) G where
  ι := id
  ι_add _ _ := rfl
  ι_neg _ := rfl
  ι_smul _ _ := rfl
  numbers_ι_inj := encode_injective params
  validate_ι_iff x := by simp [moduleToStdGroup, params.decode_encode]

private theorem mod_nat_val (n q : Nat) [NeZero q] :
    (Standards.mod (n : Int) q).val = n % q := by
  unfold Standards.mod
  simp only [← Int.natCast_emod, Int.toNat_natCast]

/-- **Exact Commit Construction Equivalence (RFC 7664 Section 3.3):** whenever `random 0 = (r, m)`
with `(r.val + m.val) % StdG.q ≥ 2`, `Standards.Rfc7664.commit` produces the exact commit
corresponding to `WPA3SAE.commitFull pwe r m`. -/
theorem dragonfly_commit_equiv {StdG : Standards.Rfc7664.Group} {G : Type} [DecidableEq G]
    [AddCommGroup G] [Module (ZMod StdG.q) G] (hom : DragonflyGroupHom StdG G) (pwe : G)
    (r m : Standards.Rfc7664.Range StdG.q)
    (random : Nat → Standards.Rfc7664.Range StdG.q × Standards.Rfc7664.Range StdG.q)
    (hrand : random 0 = (r, m)) (hge2 : 2 ≤ (r.val + m.val) % StdG.q) :
    Standards.Rfc7664.commit StdG (hom.ι pwe) random 0 =
      some (r, commitToStd hom (commitFull pwe (r.val : ZMod StdG.q) (m.val : ZMod StdG.q))) := by
  rw [Standards.Rfc7664.commit]
  simp only [hrand]
  have hmod : (Standards.mod ((r.val : Int) + (m.val : Int)) StdG.q).val =
      (r.val + m.val) % StdG.q := by
    simpa [Int.natCast_add] using mod_nat_val (r.val + m.val) StdG.q
  have hnotlt : ¬ (Standards.mod ((r.val : Int) + (m.val : Int)) StdG.q).val < 2 := by
    rw [hmod]; omega
  simp only [hnotlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
  simp only [commitToStd, commitFull, hom.ι_neg, hom.ι_smul]
  have hval : ((r.val : ZMod StdG.q) + (m.val : ZMod StdG.q)).val = (r.val + m.val) % StdG.q := by
    rw [← Nat.cast_add, ZMod.val_natCast]
  rw [hmod, hval]

/-- **Exact Shared-Secret Group Algebra Equivalence (RFC 7664 Section 3.3):** unconditionally for
all `pwe`, `ownRand`, and `peer`, `WPA3SAE.deriveSharedGroup` embeds identically into
`Standards.Rfc7664.Group`'s `scalar_op (element_op Peer_Element (scalar_op peer.scalar PE))`. -/
theorem dragonfly_deriveSharedGroup_equiv {StdG : Standards.Rfc7664.Group} {G : Type} [DecidableEq G]
    [AddCommGroup G] [Module (ZMod StdG.q) G] (hom : DragonflyGroupHom StdG G)
    (pwe : G) (ownRand : Nat) (peer : CommitMsg StdG.q G) :
    hom.ι (deriveSharedGroup pwe (ownRand : ZMod StdG.q) peer) =
      StdG.scalar_op ownRand
        (StdG.element_op (hom.ι peer.element) (StdG.scalar_op peer.scalar.val (hom.ι pwe))) := by
  unfold deriveSharedGroup
  rw [← hom.ι_smul peer.scalar.val pwe, ZMod.natCast_zmod_val, ← hom.ι_add, ← hom.ι_smul]

/-- **Exact Validated Commit Processing Equivalence (RFC 7664 Section 3.3, ECC-style `F 0 = none`):**
for valid RFC 7664 peer scalar `1 < peer.scalar.val` (excluding `0` and `1`) and
`StdG.F (hom.ι 0) = none`, `Standards.Rfc7664.sharedSecret` equals
`(WPA3SAE.processCommitGroup pwe ownSec peer).map proj`. -/
theorem dragonfly_sharedSecret_equiv {StdG : Standards.Rfc7664.Group} {G : Type}
    [DecidableEq G] [AddCommGroup G] [Module (ZMod StdG.q) G]
    (hom : DragonflyGroupHom StdG G) (proj : G → Nat)
    (hF_zero : StdG.F (hom.ι 0) = none)
    (hF_nonzero : ∀ g : G, g ≠ 0 → StdG.F (hom.ι g) = some (proj g))
    (pwe : G) (ownSec : CommitSecrets StdG.q)
    (ownRand : Standards.Rfc7664.Range StdG.q) (hownRand : (ownSec.rand : ZMod StdG.q).val = ownRand.val)
    (peer : CommitMsg StdG.q G) (hpeerScalar : 1 < peer.scalar.val) :
    Standards.Rfc7664.sharedSecret StdG (hom.ι pwe) ownRand
        (commitToStd hom (commit pwe ownSec)) (commitToStd hom peer) =
      (processCommitGroup pwe ownSec peer).map proj := by
  unfold Standards.Rfc7664.sharedSecret processCommitGroup
  have hpeerScalarLt : peer.scalar.val < StdG.q := ZMod.val_lt peer.scalar
  have hpeerScalarNe0 : peer.scalar ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hpeerScalar; omega
  have hrefl_iff :
      ((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
       (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element) ↔
      peer = commit pwe ownSec := by
    constructor
    · rintro ⟨hs, he⟩
      cases peer with
      | mk ps pe =>
        have hps : ps = (commit pwe ownSec).scalar :=
          (ZMod.val_injective StdG.q hs).symm
        have hpe : pe = (commit pwe ownSec).element :=
          (hom.numbers_ι_inj he).symm
        simp [hps, hpe]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases hrefl : peer = commit pwe ownSec
  · have hguard : (guard (¬((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
        (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element)) : Option Unit) =
        none := by
      unfold guard; simp [hrefl_iff.mpr hrefl, failure]
    change (Option.bind (guard _) _) = _
    rw [hguard]
    simp [hrefl]
  · have hguard1 : (guard (¬((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
        (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element)) : Option Unit) =
        some () := by
      unfold guard; simp [hrefl_iff, hrefl]
    have hguard2 : (guard (1 < (commitToStd hom peer).scalar ∧ (commitToStd hom peer).scalar < StdG.q) :
        Option Unit) = some () := by
      unfold guard; simp [commitToStd, hpeerScalar, hpeerScalarLt]
    simp only [Bind.bind, hguard1, hguard2, Option.bind_some, hrefl, hpeerScalarNe0, false_or]
    change (StdG.validate (StdG.numbers (hom.ι peer.element))).bind
      (fun pe => StdG.F (StdG.scalar_op ownRand.val
        (StdG.element_op pe (StdG.scalar_op peer.scalar.val (hom.ι pwe))))) = _
    rw [hom.validate_ι_iff peer.element]
    by_cases he0 : peer.element = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte, Option.bind_some]
      have hrandCast : (ownRand.val : ZMod StdG.q) = (ownSec.rand : ZMod StdG.q) := by
        rw [← hownRand, ZMod.natCast_zmod_val]
      have hshared :
          StdG.scalar_op ownRand.val
            (StdG.element_op (hom.ι peer.element) (StdG.scalar_op peer.scalar.val (hom.ι pwe))) =
          hom.ι (deriveSharedGroup pwe ownSec.rand peer) := by
        rw [← hrandCast, dragonfly_deriveSharedGroup_equiv hom pwe ownRand.val peer]
      rw [hshared]
      by_cases hk0 : deriveSharedGroup pwe ownSec.rand peer = 0
      · simp [hk0, hF_zero]
      · simp [hk0, hF_nonzero _ hk0]

/-- **Exact Validated Commit Processing Equivalence when Shared Secret is Non-Neutral (covers FFC):**
even when `StdG.F (hom.ι 0) ≠ none` (as in `Standards.Rfc7664.FFC`, where `F 1 = some 1`), both
specs agree identically whenever `deriveSharedGroup pwe ownSec.rand peer ≠ 0`. -/
theorem dragonfly_sharedSecret_equiv_of_ne_zero {StdG : Standards.Rfc7664.Group} {G : Type}
    [DecidableEq G] [AddCommGroup G] [Module (ZMod StdG.q) G]
    (hom : DragonflyGroupHom StdG G) (proj : G → Nat)
    (hF_nonzero : ∀ g : G, g ≠ 0 → StdG.F (hom.ι g) = some (proj g))
    (pwe : G) (ownSec : CommitSecrets StdG.q)
    (ownRand : Standards.Rfc7664.Range StdG.q) (hownRand : (ownSec.rand : ZMod StdG.q).val = ownRand.val)
    (peer : CommitMsg StdG.q G) (hpeerScalar : 1 < peer.scalar.val)
    (hkne : deriveSharedGroup pwe ownSec.rand peer ≠ 0) :
    Standards.Rfc7664.sharedSecret StdG (hom.ι pwe) ownRand
        (commitToStd hom (commit pwe ownSec)) (commitToStd hom peer) =
      (processCommitGroup pwe ownSec peer).map proj := by
  unfold Standards.Rfc7664.sharedSecret processCommitGroup
  have hpeerScalarLt : peer.scalar.val < StdG.q := ZMod.val_lt peer.scalar
  have hpeerScalarNe0 : peer.scalar ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hpeerScalar; omega
  have hrefl_iff :
      ((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
       (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element) ↔
      peer = commit pwe ownSec := by
    constructor
    · rintro ⟨hs, he⟩
      cases peer with
      | mk ps pe =>
        exact congrArg₂ CommitMsg.mk (ZMod.val_injective StdG.q hs).symm (hom.numbers_ι_inj he).symm
    · rintro rfl; exact ⟨rfl, rfl⟩
  by_cases hrefl : peer = commit pwe ownSec
  · have hguard : (guard (¬((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
        (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element)) : Option Unit) =
        none := by
      unfold guard; simp [hrefl_iff.mpr hrefl, failure]
    change (Option.bind (guard _) _) = _
    rw [hguard]
    simp [hrefl]
  · have hguard1 : (guard (¬((commitToStd hom (commit pwe ownSec)).scalar = (commitToStd hom peer).scalar ∧
        (commitToStd hom (commit pwe ownSec)).Element = (commitToStd hom peer).Element)) : Option Unit) =
        some () := by
      unfold guard; simp [hrefl_iff, hrefl]
    have hguard2 : (guard (1 < (commitToStd hom peer).scalar ∧ (commitToStd hom peer).scalar < StdG.q) :
        Option Unit) = some () := by
      unfold guard; simp [commitToStd, hpeerScalar, hpeerScalarLt]
    simp only [Bind.bind, hguard1, hguard2, Option.bind_some, hrefl, hpeerScalarNe0, false_or]
    change (StdG.validate (StdG.numbers (hom.ι peer.element))).bind
      (fun pe => StdG.F (StdG.scalar_op ownRand.val
        (StdG.element_op pe (StdG.scalar_op peer.scalar.val (hom.ι pwe))))) = _
    rw [hom.validate_ι_iff peer.element]
    by_cases he0 : peer.element = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte, Option.bind_some, hkne]
      have hrandCast : (ownRand.val : ZMod StdG.q) = (ownSec.rand : ZMod StdG.q) := by
        rw [← hownRand, ZMod.natCast_zmod_val]
      have hshared :
          StdG.scalar_op ownRand.val
            (StdG.element_op (hom.ι peer.element) (StdG.scalar_op peer.scalar.val (hom.ι pwe))) =
          hom.ι (deriveSharedGroup pwe ownSec.rand peer) := by
        rw [← hrandCast, dragonfly_deriveSharedGroup_equiv hom pwe ownRand.val peer]
      rw [hshared, hF_nonzero _ hkne]
      rfl

/-- **Exact Wire-Level Commit Processing Equivalence (RFC 7664 Section 3.3):** on
`moduleToStdGroup` with a canonical decoder (`params.decode bs = some g → bs = params.encode g`),
`Standards.Rfc7664.sharedSecret` equals `(WPA3SAE.processCommitWire params pwe ownSec wirePeer).map os2ip`
under `1 < wirePeer.scalar.val` (including malformed-wire `decode = none`). -/
theorem dragonfly_processCommitWire_equiv (p q : Nat) [NeZero q] {G : Type} [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G] (params : DragonflyParams q G)
    (hcanon : ∀ bs g, params.decode bs = some g → bs = params.encode g)
    (pwe : G) (ownSec : CommitSecrets q)
    (ownRand : Standards.Rfc7664.Range q) (hownRand : (ownSec.rand : ZMod q).val = ownRand.val)
    (wirePeer : WireCommitMsg q) (hpeerScalar : 1 < wirePeer.scalar.val) :
    let StdG := moduleToStdGroup p q G params
    Standards.Rfc7664.sharedSecret StdG pwe ownRand
        ⟨(commit pwe ownSec).scalar.val, params.encode (commit pwe ownSec).element⟩
        ⟨wirePeer.scalar.val, wirePeer.elementBytes⟩ =
      (processCommitWire params pwe ownSec wirePeer).map os2ip := by
  intro StdG
  unfold processCommitWire
  cases hdec : params.decode wirePeer.elementBytes with
  | none =>
    unfold Standards.Rfc7664.sharedSecret
    simp only [Bind.bind, Option.map_none]
    by_cases h1 : ¬((commit pwe ownSec).scalar.val = wirePeer.scalar.val ∧
        params.encode (commit pwe ownSec).element = wirePeer.elementBytes)
    · have hg1 : (guard (¬((commit pwe ownSec).scalar.val = wirePeer.scalar.val ∧
          params.encode (commit pwe ownSec).element = wirePeer.elementBytes)) : Option Unit) =
          some () := by unfold guard; simp [h1]
      have hg2 : (guard (1 < wirePeer.scalar.val ∧ wirePeer.scalar.val < StdG.q) : Option Unit) =
          some () := by unfold guard; simp [StdG, hpeerScalar, ZMod.val_lt]
      change (Option.bind (guard _) _) = none
      rw [hg1, Option.bind_some, hg2, Option.bind_some]
      simp [StdG, moduleToStdGroup, hdec]
    · have hg1 : (guard (¬((commit pwe ownSec).scalar.val = wirePeer.scalar.val ∧
          params.encode (commit pwe ownSec).element = wirePeer.elementBytes)) : Option Unit) =
          none := by unfold guard; simp [h1, failure]
      change (Option.bind (guard _) _) = none
      rw [hg1, Option.bind_none]
  | some elem =>
    have henc : wirePeer.elementBytes = params.encode elem := hcanon _ _ hdec
    rw [henc, Option.map_map]
    exact dragonfly_sharedSecret_equiv (moduleToStdGroupHom p q G params)
      (fun g => os2ip (params.encodeShared g))
      (by simp [moduleToStdGroupHom, moduleToStdGroup])
      (fun g hg => by simp [moduleToStdGroupHom, moduleToStdGroup, hg])
      pwe ownSec ownRand hownRand ⟨wirePeer.scalar, elem⟩ hpeerScalar

/-! ### 2.3 Concrete Verified Instantiations on `Standards.Rfc7664.ECC` and `Standards.Rfc7664.FFC` -/

/-- Concrete RFC 7664 Section 2.1 ECC domain: `y^2 = x^3 + 3` over `GF 7`, prime order `q = 13`,
cofactor `h = 1`, base point `(1, 2)`. Has zero points with `x = 0` or `y = 0`. -/
def eccDomain7 : Standards.Domain (.prime 7) where
  a := 0
  b := 3
  G := (1, 2)
  n := 13
  h := 1

/-- Concrete RFC 7664 Section 2.2 FFC domain: prime `p = 23`, prime subgroup order `q = 11`,
generator `g = 2` (`2^11 = 2048 ≡ 1 mod 23`). -/
def ffcDomain23 : Standards.Rfc7664.FFCDomain 23 where
  G := Standards.GF.ofNat 23 2
  q := 11

/-- Concrete `Standards.Rfc7664.ECC` group on `eccDomain7`. -/
abbrev eccGroup7 : Standards.Rfc7664.Group := Standards.Rfc7664.ECC eccDomain7 (by decide)

/-- Concrete `Standards.Rfc7664.FFC` group on `ffcDomain23`. -/
abbrev ffcGroup23 : Standards.Rfc7664.Group := Standards.Rfc7664.FFC ffcDomain23

private instance : Module (ZMod eccGroup7.q) (ZMod 13) :=
  inferInstanceAs (Module (ZMod 13) (ZMod 13))

private instance : Module (ZMod ffcGroup23.q) (ZMod 11) :=
  inferInstanceAs (Module (ZMod 11) (ZMod 11))

private theorem ecc7_mul_mod13 (k : Nat) (x : ZMod 13) :
    eccDomain7.mul k (eccDomain7.mul x.val (some eccDomain7.G)) =
      eccDomain7.mul ((k % 13) * x.val % 13) (some eccDomain7.G) := by
  have hadd : ∀ (a b : Fin 13),
      eccDomain7.add (eccDomain7.mul a.val (some eccDomain7.G))
        (eccDomain7.mul b.val (some eccDomain7.G)) =
      eccDomain7.mul ((a.val + b.val) % 13) (some eccDomain7.G) := by
    decide +kernel
  have hmul_step : ∀ (n : Nat) (a : Fin 13),
      eccDomain7.mul n (eccDomain7.mul a.val (some eccDomain7.G)) =
        eccDomain7.mul ((n % 13) * a.val % 13) (some eccDomain7.G) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a
      by_cases h0 : n = 0
      · subst h0; revert a; decide +kernel
      · rw [Standards.Curve.mul, Standards.iterate]
        simp only [h0, ↓reduceIte]
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have ih' := ih (n / 2) hlt a
        change (let y := eccDomain7.mul (n / 2) (eccDomain7.mul a.val (some eccDomain7.G))
          if n % 2 = 0 then eccDomain7.add y y else eccDomain7.add (eccDomain7.add y y)
            (eccDomain7.mul a.val (some eccDomain7.G))) = _
        dsimp only
        rw [ih']
        set r : Fin 13 := ⟨(n / 2 % 13) * a.val % 13, Nat.mod_lt _ (by decide)⟩
        by_cases heven : n % 2 = 0
        · simp only [heven, ↓reduceIte]
          rw [hadd r r]
          congr 1
          rw [← ZMod.val_natCast (n := 13), ← ZMod.val_natCast (n := 13)]
          congr 1
          have hn : (n : ZMod 13) = 2 * (n / 2 : Nat) := by
            conv_lhs => rw [show n = 2 * (n / 2) by omega]
            push_cast; rfl
          simp only [r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hn]
          ring
        · simp only [heven, ↓reduceIte]
          rw [hadd r r]
          set r2 : Fin 13 := ⟨(r.val + r.val) % 13, Nat.mod_lt _ (by decide)⟩
          rw [hadd r2 a]
          congr 1
          rw [← ZMod.val_natCast (n := 13), ← ZMod.val_natCast (n := 13)]
          congr 1
          have hn : (n : ZMod 13) = 2 * (n / 2 : Nat) + 1 := by
            conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
            push_cast; rfl
          simp only [r2, r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hn]
          ring
  exact hmul_step k x

/-- Verified `DragonflyGroupHom` instantiating `Standards.Rfc7664.ECC eccDomain7` with `G = ZMod 13`. -/
def eccHom7 : DragonflyGroupHom eccGroup7 (ZMod 13) where
  ι k := eccDomain7.mul k.val (some eccDomain7.G)
  ι_add := by
    intro x y; revert x y
    dsimp [eccGroup7, Standards.Rfc7664.ECC]
    decide +kernel
  ι_neg := by
    intro x; revert x
    dsimp [eccGroup7, Standards.Rfc7664.ECC]
    decide +kernel
  ι_smul n x := by
    change eccDomain7.mul ((n : ZMod 13) * x).val (some eccDomain7.G) =
      eccDomain7.mul n (eccDomain7.mul x.val (some eccDomain7.G))
    rw [ecc7_mul_mod13 n x]
    rfl
  numbers_ι_inj := by
    intro x y h; revert x y h
    dsimp [eccGroup7, Standards.Rfc7664.ECC]
    decide +kernel
  validate_ι_iff := by
    intro x; revert x
    dsimp [eccGroup7, Standards.Rfc7664.ECC]
    decide +kernel

private theorem ffc23_pow_mod11 (k : Nat) (x : ZMod 11) :
    ((Standards.GF.ofNat 23 2) ^ x.val) ^ k =
      (Standards.GF.ofNat 23 2) ^ ((k % 11) * x.val % 11) := by
  have hmul : ∀ (a b : Fin 11),
      (Standards.GF.ofNat 23 2) ^ a.val * (Standards.GF.ofNat 23 2) ^ b.val =
        (Standards.GF.ofNat 23 2) ^ ((a.val + b.val) % 11) := by
    decide +kernel
  have hpow : ∀ (n : Nat) (a : Fin 11),
      ((Standards.GF.ofNat 23 2) ^ a.val) ^ n =
        (Standards.GF.ofNat 23 2) ^ ((n % 11) * a.val % 11) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a
      by_cases h0 : n = 0
      · subst h0; revert a; decide +kernel
      · change Standards.iterate (· * ·) 1 ((Standards.GF.ofNat 23 2) ^ a.val) n = _
        rw [Standards.iterate]
        simp only [h0, ↓reduceIte]
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have ih' := ih (n / 2) hlt a
        change (let y := ((Standards.GF.ofNat 23 2) ^ a.val) ^ (n / 2)
          if n % 2 = 0 then y * y else y * y * (Standards.GF.ofNat 23 2) ^ a.val) = _
        dsimp only
        rw [ih']
        set r : Fin 11 := ⟨(n / 2 % 11) * a.val % 11, Nat.mod_lt _ (by decide)⟩
        by_cases heven : n % 2 = 0
        · simp only [heven, ↓reduceIte]
          rw [hmul r r]
          congr 1
          rw [← ZMod.val_natCast (n := 11), ← ZMod.val_natCast (n := 11)]
          congr 1
          have hn : (n : ZMod 11) = 2 * (n / 2 : Nat) := by
            conv_lhs => rw [show n = 2 * (n / 2) by omega]
            push_cast; rfl
          simp only [r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hn]
          ring
        · simp only [heven, ↓reduceIte]
          rw [hmul r r]
          set r2 : Fin 11 := ⟨(r.val + r.val) % 11, Nat.mod_lt _ (by decide)⟩
          rw [hmul r2 a]
          congr 1
          rw [← ZMod.val_natCast (n := 11), ← ZMod.val_natCast (n := 11)]
          congr 1
          have hn : (n : ZMod 11) = 2 * (n / 2 : Nat) + 1 := by
            conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
            push_cast; rfl
          simp only [r2, r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hn]
          ring
  exact hpow k x

/-- Verified `DragonflyGroupHom` instantiating `Standards.Rfc7664.FFC ffcDomain23` with `G = ZMod 11`. -/
def ffcHom23 : DragonflyGroupHom ffcGroup23 (ZMod 11) where
  ι k := (Standards.GF.ofNat 23 2) ^ k.val
  ι_add := by
    intro x y; revert x y
    dsimp [ffcGroup23, Standards.Rfc7664.FFC]
    decide +kernel
  ι_neg := by
    intro x; revert x
    dsimp [ffcGroup23, Standards.Rfc7664.FFC]
    decide +kernel
  ι_smul n x := by
    change (Standards.GF.ofNat 23 2) ^ ((n : ZMod 11) * x).val =
      ((Standards.GF.ofNat 23 2) ^ x.val) ^ n
    rw [ffc23_pow_mod11 n x]
    rfl
  numbers_ι_inj := by
    intro x y h; revert x y h
    dsimp [ffcGroup23, Standards.Rfc7664.FFC]
    decide +kernel
  validate_ι_iff := by
    intro x; revert x
    dsimp [ffcGroup23, Standards.Rfc7664.FFC]
    decide +kernel

/-- **Concrete ECC End-to-End Equivalence (RFC 7664 Sections 2.1, 3.3):** on `eccDomain7`,
`Standards.Rfc7664.sharedSecret` equals `(WPA3SAE.processCommitGroup ...).map proj` for ALL
`pwe`, valid `ownSec`, and `peer` with `1 < peer.scalar.val`. -/
theorem dragonfly_ecc7_sharedSecret_equiv (pwe : ZMod 13) (ownSec : CommitSecrets 13)
    (ownRand : Standards.Rfc7664.Range 13) (hownRand : (ownSec.rand : ZMod 13).val = ownRand.val)
    (peer : CommitMsg 13 (ZMod 13)) (hpeerScalar : 1 < peer.scalar.val) :
    Standards.Rfc7664.sharedSecret eccGroup7 (eccHom7.ι pwe) ownRand
        (commitToStd eccHom7 (commit pwe ownSec)) (commitToStd eccHom7 peer) =
      (processCommitGroup pwe ownSec peer).map
        (fun g => ((eccHom7.ι g).map fun (x, _) => x.val).getD 0) :=
  dragonfly_sharedSecret_equiv eccHom7
    (fun g => ((eccHom7.ι g).map fun (x, _) => x.val).getD 0)
    (by decide +kernel)
    (by decide +kernel)
    pwe ownSec ownRand hownRand peer hpeerScalar

/-- **Concrete FFC Equivalence on Non-Neutral Shared Secrets (RFC 7664 Sections 2.2, 3.3):** on
`ffcDomain23`, `Standards.Rfc7664.sharedSecret` equals `(WPA3SAE.processCommitGroup ...).map proj`
whenever `1 < peer.scalar.val` and `deriveSharedGroup pwe ownSec.rand peer ≠ 0`. -/
theorem dragonfly_ffc23_sharedSecret_equiv (pwe : ZMod 11) (ownSec : CommitSecrets 11)
    (ownRand : Standards.Rfc7664.Range 11) (hownRand : (ownSec.rand : ZMod 11).val = ownRand.val)
    (peer : CommitMsg 11 (ZMod 11)) (hpeerScalar : 1 < peer.scalar.val)
    (hkne : deriveSharedGroup pwe ownSec.rand peer ≠ 0) :
    Standards.Rfc7664.sharedSecret ffcGroup23 (ffcHom23.ι pwe) ownRand
        (commitToStd ffcHom23 (commit pwe ownSec)) (commitToStd ffcHom23 peer) =
      (processCommitGroup pwe ownSec peer).map (fun g => (ffcHom23.ι g).val) :=
  dragonfly_sharedSecret_equiv_of_ne_zero ffcHom23
    (fun g => (ffcHom23.ι g).val)
    (fun _ _ => rfl)
    pwe ownSec ownRand hownRand peer hpeerScalar hkne

/-! ### 2.4 Confirm Verification Structure (`WPA3SAE.saeVerifyConfirm` vs `Standards.Rfc7664.accept`) -/

/-- **Structural Confirm-Verification Equivalence (RFC 7664 Section 3.4):** when `ks.confirmMac`
and `saeConfirmInput` agree with `Standards.Rfc7664.confirm` (for peer perspective),
`WPA3SAE.saeVerifyConfirm = true` if and only if `Standards.Rfc7664.accept` succeeds. -/
theorem dragonfly_confirm_verify_equiv {StdG : Standards.Rfc7664.Group} {G : Type} [DecidableEq G]
    [AddCommGroup G] [Module (ZMod StdG.q) G]
    (hom : DragonflyGroupHom StdG G) (p : DragonflyParams StdG.q G)
    {bKck bPmk bKek bConfirm : Nat} (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (f : Standards.Rfc7664.Functions) (e : Standards.Rfc7664.Encodings StdG)
    (variant : SAEVariant) (ctx : SAESessionCtx) (ss : Nat)
    (ownMsg peerMsg : CommitMsg StdG.q G) (peerSc : Nat)
    (peerId : Standards.Bits)
    (kck : Cslib.BitString bKck) (received : Cslib.BitString bConfirm)
    (hconfirm :
      List.ofFn (saeMakeConfirm p ks variant ctx.peerCtx kck peerSc peerMsg ownMsg) =
        (Standards.Rfc7664.confirm f e (Standards.Rfc7664.subkeys f e ss).1.toList
          (commitToStd hom peerMsg) (commitToStd hom ownMsg) peerId).toList) :
    saeVerifyConfirm p ks variant ctx kck peerSc ownMsg peerMsg received = true ↔
      (Standards.Rfc7664.accept f e ss (commitToStd hom ownMsg) (commitToStd hom peerMsg)
        peerId (List.ofFn received)).isSome = true := by
  unfold saeVerifyConfirm Standards.Rfc7664.accept
  simp only [decide_eq_true_eq, Bind.bind, Pure.pure]
  rw [← hconfirm]
  have hinj : ∀ a b : Cslib.BitString bConfirm, List.ofFn a = List.ofFn b ↔ a = b := fun a b => by
    constructor
    · intro h
      funext i
      have hi := congrArg (fun l : List Bool => l[i.val]?) h
      simpa using hi
    · rintro rfl; rfl
  by_cases heq : received = saeMakeConfirm p ks variant ctx.peerCtx kck peerSc peerMsg ownMsg
  · simp [heq]
  · have hneList : List.ofFn received ≠
        List.ofFn (saeMakeConfirm p ks variant ctx.peerCtx kck peerSc peerMsg ownMsg) :=
      mt (hinj _ _).mp heq
    simp [heq, hneList]

/-! ### 2.5 Concrete RFC 7664 Divergence Witnesses -/

/-- **Concrete RFC 7664 Section 3.3 Divergence Witness (`peer.scalar = 1`):**
on `Standards.Rfc7664.ECC eccDomain7` (`q = 13`), receiving `peer = ⟨1, 1⟩` is rejected (`none`)
by `Standards.Rfc7664.sharedSecret` (`1 < peer.scalar` fails), whereas `WPA3SAE.processCommitGroup`
accepts it and returns `some 4`. -/
theorem dragonfly_divergence_peer_scalar_one :
    let ownSec : CommitSecrets 13 := ⟨Units.mkOfMulEqOne 2 7 (by decide),
      Units.mkOfMulEqOne 3 9 (by decide)⟩
    let ownRand : Standards.Rfc7664.Range 13 := ⟨2, by decide⟩
    let peer : CommitMsg 13 (ZMod 13) := ⟨1, 1⟩
    Standards.Rfc7664.sharedSecret eccGroup7 (eccHom7.ι 1) ownRand
        (commitToStd eccHom7 (commit (1 : ZMod 13) ownSec)) (commitToStd eccHom7 peer) = none ∧
    processCommitGroup (1 : ZMod 13) ownSec peer = some 4 := by
  decide

/-- **Concrete RFC 7664 Section 3.3 Divergence Witness (`scalar < 2` sampling):**
for `q = 13`, `r = 5`, `m = 9`, `(5 + 9) % 13 = 1 < 2`: `WPA3SAE.commit` emits `scalar = 1`,
whereas `Standards.Rfc7664.commit` discards `(5, 9)` and retries at index `1` (`(2, 3) ↦ scalar = 5`). -/
theorem dragonfly_divergence_commit_scalar_lt_two :
    let sec0 : CommitSecrets 13 := ⟨Units.mkOfMulEqOne 5 8 (by decide),
      Units.mkOfMulEqOne 9 3 (by decide)⟩
    let random : Nat → Standards.Rfc7664.Range eccGroup7.q × Standards.Rfc7664.Range eccGroup7.q :=
      fun i => if i = 0 then (⟨5, by decide⟩, ⟨9, by decide⟩) else (⟨2, by decide⟩, ⟨3, by decide⟩)
    (commit (1 : ZMod 13) sec0).scalar = 1 ∧
    (Standards.Rfc7664.commit eccGroup7 (eccHom7.ι 1) random 0).map
        (fun p => p.2.scalar) = some 5 := by
  dsimp only
  refine ⟨by decide, ?_⟩
  rw [Standards.Rfc7664.commit]
  simp only [↓reduceIte]
  rw [Standards.Rfc7664.commit]
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  decide

/-- **Concrete RFC 7664 Section 3.3 FFC Neutral-Secret Divergence Witness (`K = 1`):** on
`Standards.Rfc7664.FFC ffcDomain23`, receiving valid adversarial commit `peer = ⟨2, 9⟩` (`9 = -2`
in `ZMod 11`, so `Peer_Element * PE^2 = 1`) yields `some 1` in `Standards.Rfc7664.sharedSecret`
(since RFC 7664 Section 3.3 does not state an identity-abort rule for FFC), whereas
`WPA3SAE.processCommitGroup` aborts with `none`. -/
theorem dragonfly_divergence_ffc_identity_secret :
    let ownSec : CommitSecrets 11 := ⟨Units.mkOfMulEqOne 2 6 (by decide),
      Units.mkOfMulEqOne 3 4 (by decide)⟩
    let ownRand : Standards.Rfc7664.Range 11 := ⟨2, by decide⟩
    let peer : CommitMsg 11 (ZMod 11) := ⟨2, 9⟩
    Standards.Rfc7664.sharedSecret ffcGroup23 (ffcHom23.ι 1) ownRand
        (commitToStd ffcHom23 (commit (1 : ZMod 11) ownSec)) (commitToStd ffcHom23 peer) = some 1 ∧
    processCommitGroup (1 : ZMod 11) ownSec peer = none := by
  decide +kernel

/-- **Concrete IEEE 802.11 `.sae` vs RFC 7664 Section 3.4 Confirm Witness:** `WPA3SAE.saeConfirmInput`
in `.sae` mode is invariant under changing `ctx.ownMac`, whereas RFC 7664 Section 3.4 includes
`<sender-id>` in `Standards.Rfc7664.confirm`. -/
theorem sae_confirm_omits_sender_id {q : Nat} {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) (ctx : SAESessionCtx) (mac' : List Byte)
    (sc : Nat) (own peer : CommitMsg q G) :
    saeConfirmInput p .sae ctx sc own peer =
      saeConfirmInput p .sae { ctx with ownMac := mac' } sc own peer := rfl

/-! #### Non-Vacuity Witnesses for RFC 7664 Preconditions -/

/-- Non-vacuity witness for `sortedMacPair_equiv_of_ne`. -/
example :
    ∃ macA macB : List Byte, macA ≠ macB ∧
      (bytesToStdBits (sortedMacPair macA macB).1, bytesToStdBits (sortedMacPair macA macB).2) =
        (Standards.Rfc7664.max (bytesToStdBits macA) (bytesToStdBits macB),
         Standards.Rfc7664.min (bytesToStdBits macA) (bytesToStdBits macB)) :=
  ⟨[0x01, 0x02], [0x01, 0x05], by decide, sortedMacPair_equiv_of_ne (by decide)⟩

/-- Non-vacuity witness for `dragonfly_ecc7_sharedSecret_equiv` and `dragonfly_commit_equiv` on
honest Alice `(2, 3)` and Bob `(4, 5)` over `eccDomain7` (`q = 13`). -/
example :
    let secA : CommitSecrets 13 := ⟨Units.mkOfMulEqOne 2 7 (by decide),
      Units.mkOfMulEqOne 3 9 (by decide)⟩
    let secB : CommitSecrets 13 := ⟨Units.mkOfMulEqOne 4 10 (by decide),
      Units.mkOfMulEqOne 5 8 (by decide)⟩
    let rA : Standards.Rfc7664.Range 13 := ⟨2, by decide⟩
    let mA : Standards.Rfc7664.Range 13 := ⟨3, by decide⟩
    let peer := commit (1 : ZMod 13) secB
    2 ≤ (rA.val + mA.val) % 13 ∧
    1 < peer.scalar.val ∧
    Standards.Rfc7664.sharedSecret eccGroup7 (eccHom7.ι 1) rA
        (commitToStd eccHom7 (commit (1 : ZMod 13) secA)) (commitToStd eccHom7 peer) =
      (processCommitGroup (1 : ZMod 13) secA peer).map
        (fun g => ((eccHom7.ι g).map fun (x, _) => x.val).getD 0) ∧
    (processCommitGroup (1 : ZMod 13) secA peer).isSome = true := by
  decide +kernel

/-- Non-vacuity witness for `dragonfly_ffc23_sharedSecret_equiv` on honest Alice `(2, 3)` and Bob
`(4, 5)` over `ffcDomain23` (`p = 23, q = 11`). -/
example :
    let secA : CommitSecrets 11 := ⟨Units.mkOfMulEqOne 2 6 (by decide),
      Units.mkOfMulEqOne 3 4 (by decide)⟩
    let secB : CommitSecrets 11 := ⟨Units.mkOfMulEqOne 4 3 (by decide),
      Units.mkOfMulEqOne 5 9 (by decide)⟩
    let rA : Standards.Rfc7664.Range 11 := ⟨2, by decide⟩
    let peer := commit (1 : ZMod 11) secB
    1 < peer.scalar.val ∧
    deriveSharedGroup (1 : ZMod 11) secA.rand peer ≠ 0 ∧
    Standards.Rfc7664.sharedSecret ffcGroup23 (ffcHom23.ι 1) rA
        (commitToStd ffcHom23 (commit (1 : ZMod 11) secA)) (commitToStd ffcHom23 peer) =
      some 3 ∧
    (processCommitGroup (1 : ZMod 11) secA peer).map (fun g => (ffcHom23.ι g).val) = some 3 := by
  decide +kernel

end Rfc7664

end SpecEquiv.Rfc9420MlsRfc7664Dragonfly
