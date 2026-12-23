/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Layout
public import Mathlib.Data.Fin.Basic

/-!
# Recursive van Emde Boas sets

The universe at depth `d` is `[0, 2 ^ (2 ^ d))`. Each internal node stores its minimum
outside its clusters, caches its maximum, and records nonempty clusters in a recursive summary.
This is the recursive variant presented in [Demaine's lecture notes][Demaine2015VanEmdeBoas],
not the stratified-tree implementation of [van Emde Boas, Kaas and
Zijlstra][VanEmdeBoasKaasZijlstra1977].
The lecture notes credit Michael Bender for a 2001 personal communication.

The functions here are Lean algorithms. Immutable function updates, pattern matching and
recursive calls have no certified machine cost. The separate word-RAM realization must charge
instructions, initialization and memory before any machine running-time claim is made.

## Main definitions

* `Tree`: a fully allocated recursive shape, with a two-key base universe.
* `Tree.bounds`, `Tree.minimum`, `Tree.maximum`, `Tree.withBounds`: cached local extrema and
  header update.
* `Tree.empty`, `Tree.insert`, `Tree.member`, `Tree.successor`: set operations.
* `Tree.Contains`: mathematical interpretation of the stored keys.
* `Tree.Extrema`, `Tree.Valid`: local extrema specification and recursive tree invariant.
* `Tree.IsStrictNeighbor`: shared strict predecessor/successor specification.

## References

* [P. van Emde Boas, R. Kaas and E. Zijlstra, *Design and implementation of an efficient
  priority queue*][VanEmdeBoasKaasZijlstra1977]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
-/

@[expose] public section

namespace Cslib.DataStructure.VanEmdeBoas

/-- The extrema use one shared presence bit. A present pair stores minimum and maximum. -/
inductive Tree : ℕ → Type where
  /-- A node for the universe `{0, 1}`. -/
  | leaf (bounds : Option (ℕ × ℕ)) : Tree 0
  /-- A node with a recursive summary and a direct-indexed array of clusters. -/
  | node {d : ℕ} (bounds : Option (ℕ × ℕ)) (summary : Tree d)
      (cluster : Fin (universeSize d) → Tree d) : Tree (d + 1)

namespace Tree

variable {d : ℕ}

/-- Cached extrema; `none` denotes an empty node. -/
def bounds : Tree d → Option (ℕ × ℕ)
  | .leaf b => b
  | .node b _ _ => b

/-- Cached minimum, without a search through clusters. -/
def minimum (t : Tree d) : Option ℕ := t.bounds.map Prod.fst

/-- Cached maximum, without a search through clusters. -/
def maximum (t : Tree d) : Option ℕ := t.bounds.map Prod.snd

/-- Change only the local extrema. A caller must justify the children and summary invariant. -/
def withBounds : Tree d → Option (ℕ × ℕ) → Tree d
  | .leaf _, b => .leaf b
  | .node _ s c, b => .node b s c

/-- The fully allocated empty tree. Allocation cost is not measured in this Lean definition. -/
def empty : (d : ℕ) → Tree d
  | 0 => .leaf none
  | d + 1 => .node none (empty d) (fun _ => empty d)

/-- Set membership. On valid trees, arguments outside the universe are rejected. -/
def member : {d : ℕ} → Tree d → ℕ → Bool
  | 0, .leaf b, x => match b with
    | none => false
    | some (m, M) => x == m || x == M
  | d + 1, .node b _ c, x => match b with
    | none => false
    | some (m, _) =>
      if x = m then true
      else if h : x / universeSize d < universeSize d then
        member (c ⟨x / universeSize d, h⟩) (x % universeSize d)
      else false

/-- Insert a bounded key. Out-of-universe keys (`universeSize d ≤ x`) leave the tree unchanged.
Repeated insertion of the local minimum does no recursive work.
For an empty cluster, its first element is installed directly and only the summary recurses. -/
def insert : {d : ℕ} → Tree d → ℕ → Tree d
  | 0, .leaf b, x =>
    if x < universeSize 0 then
      match b with
      | none => .leaf (some (x, x))
      | some (m, M) => .leaf (some (min m x, max M x))
    else .leaf b
  | d + 1, .node b s c, x => match b with
    | none =>
      if x < universeSize (d + 1) then .node (some (x, x)) s c
      else .node none s c
    | some (m, M) =>
      if x = m then .node b s c
      else
        let displaced := max m x
        if h : displaced / universeSize d < universeSize d then
          let i : Fin (universeSize d) := ⟨displaced / universeSize d, h⟩
          let low := displaced % universeSize d
          match (c i).bounds with
          | none => .node (some (min m x, max M x)) (insert s i.val)
              (Function.update c i ((c i).withBounds (some (low, low))))
          | some _ => .node (some (min m x, max M x)) s
              (Function.update c i (insert (c i) low))
        else .node b s c

/-- The least stored key strictly greater than the query, or `none` if it does not exist.
The cached maximum chooses between one cluster recursion and one summary recursion. -/
def successor : {d : ℕ} → Tree d → ℕ → Option ℕ
  | 0, .leaf b, x => match b with
    | none => none
    | some (m, M) => if x < m then some m else if x < M then some M else none
  | d + 1, .node b s c, x => match b with
    | none => none
    | some (m, M) =>
      if x < m then some m
      else if M ≤ x then none
      else if h : x / universeSize d < universeSize d then
        let i : Fin (universeSize d) := ⟨x / universeSize d, h⟩
        let low := x % universeSize d
        if (c i).maximum.any (low < ·) then
          (successor (c i) low).map (i.val * universeSize d + ·)
        else do
          let j ← successor s i.val
          if hj : j < universeSize d then
            (c ⟨j, hj⟩).minimum.map (j * universeSize d + ·)
          else none
      else none

/-- Mathematical interpretation. The minimum is absent from the cluster interpretation. -/
def Contains : {d : ℕ} → Tree d → ℕ → Prop
  | 0, .leaf b, x => ∃ m M, b = some (m, M) ∧ (x = m ∨ x = M)
  | d + 1, .node b _ c, x =>
    ∃ m M, b = some (m, M) ∧
      (x = m ∨ ∃ i : Fin (universeSize d), ∃ y,
        (c i).Contains y ∧ x = i.val * universeSize d + y)

/-- The local extrema correctly describe a bounded set of keys. -/
def Extrema (t : Tree d) : Prop :=
  match t.bounds with
  | none => ∀ x, ¬t.Contains x
  | some (m, M) => m ≤ M ∧ M < universeSize d ∧ t.Contains m ∧ t.Contains M ∧
      ∀ x, t.Contains x → m ≤ x ∧ x ≤ M

/-- Recursive invariant: bounded extrema, valid children and summary, exact summary occupancy,
and strict exclusion of the local minimum from every cluster. -/
def Valid : {d : ℕ} → Tree d → Prop
  | 0, t => t.Extrema
  | d + 1, .node b s c =>
    (Tree.node b s c).Extrema ∧ s.Valid ∧ (∀ i, (c i).Valid) ∧
      (∀ i, s.Contains i.val ↔ (c i).bounds.isSome = true) ∧
      match b with
      | none => s.bounds = none ∧ ∀ i, (c i).bounds = none
      | some (m, _) => ∀ i y, (c i).Contains y → m < i.val * universeSize d + y

/-- The empty tree at depth `d` has no cached bounds. -/
@[simp] theorem bounds_empty (d : ℕ) : (empty d).bounds = none := by
  cases d <;> rfl

/-- The empty tree at depth `d` has no cached minimum. -/
@[simp] theorem minimum_empty (d : ℕ) : (empty d).minimum = none := by
  simp [minimum]

/-- The empty tree at depth `d` has no cached maximum. -/
@[simp] theorem maximum_empty (d : ℕ) : (empty d).maximum = none := by
  simp [maximum]

/-- The empty tree at depth `d` contains no elements. -/
@[simp] theorem contains_empty (d x : ℕ) : ¬(empty d).Contains x := by
  cases d <;> simp [empty, Contains]

/-- The representation invariant has a concrete instance at every depth. -/
theorem valid_empty (d : ℕ) : (empty d).Valid := by
  induction d with
  | zero => simp [Valid, Extrema, empty, bounds, Contains]
  | succ d ih =>
    refine ⟨?_, ih, fun _ => ih, ?_, ?_⟩
    · simp [Extrema, bounds, Contains]
    all_goals simp

/-- Membership lookup on the empty tree at depth `d` always returns `false`. -/
@[simp] theorem member_empty (d x : ℕ) : (empty d).member x = false := by
  cases d <;> rfl

/-- Successor lookup on the empty tree at depth `d` always returns `none`. -/
@[simp] theorem successor_empty (d x : ℕ) : (empty d).successor x = none := by
  cases d <;> rfl

/-- Inserting a key outside the depth-`d` universe leaves the tree unchanged. -/
theorem insert_of_universeSize_le (t : Tree d) {x : ℕ} (hx : universeSize d ≤ x) :
    t.insert x = t := by
  cases t with
  | leaf b =>
    simp only [insert, ite_eq_right (Nat.not_lt.mpr hx)]
  | @node d b s c =>
    rcases b with _ | ⟨m, M⟩
    · simp only [insert, ite_eq_right (Nat.not_lt.mpr hx)]
    · by_cases hm : x = m
      · simp only [insert, ite_eq_left hm]
      · have hnot : ¬max m x / universeSize d < universeSize d := by
          rw [Nat.div_lt_iff_lt_mul (universeSize_pos d), ← universeSize_succ]
          exact Nat.not_lt.mpr (hx.trans (Nat.le_max_right m x))
        simp only [insert, ite_eq_right hm, dite_eq_right hnot]

/-- Every valid tree has correctly bounded extrema. -/
theorem Valid.extrema {t : Tree d} (h : t.Valid) : t.Extrema := by
  cases t with
  | leaf => exact h
  | node => exact h.1

/-- Stored keys lie in the advertised bounded universe. -/
theorem Valid.contains_lt {t : Tree d} (h : t.Valid) {x : ℕ} (hx : t.Contains x) :
    x < universeSize d := by
  have he := h.extrema
  unfold Extrema at he
  split at he
  · exact False.elim (he x hx)
  · exact Nat.lt_of_le_of_lt (he.2.2.2.2 x hx).2 he.2.1

/-- An empty local header has no represented elements. -/
theorem not_contains_of_bounds_none {t : Tree d} (hb : t.bounds = none) (x : ℕ) :
    ¬t.Contains x := by
  cases t <;> simp_all [bounds, Contains]

/-- A node that represents some key has an occupied local header. -/
theorem bounds_isSome_of_contains {t : Tree d} {x : ℕ} (hx : t.Contains x) :
    t.bounds.isSome = true :=
  Option.isSome_iff_ne_none.mpr fun hb => not_contains_of_bounds_none hb x hx

/-- The extrema of an occupied valid node: its cached bounds `(m, M)` are ordered, lie in the
universe, are represented, and bound every represented key. -/
theorem Valid.extrema_of_bounds {t : Tree d} (h : t.Valid) {m M : ℕ}
    (hb : t.bounds = some (m, M)) :
    m ≤ M ∧ M < universeSize d ∧ t.Contains m ∧ t.Contains M ∧
      ∀ x, t.Contains x → m ≤ x ∧ x ≤ M := by
  simpa only [Extrema, hb] using h.extrema

/-- An occupied valid node has a represented cached minimum. -/
theorem Valid.contains_minimum {t : Tree d} (h : t.Valid) {m M : ℕ}
    (hb : t.bounds = some (m, M)) : t.Contains m :=
  (h.extrema_of_bounds hb).2.2.1

/-- An occupied valid node has a represented cached maximum. -/
theorem Valid.contains_maximum {t : Tree d} (h : t.Valid) {m M : ℕ}
    (hb : t.bounds = some (m, M)) : t.Contains M :=
  (h.extrema_of_bounds hb).2.2.2.1

/-- Division and remainder recover a cluster's coordinates for bounded low parts. -/
theorem cluster_coordinates {u i y : ℕ} (hu : 0 < u) (hy : y < u) :
    (i * u + y) / u = i ∧ (i * u + y) % u = y := by
  constructor
  · rw [Nat.mul_comm i u, Nat.mul_add_div hu, Nat.div_eq_of_lt hy, Nat.add_zero]
  · exact Nat.mul_add_mod_of_lt hy

/-- Every key of an earlier cluster precedes every key of a later one: with low parts below `u`,
the cluster index is the high digit of `i * u + a`. -/
theorem index_lt_index {u i j a b : ℕ} (ha : a < u) (hij : i < j) :
    i * u + a < j * u + b :=
  calc i * u + a < (i + 1) * u := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ j * u := Nat.mul_le_mul_right u hij
    _ ≤ j * u + b := Nat.le_add_right _ _

/-- Packed keys are ordered when the first cluster index is at most the second and the low
parts are ordered if the cluster indices coincide. -/
theorem index_le_index {u i j a b : ℕ} (ha : a < u) (hij : i ≤ j) (hab : i = j → a ≤ b) :
    i * u + a ≤ j * u + b := by
  rcases lt_or_eq_of_le hij with hlt | heq
  · exact (index_lt_index ha hlt).le
  · rw [heq]
    exact Nat.add_le_add_left (hab heq) _

/-- Conversely, comparing two keys compares their clusters first, then their low parts: if
`i * u + a < j * u + b` with `b < u`, then cluster `i` precedes cluster `j`, or they coincide and
`a < b`. Predecessor and successor queries use this to locate the answer's cluster. -/
theorem cluster_lt_split {d : ℕ} {i j : Fin (universeSize d)} {a b : ℕ}
    (hb : b < universeSize d) (h : i.val * universeSize d + a < j.val * universeSize d + b) :
    i.val < j.val ∨ i = j ∧ a < b := by
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact Or.inl hlt
  · rw [heq] at h
    exact Or.inr ⟨Fin.ext heq, by omega⟩
  · have := index_lt_index (b := a) hb hgt
    omega

/-- Boolean lookup agrees with the mathematical interpretation of every valid tree. -/
theorem member_iff_contains {t : Tree d} (ht : t.Valid) (x : ℕ) :
    t.member x = true ↔ t.Contains x := by
  induction d generalizing x with
  | zero =>
    cases t with
    | leaf b => rcases b with _ | ⟨m, M⟩ <;> simp [member, Contains]
  | succ d ih =>
    cases t with
    | node b s c =>
      rcases b with _ | ⟨m, M⟩
      · simp [member, Contains]
      · by_cases hm : x = m
        · simp [member, Contains, hm]
        · by_cases hi : x / universeSize d < universeSize d
          · let i : Fin (universeSize d) := ⟨x / universeSize d, hi⟩
            rw [member, ite_eq_right hm, dite_eq_left hi, ih (ht.2.2.1 i)]
            constructor
            · intro hx
              refine ⟨m, M, rfl, Or.inr ⟨i, x % universeSize d, hx, ?_⟩⟩
              simpa only [i, Nat.mul_comm] using (Nat.div_add_mod x (universeSize d)).symm
            · rintro ⟨_, _, ⟨⟩, rfl | ⟨j, y, hy, rfl⟩⟩
              · exact (hm rfl).elim
              · have hcoord := cluster_coordinates (i := j.val) (universeSize_pos d)
                  ((ht.2.2.1 j).contains_lt hy)
                simpa only [show i = j from Fin.ext hcoord.1, hcoord.2] using hy
          · simp only [member, hm, hi, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, false_iff]
            exact fun hx =>
              hi ((Nat.div_lt_iff_lt_mul (universeSize_pos d)).mpr (ht.contains_lt hx))

/-- Specification of a strict extremal query on `t` from `x`: when `up = true`, `r` is the
least represented key strictly greater than `x` (strict successor); when `up = false`, `r` is
the greatest represented key strictly less than `x` (strict predecessor). -/
def IsStrictNeighbor (t : Tree d) (up : Bool) (x : ℕ) : Option ℕ → Prop
  | some y =>
    t.Contains y ∧ (if up then x < y else y < x) ∧
      ∀ z, t.Contains z → (if up then x < z else z < x) → (if up then y ≤ z else z ≤ y)
  | none =>
    ∀ z, t.Contains z → (if up then z ≤ x else x ≤ z)

/-- A strict neighbor specification determines successful lookup uniquely. -/
theorem IsStrictNeighbor.eq_some_iff {t : Tree d} {up : Bool} {x : ℕ} {r : Option ℕ}
    (hr : t.IsStrictNeighbor up x r) (y : ℕ) :
    r = some y ↔
      t.Contains y ∧ (if up then x < y else y < x) ∧
        ∀ z, t.Contains z → (if up then x < z else z < x) → (if up then y ≤ z else z ≤ y) := by
  cases r with
  | none =>
    refine iff_of_false (by simp) fun hy => ?_
    have hle := hr y hy.1
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hy <;> omega
  | some z =>
    refine ⟨fun h => Option.some.inj h ▸ hr, fun hy => congrArg some ?_⟩
    have h1 := hr.2.2 y hy.1 hy.2.1
    have h2 := hy.2.2 z hr.1 hr.2.1
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega

/-- A strict neighbor specification certifies absence iff no represented key lies strictly
on the queried side of `x`. -/
theorem IsStrictNeighbor.eq_none_iff {t : Tree d} {up : Bool} {x : ℕ} {r : Option ℕ}
    (hr : t.IsStrictNeighbor up x r) :
    r = none ↔ ∀ z, t.Contains z → (if up then z ≤ x else x ≤ z) := by
  cases r with
  | none => exact ⟨fun _ => hr, fun _ => rfl⟩
  | some y =>
    refine iff_of_false (by simp) fun hn => ?_
    have hle := hn y hr.1
    have hlt := hr.2.1
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hlt <;> omega

/-- If a valid tree contains a key strictly on the queried side of `x`, any result satisfying
`IsStrictNeighbor` is `some ans` with `ans < universeSize d`. -/
theorem IsStrictNeighbor.exists_lt_of_contains {t : Tree d} {up : Bool} {x w : ℕ} {r : Option ℕ}
    (hr : t.IsStrictNeighbor up x r) (ht : t.Valid) (hw : t.Contains w)
    (hxw : if up then x < w else w < x) :
    ∃ ans < universeSize d, r = some ans := by
  cases r with
  | none =>
    have hle := hr w hw
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle hxw <;> omega
  | some ans => exact ⟨ans, ht.contains_lt hr.1, rfl⟩

private theorem isStrictNeighbor_of_outer {t : Tree d} (ht : t.Valid) {m M x : ℕ}
    (hb : t.bounds = some (m, M)) {up : Bool} (h1 : if up then x < m else M < x) :
    t.IsStrictNeighbor up x (some (if up then m else M)) := by
  have he := ht.extrema_of_bounds hb
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  · exact ⟨he.2.2.2.1, h1, fun z hz _ => (he.2.2.2.2 z hz).2⟩
  · exact ⟨he.2.2.1, h1, fun z hz _ => (he.2.2.2.2 z hz).1⟩

private theorem isStrictNeighbor_none_of_bound {t : Tree d} (ht : t.Valid) {m M x : ℕ}
    (hb : t.bounds = some (m, M)) {up : Bool} (h2 : if up then M ≤ x else x ≤ m) :
    t.IsStrictNeighbor up x none := by
  intro z hz
  have hbz := (ht.extrema_of_bounds hb).2.2.2.2 z hz
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> omega

private theorem extrema_any_iff {t : Tree d} (ht : t.Valid) (up : Bool) (x : ℕ) :
    (if up then t.maximum.any (x < ·) = true else t.minimum.any (· < x) = true) ↔
      ∃ y, t.Contains y ∧ (if up then x < y else y < x) := by
  rcases hb : t.bounds with _ | ⟨m, M⟩
  · cases up <;> simp [minimum, maximum, hb, not_contains_of_bounds_none hb]
  · have he := ht.extrema_of_bounds hb
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte, minimum, maximum, hb,
      Option.map_some, Option.any_some, decide_eq_true_eq]
    · exact ⟨fun h => ⟨m, he.2.2.1, h⟩, fun ⟨y, hy, h⟩ => (he.2.2.2.2 y hy).1.trans_lt h⟩
    · exact ⟨fun h => ⟨M, he.2.2.2.1, h⟩, fun ⟨y, hy, h⟩ => h.trans_le (he.2.2.2.2 y hy).2⟩

private theorem cluster_rel_split {up : Bool} {i l : Fin (universeSize d)} {a b : ℕ}
    (ha : a < universeSize d) (hb : b < universeSize d)
    (h : if up then i.val * universeSize d + a < l.val * universeSize d + b
      else l.val * universeSize d + b < i.val * universeSize d + a) :
    (if up then i.val < l.val else l.val < i.val) ∨
      (l = i ∧ if up then a < b else b < a) := by
  cases up
  · exact cluster_lt_split ha h
  · exact (cluster_lt_split hb h).imp_right fun ⟨heq, hlt⟩ => ⟨heq.symm, hlt⟩

private theorem isStrictNeighbor_cluster_ans {up : Bool} {m M x : ℕ} {s : Tree d}
    {c : Fin (universeSize d) → Tree d} (ht : (node (some (m, M)) s c).Valid)
    (h1 : ¬(if up then x < m else M < x))
    {k : Fin (universeSize d)} {b : ℕ} (hb : (c k).Contains b)
    (hlt : if up then x < k.val * universeSize d + b else k.val * universeSize d + b < x)
    (hle : ∀ l a, (c l).Contains a →
      (if up then x < l.val * universeSize d + a else l.val * universeSize d + a < x) →
      if up then k.val ≤ l.val ∧ (k = l → b ≤ a) else l.val ≤ k.val ∧ (l = k → a ≤ b)) :
    (node (some (m, M)) s c).IsStrictNeighbor up x (some (k.val * universeSize d + b)) := by
  refine ⟨⟨m, M, rfl, Or.inr ⟨k, b, hb, rfl⟩⟩, hlt, fun z hz hzx => ?_⟩
  rcases hz with ⟨_, _, ⟨⟩, rfl | ⟨l, a, ha, rfl⟩⟩
  · cases up
    · exact (ht.2.2.2.2 k b hb).le
    · exact (h1 hzx).elim
  · cases up <;> obtain ⟨hidx, hlow⟩ := hle l a ha hzx <;>
      exact index_le_index ((ht.2.2.1 _).contains_lt ‹_›) hidx fun heq => hlow (Fin.ext heq)

/-- Structural induction principle for strict neighbor queries (`up = true` for successor,
`up = false` for predecessor): any recursive query matching the leaf and internal-node
equations on `Tree` satisfies `IsStrictNeighbor` on every valid tree. -/
theorem Valid.isStrictNeighbor_rec {up : Bool} (q : {d : ℕ} → Tree d → ℕ → Option ℕ)
    (hleaf : ∀ (b : Option (ℕ × ℕ)) (x : ℕ),
      q (leaf b) x = match b with
        | none => none
        | some (m, M) =>
          if (if up then decide (x < m) else decide (M < x)) then some (if up then m else M)
          else if (if up then decide (x < M) else decide (m < x)) then some (if up then M else m)
          else none)
    (hnode : ∀ {d : ℕ} (b : Option (ℕ × ℕ)) (s : Tree d) (c : Fin (universeSize d) → Tree d)
      (x : ℕ),
      q (node b s c) x = match b with
        | none => none
        | some (m, M) =>
          if (if up then decide (x < m) else decide (M < x)) then some (if up then m else M)
          else if (if up then decide (M ≤ x) else decide (x ≤ m)) then none
          else if h : x / universeSize d < universeSize d then
            let i : Fin (universeSize d) := ⟨x / universeSize d, h⟩
            let low := x % universeSize d
            if (if up then (c i).maximum.any (low < ·) else (c i).minimum.any (· < low)) then
              (q (c i) low).map (i.val * universeSize d + ·)
            else
              match q s i.val with
              | some j =>
                if hj : j < universeSize d then
                  (if up then (c ⟨j, hj⟩).minimum else (c ⟨j, hj⟩).maximum).map
                    (j * universeSize d + ·)
                else none
              | none => if up then none else some m
          else none)
    {d : ℕ} {t : Tree d} (ht : t.Valid) (x : ℕ) :
    t.IsStrictNeighbor up x (q t x) := by
  induction t generalizing x with
  | leaf b =>
    rcases b with _ | ⟨m, M⟩
    · simp [hleaf, IsStrictNeighbor, Contains]
    · simp only [hleaf, apply_ite (· = true), decide_eq_true_eq]
      by_cases h1 : if up then x < m else M < x
      · rw [ite_eq_left h1]
        exact isStrictNeighbor_of_outer ht rfl h1
      · rw [ite_eq_right h1]
        by_cases h2 : if up then x < M else m < x
        · rw [ite_eq_left h2]
          have he := ht.extrema_of_bounds rfl
          cases up <;> simp only [IsStrictNeighbor, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          · refine ⟨he.2.2.1, h2, fun z hz hzx => ?_⟩
            obtain ⟨_, _, hb, rfl | rfl⟩ := hz <;> cases hb <;> omega
          · refine ⟨he.2.2.2.1, h2, fun z hz hxz => ?_⟩
            obtain ⟨_, _, hb, rfl | rfl⟩ := hz <;> cases hb <;> omega
        · rw [ite_eq_right h2]
          exact isStrictNeighbor_none_of_bound ht rfl
            (by cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> omega)
  | @node d b s c ihs ihc =>
    rcases b with _ | ⟨m, M⟩
    · simp [hnode, IsStrictNeighbor, Contains]
    · simp only [hnode, apply_ite (· = true), decide_eq_true_eq]
      have he := ht.extrema_of_bounds rfl
      by_cases h1 : if up then x < m else M < x
      · rw [ite_eq_left h1]
        exact isStrictNeighbor_of_outer ht rfl h1
      · by_cases h2 : if up then M ≤ x else x ≤ m
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact isStrictNeighbor_none_of_bound ht rfl h2
        · have hi : x / universeSize d < universeSize d := by
            have := he.2.1
            rw [Nat.div_lt_iff_lt_mul (universeSize_pos d), ← universeSize_succ]
            cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega
          let i : Fin (universeSize d) := ⟨x / universeSize d, hi⟩
          have hx : x = i.val * universeSize d + x % universeSize d :=
            (Nat.div_add_mod' x (universeSize d)).symm
          have hoc : ∀ j y, (c j).Contains y → s.Contains j.val :=
            fun j y hy => (ht.2.2.2.1 j).mpr (bounds_isSome_of_contains hy)
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hi]
          have hv := ht.2.2.1 i
          by_cases hc :
              if up then (c i).maximum.any (x % universeSize d < ·) = true
              else (c i).minimum.any (· < x % universeSize d) = true
          · rw [ite_eq_left hc]
            have hrc := ihc i hv (x % universeSize d)
            obtain ⟨w, hw, hlt⟩ := (extrema_any_iff hv up (x % universeSize d)).mp hc
            obtain ⟨y, _, hq⟩ := hrc.exists_lt_of_contains hv hw hlt
            rw [hq] at hrc ⊢
            refine isStrictNeighbor_cluster_ans ht h1 hrc.1 ?_ fun l a ha hzx => ?_
            · have := hrc.2.1
              cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
            · rcases cluster_rel_split (Nat.mod_lt _ (universeSize_pos d))
                  ((ht.2.2.1 l).contains_lt ha) (hx ▸ hzx) with hlt | ⟨rfl, hlow⟩
              · cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
                  exact ⟨hlt.le, fun h => (hlt.ne (congrArg Fin.val h)).elim⟩
              · cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrc hlow ⊢ <;>
                  exact ⟨le_rfl, fun _ => hrc.2.2 a ha hlow⟩
          · rw [ite_eq_right hc]
            have hstrict : ∀ l a, (c l).Contains a →
                (if up then x < l.val * universeSize d + a else l.val * universeSize d + a < x) →
                if up then i.val < l.val else l.val < i.val := fun l a ha hax =>
              (cluster_rel_split (Nat.mod_lt _ (universeSize_pos d))
                ((ht.2.2.1 l).contains_lt ha) (hx ▸ hax)).elim id fun ⟨rfl, hlow⟩ =>
                (hc ((extrema_any_iff hv up (x % universeSize d)).mpr ⟨a, ha, hlow⟩)).elim
            have hrs := ihs ht.2.1 i.val
            cases hq : q s i.val with
            | none =>
              rw [hq] at hrs
              cases up
              · refine ⟨he.2.2.1, Nat.lt_of_not_ge h2, ?_⟩
                rintro z ⟨_, _, ⟨⟩, rfl | ⟨j, a, ha, rfl⟩⟩ hzx
                · exact le_rfl
                · exact (Nat.not_lt_of_ge (hrs j.val (hoc j a ha)) (hstrict j a ha hzx)).elim
              · rintro z ⟨_, _, ⟨⟩, rfl | ⟨j, a, ha, rfl⟩⟩
                · exact Nat.le_of_not_gt h1
                · exact Nat.le_of_not_gt fun h =>
                    Nat.not_lt_of_ge (hrs j.val (hoc j a ha)) (hstrict j a ha h)
            | some j =>
              rw [hq] at hrs
              have hj := ht.2.1.contains_lt hrs.1
              obtain ⟨⟨cm, cM⟩, hb⟩ := Option.isSome_iff_exists.mp ((ht.2.2.2.1 ⟨j, hj⟩).mp hrs.1)
              have hce := (ht.2.2.1 ⟨j, hj⟩).extrema_of_bounds hb
              have hidx := fun l a ha hzx => hrs.2.2 l.val (hoc l a ha) (hstrict l a ha hzx)
              simp only [dite_eq_left hj]
              cases up
              · simp only [Bool.false_eq_true, ↓reduceIte, maximum, hb, Option.map_some]
                exact isStrictNeighbor_cluster_ans ht h1 hce.2.2.2.1
                  ((index_lt_index hce.2.1 hrs.2.1).trans_eq hx.symm)
                  fun l a ha hzx => ⟨hidx l a ha hzx, fun hlk => (hce.2.2.2.2 a (hlk ▸ ha)).2⟩
              · simp only [↓reduceIte, minimum, hb, Option.map_some]
                exact isStrictNeighbor_cluster_ans ht h1 hce.2.2.1
                  (hx ▸ index_lt_index (Nat.mod_lt _ (universeSize_pos d)) hrs.2.1)
                  fun l a ha hzx => ⟨hidx l a ha hzx, fun hkl => (hce.2.2.2.2 a (hkl ▸ ha)).1⟩

end Tree

end Cslib.DataStructure.VanEmdeBoas
