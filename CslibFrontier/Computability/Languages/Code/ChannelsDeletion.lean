/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Channels
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.IntervalCases

/-!
# The deletion channel `δ(m, l)`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, p. 534; §12, p. 597] describe,
informally, SID channels that make at most `m` errors of a given kind in any `l` consecutive
message symbols; the formal syntax and semantics are in their reference [59]. This file defines
the deletion channel `δ(m, l)`: the output is the input with the letters at a set `D` of
positions deleted, where any `l` consecutive positions contain at most `m` positions of `D`
(`IsWindowed`), and the output may be received at any time (p. 524).

## Main results

* `Channel.outputs_deletion_one_of_length_le`: on a word of length at most `l`, `δ(1, l)` deletes
  at most one letter.
* `Channel.outputs_deletion_zeroZeroZeroOne`, `Channel.outputs_deletion_zeroOneZeroOneOne`: the
  output sets `⟨0001⟩_γ` and `⟨01011⟩_γ` for `γ = δ(1, 5)` computed in Example 4.1(3). They show
  that windows extend beyond the ends of the word: otherwise `δ(1, 5)` could delete all of
  `0001`.
* `Channel.not_isCorrecting_deletion_zeroOne_oneZero`: Example 4.1(1), the block code `{01, 10}`
  is not `(δ(1, 4), *)`-correcting.
* `Channel.not_isCorrecting_deletion_example412`: the counterexample of Example 4.1(2).
* `Channel.isOmegaCorrecting_deletion_zeros`, `Channel.not_isCorrecting_deletion_zeros`: the
  remark after Proposition 4.1: `{000000}` is `(δ(1, 6), ω)`-correcting but not
  `(δ(1, 6), *)`-correcting, so the hypothesis `|K| > 1` of Proposition 4.1 is needed.
* `length_eraseFrom_add_ncard`, `IsWindowed.ncard_inter_Ico_le`: deleting the positions of `D`
  shortens a word by their number, and at most `m q` positions lie in `q l` consecutive ones.
* `Channel.isStationary_deletion`, `Channel.preservesFiniteness_deletion`,
  `Channel.emptyToEmpty_deletion`, `Channel.mem_outputs_deletion_self`: `δ(m, l)` is stationary,
  satisfies `𝒫₃`, accepts every input, and satisfies `𝒫₀` when `m < l`; for `m ≥ l` it can
  delete every letter of an infinite word from some point on. That every SID channel is a P-channel
  (Theorem 4.1) is proved in [59] and not here.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*}

/-- Every `l` consecutive positions contain at most `m` positions of `D`. Windows range over all
integers, also beyond the ends of the word; as `D` consists of natural numbers, windows starting
at natural numbers suffice. -/
def IsWindowed (m l : ℕ) (D : Set ℕ) : Prop :=
  ∀ a : ℕ, (D ∩ Set.Ico a (a + l)).ncard ≤ m

open Classical in
/-- `eraseFrom D k w` deletes from `w`, whose first letter is at position `k`, the letters at the
positions in `D`. -/
noncomputable def eraseFrom (D : Set ℕ) : ℕ → List α → List α
  | _, [] => []
  | k, a :: w => if k ∈ D then eraseFrom D (k + 1) w else a :: eraseFrom D (k + 1) w

/-- `y'` is `y` with the letters at the positions in `D` deleted. If `y` is infinite and `D` is
cofinite, the remaining word is finite: all positions from some `N` on are deleted, and `y'` is
what remains of the first `N` letters. -/
def IsDeletion (D : Set ℕ) : WordSchema α → WordSchema α → Prop
  | .fin w, .fin w' => w' = eraseFrom D 0 w
  | .fin _, .inf _ => False
  | .inf s, .fin w' => ∃ N, (∀ k, N ≤ k → k ∈ D) ∧ w' = eraseFrom D 0 (s.take N)
  | .inf s, .inf s' => ∃ g : ℕ → ℕ, StrictMono g ∧ Set.range g = Dᶜ ∧ ∀ k, s' k = s (g k)

@[simp]
theorem eraseFrom_nil (D : Set ℕ) (k : ℕ) : eraseFrom D k ([] : List α) = [] := rfl

theorem eraseFrom_cons_of_mem {D : Set ℕ} {k : ℕ} (a : α) (w : List α) (h : k ∈ D) :
    eraseFrom D k (a :: w) = eraseFrom D (k + 1) w := by
  simp [eraseFrom, h]

theorem eraseFrom_cons_of_notMem {D : Set ℕ} {k : ℕ} (a : α) (w : List α) (h : k ∉ D) :
    eraseFrom D k (a :: w) = a :: eraseFrom D (k + 1) w := by
  simp [eraseFrom, h]

/-- `eraseFrom D k w` only depends on the positions of `D` in `[k, k + |w|)`. -/
theorem eraseFrom_congr {D D' : Set ℕ} :
    ∀ {k : ℕ} {w : List α}, (∀ i, k ≤ i → i < k + w.length → (i ∈ D ↔ i ∈ D')) →
      eraseFrom D k w = eraseFrom D' k w
  | _, [], _ => rfl
  | k, a :: w, h => by
    have ih := eraseFrom_congr (D := D) (D' := D') (k := k + 1) (w := w) fun i hi hi' =>
      h i (by omega) (by simp; omega)
    by_cases hk : k ∈ D
    · rw [eraseFrom_cons_of_mem a w hk,
        eraseFrom_cons_of_mem a w ((h k le_rfl (by simp)).mp hk), ih]
    · rw [eraseFrom_cons_of_notMem a w hk,
        eraseFrom_cons_of_notMem a w (fun h' => hk ((h k le_rfl (by simp)).mpr h')), ih]

theorem eraseFrom_empty : ∀ (k : ℕ) (w : List α), eraseFrom ∅ k w = w
  | _, [] => rfl
  | k, a :: w => by rw [eraseFrom_cons_of_notMem a w (Set.notMem_empty k), eraseFrom_empty]

theorem eraseFrom_singleton : ∀ (k i : ℕ) (w : List α), eraseFrom {k + i} k w = w.eraseIdx i
  | _, _, [] => rfl
  | k, 0, a :: w => by
    rw [eraseFrom_cons_of_mem a w (by simp), List.eraseIdx_cons_zero,
      eraseFrom_congr (D' := ∅) (fun j hj _ => by simp; omega), eraseFrom_empty]
  | k, i + 1, a :: w => by
    rw [eraseFrom_cons_of_notMem a w (by simp), List.eraseIdx_cons_succ,
      show k + (i + 1) = k + 1 + i by omega, eraseFrom_singleton]

theorem isWindowed_one_iff {l : ℕ} {D : Set ℕ} :
    IsWindowed 1 l D ↔ ∀ i ∈ D, ∀ j ∈ D, i < j → i + l ≤ j := by
  constructor
  · intro h i hi j hj hij
    by_contra hlt
    have hfin : (D ∩ Set.Ico i (i + l)).Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
    have := (Set.ncard_le_one_iff hfin).mp (h i) ⟨hi, by simp; omega⟩ ⟨hj, by simp; omega⟩
    omega
  · intro h a
    refine (Set.ncard_le_one_iff ((Set.finite_Ico _ _).subset Set.inter_subset_right)).mpr ?_
    rintro i j ⟨hi, hia, hil⟩ ⟨hj, hja, hjl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := h i hi j hj hij; omega
    · rfl
    · have := h j hj i hi hij; omega

/-- Deleting letters gives a sublist. -/
theorem eraseFrom_sublist (D : Set ℕ) : ∀ (k : ℕ) (w : List α), (eraseFrom D k w).Sublist w
  | _, [] => List.Sublist.slnil
  | k, a :: w => by
    by_cases hk : k ∈ D
    · rw [eraseFrom_cons_of_mem a w hk]
      exact (eraseFrom_sublist D (k + 1) w).cons a
    · rw [eraseFrom_cons_of_notMem a w hk]
      exact (eraseFrom_sublist D (k + 1) w).cons_cons a

/-- Deleting letters from a concatenation deletes them from both factors. -/
theorem eraseFrom_append (D : Set ℕ) :
    ∀ (k : ℕ) (u w : List α), eraseFrom D k (u ++ w) = eraseFrom D k u ++
      eraseFrom D (k + u.length) w
  | _, [], _ => by simp
  | k, a :: u, w => by
    by_cases hk : k ∈ D
    · rw [List.cons_append, eraseFrom_cons_of_mem a _ hk, eraseFrom_cons_of_mem a _ hk,
        eraseFrom_append D (k + 1) u w, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    · rw [List.cons_append, eraseFrom_cons_of_notMem a _ hk, eraseFrom_cons_of_notMem a _ hk,
        eraseFrom_append D (k + 1) u w, List.length_cons, Nat.add_assoc, Nat.add_comm 1,
        List.cons_append]

/-- Deleting the letters at the positions of `D` shortens a word by the number of those
positions. -/
theorem length_eraseFrom_add_ncard (D : Set ℕ) : ∀ (k : ℕ) (w : List α),
    (eraseFrom D k w).length + (D ∩ Set.Ico k (k + w.length)).ncard = w.length
  | k, [] => by simp
  | k, a :: w => by
    have ih := length_eraseFrom_add_ncard D (k + 1) w
    have hfin : (D ∩ Set.Ico (k + 1) (k + 1 + w.length)).Finite :=
      (Set.finite_Ico _ _).subset Set.inter_subset_right
    have hnot : k ∉ D ∩ Set.Ico (k + 1) (k + 1 + w.length) := fun h => by
      simp only [Set.mem_inter_iff, Set.mem_Ico] at h; omega
    by_cases hk : k ∈ D
    · have hset : D ∩ Set.Ico k (k + (a :: w).length) =
          insert k (D ∩ Set.Ico (k + 1) (k + 1 + w.length)) := by
        ext i
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_insert_iff, List.length_cons]
        constructor
        · rintro ⟨hi, h₁, h₂⟩
          rcases Nat.eq_or_lt_of_le h₁ with rfl | h₁
          · exact .inl rfl
          · exact .inr ⟨hi, h₁, by omega⟩
        · rintro (rfl | ⟨hi, h₁, h₂⟩)
          · exact ⟨hk, le_rfl, by omega⟩
          · exact ⟨hi, by omega, by omega⟩
      rw [eraseFrom_cons_of_mem a w hk, hset, Set.ncard_insert_of_notMem hnot hfin,
        List.length_cons]
      omega
    · have hset : D ∩ Set.Ico k (k + (a :: w).length) =
          D ∩ Set.Ico (k + 1) (k + 1 + w.length) := by
        ext i
        simp only [Set.mem_inter_iff, Set.mem_Ico, List.length_cons]
        constructor
        · rintro ⟨hi, h₁, h₂⟩
          rcases Nat.eq_or_lt_of_le h₁ with rfl | h₁
          · exact absurd hi hk
          · exact ⟨hi, h₁, by omega⟩
        · rintro ⟨hi, h₁, h₂⟩
          exact ⟨hi, by omega, by omega⟩
      rw [eraseFrom_cons_of_notMem a w hk, hset, List.length_cons, List.length_cons]
      omega

/-- A set of positions with at most `m` elements in any `l` consecutive positions has at most
`m q` elements in `q l` consecutive positions. -/
theorem IsWindowed.ncard_inter_Ico_le {m l : ℕ} {D : Set ℕ} (h : IsWindowed m l D) (a : ℕ) :
    ∀ q : ℕ, (D ∩ Set.Ico a (a + l * q)).ncard ≤ m * q
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Set.Ico_union_Ico_eq_Ico (Nat.le_add_right a (l * q))
      (Nat.le_add_right _ l), Set.inter_union_distrib_left, Nat.mul_succ]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (IsWindowed.ncard_inter_Ico_le h a q) (h (a + l * q)))

namespace Channel

/-- The SID channel `δ(m, l)` [JurgensenKonstantinidis1997, p. 534 and p. 597]: it deletes at
most `m` symbols in any `l` consecutive message symbols (the chapter takes `m < l`), and it may
deliver the output at any time. The chapter describes `δ(m, l)` only informally (its formal
semantics is in [59], not consulted); this formalization is our own and agrees with the
chapter's computed examples. -/
def deletion (m l : ℕ) : Channel α :=
  fun y' y => ∃ D, IsWindowed m l D ∧ IsDeletion D y.schema y'.schema

theorem mem_outputs_deletion {m l : ℕ} {y y' : WordSchema α} :
    y' ∈ (deletion m l).outputs y ↔ ∃ D, IsWindowed m l D ∧ IsDeletion D y y' := by
  simp [outputs, deletion]

theorem isStationary_deletion (m l : ℕ) : (deletion m l : Channel α).IsStationary :=
  fun _ _ _ _ => by simp [deletion]

/-- `δ(m, l)` satisfies `𝒫₀` when `m < l`: a window of `l` consecutive deleted positions would
contain more than `m` deletions, so an infinite input keeps infinitely many letters. -/
theorem preservesFiniteness_deletion {m l : ℕ} (hml : m < l) :
    (deletion m l : Channel α).PreservesFiniteness := by
  intro y y' h
  obtain ⟨D, hD, hDel⟩ := mem_outputs_deletion.mp h
  cases y with
  | fin w => cases y' <;> simp_all [IsDeletion, WordSchema.IsFin]
  | inf s =>
    cases y' with
    | inf s' => simp [WordSchema.IsFin]
    | fin w' =>
      obtain ⟨N, hN, -⟩ := hDel
      have hsub : D ∩ Set.Ico N (N + l) = Set.Ico N (N + l) :=
        Set.inter_eq_right.mpr fun k hk => hN k hk.1
      have := hD N
      rw [hsub, Set.ncard_Ico_nat] at this
      omega

theorem emptyToEmpty_deletion (m l : ℕ) : (deletion m l : Channel α).EmptyToEmpty :=
  fun _ _ => ⟨∅, fun _ => by simp, rfl⟩

private theorem isWindowed_empty (m l : ℕ) : IsWindowed m l ∅ := fun _ => by simp

/-- `δ(m, l)` can transmit every input without errors. -/
theorem mem_outputs_deletion_self (m l : ℕ) (y : WordSchema α) :
    y ∈ (deletion m l).outputs y := by
  refine mem_outputs_deletion.mpr ⟨∅, isWindowed_empty m l, ?_⟩
  cases y with
  | fin w => exact (eraseFrom_empty 0 w).symm
  | inf s => exact ⟨id, strictMono_id, by simp, fun _ => rfl⟩

/-- On a word of length at most `l`, the channel `δ(1, l)` deletes at most one letter. -/
theorem outputs_deletion_one_of_length_le {l : ℕ} {w : List α} (hw : w.length ≤ l) :
    (deletion 1 l).outputs (.fin w) =
      {.fin w} ∪ {y | ∃ i < w.length, y = .fin (w.eraseIdx i)} := by
  ext y
  rw [mem_outputs_deletion]
  constructor
  · rintro ⟨D, hD, hy⟩
    cases y with
    | inf s => exact absurd hy id
    | fin w' =>
      change w' = eraseFrom D 0 w at hy
      subst hy
      by_cases hi : ∃ i ∈ D, i < w.length
      · obtain ⟨i, hiD, hiw⟩ := hi
        refine .inr ⟨i, hiw, ?_⟩
        rw [← eraseFrom_singleton 0 i w, zero_add]
        refine congrArg _ (eraseFrom_congr fun j _ hj => ⟨fun hj' => ?_, fun h => h ▸ hiD⟩)
        rcases lt_trichotomy i j with hij | rfl | hij
        · have := isWindowed_one_iff.mp hD i hiD j hj' hij; omega
        · rfl
        · have := isWindowed_one_iff.mp hD j hj' i hiD hij; omega
      · refine .inl (congrArg _ ?_)
        rw [eraseFrom_congr (D' := ∅) fun j _ hj => ⟨fun h => hi ⟨j, h, by simpa using hj⟩,
          fun h => h.elim⟩, eraseFrom_empty]
  · rintro (rfl | ⟨i, -, rfl⟩)
    · exact ⟨∅, isWindowed_empty 1 l, (eraseFrom_empty 0 w).symm⟩
    · refine ⟨{i}, isWindowed_one_iff.mpr fun a ha b hb hab => ?_, ?_⟩
      · simp only [Set.mem_singleton_iff] at ha hb; omega
      · change _ = eraseFrom {i} 0 w
        simpa using (eraseFrom_singleton 0 i w).symm

/-! ### Example 4.1 -/

private theorem mem_outputs_deletion_of_eq {m l : ℕ} {D : Set ℕ} {w w' : List α}
    (hD : IsWindowed m l D) (h : w' = eraseFrom D 0 w) :
    WordSchema.fin w' ∈ (deletion m l).outputs (.fin w) :=
  mem_outputs_deletion.mpr ⟨D, hD, h⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** For the channel `γ = δ(1, 5)`,
`⟨0001⟩_γ = {0001, 001, 000}`. -/
theorem outputs_deletion_zeroZeroZeroOne :
    (deletion 1 5 : Channel Bool).outputs (.fin [false, false, false, true]) =
      {.fin [false, false, false, true], .fin [false, false, true],
        .fin [false, false, false]} := by
  rw [outputs_deletion_one_of_length_le (by simp)]
  ext y
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact .inl h
    · have : i < 4 := by simpa using hi
      interval_cases i <;> simp
  · rintro (h | h | h)
    · exact .inl h
    · exact .inr ⟨0, by simp, h⟩
    · exact .inr ⟨3, by simp, h⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** For the channel `γ = δ(1, 5)`,
`⟨01011⟩_γ = {01011, 1011, 0011, 0111, 0101}`. -/
theorem outputs_deletion_zeroOneZeroOneOne :
    (deletion 1 5 : Channel Bool).outputs (.fin [false, true, false, true, true]) =
      {.fin [false, true, false, true, true], .fin [true, false, true, true],
        .fin [false, false, true, true], .fin [false, true, true, true],
        .fin [false, true, false, true]} := by
  rw [outputs_deletion_one_of_length_le (by simp)]
  ext y
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact .inl h
    · have : i < 5 := by simpa using hi
      interval_cases i <;> simp
  · rintro (h | h | h | h | h)
    · exact .inl h
    · exact .inr ⟨0, by simp, h⟩
    · exact .inr ⟨1, by simp, h⟩
    · exact .inr ⟨2, by simp, h⟩
    · exact .inr ⟨4, by simp, h⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(1)]** For `γ = δ(1, 4)` and the block code
`K = {01, 10}`, the messages `w = 010101`, `v = 010110` and `u = 1010` over `K` all have `u` as
a possible output. -/
theorem mem_outputs_deletion_example411 :
    let u : WordSchema Bool := .fin [true, false, true, false]
    u ∈ (deletion 1 4).outputs (.fin [false, true, false, true, false, true]) ∧
      u ∈ (deletion 1 4).outputs (.fin [false, true, false, true, true, false]) ∧
      u ∈ (deletion 1 4).outputs u :=
  ⟨mem_outputs_deletion_of_eq (D := {0, 5}) (isWindowed_one_iff.mpr (by simp))
      (by simp [eraseFrom]),
    mem_outputs_deletion_of_eq (D := {0, 4}) (isWindowed_one_iff.mpr (by simp))
      (by simp [eraseFrom]),
    mem_outputs_deletion_self 1 4 _⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(1)]** The block code `{01, 10}` is not
`(δ(1, 4), *)`-correcting. -/
theorem not_isCorrecting_deletion_zeroOne_oneZero :
    ¬(deletion 1 4 : Channel Bool).IsCorrecting {[false, true], [true, false]} := by
  intro h
  obtain ⟨hw, hv, -⟩ := mem_outputs_deletion_example411
  refine Set.disjoint_left.mp (h.2 _ ⟨[[false, true], [false, true], [false, true]], by simp,
    rfl⟩ _ ⟨[[false, true], [false, true], [true, false]], by simp, rfl⟩ (by simp)) hw hv

/-- The language `{0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}` of Example 4.1(2). -/
def example412 : Set (List Bool) :=
  {List.replicate 5 false ++ [true, false, true],
    List.replicate 7 false ++ [true, false, false, true, true],
    List.replicate 8 false ++ [true, true, false, true],
    List.replicate 10 false ++ [true, true, false, false, true, true]}

/-- **[JurgensenKonstantinidis1997, Example 4.1(2)]** The language `example412` is not
`(δ(1, 4), *)`-correcting: `0⁸110⁵101` is an output of both `(0⁷10011)(0⁵101)` and
`(0⁸1101)(0⁵101)`. The claim of the example that different words of the language have disjoint
output sets is not formalized. -/
theorem not_isCorrecting_deletion_example412 :
    ¬(deletion 1 4 : Channel Bool).IsCorrecting example412 := by
  intro h
  refine Set.disjoint_left.mp (h.2 _
    ⟨[List.replicate 7 false ++ [true, false, false, true, true],
      List.replicate 5 false ++ [true, false, true]], by simp [example412], rfl⟩ _
    ⟨[List.replicate 8 false ++ [true, true, false, true],
      List.replicate 5 false ++ [true, false, true]], by simp [example412], rfl⟩
    (by simp [List.replicate_succ]))
    (mem_outputs_deletion_of_eq (D := {0, 7}) (isWindowed_one_iff.mpr (by simp))
      (w' := List.replicate 8 false ++ [true, true] ++ List.replicate 5 false ++
        [true, false, true])
      (by simp [eraseFrom, List.replicate_succ]))
    (mem_outputs_deletion_of_eq (D := {11, 16}) (isWindowed_one_iff.mpr (by simp))
      (by simp [eraseFrom, List.replicate_succ]))

/-! ### The remark after Proposition 4.1 -/

/-- **[JurgensenKonstantinidis1997, remark after Proposition 4.1]** `{000000}` is
`(δ(1, 6), ω)`-correcting: it is an ω-code with a single ω-message. -/
theorem isOmegaCorrecting_deletion_zeros :
    (deletion 1 6 : Channel Bool).IsOmegaCorrecting {List.replicate 6 false} := by
  refine ⟨isOmegaCode_of_forall_length_eq (n := 6) (by simp) (by simp), ?_⟩
  rintro _ ⟨ls, hls, rfl⟩ _ ⟨ls', hls', rfl⟩ hne
  refine absurd ?_ hne
  have : ls = ls' := ωSequence.ext fun k => (hls k).trans (hls' k).symm
  rw [this]

/-- **[JurgensenKonstantinidis1997, remark after Proposition 4.1]** `{000000}` is not
`(δ(1, 6), *)`-correcting: `0³⁰` is an output of the messages `0³⁰` and `0³⁶`. So the hypothesis
`|K| > 1` of Proposition 4.1 (`Channel.IsOmegaCorrecting.isCorrecting`) is needed. -/
theorem not_isCorrecting_deletion_zeros :
    ¬(deletion 1 6 : Channel Bool).IsCorrecting {List.replicate 6 false} := by
  intro h
  refine Set.disjoint_left.mp (h.2 _ ⟨List.replicate 5 (List.replicate 6 false), by simp, rfl⟩
    _ ⟨List.replicate 6 (List.replicate 6 false), by simp, rfl⟩ fun h => by
      injection h with h
      simpa using congrArg List.length h)
    (mem_outputs_deletion_self 1 6 _)
    (mem_outputs_deletion_of_eq (D := {0, 6, 12, 18, 24, 30})
      (isWindowed_one_iff.mpr (by simp)) (by simp [eraseFrom, List.replicate_succ]))

end Channel

end Cslib.Language
