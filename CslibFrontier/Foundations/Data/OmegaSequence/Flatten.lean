/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.OmegaSequence.Flatten

/-!
# Flattening ω-sequences of lists

Supplements to `Cslib.ωSequence.flatten`: flattening after prepending a list, regrouping
(`flatten_flatten`), and the transfer of a letterwise relation through `take`, `extract` and
`flatten`.
-/

public section

namespace Cslib.ωSequence

variable {α β : Type*}

/-- Flattening commutes with prepending a finite list of nonempty lists. -/
theorem flatten_appendωSequence [Inhabited α] {L : List (List α)} {s : ωSequence (List α)}
    (hL : ∀ w ∈ L, w ≠ []) (hs : ∀ k, s k ≠ []) :
    (L ++ω s).flatten = L.flatten ++ω s.flatten := by
  have hpos : ∀ k, 0 < ((L ++ω s) k).length := by
    intro k
    rcases lt_or_ge k L.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact List.length_pos_iff.mpr (hL _ (List.getElem_mem hk))
    · rw [get_append_right' hk]
      exact List.length_pos_iff.mpr (hs _)
  rw [← append_flatten hpos L.length, take_append_of_le_length (h := le_rfl), List.take_length,
    drop_append_ωSequence]

/-- A letterwise relation between two ω-sequences holds between their prefixes. -/
theorem forall₂_take {R : α → β → Prop} {s : ωSequence α} {t : ωSequence β}
    (h : ∀ k, R (s k) (t k)) (n : ℕ) : List.Forall₂ R (s.take n) (t.take n) := by
  induction n generalizing s t with
  | zero => exact .nil
  | succ n ih => exact .cons (h 0) (ih fun k => h (k + 1))

/-- A letterwise relation between two ω-sequences holds between their segments. -/
theorem forall₂_extract {R : α → β → Prop} {s : ωSequence α} {t : ωSequence β}
    (h : ∀ k, R (s k) (t k)) (m n : ℕ) : List.Forall₂ R (s.extract m n) (t.extract m n) :=
  forall₂_take (fun k => h (k + m)) (n - m)

/-- If corresponding lists of two ω-sequences are related letterwise, so are their
flattenings. -/
theorem forall₂_flatten [Inhabited α] [Inhabited β] {R : α → β → Prop}
    {c : ωSequence (List α)} {M : ωSequence (List β)} (hc : ∀ k, c k ≠ [])
    (h : ∀ k, List.Forall₂ R (c k) (M k)) (i : ℕ) : R (c.flatten i) (M.flatten i) := by
  have hc' : ∀ k, 0 < (c k).length := fun k => List.length_pos_iff.mpr (hc k)
  have hM' : ∀ k, 0 < (M k).length := fun k => (h k).length_eq ▸ hc' k
  have hlen : c.cumLen = M.cumLen := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [cumLen_succ, cumLen_succ, ih, (h n).length_eq]
  have hmono := cumLen_strictMono hc'
  have hlo := Nat.segment_lower_bound hmono cumLen_zero i
  have hup := Nat.segment_upper_bound hmono cumLen_zero i
  rw [cumLen_succ] at hup
  generalize Nat.segment c.cumLen i = k at hlo hup
  obtain ⟨j, hj, hi⟩ : ∃ j, j < (c k).length ∧ i = c.cumLen k + j := ⟨i - c.cumLen k, by omega,
    by omega⟩
  rw [hi, flatten_get_add c hj hc', hlen, flatten_get_add M ((h k).length_eq ▸ hj) hM']
  exact List.forall₂_iff_get.mp (h k) |>.2 j hj _

/-- Regrouping: flattening an ω-sequence of nonempty lists of nonempty lists in two steps is the
same as flattening the sequence of their concatenations. -/
theorem flatten_flatten [Inhabited α] {M : ωSequence (List (List α))} (hM : ∀ k, M k ≠ [])
    (hM' : ∀ k, ∀ w ∈ M k, w ≠ []) :
    M.flatten.flatten = (M.map List.flatten).flatten := by
  have hMpos : ∀ k, 0 < (M k).length := fun k => List.length_pos_iff.mpr (hM k)
  have hF : ∀ i, 0 < (M.flatten i).length := by
    refine (forall_flatten_iff hMpos (fun w => 0 < w.length)).mpr fun k => ?_
    exact List.forall_iff_forall_mem.mpr fun w hw => List.length_pos_iff.mpr (hM' k w hw)
  have hR : ∀ k, 0 < ((M.map List.flatten) k).length := by
    intro k
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hM k)
    rw [get_map]
    exact List.length_pos_iff.mpr fun h0 => hM' k w hw (List.flatten_eq_nil_iff.mp h0 w hw)
  have key : ∀ n, ∃ N, n ≤ N ∧ M.flatten.flatten.take N = (M.map List.flatten).flatten.take N := by
    intro n
    refine ⟨(M.map List.flatten).cumLen n, (cumLen_strictMono hR).id_le n, ?_⟩
    have h₁ := flatten_take hF (M.cumLen n)
    rw [← flatten_take hMpos n, List.flatten_flatten] at h₁
    have h₂ := flatten_take hR n
    have htake : (M.map List.flatten).take n = (M.take n).map List.flatten := by
      apply List.ext_getElem (by simp [length_take])
      intro i hi _
      simp [get_map]
    rw [htake] at h₂
    have h := h₁.symm.trans h₂
    have hlen := congrArg List.length h
    simp only [length_take] at hlen
    rwa [hlen] at h
  refine take_theorem _ _ fun n => ?_
  obtain ⟨N, hN, h⟩ := key n
  rw [← min_eq_right hN, ← take_take, h, take_take]

/-- Flattening the sequence of singleton lists of the letters of `s` gives `s`. -/
theorem flatten_map_singleton [Inhabited α] (s : ωSequence α) :
    (s.map fun a => [a]).flatten = s := by
  have hc : (s.map fun a => [a]).cumLen = id := funext fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [cumLen_succ, ih]; rfl
  ext n
  have := flatten_get_cumLen (s.map fun a => [a]) (n := n) fun _ => Nat.one_pos
  rw [hc] at this
  simpa [get_map] using this

end Cslib.ωSequence
