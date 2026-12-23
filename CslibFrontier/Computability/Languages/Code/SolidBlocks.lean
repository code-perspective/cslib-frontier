/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Solid codes inside `a⁺b⁺`

For any letters `a` and `b`, a solid code contains at most one word of the form `a^m b^n` with
`m, n ≥ 1`. Jürgensen and Konstantinidis state this for `a = 0`, `b = 1` in the remark following
their Lemma 11.1 on solid codes in `0⁺X*1⁺`: for the case `k = 0`, `|C ∩ 0⁺1⁺| ≤ 1`
[JurgensenKonstantinidis1997, §11, p. 592]. That remark states only this bound.

The converse is not taken from the source (the printed converse part of Lemma 11.1 is for positive
`k`). It is an elementary consequence of the definition of a solid code: for distinct letters `a`
and `b`, the word `a^m b^n` has no nonempty proper border, so the singleton `{a^m b^n}` is a solid
code. Together: for `a ≠ b`, a language contained in `a⁺b⁺` is a solid code iff it has at most one
element; the forward direction is the cited bound, the reverse direction the elementary converse.

## Main definitions

* `Cslib.Language.posPowAppend`: the language `a⁺b⁺` of words `a^m b^n` with `m, n ≥ 1`.
* `Cslib.Language.posPowWrap`: the language `a⁺ w b⁺` of words `a^m w b^n` with `m, n ≥ 1`.

## Main results

* `IsSolid.subsingleton_inter_posPowAppend`: a solid code contains at most one word of `a⁺b⁺`.
* `IsSolid.subsingleton_inter_posPowWrap`: more generally, at most one word of `a⁺ w b⁺` (not
  from the source; used for the general Lemma 11.1 in `SolidAltBlocks.lean`).
* `isSolid_singleton_replicate_append_replicate`: `{a^m b^n}` is a solid code for `a ≠ b` and
  `m, n ≥ 1` (elementary, not from the source).
* `replicate_append_inj_of_head?_ne`, `head?_replicate_append_ne`: cancelling a leading block of
  one letter (shared with `SolidAltBlocks.lean` and `SolidFourBlocks.lean`).
* `isSolid_iff_subsingleton_of_subset_posPowAppend`: for `a ≠ b`, a language inside `a⁺b⁺` is a
  solid code iff it has at most one element.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- The language `a⁺b⁺` of words `a^m b^n` with `m, n ≥ 1`: a positive power of `a` followed by a
positive power of `b`. -/
def posPowAppend (a b : α) : Set (List α) :=
  {w | ∃ m n, 0 < m ∧ 0 < n ∧ w = List.replicate m a ++ List.replicate n b}

/-- The language `a⁺ w b⁺` of words `a^m w b^n` with `m, n ≥ 1`: the fixed word `w` between a
positive power of `a` and a positive power of `b`. -/
def posPowWrap (a : α) (w : List α) (b : α) : Set (List α) :=
  {u | ∃ m n, 0 < m ∧ 0 < n ∧ u = List.replicate m a ++ w ++ List.replicate n b}

@[simp]
theorem posPowWrap_nil (a b : α) : posPowWrap a [] b = posPowAppend a b := by
  simp [posPowWrap, posPowAppend]

private theorem replicate_append_replicate_infix {a b : α} {w : List α} {m n p q : ℕ}
    (hmp : m ≤ p) (hnq : n ≤ q) :
    List.replicate m a ++ w ++ List.replicate n b <:+:
      List.replicate p a ++ w ++ List.replicate q b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmp
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hnq
  refine ⟨List.replicate d a, List.replicate e b, ?_⟩
  rw [Nat.add_comm m d, List.replicate_add, List.replicate_add]
  simp only [List.append_assoc]

/-- For any letters `a`, `b` and any word `w`, a solid code contains at most one word of
`a⁺ w b⁺`. Two such words `a^m w b^n` and `a^p w b^q` with `m ≤ p` are either an infix of each
other (if `n ≤ q`) or overlap in `a^m w b^q` (if `q < n`). This generalizes the case `w = []`
stated in the source (`IsSolid.subsingleton_inter_posPowAppend`); it is the uniqueness step of
Lemma 11.1 in `SolidAltBlocks.lean`, proved here, not taken from the source. -/
theorem IsSolid.subsingleton_inter_posPowWrap {K : Set (List α)} (hK : IsSolid K) (a : α)
    (w : List α) (b : α) : (K ∩ posPowWrap a w b).Subsingleton := by
  rintro x ⟨hx, m, n, hm, hn, rfl⟩ y ⟨hy, p, q, hp, hq, rfl⟩
  wlog hmp : m ≤ p generalizing m n p q
  · exact (this p q hp hq hy m n hm hn hx (by omega)).symm
  rcases lt_or_ge q n with hqn | hnq
  · rcases hmp.eq_or_lt with rfl | hmp'
    · exact (hK.2.1 _ hy _ hx (replicate_append_replicate_infix le_rfl hqn.le)).symm
    exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmp'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hqn
    refine hK.2.2 (List.replicate (d + 1) a) (List.replicate m a ++ w ++ List.replicate q b)
      (List.replicate (e + 1) b) (by simp) (by simp; omega) (by simp) ?_ ?_
    · rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, Nat.add_comm (d + 1) m,
        ← Nat.add_assoc]
      exact hy
    · rw [List.append_assoc, ← List.replicate_add, ← Nat.add_assoc]
      exact hx
  · exact hK.2.1 _ hx _ hy (replicate_append_replicate_infix hmp hnq)

/-- **[JurgensenKonstantinidis1997, §11, remark following Lemma 11.1 (case `k = 0`), p. 592]** For
any letters `a` and `b`, a solid code contains at most one word of `a⁺b⁺`. The source states
`|C ∩ 0⁺1⁺| ≤ 1` over the alphabet `{0, 1}`. -/
theorem IsSolid.subsingleton_inter_posPowAppend {K : Set (List α)} (hK : IsSolid K) (a b : α) :
    (K ∩ posPowAppend a b).Subsingleton := by
  simpa using hK.subsingleton_inter_posPowWrap a [] b

/-- Cancelling a leading block of `c`s: if `c^m x = c^n y` and neither `x` nor `y` starts with
`c`, then `m = n` and `x = y`. -/
theorem replicate_append_inj_of_head?_ne {c : α} {m n : ℕ} {x y : List α}
    (h : List.replicate m c ++ x = List.replicate n c ++ y) (hx : x.head? ≠ some c)
    (hy : y.head? ≠ some c) : m = n ∧ x = y := by
  wlog hmn : m ≤ n generalizing m n x y
  · obtain ⟨h₁, h₂⟩ := this h.symm hy hx (by omega)
    exact ⟨h₁.symm, h₂.symm⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [List.replicate_add, List.append_assoc] at h
  have h := List.append_cancel_left h
  cases e with
  | zero => simpa using h
  | succ e => simp [h, List.replicate_succ] at hx

/-- A word starting with a positive block of `d`s does not start with a letter `c ≠ d`. -/
theorem head?_replicate_append_ne {c d : α} (hcd : c ≠ d) {n : ℕ} (hn : 0 < n)
    (x : List α) : (List.replicate n d ++ x).head? ≠ some c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simpa [List.replicate_succ] using hcd.symm

/-- A word `a^m b^n` with `a ≠ b` and `m, n ≥ 1` has no nonempty proper border. -/
private theorem not_overlap_replicate_append_replicate {a b : α} (hab : a ≠ b) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ [])
    (h₁₂ : u₁ ++ u₂ = List.replicate m a ++ List.replicate n b)
    (h₂₃ : u₂ ++ u₃ = List.replicate m a ++ List.replicate n b) : False := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rcases List.append_eq_append_iff.mp h₁₂ with ⟨c, hc, rfl⟩ | ⟨c, rfl, hc⟩
  · -- `u₁ c = a^m` and `u₂ = c b^n`: cancelling `c = a^|c|` leaves a word starting with both
    -- `b` and `a`.
    obtain ⟨hlen, -, hc⟩ := List.replicate_eq_append_iff.mp hc
    have hu₁ := List.length_pos_iff.mpr h₁
    obtain ⟨k, hk⟩ : ∃ k, 0 + m + 1 = c.length + (k + 1) := ⟨u₁.length - 1, by omega⟩
    rw [hc, hk, List.replicate_add c.length, List.append_assoc, List.append_assoc] at h₂₃
    have h := congrArg List.head? (List.append_cancel_left h₂₃)
    simp only [Nat.zero_add, List.replicate_succ, List.cons_append, List.head?_cons,
      Option.some.injEq] at h
    exact hab h.symm
  · -- `b^n = c u₂` with `u₂ ≠ []`, so `u₂ u₃` starts with `b` and with `a`.
    obtain ⟨-, -, hu₂⟩ := List.replicate_eq_append_iff.mp hc
    obtain ⟨k, hk⟩ : ∃ k, u₂.length = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr h₂).ne'
    rw [hu₂, hk] at h₂₃
    have h := congrArg List.head? h₂₃
    simp only [Nat.zero_add, List.replicate_succ, List.cons_append, List.head?_cons,
      Option.some.injEq] at h
    exact hab h.symm

/-- For distinct letters `a` and `b` and `m, n ≥ 1`, the singleton `{a^m b^n}` is a solid code.
This is an elementary consequence of the definition of `IsSolid`, not a result cited from the
source: `a^m b^n` is nonempty and has no nonempty proper border. -/
theorem isSolid_singleton_replicate_append_replicate {a b : α} (hab : a ≠ b) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) : IsSolid {List.replicate m a ++ List.replicate n b} := by
  refine ⟨fun h => ?_, fun x hx y hy _ => hx.trans hy.symm, ?_⟩
  · have := congrArg List.length (Set.mem_singleton_iff.mp h)
    simp at this
    omega
  · intro u₁ u₂ u₃ h₁ h₂ _ h₁₂ h₂₃
    exact not_overlap_replicate_append_replicate hab hm hn h₁ h₂ h₁₂ h₂₃

/-- For distinct letters `a` and `b`, a language contained in `a⁺b⁺` is a solid code iff it has at
most one element. The forward direction is the bound `|C ∩ 0⁺1⁺| ≤ 1` from the remark following
Lemma 11.1 (case `k = 0`) **[JurgensenKonstantinidis1997, §11, p. 592]**, via
`IsSolid.subsingleton_inter_posPowAppend`. The reverse direction is not from the source: it is an
elementary consequence of the definition, via `isSolid_singleton_replicate_append_replicate`. -/
theorem isSolid_iff_subsingleton_of_subset_posPowAppend {a b : α} (hab : a ≠ b)
    {K : Set (List α)} (hK : K ⊆ posPowAppend a b) : IsSolid K ↔ K.Subsingleton := by
  refine ⟨fun h => fun x hx y hy =>
    h.subsingleton_inter_posPowAppend a b ⟨hx, hK hx⟩ ⟨hy, hK hy⟩, fun h => ?_⟩
  rcases h.eq_empty_or_singleton with rfl | ⟨w, rfl⟩
  · exact ⟨id, fun x hx => hx.elim, fun _ _ _ _ _ _ hx => hx.elim⟩
  · obtain ⟨m, n, hm, hn, rfl⟩ := hK (Set.mem_singleton _)
    exact isSolid_singleton_replicate_append_replicate hab hm hn

end Cslib.Language
