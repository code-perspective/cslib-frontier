/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
import CslibFrontier.Computability.Languages.Code.SolidBlocks

/-!
# Solid codes of four-block words

Jürgensen and Konstantinidis construct solid codes for the deletion channel `δ(1, l)` from
four-block words [JurgensenKonstantinidis1997, §12, Theorem 12.1, p. 598]. Let
`𝕄 = (ℕ \ {1}) × (ℕ \ {1})`, where `ℕ` denotes the positive integers (p. 516). For a pair
`r = (r₁, r₂) ∈ 𝕄` the codeword is `0^{f(r)} 1^{r₂} 0^{r₁} 1^{g(r)}`, and
`K = {0^{f(r)} 1^{r₂} 0^{r₁} 1^{g(r)} | r ∈ 𝕄}`.

This file proves the exact criterion for `K` to be a solid code, for arbitrary distinct letters
`a`, `b` in place of `0`, `1` and arbitrary `f, g` that are positive on `𝕄`:

  `K` is a solid code iff `r₂' < g(r)` for all `r, r' ∈ 𝕄` with `f(r') ≤ r₁`.

The criterion is stated pairwise on purpose: in this generality the set
`{r₂' | r' ∈ 𝕄, f(r') ≤ r₁}` may be empty (for the linear `f` of Example 12.1 and `r₁ = 2`) or
unbounded (for `f ≡ 1`), so it need not have a maximum. The criterion is original to this file:
the source states only a sufficient condition.

## Deviation from the printed condition

Theorem 12.1 is printed with the hypothesis `g(r) > max G_f(r₂)`, where
`G_f(n) = {r₁ | (r₁, r₂) ∈ 𝕄, f(r₁, r₂) ≤ n}` (p. 597), together with `f(r₁, r₂) = x r₁ + y r₂`
for `x, y ∈ ℕ \ {1}`, `x ≠ y`. With the indices as printed the theorem is false
(`not_isSolid_fourBlockCode_of_printedCondition`), and Example 12.1 (`f = 2 r₁ + 3 r₂`,
`g = ⌊r₁ / 2⌋ + 1`) does not satisfy that hypothesis (for `r = (2, 100)`, `max G_f(100) = 47`).
The roles of `r₁` and `r₂` are swapped in the printed condition: the hypothesis that makes the
theorem true, and that Example 12.1 satisfies, is `r₂' < g(r)` for all `r, r' ∈ 𝕄` with
`f(r') ≤ r₁`. This file
proves the theorem with that hypothesis (`isSolid_fourBlockCode`), and shows that it is also
necessary. The linear shape of `f` and the restrictions `x ≠ y`, `x, y ≥ 2`, `g ≥ 2` are not
needed for solidity; the proof uses only `f, g > 0` on `𝕄`.

The second half of Theorem 12.1 (finite subsets are right `δ(1, l)`-decodable) needs the
SID-channel model of §4 and is not formalized, and neither is the redundancy estimate after
Example 12.1.

## Main definitions

* `Cslib.Language.fourBlockWord`: the word `a^{f(r₁, r₂)} b^{r₂} a^{r₁} b^{g(r₁, r₂)}`.
* `Cslib.Language.fourBlockCode`: the language of these words for `r₁, r₂ ≥ 2`.

## Main results

* `isSolid_fourBlockCode_iff`: the exact criterion above.
* `isSolid_fourBlockCode`: Theorem 12.1 (solid-code part), with the corrected hypothesis.
* `IsSolid.lt_of_fourBlockCode`: the corrected hypothesis is necessary.
* `isSolid_fourBlockCode_example`: the solidity claim of Example 12.1.
* `not_isSolid_fourBlockCode_of_printedCondition`: the printed hypothesis does not suffice.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open List

variable {α : Type*}

/-- The four-block word `a^{f(r₁, r₂)} b^{r₂} a^{r₁} b^{g(r₁, r₂)}` of
[JurgensenKonstantinidis1997, Theorem 12.1, p. 598], with `0 = a` and `1 = b`. -/
def fourBlockWord (a b : α) (f g : ℕ → ℕ → ℕ) (r₁ r₂ : ℕ) : List α :=
  replicate (f r₁ r₂) a ++ (replicate r₂ b ++ (replicate r₁ a ++ replicate (g r₁ r₂) b))

/-- The language `K = {a^{f(r)} b^{r₂} a^{r₁} b^{g(r)} | r = (r₁, r₂) ∈ 𝕄}` of
[JurgensenKonstantinidis1997, Theorem 12.1, p. 598], where `𝕄` is the set of pairs with
`r₁, r₂ ≥ 2`. -/
def fourBlockCode (a b : α) (f g : ℕ → ℕ → ℕ) : Set (List α) :=
  {w | ∃ r₁ r₂, 2 ≤ r₁ ∧ 2 ≤ r₂ ∧ fourBlockWord a b f g r₁ r₂ = w}

/-- Cancelling a block of `c`s: if `c^m x = c^n y` and `y` does not start with `c`, then the block
on the left is the shorter one. -/
private theorem replicate_append_eq_replicate_append {c : α} {m n : ℕ} {x y : List α}
    (h : replicate m c ++ x = replicate n c ++ y) (hy : y.head? ≠ some c) :
    m ≤ n ∧ x = replicate (n - m) c ++ y := by
  induction m generalizing n with
  | zero => simpa using h
  | succ m ih =>
    cases n with
    | zero =>
      subst h
      simp [replicate_succ] at hy
    | succ n =>
      simp only [replicate_succ, cons_append, cons.injEq, true_and] at h
      have := ih h
      exact ⟨by omega, by simpa using this.2⟩

/-- Splitting `c^n z` into a prefix and a suffix: the split point lies in the block or in `z`. -/
private theorem append_eq_replicate_append {c : α} {n : ℕ} {u v z : List α}
    (h : u ++ v = replicate n c ++ z) :
    (∃ i ≤ n, u = replicate i c ∧ v = replicate (n - i) c ++ z) ∨
      ∃ z₁, u = replicate n c ++ z₁ ∧ z = z₁ ++ v := by
  rcases List.append_eq_append_iff.mp h with ⟨w, hw, rfl⟩ | ⟨w, rfl, hz⟩
  · obtain ⟨hlen, hu, hw⟩ := List.replicate_eq_append_iff.mp hw
    exact Or.inl ⟨u.length, by omega, hu, by rw [hw]; congr 2; omega⟩
  · exact Or.inr ⟨w, rfl, hz⟩

private theorem head?_replicate_ne {c d : α} (hcd : c ≠ d) (n : ℕ) :
    (replicate n d).head? ≠ some c := by
  cases n <;> simp [replicate_succ, hcd.symm]

/-- Two words `a^p b^q a^s x` with `q, s > 0` and `x` not starting with `a` agree in `q`, `s`
and `x`. -/
private theorem replicate_three_inj {a b : α} (hab : a ≠ b) {p q s p' q' s' : ℕ}
    {x y : List α} (hq : 0 < q) (hq' : 0 < q') (hs : 0 < s) (hs' : 0 < s')
    (hx : x.head? ≠ some a) (hy : y.head? ≠ some a)
    (h : replicate p a ++ (replicate q b ++ (replicate s a ++ x)) =
      replicate p' a ++ (replicate q' b ++ (replicate s' a ++ y))) :
    q = q' ∧ s = s' ∧ x = y := by
  obtain ⟨-, h₁⟩ := replicate_append_inj_of_head?_ne h (head?_replicate_append_ne hab hq _)
    (head?_replicate_append_ne hab hq' _)
  obtain ⟨rfl, h₂⟩ := replicate_append_inj_of_head?_ne h₁ (head?_replicate_append_ne hab.symm hs _)
    (head?_replicate_append_ne hab.symm hs' _)
  obtain ⟨rfl, rfl⟩ := replicate_append_inj_of_head?_ne h₂ hx hy
  exact ⟨rfl, rfl, rfl⟩

/-- A word `a^p b^q a^s x` with `q, s > 0` is not of the form `a^m b^n`. -/
private theorem replicate_three_ne {a b : α} (hab : a ≠ b) {p q s m n : ℕ} {x : List α}
    (hq : 0 < q) (hs : 0 < s)
    (h : replicate p a ++ (replicate q b ++ (replicate s a ++ x)) =
      replicate m a ++ replicate n b) : False := by
  obtain ⟨-, h⟩ := replicate_append_inj_of_head?_ne h (head?_replicate_append_ne hab hq _)
    (head?_replicate_ne hab n)
  have : a ∈ replicate n b := by
    rw [← h]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hs
    simp [replicate_succ]
  exact hab (List.eq_of_mem_replicate this)

variable {a b : α} {f g : ℕ → ℕ → ℕ}

/-- Infix-freeness of `fourBlockCode`: a four-block word is an infix of another only if they have
the same parameters. -/
private theorem fourBlockWord_infix (hab : a ≠ b) {r₁ r₂ r₁' r₂' : ℕ} (h₁ : 2 ≤ r₁)
    (h₂ : 2 ≤ r₂) (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂') (hf : 0 < f r₁' r₂') (hg : 0 < g r₁' r₂')
    (h : fourBlockWord a b f g r₁' r₂' <:+: fourBlockWord a b f g r₁ r₂) :
    r₁' = r₁ ∧ r₂' = r₂ := by
  obtain ⟨s, t, h⟩ := h
  simp only [fourBlockWord, List.append_assoc] at h
  rcases append_eq_replicate_append h with ⟨i, -, -, h⟩ | ⟨z, -, h⟩
  · obtain ⟨h₂, h₁, -⟩ := replicate_three_inj hab (by omega) (by omega) (by omega) (by omega)
      (head?_replicate_append_ne hab hg _) (head?_replicate_ne hab _) h
    exact ⟨h₁, h₂⟩
  exfalso
  rcases append_eq_replicate_append h.symm with ⟨j, -, -, h⟩ | ⟨z, -, h⟩
  · rcases Nat.eq_zero_or_pos (r₂ - j) with hj | hj
    · rw [hj, replicate_zero, nil_append] at h
      exact replicate_three_ne hab (by omega) (by omega) h
    · have := (replicate_append_inj_of_head?_ne (m := 0) (c := a) (by simpa using h.symm)
        (head?_replicate_append_ne hab hj _) (head?_replicate_append_ne hab (by omega) _)).1
      omega
  rcases append_eq_replicate_append h.symm with ⟨k, -, -, h⟩ | ⟨z, -, h⟩
  · exact replicate_three_ne hab (by omega) (by omega) h
  have : a ∈ replicate (g r₁ r₂) b := by
    rw [h]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hf
    simp [hn, replicate_succ]
  exact hab (List.eq_of_mem_replicate this)

/-- A four-block word with `f > 0` starts with `a`, so a nonempty prefix of it does too. -/
private theorem eq_nil_of_append_eq_fourBlockWord {r₁ r₂ : ℕ} (hf : 0 < f r₁ r₂)
    {v x : List α} (h : v ++ x = fourBlockWord a b f g r₁ r₂) (hv : v.head? ≠ some a) :
    v = [] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hf
  cases v with
  | nil => rfl
  | cons c v =>
    simp only [fourBlockWord, hn, replicate_succ, cons_append, cons.injEq] at h
    simp [h.1] at hv

/-- The overlap case that can occur: a suffix `a^c b^{g(r)}` of `w(r)`, with `c ≤ r₁`, that is a
proper prefix of `w(r')`, forces `f(r') ≤ r₁` and `g(r) ≤ r₂'`. -/
private theorem le_of_replicate_append_eq_fourBlockWord (hab : a ≠ b) {r₁ r₂ r₁' r₂' c : ℕ}
    (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂') (hg : 0 < g r₁ r₂) (hc : c ≤ r₁) {u₃ : List α}
    (h : replicate c a ++ (replicate (g r₁ r₂) b ++ u₃) = fourBlockWord a b f g r₁' r₂') :
    f r₁' r₂' ≤ r₁ ∧ g r₁ r₂ ≤ r₂' := by
  obtain ⟨rfl, h'⟩ := replicate_append_inj_of_head?_ne h (head?_replicate_append_ne hab hg _)
    (head?_replicate_append_ne hab (by omega) _)
  exact ⟨hc, (replicate_append_eq_replicate_append h'
    (head?_replicate_append_ne hab.symm (by omega) _)).1⟩

/-- Overlaps in `fourBlockCode`: if a nonempty proper suffix of `w(r)` is a nonempty proper prefix
of `w(r')`, then `f(r') ≤ r₁` and `g(r) ≤ r₂'`. -/
private theorem fourBlockWord_overlap (hab : a ≠ b) {r₁ r₂ r₁' r₂' : ℕ} (h₁ : 2 ≤ r₁)
    (h₂ : 2 ≤ r₂) (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂') (hf : 0 < f r₁' r₂') (hg : 0 < g r₁ r₂)
    {u₁ u₂ u₃ : List α} (hu₂ : u₂ ≠ []) (hu₃ : u₃ ≠ [])
    (h₁₂ : u₁ ++ u₂ = fourBlockWord a b f g r₁ r₂)
    (h₂₃ : u₂ ++ u₃ = fourBlockWord a b f g r₁' r₂') :
    f r₁' r₂' ≤ r₁ ∧ g r₁ r₂ ≤ r₂' := by
  rw [fourBlockWord] at h₁₂
  rcases append_eq_replicate_append h₁₂ with ⟨i, -, -, rfl⟩ | ⟨z, -, h⟩
  · simp only [fourBlockWord, append_assoc] at h₂₃
    obtain ⟨rfl, rfl, h⟩ := replicate_three_inj hab (by omega) (by omega) (by omega)
      (by omega) (head?_replicate_append_ne hab hg _) (head?_replicate_ne hab _) h₂₃
    simpa [hu₃] using congrArg length h
  rcases append_eq_replicate_append h.symm with ⟨j, -, -, rfl⟩ | ⟨z, -, h⟩
  · rcases Nat.eq_zero_or_pos (r₂ - j) with hj | hj
    · rw [hj, replicate_zero, nil_append] at h₂₃
      rw [append_assoc] at h₂₃
      exact le_of_replicate_append_eq_fourBlockWord hab h₁' h₂' hg le_rfl h₂₃
    · exact absurd (eq_nil_of_append_eq_fourBlockWord hf h₂₃
        (head?_replicate_append_ne hab hj _)) hu₂
  rcases append_eq_replicate_append h.symm with ⟨k, -, -, rfl⟩ | ⟨z, -, h⟩
  · rw [append_assoc] at h₂₃
    exact le_of_replicate_append_eq_fourBlockWord hab h₁' h₂' hg (Nat.sub_le _ _) h₂₃
  obtain ⟨-, -, hu⟩ := List.append_eq_replicate_iff.mp h.symm
  refine absurd (eq_nil_of_append_eq_fourBlockWord hf h₂₃ ?_) hu₂
  rw [hu]
  exact head?_replicate_ne hab _

/-- **[JurgensenKonstantinidis1997, Theorem 12.1, p. 598], solid-code part, with corrected
hypothesis.** For distinct letters `a`, `b` and `f, g` positive on `𝕄`, the language
`K = {a^{f(r)} b^{r₂} a^{r₁} b^{g(r)} | r ∈ 𝕄}` is a solid code if `r₂' < g(r)` whenever
`r, r' ∈ 𝕄` and `f(r') ≤ r₁`.

The source prints the hypothesis as `g(r) > max G_f(r₂)` with `G_f(n) = {r₁ | f(r) ≤ n}`, which
swaps the roles of `r₁` and `r₂` and does not suffice
(`not_isSolid_fourBlockCode_of_printedCondition`); Example 12.1 satisfies the corrected
hypothesis (`isSolid_fourBlockCode_example`). The source also requires `f(r) = x r₁ + y r₂` with
`x, y ≥ 2`, `x ≠ y` and `g ≥ 2`; only positivity of `f` and `g` on `𝕄` is used. -/
theorem isSolid_fourBlockCode (hab : a ≠ b)
    (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 0 < f r₁ r₂) (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 0 < g r₁ r₂)
    (hfg : ∀ r₁ r₂ r₁' r₂', 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ r₁' → 2 ≤ r₂' →
      f r₁' r₂' ≤ r₁ → r₂' < g r₁ r₂) :
    IsSolid (fourBlockCode a b f g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r₁, r₂, h₁, h₂, hw⟩
    have := congrArg length hw
    simp only [fourBlockWord, length_append, length_replicate, length_nil] at this
    omega
  · rintro _ ⟨r₁', r₂', h₁', h₂', rfl⟩ _ ⟨r₁, r₂, h₁, h₂, rfl⟩ h
    obtain ⟨rfl, rfl⟩ :=
      fourBlockWord_infix hab h₁ h₂ h₁' h₂' (hf _ _ h₁' h₂') (hg _ _ h₁' h₂') h
    rfl
  · rintro u₁ u₂ u₃ - hu₂ hu₃ ⟨r₁, r₂, h₁, h₂, h₁₂⟩ ⟨r₁', r₂', h₁', h₂', h₂₃⟩
    obtain ⟨hle, hge⟩ := fourBlockWord_overlap hab h₁ h₂ h₁' h₂' (hf _ _ h₁' h₂')
      (hg _ _ h₁ h₂) hu₂ hu₃ h₁₂.symm h₂₃.symm
    exact absurd (hfg _ _ _ _ h₁ h₂ h₁' h₂' hle) (Nat.not_lt.mpr hge)

/-- In a solid `fourBlockCode`, `f` is positive on `𝕄`. If `f(r') = 0`, then `w(r')` is a proper
infix of `w(r₁' + 1, r₂' + 1)` (when `g(r') = 0`) or overlaps itself in a letter `b`. -/
private theorem IsSolid.pos_of_fourBlockCode (hK : IsSolid (fourBlockCode a b f g))
    {r₁' r₂' : ℕ} (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂') : 0 < f r₁' r₂' := by
  by_contra! hf
  replace hf : f r₁' r₂' = 0 := by omega
  have replicate_append_cons (c : α) (n : ℕ) (x : List α) :
      replicate n c ++ c :: x = c :: (replicate n c ++ x) := by
    induction n <;> simp_all [replicate_succ]
  rcases Nat.eq_zero_or_pos (g r₁' r₂') with hg | hg
  · have h := hK.2.1 _ ⟨r₁', r₂', h₁', h₂', rfl⟩ _ ⟨r₁' + 1, r₂' + 1, by omega, by omega, rfl⟩
      ⟨replicate (f (r₁' + 1) (r₂' + 1)) a ++ [b], a :: replicate (g (r₁' + 1) (r₂' + 1)) b,
        by
          simp only [fourBlockWord, hf, hg, replicate_zero, nil_append, append_nil,
            replicate_succ, cons_append, append_assoc]
          simp only [replicate_append_cons]⟩
    have := congrArg length h
    simp [fourBlockWord, hf, hg] at this
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hg
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (show 0 < r₂' by omega)
    refine hK.2.2 (replicate r₂' b ++ (replicate r₁' a ++ replicate k b)) [b]
      (replicate m b ++ (replicate r₁' a ++ replicate (g r₁' r₂') b)) (by simp; omega)
      (by simp) (by simp; omega) ⟨r₁', r₂', h₁', h₂', ?_⟩ ⟨r₁', r₂', h₁', h₂', ?_⟩
    · simp [fourBlockWord, hf, hk, replicate_succ']
    · simp only [fourBlockWord, hf, replicate_zero, nil_append]
      rw [hm]
      simp [replicate_succ]

/-- The corrected hypothesis of Theorem 12.1 is also necessary (not from the source): if
`fourBlockCode a b f g` is a solid code and `f(r') ≤ r₁`, then `r₂' < g(r)`. Otherwise the
suffix `a^{f(r')} b^{g(r)}` of `w(r)` is a proper prefix of `w(r')`. -/
theorem IsSolid.lt_of_fourBlockCode (hK : IsSolid (fourBlockCode a b f g))
    {r₁ r₂ r₁' r₂' : ℕ} (h₁ : 2 ≤ r₁) (h₂ : 2 ≤ r₂) (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂')
    (hle : f r₁' r₂' ≤ r₁) : r₂' < g r₁ r₂ := by
  have hf := hK.pos_of_fourBlockCode h₁' h₂'
  by_contra hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
  refine hK.2.2 (replicate (f (d + f r₁' r₂') r₂) a ++ (replicate r₂ b ++ replicate d a))
    (replicate (f r₁' r₂') a ++ replicate (g (d + f r₁' r₂') r₂) b)
    (replicate e b ++ (replicate r₁' a ++ replicate (g r₁' r₂') b)) ?_ ?_ ?_
    ⟨_, _, h₁, h₂, ?_⟩ ⟨_, _, h₁', h₂', ?_⟩
  iterate 3 · simp only [ne_eq, append_eq_nil_iff, replicate_eq_nil_iff]; omega
  · simp only [fourBlockWord, replicate_add, append_assoc]
  · have hb : replicate r₂' b = replicate (g (d + f r₁' r₂') r₂) b ++ replicate e b := by
      rw [← replicate_add]
      congr 1
      omega
    simp only [fourBlockWord, hb, append_assoc]

/-- **Solid codes of four-block words, exact criterion** (not from the source; it sharpens
[JurgensenKonstantinidis1997, Theorem 12.1, p. 598]). For distinct letters `a`, `b` and `f, g`
positive on `𝕄`, `fourBlockCode a b f g` is a solid code iff `r₂' < g(r)` for all `r, r' ∈ 𝕄`
with `f(r') ≤ r₁`. -/
theorem isSolid_fourBlockCode_iff (hab : a ≠ b)
    (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 0 < f r₁ r₂) (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 0 < g r₁ r₂) :
    IsSolid (fourBlockCode a b f g) ↔ ∀ r₁ r₂ r₁' r₂', 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ r₁' → 2 ≤ r₂' →
      f r₁' r₂' ≤ r₁ → r₂' < g r₁ r₂ :=
  ⟨fun hK _ _ _ _ h₁ h₂ h₁' h₂' hle => hK.lt_of_fourBlockCode h₁ h₂ h₁' h₂' hle,
    isSolid_fourBlockCode hab hf hg⟩

/-- **[JurgensenKonstantinidis1997, Example 12.1, p. 598]**, the solidity claim. The language
`{0^{2r₁ + 3r₂} 1^{r₂} 0^{r₁} 1^{⌊r₁/2⌋ + 1} | r₁, r₂ ≥ 2}` is a solid code. -/
theorem isSolid_fourBlockCode_example :
    IsSolid (fourBlockCode false true (fun r₁ r₂ => 2 * r₁ + 3 * r₂) fun r₁ _ => r₁ / 2 + 1) :=
  isSolid_fourBlockCode Bool.false_ne_true (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
    fun _ _ _ _ _ _ _ _ _ => by omega

/-- The hypothesis of [JurgensenKonstantinidis1997, Theorem 12.1, p. 598] as printed,
`g(r) > max G_f(r₂)` with `G_f(n) = {r₁ | (r₁, r₂) ∈ 𝕄, f(r₁, r₂) ≤ n}` (p. 597), does not make
`K` a solid code. Take `f(r) = 2r₁ + 3r₂` (as in Example 12.1) and `g(r) = ⌊r₂/2⌋ + 1`: then
`g(r)` exceeds every element of `G_f(r₂)`, but `K` is not a solid code. For `r = (22, 10)` and
`r' = (2, 6)` (where `G_f(10) = {2}` is nonempty), the suffix `0^{22} 1^6` of `w(r)` is a proper
prefix of `w(r')`. -/
theorem not_isSolid_fourBlockCode_of_printedCondition :
    (∀ r₁ r₂ r₁' r₂', 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ r₁' → 2 ≤ r₂' →
      2 * r₁' + 3 * r₂' ≤ r₂ → r₁' < r₂ / 2 + 1) ∧
    ¬ IsSolid (fourBlockCode false true (fun r₁ r₂ => 2 * r₁ + 3 * r₂) fun _ r₂ => r₂ / 2 + 1) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by omega, fun hK => absurd
    (hK.lt_of_fourBlockCode (r₁ := 22) (r₂ := 10) (r₁' := 2) (r₂' := 6) (by omega) (by omega)
      (by omega) (by omega) (by omega)) (by omega)⟩

end Cslib.Language
