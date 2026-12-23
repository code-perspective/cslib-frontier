/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidAltBlocks
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Non-extendable solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` (Theorem 11.8)

Jürgensen and Konstantinidis classify the solid codes `C ⊆ 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` over `X = {0, 1}`
that are not a proper subset of another solid code `C' ⊆ 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`
[JurgensenKonstantinidis1997, §11, Theorem 11.8, p. 593]. In terms of the sets
`N_k = blockShapes 0 1 C k` and the maps `f`, `g` of Lemma 11.1 (`SolidAltBlocks.lean`), such a
`C` is of one of five types; writing a pair `(j, i) ∈ N₁` for the shape `0⁺1^j0^i1⁺`:

* `O`: `N₀ = {()}`, `N₁ = N₂ = ⋯ = ∅`, and `f₀() = 1` or `g₀() = 1`;
* `FF`: `N₀ = {()}`, `f₀() > 1`, `g₀() > 1`, `N₁ = {1, …, g₀() - 1} × {1, …, f₀() - 1}`,
  `N₂ = N₃ = ⋯ = ∅`;
* `II`: `N₀ = ∅`, `N₁ = ℕ × ℕ`, `N₂ = N₃ = ⋯ = ∅`;
* `IF`: `N₀ = ∅`, `N₁ = {1, …, m - 1} × ℕ` for some `m > 1`, `N₂ = N₃ = ⋯ = ∅`, and there are
  infinitely many `i` with `g₁(j, i) = m` for some `j`;
* `FI`: `N₀ = ∅`, `N₁ = ℕ × {1, …, n - 1}` for some `n > 1`, `N₂ = N₃ = ⋯ = ∅`, and there are
  infinitely many `j` with `f₁(j, i) = n` for some `i`.

Here `ℕ` denotes the positive integers. The source also lists `Sol(N, f, g)` in the types `FF`,
`II`, `IF`, `FI`; it is already part of "`f` and `g` as in Lemma 11.1", so it is stated once, in
the theorem, and not repeated in `NonExtendableType.Holds`.

The chapter gives no proof (it refers to [55]); **the proof in this file is original**. It works
for arbitrary distinct letters `a`, `b` (in place of `0`, `1`) of an arbitrary alphabet. Its
steps are:

* Two words `a^n b^m` and `a^f b^j a^i b^g` (all exponents positive) form a solid code iff
  `j < m` and `i < n`; and for `k = 1` the solidity condition says `y₂ < f₁(x)` or `x₁ < g₁(y)`
  for all `x, y ∈ N₁` (`solidityConditionAt_one_iff`).
* A word `a^F b^j a^i b^G` of a new shape `(j, i)` can be added to `C` as soon as some shape
  `(j', i') ∈ N₁` has `j ≤ j'`, some shape `(j'', i'') ∈ N₁` has `i ≤ i''`, and `j < m` and
  `i < n` if `C` contains `a^n b^m` (choose `F` and `G` large). Hence a non-extendable `C` has a
  "rectangular" `N₁`; the boundary cases give the types, and the infinitude conditions of `IF`
  and `FI` are exactly what prevents adding a shape just outside the rectangle.

## Main definitions

* `Cslib.Language.twoOrFourBlocks`: the language `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`.
* `Cslib.Language.NonExtendableType`: the five type names `O`, `FF`, `II`, `IF`, `FI`.
* `Cslib.Language.NonExtendableType.Holds`: the conditions of each type on `(N, f, g)`.

## Main results

* `Cslib.Language.maximal_isSolid_twoOrFourBlocks_iff`: Theorem 11.8.
* `Cslib.Language.solidityConditionAt_one_iff`: the solidity condition for `k = 1`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open List

variable {α : Type*}

/-- The language `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of [JurgensenKonstantinidis1997, Theorem 11.8, p. 593]
(`0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` there, with `0 = a`, `1 = b`): the words `a^m b^n` and `a^m b^j a^i b^n`
with positive exponents. -/
def twoOrFourBlocks (a b : α) : Set (List α) :=
  {w | ∃ m n, 0 < m ∧ 0 < n ∧ w = altBlockWord a b m [] n} ∪
    {w | ∃ m j i n, 0 < m ∧ 0 < j ∧ 0 < i ∧ 0 < n ∧ w = altBlockWord a b m [j, i] n}

/-- The five types `O`, `FF`, `II`, `IF`, `FI` of non-extendable solid codes in
`0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` [JurgensenKonstantinidis1997, Theorem 11.8, p. 593]. -/
inductive NonExtendableType
  /-- Type `O`: one word `0^{f₀()} 1^{g₀()}` with `f₀() = 1` or `g₀() = 1`. -/
  | O
  /-- Type `FF`: one word `0^n 1^m` and the full finite rectangle of shapes below it. -/
  | FF
  /-- Type `II`: every shape `0⁺1^j0^i1⁺` occurs. -/
  | II
  /-- Type `IF`: the shapes with `j < m`, for some `m > 1`. -/
  | IF
  /-- Type `FI`: the shapes with `i < n`, for some `n > 1`. -/
  | FI

/-- The conditions on `(N, f, g)` of each type of [JurgensenKonstantinidis1997, Theorem 11.8,
p. 593]. A shape `0⁺1^j0^i1⁺` is the pair `x` with `x 0 = j` and `x 1 = i`; `ℕ` there is the set
of positive integers, and `Fin.elim0` is the empty tuple `()`. The solidity condition, which the
source also lists for `FF`, `II`, `IF`, `FI`, is not repeated here (see
`maximal_isSolid_twoOrFourBlocks_iff`). -/
def NonExtendableType.Holds (N : (k : ℕ) → Set (Fin (2 * k) → ℕ))
    (f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ) : NonExtendableType → Prop
  | .O => N 0 = Set.univ ∧ (∀ k, 1 ≤ k → N k = ∅) ∧ (f 0 Fin.elim0 = 1 ∨ g 0 Fin.elim0 = 1)
  | .FF => N 0 = Set.univ ∧ 1 < f 0 Fin.elim0 ∧ 1 < g 0 Fin.elim0 ∧
      N 1 = {x | 0 < x 0 ∧ x 0 < g 0 Fin.elim0 ∧ 0 < x 1 ∧ x 1 < f 0 Fin.elim0} ∧
      ∀ k, 2 ≤ k → N k = ∅
  | .II => N 0 = ∅ ∧ N 1 = {x | 0 < x 0 ∧ 0 < x 1} ∧ ∀ k, 2 ≤ k → N k = ∅
  | .IF => N 0 = ∅ ∧ (∃ m, 1 < m ∧ N 1 = {x | 0 < x 0 ∧ x 0 < m ∧ 0 < x 1} ∧
      {i | ∃ x ∈ N 1, x 1 = i ∧ g 1 x = m}.Infinite) ∧ ∀ k, 2 ≤ k → N k = ∅
  | .FI => N 0 = ∅ ∧ (∃ n, 1 < n ∧ N 1 = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < n} ∧
      {j | ∃ x ∈ N 1, x 0 = j ∧ f 1 x = n}.Infinite) ∧ ∀ k, 2 ≤ k → N k = ∅

variable {a b : α}

private theorem replicate_append_replicate_inj (hab : a ≠ b) {p q p' q' : ℕ} :
    replicate p a ++ replicate q b = replicate p' a ++ replicate q' b ↔ p = p' ∧ q = q' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨rfl, h⟩ := replicate_append_inj_of_head?_ne h
    (by cases q <;> simp [replicate_succ, hab.symm])
    (by cases q' <;> simp [replicate_succ, hab.symm])
  exact ⟨rfl, by simpa using congrArg length h⟩

/-- **The solidity condition for `k = 1`** [JurgensenKonstantinidis1997, p. 592]: for pairs
`x = (x₁, x₂)`, `Sol` at `k = 1` says `y₂ < f(x)` or `x₁ < g(y)` for all `x, y ∈ N` (otherwise
`a^{f(x)} b^{g(y)}` lies in both sets of the condition). This reformulation is not stated in the
source. -/
theorem solidityConditionAt_one_iff (hab : a ≠ b) {N : Set (Fin (2 * 1) → ℕ)}
    {f g : (Fin (2 * 1) → ℕ) → ℕ} :
    SolidityConditionAt a b 1 N f g ↔ ∀ x ∈ N, ∀ y ∈ N, y 1 < f x ∨ x 0 < g y := by
  have key : ∀ (x y : Fin (2 * 1) → ℕ) (c e : ℕ),
      replicate c a ++ (replicate (f x) a ++ altBlocks b a ((ofFn x).take (2 * 1 - 1))) =
        altBlocks a b ((ofFn y).drop (2 * (1 - 1 + 1) - 1)) ++ replicate (g y) b ++
          replicate e b ↔ c + f x = y 1 ∧ x 0 = g y + e := by
    intro x y c e
    simp only [ofFn_succ, ofFn_zero, Nat.reduceMul, Nat.add_one_sub_one, Nat.sub_self,
      Nat.zero_add, Nat.mul_one, take_succ_cons, take_zero, drop_succ_cons, drop_zero,
      altBlocks_cons, altBlocks_nil, append_nil, Fin.succ_zero_eq_one]
    rw [← append_assoc, ← replicate_add, append_assoc, ← replicate_add,
      replicate_append_replicate_inj hab]
    exact Iff.rfl
  constructor
  · intro h x hx y hy
    by_contra! hc
    exact h x hx y hy 1 le_rfl le_rfl (y 1 - f x) (x 0 - g y)
      ((key x y _ _).2 ⟨by omega, by omega⟩)
  · intro h x hx y hy t ht htk c e he
    obtain rfl : t = 1 := by omega
    have := (key x y c e).1 he
    rcases h x hx y hy with h | h <;> omega

/-- With positive exponents and an even number of inner blocks, `altBlockWord` is injective. -/
private theorem altBlockWord_inj (hab : a ≠ b) {m n m' n' : ℕ} {X Y : List ℕ} (hm : 0 < m)
    (hn : 0 < n) (hm' : 0 < m') (hn' : 0 < n') (hX : ∀ z ∈ X, 0 < z) (hY : ∀ z ∈ Y, 0 < z)
    (hXe : Even X.length) (hYe : Even Y.length)
    (h : altBlockWord a b m X n = altBlockWord a b m' Y n') : m = m' ∧ X = Y ∧ n = n' := by
  rw [altBlockWord_eq_altBlocks a b m hXe, altBlockWord_eq_altBlocks a b m' hYe] at h
  obtain ⟨rfl, h'⟩ := cons_eq_cons.mp <| altBlocks_injective hab
    (forall_mem_cons.2 ⟨hm, forall_mem_append.2 ⟨hX, by simpa using hn⟩⟩)
    (forall_mem_cons.2 ⟨hm', forall_mem_append.2 ⟨hY, by simpa using hn'⟩⟩) h
  obtain ⟨rfl, h''⟩ := append_inj' h' rfl
  simp_all

private theorem altBlockWord_two_ne_four (hab : a ≠ b) {n m f j i g : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hf : 0 < f) (hj : 0 < j) (hi : 0 < i) (hg : 0 < g) :
    altBlockWord a b n [] m ≠ altBlockWord a b f [j, i] g := fun h => by
  have := (altBlockWord_inj hab hn hm hf hg (by simp) (by simp [hj, hi]) (by simp) ⟨1, rfl⟩ h).2.1
  simp at this

/-- Two words `a^f b^j a^i b^g` and `a^{f'} b^{j'} a^{i'} b^{g'}` of a solid code satisfy
`i' < f` or `j < g'`: otherwise `a^f b^{g'}` is a border between them. -/
private theorem IsSolid.lt_or_lt_of_four {D : Set (List α)} (hD : IsSolid D)
    {f j i g f' j' i' g' : ℕ} (hf : 0 < f) (hi : 0 < i) (hf' : 0 < f')
    (h : altBlockWord a b f [j, i] g ∈ D) (h' : altBlockWord a b f' [j', i'] g' ∈ D) :
    i' < f ∨ j < g' := by
  by_contra! hc
  obtain ⟨d, rfl⟩ : ∃ d, i' = d + f := ⟨i' - f, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = g' + e := ⟨j - g', by omega⟩
  refine hD.2.2 (replicate f' a ++ replicate j' b ++ replicate d a)
    (replicate f a ++ replicate g' b) (replicate e b ++ replicate i a ++ replicate g b)
    (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_
  · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
      append_nil] using h'
  · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
      append_nil] using h

/-- If a solid code contains `a^n b^m` and `a^f b^j a^i b^g`, then `j < m` and `i < n`:
otherwise one word is an infix of the other, or they overlap. -/
private theorem IsSolid.lt_and_lt_of_two_four (hab : a ≠ b) {D : Set (List α)}
    (hD : IsSolid D) {n m f j i g : ℕ} (hn : 0 < n) (hm : 0 < m) (hf : 0 < f) (hj : 0 < j)
    (hi : 0 < i) (hg : 0 < g) (h₂ : altBlockWord a b n [] m ∈ D)
    (h₄ : altBlockWord a b f [j, i] g ∈ D) : j < m ∧ i < n := by
  have hne := altBlockWord_two_ne_four hab hn hm hf hj hi hg
  constructor
  · by_contra! hmj
    obtain ⟨e, rfl⟩ : ∃ e, j = m + e := ⟨j - m, by omega⟩
    rcases le_or_gt n f with hnf | hfn
    · obtain ⟨d, rfl⟩ : ∃ d, f = d + n := ⟨f - n, by omega⟩
      refine hne (hD.2.1 _ h₂ _ h₄ ⟨replicate d a, replicate e b ++ replicate i a ++
        replicate g b, ?_⟩)
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil]
    · obtain ⟨d, rfl⟩ : ∃ d, n = d + f := ⟨n - f, by omega⟩
      refine hD.2.2 (replicate d a) (replicate f a ++ replicate m b)
        (replicate e b ++ replicate i a ++ replicate g b) (by simp; omega) (by simp; omega)
        (by simp; omega) ?_ ?_
      · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
          append_nil] using h₂
      · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
          append_nil] using h₄
  · by_contra! hni
    obtain ⟨d, rfl⟩ : ∃ d, i = d + n := ⟨i - n, by omega⟩
    rcases le_or_gt m g with hmg | hgm
    · obtain ⟨e, rfl⟩ : ∃ e, g = m + e := ⟨g - m, by omega⟩
      refine hne (hD.2.1 _ h₂ _ h₄ ⟨replicate f a ++ replicate j b ++ replicate d a,
        replicate e b, ?_⟩)
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil]
    · obtain ⟨e, rfl⟩ : ∃ e, m = g + e := ⟨m - g, by omega⟩
      refine hD.2.2 (replicate f a ++ replicate j b ++ replicate d a)
        (replicate n a ++ replicate g b) (replicate e b) (by simp; omega) (by simp; omega)
        (by simp; omega) ?_ ?_
      · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
          append_nil] using h₄
      · simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
          append_nil] using h₂

/-- No nonempty suffix of `a^n b^m` is a prefix of `a^f b^j a^i b^g` when `j < m`. -/
private theorem not_suffix_two_prefix_four (hab : a ≠ b) {n m f j i g : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hf : 0 < f) (hj : 0 < j) (hi : 0 < i) (hg : 0 < g) (hjm : j < m)
    {p u r : List α} (hu : u ≠ []) (h₂ : p ++ u = altBlockWord a b n [] m)
    (h₄ : u ++ r = altBlockWord a b f [j, i] g) : False := by
  rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at h₂
  rw [altBlockWord_eq_altBlocks a b f ⟨1, rfl⟩] at h₄
  obtain ⟨P₁, x, P₂, Q₁, y, Q₂, c, d, hX, hY, hQ, -, -, -, hdx, hPQ, -⟩ :=
    exists_border hab (by simp [hf, hg, hj, hi])
      (by simp [hn, hm]) hu h₄ h₂
  rcases Q₁ with _ | ⟨q, _ | ⟨q', Q₁⟩⟩
  · simp only [nil_append, cons.injEq] at hY
    obtain ⟨rfl, rfl⟩ := hY
    rcases P₁ with _ | ⟨p₁, _ | ⟨p₂, P₁⟩⟩
    · simp at hPQ
    · simp only [cons_append, nil_append, cons.injEq, and_true] at hPQ hX
      obtain ⟨rfl, rfl⟩ := hPQ
      omega
    · simp at hPQ
  · simp at hQ
  · have := congrArg length hY
    simp at this

/-- No nonempty suffix of `a^f b^j a^i b^g` is a prefix of `a^n b^m` when `i < n`. -/
private theorem not_suffix_four_prefix_two (hab : a ≠ b) {n m f j i g : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hf : 0 < f) (hj : 0 < j) (hi : 0 < i) (hg : 0 < g) (hin : i < n)
    {p u r : List α} (hu : u ≠ []) (h₄ : p ++ u = altBlockWord a b f [j, i] g)
    (h₂ : u ++ r = altBlockWord a b n [] m) : False := by
  rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at h₂
  rw [altBlockWord_eq_altBlocks a b f ⟨1, rfl⟩] at h₄
  obtain ⟨P₁, x, P₂, Q₁, y, Q₂, c, d, hX, hY, hQ, -, hcy, -, -, hPQ, -⟩ :=
    exists_border hab (by simp [hn, hm])
      (by simp [hf, hg, hj, hi]) hu h₂ h₄
  rcases Q₁ with _ | ⟨q, _ | ⟨q', _ | ⟨q'', Q₁⟩⟩⟩
  · simp only [nil_append, cons_append, cons.injEq] at hY
    obtain ⟨rfl, rfl⟩ := hY
    have h₁ := congrArg length hX
    have h₂ := congrArg length hPQ
    simp only [length_cons, length_append, length_nil] at h₁ h₂
    omega
  · simp at hQ
  · simp only [cons_append, nil_append, cons.injEq] at hY
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hY
    rcases P₁ with _ | ⟨p₁, _ | ⟨p₂, P₁⟩⟩
    · simp at hPQ
    · simp only [cons_append, nil_append, cons.injEq, and_true] at hPQ hX
      obtain ⟨rfl, rfl⟩ := hPQ
      have := hX.1
      omega
    · simp at hPQ
  · have := congrArg length hY
    simp only [length_cons, length_append, length_nil, Nat.even_iff] at this hQ
    omega

/-- `a^n b^m` is not an infix of `a^f b^j a^i b^g` when `j < m` and `i < n`. -/
private theorem not_infix_two_four (hab : a ≠ b) {n m f j i g : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hf : 0 < f) (hj : 0 < j) (hi : 0 < i) (hg : 0 < g) (hjm : j < m) (hin : i < n) :
    ¬ altBlockWord a b n [] m <:+: altBlockWord a b f [j, i] g := by
  rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩, altBlockWord_eq_altBlocks a b f ⟨1, rfl⟩]
  intro h
  obtain ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, hY, hdq, hLQ, hQe, hcy, hX⟩ :=
    exists_of_altBlocks_infix hab (by simp [hn, hm])
      (by simp [hf, hg, hj, hi]) (by simp) h
  simp only [nil_append, cons.injEq] at hX
  obtain ⟨rfl, rfl⟩ := hX
  obtain ⟨rfl, -⟩ := append_inj' (hLQ.trans (by simp : Q₁ ++ y :: [m] = (Q₁ ++ [y]) ++ [m])) rfl
  rcases Q₁ with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, Q₁⟩⟩⟩
  · simp only [nil_append, cons_append, cons.injEq] at hY
    simp only [nil_append, singleton_append, cons.injEq, and_true] at hLQ
    omega
  · simp at hQe
  · simp only [cons_append, nil_append, cons.injEq] at hY
    omega
  · have := congrArg length hY
    simp at this
    omega

/-- `a^f b^j a^i b^g` is never an infix of `a^n b^m`. -/
private theorem not_infix_four_two (hab : a ≠ b) {n m f j i g : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hf : 0 < f) (hj : 0 < j) (hi : 0 < i) (hg : 0 < g) :
    ¬ altBlockWord a b f [j, i] g <:+: altBlockWord a b n [] m := by
  rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩, altBlockWord_eq_altBlocks a b f ⟨1, rfl⟩]
  intro h
  obtain ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, hY, -, hLQ, -, -, hX⟩ :=
    exists_of_altBlocks_infix hab (by simp [hf, hg, hj, hi])
      (by simp [hn, hm]) (by simp) h
  have h₁ := congrArg length hY
  have h₂ := congrArg length hLQ
  have h₃ := congrArg length hX
  simp only [length_cons, length_append, length_nil] at h₁ h₂ h₃
  omega

/-- Adding `a^n b^m` to a solid code of words `a^f b^j a^i b^g` with `j < m` and `i < n` keeps
it solid: `a^n b^m` is not an infix of such a word (nor conversely), and the two words do not
overlap. Conversely (a step proved in this file), `j < m` and `i < n` are necessary for the two
words to lie in one solid code. This step of the proof of Theorem 11.8 is not stated in the
source. -/
theorem isSolid_insert_altBlockWord_two (hab : a ≠ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {B : Set (List α)} (hB : IsSolid B)
    (hB₄ : ∀ w ∈ B, ∃ f j i g, 0 < f ∧ 0 < j ∧ 0 < i ∧ 0 < g ∧ j < m ∧ i < n ∧
      w = altBlockWord a b f [j, i] g) :
    IsSolid (insert (altBlockWord a b n [] m) B) := by
  have h₂ : IsSolid {altBlockWord a b n [] m} := by
    simpa using isSolid_singleton_replicate_append_replicate hab hn hm
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · exact h₂.1 h
    · exact hB.1 h
  · rintro x (rfl | hx) y (rfl | hy) hxy
    · rfl
    · obtain ⟨f, j, i, g, hf, hj, hi, hg, hjm, hin, rfl⟩ := hB₄ y hy
      exact (not_infix_two_four hab hn hm hf hj hi hg hjm hin hxy).elim
    · obtain ⟨f, j, i, g, hf, hj, hi, hg, -, -, rfl⟩ := hB₄ x hx
      exact (not_infix_four_two hab hn hm hf hj hi hg hxy).elim
    · exact hB.2.1 x hx y hy hxy
  · rintro u₁ u₂ u₃ h₁ hu₂ h₃ (hx | hx) (hy | hy)
    · exact h₂.2.2 u₁ u₂ u₃ h₁ hu₂ h₃ hx hy
    · obtain ⟨f, j, i, g, hf, hj, hi, hg, hjm, -, hy'⟩ := hB₄ _ hy
      exact not_suffix_two_prefix_four hab hn hm hf hj hi hg hjm hu₂ hx hy'
    · obtain ⟨f, j, i, g, hf, hj, hi, hg, -, hin, hx'⟩ := hB₄ _ hx
      exact not_suffix_four_prefix_two hab hn hm hf hj hi hg hin hu₂ hx' hy
    · exact hB.2.2 u₁ u₂ u₃ h₁ hu₂ h₃ hx hy

private theorem ofFn_pair (x : Fin (2 * 1) → ℕ) : ofFn x = [x 0, x 1] := by
  simp [ofFn_succ]

/-- The words `a^{F(x)} b^{x₀} a^{x₁} b^{G(x)}` for the pairs `x ∈ P` (with `F`, `G` satisfying
the solidity condition at `k = 1`, in the form of `solidityConditionAt_one_iff`), together with
at most one word `a^n b^m` such that `x₀ < m` and `x₁ < n` for all `x ∈ P`, form a solid code.
This is the "if" direction of the description of the solid codes in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` used for
Theorem 11.8 [JurgensenKonstantinidis1997, p. 593]; it is not stated in the source. -/
theorem isSolid_union_of_solidityConditionAt_one (hab : a ≠ b) {P : Set (Fin (2 * 1) → ℕ)}
    {F G : (Fin (2 * 1) → ℕ) → ℕ} (hP : ∀ x ∈ P, 0 < x 0 ∧ 0 < x 1) (hF : ∀ x ∈ P, 0 < F x)
    (hG : ∀ x ∈ P, 0 < G x) (hSol : ∀ x ∈ P, ∀ y ∈ P, y 1 < F x ∨ x 0 < G y)
    {T : Set (List α)} (hT : T.Subsingleton)
    (hT₂ : ∀ w ∈ T, ∃ n m, 0 < n ∧ 0 < m ∧ w = altBlockWord a b n [] m ∧
      ∀ x ∈ P, x 0 < m ∧ x 1 < n) :
    IsSolid (T ∪ {w | ∃ x ∈ P, w = altBlockWord a b (F x) [x 0, x 1] (G x)}) := by
  have hQ : IsSolid {w | ∃ x ∈ P, w = altBlockWord a b (F x) [x 0, x 1] (G x)} := by
    have := isSolid_setOf_altBlockWord hab (N := P) (fun x hx => Fin.forall_fin_two.2 (hP x hx)) hF
      hG ((solidityConditionAt_one_iff hab).2 hSol)
    simpa only [ofFn_pair] using this
  rcases hT.eq_empty_or_singleton with rfl | ⟨w, rfl⟩
  · simpa using hQ
  · obtain ⟨n, m, hn, hm, rfl, hnm⟩ := hT₂ w rfl
    rw [Set.singleton_union]
    refine isSolid_insert_altBlockWord_two hab hn hm hQ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨F x, x 0, x 1, G x, hF x hx, (hP x hx).1, (hP x hx).2, hG x hx, (hnm x hx).1,
      (hnm x hx).2, rfl⟩

section Numeric

/-! The numeric core of the classification, for shapes given by two coordinates `p`, `q`;
it is applied with `(p, q, F, G)` and with the swapped `(q, p, G, F)`. -/

variable {ι : Type*} {p q : ι → ℕ} {mk : ℕ → ℕ → ι} {P : Set ι} {F G : ι → ℕ}

/-- The hypothesis that no shape `mk j i ∉ P` can be added with exponents `F₀`, `G₀`. -/
private abbrev NoInsert (p q : ι → ℕ) (mk : ℕ → ℕ → ι) (P : Set ι) (F G : ι → ℕ) : Prop :=
  ∀ j i F₀ G₀, 0 < j → 0 < i → mk j i ∉ P → 0 < F₀ → 0 < G₀ → (i < F₀ ∨ j < G₀) →
    (∀ y ∈ P, q y < F₀ ∨ j < G y) → (∀ y ∈ P, i < F y ∨ p y < G₀) → False

/-- A shape below some shape of `P` in the first coordinate and below some shape of `P` in the
second coordinate can be added (with large exponents), so it lies in a non-extendable `P`. -/
private theorem mk_mem_of_le (hSol : ∀ x ∈ P, ∀ y ∈ P, q y < F x ∨ p x < G y)
    (hins : NoInsert p q mk P F G) {j i : ℕ} (hj : 0 < j) (hi : 0 < i) {y₁ y₂ : ι}
    (hy₁ : y₁ ∈ P) (hj₁ : j ≤ p y₁) (hy₂ : y₂ ∈ P) (hi₂ : i ≤ q y₂) : mk j i ∈ P := by
  by_contra hx
  refine hins j i (F y₁ + i + 1) (G y₂ + j + 1) hj hi hx (by omega) (by omega)
    (Or.inl (by omega)) (fun y hy => ?_) (fun y hy => ?_)
  · rcases hSol y₁ hy₁ y hy with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hSol y hy y₂ hy₂ with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The case of bounded first and unbounded second coordinates: type `IF`. -/
private theorem exists_of_noInsert (hmk : ∀ x, mk (p x) (q x) = x) (hp : ∀ j i, p (mk j i) = j)
    (hP : ∀ y ∈ P, 0 < p y ∧ 0 < q y) (hSol : ∀ x ∈ P, ∀ y ∈ P, q y < F x ∨ p x < G y)
    (hins : NoInsert p q mk P F G) (hI : ∀ i, ∃ y ∈ P, i ≤ q y)
    (hJ : ∃ j, ∀ y ∈ P, p y < j) :
    ∃ m, 1 < m ∧ (∀ x, x ∈ P ↔ 0 < p x ∧ p x < m ∧ 0 < q x) ∧
      {i | ∃ x ∈ P, q x = i ∧ G x = m}.Infinite := by
  classical
  have hm := Nat.find_spec hJ
  obtain ⟨y₀, hy₀, -⟩ := hI 0
  have h₂ : 2 ≤ Nat.find hJ := by
    have := hm y₀ hy₀
    have := (hP y₀ hy₀).1
    omega
  obtain ⟨y', hy', hy'm⟩ : ∃ y' ∈ P, Nat.find hJ - 1 ≤ p y' := by
    by_contra! h
    exact Nat.find_min hJ (show Nat.find hJ - 1 < Nat.find hJ by omega) h
  refine ⟨Nat.find hJ, by omega, fun x => ⟨fun hx => ⟨(hP x hx).1, hm x hx, (hP x hx).2⟩,
    fun ⟨h₁, h₂, h₃⟩ => ?_⟩, Set.infinite_of_forall_exists_gt fun B => ?_⟩
  · obtain ⟨y'', hy'', hi''⟩ := hI (q x)
    rw [← hmk x]
    exact mk_mem_of_le hSol hins h₁ h₃ hy' (by omega) hy'' hi''
  · by_contra! hB
    refine hins (Nat.find hJ) 1 (B + F y' + 2) (Nat.find hJ + 1) (by omega) one_pos
      (fun h => by have := hm _ h; rw [hp] at this; omega) (by omega) (by omega)
      (Or.inl (by omega)) (fun y hy => ?_) (fun y hy => Or.inr (by have := hm y hy; omega))
    rcases lt_trichotomy (G y) (Nat.find hJ) with h | h | h
    · rcases hSol y' hy' y hy with h' | h'
      · exact Or.inl (by omega)
      · omega
    · exact Or.inl (by have := hB _ ⟨y, hy, rfl, h⟩; omega)
    · exact Or.inr h

/-- The classification of a non-extendable `P` when no word `a^n b^m` is present and none can
be added: types `II`, `IF`, `FI`. -/
private theorem classify_of_noInsert (hmk : ∀ x, mk (p x) (q x) = x)
    (hp : ∀ j i, p (mk j i) = j) (hq : ∀ j i, q (mk j i) = i)
    (hP : ∀ y ∈ P, 0 < p y ∧ 0 < q y) (hSol : ∀ x ∈ P, ∀ y ∈ P, q y < F x ∨ p x < G y)
    (hins : NoInsert p q mk P F G)
    (hbdd : ¬ ((∃ j, ∀ y ∈ P, p y < j) ∧ ∃ i, ∀ y ∈ P, q y < i)) :
    (∀ x, x ∈ P ↔ 0 < p x ∧ 0 < q x) ∨
      (∃ m, 1 < m ∧ (∀ x, x ∈ P ↔ 0 < p x ∧ p x < m ∧ 0 < q x) ∧
        {i | ∃ x ∈ P, q x = i ∧ G x = m}.Infinite) ∨
      ∃ n, 1 < n ∧ (∀ x, x ∈ P ↔ 0 < q x ∧ q x < n ∧ 0 < p x) ∧
        {j | ∃ x ∈ P, p x = j ∧ F x = n}.Infinite := by
  by_cases hJ : ∀ j, ∃ y ∈ P, j ≤ p y <;> by_cases hI : ∀ i, ∃ y ∈ P, i ≤ q y
  · refine Or.inl fun x => ⟨fun hx => hP x hx, fun ⟨h₁, h₂⟩ => ?_⟩
    obtain ⟨y₁, hy₁, h₁'⟩ := hJ (p x)
    obtain ⟨y₂, hy₂, h₂'⟩ := hI (q x)
    rw [← hmk x]
    exact mk_mem_of_le hSol hins h₁ h₂ hy₁ h₁' hy₂ h₂'
  · push Not at hI
    exact Or.inr (Or.inr (exists_of_noInsert (p := q) (q := p) (mk := fun j i => mk i j)
      (F := G) (G := F) hmk (fun j i => hq i j) (fun y hy => (hP y hy).symm)
      (fun x hx y hy => (hSol y hy x hx).symm)
      (fun j i F₀ G₀ hj hi hx hF₀ hG₀ hself h₁ h₂ => hins i j G₀ F₀ hi hj hx hG₀ hF₀
        hself.symm (fun y hy => (h₂ y hy).symm) (fun y hy => (h₁ y hy).symm)) hJ hI))
  · push Not at hJ
    exact Or.inr (Or.inl (exists_of_noInsert hmk hp hP hSol hins hI hJ))
  · push Not at hJ hI
    exact (hbdd ⟨hJ, hI⟩).elim

end Numeric

section Theorem118

variable {C : Set (List α)}

private theorem mem_blockShapes_iff {k : ℕ} {x : Fin (2 * k) → ℕ} :
    x ∈ blockShapes a b C k ↔
      (∀ t, 0 < x t) ∧ ∃ m n, 0 < m ∧ 0 < n ∧ altBlockWord a b m (ofFn x) n ∈ C := by
  constructor
  · rintro ⟨hx, w, hw, m, n, hm, hn, rfl⟩
    exact ⟨hx, m, n, hm, hn, hw⟩
  · rintro ⟨hx, m, n, hm, hn, hw⟩
    exact ⟨hx, _, hw, m, n, hm, hn, rfl⟩

private theorem elim0_mem_blockShapes {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hw : altBlockWord a b m [] n ∈ C) : (Fin.elim0 : Fin (2 * 0) → ℕ) ∈ blockShapes a b C 0 :=
  mem_blockShapes_iff.2 ⟨fun t => t.elim0, m, n, hm, hn, by rwa [ofFn_zero]⟩

private theorem pair_mem_blockShapes {m j i n : ℕ} (hm : 0 < m) (hj : 0 < j) (hi : 0 < i)
    (hn : 0 < n) (hw : altBlockWord a b m [j, i] n ∈ C) : ![j, i] ∈ blockShapes a b C 1 :=
  mem_blockShapes_iff.2 ⟨Fin.forall_fin_two.2 ⟨hj, hi⟩, m, n, hm, hn, by rwa [ofFn_pair]⟩

private theorem subsingleton_fin_zero (z z' : Fin (2 * 0) → ℕ) : z = z' :=
  funext fun t => t.elim0

/-- For `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, the sets `N_k` with `k ≥ 2` are empty (the clauses
`N₂ = N₃ = ⋯ = ∅` of the types of Theorem 11.8). -/
theorem blockShapes_eq_empty_of_subset_twoOrFourBlocks (hab : a ≠ b)
    (hC : C ⊆ twoOrFourBlocks a b) {k : ℕ}
    (hk : 2 ≤ k) : blockShapes a b C k = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hpos, m, n, hm, hn, hw⟩ := mem_blockShapes_iff.1 hx
  have hX : ∀ z ∈ ofFn x, 0 < z := by
    intro z hz
    obtain ⟨t, rfl⟩ := mem_ofFn.mp hz
    exact hpos t
  have hXe : Even (ofFn x).length := ⟨k, by simp; omega⟩
  rcases hC hw with ⟨m', n', hm', hn', h⟩ | ⟨m', j, i, n', hm', hj, hi, hn', h⟩
  · have := congrArg length
      (altBlockWord_inj hab hm hn hm' hn' hX (by simp) hXe ⟨0, rfl⟩ h).2.1
    simp at this
    omega
  · have := congrArg length
      (altBlockWord_inj hab hm hn hm' hn' hX (by simp [hj, hi]) hXe ⟨1, rfl⟩ h).2.1
    simp at this
    omega

variable {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

/-- Property (3) of Lemma 11.1: the word of each shape `x ∈ N_k` is the one given by `f`, `g`. -/
private abbrev UniqueWords (a b : α) (C : Set (List α)) (f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ) :
    Prop :=
  ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
    {altBlockWord a b (f k x) (ofFn x) (g k x)}

private theorem UniqueWords.mem {k : ℕ} (h₃ : UniqueWords a b C f g) {x : Fin (2 * k) → ℕ}
    (hx : x ∈ blockShapes a b C k) : altBlockWord a b (f k x) (ofFn x) (g k x) ∈ C :=
  ((h₃ k x hx).ge (Set.mem_singleton _)).1

private theorem UniqueWords.eq {k : ℕ} (h₃ : UniqueWords a b C f g) {x : Fin (2 * k) → ℕ}
    (hx : x ∈ blockShapes a b C k) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hw : altBlockWord a b m (ofFn x) n ∈ C) :
    altBlockWord a b m (ofFn x) n = altBlockWord a b (f k x) (ofFn x) (g k x) :=
  (h₃ k x hx).le ⟨hw, m, n, hm, hn, rfl⟩

/-- Every word of `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` is the word given by `f`, `g` for its shape. -/
private theorem UniqueWords.mem_code (h₃ : UniqueWords a b C f g)
    (hC : C ⊆ twoOrFourBlocks a b) {w : List α} (hw : w ∈ C) :
    (∃ z ∈ blockShapes a b C 0, w = altBlockWord a b (f 0 z) [] (g 0 z)) ∨
      ∃ x ∈ blockShapes a b C 1, w = altBlockWord a b (f 1 x) [x 0, x 1] (g 1 x) := by
  rcases hC hw with ⟨m, n, hm, hn, rfl⟩ | ⟨m, j, i, n, hm, hj, hi, hn, rfl⟩
  · have hz := elim0_mem_blockShapes hm hn hw
    refine Or.inl ⟨_, hz, ?_⟩
    have := h₃.eq hz hm hn (by rwa [ofFn_zero])
    rwa [ofFn_zero] at this
  · have hx := pair_mem_blockShapes hm hj hi hn hw
    refine Or.inr ⟨_, hx, ?_⟩
    have := h₃.eq hx hm hn (by rwa [ofFn_pair])
    rwa [ofFn_pair] at this

private theorem UniqueWords.mem_zero (h₃ : UniqueWords a b C f g) {z : Fin (2 * 0) → ℕ}
    (hz : z ∈ blockShapes a b C 0) : altBlockWord a b (f 0 z) [] (g 0 z) ∈ C := by
  simpa only [ofFn_zero] using h₃.mem hz

private theorem UniqueWords.mem_one (h₃ : UniqueWords a b C f g) {x : Fin (2 * 1) → ℕ}
    (hx : x ∈ blockShapes a b C 1) : altBlockWord a b (f 1 x) [x 0, x 1] (g 1 x) ∈ C := by
  simpa only [ofFn_pair] using h₃.mem hx

private theorem pos_of_mem_one {x : Fin (2 * 1) → ℕ} (hx : x ∈ blockShapes a b C 1) :
    0 < x 0 ∧ 0 < x 1 :=
  ⟨hx.1 0, hx.1 1⟩

private theorem subsingleton_code_zero :
    {w | ∃ z ∈ blockShapes a b C 0, w = altBlockWord a b (f 0 z) [] (g 0 z)}.Subsingleton := by
  rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩
  rw [subsingleton_fin_zero z z']

/-- In a solid code containing `a^n b^m`, every shape `(j, i) ∈ N₁` has `j < m` and `i < n`. -/
private theorem IsSolid.bound (hab : a ≠ b) (hC' : IsSolid C)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₃ : UniqueWords a b C f g) :
    ∀ z ∈ blockShapes a b C 0, ∀ x ∈ blockShapes a b C 1, x 0 < g 0 z ∧ x 1 < f 0 z :=
  fun z hz x hx => hC'.lt_and_lt_of_two_four hab (h₁ 0 z hz).1 (h₁ 0 z hz).2 (h₁ 1 x hx).1
    (pos_of_mem_one hx).1 (pos_of_mem_one hx).2 (h₁ 1 x hx).2 (h₃.mem_zero hz) (h₃.mem_one hx)

private theorem mem_of_maximal_of_isSolid_insert {w : List α}
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (hw : w ∈ twoOrFourBlocks a b) (hs : IsSolid (insert w C)) : w ∈ C :=
  hmax.2 ⟨hs, Set.insert_subset hw hmax.1.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- **Extension step.** In a non-extendable solid code `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` with `f`, `g` as
in Lemma 11.1, no word `a^{F₀} b^j a^i b^{G₀}` of a new shape `(j, i) ∉ N₁` satisfies the
solidity condition at `k = 1` with itself and with every shape of `N₁` (in the form of
`solidityConditionAt_one_iff`) and `j < m`, `i < n` for the word `a^n b^m` of `C`, if any:
otherwise it could be added to `C`. -/
private theorem not_insert_four (hab : a ≠ b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (j i F₀ G₀ : ℕ) (hj : 0 < j) (hi : 0 < i) (hx : ![j, i] ∉ blockShapes a b C 1)
    (hF₀ : 0 < F₀) (hG₀ : 0 < G₀) (hself : i < F₀ ∨ j < G₀)
    (hy₁ : ∀ y ∈ blockShapes a b C 1, y 1 < F₀ ∨ j < g 1 y)
    (hy₂ : ∀ y ∈ blockShapes a b C 1, i < f 1 y ∨ y 0 < G₀)
    (hz₀ : ∀ z ∈ blockShapes a b C 0, j < g 0 z ∧ i < f 0 z) : False := by
  classical
  let F' := Function.update (f 1) ![j, i] F₀
  let G' := Function.update (g 1) ![j, i] G₀
  have hF' : ∀ y ∈ blockShapes a b C 1, F' y = f 1 y := fun y hy =>
    Function.update_of_ne (by rintro rfl; exact hx hy) _ _
  have hG' : ∀ y ∈ blockShapes a b C 1, G' y = g 1 y := fun y hy =>
    Function.update_of_ne (by rintro rfl; exact hx hy) _ _
  refine hx (pair_mem_blockShapes hF₀ hj hi hG₀ (mem_of_maximal_of_isSolid_insert hmax
    (Or.inr ⟨F₀, j, i, G₀, hF₀, hj, hi, hG₀, rfl⟩) ((isSolid_union_of_solidityConditionAt_one hab
    (P := insert ![j, i] (blockShapes a b C 1)) (F := F')
    (G := G') ?_ ?_ ?_ ?_ (subsingleton_code_zero (a := a) (b := b) (C := C) (f := f) (g := g))
    ?_).anti ?_)))
  · rintro x (rfl | hx)
    exacts [⟨hj, hi⟩, pos_of_mem_one hx]
  · rintro x (rfl | hx)
    exacts [by simpa [F'] using hF₀, by simpa [hF' x hx] using (h₁ 1 x hx).1]
  · rintro x (rfl | hx)
    exacts [by simpa [G'] using hG₀, by simpa [hG' x hx] using (h₁ 1 x hx).2]
  · rintro x (rfl | hx) y (rfl | hy)
    · simpa [F', G'] using hself
    · simpa [F', hG' y hy] using hy₁ y hy
    · simpa [G', hF' x hx] using hy₂ x hx
    · simpa [hF' x hx, hG' y hy] using (solidityConditionAt_one_iff hab).1 (h₂ 1) x hx y hy
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨f 0 z, g 0 z, (h₁ 0 z hz).1, (h₁ 0 z hz).2, rfl, ?_⟩
    rintro x (rfl | hx)
    exacts [hz₀ z hz, hmax.1.1.bound hab h₁ h₃ z hz x hx]
  · rintro w (rfl | hw)
    · exact Or.inr ⟨![j, i], Set.mem_insert _ _, by simp [F', G']⟩
    · rcases h₃.mem_code hmax.1.2 hw with h | ⟨x, hx, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, Set.mem_insert_of_mem _ hx, by rw [hF' x hx, hG' x hx]⟩

/-- In a non-extendable solid code without a word `a^n b^m`, the shapes `(j, i) ∈ N₁` are
unbounded in `j` or in `i`: otherwise a word `a^n b^m` could be added. -/
private theorem not_bounded (hab : a ≠ b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hN₀ : blockShapes a b C 0 = ∅) :
    ¬ ((∃ j, ∀ y ∈ blockShapes a b C 1, y 0 < j) ∧ ∃ i, ∀ y ∈ blockShapes a b C 1, y 1 < i) := by
  rintro ⟨⟨J, hJ⟩, ⟨I, hI⟩⟩
  have hD : IsSolid (insert (altBlockWord a b (I + 1) [] (J + 1)) C) := by
    refine (isSolid_union_of_solidityConditionAt_one hab
      (T := {altBlockWord a b (I + 1) [] (J + 1)})
      (fun x hx => pos_of_mem_one hx) (fun x hx => (h₁ 1 x hx).1) (fun x hx => (h₁ 1 x hx).2)
      ((solidityConditionAt_one_iff hab).1 (h₂ 1)) Set.subsingleton_singleton ?_).anti ?_
    · rintro _ rfl
      exact ⟨I + 1, J + 1, by omega, by omega, rfl, fun x hx =>
        ⟨by have := hJ x hx; omega, by have := hI x hx; omega⟩⟩
    · rintro w (rfl | hw)
      exacts [Or.inl rfl, Or.inr ((h₃.mem_code hmax.1.2 hw).resolve_left fun ⟨z, hz, _⟩ => by
        simp [hN₀] at hz)]
  simpa [hN₀] using elim0_mem_blockShapes (m := I + 1) (n := J + 1) (by omega) (by omega)
    (mem_of_maximal_of_isSolid_insert hmax (Or.inl ⟨I + 1, J + 1, by omega, by omega, rfl⟩) hD)

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.8, p. 593], "only if" direction, for every
`f`, `g`.** If `C` is a solid code that is not a proper subset of a solid code in
`a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, then for *every* `f`, `g` as in Lemma 11.1 (not only for some), `(N, f, g)`
is of one of the types `O`, `FF`, `II`, `IF`, `FI`. The proof is original. -/
private theorem exists_nonExtendableType_of_maximal (hab : a ≠ b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g)
    (h₃ : UniqueWords a b C f g) :
    ∃ τ : NonExtendableType, τ.Holds (blockShapes a b C) f g := by
  have hk₂ := fun k => blockShapes_eq_empty_of_subset_twoOrFourBlocks (k := k) hab hmax.1.2
  have heta : ∀ x : Fin (2 * 1) → ℕ, ![x 0, x 1] = x := (finTwoArrowEquiv ℕ).symm_apply_apply
  have hbd := hmax.1.1.bound hab h₁ h₃
  have hins := not_insert_four hab hmax h₁ h₂ h₃
  by_cases he : Fin.elim0 ∈ blockShapes a b C 0
  · have hN₀ : blockShapes a b C 0 = Set.univ :=
      Set.eq_univ_of_forall fun z => by rwa [subsingleton_fin_zero z Fin.elim0]
    have hrect : blockShapes a b C 1 =
        {x | 0 < x 0 ∧ x 0 < g 0 Fin.elim0 ∧ 0 < x 1 ∧ x 1 < f 0 Fin.elim0} := by
      ext x
      refine ⟨fun hx => ⟨(pos_of_mem_one hx).1, (hbd _ he x hx).1, (pos_of_mem_one hx).2,
        (hbd _ he x hx).2⟩, fun ⟨hx₀, hxm, hx₁, hxn⟩ => by_contra fun hx => hins (x 0) (x 1)
        _ _ hx₀ hx₁ (by rwa [heta]) (h₁ 0 _ he).1 (h₁ 0 _ he).2 (Or.inl hxn)
        (fun y hy => Or.inl (hbd _ he y hy).2) (fun y hy => Or.inr (hbd _ he y hy).1)
        (fun z _ => subsingleton_fin_zero Fin.elim0 z ▸ ⟨hxm, hxn⟩)⟩
    by_cases hO : f 0 Fin.elim0 = 1 ∨ g 0 Fin.elim0 = 1
    · refine ⟨.O, hN₀, fun k hk => ?_, hO⟩
      obtain rfl | hk := hk.eq_or_lt
      · exact hrect ▸ Set.eq_empty_of_forall_notMem fun x ⟨_, _, _, _⟩ => by omega
      · exact hk₂ k hk
    · have := h₁ 0 _ he
      exact ⟨.FF, hN₀, by omega, by omega, hrect, hk₂⟩
  · have hN₀ : blockShapes a b C 0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => he (subsingleton_fin_zero z Fin.elim0 ▸ hz)
    have hins' : NoInsert (fun x => x 0) (fun x => x 1) (![·, ·]) (blockShapes a b C 1) (f 1)
        (g 1) := fun j i F₀ G₀ hj hi hx hF₀ hG₀ hself hy₁ hy₂ =>
      hins j i F₀ G₀ hj hi hx hF₀ hG₀ hself hy₁ hy₂ (by simp [hN₀])
    rcases classify_of_noInsert (p := fun x : Fin (2 * 1) → ℕ => x 0) (q := fun x => x 1)
      heta (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => pos_of_mem_one hx)
      ((solidityConditionAt_one_iff hab).1 (h₂ 1)) hins' (not_bounded hab hmax h₁ h₂ h₃ hN₀)
      with hII | ⟨m, hm, hIF, hinf⟩ | ⟨n, hn, hFI, hinf⟩
    · exact ⟨.II, hN₀, Set.ext hII, hk₂⟩
    · exact ⟨.IF, hN₀, ⟨m, hm, Set.ext hIF, hinf⟩, hk₂⟩
    · exact ⟨.FI, hN₀, ⟨n, hn, Set.ext fun x => (hFI x).trans (and_rotate.trans and_rotate),
        hinf⟩, hk₂⟩

/-- A code `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` with `f`, `g` as in Lemma 11.1 such that `(N, f, g)` is of one
of the five types of [JurgensenKonstantinidis1997, Theorem 11.8, p. 593] is a solid code (the
solidity half of the "if" direction; original proof). -/
private theorem isSolid_of_nonExtendableType_holds (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g)
    (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) : IsSolid C := by
  have hbd : ∀ z ∈ blockShapes a b C 0, ∀ x ∈ blockShapes a b C 1,
      x 0 < g 0 z ∧ x 1 < f 0 z := by
    intro z hz x hx
    rw [subsingleton_fin_zero z Fin.elim0]
    cases τ with
    | O => rw [hτ.2.1 1 le_rfl] at hx; exact hx.elim
    | FF => rw [hτ.2.2.2.1] at hx; exact ⟨hx.2.1, hx.2.2.2⟩
    | II => rw [hτ.1] at hz; exact hz.elim
    | IF => rw [hτ.1] at hz; exact hz.elim
    | FI => rw [hτ.1] at hz; exact hz.elim
  refine (isSolid_union_of_solidityConditionAt_one hab (fun x hx => pos_of_mem_one hx)
    (fun x hx => (h₁ 1 x hx).1)
    (fun x hx => (h₁ 1 x hx).2) ((solidityConditionAt_one_iff hab).1 (h₂ 1))
    (subsingleton_code_zero (a := a) (b := b) (C := C) (f := f) (g := g)) ?_).anti
    fun w hw => h₃.mem_code hC hw
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨f 0 z, g 0 z, (h₁ 0 z hz).1, (h₁ 0 z hz).2, rfl, hbd z hz⟩

/-- For a code `C` of one of the five types and a solid code `D ⊇ C` in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, every
word `a^n b^m` of `D` lies in `C`. -/
private theorem mem_of_holds_two (hab : a ≠ b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) {D : Set (List α)}
    (hD : IsSolid D) (hCD : C ⊆ D) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : altBlockWord a b n [] m ∈ D) : altBlockWord a b n [] m ∈ C := by
  by_cases h₀ : (blockShapes a b C 0).Nonempty
  · obtain ⟨z, hz⟩ := h₀
    rw [hD.subsingleton_inter_posPowWrap a (altBlocks b a []) b ⟨hw, n, m, hn, hm, rfl⟩
      ⟨hCD (h₃.mem_zero hz), _, _, (h₁ 0 z hz).1, (h₁ 0 z hz).2, rfl⟩]
    exact h₃.mem_zero hz
  exfalso
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ blockShapes a b C 1, m ≤ x 0 ∨ n ≤ x 1 := by
    cases τ with
    | O => exact (h₀ ⟨Fin.elim0, hτ.1 ▸ trivial⟩).elim
    | FF => exact (h₀ ⟨Fin.elim0, hτ.1 ▸ trivial⟩).elim
    | II => exact ⟨![m, 1], by rw [hτ.2.1]; exact ⟨hm, one_pos⟩, Or.inl le_rfl⟩
    | IF =>
      obtain ⟨m', hm', hN₁, -⟩ := hτ.2.1
      exact ⟨![1, n], by rw [hN₁]; exact ⟨one_pos, hm', hn⟩, Or.inr le_rfl⟩
    | FI =>
      obtain ⟨n', hn', hN₁, -⟩ := hτ.2.1
      exact ⟨![m, 1], by rw [hN₁]; exact ⟨hm, one_pos, hn'⟩, Or.inl le_rfl⟩
  have := hD.lt_and_lt_of_two_four hab hn hm (h₁ 1 x hx).1 (pos_of_mem_one hx).1
    (pos_of_mem_one hx).2 (h₁ 1 x hx).2 hw (hCD (h₃.mem_one hx))
  omega

/-- For a code `C` of one of the five types and a solid code `D ⊇ C` in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, every
word `a^f b^j a^i b^g` of `D` lies in `C`. -/
private theorem mem_of_holds_four (hab : a ≠ b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) {D : Set (List α)}
    (hD : IsSolid D) (hCD : C ⊆ D) {f' j i g' : ℕ} (hf' : 0 < f') (hj : 0 < j) (hi : 0 < i)
    (hg' : 0 < g') (hw : altBlockWord a b f' [j, i] g' ∈ D) :
    altBlockWord a b f' [j, i] g' ∈ C := by
  by_cases hx : ![j, i] ∈ blockShapes a b C 1
  · have hw' := h₃.mem_one hx
    rw [hD.subsingleton_inter_posPowWrap a (altBlocks b a [j, i]) b ⟨hw, f', g', hf', hg', rfl⟩
      ⟨hCD hw', _, _, (h₁ 1 _ hx).1, (h₁ 1 _ hx).2, rfl⟩]
    exact hw'
  exfalso
  have h₂₄ : ∀ z ∈ blockShapes a b C 0, j < g 0 z ∧ i < f 0 z := fun z hz =>
    hD.lt_and_lt_of_two_four hab (h₁ 0 z hz).1 (h₁ 0 z hz).2 hf' hj hi hg'
      (hCD (h₃.mem_zero hz)) hw
  cases τ with
  | O =>
    have := h₂₄ Fin.elim0 (hτ.1 ▸ trivial)
    rcases hτ.2.2 with h | h <;> omega
  | FF =>
    rw [hτ.2.2.2.1] at hx
    exact hx ⟨hj, (h₂₄ Fin.elim0 (hτ.1 ▸ trivial)).1, hi, (h₂₄ Fin.elim0 (hτ.1 ▸ trivial)).2⟩
  | II => rw [hτ.2.1] at hx; exact hx ⟨hj, hi⟩
  | IF =>
    obtain ⟨m, hm, hN₁, hinf⟩ := hτ.2.1
    have hjm : m ≤ j := by
      by_contra! h
      rw [hN₁] at hx
      exact hx ⟨hj, h, hi⟩
    obtain ⟨_, ⟨y, hy, rfl, hgy⟩, hy'⟩ := hinf.exists_gt f'
    have := hD.lt_or_lt_of_four hf' hi (h₁ 1 y hy).1 hw (hCD (h₃.mem_one hy))
    omega
  | FI =>
    obtain ⟨n, hn, hN₁, hinf⟩ := hτ.2.1
    have hin : n ≤ i := by
      by_contra! h
      rw [hN₁] at hx
      exact hx ⟨hj, hi, h⟩
    obtain ⟨_, ⟨y, hy, rfl, hfy⟩, hy'⟩ := hinf.exists_gt g'
    have := hD.lt_or_lt_of_four (h₁ 1 y hy).1 (pos_of_mem_one hy).2 hf' (hCD (h₃.mem_one hy)) hw
    omega

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.8, p. 593], "if" direction.** A code
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` with `f`, `g` as in Lemma 11.1 such that `(N, f, g)` is of one of the
types `O`, `FF`, `II`, `IF`, `FI` is a solid code that is not a proper subset of a solid code in
`a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`. The proof is original. -/
private theorem maximal_of_nonExtendableType_holds (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g)
    (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C := by
  refine ⟨⟨isSolid_of_nonExtendableType_holds hab hC h₁ h₂ h₃ hτ, hC⟩,
    fun D ⟨hD, hDS⟩ hCD w hw => ?_⟩
  rcases hDS hw with ⟨n, m, hn, hm, rfl⟩ | ⟨f', j, i, g', hf', hj, hi, hg', rfl⟩
  · exact mem_of_holds_two hab h₁ h₃ hτ hD hCD hn hm hw
  · exact mem_of_holds_four hab h₁ h₃ hτ hD hCD hf' hj hi hg' hw

end Theorem118

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.8, p. 593]** Let `a ≠ b` (`0` and `1` in
the source) and `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, and let `N_k = blockShapes a b C k`. Then `C` is a solid
code that is not a proper subset of a solid code `C' ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` iff there are `f`, `g`
as in Lemma 11.1 (positive on the `N_k`, satisfying `Sol(N, f, g)`, and giving the only word of
`C` of each shape in `N_k`) and `(N, f, g)` is of one of the types `O`, `FF`, `II`, `IF`, `FI`.

The source states this for `X = {0, 1}`; here the alphabet is arbitrary. The source refers to
[55] for the proof; this proof is original. -/
theorem maximal_isSolid_twoOrFourBlocks_iff (hab : a ≠ b) {C : Set (List α)}
    (hC : C ⊆ twoOrFourBlocks a b) :
    Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C ↔
      ∃ f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ,
        (∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) ∧
        SolidityCondition a b (blockShapes a b C) f g ∧
        (∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
          {altBlockWord a b (f k x) (ofFn x) (g k x)}) ∧
        ∃ τ : NonExtendableType, τ.Holds (blockShapes a b C) f g := by
  refine ⟨fun hmax => ?_, fun ⟨f, g, h₁, h₂, h₃, τ, hτ⟩ => ?_⟩
  · obtain ⟨f, g, h₁, h₂, h₃⟩ := hmax.1.1.exists_solidityCondition
    exact ⟨f, g, h₁, h₂, h₃, exists_nonExtendableType_of_maximal hab hmax h₁ h₂ h₃⟩
  · exact maximal_of_nonExtendableType_holds hab hC h₁ h₂ h₃ hτ

/-- Non-vacuity of type `O`: by Theorem 11.8, the code `{ab}` is not a proper subset of a solid
code in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`. -/
private example : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks false true)
    {altBlockWord false true 1 [] 1} := by
  set C : Set (List Bool) := {altBlockWord false true 1 [] 1}
  have hC : C ⊆ twoOrFourBlocks false true := by
    rintro _ rfl
    exact Or.inl ⟨1, 1, one_pos, one_pos, rfl⟩
  have hN : ∀ k, 1 ≤ k → blockShapes false true C k = ∅ := by
    refine fun k hk => Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hpos, m, n, hm, hn, hw⟩ := mem_blockShapes_iff.1 hx
    have := congrArg length (altBlockWord_inj Bool.false_ne_true hm hn one_pos one_pos
      (fun z hz => by obtain ⟨t, rfl⟩ := mem_ofFn.mp hz; exact hpos t) (by simp)
      ⟨k, by simp; omega⟩ ⟨0, rfl⟩ hw).2.1
    simp at this
    omega
  refine (maximal_isSolid_twoOrFourBlocks_iff Bool.false_ne_true hC).2
    ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ _ => ⟨one_pos, one_pos⟩, fun k => ?_, fun k x hx => ?_,
      .O, ?_, hN, Or.inl rfl⟩
  · rintro x hx y - t ht htk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · rw [hN k hk] at hx
      exact hx.elim
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ofFn_zero]
      exact Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ⟨1, 1, one_pos, one_pos, rfl⟩)
    · rw [hN k hk] at hx
      exact hx.elim
  · exact Set.eq_univ_of_forall fun z => by
      rw [subsingleton_fin_zero z Fin.elim0]
      exact elim0_mem_blockShapes one_pos one_pos rfl

end Cslib.Language
