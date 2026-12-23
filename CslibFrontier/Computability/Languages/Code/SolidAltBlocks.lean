/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidBlocks
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Solid codes in `0⁺X*1⁺`: the solidity condition and Lemma 11.1

Jürgensen and Konstantinidis describe the solid codes `C ⊆ 0⁺X*1⁺` over `X = {0, 1}` by the
words of `C` of each block shape [JurgensenKonstantinidis1997, §11, pp. 592–593]. For
`k ∈ ℕ₀` and a `2k`-tuple `x = (x₁, …, x_{2k})` of positive integers, the shape of `x` is
`0⁺1^{x₁}0^{x₂}⋯1^{x_{2k-1}}0^{x_{2k}}1⁺`, and

  `N_k = {x | C ∩ 0⁺1^{x₁}0^{x₂}⋯1^{x_{2k-1}}0^{x_{2k}}1⁺ ≠ ∅}`.

For sequences `N = (N₀, N₁, …)` of such tuple sets and `f = (f₀, f₁, …)`, `g = (g₀, g₁, …)` with
`f_k, g_k : N_k → ℕ`, the *solidity condition* `Sol(N, f, g)` (p. 592) says that for all `k`,
all `x, y ∈ N_k` and all `1 ≤ t ≤ k`,

  `0*0^{f_k(x)}1^{x₁}0^{x₂}⋯1^{x_{2t-1}} ∩`
  `0^{y_{2(k-t+1)}}1^{y_{2(k-t+1)+1}}⋯1^{y_{2k-1}}0^{y_{2k}}1^{g_k(y)}1* = ∅`.

Lemma 11.1 (credited to [55] in the source) states:

* if `C ⊆ 0⁺X*1⁺` is a solid code, there are `f` and `g` with positive values such that
  `Sol(N, f, g)` holds and `C ∩ 0⁺1^{x₁}⋯0^{x_{2k}}1⁺ = {0^{f_k(x)}1^{x₁}⋯0^{x_{2k}}1^{g_k(x)}}`
  for all `x ∈ N_k`;
* conversely, if `N_k` are sets of `2k`-tuples of positive integers and `f`, `g` have positive
  values and satisfy `Sol(N, f, g)`, then `{0^{f_k(x)}1^{x₁}⋯0^{x_{2k}}1^{g_k(x)} | x ∈ N_k}` is a
  solid code for every `k ≥ 1` with `N_k ≠ ∅`.

The chapter gives no proof (it refers to [55]); **the proofs in this file are original**. They
work for letters `a`, `b` (in place of `0`, `1`) of an arbitrary alphabet:

* The forward direction does not need `C ⊆ 0⁺X*1⁺` or `a ≠ b`: it holds for every solid code
  `C` and all letters (for `a = b` every `N_k` is empty, since a solid code has no word that
  starts and ends with the same letter). The word of each shape is unique by
  `IsSolid.subsingleton_inter_posPowWrap`, and a word in one of the intersections of `Sol`
  exhibits a nonempty proper suffix of the codeword of `y` that is a proper prefix of the
  codeword of `x`.
* The converse needs `a ≠ b` and holds for every `k`, including `k = 0` and `N_k = ∅`; it only
  uses the condition `Sol` at index `k` (`SolidityConditionAt`). Its proof decomposes an overlap
  or an infix of two codewords into blocks.

Combining both directions, a language all of whose words have the shape of some positive
`2k`-tuple (for one fixed `k`) is a solid code iff such `f`, `g` exist
(`isSolid_iff_exists_solidityConditionAt`). As the source remarks, `Sol` does not control the
interaction between different `k`, so no such characterization is claimed for all of `0⁺X*1⁺`.

## Main definitions

* `Cslib.Language.altBlocks`: the word `a^{n₁} b^{n₂} a^{n₃} ⋯` of alternating blocks.
* `Cslib.Language.altBlockWord`: the codeword `a^m b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b^n` of a tuple.
* `Cslib.Language.blockShapes`: the set `N_k` of tuples whose shape meets a language.
* `Cslib.Language.SolidityConditionAt`, `Cslib.Language.SolidityCondition`: `Sol(N, f, g)` at
  one index `k`, and for all `k`.

## Main results

* `IsSolid.exists_solidityCondition`: Lemma 11.1, forward direction.
* `isSolid_setOf_altBlockWord`: Lemma 11.1, converse.
* `isSolid_iff_exists_solidityConditionAt`: both directions for a language of one block count.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open List

variable {α : Type*}

/-- The word of alternating blocks `a^{n₁} b^{n₂} a^{n₃} ⋯` for the block lengths
`[n₁, n₂, n₃, …]`. -/
def altBlocks (a b : α) : List ℕ → List α
  | [] => []
  | n :: l => replicate n a ++ altBlocks b a l

/-- The codeword `a^m b^{x₁} a^{x₂} ⋯ b^{x_{2k-1}} a^{x_{2k}} b^n` of Lemma 11.1
[JurgensenKonstantinidis1997, p. 592], written
`0^{f_k(x)}1^{x₁}0^{x₂}⋯1^{x_{2k-1}}0^{x_{2k}}1^{g_k(x)}` there, with `0 = a`, `1 = b`, and the
tuple `x` given as the list `[x₁, …, x_{2k}]`. -/
abbrev altBlockWord (a b : α) (m : ℕ) (x : List ℕ) (n : ℕ) : List α :=
  replicate m a ++ altBlocks b a x ++ replicate n b

/-- The set `N_k` of Lemma 11.1 [JurgensenKonstantinidis1997, p. 592]: the `2k`-tuples `x` of
positive integers such that `C` contains a word of the shape `a⁺ b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b⁺`
(`0⁺1^{x₁}0^{x₂}⋯1^{x_{2k-1}}0^{x_{2k}}1⁺` in the source, with `0 = a`, `1 = b`). -/
def blockShapes (a b : α) (C : Set (List α)) (k : ℕ) : Set (Fin (2 * k) → ℕ) :=
  {x | (∀ i, 0 < x i) ∧ (C ∩ posPowWrap a (altBlocks b a (ofFn x)) b).Nonempty}

/-- The solidity condition of [JurgensenKonstantinidis1997, p. 592] at one index `k`: for all
`x, y ∈ N` and `1 ≤ t ≤ k`,
`0*0^{f(x)}1^{x₁}0^{x₂}⋯1^{x_{2t-1}} ∩ 0^{y_{2(k-t+1)}}1^{y_{2(k-t+1)+1}}⋯0^{y_{2k}}1^{g(y)}1* = ∅`,
with `0 = a` and `1 = b`. The stars are the exponents `c` and `e`; `take (2t-1)` lists
`x₁, …, x_{2t-1}`, and `drop (2(k-t+1)-1)` lists `y_{2(k-t+1)}, …, y_{2k}`. -/
def SolidityConditionAt (a b : α) (k : ℕ) (N : Set (Fin (2 * k) → ℕ))
    (f g : (Fin (2 * k) → ℕ) → ℕ) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∀ t, 1 ≤ t → t ≤ k → ∀ c e : ℕ,
    replicate c a ++ (replicate (f x) a ++ altBlocks b a ((ofFn x).take (2 * t - 1))) ≠
      altBlocks a b ((ofFn y).drop (2 * (k - t + 1) - 1)) ++ replicate (g y) b ++ replicate e b

/-- The solidity condition `Sol(N, f, g)` of [JurgensenKonstantinidis1997, p. 592]: the
condition `SolidityConditionAt` holds at every index `k`. -/
def SolidityCondition (a b : α) (N : (k : ℕ) → Set (Fin (2 * k) → ℕ))
    (f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ) : Prop :=
  ∀ k, SolidityConditionAt a b k (N k) (f k) (g k)

section altBlocks

variable {a b : α}

@[simp]
theorem altBlocks_nil (a b : α) : altBlocks a b [] = [] := rfl

@[simp]
theorem altBlocks_cons (a b : α) (n : ℕ) (l : List ℕ) :
    altBlocks a b (n :: l) = replicate n a ++ altBlocks b a l := rfl

theorem altBlocks_append (a b : α) (L M : List ℕ) :
    altBlocks a b (L ++ M) =
      altBlocks a b L ++ if Even L.length then altBlocks a b M else altBlocks b a M := by
  induction L generalizing a b with
  | nil => simp
  | cons n L ih =>
    by_cases h : Even L.length <;>
      simp [ih, h, Nat.even_add_one]

/-- `altBlockWord` as one word of alternating blocks, for an even number of inner blocks. -/
theorem altBlockWord_eq_altBlocks (a b : α) (m : ℕ) {x : List ℕ} (hx : Even x.length) (n : ℕ) :
    altBlockWord a b m x n = altBlocks a b (m :: (x ++ [n])) := by
  simp [altBlockWord, altBlocks_append, hx]

private theorem head?_altBlocks_cons {n : ℕ} (hn : 0 < n) (l : List ℕ) :
    (altBlocks a b (n :: l)).head? = some a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp [replicate_succ]

private theorem head?_altBlocks_ne (hab : a ≠ b) {l : List ℕ} (hl : ∀ n ∈ l, 0 < n) :
    (altBlocks b a l).head? ≠ some a := by
  cases l with
  | nil => simp
  | cons n l => exact head?_replicate_append_ne hab (hl n mem_cons_self) _

/-- With positive block lengths and distinct letters, the block lengths of `altBlocks a b L`
are determined by the word. -/
theorem altBlocks_injective (hab : a ≠ b) {L M : List ℕ} (hL : ∀ n ∈ L, 0 < n)
    (hM : ∀ n ∈ M, 0 < n) (h : altBlocks a b L = altBlocks a b M) : L = M := by
  induction L generalizing a b M with
  | nil =>
    cases M with
    | nil => rfl
    | cons m M =>
      have := congrArg List.head? h
      rw [head?_altBlocks_cons (hM m mem_cons_self)] at this
      simp at this
  | cons n L ih =>
    cases M with
    | nil =>
      have := congrArg List.head? h
      rw [head?_altBlocks_cons (hL n mem_cons_self)] at this
      simp at this
    | cons m M =>
      have hL' : ∀ n ∈ L, 0 < n := fun n hn => hL n (mem_cons_of_mem _ hn)
      have hM' : ∀ n ∈ M, 0 < n := fun n hn => hM n (mem_cons_of_mem _ hn)
      obtain ⟨rfl, h'⟩ := replicate_append_inj_of_head?_ne h (head?_altBlocks_ne hab hL')
        (head?_altBlocks_ne hab hM')
      rw [ih hab.symm hL' hM' h']

/-- A nonempty prefix of `altBlocks a b L` ends inside some block of `L`. -/
theorem exists_eq_altBlocks_of_append_eq_left {u r : List α} {L : List ℕ} (hu : u ≠ [])
    (h : u ++ r = altBlocks a b L) :
    ∃ L₁ n L₂ d, L = L₁ ++ n :: L₂ ∧ 0 < d ∧ d ≤ n ∧ u = altBlocks a b (L₁ ++ [d]) := by
  induction L generalizing a b u with
  | nil => simp_all
  | cons n L ih =>
    rw [altBlocks_cons] at h
    rcases append_eq_append_iff.mp h with ⟨a', h₁, -⟩ | ⟨c', rfl, h₂⟩
    · have hu' := (replicate_eq_append_iff.mp h₁).2.1
      refine ⟨[], n, L, u.length, rfl, length_pos_iff.mpr hu, ?_, ?_⟩
      · have := congrArg length h₁
        simp only [length_replicate, length_append] at this
        omega
      · simpa using hu'
    · rcases eq_or_ne c' [] with rfl | hc'
      · exact ⟨[], n, L, n, rfl, by simp_all [Nat.pos_iff_ne_zero], le_rfl, by simp⟩
      · obtain ⟨L₁, m, L₂, d, rfl, hd, hdm, rfl⟩ := ih hc' h₂.symm
        exact ⟨n :: L₁, m, L₂, d, rfl, hd, hdm, by simp⟩

/-- A nonempty suffix of `altBlocks a b L` starts inside some block of `L`; the letter of that
block depends on the parity of its position. -/
theorem exists_eq_altBlocks_of_append_eq_right {p u : List α} {L : List ℕ} (hu : u ≠ [])
    (h : p ++ u = altBlocks a b L) :
    ∃ L₁ n L₂ d, L = L₁ ++ n :: L₂ ∧ 0 < d ∧ d ≤ n ∧
      u = altBlocks (if Even L₁.length then a else b) (if Even L₁.length then b else a)
        (d :: L₂) := by
  induction L generalizing a b p with
  | nil => simp_all
  | cons n L ih =>
    rw [altBlocks_cons] at h
    rcases append_eq_append_iff.mp h with ⟨a', h₁, rfl⟩ | ⟨c', rfl, h₂⟩
    · rcases eq_or_ne a' [] with rfl | ha'
      · simp only [append_nil] at h₁
        obtain ⟨L₁, m, L₂, d, rfl, hd, hdm, hu'⟩ := ih (a := b) (b := a) (p := []) (by simp)
        refine ⟨n :: L₁, m, L₂, d, rfl, hd, hdm, ?_⟩
        by_cases h : Even L₁.length <;> simp_all [Nat.even_add_one]
      · have ha := (replicate_eq_append_iff.mp h₁).2.2
        refine ⟨[], n, L, a'.length, rfl, length_pos_iff.mpr ha', ?_, ?_⟩
        · have := congrArg length h₁
          simp only [length_replicate, length_append] at this
          omega
        · rw [ha]
          simp
    · obtain ⟨L₁, m, L₂, d, rfl, hd, hdm, hu'⟩ := ih h₂.symm
      refine ⟨n :: L₁, m, L₂, d, rfl, hd, hdm, ?_⟩
      by_cases h : Even L₁.length <;> simp_all [Nat.even_add_one]

end altBlocks

section Lemma111

variable {a b : α}

/-- `altBlockWord a b m X n` splits after the first `i` inner blocks, for odd `i ≤ |X|`. -/
private theorem altBlockWord_eq_append_of_odd (a b : α) (m n : ℕ) {X : List ℕ} {i : ℕ}
    (hi : ¬Even i) (hiX : i ≤ X.length) :
    altBlockWord a b m X n =
      (replicate m a ++ altBlocks b a (X.take i)) ++
        (altBlocks a b (X.drop i) ++ replicate n b) := by
  conv_lhs => rw [altBlockWord, ← take_append_drop i X, altBlocks_append]
  simp [length_take_of_le hiX, hi]

/-- A solid code has no word `a^m w a^n` with `m, n ≥ 1`: its last letter `a` is a nonempty
proper suffix that is also a proper prefix. -/
private theorem IsSolid.replicate_append_replicate_not_mem {C : Set (List α)} (hC : IsSolid C)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (w : List α) :
    replicate m a ++ w ++ replicate n a ∉ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  refine hC.2.2 (replicate (m + 1) a ++ w ++ replicate n a) [a] (replicate m a ++ w ++
    replicate (n + 1) a) (by simp) (by simp) (by simp) ?_ ?_
  · rwa [append_assoc, ← replicate_succ']
  · rwa [singleton_append, ← cons_append, ← cons_append, ← replicate_succ]

/-- The forward step of the solidity condition: a word in both sets of `Sol` yields a nonempty
proper suffix of the codeword of `Y` that is a proper prefix of the codeword of `X`. -/
private theorem IsSolid.append_ne_of_altBlockWord_mem (hab : a ≠ b) {C : Set (List α)}
    (hC : IsSolid C) {m n m' n' : ℕ} {X Y : List ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m')
    (hn' : 0 < n') (hX : altBlockWord a b m X n ∈ C) (hY : altBlockWord a b m' Y n' ∈ C) {i j : ℕ}
    (hi : ¬Even i) (hiX : i ≤ X.length) (hj : ¬Even j) (hjY : j ≤ Y.length) (c e : ℕ) :
    replicate c a ++ (replicate m a ++ altBlocks b a (X.take i)) ≠
      altBlocks a b (Y.drop j) ++ replicate n' b ++ replicate e b := by
  intro h
  rw [altBlockWord_eq_append_of_odd a b m n hi hiX] at hX
  rw [altBlockWord_eq_append_of_odd a b m' n' hj hjY] at hY
  rcases append_eq_append_iff.mp h with ⟨u, hS, hP⟩ | ⟨u, hc, -⟩
  · have hu : u ≠ [] := by
      rintro rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      have := congrArg head? hP
      cases e <;> simp [replicate_succ, hab] at this
    refine hC.2.2 (replicate m' a ++ altBlocks b a (Y.take j) ++ replicate c a) u
      (replicate e b ++ (altBlocks a b (X.drop i) ++ replicate n b)) (by simp; omega) hu
      (by simp; omega) (by rwa [append_assoc, ← hS]) ?_
    rwa [← append_assoc, ← hP]
  · have hb : b ∈ replicate c a := by
      rw [hc]
      exact mem_append_left _ (mem_append_right _ (mem_replicate.mpr ⟨hn'.ne', rfl⟩))
    exact hab (eq_of_mem_replicate hb).symm

private theorem not_even_two_mul_sub_one {t : ℕ} (ht : 1 ≤ t) : ¬Even (2 * t - 1) := by
  rintro ⟨r, hr⟩
  omega

/-- **[JurgensenKonstantinidis1997, §11, Lemma 11.1, first part, p. 592]** For a solid code `C`
and letters `a`, `b` (`0` and `1` in the source), there are `f`, `g` with positive
values on the sets `N_k = blockShapes a b C k` such that `Sol(N, f, g)` holds and, for every
`x ∈ N_k`, the only word of `C` of the shape `a⁺ b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b⁺` is
`a^{f_k(x)} b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b^{g_k(x)}`.

The source assumes `C ⊆ 0⁺X*1⁺` over `X = {0, 1}`; neither assumption is needed here, and the
letters need not be distinct (for `a = b` every `N_k` is empty). The source refers to [55] for the
proof; this proof is original. -/
theorem IsSolid.exists_solidityCondition {C : Set (List α)} (hC : IsSolid C) :
    ∃ f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ,
      (∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) ∧
      SolidityCondition a b (blockShapes a b C) f g ∧
      ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
        {altBlockWord a b (f k x) (ofFn x) (g k x)} := by
  have : ∀ k (x : Fin (2 * k) → ℕ), ∃ m n, x ∈ blockShapes a b C k →
      0 < m ∧ 0 < n ∧ altBlockWord a b m (ofFn x) n ∈ C := by
    intro k x
    by_cases hx : x ∈ blockShapes a b C k
    · obtain ⟨w, hw, m, n, hm, hn, rfl⟩ := hx.2
      exact ⟨m, n, fun _ => ⟨hm, hn, hw⟩⟩
    · exact ⟨1, 1, fun h => (hx h).elim⟩
  choose f g hfg using this
  refine ⟨f, g, fun k x hx => ⟨(hfg k x hx).1, (hfg k x hx).2.1⟩, ?_, fun k x hx => ?_⟩
  · intro k x hx y hy t ht htk c e
    obtain ⟨hfx, hgx, hX⟩ := hfg k x hx
    obtain ⟨hfy, hgy, hY⟩ := hfg k y hy
    by_cases hab : a = b
    · subst hab
      exact (hC.replicate_append_replicate_not_mem hfx hgx _ hX).elim
    exact hC.append_ne_of_altBlockWord_mem hab hfx hgx hfy hgy hX hY
      (not_even_two_mul_sub_one ht) (by simp; omega) (not_even_two_mul_sub_one (by omega))
      (by simp; omega) c e
  · obtain ⟨hfx, hgx, hX⟩ := hfg k x hx
    exact (hC.subsingleton_inter_posPowWrap _ _ _).eq_singleton_of_mem
      ⟨hX, _, _, hfx, hgx, rfl⟩

/-- A nonempty word `u` that is a prefix of `altBlocks a b X` and a suffix of `altBlocks a b Y`
starts inside an `a`-block of `Y` and ends inside a block of `X`, with matching blocks. -/
theorem exists_border (hab : a ≠ b) {u p r : List α} {X Y : List ℕ}
    (hX : ∀ z ∈ X, 0 < z) (hY : ∀ z ∈ Y, 0 < z) (hu : u ≠ [])
    (hXu : u ++ r = altBlocks a b X) (hYu : p ++ u = altBlocks a b Y) :
    ∃ P₁ x P₂ Q₁ y Q₂ c d, X = P₁ ++ x :: P₂ ∧ Y = Q₁ ++ y :: Q₂ ∧ Even Q₁.length ∧
      0 < c ∧ c ≤ y ∧ 0 < d ∧ d ≤ x ∧ P₁ ++ [d] = c :: Q₂ ∧ u = altBlocks a b (c :: Q₂) := by
  obtain ⟨P₁, x, P₂, d, rfl, hd, hdx, hu₁⟩ := exists_eq_altBlocks_of_append_eq_left hu hXu
  obtain ⟨Q₁, y, Q₂, c, rfl, hc, hcy, hu₂⟩ := exists_eq_altBlocks_of_append_eq_right hu hYu
  have hP : ∀ z ∈ P₁ ++ [d], 0 < z :=
    forall_mem_append.mpr ⟨fun z hz => hX z (by simp [hz]), by simpa using hd⟩
  have hQ : ∀ z ∈ c :: Q₂, 0 < z := forall_mem_cons.mpr ⟨hc, fun z hz => hY z (by simp [hz])⟩
  have heven : Even Q₁.length := by
    by_contra hne
    obtain ⟨z, Z, hzZ⟩ : ∃ z Z, P₁ ++ [d] = z :: Z := by cases P₁ <;> simp
    have h₁ := head?_altBlocks_cons (a := a) (b := b) (hP z (by simp [hzZ])) Z
    rw [← hzZ, ← hu₁, hu₂] at h₁
    simp only [hne, ↓reduceIte, head?_altBlocks_cons hc, Option.some.injEq] at h₁
    exact hab h₁.symm
  simp only [heven, ↓reduceIte] at hu₂
  exact ⟨P₁, x, P₂, Q₁, y, Q₂, c, d, rfl, rfl, heven, hc, hcy, hd, hdx,
    altBlocks_injective hab hP hQ (hu₁.symm.trans hu₂), hu₂⟩

private theorem pos_cons_append {m n : ℕ} {X : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : ∀ z ∈ X, 0 < z) : ∀ z ∈ m :: (X ++ [n]), 0 < z := by
  intro z hz
  simp only [mem_cons, mem_append, not_mem_nil, or_false] at hz
  rcases hz with rfl | hz | rfl
  · exact hm
  · exact hX z hz
  · exact hn

/-- The overlap step of the converse of Lemma 11.1: a nonempty proper suffix of the codeword of
`Y` that is a proper prefix of the codeword of `X` violates the solidity condition. -/
private theorem exists_sol_of_overlap (hab : a ≠ b) {k m n m' n' : ℕ} {X Y : List ℕ}
    (hX : ∀ z ∈ X, 0 < z) (hY : ∀ z ∈ Y, 0 < z) (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m')
    (hn' : 0 < n') (hXk : X.length = 2 * k) (hYk : Y.length = 2 * k)
    (hXY : X = Y → m = m' ∧ n = n') {u₁ u₂ u₃ : List α} (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hY₁ : u₁ ++ u₂ = altBlockWord a b m' Y n') (hX₂ : u₂ ++ u₃ = altBlockWord a b m X n) :
    ∃ t, 1 ≤ t ∧ t ≤ k ∧ ∃ c e : ℕ,
      replicate c a ++ (replicate m a ++ altBlocks b a (X.take (2 * t - 1))) =
        altBlocks a b (Y.drop (2 * (k - t + 1) - 1)) ++ replicate n' b ++ replicate e b := by
  rw [altBlockWord_eq_altBlocks a b m ⟨k, by omega⟩] at hX₂
  rw [altBlockWord_eq_altBlocks a b m' ⟨k, by omega⟩] at hY₁
  obtain ⟨P₁, x, P₂, Q₁, y, Q₂, c, d, hXP, hYQ, ⟨r, hr⟩, hc, hcy, hd, hdx, hPQ, rfl⟩ :=
    exists_border hab (pos_cons_append hm hn hX) (pos_cons_append hm' hn' hY) h₂ hX₂ hY₁
  rcases P₁ with _ | ⟨p₀, P₁⟩
  · obtain ⟨-, rfl⟩ := cons.inj hPQ
    exact absurd (congrArg length hYQ) (by simp; omega)
  simp only [cons_append, cons.injEq] at hPQ hXP
  obtain ⟨rfl, rfl⟩ := hPQ
  obtain ⟨rfl, hXP⟩ := hXP
  rcases Q₁ with _ | ⟨q₀, Q₁⟩
  · simp only [nil_append, cons.injEq] at hYQ
    obtain ⟨rfl, hYQ⟩ := hYQ
    obtain ⟨rfl, hd'⟩ := append_inj' hYQ rfl
    obtain ⟨rfl⟩ : n' = d := by simpa using hd'
    rcases eq_nil_or_concat' P₂ with rfl | ⟨P₂, z, rfl⟩
    · obtain ⟨rfl, hx⟩ := append_inj' hXP rfl
      obtain ⟨rfl, rfl⟩ := hXY rfl
      exact (h₃ (by simpa using hX₂)).elim
    · exact absurd (congrArg length hXP) (by simp; omega)
  simp only [cons_append, cons.injEq] at hYQ
  obtain ⟨rfl, hYQ⟩ := hYQ
  obtain ⟨rfl, hd'⟩ := append_inj' (hYQ.trans (append_assoc Q₁ (y :: P₁) [d]).symm) rfl
  obtain ⟨rfl⟩ : n' = d := by simpa using hd'
  rcases eq_nil_or_concat' P₂ with rfl | ⟨P₂, z, rfl⟩
  · obtain ⟨rfl, -⟩ := append_inj' hXP rfl
    exact absurd hYk (by simp; omega)
  obtain ⟨rfl, -⟩ := append_inj'
    (hXP.trans (by simp : P₁ ++ x :: (P₂ ++ [z]) = (P₁ ++ x :: P₂) ++ [z])) rfl
  simp only [length_append, length_cons] at hXk hYk hr
  refine ⟨P₁.length / 2 + 1, by omega, by omega, y - m, x - n', ?_⟩
  rw [show 2 * (P₁.length / 2 + 1) - 1 = P₁.length + 1 by omega,
    show 2 * (k - (P₁.length / 2 + 1) + 1) - 1 = Q₁.length by omega]
  have hP₁ : Even P₁.length := ⟨k - r, by omega⟩
  have h₁ : take (P₁.length + 1) (P₁ ++ x :: P₂) = P₁ ++ [x] := by
    rw [show P₁ ++ x :: P₂ = (P₁ ++ [x]) ++ P₂ by simp]
    exact take_left' (by simp)
  rw [h₁, drop_left' rfl, altBlocks_append, altBlocks_cons, altBlocks_cons, ← append_assoc,
    ← replicate_add, Nat.sub_add_cancel hcy, append_assoc _ _ (replicate (x - n') b),
    ← replicate_add, Nat.add_sub_cancel' hdx]
  simp [hP₁]

/-- If `altBlocks a b X` (with `X ≠ []` and positive blocks) is an infix of `altBlocks a b Y`,
then `X = c :: Q₂` is a factor of `Y` except for its first and last block: `Y = L₁ ++ q :: L₂`
with `L₁ ++ [d] = Q₁ ++ y :: Q₂`, `Q₁` of even length, `c ≤ y` and `d ≤ q`. -/
theorem exists_of_altBlocks_infix (hab : a ≠ b) {X Y : List ℕ} (hX : ∀ z ∈ X, 0 < z)
    (hY : ∀ z ∈ Y, 0 < z) (hXne : X ≠ []) (h : altBlocks a b X <:+: altBlocks a b Y) :
    ∃ L₁ q L₂ d Q₁ y Q₂ c, Y = L₁ ++ q :: L₂ ∧ d ≤ q ∧ L₁ ++ [d] = Q₁ ++ y :: Q₂ ∧
      Even Q₁.length ∧ c ≤ y ∧ X = c :: Q₂ := by
  obtain ⟨p, s, h⟩ := h
  have hW : altBlocks a b X ≠ [] := by
    obtain ⟨z, Z, rfl⟩ := exists_cons_of_ne_nil hXne
    have := head?_altBlocks_cons (a := a) (b := b) (hX z mem_cons_self) Z
    rintro h
    simp [h] at this
  obtain ⟨L₁, q, L₂, d, rfl, hd, hdq, hpW⟩ := exists_eq_altBlocks_of_append_eq_left
    (u := p ++ altBlocks a b X) (append_ne_nil_of_right_ne_nil p hW) h
  have hQ : ∀ z ∈ L₁ ++ [d], 0 < z :=
    forall_mem_append.mpr ⟨fun z hz => hY z (by simp [hz]), by simpa using hd⟩
  obtain ⟨-, -, -, Q₁, y, Q₂, c, -, -, hQ₁, hQe, hc, hcy, -, -, -, hWQ⟩ :=
    exists_border hab hX hQ hW (append_nil _) hpW
  have hcQ : ∀ z ∈ c :: Q₂, 0 < z :=
    forall_mem_cons.mpr ⟨hc, fun z hz => hQ z (by simp [hQ₁, hz])⟩
  exact ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, rfl, hdq, hQ₁, hQe, hcy,
    altBlocks_injective hab hX hcQ hWQ⟩

/-- The infix step of the converse of Lemma 11.1: if the codeword of `X` is an infix of the
codeword of `Y`, with the same number of inner blocks, then `X = Y`. -/
private theorem eq_of_altBlockWord_infix (hab : a ≠ b) {m n m' n' : ℕ} {X Y : List ℕ}
    (hX : ∀ z ∈ X, 0 < z) (hY : ∀ z ∈ Y, 0 < z) (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m')
    (hn' : 0 < n') (hXY : X.length = Y.length) (hXe : Even X.length)
    (h : altBlockWord a b m X n <:+: altBlockWord a b m' Y n') : X = Y := by
  rw [altBlockWord_eq_altBlocks a b m hXe, altBlockWord_eq_altBlocks a b m' (hXY ▸ hXe)] at h
  obtain ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, hYL, -, hLQ, -, -, hXQ⟩ := exists_of_altBlocks_infix hab
    (pos_cons_append hm hn hX) (pos_cons_append hm' hn' hY) (cons_ne_nil _ _) h
  obtain ⟨rfl, rfl⟩ := cons_eq_cons.mp hXQ
  have h₁ := congrArg length hYL
  have h₂ := congrArg length hLQ
  simp only [length_cons, length_append, length_nil] at h₁ h₂
  obtain rfl : Q₁ = [] := length_eq_zero_iff.mp (by omega)
  obtain rfl : L₂ = [] := length_eq_zero_iff.mp (by omega)
  obtain ⟨rfl, -⟩ := append_inj' (hLQ.trans (by simp : [] ++ y :: (X ++ [n]) = y :: X ++ [n])) rfl
  obtain ⟨-, hYX⟩ := cons_eq_cons.mp (hYL.trans (by simp : y :: X ++ [q] = y :: (X ++ [q])))
  exact (append_inj' hYX rfl).1.symm

/-- **[JurgensenKonstantinidis1997, §11, Lemma 11.1, converse part, p. 592]** Let `N` be a set
of `2k`-tuples of positive integers and let `f`, `g` be positive on `N` and satisfy the
solidity condition at `k`. Then the codewords `a^{f(x)} b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b^{g(x)}`
for `x ∈ N` (`0^{f_k(x)}1^{x₁}0^{x₂}⋯1^{x_{2k-1}}0^{x_{2k}}1^{g_k(x)}` in the source, with
`0 = a`, `1 = b`) form a solid code.

The source states this for `k ≥ 1` with `N_k ≠ ∅`, assuming `Sol(N, f, g)` for all indices;
here every `k` is allowed and only the condition at `k` is used. The source refers to [55] for
the proof; this proof is original. -/
theorem isSolid_setOf_altBlockWord (hab : a ≠ b) {k : ℕ} {N : Set (Fin (2 * k) → ℕ)}
    {f g : (Fin (2 * k) → ℕ) → ℕ} (hN : ∀ x ∈ N, ∀ i, 0 < x i) (hf : ∀ x ∈ N, 0 < f x)
    (hg : ∀ x ∈ N, 0 < g x) (hSol : SolidityConditionAt a b k N f g) :
    IsSolid {w | ∃ x ∈ N, w = altBlockWord a b (f x) (ofFn x) (g x)} := by
  have hpos : ∀ x ∈ N, ∀ z ∈ ofFn x, 0 < z := fun x hx z hz => by
    obtain ⟨i, rfl⟩ := mem_ofFn.mp hz; exact hN x hx i
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    have := congrArg length h
    simp only [length_nil, length_append, length_replicate] at this
    have := hf x hx
    omega
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    obtain rfl := ofFn_injective (eq_of_altBlockWord_infix hab (hpos x hx) (hpos y hy) (hf x hx)
      (hg x hx) (hf y hy) (hg y hy) (by simp) ⟨k, by simp; omega⟩ h)
    rfl
  · rintro u₁ u₂ u₃ - h₂ h₃ ⟨y, hy, hY⟩ ⟨x, hx, hX⟩
    have hXY : ofFn x = ofFn y → f x = f y ∧ g x = g y := fun h => by
      obtain rfl := ofFn_injective h; exact ⟨rfl, rfl⟩
    obtain ⟨t, ht, htk, c, e, h⟩ := exists_sol_of_overlap hab (hpos x hx) (hpos y hy) (hf x hx)
      (hg x hx) (hf y hy) (hg y hy) length_ofFn length_ofFn hXY h₂ h₃ hY hX
    exact hSol x hx y hy t ht htk c e h

/-- **[JurgensenKonstantinidis1997, §11, Lemma 11.1, p. 592], both directions for one `k`.**
Let `C` be a language all of whose words have the shape `a⁺ b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b⁺` of
some `2k`-tuple `x` of positive integers, for a fixed `k`. Then `C` is a solid code iff there
are `f`, `g`, positive on `N_k = blockShapes a b C k`, satisfying the solidity condition at `k`
and such that `a^{f(x)} b^{x₁} ⋯ a^{x_{2k}} b^{g(x)}` is the only word of `C` of the shape of
each `x ∈ N_k`. This combination of the two parts of Lemma 11.1 is not stated in the source;
its proof (via `IsSolid.exists_solidityCondition` and `isSolid_setOf_altBlockWord`) is
original. -/
theorem isSolid_iff_exists_solidityConditionAt (hab : a ≠ b) {k : ℕ} {C : Set (List α)}
    (hC : ∀ w ∈ C, ∃ x : Fin (2 * k) → ℕ, (∀ i, 0 < x i) ∧
      w ∈ posPowWrap a (altBlocks b a (ofFn x)) b) :
    IsSolid C ↔ ∃ f g : (Fin (2 * k) → ℕ) → ℕ,
      (∀ x ∈ blockShapes a b C k, 0 < f x ∧ 0 < g x) ∧
      SolidityConditionAt a b k (blockShapes a b C k) f g ∧
      ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
        {altBlockWord a b (f x) (ofFn x) (g x)} := by
  constructor
  · intro h
    obtain ⟨f, g, h₁, h₂, h₃⟩ := h.exists_solidityCondition
    exact ⟨f k, g k, h₁ k, h₂ k, h₃ k⟩
  · rintro ⟨f, g, hfg, hSol, hC'⟩
    convert isSolid_setOf_altBlockWord hab (N := blockShapes a b C k) (fun x hx => hx.1)
      (fun x hx => (hfg x hx).1)
      (fun x hx => (hfg x hx).2) hSol using 1
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, hwx⟩ := hC w hw
      have hxN : x ∈ blockShapes a b C k := ⟨hx, w, hw, hwx⟩
      exact ⟨x, hxN, (hC' x hxN).subset ⟨hw, hwx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hC' x hx).symm.subset rfl).1

/-- Non-vacuity of `Sol`: for `k = 1`, `N = {(1, 1)}` and `f = g = 2` (the codeword
`a²bab²`), the solidity condition holds. -/
private example : SolidityConditionAt false true 1 {fun _ => 1} (fun _ => 2) (fun _ => 2) := by
  rintro x rfl y rfl t ht htk c e h
  obtain rfl : t = 1 := by omega
  have := congrArg (·[1]?) h
  rcases c with _ | _ | c <;> simp [replicate_succ] at this

/-- `Sol` can fail: for `f = g = 1` (the codeword `abab`, which has the border `ab`), the
words `a·b` lie in both sets of the condition. -/
private example : ¬ SolidityConditionAt false true 1 {fun _ => 1} (fun _ => 1) (fun _ => 1) :=
  fun h => h _ rfl _ rfl 1 le_rfl le_rfl 0 0 (by simp [ofFn_succ])

end Lemma111

end Cslib.Language
