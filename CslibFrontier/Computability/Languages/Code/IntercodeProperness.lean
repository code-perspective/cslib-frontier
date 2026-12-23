/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Intercode

/-!
# Properness in the intercode hierarchy

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 554–556, Fig. 6.2] state
that `𝓛_{inter_n} ⊊ 𝓛_{inter_{n+1}}`, draw the classes `𝓛_{m-inter_n}` and `𝓛_{m-inter}` of
`m`-intercodes as a strict hierarchy, and state that `𝓛_{inter}` is a proper subclass of
`𝓛_b ∩ 𝓛_{unif-synch} ∩ Q`. The chapter gives no witnesses for these separations (Fig. 6.2 is
credited to [65]). This file gives witness families over any two distinct letters `a, b`; the
witnesses are original to this formalization.

Letters `i ∈ ℕ` are encoded by the blocks `a bⁱ⁺¹ a` (`blockWord`). An occurrence of an encoded
word inside an encoded word always starts and ends at block boundaries, so a violation of
`C_{inter_n}` among encoded two-letter words `[i, f i]` is a chain
`x, f x, f² x, …, f²ⁿ⁺¹ x` all of whose consecutive pairs are words of the language.

* `linearIntercodeWitness a b n` encodes the words `[i, i + 1]` for `i ≤ 2n`. Its chains have
  length at most `2n + 2`, so it is an intercode of index `n + 1` but not of index `n`.
* `cyclicIntercodeWitness a b c` encodes the words `[i, (i + 1) % c]` for `i < c`. It has
  chains of every length, so it is not an intercode, but every chain of length `2n + 2 ≥ c + 1`
  uses all `c` words, so every subset with fewer than `c` words is an intercode of index `n`.

On the other hand, the inclusion `𝓛_{inter} ⊆ 𝓛_b ∩ 𝓛_{unif-synch} ∩ Q` of p. 555 is an
equality for uniform synchronization in the sense of Definition 4.2 for the noiseless channel
and `η = *` (`IsUniformlySynchronous`): a bifix code that is uniformly synchronous with delay
`n` is an intercode of index `n` (`isIntercode_iff_isBiprefix_isUniformlySynchronous`). So the
properness stated on p. 555 does not hold for that definition.

## Main definitions

* `Cslib.Language.blockWord`: the encoding `i ↦ a bⁱ⁺¹ a` of words over `ℕ`.
* `Cslib.Language.linearIntercodeWitness`, `Cslib.Language.cyclicIntercodeWitness`: the witness
  families.

## Main results

* `isIntercode_succ_linearIntercodeWitness`, `not_isIntercode_linearIntercodeWitness`:
  `𝓛_{inter_n} ⊊ 𝓛_{inter_{n+1}}` for every `n` (p. 554, Fig. 6.2).
* `isMIntercodeOfIndex_cyclicIntercodeWitness`, `not_isMIntercodeOfIndex_cyclicIntercodeWitness`:
  `𝓛_{(m+1)-inter_n} ⊊ 𝓛_{m-inter_n}` for `m ≤ 2n` (Fig. 6.2).
* `isMIntercode_cyclicIntercodeWitness`, `not_isMIntercode_cyclicIntercodeWitness`,
  `not_isIntercode_cyclicIntercodeWitness`: `𝓛_{(m+1)-inter} ⊊ 𝓛_{m-inter}` and
  `𝓛_{inter} ⊊ 𝓛_{m-inter}` for every `m` (Fig. 6.2).
* `isIntercode_iff_isBiprefix_isUniformlySynchronous`: `𝓛_{inter_n}` is the class of bifix
  codes that are uniformly synchronous with delay `n`; hence
  `𝓛_{inter} = 𝓛_b ∩ 𝓛_{unif-synch} ∩ Q` (`exists_isIntercode_iff`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K : Set (List α)} {n : ℕ}

/-! ### Bifix uniformly synchronous codes -/

/-- If `x v₁ ⋯ vₖ` is a product of words of a suffix code `K` and `vᵢ ∈ K`, then `x` is a
product of words of `K`. -/
private theorem exists_flatten_of_isSuffixFree (hK : IsSuffixFree K) {vs : List (List α)}
    (hvs : ∀ v ∈ vs, v ∈ K) {L : List (List α)} {x : List α} (hL : ∀ y ∈ L, y ∈ K)
    (h : L.flatten = x ++ vs.flatten) :
    ∃ L' : List (List α), (∀ y ∈ L', y ∈ K) ∧ L'.flatten = x := by
  induction vs using List.reverseRecOn generalizing L with
  | nil => exact ⟨L, hL, by simpa using h⟩
  | append_singleton vs v ih =>
    rcases List.eq_nil_or_concat L with rfl | ⟨L, l, rfl⟩
    · refine ⟨[], by simp, ?_⟩
      simp only [List.flatten_nil, List.flatten_append, List.flatten_singleton] at h
      exact (List.append_eq_nil_iff.mp h.symm).1.symm
    simp only [List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      ← List.append_assoc] at h
    obtain ⟨h₁, -⟩ := hK.append_inj (hL l (by simp)) (hvs v (by simp)) h
    exact ih (fun v hv => hvs v (by simp [hv])) (fun y hy => hL y (by simp [hy])) h₁

/-- If `v₁ ⋯ vₖ x` is a product of words of a prefix code `K` and `vᵢ ∈ K`, then `x` is a
product of words of `K`. -/
private theorem exists_flatten_of_isPrefixFree (hK : IsPrefixFree K) {vs : List (List α)}
    (hvs : ∀ v ∈ vs, v ∈ K) {L : List (List α)} {x : List α} (hL : ∀ y ∈ L, y ∈ K)
    (h : L.flatten = vs.flatten ++ x) :
    ∃ L' : List (List α), (∀ y ∈ L', y ∈ K) ∧ L'.flatten = x := by
  induction vs generalizing L with
  | nil => exact ⟨L, hL, by simpa using h⟩
  | cons v vs ih =>
    rcases L with _ | ⟨l, L⟩
    · refine ⟨[], by simp, ?_⟩
      simp only [List.flatten_nil, List.flatten_cons, List.append_assoc] at h
      exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.symm).2).2.symm
    simp only [List.flatten_cons, List.append_assoc] at h
    have hlv : l = v := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append l _)
        (h ▸ List.prefix_append v _) with h' | h'
      · exact hK l (hL l (by simp)) v (hvs v (by simp)) h'
      · exact (hK v (hvs v (by simp)) l (hL l (by simp)) h').symm
    subst hlv
    exact ih (fun v hv => hvs v (by simp [hv])) (fun y hy => hL y (by simp [hy]))
      (List.append_cancel_left h)

/-- A bifix code of nonempty words that is uniformly synchronous with delay `n` is an intercode
of index `n`: if `u₁ ⋯ uₙ₊₁ = w₁ v₁ ⋯ vₙ w₂`, uniform synchronization makes `w₁ v₁ ⋯ vₙ` and
`v₁ ⋯ vₙ w₂` messages, the bifix property makes `w₁` and `w₂` messages, and unique decoding
compares the numbers of factors. -/
theorem IsBiprefix.isIntercode_of_isUniformlySynchronous (hε : [] ∉ K) (hK : IsBiprefix K)
    (hs : IsUniformlySynchronous K n) : IsIntercode n K := by
  refine ⟨hε, fun us vs hus hvs huK hvK w₁ w₂ h₁ h₂ heq => ?_⟩
  obtain ⟨hl, hr⟩ := hs vs hvs hvK w₁ w₂ (heq ▸ Language.join_mem_kstar huK)
  obtain ⟨Ll, hl, hLl⟩ := Language.mem_kstar.mp hl
  obtain ⟨Lr, hr, hLr⟩ := Language.mem_kstar.mp hr
  obtain ⟨L₁, hL₁, rfl⟩ := exists_flatten_of_isSuffixFree hK.2 hvK hLl hl.symm
  obtain ⟨L₃, hL₃, rfl⟩ := exists_flatten_of_isPrefixFree hK.1 hvK hLr hr.symm
  have := hK.isUniquelyDecodable hε us (L₁ ++ vs ++ L₃) huK
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      exacts [hL₁ y hy, hvK y hy, hL₃ y hy])
    (by simpa [List.append_assoc] using heq)
  have h₁ : L₁ ≠ [] := by rintro rfl; exact h₁ rfl
  have h₂ : L₃ ≠ [] := by rintro rfl; exact h₂ rfl
  have := congrArg List.length this
  simp only [List.length_append, hus, hvs] at this
  have := List.length_pos_of_ne_nil h₁
  have := List.length_pos_of_ne_nil h₂
  omega

/-- [JurgensenKonstantinidis1997, §6, pp. 554–555]: the intercodes of index `n` are exactly the
bifix codes of nonempty words that are uniformly synchronous with delay `n`. The direction from
intercodes is stated in the chapter; the converse is not. -/
theorem isIntercode_iff_isBiprefix_isUniformlySynchronous :
    IsIntercode n K ↔ [] ∉ K ∧ IsBiprefix K ∧ IsUniformlySynchronous K n :=
  ⟨fun h => ⟨h.1, ⟨h.isPrefixFree, h.isSuffixFree⟩, h.isUniformlySynchronous⟩,
    fun ⟨hε, hb, hs⟩ => hb.isIntercode_of_isUniformlySynchronous hε hs⟩

/-- [JurgensenKonstantinidis1997, §6, p. 555]: `𝓛_{inter} = 𝓛_b ∩ 𝓛_{unif-synch} ∩ Q`, with
`𝓛_{unif-synch}` the uniformly synchronous codes for the noiseless channel and `η = *`. The
chapter states that `𝓛_{inter}` is a proper subclass; for this notion of uniform synchronization
the two classes coincide. The condition `Q` (only primitive words) is redundant, since every
intercode consists of primitive words. -/
theorem exists_isIntercode_iff :
    (∃ n, IsIntercode n K) ↔ [] ∉ K ∧ IsBiprefix K ∧ (∃ n, IsUniformlySynchronous K n) ∧
      ∀ w ∈ K, Combinatorics.Words.IsPrimitive w := by
  refine ⟨fun ⟨n, h⟩ => ?_, fun ⟨hε, hb, ⟨n, hs⟩, _⟩ =>
    ⟨n, hb.isIntercode_of_isUniformlySynchronous hε hs⟩⟩
  obtain ⟨hε, hb, hs⟩ := isIntercode_iff_isBiprefix_isUniformlySynchronous.mp h
  exact ⟨hε, hb, ⟨n, hs⟩, fun w hw => h.isPrimitive hw⟩

/-! ### Block encoding -/

/-- The encoding of words over `ℕ` by the blocks `a bⁱ⁺¹ a` (`i ∈ ℕ`). -/
@[expose] def blockWord (a b : α) (w : List ℕ) : List α :=
  w.flatMap fun i => a :: List.replicate (i + 1) b ++ [a]

section BlockWord

variable {a b : α}

@[simp] private theorem blockWord_nil : blockWord a b [] = [] := rfl

private theorem blockWord_cons (i : ℕ) (w : List ℕ) :
    blockWord a b (i :: w) = a :: (List.replicate (i + 1) b ++ a :: blockWord a b w) := by
  simp [blockWord]

private theorem blockWord_append (u v : List ℕ) :
    blockWord a b (u ++ v) = blockWord a b u ++ blockWord a b v := by
  simp [blockWord]

private theorem blockWord_flatten (us : List (List ℕ)) :
    blockWord a b us.flatten = (us.map (blockWord a b)).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [blockWord_append, ih]

private theorem blockWord_eq_nil {w : List ℕ} : blockWord a b w = [] ↔ w = [] := by
  cases w <;> simp [blockWord_cons]

/-- Two blocks `bᵖ a s` and `b^q a t` agree only if `p = q` and `s = t`. -/
private theorem replicate_append_cons_inj (hab : a ≠ b) {p q : ℕ} {s t : List α}
    (h : List.replicate p b ++ a :: s = List.replicate q b ++ a :: t) : p = q ∧ s = t := by
  induction p generalizing q with
  | zero => cases q <;> simp_all [List.replicate_succ]
  | succ p ih =>
    cases q with
    | zero => simp [List.replicate_succ, hab.symm] at h
    | succ q =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact (ih h).imp (by omega) id

/-- An encoded word does not start with `b`. -/
private theorem blockWord_ne_cons (hab : a ≠ b) (w : List ℕ) (r : List α) :
    blockWord a b w ≠ b :: r := by
  cases w <;> simp [blockWord_cons, hab]

/-- An occurrence of `a b` in an encoded word starts at a block boundary. -/
private theorem exists_blockWord_eq_of_eq_append (hab : a ≠ b) :
    ∀ (U : List ℕ) {w₁ r : List α}, blockWord a b U = w₁ ++ a :: b :: r →
      ∃ U₁ U₂, U = U₁ ++ U₂ ∧ blockWord a b U₁ = w₁
  | [], w₁, r, h => by simp at h
  | i :: U, w₁, r, h => by
    rcases w₁ with _ | ⟨x, w₁⟩
    · exact ⟨[], i :: U, rfl, rfl⟩
    rw [blockWord_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, hc, hc'⟩
    · rcases c with _ | ⟨y, c⟩
      · simp only [List.nil_append, List.cons.injEq, true_and] at hc
        exact (blockWord_ne_cons hab U r hc).elim
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      obtain ⟨U₁, U₂, rfl, hU₁⟩ := exists_blockWord_eq_of_eq_append hab U hc
      exact ⟨i :: U₁, U₂, rfl, by rw [blockWord_cons, hU₁]⟩
    · rcases c with _ | ⟨y, c⟩
      · simp only [List.append_nil] at hc
        simp only [List.nil_append, List.cons.injEq, true_and] at hc'
        exact (blockWord_ne_cons hab U r hc'.symm).elim
      simp only [List.cons_append, List.cons.injEq] at hc'
      have : y ∈ List.replicate (i + 1) b := hc ▸ List.mem_append_right _ (by simp)
      exact (hab (hc'.1.trans (List.eq_of_mem_replicate this))).elim

/-- If an encoded word starts with an encoded word `V`, it starts with the blocks of `V`. -/
private theorem exists_eq_append_of_blockWord_eq (hab : a ≠ b) :
    ∀ (V U : List ℕ) {w₂ : List α}, blockWord a b U = blockWord a b V ++ w₂ →
      ∃ U₃, U = V ++ U₃ ∧ blockWord a b U₃ = w₂
  | [], U, w₂, h => ⟨U, rfl, h⟩
  | j :: V, [], w₂, h => by simp [blockWord_cons] at h
  | j :: V, i :: U, w₂, h => by
    simp only [blockWord_cons, List.cons_append, List.cons.injEq, true_and, List.append_assoc]
      at h
    obtain ⟨hij, h⟩ := replicate_append_cons_inj hab h
    obtain ⟨U₃, rfl, hU₃⟩ := exists_eq_append_of_blockWord_eq hab V U h
    exact ⟨U₃, by simp [show i = j by omega], hU₃⟩

/-- **Synchronization of the block encoding.** An occurrence of an encoded nonempty word inside
an encoded word starts and ends at block boundaries. -/
private theorem exists_eq_of_blockWord_eq (hab : a ≠ b) {U V : List ℕ} (hV : V ≠ [])
    {w₁ w₂ : List α} (h : blockWord a b U = w₁ ++ blockWord a b V ++ w₂) :
    ∃ U₁ U₃, U = U₁ ++ V ++ U₃ ∧ blockWord a b U₁ = w₁ ∧ blockWord a b U₃ = w₂ := by
  obtain ⟨j, V', rfl⟩ := List.exists_cons_of_ne_nil hV
  have h' : blockWord a b U =
      w₁ ++ a :: b :: (List.replicate j b ++ a :: blockWord a b V' ++ w₂) := by
    rw [h, blockWord_cons]
    simp [List.replicate_succ]
  obtain ⟨U₁, U₂, rfl, hU₁⟩ := exists_blockWord_eq_of_eq_append hab U h'
  subst hU₁
  rw [blockWord_append, List.append_assoc] at h
  obtain ⟨U₃, rfl, rfl⟩ := exists_eq_append_of_blockWord_eq hab _ U₂ (List.append_cancel_left h)
  exact ⟨U₁, U₃, by simp, rfl, rfl⟩

private theorem blockWord_injective (hab : a ≠ b) : Function.Injective (blockWord a b) := by
  intro U V h
  rcases eq_or_ne V [] with rfl | hV
  · exact blockWord_eq_nil.mp h
  obtain ⟨U₁, U₃, rfl, h₁, h₃⟩ := exists_eq_of_blockWord_eq hab hV (w₁ := []) (w₂ := [])
    (by simpa using h)
  simp [blockWord_eq_nil.mp h₁, blockWord_eq_nil.mp h₃]

/-- A list of images under `g` lifts to a list of preimages. -/
private theorem exists_map_eq_of_forall_mem_image {β : Type*} {g : β → List α} {S : Set β} :
    ∀ {us : List (List α)}, (∀ u ∈ us, u ∈ g '' S) →
      ∃ us' : List β, (∀ u ∈ us', u ∈ S) ∧ us'.map g = us
  | [], _ => ⟨[], by simp, rfl⟩
  | u :: us, h => by
    obtain ⟨u', hu', hu⟩ := h u (by simp)
    obtain ⟨us', hus', hus⟩ := exists_map_eq_of_forall_mem_image (us := us)
      fun x hx => h x (List.mem_cons_of_mem u hx)
    refine ⟨u' :: us', fun x hx => ?_, by rw [List.map_cons, hu, hus]⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [hu', hus' x hx]

/-- The block encoding preserves intercodes of index `n`. -/
private theorem IsIntercode.of_image_blockWord {L : Set (List ℕ)}
    (h : IsIntercode n (blockWord a b '' L)) : IsIntercode n L := by
  refine ⟨fun hε => h.1 ⟨[], hε, rfl⟩, fun us vs hus hvs huL hvL w₁ w₂ h₁ h₂ heq => ?_⟩
  refine h.2 (us.map (blockWord a b)) (vs.map (blockWord a b)) (by simpa) (by simpa)
    (by simpa using fun u hu => ⟨u, huL u hu, rfl⟩)
    (by simpa using fun v hv => ⟨v, hvL v hv, rfl⟩) (blockWord a b w₁) (blockWord a b w₂)
    (by simpa [blockWord_eq_nil]) (by simpa [blockWord_eq_nil]) ?_
  rw [← blockWord_flatten, ← blockWord_flatten, heq, blockWord_append, blockWord_append]

/-- The block encoding reflects intercodes of index `n ≠ 0`. -/
private theorem IsIntercode.image_blockWord (hab : a ≠ b) (hn : n ≠ 0) {L : Set (List ℕ)}
    (h : IsIntercode n L) : IsIntercode n (blockWord a b '' L) := by
  refine ⟨fun ⟨w, hw, hw'⟩ => h.1 (blockWord_eq_nil.mp hw' ▸ hw),
    fun us vs hus hvs huL hvL w₁ w₂ h₁ h₂ heq => ?_⟩
  obtain ⟨us, huL', rfl⟩ := exists_map_eq_of_forall_mem_image huL
  obtain ⟨vs, hvL', rfl⟩ := exists_map_eq_of_forall_mem_image hvL
  rw [List.length_map] at hus hvs
  have hV : vs.flatten ≠ [] := by
    obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil
      (show vs ≠ [] by rintro rfl; simp only [List.length_nil] at hvs; omega)
    have hv0 : v ≠ [] := fun hv => h.1 (hv ▸ hvL' v (by simp))
    simp [hv0]
  rw [← blockWord_flatten, ← blockWord_flatten] at heq
  obtain ⟨U₁, U₃, hU, rfl, rfl⟩ := exists_eq_of_blockWord_eq hab hV heq
  exact h.2 us vs hus hvs huL' hvL' U₁ U₃ (by rintro rfl; exact h₁ rfl)
    (by rintro rfl; exact h₂ rfl) hU

/-- The block encoding preserves and reflects `m`-intercodes of index `n ≠ 0`. -/
private theorem isMIntercodeOfIndex_image_blockWord_iff (hab : a ≠ b) (hn : n ≠ 0) {m : ℕ}
    {L : Set (List ℕ)} : IsMIntercodeOfIndex m n (blockWord a b '' L) ↔
      IsMIntercodeOfIndex m n L := by
  have hinj := blockWord_injective hab
  refine ⟨fun h M hM hc => (h _ (Set.image_mono hM) ?_).of_image_blockWord,
    fun h M hM hc => ?_⟩
  · rwa [hinj.encard_image]
  · have hM' : M = blockWord a b '' {w : List ℕ | w ∈ L ∧ blockWord a b w ∈ M} := by
      ext x
      constructor
      · intro hx
        obtain ⟨w, hw, rfl⟩ := hM hx
        exact ⟨w, ⟨hw, hx⟩, rfl⟩
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        exact hw
    rw [hM'] at hc ⊢
    exact (h {w : List ℕ | w ∈ L ∧ blockWord a b w ∈ M} (fun _ hw => hw.1)
      (by rwa [hinj.encard_image] at hc)).image_blockWord hab hn

end BlockWord

/-! ### Chains of two-letter words -/

/-- The flattening of a list of two-letter words has twice its length. -/
private theorem length_flatten_of_length_eq_two {us : List (List ℕ)}
    (h : ∀ u ∈ us, u.length = 2) : us.flatten.length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h u (by simp), ih fun x hx => h x (by simp [hx])]
    ring

/-- In `x v₁ ⋯ vₖ y = u₁ ⋯ uₖ₊₁` with all words of the form `[i, f i]`, the words
`[fʲ x, fʲ⁺¹ x]` with `j ≤ 2k` are the factors `u₁, v₁, u₂, …, uₖ₊₁`. -/
private theorem mem_of_flatten_eq_cons (f : ℕ → ℕ) :
    ∀ (k : ℕ) (us vs : List (List ℕ)) (x y : ℕ), us.length = k + 1 → vs.length = k →
      (∀ u ∈ us, ∃ i, u = [i, f i]) → (∀ v ∈ vs, ∃ i, v = [i, f i]) →
      us.flatten = x :: (vs.flatten ++ [y]) →
      ∀ j ≤ 2 * k, [f^[j] x, f^[j + 1] x] ∈ us ++ vs := by
  intro k
  induction k with
  | zero =>
    intro us vs x y hus hvs huf _ h j hj
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hus
    obtain ⟨i, rfl⟩ := huf u (by simp)
    rw [List.length_eq_zero_iff] at hvs
    subst hvs
    obtain rfl : j = 0 := by omega
    simp_all
  | succ k ih =>
    intro us vs x y hus hvs huf hvf h j hj
    obtain ⟨u, us, rfl⟩ := List.exists_cons_of_length_eq_add_one hus
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hvs
    obtain ⟨i, rfl⟩ := huf u (by simp)
    obtain ⟨i', rfl⟩ := hvf v (by simp)
    simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have ih := ih us vs (f (f i)) y (by simpa using hus) (by simpa using hvs)
      (fun u hu => huf u (by simp [hu])) (fun v hv => hvf v (by simp [hv])) h
    match j, hj with
    | 0, _ => simp
    | 1, _ => simp
    | j + 2, hj =>
      have := ih j (by omega)
      simp only [Function.iterate_succ_apply] at this ⊢
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto

/-- A language of words `[i, f i]` is an intercode of index `n` if no chain
`x, f x, …, f²ⁿ⁺¹ x` has all its consecutive pairs in it. -/
private theorem isIntercode_of_forall_not_chain {f : ℕ → ℕ} {L : Set (List ℕ)}
    (hL : ∀ w ∈ L, ∃ i, w = [i, f i])
    (h : ∀ x, ¬ ∀ j ≤ 2 * n, [f^[j] x, f^[j + 1] x] ∈ L) : IsIntercode n L := by
  refine ⟨fun hε => by simpa using hL [] hε, fun us vs hus hvs huL hvL w₁ w₂ h₁ h₂ heq => ?_⟩
  have hlen (w) (hw : w ∈ L) : w.length = 2 := by obtain ⟨i, rfl⟩ := hL w hw; rfl
  have hl := congrArg List.length heq
  simp only [List.length_append, length_flatten_of_length_eq_two fun u hu => hlen u (huL u hu),
    length_flatten_of_length_eq_two fun v hv => hlen v (hvL v hv), hus, hvs] at hl
  have := List.length_pos_of_ne_nil h₁
  have := List.length_pos_of_ne_nil h₂
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show w₁.length = 1 by omega)
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show w₂.length = 1 by omega)
  refine h x fun j hj => ?_
  have := mem_of_flatten_eq_cons f n us vs x y hus hvs (fun u hu => hL u (huL u hu))
    (fun v hv => hL v (hvL v hv)) (by simpa using heq) j hj
  rcases List.mem_append.mp this with h | h
  exacts [huL _ h, hvL _ h]

/-- The consecutive pairs `[g j, g (j + 1)]` with `j ≤ 2n + 1` give `u₁ ⋯ uₙ₊₁ = x v₁ ⋯ vₙ y`. -/
private theorem flatten_chain (g : ℕ → ℕ) (n : ℕ) :
    ((List.range (n + 1)).map fun j => [g (2 * j), g (2 * j + 1)]).flatten =
      g 0 :: (((List.range n).map fun j => [g (2 * j + 1), g (2 * j + 2)]).flatten ++
        [g (2 * n + 1)]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, List.range_succ]
    simp [List.append_assoc, show 2 * (n + 1) = 2 * n + 2 by ring]

/-- A language containing all consecutive pairs `[g j, g (j + 1)]` with `j ≤ 2n` is not an
intercode of index `n`. -/
private theorem not_isIntercode_of_chain {L : Set (List ℕ)} (g : ℕ → ℕ)
    (h : ∀ j ≤ 2 * n, [g j, g (j + 1)] ∈ L) : ¬ IsIntercode n L := fun hL =>
  hL.2 ((List.range (n + 1)).map fun j => [g (2 * j), g (2 * j + 1)])
    ((List.range n).map fun j => [g (2 * j + 1), g (2 * j + 2)]) (by simp) (by simp)
    (fun u hu => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      exact h (2 * j) (by simp at hj; omega))
    (fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact h (2 * j + 1) (by simp at hj; omega)) [g 0] [g (2 * n + 1)]
    (by simp) (by simp) (by simpa using flatten_chain g n)

/-! ### The witness families -/

/-- The words `a bⁱ⁺¹ a a bⁱ⁺² a` for `i ≤ 2n`, the encodings of `[i, i + 1]`. This language is an
intercode of index `n + 1` but not of index `n`; it is original to this formalization. -/
@[expose] def linearIntercodeWitness (a b : α) (n : ℕ) : Set (List α) :=
  (fun i => blockWord a b [i, i + 1]) '' Set.Iic (2 * n)

/-- The words `a bⁱ⁺¹ a a bʲ⁺¹ a` with `i < c` and `j = (i + 1) % c`, the encodings of
`[i, (i + 1) % c]`. It is an `(c - 1)`-intercode of index `n` for `c ≤ 2n + 1` but not a
`c`-intercode; it is original to this formalization. -/
@[expose] def cyclicIntercodeWitness (a b : α) (c : ℕ) : Set (List α) :=
  (fun i => blockWord a b [i, (i + 1) % c]) '' Set.Iio c

section Witnesses

variable {a b : α}

private theorem linearIntercodeWitness_eq (a b : α) (n : ℕ) :
    linearIntercodeWitness a b n =
      blockWord a b '' ((fun i => [i, i + 1]) '' Set.Iic (2 * n)) := by
  rw [linearIntercodeWitness, Set.image_image]

private theorem cyclicIntercodeWitness_eq (a b : α) (c : ℕ) :
    cyclicIntercodeWitness a b c =
      blockWord a b '' ((fun i => [i, (i + 1) % c]) '' Set.Iio c) := by
  rw [cyclicIntercodeWitness, Set.image_image]

/-- [JurgensenKonstantinidis1997, §6, p. 554, and Fig. 6.2]: `linearIntercodeWitness a b n` is an
intercode of index `n + 1`. -/
theorem isIntercode_succ_linearIntercodeWitness (hab : a ≠ b) (n : ℕ) :
    IsIntercode (n + 1) (linearIntercodeWitness a b n) := by
  rw [linearIntercodeWitness_eq]
  refine IsIntercode.image_blockWord hab n.succ_ne_zero
    (isIntercode_of_forall_not_chain (f := (· + 1)) (by simp) fun x h => ?_)
  obtain ⟨i, hi, hi'⟩ := h (2 * (n + 1)) le_rfl
  have hit (k : ℕ) : (· + 1)^[k] x = x + k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.add_assoc]
  simp only [List.cons.injEq, hit] at hi'
  simp only [Set.mem_Iic] at hi
  omega

/-- [JurgensenKonstantinidis1997, §6, p. 554, and Fig. 6.2]: `linearIntercodeWitness a b n` is not
an intercode of index `n`. With `isIntercode_succ_linearIntercodeWitness`, this shows
`𝓛_{inter_n} ⊊ 𝓛_{inter_{n+1}}`. -/
theorem not_isIntercode_linearIntercodeWitness (n : ℕ) :
    ¬ IsIntercode n (linearIntercodeWitness a b n) := by
  rw [linearIntercodeWitness_eq]
  exact fun h => not_isIntercode_of_chain (L := (fun i => [i, i + 1]) '' Set.Iic (2 * n)) id
    (fun j hj => ⟨j, Set.mem_Iic.mpr hj, rfl⟩) h.of_image_blockWord

private theorem encard_Iio_nat (k : ℕ) : (Set.Iio k).encard = k := by
  rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Every word of the letter-level cyclic language is used by a chain of length `c`. -/
private theorem cyclic_subset_of_chain {c : ℕ} {L : Set (List ℕ)} {x : ℕ}
    (hc : c ≤ 2 * n + 1)
    (h : ∀ j ≤ 2 * n, [(fun i => (i + 1) % c)^[j] x, (fun i => (i + 1) % c)^[j + 1] x] ∈ L)
    (hx : x < c) : (fun i => [i, (i + 1) % c]) '' Set.Iio c ⊆ L := by
  have hit (j : ℕ) : (fun i => (i + 1) % c)^[j] x = (x + j) % c := by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hx]
    | succ j ih => rw [Function.iterate_succ_apply', ih, Nat.mod_add_mod, Nat.add_assoc]
  rintro _ ⟨i, hi, rfl⟩
  have hi : i < c := hi
  have hk : (i + c - x) % c < c := Nat.mod_lt _ (by omega)
  have e₁ : (x + (i + c - x) % c) % c = i := by
    rw [Nat.add_mod_mod, show x + (i + c - x) = i + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  have e₂ : (x + ((i + c - x) % c + 1)) % c = (i + 1) % c := by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, e₁]
  have := h ((i + c - x) % c) (by omega)
  rwa [hit, hit, e₂, e₁] at this

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: for `m ≤ 2n`, `cyclicIntercodeWitness a b (m + 1)` is
an `m`-intercode of index `n`: a violation of `C_{inter_n}` uses all its `m + 1` words. -/
theorem isMIntercodeOfIndex_cyclicIntercodeWitness (hab : a ≠ b) {m : ℕ} (hm : m ≤ 2 * n) :
    IsMIntercodeOfIndex m n (cyclicIntercodeWitness a b (m + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro L _ hL
    obtain rfl : m = 0 := by omega
    rw [show L = ∅ by simpa using hL]
    exact isIntercode_empty 0
  rw [cyclicIntercodeWitness_eq, isMIntercodeOfIndex_image_blockWord_iff hab hn.ne']
  intro L hL hc
  refine isIntercode_of_forall_not_chain (f := fun i => (i + 1) % (m + 1))
    (fun w hw => by obtain ⟨i, -, rfl⟩ := hL hw; exact ⟨i, rfl⟩) fun x h => ?_
  obtain ⟨i, hi, hi'⟩ := hL (h 0 (by omega))
  simp only [List.cons.injEq, Function.iterate_zero, id_eq] at hi'
  have hsub := cyclic_subset_of_chain (by omega) h (hi'.1 ▸ hi)
  have := (Set.encard_le_encard hsub).trans hc
  rw [Set.InjOn.encard_image (fun i _ j _ h => by simpa using congrArg List.head? h),
    encard_Iio_nat] at this
  norm_cast at this
  omega

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `cyclicIntercodeWitness a b c` with `c ≠ 0` is not
an intercode of any index. -/
theorem not_isIntercode_cyclicIntercodeWitness {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    ¬ IsIntercode n (cyclicIntercodeWitness a b c) := by
  rw [cyclicIntercodeWitness_eq]
  refine fun h => not_isIntercode_of_chain (fun j => j % c) (fun j _ => ?_) h.of_image_blockWord
  exact ⟨j % c, Nat.mod_lt _ (by omega), by simp [Nat.add_mod]⟩

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `cyclicIntercodeWitness a b (m + 1)` is not an
`(m + 1)`-intercode of any index `n`. With `isMIntercodeOfIndex_cyclicIntercodeWitness`, this
shows `𝓛_{(m+1)-inter_n} ⊊ 𝓛_{m-inter_n}` for `m ≤ 2n`. -/
theorem not_isMIntercodeOfIndex_cyclicIntercodeWitness (m n : ℕ) :
    ¬ IsMIntercodeOfIndex (m + 1) n (cyclicIntercodeWitness a b (m + 1)) := by
  refine fun h => not_isIntercode_cyclicIntercodeWitness m.succ_ne_zero n (h _ subset_rfl ?_)
  exact (Set.encard_image_le _ _).trans (encard_Iio_nat _).le

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `cyclicIntercodeWitness a b (m + 1)` is an
`m`-intercode. -/
theorem isMIntercode_cyclicIntercodeWitness (hab : a ≠ b) (m : ℕ) :
    IsMIntercode m (cyclicIntercodeWitness a b (m + 1)) :=
  (isMIntercodeOfIndex_cyclicIntercodeWitness (n := m) hab (by omega)).isMIntercode

/-- [JurgensenKonstantinidis1997, Fig. 6.2]: `cyclicIntercodeWitness a b (m + 1)` is not an
`(m + 1)`-intercode. With `isMIntercode_cyclicIntercodeWitness` and
`not_isIntercode_cyclicIntercodeWitness`, this shows `𝓛_{(m+1)-inter} ⊊ 𝓛_{m-inter}` and
`𝓛_{inter} ⊊ 𝓛_{m-inter}`. -/
theorem not_isMIntercode_cyclicIntercodeWitness (m : ℕ) :
    ¬ IsMIntercode (m + 1) (cyclicIntercodeWitness a b (m + 1)) := by
  intro h
  obtain ⟨n, hn⟩ := h _ subset_rfl ((Set.encard_image_le _ _).trans (encard_Iio_nat _).le)
  exact not_isIntercode_cyclicIntercodeWitness m.succ_ne_zero n hn

end Witnesses

end Cslib.Language
