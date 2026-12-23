/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization

/-!
# Uniform synchronization and synchronizing pairs over a channel

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.3, pp. 536–537] show that a
`(γ, η)`-correcting code over a P-channel `γ` is uniformly `(γ, η)`-synchronous if and only if,
for some `n`, every pair `(x, y)` that is `γ`-admissible for a pair `(w₁)(w₂)` of products of `n`
codewords is `(γ, η)`-synchronizing. This file proves the case `η = *` over the channel model of
the module Channels.

## Main definitions

* `Channel.HasSynchronizingPairs γ K n`: statement (b) of Theorem 4.3 for the delay `n`.

## Main results

* `Channel.IsUniformlySynchronous.hasSynchronizingPairs`: (a) ⇒ (b) with the same delay, over any
  channel, when different messages over `K` have disjoint sets of outputs.
* `Channel.HasSynchronizingPairs.isUniformlySynchronous`: (b) with delay `n` ⇒ (a) with delay
  `n + n`, over any channel with properties `𝒫₁` and `𝒫₃`.
* `Channel.exists_isUniformlySynchronous_iff`: Theorem 4.3, `η = *`.
* `Channel.hasSynchronizingPairs_noiseless_iff`: for the noiseless channel, statement (b) is the
  noiseless one of `Cslib.Language.exists_isUniformlySynchronous_iff`.

The admissibility of Definition 3.2 evaluates all blocks of a factorization at the times of the
whole word, so blocks of different admissible factorizations of the same word can be chained;
this gives the middle block `x y` in the proof of (a) ⇒ (b), a step the printed proof
leaves implicit.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

namespace Channel

variable (γ : Channel α)

/-- Statement (b) of **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = *`, for the delay
`n`: every pair `(x, y)` such that `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` with
`w₁, w₂ ∈ S(Kⁿ)` is `(γ, *)`-synchronizing. -/
def HasSynchronizingPairs [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  ∀ L₁ L₂ : List (List α), L₁.length = n → L₂.length = n → (∀ w ∈ L₁, w ∈ K) →
    (∀ w ∈ L₂, w ∈ K) → ∀ x y : List α, γ.IsAdmissibleFor [x, y] [L₁.flatten, L₂.flatten] →
      γ.IsSynchronizingPair K x y

variable {γ}

private theorem append_mem_finMessages {K : Set (List α)} {a b : List α}
    (ha : WordSchema.fin a ∈ finMessages K) (hb : WordSchema.fin b ∈ finMessages K) :
    WordSchema.fin (a ++ b) ∈ finMessages K := by
  obtain ⟨A, hA, hA'⟩ := ha
  obtain ⟨B, hB, hB'⟩ := hb
  exact ⟨A ++ B, fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w), by
    rw [List.flatten_append, ← WordSchema.fin.inj hA', ← WordSchema.fin.inj hB']⟩

/-- If different messages over `K` have disjoint sets of outputs, two messages with a common
output coincide. -/
private theorem eq_of_mem_outputs {K : Set (List α)}
    (hK : ∀ u ∈ finMessages K, ∀ w ∈ finMessages K, u ≠ w →
      Disjoint (γ.outputs u) (γ.outputs w))
    {a b : List α} {o : WordSchema α} (ha : WordSchema.fin a ∈ finMessages K)
    (hb : WordSchema.fin b ∈ finMessages K) (hoa : o ∈ γ.outputs (.fin a))
    (hob : o ∈ γ.outputs (.fin b)) : a = b := by
  by_contra hne
  exact Set.disjoint_left.mp (hK _ ha _ hb fun h => hne (WordSchema.fin.inj h)) hoa hob

/-- The blocks of an admissible factorization with three factors. -/
private theorem IsAdmissibleFor.mem_outputs_three [Inhabited α] {a b c p q r : List α}
    (h : γ.IsAdmissibleFor [a, b, c] [p, q, r]) :
    WordSchema.fin a ∈ γ.outputs (.fin p) ∧ WordSchema.fin b ∈ γ.outputs (.fin q) ∧
      WordSchema.fin c ∈ γ.outputs (.fin r) ∧
      WordSchema.fin (a ++ b) ∈ γ.outputs (.fin (p ++ q)) ∧
      WordSchema.fin (b ++ c) ∈ γ.outputs (.fin (q ++ r)) ∧
      WordSchema.fin (a ++ b ++ c) ∈ γ.outputs (.fin (p ++ q ++ r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.mem_outputs_segment (s := 0) (p := 1) (by simp) (by simp)
  · simpa using h.mem_outputs_segment (s := 1) (p := 1) (by simp) (by simp)
  · simpa using h.mem_outputs_segment (s := 2) (p := 1) (by simp) (by simp)
  · simpa using h.mem_outputs_segment (s := 0) (p := 2) (by simp) (by simp)
  · simpa using h.mem_outputs_segment (s := 1) (p := 2) (by simp) (by simp)
  · simpa using h.1

/-- The blocks of an admissible factorization with three factors, at the times of the whole
word. -/
private theorem IsAdmissibleFor.three_at [Inhabited α] {a b c p q r : List α}
    (h : γ.IsAdmissibleFor [a, b, c] [p, q, r]) {m m' : ℤ}
    (hm : γ ((WordSchema.fin (a ++ b ++ c)).atTime m') ((WordSchema.fin (p ++ q ++ r)).atTime m)) :
    γ ((WordSchema.fin a).atTime m') ((WordSchema.fin p).atTime m) ∧
      γ ((WordSchema.fin b).atTime m') ((WordSchema.fin q).atTime m) ∧
      γ ((WordSchema.fin c).atTime m') ((WordSchema.fin r).atTime m) ∧
      γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) ∧
      γ ((WordSchema.fin (b ++ c)).atTime m') ((WordSchema.fin (q ++ r)).atTime m) := by
  have hb := h.2.2 m m' (by simpa using hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [WordSchema.segment, WordSchema.flatten] using
      hb 0 (some 1) (by simp [WordSchema.IsBlock])
  · simpa [WordSchema.segment, WordSchema.flatten] using
      hb 1 (some 1) (by simp [WordSchema.IsBlock])
  · simpa [WordSchema.segment, WordSchema.flatten] using
      hb 2 (some 1) (by simp [WordSchema.IsBlock])
  · simpa [WordSchema.segment, WordSchema.flatten] using
      hb 0 (some 2) (by simp [WordSchema.IsBlock])
  · simpa [WordSchema.segment, WordSchema.flatten] using
      hb 1 (some 2) (by simp [WordSchema.IsBlock])

/-- A factorization with two factors is admissible when, at all times at which the whole word is
received, each factor is received for the corresponding input factor. -/
private theorem isAdmissibleFor_two_of [Inhabited α] {a b p q : List α}
    (hout : WordSchema.fin (a ++ b) ∈ γ.outputs (.fin (p ++ q)))
    (h : ∀ m m' : ℤ, γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) →
      γ ((WordSchema.fin a).atTime m') ((WordSchema.fin p).atTime m) ∧
        γ ((WordSchema.fin b).atTime m') ((WordSchema.fin q).atTime m)) :
    γ.IsAdmissibleFor [a, b] [p, q] := by
  refine ⟨by simpa using hout, rfl, fun m m' hm s k hb => ?_⟩
  rcases k with _ | k
  · exact hb.elim
  obtain ⟨hk, hsk⟩ := hb
  simp only [List.length_cons, List.length_nil] at hsk
  have hm' : γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) := by
    simpa using hm
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ k = 1) ∨ (s = 1 ∧ k = 1) ∨
      (s = 0 ∧ k = 2) := by omega
  · simpa [WordSchema.segment, WordSchema.flatten] using (h m m' hm').1
  · simpa [WordSchema.segment, WordSchema.flatten] using (h m m' hm').2
  · simpa [WordSchema.segment, WordSchema.flatten] using hm'

/-- A factorization with three factors is admissible when, at all times at which the whole word
is received, each block is received for the corresponding input block. -/
private theorem isAdmissibleFor_three_of [Inhabited α] {a b c p q r : List α}
    (hout : WordSchema.fin (a ++ b ++ c) ∈ γ.outputs (.fin (p ++ q ++ r)))
    (h : ∀ m m' : ℤ,
      γ ((WordSchema.fin (a ++ b ++ c)).atTime m') ((WordSchema.fin (p ++ q ++ r)).atTime m) →
      γ ((WordSchema.fin a).atTime m') ((WordSchema.fin p).atTime m) ∧
        γ ((WordSchema.fin b).atTime m') ((WordSchema.fin q).atTime m) ∧
        γ ((WordSchema.fin c).atTime m') ((WordSchema.fin r).atTime m) ∧
        γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) ∧
        γ ((WordSchema.fin (b ++ c)).atTime m') ((WordSchema.fin (q ++ r)).atTime m)) :
    γ.IsAdmissibleFor [a, b, c] [p, q, r] := by
  refine ⟨by simpa using hout, rfl, fun m m' hm s k hb => ?_⟩
  rcases k with _ | k
  · exact hb.elim
  obtain ⟨hk, hsk⟩ := hb
  simp only [List.length_cons, List.length_nil] at hsk
  have hm' : γ ((WordSchema.fin (a ++ b ++ c)).atTime m')
      ((WordSchema.fin (p ++ q ++ r)).atTime m) := by simpa using hm
  obtain ⟨ha, hb, hc, hab, hbc⟩ := h m m' hm'
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (s = 0 ∧ k = 1) ∨ (s = 1 ∧ k = 1) ∨ (s = 2 ∧ k = 1) ∨ (s = 0 ∧ k = 2) ∨
        (s = 1 ∧ k = 2) ∨ (s = 0 ∧ k = 3) := by omega
  · simpa [WordSchema.segment, WordSchema.flatten] using ha
  · simpa [WordSchema.segment, WordSchema.flatten] using hb
  · simpa [WordSchema.segment, WordSchema.flatten] using hc
  · simpa [WordSchema.segment, WordSchema.flatten] using hab
  · simpa [WordSchema.segment, WordSchema.flatten] using hbc
  · simpa [WordSchema.segment, WordSchema.flatten] using hm'

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = *`, (a) ⇒ (b): if `K` is uniformly
`(γ, *)`-synchronous with delay `n`, then every pair `(x, y)` with `(x)(y)` `γ`-admissible for
`(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is `(γ, *)`-synchronizing. The source assumes a P-channel and a
`(γ, *)`-correcting code; the proof works over any channel and uses only that different messages
over `K` have disjoint sets of outputs, which `Channel.IsCorrecting` implies. -/
theorem IsUniformlySynchronous.hasSynchronizingPairs [Inhabited α] {K : Set (List α)} {n : ℕ}
    (hK : ∀ u ∈ finMessages K, ∀ w ∈ finMessages K, u ≠ w →
      Disjoint (γ.outputs u) (γ.outputs w))
    (h : γ.IsUniformlySynchronous K n) :
    γ.HasSynchronizingPairs K n := by
  intro L₁ L₂ h₁ h₂ hK₁ hK₂ x y hA
  have m₁ : WordSchema.fin L₁.flatten ∈ finMessages K := ⟨L₁, hK₁, rfl⟩
  have m₂ : WordSchema.fin L₂.flatten ∈ finMessages K := ⟨L₂, hK₂, rfl⟩
  have hx : WordSchema.fin x ∈ γ.outputs (.fin L₁.flatten) := by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
  have hy : WordSchema.fin y ∈ γ.outputs (.fin L₂.flatten) := by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp)
  have hxy : WordSchema.fin (x ++ y) ∈ γ.outputs (.fin (L₁.flatten ++ L₂.flatten)) := by
    simpa using hA.1
  refine ⟨⟨_, _, m₁, m₂, hA⟩, fun w₁ w₂ m₁' m₂' hA' u v huv => ?_⟩
  -- The messages `w₁`, `w₂` are the products `L₁.flatten`, `L₂.flatten`.
  obtain rfl : w₁ = L₁.flatten := eq_of_mem_outputs hK m₁' m₁
    (by simpa using hA'.mem_outputs_segment (s := 0) Nat.one_pos (by simp)) hx
  obtain rfl : w₂ = L₂.flatten := eq_of_mem_outputs hK m₂' m₂
    (by simpa using hA'.mem_outputs_segment (s := 1) Nat.one_pos (by simp)) hy
  have m₁₂ := append_mem_finMessages m₁ m₂
  -- Steps (1) and (2) of the source: synchronize at `x` and at `y`.
  obtain ⟨z₁, z₂, hz₁, hz₂, hz, hA₁⟩ := h L₁ h₁ hK₁ x u (y ++ v) hx
    (by simpa only [List.append_assoc] using huv)
  obtain ⟨s₁, s₂, hs₁, hs₂, -, hA₂⟩ := h L₂ h₂ hK₂ y (u ++ x) v hy
    (by simpa only [List.append_assoc] using huv)
  obtain ⟨-, -, -, hux, hxyv, hall⟩ := hA₁.mem_outputs_three
  obtain ⟨-, -, -, huxy, hyv, -⟩ := hA₂.mem_outputs_three
  -- Synchronizing at `x` inside `u x y` shows `s₁ = z₁ w₁`.
  obtain ⟨t₁, t₂, ht₁, ht₂, ht, hA₃⟩ := h L₁ h₁ hK₁ x u y hx ⟨_, hs₁, huxy⟩
  obtain ⟨-, -, -, hux', hxy', huxy'⟩ := hA₃.mem_outputs_three
  obtain rfl : t₁ = z₁ :=
    List.append_cancel_right (eq_of_mem_outputs hK ht₁ hz₁ hux' hux)
  obtain rfl : t₂ = L₂.flatten :=
    List.append_cancel_left (eq_of_mem_outputs hK ht₂ m₁₂ hxy' hxy)
  obtain rfl : s₁ = t₁ ++ L₁.flatten :=
    List.append_cancel_right (eq_of_mem_outputs hK hs₁ ht huxy huxy')
  -- Synchronizing at `y` inside `x y v` shows `z₂ = w₂ s₂`.
  obtain ⟨r₁, r₂, hr₁, hr₂, hr, hA₄⟩ := h L₂ h₂ hK₂ y x v hy
    ⟨_, hz₂, by simpa only [List.append_assoc] using hxyv⟩
  obtain ⟨-, -, -, hxy'', hyv', hxyv'⟩ := hA₄.mem_outputs_three
  obtain rfl : r₁ = L₁.flatten :=
    List.append_cancel_right (eq_of_mem_outputs hK hr₁ m₁₂ hxy'' hxy)
  obtain rfl : r₂ = s₂ := List.append_cancel_left (eq_of_mem_outputs hK hr₂ hs₂ hyv' hyv)
  obtain rfl : z₂ = L₂.flatten ++ r₂ := List.append_cancel_left
    ((eq_of_mem_outputs hK hz₂ hr (by simpa only [List.append_assoc] using hxyv) hxyv').trans
      (List.append_assoc _ _ _))
  refine ⟨t₁, r₂, hz₁, hs₂, by simpa only [List.append_assoc] using hz, ?_⟩
  -- At the times of the whole word, the middle block `x y` is a block of `(u)(x)(y)`, which in
  -- turn is a block of `(u x)(y)(v)`.
  refine isAdmissibleFor_three_of (by simpa only [List.append_assoc] using hall) fun m m' hm => ?_
  obtain ⟨hu, -, -, -, hxyv⟩ := hA₁.three_at (by simpa only [List.append_assoc] using hm)
  obtain ⟨-, -, hv, huxy, -⟩ := hA₂.three_at (by simpa only [List.append_assoc] using hm)
  obtain ⟨-, -, -, -, hxy⟩ := hA₃.three_at huxy
  exact ⟨hu, hxy, hv, by simpa only [List.append_assoc] using huxy,
    by simpa only [List.append_assoc] using hxyv⟩

/-- Every output of `γ` on `w₁ w₂` has a factorization `(x)(y)` that is `γ`-admissible for
`(w₁)(w₂)`: by property `𝒫₁` if `w₁` and `w₂` are nonempty, and by property `𝒫₃` otherwise. -/
private theorem exists_isAdmissibleFor_pair [Inhabited α] (h₁ : γ.HasAdmissibleFactorizations)
    (h₃ : γ.EmptyToEmpty) {w₁ w₂ w' : List α}
    (hw' : WordSchema.fin w' ∈ γ.outputs (.fin (w₁ ++ w₂))) :
    ∃ x y : List α, w' = x ++ y ∧ γ.IsAdmissibleFor [x, y] [w₁, w₂] := by
  by_cases e₁ : w₁ = []
  · subst e₁
    exact ⟨[], w', rfl, isAdmissibleFor_two_of (by simpa using hw')
      fun m m' hm => ⟨h₃ m m', by simpa using hm⟩⟩
  by_cases e₂ : w₂ = []
  · subst e₂
    exact ⟨w', [], by simp, isAdmissibleFor_two_of (by simpa using hw')
      fun m m' hm => ⟨by simpa using hm, h₃ m m'⟩⟩
  obtain ⟨φ', -, hflat, hadm⟩ := h₁ _ _ hw' {w₁, w₂}
    (by rintro (h | h); exacts [e₁ h.symm, e₂ h.symm]) (.fin [w₁, w₂])
    (by simp [WordSchema.Forall]) (by simp) (by simp [WordSchema.flatten])
  rcases φ' with ((_ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩) | f) <;>
    simp only [IsAdmissible, WordSchema.SameIndex, List.length_cons, List.length_nil] at hadm
  all_goals try omega
  · obtain rfl : w' = x ++ y := by simpa [WordSchema.flatten] using hflat.symm
    exact ⟨x, y, rfl, by simpa using hw', by simpa [IsAdmissible, WordSchema.SameIndex] using hadm⟩
  · exact hadm.1.elim

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = *`, (b) ⇒ (a): if every pair `(x, y)`
that is `γ`-admissible for a pair of products of `n` codewords is `(γ, *)`-synchronizing, then
`K` is uniformly `(γ, *)`-synchronous with delay `n + n`. The source assumes a P-channel and a
`(γ, *)`-correcting code; the proof uses only properties `𝒫₁` and `𝒫₃`. -/
theorem HasSynchronizingPairs.isUniformlySynchronous [Inhabited α]
    (h₁ : γ.HasAdmissibleFactorizations) (h₃ : γ.EmptyToEmpty) {K : Set (List α)} {n : ℕ}
    (h : γ.HasSynchronizingPairs K n) : γ.IsUniformlySynchronous K (n + n) := by
  intro L hL hLK w' u v hw' huv
  have hK₁ : ∀ w ∈ L.take n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_take hw)
  have hK₂ : ∀ w ∈ L.drop n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_drop hw)
  have hl₁ : (L.take n).length = n := by simp [hL]
  have hl₂ : (L.drop n).length = n := by simp [hL]
  rw [← List.take_append_drop n L, List.flatten_append] at hw' ⊢
  obtain ⟨x, y, rfl, hA⟩ := exists_isAdmissibleFor_pair h₁ h₃ hw'
  obtain ⟨z₁, z₂, hz₁, hz₂, hz, hA'⟩ := (h _ _ hl₁ hl₂ hK₁ hK₂ x y hA).2 _ _ ⟨_, hK₁, rfl⟩
    ⟨_, hK₂, rfl⟩ hA u v (by simpa only [List.append_assoc] using huv)
  have hz₁' := append_mem_finMessages hz₁ ⟨_, hK₂, rfl⟩
  have hz₂' := append_mem_finMessages ⟨_, hK₁, rfl⟩ hz₂
  simp only [List.append_assoc] at hz hz₁' hz₂' ⊢
  exact ⟨z₁, z₂, hz₁', hz₂', hz, hA'⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = *`: if different messages over `K` have
disjoint sets of outputs, as for every `(γ, *)`-correcting code (`Channel.IsCorrecting`), then
`K` is uniformly `(γ, *)`-synchronous if and only if, for some `n`, every pair `(x, y)` with
`(x)(y)` `γ`-admissible for `(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is `(γ, *)`-synchronizing. The source
assumes that `γ` is a P-channel; the proof uses only properties `𝒫₁` and `𝒫₃`. -/
theorem exists_isUniformlySynchronous_iff [Inhabited α] (h₁ : γ.HasAdmissibleFactorizations)
    (h₃ : γ.EmptyToEmpty) {K : Set (List α)}
    (hK : ∀ u ∈ finMessages K, ∀ w ∈ finMessages K, u ≠ w →
      Disjoint (γ.outputs u) (γ.outputs w)) :
    (∃ n, γ.IsUniformlySynchronous K n) ↔ ∃ n, γ.HasSynchronizingPairs K n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.hasSynchronizingPairs hK⟩,
    fun ⟨n, h⟩ => ⟨n + n, h.isUniformlySynchronous h₁ h₃⟩⟩

/-- For the noiseless channel, statement (b) of Theorem 4.3 is its noiseless form
(`Cslib.Language.exists_isUniformlySynchronous_iff`): every pair of products of `n` codewords is
synchronizing. -/
theorem hasSynchronizingPairs_noiseless_iff [Inhabited α] {K : Set (List α)} {n : ℕ} :
    (noiseless α).HasSynchronizingPairs K n ↔ ∀ L₁ L₂ : List (List α), L₁.length = n →
      L₂.length = n → (∀ w ∈ L₁, w ∈ K) → (∀ w ∈ L₂, w ∈ K) →
        Language.IsSynchronizingPair K L₁.flatten L₂.flatten := by
  constructor
  · intro h L₁ L₂ h₁ h₂ hK₁ hK₂
    exact isSynchronizingPair_noiseless_iff.mp
      (h L₁ L₂ h₁ h₂ hK₁ hK₂ _ _ (isAdmissibleFor_noiseless_iff.mpr rfl))
  · intro h L₁ L₂ h₁ h₂ hK₁ hK₂ x y hA
    obtain ⟨rfl, rfl⟩ : x = L₁.flatten ∧ y = L₂.flatten := by
      simpa using isAdmissibleFor_noiseless_iff.mp hA
    exact isSynchronizingPair_noiseless_iff.mpr (h L₁ L₂ h₁ h₂ hK₁ hK₂)

end Channel

end Cslib.Language
