/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
public import CslibFrontier.Computability.Languages.Code.Synchronization

/-!
# Synchronization and decoding over a channel

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, pp. 535–539] define uniform
synchronization, synchronizing pairs and right decodability of codes for a P-channel `γ`. This
file formalizes these notions for finite messages (`η = *`) over the channel model of the module
Channels, for arbitrary channels.

## Main definitions

* `Channel.IsAdmissibleFor γ xs ws`: the factorization `(x₁)⋯(x_k)` of an output is
  `γ`-admissible for the factorization `(w₁)⋯(w_k)` of an input (Definition 3.2, with the
  standing assumption that the output is an output of `γ` on the input).
* `Channel.IsUniformlySynchronous γ K n`: Definition 4.2, `η = *`, with delay `n`.
* `Channel.IsSynchronizingPair γ K x y`: Definition 4.3, `η = *`.
* `Channel.IsRightDecodable γ K d`: Definition 4.4, `η = *`, with delay `d`.
* `Channel.IgnoresTime γ`: the relation of `γ` does not depend on the times of instances.

As in the noiseless versions (`Language.IsUniformlySynchronous`, `HasDecipheringDelay`), the
delays are bounds, and the standing assumption of Definitions 4.2 and 4.4 that `K` is
`(γ, *)`-correcting is a separate hypothesis (`Channel.IsCorrecting`).

## Main results

* `Channel.isUniformlySynchronous_noiseless_iff`, `Channel.isSynchronizingPair_noiseless_iff`,
  `Channel.isRightDecodable_noiseless_iff`: for the noiseless channel, Definitions 4.2–4.4
  agree with the usual notions (pp. 536 and 539).
* `Channel.IsUniformlySynchronous.isRightDecodable`: Theorem 4.4 for `η = *`: over any
  channel, a `(γ, *)`-correcting code that is uniformly `(γ, *)`-synchronous with delay `n` is
  right `(γ, *)`-decodable with delay `n`.
* `Channel.IsRightDecodable.isAdmissibleFor`: Remark 4.1, for channels that ignore the times
  of instances (`Channel.IgnoresTime`), such as `δ(m, l)` and the noiseless channel.
* `Channel.not_isUniformlySynchronous_deletion_example42`: Example 4.2: `{0001, 01011}` is not
  uniformly `(δ(1, 5), *)`-synchronous for any delay, while it is uniformly
  `(γ, *)`-synchronous with delay `1` for the noiseless channel `γ`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability

variable {α : Type*}

namespace Channel

variable (γ : Channel α)

/-! ### Admissible factorizations of finite messages -/

/-- [JurgensenKonstantinidis1997, Definition 3.2] for finite factorizations: the output
`x₁⋯x_k` with the factorization `(x₁)⋯(x_k)` is an output of `γ` on the input `w₁⋯w_k`, and
this factorization is `γ`-admissible for `(w₁)⋯(w_k)`. Factors may be empty, as Definitions
4.2–4.4 need (there `u`, `v`, `z₁`, `z₂` may be `λ`); Definition 3.2 takes nonempty input
factors. -/
def IsAdmissibleFor [Inhabited α] (xs ws : List (List α)) : Prop :=
  .fin xs.flatten ∈ γ.outputs (.fin ws.flatten) ∧
    γ.IsAdmissible (.fin ws.flatten) (.fin ws) (.fin xs.flatten) (.fin xs)

/-- The channel ignores the times of its input and output instances, as `δ(m, l)` and the
noiseless channel do. -/
def IgnoresTime : Prop :=
  ∀ (y y' : WordSchema α) (n n' m m' : ℤ), γ (y'.atTime n') (y.atTime n) →
    γ (y'.atTime m') (y.atTime m)

variable {γ}

theorem IsAdmissibleFor.length_eq [Inhabited α] {xs ws : List (List α)}
    (h : γ.IsAdmissibleFor xs ws) : xs.length = ws.length :=
  h.2.1.symm

/-- In an admissible factorization, every block of consecutive output factors is an output of
`γ` on the corresponding block of input factors. -/
theorem IsAdmissibleFor.mem_outputs_segment [Inhabited α] {xs ws : List (List α)}
    (h : γ.IsAdmissibleFor xs ws) {s p : ℕ} (hp : 0 < p) (hsp : s + p ≤ ws.length) :
    WordSchema.fin ((xs.drop s).take p).flatten ∈
      γ.outputs (.fin ((ws.drop s).take p).flatten) := by
  obtain ⟨⟨n, n', hn⟩, -, hb⟩ := h
  exact ⟨n, n', hb n n' hn s (some p) ⟨hp, hsp⟩⟩

/-- For a channel that ignores times, admissibility only asks that every block of output
factors be an output on the corresponding block of input factors. -/
theorem IgnoresTime.isAdmissibleFor_iff [Inhabited α] (hγ : γ.IgnoresTime)
    {xs ws : List (List α)} :
    γ.IsAdmissibleFor xs ws ↔ WordSchema.fin xs.flatten ∈ γ.outputs (.fin ws.flatten) ∧
      xs.length = ws.length ∧ ∀ s p : ℕ, 0 < p → s + p ≤ ws.length →
        WordSchema.fin ((xs.drop s).take p).flatten ∈
          γ.outputs (.fin ((ws.drop s).take p).flatten) := by
  refine ⟨fun h => ⟨h.1, h.length_eq, fun s p hp hsp => h.mem_outputs_segment hp hsp⟩, ?_⟩
  rintro ⟨hout, hlen, hseg⟩
  refine ⟨hout, hlen.symm, fun n n' _ s p hb => ?_⟩
  cases p with
  | none => exact hb.elim
  | some p =>
    obtain ⟨m, m', hm⟩ := hseg s p hb.1 hb.2
    exact hγ _ _ m m' n n' hm

theorem ignoresTime_noiseless : (noiseless α).IgnoresTime := by
  intro y y' n n' m m' h
  simpa [noiseless] using h

theorem ignoresTime_deletion (m l : ℕ) : (deletion m l : Channel α).IgnoresTime := by
  intro y y' n n' k k' h
  simpa [deletion] using h

/-- For the noiseless channel, a factorization of an output is admissible exactly when it is the
input factorization. -/
theorem isAdmissibleFor_noiseless_iff [Inhabited α] {xs ws : List (List α)} :
    (noiseless α).IsAdmissibleFor xs ws ↔ xs = ws := by
  constructor
  · intro h
    refine List.ext_getElem h.length_eq fun i hx hw => ?_
    have := h.mem_outputs_segment (s := i) Nat.one_pos (by omega)
    rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hw] at this
    simpa only [List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, outputs_noiseless, Set.mem_singleton_iff, WordSchema.fin.injEq] using this
  · rintro rfl
    exact ⟨⟨0, 0, rfl⟩, rfl, fun _ _ _ _ _ _ => by simp [noiseless]⟩

private theorem fin_mem_finMessages_iff {K : Language α} {z : List α} :
    WordSchema.fin z ∈ finMessages K ↔ z ∈ K∗ := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨L, WordSchema.fin.inj h, hL⟩
  · rintro ⟨L, rfl, hL⟩
    exact ⟨L, hL, rfl⟩

private theorem flatten_mem_finMessages {K : Set (List α)} {L : List (List α)}
    (hL : ∀ w ∈ L, w ∈ K) : WordSchema.fin L.flatten ∈ finMessages K :=
  ⟨L, hL, rfl⟩

private theorem exists_mem_finMessages_outputs_noiseless {K : Set (List α)} {z : List α} :
    (∃ m ∈ finMessages K, WordSchema.fin z ∈ (noiseless α).outputs m) ↔
      WordSchema.fin z ∈ finMessages K := by
  simp

/-! ### Definitions 4.2–4.4 -/

variable (γ)

/-- **[JurgensenKonstantinidis1997, Definition 4.2]**, `η = *`: `K` is *uniformly
`(γ, *)`-synchronous with delay `n`*: for every product `w` of `n` codewords, every output `w'`
of `γ` on `w`, and all words `u`, `v` such that `u w' v` is an output of `γ` on a message over
`K`, there are words `z₁`, `z₂` with `z₁ w`, `w z₂` and `z₁ w z₂` messages over `K` and
`(u)(w')(v)` `γ`-admissible for `(z₁)(w)(z₂)`. The source assumes that `γ` is a P-channel and
`K` is `(γ, *)`-correcting; neither is part of this definition. -/
def IsUniformlySynchronous [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  ∀ L : List (List α), L.length = n → (∀ w ∈ L, w ∈ K) → ∀ w' u v : List α,
    .fin w' ∈ γ.outputs (.fin L.flatten) →
      (∃ m ∈ finMessages K, .fin (u ++ w' ++ v) ∈ γ.outputs m) →
        ∃ z₁ z₂ : List α, .fin (z₁ ++ L.flatten) ∈ finMessages K ∧
          .fin (L.flatten ++ z₂) ∈ finMessages K ∧
            .fin (z₁ ++ L.flatten ++ z₂) ∈ finMessages K ∧
              γ.IsAdmissibleFor [u, w', v] [z₁, L.flatten, z₂]

/-- **[JurgensenKonstantinidis1997, Definition 4.3]**, `η = *`: the pair `(x, y)` is
*`(γ, *)`-synchronizing* for `K` if (1) `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` for some
messages `w₁`, `w₂` over `K`, and (2) for all such `w₁`, `w₂` and all words `u`, `v` such that
`u x y v` is an output of `γ` on a message over `K`, there are words `z₁`, `z₂` with `z₁ w₁`,
`w₂ z₂` and `z₁ w₁ w₂ z₂` messages over `K` and `(u)(x y)(v)` `γ`-admissible for
`(z₁)(w₁ w₂)(z₂)`. -/
def IsSynchronizingPair [Inhabited α] (K : Set (List α)) (x y : List α) : Prop :=
  (∃ w₁ w₂ : List α, .fin w₁ ∈ finMessages K ∧ .fin w₂ ∈ finMessages K ∧
      γ.IsAdmissibleFor [x, y] [w₁, w₂]) ∧
    ∀ w₁ w₂ : List α, .fin w₁ ∈ finMessages K → .fin w₂ ∈ finMessages K →
      γ.IsAdmissibleFor [x, y] [w₁, w₂] → ∀ u v : List α,
        (∃ m ∈ finMessages K, .fin (u ++ x ++ y ++ v) ∈ γ.outputs m) →
          ∃ z₁ z₂ : List α, .fin (z₁ ++ w₁) ∈ finMessages K ∧
            .fin (w₂ ++ z₂) ∈ finMessages K ∧
              .fin (z₁ ++ w₁ ++ w₂ ++ z₂) ∈ finMessages K ∧
                γ.IsAdmissibleFor [u, x ++ y, v] [z₁, w₁ ++ w₂, z₂]

/-- **[JurgensenKonstantinidis1997, Definition 4.4]**, `η = *`: `K` is *right
`(γ, *)`-decodable with delay `d`*: for every message `w` over `K`, all words `w'`, `x`, `y`,
all codewords `u`, `u'` and every product `v` of `d` codewords, if `x w'` is an output of `γ`
on `u' w`, `x y` is a prefix of `x w'` (that is, `y` is a prefix of `w'`), and `(x)(y)` is
`γ`-admissible for `(u)(v)`, then `u = u'` and `w'` is an output of `γ` on `w`. The source
assumes that `γ` is a P-channel and `K` is `(γ, *)`-correcting; neither is part of this
definition. -/
def IsRightDecodable [Inhabited α] (K : Set (List α)) (d : ℕ) : Prop :=
  ∀ w : List α, .fin w ∈ finMessages K → ∀ w' x y : List α, ∀ u ∈ K, ∀ u' ∈ K,
    ∀ v : List (List α), v.length = d → (∀ z ∈ v, z ∈ K) →
      .fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)) → y <+: w' →
        γ.IsAdmissibleFor [x, y] [u, v.flatten] → u = u' ∧ .fin w' ∈ γ.outputs (.fin w)

variable {γ}

/-! ### The noiseless channel -/

/-- For the noiseless channel, Definition 4.2 is the usual uniform synchronization
[JurgensenKonstantinidis1997, p. 536]: then `z₁ = u`, `z₂ = v` and `w = w'`. -/
theorem isUniformlySynchronous_noiseless_iff [Inhabited α] {K : Set (List α)} {n : ℕ} :
    (noiseless α).IsUniformlySynchronous K n ↔ Language.IsUniformlySynchronous K n := by
  constructor
  · intro h L hL hK u v huv
    obtain ⟨z₁, z₂, h₁, h₂, -, hA⟩ := h L hL hK L.flatten u v (by simp)
      (exists_mem_finMessages_outputs_noiseless.mpr (fin_mem_finMessages_iff.mpr huv))
    obtain ⟨rfl, -, rfl⟩ : u = z₁ ∧ L.flatten = L.flatten ∧ v = z₂ := by
      simpa using isAdmissibleFor_noiseless_iff.mp hA
    exact ⟨fin_mem_finMessages_iff.mp h₁, fin_mem_finMessages_iff.mp h₂⟩
  · intro h L hL hK w' u v hw' huv
    obtain rfl : w' = L.flatten := by simpa using hw'
    have huv := fin_mem_finMessages_iff.mp (exists_mem_finMessages_outputs_noiseless.mp huv)
    obtain ⟨h₁, h₂⟩ := h L hL hK u v huv
    exact ⟨u, v, fin_mem_finMessages_iff.mpr h₁, fin_mem_finMessages_iff.mpr h₂,
      fin_mem_finMessages_iff.mpr huv, isAdmissibleFor_noiseless_iff.mpr rfl⟩

/-- For the noiseless channel, Definition 4.3 is the usual notion of a synchronizing pair
[JurgensenKonstantinidis1997, p. 536]. -/
theorem isSynchronizingPair_noiseless_iff [Inhabited α] {K : Set (List α)} {x y : List α} :
    (noiseless α).IsSynchronizingPair K x y ↔ Language.IsSynchronizingPair K x y := by
  constructor
  · rintro ⟨⟨w₁, w₂, h₁, h₂, hA⟩, h⟩
    obtain ⟨rfl, rfl⟩ : x = w₁ ∧ y = w₂ := by simpa using isAdmissibleFor_noiseless_iff.mp hA
    refine ⟨fin_mem_finMessages_iff.mp h₁, fin_mem_finMessages_iff.mp h₂, fun u v huv => ?_⟩
    obtain ⟨z₁, z₂, hz₁, hz₂, -, hA'⟩ := h x y h₁ h₂ hA u v
      (exists_mem_finMessages_outputs_noiseless.mpr (fin_mem_finMessages_iff.mpr huv))
    obtain ⟨rfl, -, rfl⟩ : u = z₁ ∧ x ++ y = x ++ y ∧ v = z₂ := by
      simpa using isAdmissibleFor_noiseless_iff.mp hA'
    exact ⟨fin_mem_finMessages_iff.mp hz₁, fin_mem_finMessages_iff.mp hz₂⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨⟨x, y, fin_mem_finMessages_iff.mpr hx, fin_mem_finMessages_iff.mpr hy,
      isAdmissibleFor_noiseless_iff.mpr rfl⟩, fun w₁ w₂ _ _ hA u v huv => ?_⟩
    obtain ⟨rfl, rfl⟩ : x = w₁ ∧ y = w₂ := by simpa using isAdmissibleFor_noiseless_iff.mp hA
    have huv := fin_mem_finMessages_iff.mp (exists_mem_finMessages_outputs_noiseless.mp huv)
    exact ⟨u, v, fin_mem_finMessages_iff.mpr (h u v huv).1,
      fin_mem_finMessages_iff.mpr (h u v huv).2, fin_mem_finMessages_iff.mpr huv,
      isAdmissibleFor_noiseless_iff.mpr rfl⟩

/-- For the noiseless channel, Definition 4.4 is the usual finite deciphering delay
[JurgensenKonstantinidis1997, p. 539]. -/
theorem isRightDecodable_noiseless_iff [Inhabited α] {K : Set (List α)} {d : ℕ} :
    (noiseless α).IsRightDecodable K d ↔ HasDecipheringDelay K d := by
  constructor
  · intro h u hu u' hu' v W hv hvK hWK hpre
    have hu_pre : u <+: u' ++ W.flatten := (List.prefix_append u _).trans hpre
    have hsplit := List.prefix_iff_eq_append.mp hu_pre
    refine (h W.flatten (flatten_mem_finMessages hWK) ((u' ++ W.flatten).drop u.length) u
      v.flatten u hu u' hu' v hv hvK (by simp [hsplit]) ?_
      (isAdmissibleFor_noiseless_iff.mpr rfl)).1
    rw [← List.prefix_append_right_inj u, hsplit]
    exact hpre
  · rintro h w ⟨W, hWK, hw⟩ w' x y u hu u' hu' v hv hvK hxw hy hA
    obtain ⟨rfl, rfl⟩ : x = u ∧ y = v.flatten := by
      simpa using isAdmissibleFor_noiseless_iff.mp hA
    have hxw : x ++ w' = u' ++ w := by simpa using hxw
    obtain rfl : x = u' := h x hu u' hu' v W hv hvK hWK (by
      rw [← WordSchema.fin.inj hw, ← hxw]
      exact (List.prefix_append_right_inj x).mpr hy)
    exact ⟨rfl, by simpa using List.append_cancel_left hxw⟩

/-! ### Theorem 4.4 and Remark 4.1 -/

/-- **[JurgensenKonstantinidis1997, Theorem 4.4]**, `η = *`: a `(γ, *)`-correcting code that is
uniformly `(γ, *)`-synchronous with delay `n` is right `(γ, *)`-decodable with delay `n`. The
source assumes a P-channel; the proof only uses that `K` is `(γ, *)`-correcting. -/
theorem IsUniformlySynchronous.isRightDecodable [Inhabited α] {K : Set (List α)} {n : ℕ}
    (hK : γ.IsCorrecting K) (h : γ.IsUniformlySynchronous K n) : γ.IsRightDecodable K n := by
  rintro w ⟨W, hWK, hW⟩ w' x y u hu u' hu' v hv hvK hxw ⟨t, rfl⟩ hA
  obtain rfl := WordSchema.fin.inj hW
  have hmsg : ∀ L : List (List α), (∀ z ∈ L, z ∈ K) → ∀ z ∈ K, WordSchema.fin (z ++ L.flatten) ∈
      finMessages K := fun L hL z hz => by
    rw [← List.flatten_cons]
    exact flatten_mem_finMessages fun c hc => (List.mem_cons.mp hc).elim (· ▸ hz) (hL c)
  -- Two messages with a common output coincide.
  have hcorr : ∀ a b : List α, WordSchema.fin a ∈ finMessages K →
      WordSchema.fin b ∈ finMessages K → ∀ o : WordSchema α, o ∈ γ.outputs (.fin a) →
        o ∈ γ.outputs (.fin b) → a = b := fun a b ha hb o hoa hob => by
    by_contra hne
    exact Set.disjoint_left.mp (hK.2 _ ha _ hb fun h => hne (WordSchema.fin.inj h)) hoa hob
  have hy : WordSchema.fin y ∈ γ.outputs (.fin v.flatten) := by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp)
  obtain ⟨z₁, z₂, h₁, h₂, h₃, hA₂⟩ := h v hv hvK y x t hy
    ⟨_, hmsg W hWK u' hu', by simpa using hxw⟩
  have hwhole := hcorr _ _ (hmsg W hWK u' hu') h₃ _ (by simpa using hxw)
    (by simpa using hA₂.1)
  have hz₁ : u = z₁ := List.append_cancel_right (hcorr _ _ (hmsg v hvK u hu) h₁ _
    (by simpa using hA.1)
    (by simpa using hA₂.mem_outputs_segment (s := 0) (p := 2) (by simp) (by simp)))
  subst hz₁
  obtain ⟨V, hV, hVK⟩ := h₂
  have := hK.1 (u' :: W) (u :: V) (fun c hc => (List.mem_cons.mp hc).elim (· ▸ hu') (hWK c))
    (fun c hc => (List.mem_cons.mp hc).elim (· ▸ hu) (hV c)) (by
      rw [List.flatten_cons, List.flatten_cons, ← WordSchema.fin.inj hVK, hwhole,
        List.append_assoc])
  obtain ⟨rfl, rfl⟩ := List.cons.inj this
  refine ⟨rfl, ?_⟩
  rw [← WordSchema.fin.inj hVK]
  simpa using hA₂.mem_outputs_segment (s := 1) (p := 2) (by simp) (by simp)

/-- **[JurgensenKonstantinidis1997, Remark 4.1]**, `η = *`, for channels that ignore times:
under the hypotheses of Definition 4.4, if `K` is right `(γ, *)`-decodable with delay `d`, then
`(x)(w')` is `γ`-admissible for `(u)(w)`. The source gives no proof; for channels whose relation
depends on the times of the instances, the admissibility of Definition 3.2 refers to all times
at which `x w'` is received for `u w`, which the hypotheses do not control. -/
theorem IsRightDecodable.isAdmissibleFor [Inhabited α] (hγ : γ.IgnoresTime) {K : Set (List α)}
    {d : ℕ} (h : γ.IsRightDecodable K d) {w w' x y u u' : List α} {v : List (List α)}
    (hw : WordSchema.fin w ∈ finMessages K) (hu : u ∈ K) (hu' : u' ∈ K) (hv : v.length = d)
    (hvK : ∀ z ∈ v, z ∈ K) (hxw : WordSchema.fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)))
    (hy : y <+: w') (hA : γ.IsAdmissibleFor [x, y] [u, v.flatten]) :
    γ.IsAdmissibleFor [x, w'] [u, w] := by
  obtain ⟨rfl, hw'⟩ := h w hw w' x y u hu u' hu' v hv hvK hxw hy hA
  have hx : WordSchema.fin x ∈ γ.outputs (.fin u) := by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
  refine (hγ.isAdmissibleFor_iff).mpr ⟨by simpa using hxw, rfl, fun s p hp hsp => ?_⟩
  simp only [List.length_cons, List.length_nil] at hsp
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨
      (s = 0 ∧ p = 2) := by omega
  · simpa using hx
  · simpa using hw'
  · simpa using hxw

/-! ### Example 4.2 -/

/-- The code `{0001, 01011}` of Example 4.2. -/
private abbrev example42 : Set (List Bool) :=
  {[false, false, false, true], [false, true, false, true, true]}

/-- **[JurgensenKonstantinidis1997, Example 4.2]**, noiseless channel: `{0001, 01011}` is
uniformly `(γ, *)`-synchronous with delay `1` for the noiseless channel `γ`. -/
theorem isUniformlySynchronous_noiseless_example42 :
    (noiseless Bool).IsUniformlySynchronous
      {[false, false, false, true], [false, true, false, true, true]} 1 :=
  isUniformlySynchronous_noiseless_iff.mpr isUniformlySynchronous_example42

/-- Deleting the first letter of each `01011` in `(01011)ⁿ` gives `(1011)ⁿ`. -/
private theorem eraseFrom_example42_first (n j : ℕ) :
    eraseFrom {i | i % 5 = 0} (5 * j)
        (List.replicate n [false, true, false, true, true]).flatten =
      (List.replicate n [true, false, true, true]).flatten := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [eraseFrom_append,
      show 5 * j + [false, true, false, true, true].length = 5 * (j + 1) by simp; omega, ih]
    congr 1
    simp only [eraseFrom, Set.mem_ofPred_eq, Nat.mul_mod_right, ite_true,
      show (5 * j + 1) % 5 ≠ 0 by omega, show (5 * j + 1 + 1) % 5 ≠ 0 by omega,
      show (5 * j + 1 + 1 + 1) % 5 ≠ 0 by omega, show (5 * j + 1 + 1 + 1 + 1) % 5 ≠ 0 by omega,
      ite_false]

/-- Deleting the third letter of each `01011` in `(01011)ⁿ`, from position `5 (j + 1)` on,
gives `(0111)ⁿ`. -/
private theorem eraseFrom_example42_second (n j : ℕ) :
    eraseFrom {i | i = 1 ∨ (5 ≤ i ∧ i % 5 = 2)} (5 * (j + 1))
        (List.replicate n [false, true, false, true, true]).flatten =
      (List.replicate n [false, true, true, true]).flatten := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [eraseFrom_append,
      show 5 * (j + 1) + [false, true, false, true, true].length = 5 * (j + 1 + 1) by
        simp; omega, ih]
    congr 1
    simp only [eraseFrom, Set.mem_ofPred_eq,
      show ¬(5 * (j + 1) = 1 ∨ 5 ≤ 5 * (j + 1) ∧ 5 * (j + 1) % 5 = 2) by omega,
      show ¬(5 * (j + 1) + 1 = 1 ∨ 5 ≤ 5 * (j + 1) + 1 ∧ (5 * (j + 1) + 1) % 5 = 2) by omega,
      show (5 * (j + 1) + 1 + 1 = 1 ∨ 5 ≤ 5 * (j + 1) + 1 + 1 ∧
        (5 * (j + 1) + 1 + 1) % 5 = 2) by omega,
      show ¬(5 * (j + 1) + 1 + 1 + 1 = 1 ∨ 5 ≤ 5 * (j + 1) + 1 + 1 + 1 ∧
        (5 * (j + 1) + 1 + 1 + 1) % 5 = 2) by omega,
      show ¬(5 * (j + 1) + 1 + 1 + 1 + 1 = 1 ∨ 5 ≤ 5 * (j + 1) + 1 + 1 + 1 + 1 ∧
        (5 * (j + 1) + 1 + 1 + 1 + 1) % 5 = 2) by omega, ite_true, ite_false]

private theorem replicate_flatten_append_true (n : ℕ) :
    (List.replicate n [true, false, true, true]).flatten ++ [true] =
      true :: (List.replicate n [false, true, true, true]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Every message over `{0001, 01011}` has length `4a + 5b` and `a + 3b` ones. -/
private theorem example42_counts {L : List (List Bool)} (hL : ∀ c ∈ L, c ∈ example42) :
    ∃ a b : ℕ, L.flatten.length = 4 * a + 5 * b ∧ L.flatten.count true = a + 3 * b := by
  induction L with
  | nil => exact ⟨0, 0, by simp⟩
  | cons c L ih =>
    obtain ⟨a, b, h₁, h₂⟩ := ih fun c' hc' => hL c' (List.mem_cons_of_mem c hc')
    rcases hL c List.mem_cons_self with rfl | rfl
    · exact ⟨a + 1, b, by simp [h₁]; omega, by simp [h₂]; omega⟩
    · exact ⟨a, b + 1, by simp [h₁]; omega, by simp [h₂]; omega⟩

/-- `(1011)ⁿ 1` is not an output of `δ(1, 5)` on any message over `{0001, 01011}`: it has
`3n + 1` ones, so a message with `a` words `0001` and `b` words `01011` has `a + 3b ≥ 3n + 1`,
while at most every fifth letter can be deleted, so `4 (4a + 5b) ≤ 5 (4n + 1) + 4`. -/
private theorem not_mem_outputs_deletion_example42 (n : ℕ) {M : List Bool}
    (hM : WordSchema.fin M ∈ finMessages example42) :
    WordSchema.fin ((List.replicate n [true, false, true, true]).flatten ++ [true]) ∉
      (deletion 1 5).outputs (.fin M) := by
  obtain ⟨L, hL, hML⟩ := hM
  obtain rfl := WordSchema.fin.inj hML
  intro hout
  obtain ⟨D, hD, hDel⟩ := mem_outputs_deletion.mp hout
  change _ = eraseFrom D 0 L.flatten at hDel
  obtain ⟨a, b, hlen, hcount⟩ := example42_counts hL
  generalize L.flatten = M at hDel hlen hcount
  have hones := (eraseFrom_sublist D 0 M).count_le true
  have hdel := length_eraseFrom_add_ncard D 0 M
  have hwin := hD.ncard_inter_Ico_le 0 ((M.length + 4) / 5)
  have hmono : (D ∩ Set.Ico 0 (0 + M.length)).ncard ≤
      (D ∩ Set.Ico 0 (0 + 5 * ((M.length + 4) / 5))).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Ico_subset_Ico_right (by omega)))
      ((Set.finite_Ico _ _).subset Set.inter_subset_right)
  rw [← hDel] at hones hdel
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    List.length_cons, List.length_nil, List.count_append, List.count_flatten,
    List.count_cons, List.count_nil, BEq.rfl, ↓reduceIte, zero_add, Nat.reduceAdd, beq_true,
    Bool.false_eq_true, add_zero, Nat.nsmul_eq_mul, Order.add_one_le_iff] at hones hdel
  simp only [zero_add] at hmono hwin
  rcases le_or_gt b n with hb | hb <;> omega

/-- **[JurgensenKonstantinidis1997, Example 4.2]**: for the channel `δ(1, 5)`, which deletes at
most one symbol in every five consecutive symbols, the code `{0001, 01011}` is not uniformly
`(δ(1, 5), *)`-synchronous with any delay `n`. With `x = (1011)ⁿ`, an output on `(01011)ⁿ`,
`u = 001` and `v = 1`, the word `u x v = (0011)(0111)ⁿ` is an output on `(01011)ⁿ⁺¹`, but
`x v` is not an output on any message. -/
theorem not_isUniformlySynchronous_deletion_example42 (n : ℕ) :
    ¬(deletion 1 5 : Channel Bool).IsUniformlySynchronous
      {[false, false, false, true], [false, true, false, true, true]} n := by
  intro h
  have hK : ∀ c ∈ List.replicate n [false, true, false, true, true], c ∈ example42 := by
    intro c hc
    rw [List.eq_of_mem_replicate hc]
    simp
  have hx : WordSchema.fin (List.replicate n [true, false, true, true]).flatten ∈
      (deletion 1 5).outputs (.fin (List.replicate n [false, true, false, true, true]).flatten) :=
    mem_outputs_deletion.mpr ⟨{i | i % 5 = 0}, isWindowed_one_iff.mpr fun i hi j hj hij => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega,
      by change _ = eraseFrom _ 0 _; simpa using (eraseFrom_example42_first n 0).symm⟩
  have huxv : WordSchema.fin ([false, false, true] ++
      (List.replicate n [true, false, true, true]).flatten ++ [true]) ∈
      (deletion 1 5).outputs
        (.fin (List.replicate (n + 1) [false, true, false, true, true]).flatten) := by
    refine mem_outputs_deletion.mpr ⟨{i | i = 1 ∨ (5 ≤ i ∧ i % 5 = 2)},
      isWindowed_one_iff.mpr fun i hi j hj hij => by simp only [Set.mem_ofPred_eq] at hi hj; omega,
      ?_⟩
    change _ = eraseFrom _ 0 _
    rw [List.replicate_succ, List.flatten_cons, eraseFrom_append,
      show 0 + [false, true, false, true, true].length = 5 * (0 + 1) by rfl,
      eraseFrom_example42_second, List.append_assoc, replicate_flatten_append_true]
    simp [eraseFrom]
  obtain ⟨z₁, z₂, -, h₂, -, hA⟩ := h _ (by simp) hK _ [false, false, true] [true] hx
    ⟨_, flatten_mem_finMessages fun c hc => by
      rw [List.eq_of_mem_replicate hc]; simp, huxv⟩
  have := hA.mem_outputs_segment (s := 1) (p := 2) (by simp) (by simp)
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil] at this
  exact not_mem_outputs_deletion_example42 n h₂ this

end Channel

end Cslib.Language
