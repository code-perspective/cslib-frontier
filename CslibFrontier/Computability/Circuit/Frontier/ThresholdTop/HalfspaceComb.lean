/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Rectangle
public import CslibFrontier.Computability.Circuit.Program
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Frontier.Demand
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.Quantile
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Two-party halfspace combinations, bias, median transfer, witnesses, and threshold tops

Order-rank compression for `IsHalfspaceComb`, median comparison transfer from `RectangleBias` to
`HalfspaceCombBias`, Hoeffding counting witnesses, and the `ThresholdTop` model.

## Main definitions

* `Cslib.Circuits.Frontier.IsHalfspaceComb`: Boolean combinations of `t` two-party real halfspaces.
* `Cslib.Circuits.Frontier.HalfspaceCombBias`: bounded signed discrepancy against every
  `t`-halfspace combination on rectangles with both sides of size at least `K`.
* `Cslib.Circuits.Frontier.ThresholdTop`, `Cslib.Circuits.Frontier.ThresholdTop.eval`: `t`
  arbitrary-real-weight threshold units over all wires of a program, with a Boolean combiner.

## Main results

* `Cslib.Circuits.Frontier.exists_orderRank_lt_iff`,
  `Cslib.Circuits.Frontier.card_isHalfspaceComb_le`: order-rank compression and counting bound.
* `Cslib.Circuits.Frontier.HalfspaceCombBias.rectangleBias`,
  `Cslib.Circuits.Frontier.signedCount_congr`: basic bias and signed-count reductions.
* `Cslib.Circuits.Frontier.RectangleBias.halfspaceCombBias`: median comparison transfer.
* `Cslib.Circuits.Frontier.exists_halfspaceCombBias`,
  `Cslib.Circuits.Frontier.exists_halfspaceCombBias_family`: counting witnesses of small bias.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Asymptotics Cslib.ForMathlib.Asymptotics Real
open scoped Finset

universe u v

/-! ### Two-party halfspace combinations and order-rank compression -/

/-- `f : α → β → Bool` is a Boolean combination of `t` two-party real halfspaces when there are
real potentials `φ r : α → ℝ` and `ψ r : β → ℝ` (`r : Fin t`) and a combiner
`G : (Fin t → Bool) → Bool` such that `f a b = G (fun r => decide (φ r a + ψ r b < 0))`. -/
@[expose]
def IsHalfspaceComb (t : ℕ) {α β : Type*} (f : α → β → Bool) : Prop :=
  ∃ (G : (Fin t → Bool) → Bool) (φ : Fin t → α → ℝ) (ψ : Fin t → β → ℝ),
    ∀ a b, f a b = G fun r => decide (φ r a + ψ r b < 0)

/-- `IsHalfspaceComb` is preserved under precomposition on both sides. -/
theorem IsHalfspaceComb.comp {t : ℕ} {α β α' β' : Type*} {f : α → β → Bool}
    (hf : IsHalfspaceComb t f) (ha : α' → α) (hb : β' → β) :
    IsHalfspaceComb t (fun a' b' => f (ha a') (hb b')) := by
  obtain ⟨G, φ, ψ, h⟩ := hf
  exact ⟨G, fun r a' => φ r (ha a'), fun r b' => ψ r (hb b'), fun a' b' => h (ha a') (hb b')⟩

/-- Negating the output preserves `IsHalfspaceComb`. -/
theorem IsHalfspaceComb.not {t : ℕ} {α β : Type*} {f : α → β → Bool}
    (hf : IsHalfspaceComb t f) : IsHalfspaceComb t (fun a b => !f a b) := by
  obtain ⟨G, φ, ψ, h⟩ := hf
  exact ⟨fun v => !G v, φ, ψ, fun a b => by dsimp only; rw [h]⟩

/-- Weak inequalities `decide (θ ≤ φ a + ψ b)` are `1`-halfspace combinations via negation. -/
theorem isHalfspaceComb_one_decide_le {α β : Type*} (φ : α → ℝ) (ψ : β → ℝ) (θ : ℝ) :
    IsHalfspaceComb 1 (fun a b => decide (θ ≤ φ a + ψ b)) :=
  ⟨fun v => !v 0, fun _ a => φ a - θ, fun _ b => ψ b, fun a b => by
    simp [← decide_not, sub_add_eq_add_sub, not_lt]⟩

private noncomputable def strictRank {α β : Type*} [Fintype α] [Fintype β]
    (g : α ⊕ β → ℝ) (z : α ⊕ β) : Fin (Fintype.card α + Fintype.card β) :=
  ⟨(Finset.univ.filter fun w => g w < g z).card, by
    simpa only [Finset.card_univ, Fintype.card_sum] using
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, Finset.mem_univ z, lt_irrefl (g z)⟩)⟩

private theorem strictRank_lt_iff {α β : Type*} [Fintype α] [Fintype β]
    (g : α ⊕ β → ℝ) (x y : α ⊕ β) :
    strictRank g x < strictRank g y ↔ g x < g y := by
  refine Fin.lt_def.trans ⟨fun h => lt_of_not_ge fun hyx => not_le.mpr h <| Finset.card_le_card
      fun w hw => Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans_le hyx⟩,
    fun hxy => Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans hxy⟩).mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩, by simp⟩⟩

/-- **Order-rank compression of a two-party halfspace.** Over finite types `α` and `β`, the strict
halfspace `φ a + ψ b < 0` agrees with strict comparison of integer ranks in `Fin (|α| + |β|)`. -/
theorem exists_orderRank_lt_iff {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → ℝ) (ψ : β → ℝ) :
    ∃ r : α ⊕ β → Fin (Fintype.card α + Fintype.card β),
      ∀ a b, φ a + ψ b < 0 ↔ r (.inl a) < r (.inr b) :=
  ⟨strictRank (Sum.elim φ (-ψ)), fun a b =>
    lt_neg_iff_add_neg.symm.trans (strictRank_lt_iff (Sum.elim φ (-ψ)) (.inl a) (.inr b)).symm⟩

/-- **Number of `t`-halfspace combinations on `α × β`.** Over finite types `α` and `β` with
`m = |α| + |β|`, at most `2 ^ (2 ^ t) * m ^ (t * m)` functions `α → β → Bool` belong to
`IsHalfspaceComb t`, independent of the real weights. -/
theorem card_isHalfspaceComb_le (t : ℕ) (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    [DecidablePred (IsHalfspaceComb t (α := α) (β := β))] :
    (Finset.univ.filter fun f : α → β → Bool => IsHalfspaceComb t f).card ≤
      2 ^ (2 ^ t) * (Fintype.card α + Fintype.card β) ^
        (t * (Fintype.card α + Fintype.card β)) := by
  classical
  set m := Fintype.card α + Fintype.card β
  let decode : ((Fin t → Bool) → Bool) × (Fin t → α ⊕ β → Fin m) → α → β → Bool :=
    fun p a b => p.1 fun r => decide (p.2 r (.inl a) < p.2 r (.inr b))
  refine (Finset.card_le_card (t := Finset.univ.image decode) fun f hf => ?_).trans
    (Finset.card_image_le.trans_eq ?_)
  · obtain ⟨G, φ, ψ, h⟩ := (Finset.mem_filter.mp hf).2
    choose rk hrk using fun r => exists_orderRank_lt_iff (φ r) (ψ r)
    exact Finset.mem_image.mpr ⟨(G, rk), Finset.mem_univ _, funext fun a => funext fun b => by
      simpa only [decode, h a b] using
        congrArg G (funext fun r => decide_eq_decide.mpr (hrk r a b).symm)⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sum, ← pow_mul, m]
    rw [mul_comm (Fintype.card α + Fintype.card β) t]

/-! ### Bias against `t`-halfspace combinations on large rectangles -/

/-- `S ⊆ (ι → U)` has *`t`-halfspace-combination bias* at most `b` above side threshold `K` when,
on every combinatorial rectangle `rectangle X A B` with `K ≤ |A|` and `K ≤ |B|`, every
`f : (X → U) → (↥Xᶜ → U) → Bool` satisfying `IsHalfspaceComb t f` agrees and disagrees with `S`
within `2 b |rectangle X A B|`. -/
@[expose]
def HalfspaceCombBias (t : ℕ) {ι U : Type*}
    (S : Set (ι → U)) (K : ℕ) (b : ℝ) : Prop :=
  ∀ (X : Set ι) (A : Set (X → U)) (B : Set (↥Xᶜ → U)),
    K ≤ A.ncard → K ≤ B.ncard →
    ∀ f : (X → U) → (↥Xᶜ → U) → Bool, IsHalfspaceComb t f →
      |signedCount {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}
        (rectangle X A B)| ≤ 2 * b * (rectangle X A B).ncard

/-- `HalfspaceCombBias` is monotone in the side threshold `K`. -/
theorem HalfspaceCombBias.mono {t : ℕ} {ι U : Type*}
    {S : Set (ι → U)} {K K' : ℕ} {b : ℝ}
    (h : HalfspaceCombBias t S K b) (hK : K ≤ K') : HalfspaceCombBias t S K' b :=
  fun X A B hA hB f hf => h X A B (hK.trans hA) (hK.trans hB) f hf

/-- Every set has `HalfspaceCombBias` at most `1/2`. -/
theorem halfspaceCombBias_one_half (t : ℕ) {ι U : Type*} [Finite ι] [Finite U]
    (S : Set (ι → U)) (K : ℕ) : HalfspaceCombBias t S K (1 / 2) := by
  intro X A B _ _ f _
  linarith [abs_signedCount_le {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}
    (rectangle X A B)]

/-- A set with `t`-halfspace-combination bias at most `b` in particular has ordinary
`RectangleBias` at most `b` (choosing the constant `true` combiner). -/
theorem HalfspaceCombBias.rectangleBias {t : ℕ} {ι U : Type*} [Finite ι] [Finite U]
    {S : Set (ι → U)} {K : ℕ} {b : ℝ} (hS : HalfspaceCombBias t S K b) :
    RectangleBias S K b := by
  intro X A B hA hB
  have h := hS X A B hA hB (fun _ _ => true)
    ⟨fun _ => true, fun _ _ => 0, fun _ _ => 0, fun _ _ => rfl⟩
  simp only [iff_true, ofPred_mem_eq, signedCount_eq_two_mul, abs_mul, abs_two] at h
  linarith

/-- A signed count on `R` depends only on the counted set's trace on `R`. -/
theorem signedCount_congr {ι U : Type*} {D D' R : Set (ι → U)}
    (h : ∀ x ∈ R, x ∈ D ↔ x ∈ D') : signedCount D R = signedCount D' R := by
  rw [signedCount, signedCount,
    show R ∩ D = R ∩ D' from Set.ext fun x => and_congr_right (h x),
    show R \ D = R \ D' from Set.ext fun x => and_congr_right fun hx => not_congr (h x hx)]

/-! ### From ordinary rectangle bias to combinations of real halfspaces -/

section Median

variable {ι U : Type*} [Finite ι] [Finite U] {b : ℝ} {K : ℕ} {S D : Set (ι → U)}

private theorem exists_score_median {α : Type*} [Finite α] (A : Set α) (φ : α → ℝ) :
    ∃ m : ℝ, A.ncard ≤ 2 * (A ∩ {a | φ a ≤ m}).ncard ∧
      A.ncard ≤ 2 * (A ∩ {a | m ≤ φ a}).ncard := by
  classical
  cases nonempty_fintype α
  rcases A.toFinset.eq_empty_or_nonempty with h | ha
  · exact ⟨0, by simp [ncard_eq_toFinset_card' A, h]⟩
  · obtain ⟨a, -, hl, hr⟩ := A.toFinset.exists_median ha φ
    have hcard (P : α → Prop) [DecidablePred P] :
        (A ∩ {a | P a}).ncard = (A.toFinset.filter P).card := by
      simpa only [ncard_eq_toFinset_card'] using congrArg Finset.card (Finset.ext fun x => by simp)
    exact ⟨φ a, by rwa [hcard, ncard_eq_toFinset_card'], by rwa [hcard, ncard_eq_toFinset_card']⟩

private theorem signedCount_rectangle_split_left (D : Set (ι → U)) (X : Set ι)
    (A P : Set (X → U)) (B : Set (↥Xᶜ → U)) :
    signedCount D (rectangle X A B) =
      signedCount D (rectangle X (A ∩ P) B) + signedCount D (rectangle X (A \ P) B) := by
  rw [signedCount_eq_add_sdiff D (R := rectangle X (A ∩ P) B) (D := rectangle X A B)
    fun _ hx => ⟨hx.1.1, hx.2⟩]
  exact congrArg (signedCount D _ + signedCount D ·) (Set.ext fun _ => by grind [mem_rectangle])

private theorem signedCount_rectangle_split_right (D : Set (ι → U)) (X : Set ι)
    (A : Set (X → U)) (B Q : Set (↥Xᶜ → U)) :
    signedCount D (rectangle X A B) =
      signedCount D (rectangle X A (B ∩ Q)) + signedCount D (rectangle X A (B \ Q)) := by
  rw [signedCount_eq_add_sdiff D (R := rectangle X A (B ∩ Q)) (D := rectangle X A B)
    fun _ hx => ⟨hx.1, hx.2.1⟩]
  exact congrArg (signedCount D _ + signedCount D ·) (Set.ext fun _ => by grind [mem_rectangle])

private theorem abs_signedCount_of_constant (hS : RectangleBias S K b) (hb : 0 ≤ b)
    (X : Set ι) (A : Set (X → U)) (B : Set (↥Xᶜ → U)) (P : Prop)
    (h : ∀ x ∈ rectangle X A B, x ∈ D ↔ (x ∈ S ↔ P)) :
    |signedCount D (rectangle X A B)| ≤
      2 * b * A.ncard * B.ncard + K * ((A.ncard : ℝ) + B.ncard) := by
  set R := rectangle X A B
  rw [show |signedCount D R| = |signedCount S R| from by
    by_cases hp : P
    · rw [signedCount_congr (D' := S) fun x hx => (h x hx).trans (by simp [hp])]
    · rw [signedCount_congr (D' := Sᶜ) fun x hx => (h x hx).trans (by simp [hp]),
        signedCount, signedCount, Set.sdiff_eq, Set.sdiff_eq, compl_compl, abs_sub_comm]]
  by_cases hbig : K ≤ A.ncard ∧ K ≤ B.ncard
  · cast_nlinarith [show |signedCount S R| ≤ 2 * b * ((A.ncard : ℝ) * B.ncard) by
      simpa only [R, ncard_rectangle, Nat.cast_mul] using
        hS.abs_signedCount_rectangle_le (X := X) hbig.1 hbig.2]
  · have hle : |signedCount S R| ≤ (A.ncard : ℝ) * B.ncard := by
      simpa only [R, ncard_rectangle, Nat.cast_mul] using abs_signedCount_le S R
    rcases not_and_or.mp hbig with h' | h' <;>
      cast_nlinarith [Nat.lt_of_not_ge h', show (0 : ℝ) ≤ 2 * b * A.ncard * B.ncard by positivity]

private theorem comparison_step {a c : ℝ} (ha : 0 ≤ a) (hgain : exp (-a) + 1 ≤ 2 * exp (-c))
    (t d : ℕ) {x y z : ℝ} (hxy : y ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    exp (a * t - c * d) * x * z + exp (a * ((t : ℝ) + 1) - c * d) * y * z ≤
      exp (a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1)) * (x + y) * z := by
  set w := a * ((t : ℝ) + 1) - c * d
  have hsub : exp (-a) * x + y ≤ exp (-c) * (x + y) := by
    nlinarith only [hgain, exp_le_one_iff.mpr (neg_nonpos.mpr ha), hxy, hy]
  have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ exp w * z)
  rw [show a * t - c * d = w + -a by unfold w; ring,
    show a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1) = w + -c by unfold w; ring, exp_add, exp_add]
  linarith only [hmul]

private theorem abs_signedCount_median (hS : RectangleBias S K b) (hb : 0 ≤ b)
    {a c : ℝ} (ha : 0 ≤ a) (hgain : exp (-a) + 1 ≤ 2 * exp (-c))
    (X : Set ι) (d t : ℕ) (A : Set (X → U)) (B : Set (↥Xᶜ → U))
    (G : (Fin t → Bool) → Bool) (φ : Fin t → (X → U) → ℝ) (ψ : Fin t → (↥Xᶜ → U) → ℝ)
    (h : ∀ x ∈ rectangle X A B, x ∈ D ↔ (x ∈ S ↔
      G (fun i => decide (φ i (X.domRestrict x) + ψ i (Xᶜ.domRestrict x) < 0)) = true)) :
    |signedCount D (rectangle X A B)| ≤
      (2 * b + exp (a * t - c * d)) * A.ncard * B.ncard +
        2 ^ d * K * ((A.ncard : ℝ) + B.ncard) := by
  classical
  induction d generalizing t A B with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_mul]
    have hle : |signedCount D (rectangle X A B)| ≤ (A.ncard : ℝ) * B.ncard := by
      simpa only [ncard_rectangle, Nat.cast_mul] using abs_signedCount_le D (rectangle X A B)
    cast_nlinarith [one_le_exp (by positivity : 0 ≤ a * t),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) A.ncard) (Nat.cast_nonneg (α := ℝ) B.ncard)]
  | succ d ih =>
    cases t with
    | zero =>
      have hc := abs_signedCount_of_constant (D := D) hS hb X A B (G default = true) fun x hx =>
        (h x hx).trans (iff_of_eq (congrArg (fun v => x ∈ S ↔ G v = true)
          (Subsingleton.elim _ (default : Fin 0 → Bool))))
      simp only [Nat.cast_zero, mul_zero, zero_sub]
      cast_nlinarith [exp_pos (-(c * ((d + 1 : ℕ) : ℝ))),
        one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := d + 1),
        show (0 : ℝ) ≤ A.ncard * B.ncard by positivity,
        show (0 : ℝ) ≤ K * ((A.ncard : ℝ) + B.ncard) by positivity]
    | succ t =>
      obtain ⟨m, hm₁, hm₂⟩ := exists_score_median A (φ 0)
      have hstrip {C} (hC : C ⊆ B) (P) (z : Bool) (hsize : A.ncard ≤ 2 * (A ∩ P).ncard)
          (hfix : ∀ a ∈ P, ∀ c ∈ C, decide (φ 0 a + ψ 0 c < 0) = z) :
          |signedCount D (rectangle X A C)| ≤
            (2 * b + exp (a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1))) * A.ncard * C.ncard +
              2 ^ d * K * ((A.ncard : ℝ) + 2 * C.ncard) := by
        rw [signedCount_rectangle_split_left D X A P C]
        have hcount : ((A ∩ P).ncard : ℝ) + (A \ P).ncard = A.ncard := by
          exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard A P
        refine (abs_add_le _ _).trans ((add_le_add
          (ih t (A ∩ P) C (fun v => G (Fin.cons (α := fun _ => Bool) z v))
            (fun i => φ i.succ) (fun i => ψ i.succ) fun x hx =>
              (h x ⟨hx.1.1, hC hx.2⟩).trans <| iff_of_eq <|
                congrArg (fun v => x ∈ S ↔ G v = true) <| funext fun i =>
                  Fin.cases (by simpa only [Fin.cons_zero] using hfix _ hx.1.2 _ hx.2)
                    (fun _ => rfl) i)
          (ih (t + 1) (A \ P) C G φ ψ fun x hx => h x ⟨hx.1.1, hC hx.2⟩)).trans ?_)
        rw [← hcount, Nat.cast_add, Nat.cast_one]
        linarith only [comparison_step ha hgain t d (x := (A ∩ P).ncard) (y := (A \ P).ncard)
          (by cast_linarith only [hsize, hcount]) (Nat.cast_nonneg _) (Nat.cast_nonneg C.ncard)]
      let Q : Set (↥Xᶜ → U) := {c | m + ψ 0 c < 0}
      rw [signedCount_rectangle_split_right D X A B Q]
      refine (abs_add_le _ _).trans ((add_le_add
        (hstrip (C := B ∩ Q) inter_subset_left {a | φ 0 a ≤ m} true hm₁ fun _ ha _ hc =>
          decide_eq_true (lt_of_le_of_lt (add_le_add ha le_rfl) hc.2))
        (hstrip (C := B \ Q) sdiff_subset {a | m ≤ φ 0 a} false hm₂ fun _ ha _ hc =>
          decide_eq_false (not_lt.mpr
            ((le_of_not_gt hc.2).trans (add_le_add ha le_rfl))))).trans ?_)
      have hc : ((B ∩ Q).ncard : ℝ) + (B \ Q).ncard = B.ncard := by
        exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard B Q
      rw [← hc, pow_succ]
      push_cast
      exact le_of_eq (by ring)

/-- **Median comparison transfer.** Ordinary rectangle bias at side `K` controls agreement
with arbitrary Boolean combinations of `t` real halfspaces at side `K'`. For `d ≥ 2 t` rounds,
the excess consists of a Gaussian tail for unfinished comparisons and a short-side term.
The bound is uniform in the scores, allowing arbitrary ties. -/
theorem RectangleBias.halfspaceCombBias (hS : RectangleBias S K b) (hb : 0 ≤ b)
    {K' t d : ℕ} (hK' : 0 < K') (hd : 0 < d) (ht : 2 * t ≤ d) :
    HalfspaceCombBias t S K'
      (b + exp (-(((d : ℝ) - 2 * t) ^ 2 / (2 * d))) / 2 + 2 ^ d * K / K') := by
  let s := ((d : ℝ) - 2 * t) / d
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) (by positivity)
  have hgain : exp (-(2 * s)) + 1 ≤ 2 * exp (-(s - s ^ 2 / 2)) := by
    have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq s) (exp_pos (-s)).le
    rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add, ← exp_add,
      neg_add_cancel, exp_zero, show -s + -s = -(2 * s) by ring,
      show -s + s ^ 2 / 2 = -(s - s ^ 2 / 2) by ring] at h
    linarith only [h]
  have hexp : 2 * s * t - (s - s ^ 2 / 2) * d = -(((d : ℝ) - 2 * t) ^ 2 / (2 * d)) := by
    have : (d : ℝ) ≠ 0 := by positivity
    unfold s
    field_simp
    ring
  intro X A B hA hB f hf
  obtain ⟨G, φ, ψ, he⟩ := hf
  have hmain := abs_signedCount_median
    (D := {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}) hS hb
    (by positivity) hgain X d t A B G φ ψ (fun x _ => by simp only [mem_ofPred_eq, he])
  have hsmall {u v : ℕ} (hv : K' ≤ v) :
      (2 : ℝ) ^ d * K * u ≤ 2 ^ d * K / K' * (u * (v : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_assoc]
    gcongr
  rw [hexp] at hmain
  rw [ncard_rectangle, Nat.cast_mul]
  linarith only [hmain, hsmall (u := A.ncard) hB, hsmall (u := B.ncard) hA]

end Median

/-! ### Counting witnesses for small halfspace-combination bias -/

section Witness

private abbrev HalfspaceWitness (t : ℕ) (ι : Type*) (k₁ k₂ : ℕ) :=
  (X : Set ι) × (Fin k₁ → X → Bool) × (Fin k₂ → ↥Xᶜ → Bool) ×
    {f : Fin k₁ → Fin k₂ → Bool // IsHalfspaceComb t f}

private def HalfspaceWitness.rect {t : ℕ} {ι : Type*} {k₁ k₂ : ℕ} :
    HalfspaceWitness t ι k₁ k₂ → Set (ι → Bool)
  | ⟨X, a, c, _⟩ => rectangle X (range a) (range c)

private noncomputable def HalfspaceWitness.pat {t : ℕ} {ι : Type*} {k₁ k₂ : ℕ} :
    HalfspaceWitness t ι k₁ k₂ → (ι → Bool) → Bool
  | ⟨X, a, c, tbl⟩, z => by
      classical
      exact if hi : X.domRestrict z ∈ range a then
        if hj : Xᶜ.domRestrict z ∈ range c then tbl.val hi.choose hj.choose else false
      else false

private theorem card_filter_lt_abs_signedCount_agree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set (ι → Bool)) (p : (ι → Bool) → Bool) {b : ℝ} (hb : 0 ≤ b) :
    (#(Finset.univ.filter fun f : (ι → Bool) → Bool =>
      2 * b * R.ncard < |signedCount {x | f x = p x} R|) : ℝ) ≤
        2 * 2 ^ Fintype.card (ι → Bool) * exp (-(2 * b ^ 2 * R.ncard)) := by
  classical
  set RF := R.toFinset
  have hR : R.ncard = RF.card := ncard_eq_toFinset_card' R
  let bij : Equiv.Perm ((ι → Bool) → Bool) :=
    Function.Involutive.toPerm (fun f x => f x == p x) fun f => funext fun x => by
      dsimp only
      cases f x <;> cases p x <;> rfl
  have hcard_eq : (Finset.univ.filter fun f : (ι → Bool) → Bool =>
      2 * b * R.ncard < |signedCount {x | f x = p x} R|).card =
      (Finset.univ.filter fun g : (ι → Bool) → Bool =>
        b * RF.card < |((RF.filter fun x => g x = true).card : ℝ) - RF.card / 2|).card :=
    Finset.card_equiv bij fun f => by
      have h1 : (R ∩ {x | f x = p x}).ncard = (RF.filter fun x => bij f x = true).card := by
        simpa only [ncard_eq_toFinset_card'] using congrArg Finset.card <| Finset.ext fun x => by
          simp [RF, bij, Function.Involutive.toPerm]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedCount_eq_two_mul,
        abs_mul, abs_two, hR, h1]
      constructor <;> intro h <;> linarith
  rw [hcard_eq]
  rcases RF.eq_empty_or_nonempty with hRF | hRF
  · simp only [hRF, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, sub_zero,
      Finset.filter_empty, abs_zero, lt_self_iff_false, Finset.filter_false]
    positivity
  · refine (Nat.cast_le.mpr <| Finset.card_le_card fun g hg => by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          (Finset.mem_filter.mp hg).2.le).trans <|
      (BitString.card_filter_le_abs_card_filter_sub_half_le RF hRF (by positivity)).trans_eq ?_
    have h0 : (RF.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRF.card_pos.ne'
    rw [hR, show 2 * (b * RF.card) ^ 2 / RF.card = 2 * b ^ 2 * RF.card by field_simp]

open Classical in
private theorem sum_bad_halfspaceWitness_le {ι : Type*} [Fintype ι] (t K k₁ k₂ : ℕ) {b : ℝ}
    (hb : 0 < b) (hKb : (2 * (t + 1) * (Fintype.card ι + 1) : ℝ) ≤ b ^ 2 * K)
    (hk₁ : K ≤ k₁) (hk₂ : K ≤ k₂) (hk₁N : k₁ ≤ Fintype.card (ι → Bool))
    (hk₂N : k₂ ≤ Fintype.card (ι → Bool)) :
    ∑ w : HalfspaceWitness t ι k₁ k₂,
      (#(Finset.univ.filter fun f : (ι → Bool) → Bool => w.rect.ncard = k₁ * k₂ ∧
        2 * b * w.rect.ncard < |signedCount {z | f z = w.pat z} w.rect|) : ℝ) ≤
      2 ^ (2 ^ t + Fintype.card ι + 1) * 2 ^ Fintype.card (ι → Bool) * exp (-(2 * K)) := by
  set n := Fintype.card ι
  set N := Fintype.card (ι → Bool)
  have hsum : k₁ + k₂ ≤ 2 ^ (n + 1) := by
    rw [pow_succ', show 2 ^ n = N by simp [N, n]]
    omega
  have hWcard : (Fintype.card (HalfspaceWitness t ι k₁ k₂) : ℝ) ≤
      2 ^ (2 ^ t + n) * 2 ^ ((t + 1) * (n + 1) * (k₁ + k₂)) := by
    norm_cast
    have htables : Fintype.card {f : Fin k₁ → Fin k₂ → Bool // IsHalfspaceComb t f} ≤
        2 ^ (2 ^ t) * (2 ^ (n + 1)) ^ (t * (k₁ + k₂)) :=
      (show Fintype.card {f : Fin k₁ → Fin k₂ → Bool // IsHalfspaceComb t f} ≤
          2 ^ (2 ^ t) * (k₁ + k₂) ^ (t * (k₁ + k₂)) by
        simpa only [Fintype.card_subtype, Fintype.card_fin] using
          card_isHalfspaceComb_le t (Fin k₁) (Fin k₂)).trans (by gcongr)
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((2 ^ (n + 1)) ^ k₁ *
        ((2 ^ (n + 1)) ^ k₂ * (2 ^ (2 ^ t) * (2 ^ (n + 1)) ^ (t * (k₁ + k₂))))) fun X _ => ?_
      ).trans_eq ?_
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hX := set_fintype_card_le_univ X
      have hXc := set_fintype_card_le_univ Xᶜ
      gcongr <;> omega
    · simp only [Finset.card_univ, Fintype.card_set, nsmul_eq_mul, Nat.cast_id,
        ← pow_mul, ← pow_add, n]
      ring
  have hexp : (2 : ℝ) ^ ((t + 1) * (n + 1) * (k₁ + k₂)) *
      exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ))) ≤ exp (-(2 * K)) := by
    refine (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (by positivity)).trans ?_
    rw [← exp_add, exp_le_exp]
    have hnat : K * (k₁ + k₂ + 2 * K) ≤ 4 * (k₁ * k₂) := by nlinarith
    cast_nlinarith [mul_le_mul_of_nonneg_right hKb (by positivity : (0 : ℝ) ≤ k₁ + k₂ + 2 * K),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnat :
        (K : ℝ) * (k₁ + k₂ + 2 * K) ≤ 4 * (k₁ * k₂)) (sq_nonneg b),
      show (1 : ℝ) ≤ ((t : ℝ) + 1) * (n + 1) by nlinarith]
  refine ((show _ ≤ (Fintype.card (HalfspaceWitness t ι k₁ k₂) : ℝ) *
      (2 * 2 ^ N * exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ)))) by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun w _ => ?_
    by_cases hw : w.rect.ncard = k₁ * k₂
    · rw [← hw]
      simpa only [hw, true_and] using card_filter_lt_abs_signedCount_agree_le w.rect w.pat hb.le
    · simp only [hw, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity).trans (mul_le_mul_of_nonneg_right hWcard (by positivity))).trans <|
    (le_of_eq <| by rw [pow_succ]; ring).trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- **Sets of small `t`-halfspace-combination bias exist.** Let `n = |ι|`, `b > 0`,
`(2 (t + 1) (n + 1) : ℝ) ≤ b ^ 2 * K`, and `(2 ^ t + 3 * n + 2 : ℝ) ≤ 2 * K`. Then some set
`S ⊆ (ι → Bool)` satisfies `HalfspaceCombBias t S K b`. -/
theorem exists_halfspaceCombBias {ι : Type*} [Fintype ι] (t K : ℕ) {b : ℝ} (hb : 0 < b)
    (hKb : (2 * (t + 1) * (Fintype.card ι + 1) : ℝ) ≤ b ^ 2 * K)
    (hKt : ((2 ^ t + 3 * Fintype.card ι + 2 : ℕ) : ℝ) ≤ 2 * K) :
    ∃ S : Set (ι → Bool), HalfspaceCombBias t S K b := by
  classical
  set n := Fintype.card ι
  set N := Fintype.card (ι → Bool)
  have hKpos : 0 < K := (Nat.cast_pos (α := ℝ)).mp <| by
    cast_linarith [hKt, show (0 : ℝ) < ((2 ^ t + 3 * n + 2 : ℕ) : ℝ) by positivity]
  let E (k₁ k₂ : ℕ) (w : HalfspaceWitness t ι k₁ k₂) : Finset ((ι → Bool) → Bool) :=
    Finset.univ.filter fun f => w.rect.ncard = k₁ * k₂ ∧
      2 * b * w.rect.ncard < |signedCount {z | f z = w.pat z} w.rect|
  set bad : Finset ((ι → Bool) → Bool) :=
    Finset.univ.filter fun f => ¬HalfspaceCombBias t {z | f z = true} K b
  have hbad : bad ⊆ (Finset.Icc K N).biUnion fun k₁ => (Finset.Icc K N).biUnion fun k₂ =>
      Finset.univ.biUnion (E k₁ k₂) := by
    intro f hf
    simp only [bad, HalfspaceCombBias, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, not_le] at hf
    obtain ⟨X, A, B, hA, hB, f₀, hf₀, hbias⟩ := hf
    obtain ⟨k₁, a, ha, rfl⟩ := (toFinite A).fin_param
    obtain ⟨k₂, c, hc, rfl⟩ := (toFinite B).fin_param
    simp only [ncard_range_of_injective ha, ncard_range_of_injective hc,
      Nat.card_eq_fintype_card, Fintype.card_fin] at hA hB
    have hrect : (rectangle X (range a) (range c)).ncard = k₁ * k₂ := by
      simp [ncard_rectangle, ncard_range_of_injective ha, ncard_range_of_injective hc]
    have hRN : k₁ * k₂ ≤ N := hrect ▸ (ncard_le_card _).trans_eq Nat.card_eq_fintype_card
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and, E, Finset.mem_filter]
    refine ⟨k₁, ⟨hA, (Nat.le_mul_of_pos_right _ (by omega)).trans hRN⟩,
      k₂, ⟨hB, (Nat.le_mul_of_pos_left _ (by omega)).trans hRN⟩,
      ⟨X, a, c, ⟨_, hf₀.comp a c⟩⟩, hrect, hbias.trans_eq <| congrArg abs <|
        signedCount_congr fun z ⟨hzA, hzB⟩ => by
          simp only [Set.mem_ofPred_eq, HalfspaceWitness.pat, hzA, hzB, ↓reduceDIte,
            hzA.choose_spec, hzB.choose_spec, Bool.coe_iff_coe]⟩
  have hcount : (#bad : ℝ) < 2 ^ N := by
    have hIcc : (#(Finset.Icc K N) : ℝ) ≤ N := by exact_mod_cast (by rw [Nat.card_Icc]; omega)
    calc (#bad : ℝ)
        ≤ ∑ k₁ ∈ Finset.Icc K N, ∑ k₂ ∈ Finset.Icc K N,
            2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K)) :=
          (Nat.cast_le.mpr <| (Finset.card_le_card hbad).trans <| Finset.card_biUnion_le.trans <|
            Finset.sum_le_sum fun k₁ _ => Finset.card_biUnion_le.trans <|
              Finset.sum_le_sum fun k₂ _ => Finset.card_biUnion_le).trans <| by
            push_cast
            exact Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ =>
              sum_bad_halfspaceWitness_le t K k₁ k₂ hb hKb (Finset.mem_Icc.mp hk₁).1
                (Finset.mem_Icc.mp hk₂).1 (Finset.mem_Icc.mp hk₁).2 (Finset.mem_Icc.mp hk₂).2
      _ ≤ (2 : ℝ) ^ (2 ^ t + 3 * n + 1) * exp (-(2 * K)) * 2 ^ N := by
          refine (show _ ≤ N * N * (2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K))) by
            simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            gcongr).trans_eq ?_
          rw [show N = 2 ^ n by simp [N, n]]
          push_cast
          ring
      _ < 2 ^ N := mul_lt_of_lt_one_left (by positivity) <|
          (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (exp_pos _).le).trans_lt <| by
            rw [← exp_add, exp_lt_one_iff]
            cast_linarith only [hKt]
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card <|
    show #bad < (Finset.univ : Finset ((ι → Bool) → Bool)).card by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      exact_mod_cast hcount
  exact ⟨{z | f z = true}, by simpa [bad] using hf⟩

/-- **Families meeting `HalfspaceCombBias` with bias tending to zero.** For any fixed `t : ℕ`,
there is a family `S_n ⊆ Bool^n` (selected nonconstructively via `Classical.choose` from the
counting witness `exists_halfspaceCombBias`) with
`HalfspaceCombBias t (S n) (2 (t + 1) (n + 1)^3 + 2^t) (1 / (n + 1))`, `log K_n = o(n)`, and
`b_n → 0`. -/
theorem exists_halfspaceCombBias_family (t : ℕ) :
    ∃ S : ∀ n, Set (Fin n → Bool),
      (∀ᶠ n in atTop,
        HalfspaceCombBias t (S n) (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t) (1 / ((n : ℝ) + 1))) ∧
      (fun n : ℕ => Real.log (((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ))) =o[atTop]
        (fun n => (n : ℝ)) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
  choose S hS using fun n : ℕ =>
    exists_halfspaceCombBias (ι := Fin n) t (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t)
      (b := 1 / ((n : ℝ) + 1)) (by positivity)
      (by
        rw [Fintype.card_fin]
        have heq : (2 * (t + 1) * (n + 1) : ℝ) =
            (1 / ((n : ℝ) + 1)) ^ 2 * (2 * (t + 1) * (n + 1) ^ 3) := by field_simp
        cast_linarith [heq, show (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ t by positivity])
      (by
        rw [Fintype.card_fin]
        have : 2 * (n + 1) ^ 3 ≤ 2 * (t + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        have : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        exact_mod_cast (by omega : 2 ^ t + 3 * n + 2 ≤ 2 * (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t)))
  refine ⟨S, Eventually.of_forall hS, ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  set C : ℝ := ((2 * (t + 1) + 2 ^ t : ℕ) : ℝ)
  refine IsLittleO.of_eventually_le ((isLittleO_const_id_atTop (Real.log C)).natCast_atTop.add
      ((isLittleO_log_affine (α := (1 : ℝ)) (β := 1) zero_le_one le_rfl).const_mul_left 3))
    (Eventually.of_forall fun n => Real.log_nonneg (by
      exact_mod_cast Nat.add_pos_right (2 * (t + 1) * (n + 1) ^ 3) (Nat.pow_pos two_pos)))
    (Eventually.of_forall fun n =>
      (Real.log_le_log (by positivity) (show ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) ≤
          C * ((n : ℝ) + 1) ^ 3 by
        have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp only [C]
        cast_nlinarith only [hp, show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity])).trans_eq <| by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat, one_mul])

end Witness

/-! ### Unbounded-real-weight threshold tops over bounded-fan-in programs -/

/-- A *threshold top* of `t` unbounded-real-weight linear threshold units reading all `n + g`
wires of a program `p : Program σ n g`, combined by `combine : (Fin t → Bool) → Bool`. -/
structure ThresholdTop (U : Type u) (n g t : ℕ) where
  /-- Real contribution `weight r w u` when wire `w` carries value `u : U`. -/
  weight : Fin t → Wire n g → U → ℝ
  /-- Additive real bias of threshold unit `r`. -/
  bias : Fin t → ℝ
  /-- Outer Boolean combiner of the `t` threshold units. -/
  combine : (Fin t → Bool) → Bool

namespace ThresholdTop

/-- Evaluate `T` on the wire trace of `p` under interpretation `I` and input `x`. -/
@[expose]
noncomputable def eval {σ : Signature.{v}} {U : Type u} {n g t : ℕ}
    (T : ThresholdTop U n g t) (p : Program σ n g) (I : Interpretation σ U)
    (x : Fin n → U) : Bool :=
  T.combine fun r => decide (T.bias r + ∑ w : Wire n g, T.weight r w (p.trace I x w) < 0)

end ThresholdTop

end Cslib.Circuits.Frontier
