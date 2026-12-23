/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal.Internal.WholeTermCode
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal.Internal.LeafPartition

/-!
# Multi-stage `AC⁰` collapse via multi-switching and top-gate leaf stitching

Internal multi-stage induction for Håstad's optimal-exponent `AC⁰` parity correlation bound
(J. Håstad, 2014) and Tal's Fourier tail bound [Tal2017]: iterates `d - 1` multi-switching stages
over AND/OR layers (`Circuit.depthWith andOrCost`, negations free) followed by one single-gate
top switching stage [Hastad1986], exporting `card_filter_not_shallow_ac0_le`.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, 2014.
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M d k r : ℕ}

private structure GoodDepthTreeWitness {n g : ℕ} (D m : ℕ) (p : Program signature n g) (j : ℕ)
    (ρ : PartialAssignment (Fin n)) where
  tree : DecisionTree (Fin n) (PartialAssignment (Fin n))
  depth_le : tree.depth ≤ D
  fill_eq : ∀ x, (tree.eval (ρ.fill x)).fill x = ρ.fill x
  shallow_gate : ∀ x (i : Fin g), (p.lines i).op ≠ .not → p.depthsWith andOrCost i ≤ j →
    Shallow m (tree.eval (ρ.fill x)) (fun z => p.eval interpretation z i)

private abbrev GoodDepthTree {n g : ℕ} (D m : ℕ) (p : Program signature n g) (j : ℕ)
    (ρ : PartialAssignment (Fin n)) : Prop :=
  Nonempty (GoodDepthTreeWitness D m p j ρ)

private def stageDepth (r b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => (r / b) * (2 * b)
  | j + 2 => stageDepth r b (j + 1) + ((stageDepth r b (j + 1) + r) / b) * (4 * b - 2)

private theorem mul_le_of_mul_le_mul_of_mul_le {A B C E R : ℕ} (hA : 0 < A)
    (h1 : A * B ≤ C * E) (h2 : R * C ≤ A) : R * B ≤ E := by
  refine Nat.le_of_mul_le_mul_left ?_ hA
  calc A * (R * B) = R * (A * B) := by ring
    _ ≤ R * (C * E) := Nat.mul_le_mul_left R h1
    _ = R * C * E := by ring
    _ ≤ A * E := Nat.mul_le_mul_right E h2

private theorem not_depthsWith_le_zero {n g : ℕ} {p : Program signature n g} {i : Fin g}
    (hop : (p.lines i).op ≠ .not) (h : p.depthsWith andOrCost i ≤ 0) : False := by
  have := p.cost_le_depthsWith andOrCost i
  rw [andOrCost_eq_one_of_ne_not hop] at this
  omega

private theorem stageDepth_le {b : ℕ} (r j : ℕ) :
    stageDepth r b j ≤ (5 ^ j - 1) * r := by
  induction j with
  | zero => simp [stageDepth]
  | succ j ih =>
    cases j with
    | zero =>
      simp only [stageDepth]
      have hdiv := Nat.div_mul_le_self r b
      have : r / b * (2 * b) = 2 * (r / b * b) := by ring
      omega
    | succ j =>
      simp only [stageDepth]
      set D := stageDepth r b (j + 1)
      have h4 : (D + r) / b * (4 * b - 2) ≤ 4 * (D + r) :=
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)).trans
          (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (D + r) b))
      have h5 : 1 ≤ 5 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      have hstep : 5 * (5 ^ (j + 1) - 1) + 4 = 5 ^ (j + 2) - 1 := by
        conv_rhs => rw [pow_succ']
        omega
      calc D + (D + r) / b * (4 * b - 2) ≤ 5 * D + 4 * r := by omega
        _ ≤ 5 * ((5 ^ (j + 1) - 1) * r) + 4 * r := by gcongr
        _ = (5 ^ (j + 2) - 1) * r := by
            rw [← hstep]
            ring

private theorem two_pow_mul_multiSwitch_le {b D a : ℕ} (hM : M ≤ 2 ^ b)
    (hab : D + r + 1 ≤ a * b) :
    2 ^ r * (2 ^ D * (2 * M ^ a)) ≤ (2 ^ (2 * b)) ^ a :=
  calc 2 ^ r * (2 ^ D * (2 * M ^ a))
      = 2 ^ (D + r + 1) * M ^ a := by
          rw [pow_add, pow_add, pow_one]
          ring
    _ ≤ 2 ^ (a * b) * (2 ^ b) ^ a :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hab) (Nat.pow_le_pow_left hM a)
    _ = (2 ^ (2 * b)) ^ a := by
        rw [mul_comm a b, pow_mul, ← mul_pow, ← pow_add, two_mul]

private theorem mul_q_factor_eq {b e : ℕ} (he : 1 ≤ e) (R : ℕ) :
    34 * (34 * (2 * b)) ^ (e - 1) * (17 * (2 * b)) * (4 * 5 ^ e * R) =
      68 * (340 * b) ^ e * R := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 340 * b = 34 * (2 * b) * 5 by ring, mul_pow (34 * (2 * b)) 5,
    pow_succ (34 * (2 * b))]
  ring

open scoped Classical in
private theorem multiSwitch_leaf_step {n g m a ℓ' j : ℕ} {p : Program signature n g}
    {σ : PartialAssignment (Fin n)} (hk : 1 ≤ k)
    (hM : #{i | (p.lines i).op ≠ .not} ≤ M) (haℓ : a * (m + k - 1) ≤ ℓ')
    (hfree : (32 * k + 1) * ℓ' ≤ #σ.free)
    (hprev : ∀ i : Fin g, (p.lines i).op ≠ .not → p.depthsWith andOrCost i ≤ j →
      Shallow (k + 1) σ fun z => p.eval interpretation z i)
    (hkm : k + 1 ≤ m) :
    (2 ^ m) ^ a * #{τ ∈ σ.extensions ℓ' |
        ¬ GoodDepthTree ((a - 1) * (m + k - 1)) m p (j + 1) τ} ≤
      2 * M ^ a * #(σ.extensions ℓ') := by
  set Gset := univ.filter fun i : Fin g => (p.lines i).op ≠ .not ∧ p.depthsWith andOrCost i = j + 1
  have hGcard : #Gset ≤ M :=
    (card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.1⟩).trans hM
  set eqv : {i // i ∈ Gset} ≃ Fin #Gset := Gset.equivFin
  have hgate_dnf (idx : Fin #Gset) :
      ∃ (D : DNF (Fin n)) (b : Bool),
        (∀ c ∈ D, c.length ≤ k ∧ (c.map Prod.fst).Nodup) ∧
        ∀ y, D.eval y = (p.eval interpretation (σ.fill y) (eqv.symm idx).val != b) := by
    obtain ⟨hop, hdep⟩ := (mem_filter.1 (eqv.symm idx).property).2
    change (p.lines _).op ≠ .not at hop
    change p.depthsWith andOrCost _ = j + 1 at hdep
    obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop fun arg => by
      have hlt := p.wireDepthsWith_lines_add_le andOrCost (eqv.symm idx).val arg
      rw [andOrCost_eq_one_of_ne_not hop] at hlt
      exact shallow_trace_of_forall_ne_not (by omega) hprev ((p.lines (eqv.symm idx).val).wires arg)
        (by omega)
    exact ⟨D, b, fun c hc => ⟨Nat.lt_succ_iff.1 (hD c hc).1, (hD c hc).2⟩, fun y =>
      (heval y).trans (congrArg (· != b) (p.lines_eval interpretation (σ.fill y) _))⟩
  choose Fs bs hFprop hFeval using hgate_dnf
  have hlen : ∀ idx c, c ∈ Fs idx → c.length ≤ k := fun idx c hc => (hFprop idx c hc).1
  have hnd : ∀ idx c, c ∈ Fs idx → (c.map Prod.fst).Nodup := fun idx c hc => (hFprop idx c hc).2
  have hsub : {τ ∈ σ.extensions ℓ' | ¬ GoodDepthTree ((a - 1) * (m + k - 1)) m p (j + 1) τ} ⊆
      {τ ∈ σ.extensions ℓ' | ∃ x : BitString n, ¬ ∀ idx : Fin #Gset,
        Shallow m ((multiTree Fs m (a - 1) τ).eval (τ.fill x)) fun z => (Fs idx).eval z} := by
    intro τ hτ
    obtain ⟨hτext, hnotG⟩ := mem_filter.1 hτ
    refine mem_filter.2 ⟨hτext, not_forall.1 fun hgood => hnotG ⟨⟨multiTree Fs m (a - 1) τ,
      depth_multiTree_le Fs hlen (a - 1) τ,
      fun x => (eval_multiTree_extends_and_fill Fs m (a - 1) τ x).2, fun x i hop hdi => ?_⟩⟩⟩
    have hextσ : ((multiTree Fs m (a - 1) τ).eval (τ.fill x)).Extends σ :=
      (eval_multiTree_extends_and_fill Fs m (a - 1) τ x).1.trans
        (PartialAssignment.mem_extensions.1 hτext).1
    by_cases hle : p.depthsWith andOrCost i ≤ j
    · exact ((hprev i hop hle).of_le hkm).mono hextσ
    · set idx := eqv ⟨i, mem_filter.2 ⟨mem_univ i, hop, by omega⟩⟩
      have hfun : (fun y => (Fs idx).eval (((multiTree Fs m (a - 1) τ).eval (τ.fill x)).fill y)) =
          (· != bs idx) ∘ fun y =>
            p.eval interpretation (((multiTree Fs m (a - 1) τ).eval (τ.fill x)).fill y) i :=
        funext fun y => by
          simp only [Function.comp_apply, hFeval idx, idx, Equiv.symm_apply_apply,
            PartialAssignment.fill_fill_of_extends hextσ]
      have hDsh := hgood x idx
      change DecisionTree.complexity _ < m at hDsh ⊢
      rwa [hfun, complexity_comp_of_injective (by cases bs idx <;> decide)] at hDsh
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    ((card_filter_exists_not_shallow_multiTree_le Fs σ hlen hnd haℓ hfree).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hGcard a))))

open scoped Classical in
private theorem multiSwitch_stage_step {n g b ℓprev ℓcur Dprev j : ℕ}
    {p : Program signature n g} {ρ : PartialAssignment (Fin n)}
    (hb : 1 ≤ b) (hM2b : M ≤ 2 ^ b) (hcard : #{i | (p.lines i).op ≠ .not} ≤ M)
    (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓprev)
    (hGρ : GoodDepthTree Dprev (2 * b) p (j + 1) ρ)
    (hℓstep : (34 * (2 * b)) * ℓcur ≤ ℓprev)
    (hDcur_le_ℓ : Dprev + ((Dprev + r) / b + 1) * (2 * b + (2 * b - 1) - 1) ≤ ℓcur) :
    2 ^ r * #{ρ' ∈ ρ.extensions ℓcur |
        ¬ GoodDepthTree (Dprev + ((Dprev + r) / b) * (2 * b + (2 * b - 1) - 1))
          (2 * b) p (j + 2) ρ'} ≤
      #(ρ.extensions ℓcur) := by
  set m := 2 * b
  set acur := (Dprev + r) / b + 1
  set Δ := (acur - 1) * (m + (m - 1) - 1)
  obtain ⟨⟨T, hTd, hTfill, hTsh⟩⟩ := hGρ
  have htree := card_filter_bad_of_tree_leaves hTd hTfill
    (ℓ := ℓcur) (C_den := (2 ^ m) ^ acur) (C_num := 2 * M ^ acur)
    (BadGlobal := fun ρ' => ¬ GoodDepthTree (Dprev + Δ) m p (j + 2) ρ')
    (BadLeaf := fun _ τ => ¬ GoodDepthTree Δ m p (j + 2) τ)
    (fun ρ' hρ'ext hall => not_not.2 (by
      let L := (univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)
      let W (σ : PartialAssignment (Fin n)) (h : σ ∈ L ∧ σ.Compatible ρ') :=
        Classical.choice (not_not.1 (hall σ h.1 h.2))
      let fTree (σ : PartialAssignment (Fin n)) :=
        if h : σ ∈ L ∧ σ.Compatible ρ' then (W σ h).tree else .leaf ρ'
      have hstep (x : BitString n) :
          let σ := T.eval (ρ.fill (ρ'.fill x))
          ∃ h : σ ∈ L ∧ σ.Compatible ρ', (σ.comp ρ').fill x = ρ'.fill x ∧
            (T.bind fTree).eval (ρ'.fill x) = (W σ h).tree.eval ((σ.comp ρ').fill x) := by
        let σ := T.eval (ρ.fill (ρ'.fill x))
        obtain ⟨hσL, hcomp, hjoinfill, hev⟩ :=
          eval_bind_compatible_leaf (PartialAssignment.mem_extensions.1 hρ'ext).1 hTfill fTree x
        refine ⟨⟨hσL, hcomp⟩, hjoinfill, ?_⟩
        rw [hev, show fTree σ = (W σ ⟨hσL, hcomp⟩).tree from dite_eq_left ⟨hσL, hcomp⟩]
        exact congrArg (W σ ⟨hσL, hcomp⟩).tree.eval hjoinfill.symm
      refine ⟨⟨T.bind fTree,
        (depth_bind_le T fTree fun σ => by
          dsimp only [fTree]
          split_ifs with h
          · exact (W σ h).depth_le
          · exact Nat.zero_le Δ).trans (Nat.add_le_add_right hTd Δ),
        fun x => by
          obtain ⟨h, hjoinfill, hev⟩ := hstep x
          rw [hev, (W _ h).fill_eq x, hjoinfill],
        fun x i hop hdi => by
          obtain ⟨h, -, hev⟩ := hstep x
          rw [hev]
          exact (W _ h).shallow_gate x i hop hdi⟩⟩))
    (fun x₀ U hUF _ hFcard => by
      have hUcard : #U ≤ Dprev := (card_le_card hUF).trans hFcard
      exact multiSwitch_leaf_step (k := m - 1) (m := m) (a := acur) (ℓ' := ℓcur - #U)
        (j := j + 1) (p := p) (σ := T.eval (ρ.fill x₀)) (by omega) hcard (by omega)
        (mul_sub_le_free_of_leaf_extends (c := 32) (d := 2) (u := #U)
          (hFcard.trans ((Nat.le_add_right Dprev (acur * (m + (m - 1) - 1))).trans
            (hDcur_le_ℓ.trans (Nat.le_mul_of_pos_left ℓcur (by omega)))))
          (by omega) (by omega) (hℓstep.trans_eq (PartialAssignment.mem_withFree.1 hρ).symm))
        (fun i hop hdi => (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm ▸ hTsh x₀ i hop hdi)
        (by omega))
  exact mul_le_of_mul_le_mul_of_mul_le (by positivity) htree
    (two_pow_mul_multiSwitch_le hM2b
      (Nat.mul_comm b acur ▸ Nat.lt_mul_div_succ (Dprev + r) (by omega)))

open scoped Classical in
private theorem two_pow_mul_card_filter_not_goodDepthTree_le {n g e : ℕ}
    {p : Program signature n g} (hcard : #{i | (p.lines i).op ≠ .not} ≤ M)
    (hn : 68 * (340 * max 1 (Nat.clog 2 M)) ^ e * max 1 r ≤ n)
    (j : ℕ) (hj1 : 1 ≤ j) (hje : j ≤ e) :
    let b := max 1 (Nat.clog 2 M)
    let m := 2 * b
    let ℓ := n / (34 * (34 * m) ^ (j - 1))
    2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
        ¬ GoodDepthTree (stageDepth r b j) m p j ρ} ≤
      j * #(PartialAssignment.withFree (Fin n) ℓ) := by
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  set R := max 1 r
  have hb : 1 ≤ b := le_max_left 1 _
  have hR : 1 ≤ R := le_max_left 1 _
  have hrR : r ≤ R := le_max_right 1 _
  have he : 1 ≤ e := hj1.trans hje
  have hM2b : M ≤ 2 ^ b :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) M).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
  have hstage_le_ℓ (i : ℕ) (hie : i ≤ e) :
      stageDepth r b i + 4 * b ≤ n / (34 * (34 * m) ^ (i - 1)) := by
    have h5eR : 1 ≤ 5 ^ e * R := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) hR
    have hD := (stageDepth_le (b := b) r i).trans
      (Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hie)) hrR)
    have hsum_le : stageDepth r b i + 4 * b ≤ 17 * m * (4 * 5 ^ e * R) := by
      dsimp only [m]
      nlinarith only [hb, h5eR, hD]
    refine hsum_le.trans ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    calc 17 * m * (4 * 5 ^ e * R) * (34 * (34 * m) ^ (i - 1))
        ≤ 17 * m * (4 * 5 ^ e * R) * (34 * (34 * m) ^ (e - 1)) := by gcongr
      _ = 68 * (340 * b) ^ e * R := by
          rw [← mul_q_factor_eq (b := b) he R]
          dsimp only [m]
          ring
      _ ≤ n := hn
  induction j, hj1 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
    set a₁ := r / b + 1
    have hD1_eq : stageDepth r b 1 = (a₁ - 1) * (m + 1 - 1) := by
      simp only [stageDepth, Nat.add_sub_cancel, m, a₁]
    have ha1_le : a₁ * (m + 1 - 1) ≤ n / 34 := by
      have h1 := hstage_le_ℓ 1 he
      simp only [Nat.sub_self, pow_zero, mul_one, stageDepth, Nat.add_sub_cancel, m, a₁,
        Nat.add_mul, one_mul] at h1 ⊢
      omega
    have hms := multiSwitch_leaf_step (k := 1) (m := m) (a := a₁) (ℓ' := n / 34) (j := 0) (p := p)
      (σ := PartialAssignment.empty) le_rfl hcard ha1_le
      (by
        rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin]
        exact (Nat.mul_le_mul_right _ (by omega : 32 * 1 + 1 ≤ 34)).trans (Nat.mul_div_le n 34))
      (fun _ hop hdi => (not_depthsWith_le_zero hop hdi).elim) (by omega)
    refine mul_le_of_mul_le_mul_of_mul_le (A := (2 ^ m) ^ a₁) (by positivity)
      (by
        rw [hD1_eq]
        simpa only [PartialAssignment.withFree, zero_add] using hms)
      (by
        have hr : 0 + r + 1 ≤ a₁ * b := by
          rw [zero_add]
          exact Nat.mul_comm b a₁ ▸ Nat.lt_mul_div_succ r (by omega)
        simpa only [pow_zero, one_mul] using two_pow_mul_multiSwitch_le (D := 0) hM2b hr)
  | succ j hj1 ih =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    set ℓprev := n / (34 * (34 * m) ^ j')
    set ℓcur := n / (34 * (34 * m) ^ (j' + 1))
    set Dprev := stageDepth r b (j' + 1)
    have hDcur_eq : stageDepth r b (j' + 2) =
        Dprev + ((Dprev + r) / b) * (m + (m - 1) - 1) := by
      simp only [stageDepth, Dprev, m]
      congr 2
      omega
    have hℓstep : (34 * m) * ℓcur ≤ ℓprev :=
      (show ℓcur = ℓprev / (34 * m) by
        simp only [ℓcur, ℓprev, pow_succ, ← mul_assoc, ← Nat.div_div_eq_div_mul]) ▸
        Nat.mul_div_le ℓprev (34 * m)
    have hih := ih (by omega)
    simp only [Nat.add_sub_cancel] at hih ⊢
    refine PartialAssignment.mul_card_filter_withFree_le
      ((Nat.le_mul_of_pos_left ℓcur (by omega)).trans hℓstep) (Nat.div_le_self n _) hih
      (fun ρ hρ hgood => ?_) le_rfl
    rw [hDcur_eq, one_mul]
    have hDcur_le : Dprev + ((Dprev + r) / b + 1) * (m + (m - 1) - 1) ≤ ℓcur := by
      have h1 := hstage_le_ℓ (j' + 2) hje
      rw [show j' + 2 - 1 = j' + 1 by omega] at h1
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, ← hDcur_eq]
      dsimp only [ℓcur, m] at h1 ⊢
      omega
    exact multiSwitch_stage_step hb hM2b hcard hρ (not_not.1 hgood) hℓstep hDcur_le

private theorem two_pow_mul_card_filter_not_shallow_wire {n g m s j ℓ' : ℕ}
    {p : Program signature n g} {σ : PartialAssignment (Fin n)} (hm : 2 ≤ m) (hs2 : 2 ≤ s)
    (hsℓ' : s ≤ ℓ') (hfree : (16 * (m - 1) + 1) * ℓ' ≤ #σ.free)
    (hgood : ∀ i : Fin g, (p.lines i).op ≠ .not → p.depthsWith andOrCost i ≤ j →
      Shallow m σ fun z => p.eval interpretation z i)
    (w : Wire n g) (hw : p.wireDepthsWith andOrCost w ≤ j + 1) :
    2 ^ s * #{τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z w} ≤
      #(σ.extensions ℓ') := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith andOrCost w ≤ j + 1 →
      2 ^ s * #{τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z w} ≤
        #(σ.extensions ℓ')) ?_ ?_ w hw
  · intro i _
    have h0 : {τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z (.input i)} =
        ∅ := filter_eq_empty_iff.2 fun τ _ => not_not.2 (by
      simpa only [Program.trace_input] using shallow_proj hs2 τ i)
    rw [h0, card_empty, mul_zero]
    exact Nat.zero_le _
  · intro i ih hi
    by_cases hop : (p.lines i).op = .not
    · have h0lt : 0 < (p.lines i).op.arity := hop ▸ Nat.zero_lt_one
      have hle : p.wireDepthsWith andOrCost ((p.lines i).wires ⟨0, h0lt⟩) ≤ j + 1 :=
        Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (p.wireDepthsWith_lines_add_le andOrCost i ⟨0, h0lt⟩) hi)
      have heq : (fun z => p.trace interpretation z (.gate i)) =
          fun z => !p.trace interpretation z ((p.lines i).wires ⟨0, h0lt⟩) :=
        funext fun z => (p.trace_gate interpretation z i).trans
          (interpretation_of_op_eq_not hop (p.trace interpretation z))
      refine (Nat.mul_le_mul_left _ (card_le_card fun τ hτ => ?_)).trans (ih _ hle)
      obtain ⟨h1, h2⟩ := mem_filter.1 hτ
      exact mem_filter.2 ⟨h1, fun hsh => h2 (heq ▸ hsh.not)⟩
    · have hargs (a : Fin (p.lines i).op.arity) : Shallow ((m - 1) + 1) σ fun z =>
          p.trace interpretation z ((p.lines i).wires a) := by
        rw [Nat.sub_add_cancel (by omega)]
        have hlt := p.wireDepthsWith_lines_add_le andOrCost i a
        rw [andOrCost_eq_one_of_ne_not hop] at hlt
        have hdi : p.depthsWith andOrCost i ≤ j + 1 := hi
        exact shallow_trace_of_forall_ne_not hm hgood _ (by omega)
      rw [show (fun z => p.trace interpretation z (.gate i)) = fun z =>
        interpretation (p.lines i).op fun a => p.trace interpretation z ((p.lines i).wires a) from
        funext fun z => p.trace_gate interpretation z i]
      exact two_pow_mul_card_filter_not_shallow_le_of_ne_not hop hargs hsℓ' hfree

open scoped Classical in
private theorem topGate_leaf_stitch_step {m ℓprev ℓ Dprev e : ℕ}
    (C : Cslib.Circuits.Circuit signature n 1) {ρ : PartialAssignment (Fin n)}
    (hm : 2 ≤ m) (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓprev)
    (hGρ : GoodDepthTree Dprev m C.program e ρ)
    (hcout : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1)
    (hℓstep : (17 * m) * ℓ ≤ ℓprev) (hsℓ : 2 * Dprev + max 2 r ≤ ℓ) :
    2 ^ r * #{ρ' ∈ ρ.extensions ℓ |
        ¬ Shallow (2 * Dprev + max 2 r) ρ' fun x => C.eval interpretation x 0} ≤
      #(ρ.extensions ℓ) := by
  set s := 2 * Dprev + max 2 r
  set stop := Dprev + max 2 r
  obtain ⟨⟨T, hTd, hTfill, hTsh⟩⟩ := hGρ
  have htree := card_filter_bad_of_tree_leaves hTd hTfill
    (ℓ := ℓ) (C_den := 2 ^ stop) (C_num := 1)
    (BadGlobal := fun ρ' => ¬ Shallow s ρ' fun x => C.eval interpretation x 0)
    (BadLeaf := fun _ τ => ¬ Shallow stop τ fun x => C.eval interpretation x 0)
    (fun ρ' hρ'ext hall => not_not.2 (by
      let L := (univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)
      let fTree (σ : PartialAssignment (Fin n)) : DecisionTree (Fin n) Bool :=
        if h : σ ∈ L ∧ σ.Compatible ρ' then (not_not.1 (hall σ h.1 h.2)).exists_tree.choose
        else .leaf false
      have hcomp : ((T.bind fTree).restrict ρ').Computes
          fun x => C.eval interpretation (ρ'.fill x) 0 := fun x => by
        obtain ⟨hσL, hcomp, hjoinfill, hev⟩ :=
          eval_bind_compatible_leaf (PartialAssignment.mem_extensions.1 hρ'ext).1 hTfill fTree x
        rw [eval_restrict, hev, show fTree _ = _ from dite_eq_left ⟨hσL, hcomp⟩,
          (not_not.1 (hall _ hσL hcomp)).exists_tree.choose_spec.1,
          PartialAssignment.fill_fill_of_extends_right hcomp.extends_comp_right, hjoinfill]
      have h1 := depth_restrict_le ρ' (T.bind fTree)
      have h2 := depth_bind_le T fTree (d := stop - 1) fun σ => by
        dsimp only [fTree]
        split_ifs with h
        · have := (not_not.1 (hall σ h.1 h.2)).exists_tree.choose_spec.2
          omega
        · exact Nat.zero_le _
      exact (complexity_le_depth hcomp).trans_lt (by omega)))
    (fun x₀ U hUF _ hFcard => by
      have hUcard : #U ≤ Dprev := (card_le_card hUF).trans hFcard
      rw [one_mul]
      exact two_pow_mul_card_filter_not_shallow_wire (s := stop) (j := e) hm (by omega) (by omega)
        (mul_sub_le_free_of_leaf_extends (c := 16) (d := 1) (u := #U)
          (hFcard.trans ((show Dprev ≤ s by omega).trans
            (hsℓ.trans (Nat.le_mul_of_pos_left ℓ (by omega)))))
          (by omega) (by omega) (hℓstep.trans_eq (PartialAssignment.mem_withFree.1 hρ).symm))
        (hTsh x₀) (C.outputs 0) hcout)
  exact mul_le_of_mul_le_mul_of_mul_le (A := 2 ^ stop) (by positivity)
    (by simpa only [mul_one] using htree)
    (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by
        dsimp only [stop]
        omega))

open scoped Classical in
/-- Master `AC⁰` collapse theorem: after `d - 1` multi-switching stages and one top-gate stage,
there exist a restriction stride `Q > 0` and shallowness threshold `s ≥ r` satisfying both the
LMN degree bound and the `d / 2 ^ r` deep-restriction fraction bound. -/
theorem card_filter_not_shallow_ac0_le (C : Cslib.Circuits.Circuit signature n 1)
    (hd : 1 ≤ d) (hdepth : C.depthWith andOrCost ≤ d)
    (hcard : #(univ.filter fun g : Fin C.size => (C.program.lines g).op ≠ .not) ≤ M)
    (hn : 68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ n) :
    ∃ Q s : ℕ, 0 < Q ∧ r ≤ s ∧ s ≤ n / Q ∧ n / Q ≤ n ∧
      2 * max 8 (2 * s) * Q ≤
        272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ∧
      2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) (n / Q) |
          ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
        d * #(PartialAssignment.withFree (Fin n) (n / Q)) := by
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  set R := max 1 r
  have hb : 1 ≤ b := le_max_left 1 _
  have hR : 1 ≤ R := le_max_left 1 _
  have hrR : r ≤ R := le_max_right 1 _
  have hcout : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ d :=
    Nat.le_trans (C.wireDepthsWith_outputs_le_depthWith andOrCost 0) hdepth
  rcases eq_or_ne d 1 with rfl | hd1
  · simp only [Nat.sub_self, pow_zero, mul_one] at hn ⊢
    have hsℓ : max 2 r ≤ n / 17 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    refine ⟨17, max 2 r, by omega, by omega, hsℓ, Nat.div_le_self n 17, by omega, ?_⟩
    have htop := two_pow_mul_card_filter_not_shallow_wire (m := 2) (s := max 2 r) (j := 0)
      (ℓ' := n / 17) (p := C.program) (σ := PartialAssignment.empty) le_rfl (by omega) hsℓ
      (by simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using
        Nat.mul_div_le n 17)
      (fun _ hop hi => (not_depthsWith_le_zero hop hi).elim) (C.outputs 0) hcout
    exact (Nat.one_mul _).symm ▸
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans htop
  · set e := d - 1
    set Q := 34 * (34 * m) ^ (e - 1) * (17 * m)
    set ℓ := n / Q
    set Dprev := stageDepth r b e
    set s := 2 * Dprev + max 2 r
    have hQeq := mul_q_factor_eq (b := b) (by omega : 1 ≤ e) R
    have hQpos : 0 < Q := by positivity
    have hℓlower : 4 * 5 ^ e * R ≤ ℓ :=
      (Nat.le_div_iff_mul_le hQpos).2 (mul_comm _ Q ▸ hQeq.symm ▸ hn)
    have hsub : (5 ^ e - 1) * R + R = 5 ^ e * R :=
      (Nat.add_one_mul _ _).symm.trans
        (congrArg (· * R) (Nat.sub_add_cancel (Nat.one_le_pow e 5 (by decide))))
    have hs_bound : s ≤ 2 * 5 ^ e * R := by
      have hDprev := (stageDepth_le (b := b) r e).trans (Nat.mul_le_mul_left _ hrR)
      have hmaxr : max 2 r ≤ 2 * R := by omega
      dsimp only [s, Dprev]
      nlinarith only [hDprev, hsub, hmaxr]
    have hsℓ : s ≤ ℓ := by nlinarith only [hs_bound, hℓlower]
    have hmax : max 8 (2 * s) ≤ 4 * 5 ^ e * R := max_le
      (by nlinarith only [Nat.le_self_pow (by omega : e ≠ 0) 5, hR]) (by nlinarith only [hs_bound])
    have hQt : 2 * max 8 (2 * s) * Q ≤ 272 * (340 * b) ^ e * R := by
      have h1 : 2 * max 8 (2 * s) * Q ≤ 2 * (Q * (4 * 5 ^ e * R)) := by nlinarith only [hmax]
      rw [hQeq, show 2 * (68 * (340 * b) ^ e * R) = 136 * (340 * b) ^ e * R by ring] at h1
      exact h1.trans (Nat.mul_le_mul_right R (Nat.mul_le_mul_right _ (by decide : 136 ≤ 272)))
    refine ⟨Q, s, hQpos, by omega, hsℓ, Nat.div_le_self n Q, hQt, ?_⟩
    have hprev_stage := two_pow_mul_card_filter_not_goodDepthTree_le (p := C.program) hcard
      hn e (by omega) le_rfl
    set ℓprev := n / (34 * (34 * m) ^ (e - 1))
    have hℓstep : (17 * m) * ℓ ≤ ℓprev :=
      (show ℓ = ℓprev / (17 * m) by simp only [ℓ, ℓprev, Q, ← Nat.div_div_eq_div_mul]) ▸
        Nat.mul_div_le ℓprev (17 * m)
    exact PartialAssignment.mul_card_filter_withFree_le (H := 1)
      ((Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓstep) (Nat.div_le_self n _) hprev_stage
      (fun ρ hρ hgood => (Nat.one_mul _).symm ▸
        topGate_leaf_stitch_step C (by omega) hρ (not_not.1 hgood) (by omega) hℓstep hsℓ)
      (by omega)

end Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

end
