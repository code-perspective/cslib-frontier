/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep

/-!
# The step procedure of the descent tour makes its step

The step procedure of the descent of a position (`PositionDescent.stepBody`) makes the forward
step of the descent tour on the state held in the global registers: it ends with the next node in
the node register and value `1`, or with no change and value `0` (`PositionDescent.StepPost`).
This is the step that the edge procedure of a predecessor tour assumes
(`PositionDescent.StepPost.edgeOK`).

The proof follows the dispatch of the procedure on the tag of the node, one case per kind of
node. Each case reads the numbers of the node by primitives, calls the row procedures with the
node in its register (`PositionDescent.tRowCall`), and stores the next node
(`PositionDescent.tStore`) or makes no step.

## Main results

* `PositionDescent.step_triple`: the step procedure makes the step of the tour.
* `PositionDescent.StepPost.edgeOK`: its end is the step that the edge procedure assumes.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type} (D : PositionDescent ρ σ) (root : ρ)

/-! ### The step procedure makes the step -/

/-- The end of the step procedure from the global registers `g` at the state `z`: the step of
the tour in the global registers with value `1`, or no change and value `0`. -/
@[expose] def StepPost (Rb' : List ℕ → σ → Prop) (node B : ℕ) (g : List ℕ) (z : σ × Node)
    (y : List ℕ × List ℕ) : Prop :=
  (D.step root z).elim (y.1 = g ∧ y.2.getD 0 0 = 0) fun z' =>
    EdgeR Rb' node (D.pk root B) y.1 z' ∧ y.2.getD 0 0 = 1

/-- With a unique cursor and an injective packing, the end of the step procedure is the step of
`Turing.CounterProgram.WithCalls.Tour.EdgeOK`. -/
theorem StepPost.edgeOK {Rb' : List ℕ → σ → Prop} {node B : ℕ} (hB : 7 ≤ B)
    (hu : ∀ {g x x'}, Rb' g x → Rb' g x' → x = x') {start : ℕ → Node} {sink : Node}
    {port' : Node → ℕ} {g : List ℕ} {z : σ × Node} {y : List ℕ × List ℕ}
    (hR : EdgeR Rb' node (D.pk root B) g z) (h : D.StepPost root Rb' node B g z y) :
    EdgeOK (D.tour root) (EdgeR Rb' node (D.pk root B)) (EdgeRb Rb' node) start sink port' 0 0
      g y.1 (y.2.getD 0 0) := fun z' hR' => by
  rwa [EdgeR.unique hu (pk_injective hB) hR' hR]

section Step

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] getD_write_self
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

variable {D root}
variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {Lb : σ → Prop}
  {Rb' : List ℕ → σ → Prop} {a : DescentIdx} {B : ℕ} {nRow : List Record → ℕ → ℕ} {nS : ℕ}
  (hv : D.Valid root Lb) (hrow : D.RowHyp root S P w W G Lb Rb' a B nRow) (hB : 7 ≤ B)
  (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
  (hcons : PrimComputes P a.cons Nums.cons) (hpair : PrimComputes P a.pair Nat.pair)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)

include hfit in
/-- **No step**: the global registers stay, and the value is `0`. -/
private theorem tNoStep {g r : List ℕ} {z : σ × Node} {n : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g z) (hz : D.Legal root Lb z)
    (hW : 16 * (2 * D.sz root B z.2 + 1) ≤ W) (hr : Small 16 (D.sz root B z.2) r)
    (hst : D.step root z = none) :
    P.Triple w W G n (· = (g, r)) noStep (D.StepPost root Rb' a.node B g z) :=
  Triple.assign_of_small hW (hfit hR hz) hr (by omega) (by simp) fun _ => by
    simp [StepPost, hst]

include hv hcons hRbw hfit in
/-- **A step that stores the next node** `k` at the cursor `y` of the global registers `g'`
(`PositionDescent.tStore`): at most six numbers, each at most `2 * D.bnd root z.2 + 7`, in front
of `base`, which is at most the packing of `z.2`. -/
private theorem tStep {g g' r : List ℕ} {z : σ × Node} {y : σ} {k : Node} {n : ℕ}
    {vs : List Expr} {base c i f : Expr} (hz : D.Legal root Lb z)
    (hW : 16 * (2 * D.sz root B z.2 + 1) ≤ W) (hst : D.step root z = some (y, k))
    (hb' : Rb' g' y) (hg' : width g' ≤ G) (hr : Small 16 (D.sz root B z.2) r)
    (h9 : ∀ e ∈ c :: i :: f :: vs, No9 e r) (hvs : ∀ v ∈ vs, v.eval r ≤ 2 * D.bnd root z.2 + 7)
    (hlen : vs.length ≤ 6) (hE : base.eval r ≤ D.pk root B z.2)
    (hpk : c.eval r + B * (i.eval r + B * (f.eval r + 2 * (B *
      consAll (vs.map (·.eval r)) (base.eval r)))) = D.pk root B k) :
    P.Triple w W G n (· = (g', r)) (build a B vs base c i f) (D.StepPost root Rb' a.node B g z) :=
  have := Nat.mul_le_mul_right (2 * (Nat.size (D.bnd root z.2) + 3) + 3) hlen
  tStore hcons hRbw hfit hW (by simp only [sz]; omega) ((sound hv).step_legal hz hst) hb' hg'
    hr h9 (fun v hv => lt_len_three (hvs v hv) le_rfl) (lt_of_le_len hE le_rfl)
    (by simp only [sz]; omega) hpk fun _ h => by simp [StepPost, hst, store_next hRbw hb', h]

include hv hcons hRbw hfit in
/-- **A step that stores a pop node** `.pop rs ℓ m` (`PositionDescent.closeStep`,
`PositionDescent.popStep`): its group code and digits from `ℓE` and `mE`, in front of the records
`rs` from `base`. -/
private theorem tStepPop {g g' r : List ℕ} {z : σ × Node} {y : σ} {rs : List Record}
    {ℓ m n : ℕ} {ℓE mE base : Expr} (hz : D.Legal root Lb z)
    (hW : 16 * (2 * D.sz root B z.2 + 1) ≤ W) (hst : D.step root z = some (y, .pop rs ℓ m))
    (hb' : Rb' g' y) (hg' : width g' ≤ G) (hr : Small 16 (D.sz root B z.2) r)
    (h9 : ∀ e ∈ [.const 6, popIdxE ℓE mE, .const 0, .const 5, ℓE, mE], No9 e r)
    (hℓ : ℓE.eval r = ℓ) (hm : mE.eval r = m) (hbase : base.eval r = recEnc rs)
    (hℓb : ℓ ≤ 2 * D.bnd root z.2 + 7) (hmb : m < 2 ^ (2 * Nat.size (D.bnd root z.2) + 3))
    (hE : recEnc rs ≤ D.pk root B z.2) :
    P.Triple w W G n (· = (g', r))
      (build a B [.const 5, ℓE, mE] base (.const 6) (popIdxE ℓE mE) (.const 0))
      (D.StepPost root Rb' a.node B g z) := by
  have ht {v : ℕ} (h : v ≤ 2 * D.bnd root z.2 + 7) :
      v < 2 ^ (2 * Nat.size (D.bnd root z.2) + 3) := lt_len_three h (by omega)
  refine tStore hcons hRbw hfit hW (by simp only [sz]; omega) ((sound hv).step_legal hz hst) hb'
    hg' hr h9 (t := 2 * Nat.size (D.bnd root z.2) + 3) ?_ (lt_of_le_len (hbase ▸ hE) le_rfl)
    (by simp only [sz, List.length_cons, List.length_nil]; omega)
    ?_ fun _ h => by simp [StepPost, hst, store_next hRbw hb', h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hℓ, hm]
    exact ⟨ht (by simp only [Expr.eval_const]; omega), ht hℓb, hmb⟩
  · rw [pk_eq (c := 6) (i := idx (.pop rs ℓ m)) (f := 0) (by simp) rfl rfl rfl,
      popIdxE_eval (rs := rs)]
    simp [hℓ, hm, hbase, consAll, Node.nums, Nums.enc, recEnc]

include hv hrow hB hnth hdrop hcons hRbw hfit in
/-- **The step at a walk node**: the route of its group, then the walk at the next group or the
chosen term. -/
private theorem walk_case {g r : List ℕ} {x : σ} {rs : List Record} {ℓ o : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .walk rs ℓ o))
    (hz : D.Legal root Lb (x, .walk rs ℓ o)) (hW : 16 * (2 * D.sz root B (.walk rs ℓ o) + 1) ≤ W)
    (hn : 16 * (2 * D.sCall (.walk rs ℓ o) + 1) + 1 + nRow rs ℓ ≤ nS)
    (hr : Small 16 (D.sz root B (.walk rs ℓ o)) r)
    (hN : NodeRegs B (g.getD a.node 0) (D.sCall (.walk rs ℓ o)) r)
    (h4 : r.getD 4 0 = Nums.cons ℓ (Nums.cons o (recEnc rs))) :
    P.Triple w W G nS (· = (g, r)) (walkStep a B)
      (D.StepPost root Rb' a.node B g (x, .walk rs ℓ o)) := by
  have hsc := D.sCall_le_sz root B (.walk rs ℓ o)
  have hsC : D.sCall (.walk rs ℓ o) = Nat.size ℓ + Nat.size o + Nat.size D.tokens + 4 := rfl
  have hsz : D.sz root B (.walk rs ℓ o) = Nat.size (D.pk root B (.walk rs ℓ o)) +
      16 * Nat.size (D.bnd root (.walk rs ℓ o)) + 4 * Nat.size B + 64 + (Nat.size ℓ + Nat.size o) :=
    rfl
  have hg := hfit hR hz
  obtain ⟨-, c, hc, hℓ, ho⟩ := hz.2
  have hU : D.rowBnd c ℓ ≤ D.bnd root (.walk rs ℓ o) := by simp [bnd, bndAt, hc]
  have hE : recEnc rs ≤ D.pk root B (.walk rs ℓ o) :=
    recEnc_le_pk (k := .walk rs ℓ o) hB
  unfold walkStep
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ hN₂ => ?_
  refine tRowCall hW hsc hdrop (vals := [ℓ, o]) (by simp [cleared, getD_write])
    (hrow.route hR hz) hg hr₂ hN₂ (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rintro g' v ⟨rfl, rfl⟩
  simp only [hc, Option.bind_some]
  have hcode : routeCode (D.route c x ℓ o) ≤ 2 * D.bnd root (.walk rs ℓ o) + 2 := by
    rcases hroute : D.route c x ℓ o with _ | o' | e
    · simp [routeCode]
    · have := (hv.route_inl hroute).2
      simp only [routeCode, rowBnd] at hU ⊢
      omega
    · have := hv.route_inr hroute
      simp only [routeCode, rowBnd] at hU ⊢
      omega
  refine ⟨by simp, hg, lt_len_three (U := D.bnd root (.walk rs ℓ o)) (by omega) (by omega),
    fun hr₃ => tDrop hW hdrop hg hr₃ (i := 7) (by omega) fun hr₄ => ?_⟩
  simp only [rowBnd] at hU
  rcases hroute : D.route c x ℓ o with _ | o' | e <;> rw [hroute] at hr₄ hcode
  · exact Triple.ite_of_lt (by simp [getD_write, routeCode])
      (tNoStep hfit hR hz hW hr₄ (by simp [step, hc, hroute]))
  · have := (hv.route_inl hroute).1
    refine Triple.ite_of_ge (by simp [getD_write, routeCode])
      (Triple.ite_of_ge (by simp [getD_write, routeCode])
        (tStep hv hcons hRbw hfit hz hW (k := .walk rs (ℓ + 1) o') (by simp [step, hc, hroute])
          hR.1 hg hr₄ (by simp [No9, getD_write]) ?_ (by simp)
          (by simpa [getD_write, h4] using hE) ?_))
    · simp only [routeCode] at hcode
      simp [getD_write, h4, routeCode]
      omega
    · rw [pk_eq (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, routeCode, consAll, Node.nums, Nums.enc, recEnc,
        show (2 * o' + 1) / 2 = o' by omega]
  · refine Triple.ite_of_ge (by simp [getD_write, routeCode])
      (Triple.ite_of_lt (by simp [getD_write, routeCode])
        (tStep hv hcons hRbw hfit hz hW (k := .chosen rs ℓ e) (by simp [step, hc, hroute])
          hR.1 hg hr₄ (by simp [No9, getD_write]) ?_ (by simp)
          (by simpa [getD_write, h4] using hE) ?_))
    · simp only [routeCode] at hcode
      simp [getD_write, h4, routeCode]
      omega
    · rw [pk_eq (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, routeCode, consAll, Node.nums, Nums.enc, recEnc]

include hv hrow hB hdrop hcons hRbw hfit in
/-- **The child at a chosen node**, after its line moved the cursor `x` to `y` with the token `t`
in register `8`, with the global registers `g'` at `y`: the arrived node of a leaf, or the walk
of the child row. -/
private theorem chosen_child {g g' r : List ℕ} {x y : σ} {rs : List Record} {ℓ e t : ℕ}
    {l : DescentLine ρ σ} (hz : D.Legal root Lb (x, .chosen rs ℓ e))
    (hW : 16 * (2 * D.sz root B (.chosen rs ℓ e) + 1) ≤ W)
    (hn : 16 * (2 * D.sCall (.chosen rs ℓ e) + 1) + 1 + nRow rs ℓ ≤ nS)
    (hl : D.lineAt root rs ℓ e = some l) (hup : l.move.up l.port x = some (t, y))
    (hR : EdgeR Rb' a.node (D.pk root B) g' (y, .chosen rs ℓ e))
    (hr : Small 16 (D.sz root B (.chosen rs ℓ e)) r)
    (hN : NodeRegs B (g'.getD a.node 0) (D.sCall (.chosen rs ℓ e)) r)
    (h4 : r.getD 4 0 = Nums.cons ℓ (Nums.cons e (recEnc rs))) (h5 : r.getD 5 0 = ℓ)
    (h6 : r.getD 6 0 = e) (h8 : r.getD 8 0 = t + 1) :
    P.Triple w W G nS (· = (g', r)) (childStep a B)
      (D.StepPost root Rb' a.node B g (x, .chosen rs ℓ e)) := by
  have hsc := D.sCall_le_sz root B (.chosen rs ℓ e)
  have hsz : D.sz root B (.chosen rs ℓ e) = Nat.size (D.pk root B (.chosen rs ℓ e)) +
      16 * Nat.size (D.bnd root (.chosen rs ℓ e)) + 4 * Nat.size B + 64 +
        (Nat.size ℓ + Nat.size e) := rfl
  obtain ⟨-, c, hc, hℓ, he⟩ := hz.2
  obtain ⟨c₀, hc₀, hl₀⟩ := lineAt_eq_some.mp hl
  rw [hc] at hc₀
  cases hc₀
  have hz' : D.Legal root Lb (y, .chosen rs ℓ e) := ⟨(hv.cursor_up hl₀ hup).mp hz.1, hz.2⟩
  have hg := hfit hR hz'
  have htok := (hv.down_up hl₀ hup).2
  have htU := D.tokens_le_bnd root (.chosen rs ℓ e)
  have hU : D.rowBnd c ℓ + D.childBnd root rs ℓ e ≤ D.bnd root (.chosen rs ℓ e) := by
    simp [bnd, bndAt, hc]
  simp only [rowBnd] at hU
  have hE : recEnc rs ≤ D.pk root B (.chosen rs ℓ e) :=
    recEnc_le_pk (k := .chosen rs ℓ e) hB
  have hcode : D.childCode (some l) ≤ D.bnd root (.chosen rs ℓ e) + 2 := by
    rcases hch : l.child with _ | ⟨c', q⟩
    · simp [childCode, hch]
    · have : D.childBnd root rs ℓ e = D.ordinals c' 0 := by simp [childBnd, hl, hch]
      simp only [childCode, hch]
      split_ifs <;> omega
  unfold childStep
  refine tRowCall hW hsc hdrop (vals := [ℓ, e]) (by simp [cleared, getD_write, h5, h6])
    (hrow.child hR hz') hg hr hN (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rintro g'' v ⟨rfl, rfl⟩
  rw [hl]
  refine ⟨rfl, hg, lt_len_three (U := D.bnd root (.chosen rs ℓ e)) (by omega) (by omega),
    fun hr₁ => tDrop hW hdrop hg hr₁ (i := 7) (by omega) fun hr₂ => ?_⟩
  rcases hch : l.child with _ | ⟨c', q⟩
  · refine Triple.ite_of_lt (by simp [getD_write, childCode, hch])
      (tStep hv hcons hRbw hfit hz hW (k := .arrived rs ⟨ℓ, e, t⟩) (by simp [step, hl, hup, hch])
        hR.1 hg hr₂ (by simp [No9, getD_write]) ?_ (by simp) (by simpa [getD_write, h4] using hE)
        ?_)
    · simp [getD_write, h5, h6, h8]
      omega
    · rw [pk_eq (c := 2) (i := 3) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, h5, h6, h8, consAll, Node.nums, Nums.enc, recEnc]
  · have hq := (hv.child_up hl₀ hup hch).2
    have : D.childBnd root rs ℓ e = D.ordinals c' 0 := by simp [childBnd, hl, hch]
    refine Triple.ite_of_ge (by simp [getD_write, childCode, hch, hq])
      (tStep hv hcons hRbw hfit hz hW (k := .walk (⟨ℓ, e, t⟩ :: rs) 0 q)
        (by simp [step, hl, hup, hch]) hR.1 hg hr₂ (by simp [No9, getD_write]) ?_ (by simp)
        (by simpa [getD_write, h4] using hE) ?_)
    · simp [getD_write, h5, h6, h8, childCode, hch, hq]
      omega
    · rw [pk_eq (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, h5, h6, h8, consAll, Node.nums, Nums.enc, recEnc, recNums, childCode,
        hch, hq]

include hv hrow hB hnth hdrop hcons hRbw hfit in
/-- **The step at a chosen node**: the move of its line, then its child (`chosen_child`). -/
private theorem chosen_case {g r : List ℕ} {x : σ} {rs : List Record} {ℓ e : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .chosen rs ℓ e))
    (hz : D.Legal root Lb (x, .chosen rs ℓ e))
    (hW : 16 * (2 * D.sz root B (.chosen rs ℓ e) + 1) ≤ W)
    (hn : 16 * (2 * D.sCall (.chosen rs ℓ e) + 1) + 1 + nRow rs ℓ ≤ nS)
    (hr : Small 16 (D.sz root B (.chosen rs ℓ e)) r)
    (hN : NodeRegs B (g.getD a.node 0) (D.sCall (.chosen rs ℓ e)) r)
    (h4 : r.getD 4 0 = Nums.cons ℓ (Nums.cons e (recEnc rs))) :
    P.Triple w W G nS (· = (g, r)) (chosenStep a B)
      (D.StepPost root Rb' a.node B g (x, .chosen rs ℓ e)) := by
  have hsc := D.sCall_le_sz root B (.chosen rs ℓ e)
  have hsC : D.sCall (.chosen rs ℓ e) = Nat.size ℓ + Nat.size e + Nat.size D.tokens + 4 := rfl
  have hg := hfit hR hz
  unfold chosenStep
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ hN₂ => ?_
  refine tRowCall hW hsc hdrop (vals := [ℓ, e]) (by simp [cleared, getD_write])
    (hrow.up hR hz) hg hr₂ hN₂ (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro g' v hm
  rcases hmv : (D.lineAt root rs ℓ e).bind (fun l => l.move.up l.port x) with _ | ⟨t, y⟩ <;>
    rw [hmv] at hm
  · obtain ⟨rfl, rfl⟩ := hm
    refine ⟨rfl, hg, by simp, fun hr₃ => Triple.ite_of_lt (by simp)
      (tNoStep hfit hR hz hW hr₃ ?_)⟩
    simpa [step] using hmv
  obtain ⟨hb', hnode, rfl⟩ := hm
  obtain ⟨l, hl, hup⟩ := Option.bind_eq_some_iff.mp hmv
  obtain ⟨c₀, -, hl₀⟩ := lineAt_eq_some.mp hl
  have ht : t + 1 < 2 ^ D.sCall (.chosen rs ℓ e) :=
    lt_of_le_len (U := D.tokens) (by have := (hv.down_up hl₀ hup).2; omega) (by omega)
  have hR' : EdgeR Rb' a.node (D.pk root B) g' (y, .chosen rs ℓ e) := ⟨hb', hnode ▸ hR.2⟩
  refine ⟨hnode, hfit hR' ⟨(hv.cursor_up hl₀ hup).mp hz.1, hz.2⟩,
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) hsc), fun hr₃ => Triple.ite_of_ge
      (by simp) (chosen_child hv hrow hB hdrop hcons hRbw hfit hz hW hn hl hup hR' hr₃ ?_
        (by simp [getD_write, h4]) (by simp [getD_write]) (by simp [getD_write])
        (by simp))⟩
  rw [hnode]
  exact hN₂.write (by omega) (by omega) (by omega) ht

include hv hrow hB hnth hdrop hcons hpair hRbw hfit in
/-- **The step at an arrived or finished node** with the top record `rc`: the final map and the
terminal test of its line, then the pop node of the record over the records behind it. -/
private theorem close_case {g r : List ℕ} {x : σ} {rs : List Record} {rc : Record} {k : Node}
    (hk : k = .arrived rs rc ∨ k = .done (rc :: rs)) (hR : EdgeR Rb' a.node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) (hW : 16 * (2 * D.sz root B k + 1) ≤ W)
    (hn : 16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow k ≤ nS) (hr : Small 16 (D.sz root B k) r)
    (hN : NodeRegs B (g.getD a.node 0) (D.sCall k) r)
    (h4 : r.getD 4 0 = Nums.cons rc.code (Nums.cons rc.term (Nums.cons rc.token (recEnc rs)))) :
    P.Triple w W G nS (· = (g, r)) (readRecord a (closeStep a B))
      (D.StepPost root Rb' a.node B g (x, k)) := by
  have hsc := D.sCall_le_sz root B k
  obtain ⟨hsC, hsz, hstepk, hneed, hbndk, hErs⟩ : D.sCall k = rc.bits + Nat.size D.tokens + 4 ∧
      D.sz root B k = Nat.size (D.pk root B k) + 16 * Nat.size (D.bnd root k) +
        4 * Nat.size B + 64 + rc.bits ∧
      D.step root (x, k) = D.close root rs rc x ∧ stepNeed nRow k = nRow rs rc.code ∧
      D.bnd root k = D.tokens + D.bndAt root rs rc.code ∧ recEnc rs ≤ D.pk root B k := by
    have := drop_enc_le_pk (D := D) (root := root) hB (k := k)
      (by rcases hk with rfl | rfl <;> simp) 4
    rcases hk with rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simpa [Node.nums, Nums.enc, recEnc, recNums] using this⟩
  have hbits : rc.bits = Nat.size rc.code + Nat.size rc.term + Nat.size rc.token := rfl
  have hg := hfit hR hz
  obtain ⟨c, hc, hcode, hterm, htok⟩ : ∃ c, D.row root rs = some c ∧ D.RecordOk c rc := by
    rcases hk with rfl | rfl
    · exact hz.2.2
    · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hz.2.2
      obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
      obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
      exact ⟨c, hc, hz.2.1.2 c hc⟩
  rw [hneed] at hn
  have hU : D.rowBnd c rc.code ≤ D.bnd root k := by simp [hbndk, bndAt, hc]
  simp only [rowBnd] at hU
  have htU := D.tokens_le_bnd root k
  have hpairU := pair_lt_len (U := D.bnd root k) (a := rc.term) (b := rc.token) (by omega)
    (by omega)
  unfold readRecord closeStep
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ hN₂ => tNth hW hnth hg hr₂ (i := 7) (by omega) fun hr₃ => ?_
  have e7 : Nums.nth 2 ((write (write r 5 rc.code) 6 rc.term).getD 4 0) = rc.token := by
    simp [getD_write, h4, Nums.nth_succ_cons, Nums.nth_zero_cons]
  rw [e7] at hr₃ ⊢
  refine tRowCall hW hsc hdrop (vals := [rc.code, rc.term]) (by simp [cleared, getD_write])
    (hrow.close hk hR hz) hg hr₃ (hN₂.write (by omega) (by omega) (by omega)
      (lt_of_size_le (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro g' v hm
  rcases hmv : (D.lineAt root rs rc.code rc.term).bind (fun l => (l.post x).filter l.fits) with
    _ | y <;> rw [hmv] at hm
  · obtain ⟨rfl, rfl⟩ := hm
    refine ⟨rfl, hg, by simp, fun hr₅ => Triple.ite_of_lt (by simp)
      (tNoStep hfit hR hz hW hr₅ ?_)⟩
    simpa [hstepk, close] using hmv
  obtain ⟨hb', hnode, rfl⟩ := hm
  obtain ⟨l, hl, hpf⟩ := Option.bind_eq_some_iff.mp hmv
  obtain ⟨c₀, -, hl₀⟩ := lineAt_eq_some.mp hl
  have hR' : EdgeR Rb' a.node (D.pk root B) g' (y, k) := ⟨hb', hnode ▸ hR.2⟩
  have hg' := hfit hR' ⟨(hv.cursor_post hl₀ (Option.filter_eq_some_iff.mp hpf).1).mp hz.1, hz.2⟩
  refine ⟨hnode, hg', lt_len_three (U := D.bnd root k) (by omega) (by omega),
    fun hr₅ => Triple.ite_of_ge (by simp) ?_⟩
  refine tDrop hW hdrop hg' hr₅ (i := 10) (by omega) fun hr₆ => ?_
  refine tPair hW hpair hg' hr₆ (by omega) ?_ fun hr₇ => ?_
  · simp only [getD_write, Nat.reduceEqDiff, ↓reduceIte]
    exact lt_of_le_of_lt (Nat.le_succ _) (lt_of_lt_of_le hpairU
      (Nat.pow_le_pow_right (by omega) (by omega)))
  exact tStepPop hv hcons hRbw hfit hz hW (rs := rs) (ℓ := rc.code) (m := rc.pack)
    (by simp [hstepk, close, hl, hpf]) hb' hg' hr₇ (by simp [No9, popIdxE, bigE, getD_write])
    (by simp [getD_write]) (by simp [getD_write, Record.pack]) (by simp [getD_write, h4])
    (by dsimp only; omega) hpairU hErs

include hv hB hnth hdrop hcons hRbw hfit in
/-- **The step at a pop node**: the next digit, the next group code, or the end of the row. The
cursor stays. -/
private theorem pop_case {g r : List ℕ} {x : σ} {rs : List Record} {ℓ n : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .pop rs ℓ n))
    (hz : D.Legal root Lb (x, .pop rs ℓ n)) (hW : 16 * (2 * D.sz root B (.pop rs ℓ n) + 1) ≤ W)
    (hr : Small 16 (D.sz root B (.pop rs ℓ n)) r)
    (hN : NodeRegs B (g.getD a.node 0) (D.sCall (.pop rs ℓ n)) r)
    (h4 : r.getD 4 0 = Nums.cons ℓ (Nums.cons n (recEnc rs))) :
    P.Triple w W G nS (· = (g, r)) (popStep a B)
      (D.StepPost root Rb' a.node B g (x, .pop rs ℓ n)) := by
  have hg := hfit hR hz
  have hsC : D.sCall (.pop rs ℓ n) = Nat.size ℓ + Nat.size n + Nat.size D.tokens + 4 := rfl
  have hsz : D.sz root B (.pop rs ℓ n) = Nat.size (D.pk root B (.pop rs ℓ n)) +
      16 * Nat.size (D.bnd root (.pop rs ℓ n)) + 4 * Nat.size B + 64 +
        (Nat.size ℓ + Nat.size n) := rfl
  obtain ⟨-, c, hc, hℓ, hn0, hnb⟩ := hz.2
  have hU : D.rowBnd c ℓ ≤ D.bnd root (.pop rs ℓ n) := by simp [bnd, bndAt, hc]
  simp only [rowBnd] at hU
  have htU := D.tokens_le_bnd root (.pop rs ℓ n)
  have hE : recEnc rs ≤ D.pk root B (.pop rs ℓ n) :=
    recEnc_le_pk (k := .pop rs ℓ n) hB
  have hnU : n < 2 ^ (2 * Nat.size (D.bnd root (.pop rs ℓ n)) + 3) :=
    lt_of_le_of_lt hnb (pair_lt_len (by omega) htU)
  unfold popStep
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ _ => tDrop hW hdrop hg hr₂ (i := 7) (by omega) fun hr₃ => ?_
  have e7 : Nums.drop 2 ((write (write r 5 ℓ) 6 n).getD 4 0) = recEnc rs := by
    simp [getD_write, h4]
  rw [e7] at hr₃ ⊢
  by_cases h2 : n < 2
  · obtain rfl : n = 1 := by omega
    refine Triple.ite_of_lt (by simp [getD_write]) ?_
    cases ℓ with
    | zero =>
      refine Triple.ite_of_lt (by simp [getD_write]) (tStep hv hcons hRbw hfit hz hW
        (k := .done rs) (by simp [step]) hR.1 hg hr₃ (by simp [No9, getD_write]) (by simp)
        (by simp) (by simpa [getD_write] using hE) ?_)
      rw [pk_eq (c := 2) (i := 4) (f := 1 - recEnc rs) (by simp) rfl rfl ?_]
      · simp [consAll, Node.nums, Nums.enc, recEnc]
      · cases rs with
        | nil => rfl
        | cons rc rs =>
          have := recEnc_eq_zero.not.mpr (List.cons_ne_nil rc rs)
          change 0 = _
          omega
    | succ ℓ =>
      exact Triple.ite_of_ge (by simp [getD_write]) (tStepPop hv hcons hRbw hfit hz hW
        (rs := rs) (ℓ := ℓ) (m := 1) (by simp [step]) hR.1 hg hr₃
        (by simp [No9, popIdxE, bigE, getD_write]) (by simp [getD_write]) rfl (by simp)
        (by dsimp only; omega) (Nat.one_lt_two_pow (by omega)) hE)
  · exact Triple.ite_of_ge (by simpa [getD_write] using show 2 ≤ n by omega)
      (tStepPop hv hcons hRbw hfit hz hW (rs := rs) (ℓ := ℓ) (m := n / 2)
        (by simp [step, show 2 ≤ n by omega]) hR.1 hg hr₃
        (by simp [No9, popIdxE, bigE, getD_write]) (by simp [getD_write])
        (by simp [getD_write]) (by simp) (by dsimp only; omega)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hnU) hE)

include hv hrow hB hcons hRbw hfit in
/-- **The step at a start**: the start test of its port, then the walk at the first group of the
root row. -/
private theorem start_case {g : List ℕ} {x : σ} {i : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .start i))
    (hz : D.Legal root Lb (x, .start i)) (hW : 16 * (2 * D.sz root B (.start i) + 1) ≤ W)
    (hn : 16 * (2 * D.sCall (.start i) + 1) + 1 + nRow [] 0 ≤ nS)
    (hr : Small 16 (D.sz root B (.start i)) (write [] 1 (D.pk root B (.start i)))) :
    P.Triple w W G nS (· = (g, write [] 1 (D.pk root B (.start i)))) (startStep a B)
      (D.StepPost root Rb' a.node B g (x, .start i)) := by
  unfold startStep
  have hsc := D.sCall_le_sz root B (.start i)
  have hsC : D.sCall (.start i) = Nat.size i + Nat.size D.tokens + 4 := rfl
  have hg := hfit hR hz
  have hi : i < D.ports := hz.2
  have hsz : D.sz root B (.start i) = Nat.size (D.pk root B (.start i)) +
      16 * Nat.size (D.bnd root (.start i)) + 4 * Nat.size B + 64 + Node.callBits (.start i) := rfl
  have hiU : i ≤ D.bnd root (.start i) := by simp only [bnd]; omega
  have hdiv : (Expr.div (.reg 1) (.const (2 * B * B))).eval
      (write [] 1 (D.pk root B (.start i))) = i := by
    simp only [Expr.eval, pk_start]
    rw [getD_write_self, show B * (B * (2 * i)) = i * (2 * B * B) by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hib : i < 2 ^ D.sCall (.start i) := lt_of_size_le (by omega)
  have hib' : i < 2 ^ D.sz root B (.start i) :=
    lt_of_lt_of_le hib (Nat.pow_le_pow_right (by omega) hsc)
  refine Triple.assign_seq_of_small (c := 16) hW hg hr (by omega) (by rw [hdiv]; exact hib')
    fun hr₁ => ?_
  rw [hdiv] at hr₁ ⊢
  refine Triple.assign_seq_of_small (c := 16) hW hg hr₁ (i := 1) (by omega) (by simp) fun _ => ?_
  have hr₂ : Small 16 (D.sCall (.start i))
      (write (write (write [] 1 (D.pk root B (.start i))) 2 i) 1 ((Expr.const 0).eval
        (write (write [] 1 (D.pk root B (.start i))) 2 i))) := by
    have e : write (write (write [] 1 (D.pk root B (.start i))) 2 i) 1 ((Expr.const 0).eval
        (write (write [] 1 (D.pk root B (.start i))) 2 i)) = [0, 0, i] := by simp [write]
    refine ⟨by rw [e]; simp, fun v hv => ?_⟩
    rw [e] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact Nat.two_pow_pos _ | exact hib
  refine tCallC hW hsc (vals := [i]) (by simp [getD_write]) (hrow.admits hR.1 hz.1 hz.2 hg) hg
    hr₂ (by omega) (by omega) ?_
  rintro g' v ⟨rfl, rfl⟩
  refine ⟨hg, lt_len_three (U := D.bnd root (.start i)) (by cases D.admits x i <;> simp)
    (by omega), fun hr₃ => ?_⟩
  cases hadm : D.admits x i <;> rw [hadm] at hr₃
  · exact Triple.ite_of_lt (by simp) (tNoStep hfit hR hz hW hr₃ (by simp [step, hadm]))
  refine Triple.ite_of_ge (by simp) (tStep hv hcons hRbw hfit hz hW (k := .walk [] 0 i)
    (by simp [step, hadm]) hR.1 hg hr₃ (by simp [No9, getD_write]) ?_ (by simp) (by simp) ?_)
  · simp [getD_write]
    omega
  · rw [pk_eq (k := .walk [] 0 i) (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
    simp [getD_write, consAll, Node.nums, Nums.enc, recNums]

include hv hrow hB hnth hdrop hcons hpair hRbw hfit in
/-- **The step procedure** makes the step of the descent tour: from a legal state stored in the
global registers, with local registers and a need that fit at its node, it ends as
`PositionDescent.StepPost` says. -/
theorem step_triple {g : List ℕ} {z : σ × Node} (hR : EdgeR Rb' a.node (D.pk root B) g z)
    (hz : D.Legal root Lb z) (hW : 16 * (2 * D.sz root B z.2 + 1) ≤ W)
    (hn : 16 * (2 * D.sCall z.2 + 1) + 1 + stepNeed nRow z.2 ≤ nS) :
    P.Triple w W G nS (· = (g, [])) (stepBody a B) (D.StepPost root Rb' a.node B g z) := by
  obtain ⟨x, k⟩ := z
  simp only at hW hn
  have hg := hfit hR hz
  have hpk : D.pk root B k < 2 ^ D.sz root B k := lt_of_size_le (by simp only [sz]; omega)
  unfold stepBody
  refine Triple.load_seq_of_small (c := 16) hW hg (s := D.sz root B k) ⟨by simp, by simp⟩
    (i := 1) (by omega) (by rw [hR.2]; exact hpk) fun hr => ?_
  rw [hR.2] at hr ⊢
  by_cases hs : ∃ i, k = .start i
  · obtain ⟨i, rfl⟩ := hs
    exact Triple.ite_of_lt (by simp [pk_start_mod])
      (start_case hv hrow hB hcons hRbw hfit hR hz hW hn hr)
  push Not at hs
  obtain ⟨hmod, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hs
  refine Triple.ite_of_ge (by simp only [Expr.eval, getD_write_self, hmod]; omega) ?_
  refine Triple.assign_seq_of_small (c := 16) hW hg hr (i := 2) (by omega) (by
    simp only [Expr.eval, getD_write_self, hdiv]
    exact lt_of_le_of_lt (enc_le_pk hB hs) hpk) fun hr₂ => ?_
  simp only [Expr.eval, getD_write_self, hdiv] at hr₂ ⊢
  refine tNth hW hnth hg hr₂ (i := 3) (by omega) fun hr₃ =>
    tDrop hW hdrop hg hr₃ (i := 4) (by omega) fun hr₄ => ?_
  simp only [getD_write, Nat.reduceEqDiff, ↓reduceIte] at hr₄ ⊢
  have hN := nodeRegs_init (D := D) (root := root) hB hs hR.2 (s := D.sCall k) (l := [])
    (by simp [sCall]) fun _ => by simp
  cases k with
  | start i => exact absurd rfl (hs i)
  | walk rs ℓ o =>
    refine Triple.ite_of_lt ?_ (Triple.ite_of_ge ?_
      (walk_case hv hrow hB hnth hdrop hcons hRbw hfit hR hz hW hn hr₄ hN ?_)) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | chosen rs ℓ e =>
    refine Triple.ite_of_ge ?_ (Triple.ite_of_lt ?_
      (chosen_case hv hrow hB hnth hdrop hcons hRbw hfit hR hz hW hn hr₄ hN ?_)) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | arrived rs rc =>
    refine Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_lt ?_
      (close_case hv hrow hB hnth hdrop hcons hpair hRbw hfit (Or.inl rfl) hR hz hW hn hr₄ hN
        ?_))) <;> simp [getD_write, Node.nums, Nums.enc, recEnc]
  | done rs =>
    refine Triple.ite_of_ge (by simp [getD_write, Node.nums, Nums.enc])
      (Triple.ite_of_ge (by simp [getD_write, Node.nums, Nums.enc])
        (Triple.ite_of_ge (by simp [getD_write, Node.nums, Nums.enc])
          (Triple.ite_of_lt (by simp [getD_write, Node.nums, Nums.enc]) ?_)))
    cases rs with
    | nil =>
      exact Triple.ite_of_lt (by simp [Node.nums, Nums.enc, recNums])
        (tNoStep hfit hR hz hW hr₄ rfl)
    | cons rc rs =>
      refine Triple.ite_of_ge ?_ (close_case hv hrow hB hnth hdrop hcons hpair hRbw hfit
        (Or.inr rfl) hR hz hW hn hr₄ hN ?_)
      · simp only [Expr.eval, getD_write, ↓reduceIte, Node.nums, Nums.enc,
          recNums, Nums.drop_succ_cons, Nums.drop_zero]
        exact Nums.cons_pos_lt _ _
      · simp [Node.nums, Nums.enc, recEnc, recNums]
  | pop rs ℓ n =>
    refine Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_
      (Triple.ite_of_lt ?_ (pop_case hv hB hnth hdrop hcons hRbw hfit hR hz hW hr₄ hN ?_))))) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]

end Step

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
