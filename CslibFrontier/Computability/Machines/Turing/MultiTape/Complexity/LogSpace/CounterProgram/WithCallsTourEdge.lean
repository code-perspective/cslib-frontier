/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The edge procedure of a predecessor tour

The search of a predecessor tour as a procedure (`Turing.CounterProgram.WithCalls.Tour.moveBody`)
asks one *edge* procedure for every step, predecessor, and fact of the node in the global
registers (`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`). This file builds that procedure from
two procedures that only make a step and a predecessor step. The node lives in one global
register, packed (`Turing.CounterProgram.WithCalls.Tour.pack`) as its small facts — the code of
its candidates, its index, finality and port, each below a radix `B` — in front of an encoding
`enc` of the node. So the facts are read by division and remainder, a start or the sink is added
by one store, and the node is removed by storing `0`; the shared part lives elsewhere in the
global registers (`Rb'`) and is not touched.

The edge procedure waits only while the step or predecessor procedure runs, with its two
arguments as local registers, so its budget is that of the two procedures plus a constant.

## Main definitions

* `Turing.CounterProgram.WithCalls.Tour.pack`: the value of the node register.
* `Turing.CounterProgram.WithCalls.Tour.edgeBody`: the edge procedure.
* `Turing.CounterProgram.WithCalls.Tour.StepHyp`: the hypotheses on the step and predecessor
  procedures.
* `Turing.CounterProgram.WithCalls.Tour.edgeSpec`: the specification of the edge procedure.

## Main results

* `Turing.CounterProgram.WithCalls.Tour.edgeHyp`: the edge procedure meets
  `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls.Tour

open MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

private theorem eval_reg_zero (a : ℕ) (r : List ℕ) : (Expr.reg 0).eval (a :: r) = a := rfl
private theorem eval_reg_one (a b : ℕ) (r : List ℕ) : (Expr.reg 1).eval (a :: b :: r) = b := rfl
private theorem eval_reg_two (a b c : ℕ) (r : List ℕ) :
    (Expr.reg 2).eval (a :: b :: c :: r) = c := rfl

attribute [local simp] eval_reg_zero eval_reg_one eval_reg_two

variable {σ κ : Type}

/-- The numbers that the edge procedure uses: the step procedure, the predecessor procedure and
the global register of the node. -/
structure EdgeIdx where
  /-- The step procedure, without arguments. -/
  step : ℕ
  /-- The predecessor procedure, on the number of the candidate. -/
  pre : ℕ
  /-- The global register of the node. -/
  node : ℕ

/-- The value of the node register: the code of the candidates (`0` at a mark, else one more
than their number), the index, finality and port in front of the encoding `enc`, with radix
`B` for the code, the index and the port. -/
def pack (t : Tour σ κ) (port enc : κ → ℕ) (B : ℕ) (k : κ) : ℕ :=
  (if t.mark k then 0 else t.nc k + 1) +
    B * (t.idx k + B * ((t.final k).toNat + 2 * (port k + B * enc k)))

/-- The global registers hold the shared part as `Rb'` and the packed node in register `node`. -/
def EdgeR (Rb' : List ℕ → σ → Prop) (node : ℕ) (pk : κ → ℕ) (g : List ℕ) (z : σ × κ) : Prop :=
  Rb' g z.1 ∧ g.getD node 0 = pk z.2

/-- The global registers hold the shared part as `Rb'` and no node. -/
def EdgeRb (Rb' : List ℕ → σ → Prop) (node : ℕ) (g : List ℕ) (x : σ) : Prop :=
  Rb' g x ∧ g.getD node 0 = 0

/-- The edge procedure: on the arguments `[k, i]`, kinds `0` and `1` call the step and the
predecessor procedure, kinds `2` to `5` read a fact of the node, kinds `6` and `7` store the
start `eStart` or the sink `sinkVal`, and other kinds remove the node. -/
def edgeBody (a : EdgeIdx) (B : ℕ) (eStart : Expr) (sinkVal : ℕ) : Stmt :=
  .ite (.reg 0) (.const 2)
    (.ite (.reg 0) (.const 1) (.call 0 a.step []) (.call 0 a.pre [.reg 1]))
    (.ite (.reg 0) (.const 6)
      (.seq (.load 2 a.node)
        (.ite (.reg 0) (.const 3) (.assign 0 (.mod (.reg 2) (.const B)))
          (.ite (.reg 0) (.const 4) (.assign 0 (.mod (.div (.reg 2) (.const B)) (.const B)))
            (.ite (.reg 0) (.const 5)
              (.assign 0 (.mod (.div (.div (.reg 2) (.const B)) (.const B)) (.const 2)))
              (.assign 0 (.mod (.div (.div (.div (.reg 2) (.const B)) (.const B)) (.const 2))
                (.const B)))))))
      (.seq
        (.ite (.reg 0) (.const 7) (.store a.node eStart)
          (.ite (.reg 0) (.const 8) (.store a.node (.const sinkVal)) (.store a.node (.const 0))))
        (.assign 0 (.const 0))))

/-- The hypotheses on the step procedure `a.step` and the predecessor procedure `a.pre`: at every
legal state they meet their specification `S` within the budget `nS`, and make the step and the
predecessor step of `Turing.CounterProgram.WithCalls.Tour.EdgeOK`. -/
structure StepHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (t : Tour σ κ)
    (L : σ × κ → Prop) (R : List ℕ → σ × κ → Prop) (Rb : List ℕ → σ → Prop) (start : ℕ → κ)
    (sink : κ) (port : κ → ℕ) (a : EdgeIdx) (nS : ℕ) : Prop where
  step {g : List ℕ} {z : σ × κ} : R g z → L z →
    S.HoldsAt P w W G a.step g [] ∧ S.pre a.step g [] ∧ S.need a.step g [] ≤ nS
  pre {g : List ℕ} {z : σ × κ} {i : ℕ} : R g z → L z → i < t.nc z.2 →
    S.HoldsAt P w W G a.pre g [i] ∧ S.pre a.pre g [i] ∧ S.need a.pre g [i] ≤ nS
  step_post {g g' : List ℕ} {v : ℕ} : S.post a.step g [] g' v →
    EdgeOK t R Rb start sink port 0 0 g g' v
  pre_post {g g' : List ℕ} {i v : ℕ} : S.post a.pre g [i] g' v →
    EdgeOK t R Rb start sink port 1 i g g' v

/-- The specification of the edge procedure: on `[k, i]` at a legal state or shared part, as
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` asks, it ends as
`Turing.CounterProgram.WithCalls.Tour.EdgeOK` says, within the budget `nE`. -/
def edgeSpec (t : Tour σ κ) (L : σ × κ → Prop) (Lb : σ → Prop) (R : List ℕ → σ × κ → Prop)
    (Rb : List ℕ → σ → Prop) (start : ℕ → κ) (sink : κ) (port : κ → ℕ) (K nE : ℕ) : Spec where
  pre _ g args := ∃ k i, args = [k, i] ∧
    ((∃ z, R g z ∧ L z ∧ (k ≤ 5 ∨ k = 8) ∧ (k = 1 → i < t.nc z.2) ∧ i ≤ t.nc z.2) ∨
      ∃ x, Rb g x ∧ Lb x ∧ (k = 6 ∧ i < K ∨ k = 7 ∧ i = 0))
  post _ g args g' v := EdgeOK t R Rb start sink port (args.getD 0 0) (args.getD 1 0) g g' v
  need _ _ _ := nE

theorem pack_mod {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) :
    pack t port enc B k % B = if t.mark k then 0 else t.nc k + 1 := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem pack_div {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) :
    pack t port enc B k / B = t.idx k + B * ((t.final k).toNat + 2 * (port k + B * enc k)) := by
  rw [pack, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

theorem pack_idx {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) (hi : t.idx k < B) :
    pack t port enc B k / B % B = t.idx k := by
  rw [pack_div hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem pack_div_div {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) (hi : t.idx k < B) :
    pack t port enc B k / B / B = (t.final k).toNat + 2 * (port k + B * enc k) := by
  rw [pack_div hc, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

theorem pack_final {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) (hi : t.idx k < B) :
    pack t port enc B k / B / B % 2 = (t.final k).toNat := by
  rw [pack_div_div hc hi, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by cases t.final k <;> simp)]

theorem pack_port {t : Tour σ κ} {port enc : κ → ℕ} {B : ℕ} {k : κ}
    (hc : (if t.mark k then 0 else t.nc k + 1) < B) (hi : t.idx k < B) (hp : port k < B) :
    pack t port enc B k / B / B / 2 % B = port k := by
  rw [pack_div_div hc hi, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by cases t.final k <;> simp), zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hp]

private theorem width_three {a b c a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    width [a, b, c] ≤ width [a', b', c] := by
  have := length_encNat_mono ha
  have := length_encNat_mono hb
  simp only [width_cons, width_nil]
  omega

private theorem width_two {a b a' b' c : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    width [a, b] ≤ width [a', b', c] := by
  have := length_encNat_mono ha
  have := length_encNat_mono hb
  simp only [width_cons, width_nil]
  omega

section Edge

variable {SS : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {t : Tour σ κ}
  {L : σ × κ → Prop} {Lb : σ → Prop} {Rb' : List ℕ → σ → Prop} {start : ℕ → κ} {sink : κ}
  {port enc : κ → ℕ} {K Nc h B nS sinkVal : ℕ} {a : EdgeIdx} {eStart : Expr}
  (hT : t.Hyp L Lb start sink port K Nc h)
  (hS : StepHyp SS P w W G t L (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start
    sink port a nS)
  (hB : Nc + 1 < B) (hport : ∀ {z}, L z → port z.2 < B)
  (hstart : ∀ i < K, eStart.eval [6, i] = pack t port enc B (start i))
  (hsink : sinkVal = pack t port enc B sink)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (pack t port enc B) g z → L z → width g ≤ G)
  (hfitb : ∀ {g x}, EdgeRb Rb' a.node g x → Lb x → width g ≤ G)
  (hRu : ∀ {g z z'}, EdgeR Rb' a.node (pack t port enc B) g z →
    EdgeR Rb' a.node (pack t port enc B) g z' → z.2 = z'.2)
  (hW : ∀ {z}, L z → width [B + K + 8, B + K + 8, pack t port enc B z.2] ≤ W)
include hT hB hport in
/-- The code, index and port of a legal node are below the radix. -/
private theorem small_of_legal {z : σ × κ} (hz : L z) :
    (if t.mark z.2 then 0 else t.nc z.2 + 1) < B ∧ t.idx z.2 < B ∧ port z.2 < B := by
  have := hT.nc_le hz
  have := hT.idx_le hz
  refine ⟨?_, by omega, hport hz⟩
  split <;> omega

include hfit hW in
/-- A call of the step or predecessor procedure `pr` from a legal state ends as its
postcondition says, if its result `o` is legal. -/
private theorem edge_call {g : List ℕ} {z : σ × κ} {k i pr : ℕ} {args : List Expr}
    {o : Option (σ × κ)} (hR : EdgeR Rb' a.node (pack t port enc B) g z) (hz : L z)
    (hk : k ≤ 1) (hiV : i ≤ B + K + 8)
    (hH : SS.HoldsAt P w W G pr g (args.map (·.eval [k, i])))
    (hpS : SS.pre pr g (args.map (·.eval [k, i])))
    (hn : SS.need pr g (args.map (·.eval [k, i])) ≤ nS) (hlo : ∀ y, o = some y → L y)
    (hok : ∀ g' v, SS.post pr g (args.map (·.eval [k, i])) g' v →
      EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port k i
        g g' v ∧
      o.elim (g' = g ∧ v = 0) fun y => EdgeR Rb' a.node (pack t port enc B) g' y ∧ v = 1) :
    P.Triple w W G (width [B + K + 8, B + K + 8] + 1 + nS) (· = (g, [k, i])) (.call 0 pr args)
      fun y => EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink
        port k i g y.1 (y.2.getD 0 0) := by
  have hWz := hW hz
  have hw : width [k, i] ≤ width [B + K + 8, B + K + 8] := by
    have := length_encNat_mono (show k ≤ B + K + 8 by omega)
    have := length_encNat_mono hiV
    simp only [width_cons, width_nil]
    omega
  refine Spec.call_of_holdsAt (S := SS) fun g₀ r₀ h₀ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
  refine ⟨⟨hfit hR hz, (width_two (by omega) hiV).trans hWz⟩, hH, hpS, by omega,
    fun g' v hpost => ?_⟩
  obtain ⟨hok', hz'⟩ := hok g' v hpost
  rcases o with _ | y
  · exact ⟨⟨hz'.1 ▸ hfit hR hz, (width_two (hz'.2.le.trans (by omega)) hiV).trans hWz⟩, hok'⟩
  · exact ⟨⟨hfit hz'.1 (hlo y rfl), (width_two (hz'.2.le.trans (by omega)) hiV).trans hWz⟩,
      hok'⟩

/-- The edge procedure clears its value after a store. -/
private theorem assign_zero {g g' : List ℕ} {k i n : ℕ} (hg : width g' ≤ G)
    (hk : width [k, i] ≤ W) (h0 : width [0, i] ≤ W)
    (hok : EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port k i
      g g' 0) :
    P.Triple w W G n (· = (g', [k, i])) (.assign 0 (.const 0)) fun y =>
      EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port k i g
        y.1 (y.2.getD 0 0) :=
  Triple.assign fun g₀ r₀ h₀ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨⟨hg, hk⟩, ⟨hg, h0⟩, hok⟩

include hT hB hport hfit hRu hW in
/-- The edge procedure at kinds `2` to `5` reads a fact of the node. -/
private theorem edge_read {g : List ℕ} {z : σ × κ} {k i : ℕ}
    (hR : EdgeR Rb' a.node (pack t port enc B) g z) (hz : L z) (hiV : i ≤ B + K + 8)
    (hk : 2 ≤ k ∧ k ≤ 5) :
    P.Triple w W G (width [B + K + 8, B + K + 8] + 1 + nS) (· = (g, [k, i]))
      (edgeBody a B eStart sinkVal) fun y =>
        EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port k i
          g y.1 (y.2.getD 0 0) := by
  set pk := pack t port enc B
  have hWz := hW hz
  obtain ⟨hc, hidx, hpt⟩ := small_of_legal hT hB hport hz
  have hp : (g.getD a.node 0) = pk z.2 := hR.2
  refine Triple.ite_of_ge (by simp; omega) (Triple.ite_of_lt (by simp; omega) ?_)
  refine Triple.seq (Triple.load (post := (· = (g, [k, i, pk z.2]))) fun g₀ r₀ h₀ => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    refine ⟨⟨hfit hR hz, (width_two (by omega) hiV).trans hWz⟩, ⟨hfit hR hz, ?_⟩, ?_⟩
    · change width [k, i, g₀.getD a.node 0] ≤ W
      rw [hp]
      exact (width_three (by omega) hiV).trans hWz
    · change (g₀, [k, i, g₀.getD a.node 0]) = _
      rw [hp]
  have hassign : ∀ (e : Expr) (val : ℕ), e.eval [k, i, pk z.2] = val → val ≤ B + K + 8 →
      EdgeOK t (EdgeR Rb' a.node pk) (EdgeRb Rb' a.node) start sink port k i g g val →
      P.Triple w W G (width [B + K + 8, B + K + 8] + 1 + nS) (· = (g, [k, i, pk z.2]))
        (.assign 0 e) fun y => EdgeOK t (EdgeR Rb' a.node pk) (EdgeRb Rb' a.node) start sink port
          k i g y.1 (y.2.getD 0 0) := fun e val he hv hok => Triple.assign fun g₀ r₀ h₀ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨⟨hfit hR hz, (width_three (by omega) hiV).trans hWz⟩,
      ⟨hfit hR hz, he ▸ (width_three hv hiV).trans hWz⟩, he ▸ hok⟩
  have hsame : ∀ z', EdgeR Rb' a.node pk g z' → z'.2 = z.2 := fun z' hR' => hRu hR' hR
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl
  · exact Triple.ite_of_lt (by simp) (hassign _ _ (pack_mod hc) (by omega)
      fun z' hR' => ⟨rfl, by rw [hsame z' hR']⟩)
  · exact Triple.ite_of_ge (by simp) (Triple.ite_of_lt (by simp)
      (hassign _ _ (pack_idx hc hidx) (by omega) fun z' hR' => ⟨rfl, by rw [hsame z' hR']⟩))
  · exact Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp) (Triple.ite_of_lt (by simp)
      (hassign _ _ (pack_final hc hidx) (by have := Bool.toNat_le (t.final z.2); omega)
        fun z' hR' => ⟨rfl, by rw [hsame z' hR']⟩)))
  · exact Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp)
      (hassign _ _ (pack_port hc hidx hpt) (by omega)
        fun z' hR' => ⟨rfl, by rw [hsame z' hR']⟩)))

include hT hS hB hport hstart hsink hRbw hfit hfitb hRu hW in
/-- **The edge procedure.** On the arguments `[k, i]` that
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` admits, the body ends as
`Turing.CounterProgram.WithCalls.Tour.EdgeOK` says, within the budget of the step and the
predecessor procedure plus its two arguments. -/
theorem edge_triple {g : List ℕ} {k i : ℕ}
    (hpre : (edgeSpec t L Lb (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start
      sink port K (width [B + K + 8, B + K + 8] + 1 + nS)).pre 0 g [k, i]) :
    P.Triple w W G (width [B + K + 8, B + K + 8] + 1 + nS) (· = (g, [k, i]))
      (edgeBody a B eStart sinkVal) fun y =>
        EdgeOK t (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port k i
          g y.1 (y.2.getD 0 0) := by
  obtain ⟨k', i', hargs, hcase⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  rcases hcase with ⟨z, hR, hz, hk, hk1, hiz⟩ | ⟨x, hRb, hx, ⟨rfl, hi⟩ | ⟨rfl, rfl⟩⟩
  · have hiV : i ≤ B + K + 8 := (hiz.trans (hT.nc_le hz)).trans (by omega)
    have hWz := hW hz
    rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ 5) ∨ k = 8 by omega) with rfl | rfl | hk25 | rfl
    · obtain ⟨hH, hpS, hn⟩ := hS.step hR hz
      exact Triple.ite_of_lt (by simp) (Triple.ite_of_lt (by simp) (edge_call hfit hW hR hz
        (by omega) hiV hH hpS hn (fun _ => hT.sound.step_legal hz) fun _ _ hp =>
          ⟨hS.step_post hp, hS.step_post hp z hR⟩))
    · obtain ⟨hH, hpS, hn⟩ := hS.pre hR hz (hk1 rfl)
      exact Triple.ite_of_lt (by simp) (Triple.ite_of_ge (by simp) (edge_call hfit hW hR hz
        le_rfl hiV hH hpS hn (fun _ => hT.sound.pre_legal hz (hk1 rfl)) fun _ _ hp =>
          ⟨hS.pre_post hp, hS.pre_post hp z hR⟩))
    · exact edge_read hT hB hport hfit hRu hW hR hz hiV hk25
    · have hRb' : EdgeRb Rb' a.node (write g a.node 0) z.1 := ⟨hRbw hR.1, by simp [getD_write]⟩
      have hg' := hfitb hRb' (hT.base hz)
      refine Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp) (Triple.seq
        (Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp)
          (Triple.store (post := (· = (write g a.node 0, [8, i]))) fun g₀ r₀ h₀ => ?_)))
        (assign_zero hg' ((width_two (by omega) hiV).trans hWz)
          ((width_two (by simp) hiV).trans hWz) fun z' hR' =>
          ⟨⟨hRbw hR'.1, by simp [getD_write]⟩, rfl⟩)))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
      exact ⟨⟨hfit hR hz, (width_two (by omega) hiV).trans hWz⟩,
        ⟨hg', (width_two (by omega) hiV).trans hWz⟩, rfl⟩
  · have hz := hT.start_legal hx hi
    have hWz := hW hz
    have hR' : EdgeR Rb' a.node (pack t port enc B) (write g a.node (eStart.eval [6, i]))
        (x, start i) := ⟨hRbw hRb.1, by simp [getD_write, hstart i hi]⟩
    refine Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp) (Triple.seq
      (Triple.ite_of_lt (by simp)
        (Triple.store (post := (· = (write g a.node (eStart.eval [6, i]), [6, i])))
          fun g₀ r₀ h₀ => ?_))
      (assign_zero (hfit hR' hz) ((width_two (by omega) (by omega)).trans hWz)
        ((width_two (by simp) (by omega)).trans hWz) fun x' hx' => ⟨⟨hRbw hx'.1, hR'.2⟩, rfl⟩)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨⟨hfitb hRb hx, (width_two (by omega) (by omega)).trans hWz⟩,
      ⟨hfit hR' hz, (width_two (by omega) (by omega)).trans hWz⟩, rfl⟩
  · have hz := hT.sink_legal hx
    have hWz := hW hz
    have hR' : EdgeR Rb' a.node (pack t port enc B) (write g a.node sinkVal) (x, sink) :=
      ⟨hRbw hRb.1, by simp [getD_write, hsink]⟩
    refine Triple.ite_of_ge (by simp) (Triple.ite_of_ge (by simp) (Triple.seq
      (Triple.ite_of_ge (by simp) (Triple.ite_of_lt (by simp)
        (Triple.store (post := (· = (write g a.node sinkVal, [7, 0]))) fun g₀ r₀ h₀ => ?_)))
      (assign_zero (hfit hR' hz) ((width_two (by omega) (Nat.zero_le _)).trans hWz)
        ((width_two (by simp) (Nat.zero_le _)).trans hWz)
        fun x' hx' => ⟨⟨hRbw hx'.1, hR'.2⟩, rfl⟩)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨⟨hfitb hRb hx, (width_two (by omega) (Nat.zero_le _)).trans hWz⟩,
      ⟨hfit hR' hz, (width_two (by omega) (Nat.zero_le _)).trans hWz⟩, rfl⟩

include hT hS hB hport hstart hsink hRbw hfit hfitb hRu hW in
/-- **The edge procedure meets `EdgeHyp`.** In every program that has `edgeBody` at `E`, and step
and predecessor procedures that meet `Turing.CounterProgram.WithCalls.Tour.StepHyp` within `nS`,
procedure `E` meets `Turing.CounterProgram.WithCalls.Tour.EdgeHyp` for the node packed in the
global register `a.node`, within the budget of the two procedures plus that of its two
arguments. -/
theorem edgeHyp {E : ℕ} (hb : P.body E = edgeBody a B eStart sinkVal) :
    EdgeHyp (edgeSpec t L Lb (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start
      sink port K (width [B + K + 8, B + K + 8] + 1 + nS)) P w W G t L Lb
      (EdgeR Rb' a.node (pack t port enc B)) (EdgeRb Rb' a.node) start sink port K E
      (width [B + K + 8, B + K + 8] + 1 + nS) where
  holds _ _ := fun hpre => by
    obtain ⟨k, i, rfl, -⟩ := id hpre
    rw [hb]
    exact edge_triple hT hS hB hport hstart hsink hRbw hfit hfitb hRu hW hpre
  pre hR hz hk hk1 hi := ⟨_, _, rfl, .inl ⟨_, hR, hz, hk, hk1, hi⟩⟩
  pre_base hRb hx hk := ⟨_, _, rfl, .inr ⟨_, hRb, hx, hk⟩⟩
  need _ _ := le_rfl
  post h := h
  fits := hfit
  fits_base := hfitb

end Edge

/-! ### A layout of the global registers -/

section Layout

/-- The global registers have the fixed length `Lg`, hold the cursor `x` in register `cur` and
`0` in the scratch registers `Z`. With `EdgeRb` the node register is `0` too. -/
def LayoutRb (Lg cur : ℕ) (Z : ℕ → Prop) (g : List ℕ) (x : ℕ) : Prop :=
  g.length = Lg ∧ g.getD cur 0 = x ∧ ∀ j, Z j → g.getD j 0 = 0

variable {Lg cur node : ℕ} {Z : ℕ → Prop}

/-- Storing in the node register keeps the cursor and the scratch registers. -/
theorem LayoutRb.write_node {g : List ℕ} {x v : ℕ} (h : LayoutRb Lg cur Z g x)
    (hn : node < Lg) (hc : node ≠ cur) (hz : ¬ Z node) :
    LayoutRb Lg cur Z (write g node v) x := by
  refine ⟨by rw [length_write_of_lt (h.1 ▸ hn), h.1], ?_, fun j hj => ?_⟩
  · rw [getD_write_ne (Ne.symm hc), h.2.1]
  · rw [getD_write_ne (fun e => hz (by rw [← e]; exact hj)), h.2.2 j hj]

/-- The cursor of the layout is unique. -/
theorem LayoutRb.unique {g : List ℕ} {x x' : ℕ} (h : LayoutRb Lg cur Z g x)
    (h' : LayoutRb Lg cur Z g x') : x = x' :=
  h.2.1.symm.trans h'.2.1

theorem EdgeRb.unique {g : List ℕ} {x x' : ℕ} (h : EdgeRb (LayoutRb Lg cur Z) node g x)
    (h' : EdgeRb (LayoutRb Lg cur Z) node g x') : x = x' :=
  h.1.unique h'.1

/-- With a unique shared part and an injective packing, the state in the global registers is
unique; `LayoutRb.unique` gives the uniqueness of the layout. -/
theorem EdgeR.unique {Rb' : List ℕ → σ → Prop} {pk : κ → ℕ} {g : List ℕ}
    (hu : ∀ {x x'}, Rb' g x → Rb' g x' → x = x') (hpk : Function.Injective pk) {z z' : σ × κ}
    (h : EdgeR Rb' node pk g z) (h' : EdgeR Rb' node pk g z') : z = z' :=
  Prod.ext (hu h.1 h'.1) (hpk (h.2.symm.trans h'.2))

/-- **The layout determines the global registers**: two global registers in the layout with the
same cursor that agree outside the registers `St` that some procedure stores are equal, if
`St` holds only the cursor, the node and scratch registers. -/
theorem EdgeRb.eq_of_agree {St : ℕ → Prop} (hSt : ∀ j, St j → j = cur ∨ j = node ∨ Z j)
    {g g' : List ℕ} {x : ℕ} (h : EdgeRb (LayoutRb Lg cur Z) node g x)
    (h' : EdgeRb (LayoutRb Lg cur Z) node g' x)
    (hag : ∀ j, ¬ St j → g.getD j 0 = g'.getD j 0) : g = g' := by
  refine Cslib.ForMathlib.List.ext_getD 0 (h.1.1.trans h'.1.1.symm) fun j _ => ?_
  by_cases hj : St j
  · rcases hSt j hj with rfl | rfl | hz
    · rw [h.1.2.1, h'.1.2.1]
    · rw [h.2, h'.2]
    · rw [h.1.2.2 j hz, h'.1.2.2 j hz]
  · exact hag j hj

end Layout

end Turing.CounterProgram.WithCalls.Tour
