/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLemmas
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSplit
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.UpdateSimp

/-!
# Universal State Reconstruction and Step Drivers for `hComMulProtocol`

This module defines the corruption-set-parametric real-state reconstruction `mkRealState` (backed
by `MulEff`, `splitHCom`, and `splitOT`) and its congruence lemma `mkRealState_congr`, concise
`simEval` and `realOuterEval` reduction lemmas, exact and budgeted kernel step drivers
(`KernelStepEq`, `BudgetedKernelStep`, and `budgetedKernelStep_*`), shared budget-drop arithmetic
helpers, and the universal intertwining theorems for:

* initialization (`mkKernel_init`),
* subroutine `0` (`fHComAnd`: `closeEval_sim_sub0`, `mkKernel_step_sub0`),
* honest and corrupt party-port inputs (`mkKernel_step_inl`, `mkKernel_step_inr_inl`), and
* non-lazy subroutine `1` (`fotFixedLen.multiSession`) transitions (`splitOT_*`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Effective coin bundle and universal `mkRealState` -/

/-- Effective per-session secret bits used to reconstruct `HComMulRealState` from `(sS, sF, ω)`. -/
@[ext]
structure MulEff : Type where
  /-- Effective party-`0` Beaver mask bit `R` per multiplication session. -/
  r : ℕ → Bool := fun _ => false
  /-- Effective party-`0` consistency-check mask bits `r_t^{(j)}`. -/
  mR : ℕ → ℕ → ℕ → Bool := fun _ _ _ => false
  /-- Effective party-`0` OT pad bits `u_t^{(j)}`. -/
  mU : ℕ → ℕ → ℕ → Bool := fun _ _ _ => false
  /-- Effective party-`1` OT choice bits `c^{(j)}`. -/
  c : ℕ → ℕ → Bool := fun _ _ => false
  /-- Effective party-`1` received OT output bits `v_t^{(j)}`. -/
  rV : ℕ → ℕ → ℕ → Bool := fun _ _ _ => false

/-- Length-`2K` list of effective party-`0` check masks `r_t^{(j)}`. -/
@[expose] def MulEff.rList (e : MulEff) (κ mId j : ℕ) : List Bool :=
  List.ofFn fun t : Fin (2 * mulCheckReps κ) => e.mR mId j t.val

/-- Length-`L` list of effective party-`0` OT `0`-message pad bits `u_t^{(j)}`. -/
@[expose] def MulEff.uList (e : MulEff) (κ mId j : ℕ) : List Bool :=
  List.ofFn fun t : Fin (mulOTLen κ) => e.mU mId j t.val

/-- Length-`L` list of effective party-`0` OT `1`-message bits `u^{(j)} ⊕ (R :: r^{(j)})`. -/
@[expose] def MulEff.m1List (e : MulEff) (κ mId j : ℕ) : List Bool :=
  List.zipWith (· ^^ ·) (e.uList κ mId j) (e.r mId :: e.rList κ mId j)

/-- Length-`L` list of effective party-`1` received OT bits `v_t^{(j)}`. -/
@[expose] def MulEff.vList (e : MulEff) (κ mId j : ℕ) : List Bool :=
  List.ofFn fun t : Fin (mulOTLen κ) => e.rV mId j t.val

/-- Auxiliary-slot bit decoder for `splitHCom` induced by `e : MulEff`. -/
@[expose] def MulEff.aux (e : MulEff) (c κ : ℕ) : Fin 2 → ℕ → Bool
  | 0 => decodeAuxBit0 c κ e.r e.mR e.mU
  | 1 => decodeAuxBit1 c κ e.c e.rV

theorem MulEff.rList_length (e : MulEff) (κ mId j : ℕ) :
    (e.rList κ mId j).length = 2 * mulCheckReps κ := List.length_ofFn

theorem MulEff.uList_length (e : MulEff) (κ mId j : ℕ) :
    (e.uList κ mId j).length = mulOTLen κ := List.length_ofFn

theorem MulEff.m1List_length (e : MulEff) (κ mId j : ℕ) :
    (e.m1List κ mId j).length = mulOTLen κ := by
  simp [MulEff.m1List, MulEff.uList, MulEff.rList, mulOTLen]

theorem MulEff.vList_length (e : MulEff) (κ mId j : ℕ) :
    (e.vList κ mId j).length = mulOTLen κ := List.length_ofFn

theorem MulEff.rList_getD (e : MulEff) (κ mId j : ℕ) {t : ℕ} (ht : t < 2 * mulCheckReps κ) :
    (e.rList κ mId j).getD t false = e.mR mId j t := List.getD_ofFn_of_lt _ ht false

theorem MulEff.uList_getD (e : MulEff) (κ mId j : ℕ) {t : ℕ} (ht : t < mulOTLen κ) :
    (e.uList κ mId j).getD t false = e.mU mId j t := List.getD_ofFn_of_lt _ ht false

theorem MulEff.vList_getD (e : MulEff) (κ mId j : ℕ) {t : ℕ} (ht : t < mulOTLen κ) :
    (e.vList κ mId j).getD t false = e.rV mId j t := List.getD_ofFn_of_lt _ ht false

/-- Reconstructed honest party-`0` state. -/
@[expose] def mkP0 (κ : ℕ) (p0 : MulP0State) (sF : HComMulState) (e : MulEff) : MulP0State where
  bits := (sF.hcomAnd.hcom.bank 0).bits
  req m := (sF.mulSlots m).req 0
  rBit m := (p0.rBit m).map fun _ => e.r m
  otData m j := (p0.otData m j).map fun _ => (e.rList κ m j, e.uList κ m j)
  chal1Done := p0.chal1Done
  chal2 := p0.chal2
  sessOk := p0.sessOk
  beaverD := p0.beaverD
  beaverU m := (p0.beaverU m).map fun _ => ((sF.mulSlots m).shares.map Prod.fst).getD false
  outShare m := (p0.outShare m).map fun _ => ((sF.mulSlots m).shares.map Prod.fst).getD false
  aborted := p0.aborted

/-- Reconstructed honest party-`1` state. -/
@[expose] def mkP1 (κ : ℕ) (p1 : MulP1State) (sF : HComMulState) (e : MulEff) : MulP1State where
  bits := (sF.hcomAnd.hcom.bank 1).bits
  req m := (sF.mulSlots m).req 1
  choice m j := (p1.choice m j).map fun _ => e.c m j
  recvV m j := (p1.recvV m j).map fun _ => e.vList κ m j
  ready0 := p1.ready0
  chal1 := p1.chal1
  check1Ok := p1.check1Ok
  check2Ok := p1.check2Ok
  beaverE := p1.beaverE
  beaverV m := (p1.beaverV m).map fun _ => ((sF.mulSlots m).shares.map Prod.snd).getD false
  outShare m := (p1.outShare m).map fun _ => ((sF.mulSlots m).shares.map Prod.snd).getD false
  aborted := p1.aborted

/-- XOR of reconstructed party-`1` choice bits `p1XorC (mkP1 ...)`. -/
theorem p1XorC_mkP1 {κ mId : ℕ} {p1 : MulP1State} {sF : HComMulState} (e : MulEff)
    (hch : ∀ k < mulCheckReps κ, (p1.choice mId k).isSome = true) :
    p1XorC (mkP1 κ p1 sF e) mId (mulCheckReps κ) = xorRange (e.c mId) (mulCheckReps κ) := by
  refine xorRange_congr fun k hk => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hch k hk)
  simp only [mkP1, hv, Option.map_some, Option.getD_some]

/-- XOR of reconstructed party-`1` received OT base bits `p1XorV (mkP1 ...)`. -/
theorem p1XorV_mkP1 {κ mId : ℕ} {p1 : MulP1State} {sF : HComMulState} (e : MulEff)
    (hrv : ∀ k < mulCheckReps κ, (p1.recvV mId k).isSome = true) :
    p1XorV (mkP1 κ p1 sF e) mId (mulCheckReps κ) =
      xorRange (fun k => e.rV mId k 0) (mulCheckReps κ) := by
  refine xorRange_congr fun k hk => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hrv k hk)
  simp only [mkP1, hv, Option.map_some, Option.getD_some]
  exact e.vList_getD κ mId k (Nat.succ_pos _)

/-- Reconstructed multi-session OT state for arbitrary corruption set `C`. -/
@[expose] def splitOT (κ : ℕ) (C : Finset (Fin 2)) (ot : MulOTSID → FixedLenOTState)
    (e : MulEff) : MulOTSID → FixedLenOTState := fun sid =>
  let st := ot sid
  let ⟨_, mId, j⟩ := sid
  { msgLen := st.msgLen
    ot :=
      { senderMsgs :=
          if (0 : Fin 2) ∈ C then st.ot.senderMsgs
          else st.ot.senderMsgs.map fun _ => ⟨e.uList κ mId j, e.m1List κ mId j⟩
        receiverChoice :=
          if (1 : Fin 2) ∈ C then st.ot.receiverChoice
          else st.ot.receiverChoice.map fun _ => e.c mId j
        delivered := st.ot.delivered
        aborted := st.ot.aborted } }

/-- Universal reconstructed real-world state for `hComMulRealEager`. -/
@[expose] def mkRealState (c κ : ℕ) (C : Finset (Fin 2)) (sS : HComMulSimState)
    (sF : HComMulState) (e : MulEff) : HComMulRealState :=
  (⟨if (0 : Fin 2) ∈ C then sS.hyb.p0 else mkP0 κ sS.hyb.p0 sF e,
    if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e⟩,
   (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ),
    splitOT κ C sS.ot e))

/-- Fixed-coin-space Markov kernel induced by `eff`. -/
@[expose] noncomputable def mkKernel {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (c κ : ℕ) (C : Finset (Fin 2)) (eff : HComMulSimState → HComMulState → Ω → MulEff)
    (s : HComMulSimState × HComMulState) : PMF HComMulRealState :=
  (PMF.uniformOfFintype Ω).map fun ω => mkRealState c κ C s.1 s.2 (eff s.1 s.2 ω)

private theorem option_map_const_congr {α β : Type*} (o : Option α) {a b : β}
    (h : o.isSome = true → a = b) : (o.map fun _ => a) = (o.map fun _ => b) :=
  match o, h with | none, _ => rfl | some _, h => congrArg some (h rfl)

/-- Fieldwise congruence of `mkRealState` on active honest-party, auxiliary, and OT entries. -/
theorem mkRealState_congr {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {e₁ e₂ : MulEff}
    (hr0 : (0 : Fin 2) ∉ C → ∀ m, (sS.hyb.p0.rBit m).isSome = true → e₁.r m = e₂.r m)
    (hmR0 : (0 : Fin 2) ∉ C → ∀ m j t, (sS.hyb.p0.otData m j).isSome = true →
      t < 2 * mulCheckReps κ → e₁.mR m j t = e₂.mR m j t)
    (hmU0 : (0 : Fin 2) ∉ C → ∀ m j t, (sS.hyb.p0.otData m j).isSome = true →
      t < mulOTLen κ → e₁.mU m j t = e₂.mU m j t)
    (hc1 : (1 : Fin 2) ∉ C → ∀ m j, (sS.hyb.p1.choice m j).isSome = true →
      e₁.c m j = e₂.c m j)
    (hv1 : (1 : Fin 2) ∉ C → ∀ m j t, (sS.hyb.p1.recvV m j).isSome = true →
      t < mulOTLen κ → e₁.rV m j t = e₂.rV m j t)
    (haux : ∀ i, i ∉ C → ∀ id, c ≤ id → ((sS.hcom.hcom.bank i).bits id).isSome = true →
      e₁.aux c κ i id = e₂.aux c κ i id)
    (hot0 : (0 : Fin 2) ∉ C → ∀ sid, (sS.ot sid).ot.senderMsgs.isSome = true →
      e₁.r sid.mId = e₂.r sid.mId ∧
        (∀ t < 2 * mulCheckReps κ, e₁.mR sid.mId sid.rep t = e₂.mR sid.mId sid.rep t) ∧
        (∀ t < mulOTLen κ, e₁.mU sid.mId sid.rep t = e₂.mU sid.mId sid.rep t))
    (hot1 : (1 : Fin 2) ∉ C → ∀ sid, (sS.ot sid).ot.receiverChoice.isSome = true →
      e₁.c sid.mId sid.rep = e₂.c sid.mId sid.rep) :
    mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂ := by
  dsimp only [mkRealState]
  refine Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_)
    (Prod.ext (splitHCom_congr_aux haux) (funext fun ⟨sp, m, j⟩ => ?_))
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0]
    · simp only [h0, ↓reduceIte, mkP0, MulP0State.mk.injEq, true_and, and_true]
      exact ⟨funext fun m => option_map_const_congr _ (hr0 h0 m),
        funext fun m => funext fun j => option_map_const_congr _ fun hs => Prod.ext
          (congrArg List.ofFn (funext fun t => hmR0 h0 m j t.val hs t.isLt))
          (congrArg List.ofFn (funext fun t => hmU0 h0 m j t.val hs t.isLt))⟩
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1]
    · simp only [h1, ↓reduceIte, mkP1, MulP1State.mk.injEq, true_and, and_true]
      exact ⟨funext fun m => funext fun j => option_map_const_congr _ (hc1 h1 m j),
        funext fun m => funext fun j => option_map_const_congr _ fun hs =>
          congrArg List.ofFn (funext fun t => hv1 h1 m j t.val hs t.isLt)⟩
  · simp only [splitOT, FixedLenOTState.mk.injEq, OTState.mk.injEq, true_and, and_true]
    refine ⟨?_, if h1 : (1 : Fin 2) ∈ C then by simp [h1]
      else by simpa [h1] using option_map_const_congr _ (hot1 h1 ⟨sp, m, j⟩)⟩
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      refine option_map_const_congr _ fun hs => ?_
      obtain ⟨hr, hmR, hmU⟩ := hot0 h0 ⟨sp, m, j⟩ hs
      simp [MulEff.m1List, MulEff.uList, MulEff.rList, hr,
        funext fun t : Fin (mulOTLen κ) => hmU t.val t.isLt,
        funext fun t : Fin (2 * mulCheckReps κ) => hmR t.val t.isLt]

private theorem mkRealState_init (c κ : ℕ) (C : Finset (Fin 2)) (e : MulEff) :
    mkRealState c κ C (HComMulSimState.init c κ) (HComMulState.init c C) e =
      ({}, (HComAndState.init (c + c * mulSlotStride κ), fun _ => { msgLen := mulOTLen κ })) := by
  dsimp only [mkRealState]
  refine Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_)
    (Prod.ext (splitHCom_init _ _ _ _) (funext fun sid => ?_))
  · by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp [h0, mkP0, HComMulSimState.init, HComMulState.init, HComAndState.init, HCom2State.init]
  · by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [h1, mkP1, HComMulSimState.init, HComMulState.init, HComAndState.init, HCom2State.init]
  · simp [splitOT, HComMulSimState.init]

theorem hComMul_sim_init_eval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval =
      PMF.pure (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) C) := by
  simp [execMachine, hComMulSim, fHComMul, IdealFunctionality.toProtocol,
    Machine.comp, corruptRouter, liftAdversary, Machine.liftRight]

/-- Initial real-world distribution equals the pushforward of the initial ideal state along
`mkKernel`. -/
theorem mkKernel_init {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (eff : HComMulSimState → HComMulState → Ω → MulEff) :
    (hComMulRealEager cap κ C).init.eval =
      (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval.bind
        (mkKernel (cap κ) κ C eff) := by
  have hr : (hComMulRealEager cap κ C).init.eval =
      PMF.pure ({}, (HComAndState.init (mulExtCap cap κ), fun _ => { msgLen := mulOTLen κ })) := by
    change (ProbComp.eval _ : PMF HComMulRealState) = _
    simp [hComMulRealEager, hComMulHybrid, pkgMultiHybridWrap, eagerMulSubRouter,
      Machine.comp, corruptRouter]
  rw [hr, hComMul_sim_init_eval]
  uc_norm! [mkKernel, mulExtCap, mkRealState_init]
  exact (PMF.map_const _ _).symm

/-! ### Concise `simEval` and `realOuterEval` reduction lemmas -/

/-- Evaluated ideal-world transition for a simulator program `prog` mapped by `f`. -/
noncomputable abbrev simEval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (f : α → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (prog : ProbOracleComp HComMulIdealNetSpec α) (sF : HComMulState) :
    PMF (RoutedNetR HComMulOutput HComMulCompNetR × (HComMulSimState × HComMulState)) :=
  (Machine.closeEval
    ((corruptRouter C ((fHComMul cap).toProtocol κ C)).runFrom (liftNet (f <$> prog)) sF)).map
    fun ((resp, sS'), sF') => (resp, (sS', sF'))

theorem simEval_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (f : α → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (a : α) (sF : HComMulState) :
    simEval cap κ C f (pure a) sF = PMF.pure ((f a).1, ((f a).2, sF)) := by
  uc_norm! [simEval, closeEval_runFrom_liftNet_pure]

theorem simEval_qIdealParty_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (f : α → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    {i : Fin 2} (hi : i ∈ C) (x : HComMulInput)
    (k : Option HComMulOutput → ProbOracleComp HComMulIdealNetSpec α) (sF : HComMulState) :
    simEval cap κ C f (qIdealParty i x >>= k) sF =
      simEval cap κ C f (k (sF.stepInput i x).1) (sF.stepInput i x).2 := by
  uc_norm! [simEval, liftNet, runFrom_fHComMul_qIdealParty cap κ C i x sF, hi, ite_true]

theorem simEval_qIdealBack_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (f : α → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (bq : HComMulBackdoor) (k : HComMulBackR → ProbOracleComp HComMulIdealNetSpec α)
    (sF : HComMulState) :
    simEval cap κ C f (qIdealBack bq >>= k) sF =
      (sF.stepBackdoor bq).eval.bind fun p => simEval cap κ C f (k p.1) p.2 := by
  uc_norm! [simEval, liftNet, runFrom_fHComMul_qIdealBack]

theorem simEval_qIdealHComBack_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (f : α → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (bq : HComAndBackdoor) (k : Option HComAndOutput → ProbOracleComp HComMulIdealNetSpec α)
    (sF : HComMulState) :
    simEval cap κ C f (qIdealHComBack bq >>= k) sF =
      simEval cap κ C f (k (sF.hcomAnd.stepBackdoor bq).1)
        { sF with hcomAnd := (sF.hcomAnd.stepBackdoor bq).2 } := by
  uc_norm! [simEval, liftNet, runFrom_fHComMul_qIdealHComBack]

theorem simEval_sample_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (f : β → RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState)
    (p : ProbComp α) (k : α → ProbOracleComp HComMulIdealNetSpec β) (sF : HComMulState) :
    simEval cap κ C f (ProbOracleComp.sample p >>= k) sF =
      p.eval.bind fun a => simEval cap κ C f (k a) sF := by
  uc_norm! [simEval, closeEval_runFrom_liftNet_sample_bind]

/-- Evaluated real-world transition for an outer `hComMulHybrid` program against `sub`. -/
noncomputable abbrev realOuterEval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState)) (sub : MulSubState) :
    PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) :=
  Machine.closeEval
    ((fun ((r, hyb), sub') =>
        ((.inr (.inl r) : RoutedNetR HComMulOutput HComMulCompNetR), (hyb, sub'))) <$>
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty prog) sub)

theorem realOuterEval_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (r : MulNetR) (hyb : HComMulHybridState) (sub : MulSubState) :
    realOuterEval cap κ C (pure (r, hyb)) sub = PMF.pure (.inr (.inl r), (hyb, sub)) := by
  uc_norm! [realOuterEval, liftHetMultiParty, OracleComp.interpret_pure]

theorem realOuterEval_bind_of_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {m : ProbOracleComp MulPartySpec α} {a : α} {sub sub' : MulSubState}
    (hm : (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty m) sub = pure (a, sub'))
    (k : α → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState)) :
    realOuterEval cap κ C (m >>= k) sub = realOuterEval cap κ C (k a) sub' := by
  uc_norm! [realOuterEval, liftHetMultiParty_bind, hm]

theorem realOuterEval_sample_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (p : ProbComp α) (k : α → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState))
    (sub : MulSubState) :
    realOuterEval cap κ C (ProbOracleComp.sample p >>= k) sub =
      p.eval.bind fun a => realOuterEval cap κ C (k a) sub := by
  uc_norm! [realOuterEval, liftHetMultiParty_bind, liftHetMultiParty_sample]

/-- Wrapper tagging outer network replies for `simEval`. -/
abbrev simOutTag : MulNetR × HComMulSimState →
    RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState :=
  fun p => (.inr (.inl p.1), p.2)

/-- Wrapper tagging subroutine-`0` replies for `simEval`. -/
private abbrev simSub0Tag : RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimState →
    RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState :=
  fun p => (.inr (.inr ⟨0, p.1⟩), p.2)

/-- Wrapper tagging subroutine-`1` replies for `simEval`. -/
abbrev simSub1Tag : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimState →
    RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState :=
  fun p => (.inr (.inr ⟨1, p.1⟩), p.2)

theorem closeEval_real_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : MulNetQ) (t : HComMulRealState) :
    Machine.closeEval (((hComMulRealEager cap κ C).handle (.inr (.inr (.outer q)))).run t) =
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q t.1) t.2 :=
  congrArg Machine.closeEval (hComMulReal_handle_outer ..)

theorem closeEval_sim_sub1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.sub 1 subQ)))).run (sS, sF)) =
      simEval cap κ C simSub1Tag (hComMulSimSub1 (cap κ) κ C subQ sS) sF :=
  closeEval_hComMulSim_inr ..

/-- Outer network query simulation evaluation via `simEval` for any rewritten simulator branch
`prog`. -/
theorem closeEval_sim_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : MulNetQ) (sS : HComMulSimState) (sF : HComMulState)
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      simEval cap κ C simOutTag prog sF := by
  rw [closeEval_hComMulSim_inr, hq]
  rfl

/-- Outer network query simulation evaluation for a pure simulator branch returning `(r, sS')`. -/
theorem closeEval_sim_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : MulNetQ} {sS sS' : HComMulSimState} {sF : HComMulState} {r : MulNetR}
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (hprog : prog = pure (r, sS')) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      PMF.pure (.inr (.inl r), (sS', sF)) := by
  rw [closeEval_sim_outer cap κ C q sS sF hq, hprog, simEval_pure]

/-! ### Exact kernel step drivers -/

/-- Exact single-step kernel intertwining predicate at query `q` and ideal state `s`. -/
@[expose] def KernelStepEq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (μ : HComMulSimState × HComMulState → PMF HComMulRealState)
    (q : HComMulExecQ) (s : HComMulSimState × HComMulState) : Prop :=
  (μ s).bind (fun t => Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)) =
    (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind
      fun p => (μ p.2).map fun t => (p.1, t)

theorem mkKernel_step_det {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    {q : HComMulExecQ} {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (eff s'.1 s'.2 ω))) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) q s := by
  dsimp only [KernelStepEq, mkKernel]
  uc_norm! [hsim, hreal]

/-- Derive `KernelStepEq` for `mkKernel` by matching the real transition law against the
pushforward of a simulator distribution `d` along `mkKernel`. -/
theorem mkKernel_step_of_eq {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    {q : HComMulExecQ} {s : HComMulSimState × HComMulState}
    {d : PMF (HComMulExecSpec q × (HComMulSimState × HComMulState))}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) = d)
    (hexp : (PMF.uniformOfFintype Ω).bind (fun ω =>
        Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
          (mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω)))) =
      d.bind fun (r, sS', sF') => (PMF.uniformOfFintype Ω).bind fun ω =>
        PMF.pure (r, mkRealState (cap κ) κ C sS' sF' (eff sS' sF' ω))) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) q s := by
  dsimp only [KernelStepEq, mkKernel]
  refine (PMF.bind_map _ _ _).trans (hexp.trans ?_)
  exact hsim.symm ▸ congrArg (PMF.bind d) (funext fun ⟨_, _, _⟩ => (PMF.map_comp _ _ _).symm)

theorem mkKernel_step_resample_bool {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    {q : HComMulExecQ} {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (L : StateLens Ω Bool)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω))) =
        unifBool.eval.bind fun b =>
          PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (eff s'.1 s'.2 (L.set ω b)))) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) q s := by
  dsimp only [KernelStepEq, mkKernel]
  uc_norm! [hsim, hreal]
  exact uniform_resample_unifBool L fun ω =>
    PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (eff s'.1 s'.2 ω))

/-- Exact single-step kernel intertwining when the simulator samples a uniform bit `e` and the
real step deterministically exposes `L.get ω ^^ mask ω` on an independent lens `L`. -/
theorem mkKernel_step_expose_xor_unifBool {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    {q : HComMulExecQ} {s : HComMulSimState × HComMulState}
    {s' : Bool → HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (L : StateLens Ω Bool) (mask : Ω → Bool) (hmask : ∀ ω x, mask (L.set ω x) = mask ω)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        unifBool.eval.bind fun e => PMF.pure (r, s' e))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C (s' (L.get ω ^^ mask ω)).1 (s' (L.get ω ^^ mask ω)).2
          (eff (s' (L.get ω ^^ mask ω)).1 (s' (L.get ω ^^ mask ω)).2 ω)))
    (heff : ∀ e ω x, eff (s' e).1 (s' e).2 (L.set ω x) = eff (s' e).1 (s' e).2 ω) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) q s := by
  refine mkKernel_step_of_eq hsim ?_
  simp only [hreal, PMF.bind_bind, PMF.pure_bind]
  exact uniform_expose_xor_unifBool L mask hmask
    (fun e ω => PMF.pure (r, mkRealState (cap κ) κ C (s' e).1 (s' e).2 (eff (s' e).1 (s' e).2 ω)))
    fun e ω x => by rw [heff]

/-! ### Universal `sub0` evaluation and kernel step -/

private theorem closeEval_sim_sub0_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (sS : HComMulSimState) (sF : HComMulState)
    (hcap : sF.cap = cap κ) :
    let r := simSub0Pure (cap κ) C (.inl (i, x)) sS.hcom sF.hcomAnd
    simEval cap κ C simSub0Tag (hComMulSimSub0 (cap κ) C (.inl (i, x)) sS) sF =
      PMF.pure (.inr (.inr ⟨0, r.1⟩),
        ({ sS with hcom := r.2.1 }, { sF with hcomAnd := r.2.2 })) := by
  dsimp only [hComMulSimSub0, simSub0Pure]
  by_cases hi : i ∈ C
  · simp only [hi, not_true_eq_false, ↓reduceIte]
    cases x with
    | commit _ _ | openLin _ | proveAnd _ _ _ =>
      dsimp only
      split_ifs
      · rw [simEval_qIdealParty_bind simSub0Tag hi, simEval_pure]
        rfl
      · exact simEval_pure simSub0Tag _ _
    | queryCommit id =>
      dsimp only
      split_ifs with hc
      · simp only [simEval_qIdealParty_bind simSub0Tag hi, simEval_pure, HComMulState.stepInput,
          HComMulState.stepHComAnd, hcap, decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hc).2,
          ↓reduceIte, option_map_toMul_bind_toAnd?, (hcomAnd_stepInput_snd_query i sF.hcomAnd).1]
      · exact simEval_pure simSub0Tag _ _
    | queryOpen ids =>
      dsimp only
      split_ifs with hc
      · simp only [simEval_qIdealParty_bind simSub0Tag hi, simEval_pure, HComMulState.stepInput,
          HComMulState.stepHComAnd, hcap, (Bool.and_eq_true _ _ |>.mp hc).2, ↓reduceIte,
          option_map_toMul_bind_toAnd?, (hcomAnd_stepInput_snd_query i sF.hcomAnd).2.1]
      · exact simEval_pure simSub0Tag _ _
    | queryAnd a b d =>
      dsimp only
      by_cases hc1 : (decide (1 - i ∉ C) && decide (d < cap κ)) = true
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : (decide (a < cap κ) && decide (b < cap κ)) = true
        · have ⟨ha, hb, hd⟩ : a < cap κ ∧ b < cap κ ∧ d < cap κ := by grind
          simp only [↓reduceIte, simEval_qIdealParty_bind simSub0Tag hi, simEval_pure,
            HComMulState.stepInput, HComMulState.stepHComAnd, hcap, ha, hb, hd, decide_true,
            Bool.and_self, option_map_toMul_bind_toAnd?,
            (hcomAnd_stepInput_snd_query i sF.hcomAnd).2.2]
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte, simEval_qIdealHComBack_bind]
          split_ifs <;> simp only [simEval_pure, (hcomAnd_stepBackdoor_snd_query _).2.2]
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte, simEval_pure]
  · simp only [hi, not_false_eq_true, ↓reduceIte, simEval_pure]

private theorem closeEval_sim_sub0_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComAndBackdoor) (sS : HComMulSimState) (sF : HComMulState) :
    let r := simSub0Pure (cap κ) C (.inr bq) sS.hcom sF.hcomAnd
    simEval cap κ C simSub0Tag (hComMulSimSub0 (cap κ) C (.inr bq) sS) sF =
      PMF.pure (.inr (.inr ⟨0, r.1⟩),
        ({ sS with hcom := r.2.1 }, { sF with hcomAnd := r.2.2 })) := by
  dsimp only [hComMulSimSub0, simSub0Pure]
  cases bq with
  | hcom b =>
    rcases b with ⟨s, cmd⟩
    cases cmd with
    | queryCommit _ =>
      dsimp only
      split_ifs <;> simp only [simEval_qIdealHComBack_bind, simEval_pure,
        (hcomAnd_stepBackdoor_snd_query sF.hcomAnd).1]
    | queryOpen _ =>
      dsimp only
      split_ifs <;> simp only [simEval_qIdealHComBack_bind, simEval_pure,
        (hcomAnd_stepBackdoor_snd_query sF.hcomAnd).2.1]
    | deliverCommit _ | deliverOpen _ =>
      dsimp only
      split_ifs <;> simp only [simEval_qIdealBack_bind, HComMulState.stepBackdoor,
        ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
    | abort =>
      simp only [simEval_qIdealBack_bind, HComMulState.stepBackdoor, ProbComp.eval_pure,
        PMF.pure_bind, simEval_pure]
  | queryAnd _ _ =>
    dsimp only
    split_ifs <;> simp only [simEval_qIdealHComBack_bind, simEval_pure,
      (hcomAnd_stepBackdoor_snd_query sF.hcomAnd).2.2]
  | deliverAnd _ _ =>
    dsimp only
    split_ifs <;> simp only [simEval_qIdealBack_bind, HComMulState.stepBackdoor,
      ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
  | abortAnd s idD =>
    dsimp only
    cases sS.hcom.andSlots s idD <;> dsimp only <;> split_ifs <;>
      simp only [simEval_qIdealBack_bind, HComMulState.stepBackdoor, ProbComp.eval_pure,
        PMF.pure_bind, simEval_pure]

/-- Closed evaluation of `sim` on subroutine `0` (`fHComAnd`) matches `simSub0Pure`. -/
theorem closeEval_sim_sub0 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (sS : HComMulSimState) (sF : HComMulState)
    (hcap : sF.cap = cap κ) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.sub 0 subQ)))).run (sS, sF)) =
      let (resp, hS', hF') := simSub0Pure (cap κ) C subQ sS.hcom sF.hcomAnd
      PMF.pure (.inr (.inr ⟨0, resp⟩),
        ({ sS with hcom := hS' }, { sF with hcomAnd := hF' })) := by
  rw [closeEval_hComMulSim_inr]
  rcases subQ with ⟨i, x⟩ | bq
  · exact closeEval_sim_sub0_inl cap κ C i x sS sF hcap
  · exact closeEval_sim_sub0_inr cap κ C bq sS sF

/-- Every subroutine-`0` (`fHComAnd`) query preserves `mkKernel` whenever `eff` respects
`Sub0Frame`. -/
theorem mkKernel_step_sub0 {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState}
    (hInv : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd)
    (hEff : ∀ hS' hF', Sub0Frame C sS.hcom sF.hcomAnd hS' hF' →
      ∀ ω, eff { sS with hcom := hS' } { sF with hcomAnd := hF' } ω = eff sS sF ω) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) (.inr (.inr (.sub 0 subQ))) (sS, sF) := by
  have hcap : sF.cap = cap κ := hInv.capF 0
  have hinv := splitHCom_sub0_inv hInv subQ
  have hsim := closeEval_sim_sub0 cap κ C subQ sS sF hcap
  cases hr : simSub0Pure (cap κ) C subQ sS.hcom sF.hcomAnd with
  | mk resp st =>
    cases st with
    | mk hS' hF' =>
      rw [hr] at hinv hsim
      obtain ⟨_, hfr⟩ := hinv
      refine mkKernel_step_det hsim fun ω => ?_
      uc_norm! [hComMulReal_handle_sub0]
      dsimp only [mkRealState]
      rw [splitHCom_sub0_step hInv _ subQ, hr, hEff _ _ hfr ω]
      refine congrArg PMF.pure
        (Prod.ext rfl (Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_) rfl))
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, mkP0, hfr.honestBitsF]
      · by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h1, mkP1, hfr.honestBitsF]

/-! ### Universal `inr.inl` and `inl` kernel steps -/

theorem mkKernel_step_inr_inl {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (eff : HComMulSimState → HComMulState → Ω → MulEff)
    (i : Fin 2) (x : HComMulInput) (sS : HComMulSimState) (sF : HComMulState) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) (.inr (.inl (i, x))) (sS, sF) ∧
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inl (i, x)))).run (sS, sF)) = PMF.pure (.inl none, (sS, sF)) := by
  have hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inl (i, x)))).run (sS, sF)) = PMF.pure (.inl none, (sS, sF)) := by
    rw [closeEval_hComMulSim_inr]
    dsimp only [hComMulSim, StateT.run]
    uc_norm! [closeEval_runFrom_liftNet_pure]
  refine ⟨mkKernel_step_det hsim fun ω => ?_, hsim⟩
  by_cases hi : i ∈ C
  · uc_norm! [hComMulReal_handle_inr_inl_of_mem cap κ hi]
  · uc_norm! [corruptRouter_handle_inr_inl_of_notMem C _ hi]

/-- Honest party-port `queryMul` agreement obligation needed by `mkKernel_step_inl`. -/
structure MulOutAgree (c : ℕ) (C : Finset (Fin 2))
    (sS : HComMulSimState) (sF : HComMulState) : Prop where
  out0 : (0 : Fin 2) ∉ C → ∀ m,
    (sS.hyb.p0.outShare m).isSome = (sF.mulSlots m).delivered 0 ∧
      ((sS.hyb.p0.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true) ∧
      (m < c → (sS.hyb.p0.outShare m).isNone = true →
        sS.hyb.p0.aborted m = (sF.mulSlots m).aborted 0)
  out1 : (1 : Fin 2) ∉ C → ∀ m,
    (sS.hyb.p1.outShare m).isSome = (sF.mulSlots m).delivered 1 ∧
      ((sS.hyb.p1.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true) ∧
      (m < c → (sS.hyb.p1.outShare m).isNone = true →
        sS.hyb.p1.aborted m = (sF.mulSlots m).aborted 1)

/-- Frame property of an honest `sF.stepInput i x` transition. -/
structure InlFrame (sF sF' : HComMulState) : Prop where
  corruptEq : sF'.corrupt = sF.corrupt
  bitsExtF : ∀ q, OptExt (sF.hcomAnd.hcom.bank q).bits (sF'.hcomAnd.hcom.bank q).bits
  reqExt : ∀ m q sp, (sF.mulSlots m).req q = some sp → (sF'.mulSlots m).req q = some sp
  sharesEq : ∀ m, (sF'.mulSlots m).shares = (sF.mulSlots m).shares
  outComEq : ∀ m, (sF'.mulSlots m).outCommitted = (sF.mulSlots m).outCommitted
  delivEq : ∀ m, (sF'.mulSlots m).delivered = (sF.mulSlots m).delivered
  abortEq : ∀ m, (sF'.mulSlots m).aborted = (sF.mulSlots m).aborted
  reqOther : ∀ m q sp, (sF'.mulSlots m).req q = some sp →
    (sF.mulSlots m).req q = some sp ∨ (m < sF.cap ∧ sp.inBounds sF.cap = true)

private theorem InlFrame.refl (sF : HComMulState) : InlFrame sF sF :=
  ⟨rfl, fun _ => OptExt.refl _, fun _ _ _ h => h, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ _ _ h => Or.inl h⟩

private theorem InlFrame.of_hcom {sF : HComMulState} {h' : HComAndState}
    (hb : ∀ q, OptExt (sF.hcomAnd.hcom.bank q).bits (h'.hcom.bank q).bits) :
    InlFrame sF { sF with hcomAnd := h' } :=
  ⟨rfl, hb, fun _ _ _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ h => Or.inl h⟩

/-- An honest party step `sF.stepInput i x` preserves `SplitHComInv` and satisfies `InlFrame`. -/
theorem inl_step_inv {c extCap : ℕ} {C : Finset (Fin 2)} {hS : HComAndState} {sF : HComMulState}
    (hInv : SplitHComInv c extCap C hS sF.hcomAnd) {i : Fin 2} (hi : i ∉ C) (x : HComMulInput) :
    let sF' := (sF.stepInput i x).2
    SplitHComInv c extCap C hS sF'.hcomAnd ∧ InlFrame sF sF' ∧
      (∀ m q, q ≠ i → (sF'.mulSlots m).req q = (sF.mulSlots m).req q) := by
  cases x with
  | commit id b =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd]
    rw [stepInput_commit_eq, hInv.capF i]
    split_ifs with hc
    · have ⟨hid, hn⟩ : id < c ∧ (sF.hcomAnd.hcom.bank i).bits id = none := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hc
      exact ⟨hInv.setBitF_honest hi hid b, InlFrame.of_hcom (setBit_optExt b hn), fun _ _ _ => rfl⟩
    · exact ⟨hInv, InlFrame.refl sF, fun _ _ _ => rfl⟩
  | openLin ids =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd]
    rw [stepInput_openLin_eq]
    split_ifs
    · exact ⟨hInv.setOpenedF_honest hi ids _, InlFrame.of_hcom fun q => by
        by_cases hq : q = i <;> simp [HComAndState.setOpened, hq, OptExt.refl], fun _ _ _ => rfl⟩
    · exact ⟨hInv, InlFrame.refl sF, fun _ _ _ => rfl⟩
  | proveAnd a b d =>
    exact ⟨hInv.proveAndF_honest hi a b d, InlFrame.of_hcom fun _ => by
      dsimp only [HComAndState.stepInput]
      split_ifs <;> exact OptExt.refl _, fun _ _ _ => rfl⟩
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd]
    split_ifs <;> simp only [(hcomAnd_stepInput_snd_query i _).1,
        (hcomAnd_stepInput_snd_query i _).2.1, (hcomAnd_stepInput_snd_query i _).2.2] <;>
      exact ⟨hInv, InlFrame.refl sF, fun _ _ _ => trivial⟩
  | reqMul mId sp =>
    dsimp only [HComMulState.stepInput]
    split_ifs with hc
    · have ⟨⟨hm, hsp⟩, _⟩ : (mId < sF.cap ∧ sp.inBounds sF.cap = true) ∧
          (sF.mulSlots mId).req i = none := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hc
      refine ⟨hInv, ⟨rfl, fun _ => OptExt.refl _,
        fun m q _ _ => by
          by_cases hm' : m = mId <;> by_cases hq : q = i <;> simp_all [HComMulState.setMul],
        fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
        fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
        fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
        fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
        fun m q _ hs => by
          by_cases hm' : m = mId <;> by_cases hq : q = i <;> simp_all [HComMulState.setMul]⟩,
        fun m _ hq => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm', hq]⟩
    · exact ⟨hInv, InlFrame.refl sF, fun _ _ _ => rfl⟩
  | queryMul mId =>
    dsimp only [HComMulState.stepInput]
    split_ifs <;> cases (sF.mulSlots mId).shares <;>
      exact ⟨hInv, InlFrame.refl sF, fun _ _ _ => rfl⟩

private theorem real_inl_qHComAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (cmd : HComAndInput)
    (k : Option HComAndOutput → Option HComMulOutput × HComMulHybridState)
    (h : HComAndState) (ot : MulOTSID → FixedLenOTState) :
    Machine.closeEval
      ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (qHComAnd i cmd >>= fun o => pure (k o))) (h, ot)) =
      PMF.pure ((k (h.stepInput i cmd).1).1, ((k (h.stepInput i cmd).1).2,
        ((h.stepInput i cmd).2, ot))) := by
  rw [liftHetMultiParty_bind]
  uc_norm! [runFrom_eager_qHComAnd hi cmd (h, ot)]
  uc_norm! [liftHetMultiParty, OracleComp.interpret_pure]

private theorem real_inl_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (o : Option HComMulOutput) (hyb : HComMulHybridState) (sub : MulSubState) :
    Machine.closeEval
      ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (pure (o, hyb))) sub) =
      PMF.pure (o, (hyb, sub)) := by
  uc_norm! [liftHetMultiParty, OracleComp.interpret_pure]

private theorem real_inl_query_if {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {i : Fin 2} (hi : i ∉ C) (e : MulEff)
    (P : Prop) [Decidable P] (cmd : HComAndInput)
    (h1 : P → ((splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
        (e.aux (cap κ) κ)).stepInput i cmd).1 = (sF.hcomAnd.stepInput i cmd).1)
    (h2 : ∀ h : HComAndState, (h.stepInput i cmd).2 = h) :
    Machine.closeEval ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
      (eagerMulSubRouter cap κ C).runFrom
        (liftHetMultiParty (if P then do
            let o ← qHComAnd i cmd
            pure (o.map HComAndOutput.toMul,
              ⟨if (0 : Fin 2) ∈ C then sS.hyb.p0 else mkP0 κ sS.hyb.p0 sF e,
               if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e⟩)
          else pure (none, ⟨if (0 : Fin 2) ∈ C then sS.hyb.p0 else mkP0 κ sS.hyb.p0 sF e,
            if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e⟩)))
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          (e.aux (cap κ) κ), splitOT κ C sS.ot e)) =
    let res := if P then
      ((sF.hcomAnd.stepInput i cmd).1.map HComAndOutput.toMul,
        { sF with hcomAnd := (sF.hcomAnd.stepInput i cmd).2 })
      else (none, sF)
    PMF.pure (res.1, mkRealState (cap κ) κ C sS res.2 e) := by
  by_cases hp : P <;> simp only [hp, ↓reduceIte]
  · rw [real_inl_qHComAnd hi, h1 hp, h2, h2]
    rfl
  · exact real_inl_pure _ _ _

private theorem real_inl_queryMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (hyb : HComMulHybridState) (sub : MulSubState) (mId : ℕ)
    (os : Option Bool) (abS delF abF : Bool) (sh : Option (Bool × Bool))
    (proj : Bool × Bool → Bool)
    (hd : os.isSome = delF) (hsh : os.isSome = true → sh.isSome = true)
    (hab : os.isNone = true → abS = abF) :
    Machine.closeEval ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
      (eagerMulSubRouter cap κ C).runFrom
        (liftHetMultiParty (α := Option HComMulOutput × HComMulHybridState)
          (match os.map fun _ => (sh.map proj).getD false with
           | some w => pure (some (.mulShare mId w), hyb)
           | none => pure (if abS then some .aborted else none, hyb))) sub) =
    PMF.pure ((if delF then match sh with
      | some (u, v) => some (.mulShare mId (proj (u, v)))
      | none => none
      else if abF then some .aborted else none), (hyb, sub)) := by
  rw [← hd]
  cases ho : os with
  | some _ =>
    rcases Option.isSome_iff_exists.mp (hsh (by simp [ho])) with ⟨⟨u, v⟩, hp⟩
    simpa only [Option.map_some, Option.isSome_some, ↓reduceIte, hp, Option.getD_some] using
      real_inl_pure _ _ _
  | none =>
    simpa only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      hab (by simp [ho])] using real_inl_pure _ _ _

private theorem real_inl_reqMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {i : Fin 2} (hi : i ∉ C) (e : MulEff)
    (mId : ℕ) (sp : MulSpec) :
    let hyb := (mkRealState (cap κ) κ C sS sF e).1
    let sub := (mkRealState (cap κ) κ C sS sF e).2
    let hyb' := if i = 0 then
        { hyb with p0 := { hyb.p0 with req := Function.update hyb.p0.req mId (some sp) } }
      else { hyb with p1 := { hyb.p1 with req := Function.update hyb.p1.req mId (some sp) } }
    let cond := if i = 0 then (hyb.p0.req mId).isNone else (hyb.p1.req mId).isNone
    Machine.closeEval ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
      (eagerMulSubRouter cap κ C).runFrom
        (liftHetMultiParty (α := Option HComMulOutput × HComMulHybridState)
          (if (decide (mId < cap κ) && sp.inBounds (cap κ)) = true then
            if cond then pure (none, hyb') else pure (none, hyb)
          else pure (none, hyb))) sub) =
    PMF.pure (none, mkRealState (cap κ) κ C sS
      (if (decide (mId < cap κ) && sp.inBounds (cap κ) &&
          ((sF.mulSlots mId).req i).isNone) = true then
        sF.setMul mId { sF.mulSlots mId with
          req := Function.update (sF.mulSlots mId).req i (some sp) }
       else sF) e) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    (simp only [mkRealState, hi, Fin.reduceEq, ↓reduceIte, mkP0, mkP1]
     cases hmb : decide (mId < cap κ) && sp.inBounds (cap κ) <;>
       cases hr : (sF.mulSlots mId).req _ <;>
       simp only [Option.isNone_none, Option.isNone_some, Bool.true_and, Bool.false_and,
         Bool.false_eq_true, ↓reduceIte] <;>
       try exact real_inl_pure _ _ _
     refine (real_inl_pure _ _ _).trans
       (congrArg PMF.pure (Prod.ext rfl (Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_) rfl)))
     all_goals try split_ifs
     all_goals try rfl
     all_goals congr 1
     all_goals exact funext fun m => by by_cases hm : m = mId <;> simp [HComMulState.setMul, hm])

private theorem mkReal_inl_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState}
    (hInv : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd)
    (hOut : MulOutAgree (cap κ) C sS sF) {i : Fin 2} (hi : i ∉ C) (x : HComMulInput) (e : MulEff) :
    Machine.closeEval (((hComMulRealEager cap κ C).handle (.inl (i, x))).run
        (mkRealState (cap κ) κ C sS sF e)) =
      PMF.pure ((sF.stepInput i x).1, mkRealState (cap κ) κ C sS (sF.stepInput i x).2 e) := by
  have hcap : sF.cap = cap κ := hInv.capF 0
  suffices h : Machine.closeEval
      ((fun ((r, hyb'), (sub' : MulSubState)) => (r, (hyb', sub'))) <$>
        (eagerMulSubRouter cap κ C).runFrom
          (liftHetMultiParty (hComMulPartyHandle (cap κ) C i x
            (mkRealState (cap κ) κ C sS sF e).1))
          (mkRealState (cap κ) κ C sS sF e).2) =
      PMF.pure ((sF.stepInput i x).1, mkRealState (cap κ) κ C sS (sF.stepInput i x).2 e) from
    (congrArg Machine.closeEval (hComMulReal_handle_inl_of_notMem cap κ hi x _)).trans h
  dsimp only [hComMulPartyHandle, mkRealState]
  simp only [hi, ↓reduceIte]
  have h01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hbits : (if i = 0 then (if (0 : Fin 2) ∈ C then sS.hyb.p0 else mkP0 κ sS.hyb.p0 sF e).bits
      else (if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e).bits) =
      (sF.hcomAnd.hcom.bank i).bits := by
    rcases h01 with rfl | rfl <;> simp [hi, mkP0, mkP1]
  cases x with
  | commit id b =>
    simp only [← apply_ite (fun g : ℕ → Option Bool => g id), hbits, HComMulState.stepInput,
      HComMulState.stepHComAnd, (hcomAnd_stepInput_fst_none i _).1, Option.map_none,
      stepInput_commit_eq, hInv.capF i]
    by_cases hc : (decide (id < cap κ) && ((sF.hcomAnd.hcom.bank i).bits id).isNone) = true
    · have ⟨hid, hn⟩ : id < cap κ ∧ (sF.hcomAnd.hcom.bank i).bits id = none := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hc
      rcases h01 with rfl | rfl <;>
        (simp only [hc, h10, ↓reduceIte]
         rw [real_inl_qHComAnd hi, splitHCom_commit_user_honest hInv.leCap _ hi hid hn b]
         simp only [hi, ↓reduceIte, mkP0, mkP1, HComAndState.setBit]
         refine congrArg (PMF.pure : Option HComMulOutput × HComMulRealState → _) ?_
         update_simp)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact real_inl_pure _ _ _
  | openLin ids =>
    have hiff : ids.all (fun id => decide (id < cap κ) &&
        ((sF.hcomAnd.hcom.bank i).bits id).isSome) =
        (sF.hcomAnd.hcom.bank i).allCommitted ids :=
      congrArg ids.all (funext fun k => by
        cases hs : ((sF.hcomAnd.hcom.bank i).bits k).isSome <;> simp [hInv.bitsOutF i k, hs])
    simp only [hbits, hiff, HComMulState.stepInput, HComMulState.stepHComAnd,
      (hcomAnd_stepInput_fst_none i _).2.1, Option.map_none, stepInput_openLin_eq]
    by_cases hc : (sF.hcomAnd.hcom.bank i).allCommitted ids = true
    · have hall := List.all_eq_true.mpr fun k hk =>
        decide_eq_true (hInv.bitsOutF i k ((allCommitted_eq_true_iff _ _).mp hc k hk))
      simp only [hc, ↓reduceIte]
      rw [real_inl_qHComAnd hi, splitHCom_openLin_user_honest _ hi hall, stepInput_openLin_eq]
      simp only [hc, ↓reduceIte, mkP0, mkP1, setOpened_bits]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact real_inl_pure _ _ _
  | queryCommit id =>
    simpa only [HComMulState.stepInput, HComMulState.stepHComAnd, hcap, mkRealState] using
      real_inl_query_if hi e (id < cap κ) (.queryCommit id)
        (splitHCom_queryCommit_user hInv _ i) (fun h => (hcomAnd_stepInput_snd_query i h).1 id)
  | queryOpen ids =>
    simpa only [HComMulState.stepInput, HComMulState.stepHComAnd, hcap, mkRealState] using
      real_inl_query_if hi e (ids.all (· < cap κ) = true) (.queryOpen ids)
        (splitHCom_queryOpen_user hInv _ i) (fun h => (hcomAnd_stepInput_snd_query i h).2.1 ids)
  | proveAnd a b d =>
    simp only [hbits, HComMulState.stepInput, HComMulState.stepHComAnd,
      (hcomAnd_stepInput_fst_none i _).2.2, Option.map_none]
    by_cases hc : (decide (a < cap κ) && decide (b < cap κ) && decide (d < cap κ) &&
        ((sF.hcomAnd.hcom.bank i).bits a).isSome && ((sF.hcomAnd.hcom.bank i).bits b).isSome &&
        ((sF.hcomAnd.hcom.bank i).bits d).isSome) = true
    · have ⟨ha, hb, hd⟩ : a < cap κ ∧ b < cap κ ∧ d < cap κ := by grind
      have hcomEq : (sF.hcomAnd.stepInput i (.proveAnd a b d)).2.hcom = sF.hcomAnd.hcom := by
        dsimp only [HComAndState.stepInput]
        split_ifs <;> rfl
      simp only [hc, ↓reduceIte]
      rw [real_inl_qHComAnd hi, splitHCom_proveAnd_user_honest _ hi ha hb hd]
      simp only [mkP0, mkP1, hcomEq]
    · have hnf : sF.hcomAnd.andHolds i a b d = false :=
        Bool.eq_false_iff.mpr fun ht => hc <| by
          obtain ⟨_, _, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds ht
          simp [ha, hb, hd, hInv.bitsOutF i a (by simp [ha]),
            hInv.bitsOutF i b (by simp [hb]), hInv.bitsOutF i d (by simp [hd])]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, HComAndState.stepInput, hnf, Bool.and_false]
      exact real_inl_pure _ _ _
  | queryAnd a b d =>
    simpa only [HComMulState.stepInput, HComMulState.stepHComAnd, hcap, mkRealState] using
      real_inl_query_if hi e
        ((decide (a < cap κ) && decide (b < cap κ) && decide (d < cap κ)) = true) (.queryAnd a b d)
        (fun hc => by
          have ⟨ha, hb, hd⟩ : a < cap κ ∧ b < cap κ ∧ d < cap κ := by grind
          exact splitHCom_queryAnd_user hInv _ i ha hb hd)
        (fun h => (hcomAnd_stepInput_snd_query i h).2.2 a b d)
  | reqMul mId sp =>
    rcases h01 with rfl | rfl
    · simp only [HComMulState.stepInput, hcap, ↓reduceIte]
      exact (real_inl_reqMul (cap := cap) (κ := κ) (C := C) (sS := sS) (sF := sF)
        hi e mId sp).trans (by split_ifs <;> simp [mkRealState, *])
    · simp only [HComMulState.stepInput, hcap, h10, ↓reduceIte]
      exact (real_inl_reqMul (cap := cap) (κ := κ) (C := C) (sS := sS) (sF := sF)
        hi e mId sp).trans (by split_ifs <;> simp [mkRealState, *])
  | queryMul mId =>
    have hsnd : (sF.stepInput i (.queryMul mId)).2 = sF := by
      dsimp only [HComMulState.stepInput]
      split_ifs <;> cases (sF.mulSlots mId).shares <;> rfl
    rw [hsnd]
    simp only [HComMulState.stepInput, hcap]
    by_cases hm : mId < cap κ
    · rcases h01 with rfl | rfl
      · obtain ⟨hd, hsh, hab⟩ := hOut.out0 hi mId
        simp only [hm, hi, mkP0, ↓reduceIte]
        exact (real_inl_queryMul _ _ mId _ _ _ _ _ Prod.fst hd hsh (hab hm)).trans
          (by split_ifs <;> cases (sF.mulSlots mId).shares <;> rfl)
      · obtain ⟨hd, hsh, hab⟩ := hOut.out1 hi mId
        simp only [hm, hi, mkP1, h10, ↓reduceIte]
        exact (real_inl_queryMul _ _ mId _ _ _ _ _ Prod.snd hd hsh (hab hm)).trans
          (by split_ifs <;> cases (sF.mulSlots mId).shares <;> rfl)
    · simp only [hm, ↓reduceIte]
      exact real_inl_pure _ _ _

theorem closeEval_sim_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (sS : HComMulSimState) (sF : HComMulState) :
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    exact closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSim cap) κ hi x (sS, sF)
  · simp only [hi, ↓reduceIte]
    exact (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSim cap) κ hi x
      (sS, sF)).trans (by uc_norm! [fHComMul, StateT.run])

/-- Every honest/corrupt party-port input query satisfies `KernelStepEq` whenever `eff` respects
`InlFrame`. -/
theorem mkKernel_step_inl {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {eff : HComMulSimState → HComMulState → Ω → MulEff}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd)
    (hOut : MulOutAgree (cap κ) C sS sF)
    (hEff : ∀ sF', InlFrame sF sF' → ∀ ω, eff sS sF' ω = eff sS sF ω) :
    KernelStepEq cap κ C (mkKernel (cap κ) κ C eff) (.inl (i, x)) (sS, sF) := by
  by_cases hi : i ∈ C
  · refine mkKernel_step_det (r := none) (s' := (sS, sF))
      ((closeEval_sim_inl cap κ C i x sS sF).trans (ite_eq_left hi)) fun _ => ?_
    uc_norm! [corruptRouter_handle_inl_of_mem C _ hi]
  · have ⟨_, hfr, _⟩ := inl_step_inv hInv hi x
    refine mkKernel_step_det (r := (sF.stepInput i x).1) (s' := (sS, (sF.stepInput i x).2))
      ((closeEval_sim_inl cap κ C i x sS sF).trans (ite_eq_right hi)) fun ω => ?_
    rw [mkReal_inl_honest hInv hOut hi x (eff sS sF ω), hEff _ hfr ω]

/-! ### Budgeted kernel step predicate, constructors, and budget-drop helpers -/

/-- Single-step budgeted `CloseTo` intertwining obligation for a simulation kernel `μ`,
state invariant `Inv`, and error budget `budget` at query `q` and ideal state `s`. -/
@[expose] def BudgetedKernelStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComMulSimState × HComMulState → Prop)
    (μ : HComMulSimState × HComMulState → PMF HComMulRealState)
    (budget : HComMulSimState × HComMulState → ℝ≥0∞)
    (q : HComMulExecQ) (s : HComMulSimState × HComMulState) : Prop :=
  ∀ (k₁ : HComMulExecSpec q × HComMulRealState → PMF Bool)
    (k₂ : HComMulExecSpec q × (HComMulSimState × HComMulState) → PMF Bool),
    (∀ r s', Inv s' →
      CloseTo ((μ s').bind fun t => k₁ (r, t)) (k₂ (r, s')) (budget s')) →
    CloseTo
      ((μ s).bind fun t =>
        (Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind k₂)
      (budget s)

section BudgetedKernelStep

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
  {Inv : HComMulSimState × HComMulState → Prop}
  {eff : HComMulSimState → HComMulState → Ω → MulEff}
  {budget : HComMulSimState × HComMulState → ℝ≥0∞}

/-- Exact single-step kernel intertwining plus invariant and budget preservation on the simulator's
support implies `BudgetedKernelStep`. -/
theorem budgetedKernelStep_of_exact
    {μ : HComMulSimState × HComMulState → PMF HComMulRealState}
    {q : HComMulExecQ} {s : HComMulSimState × HComMulState}
    (hex : KernelStepEq cap κ C μ q s)
    (hkeep : ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
      Inv y.2 ∧ budget y.2 ≤ budget s) :
    BudgetedKernelStep cap κ C Inv μ budget q s := fun _ _ hIH =>
  Machine.closeTo_step_of_exact
    (M₁ := hComMulRealEager cap κ C)
    (M₂ := execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (Inv := Inv) (μ := μ) (budget := budget) hex hkeep hIH

/-- `BudgetedKernelStep` from exact intertwining when the simulator distribution equals `d`. -/
theorem budgetedKernelStep_of_exact_eq
    {μ : HComMulSimState × HComMulState → PMF HComMulRealState}
    {q : HComMulExecQ} {s : HComMulSimState × HComMulState}
    {d : PMF (HComMulExecSpec q × (HComMulSimState × HComMulState))}
    (hex : KernelStepEq cap κ C μ q s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) = d)
    (hkeep : ∀ y ∈ d.support, Inv y.2 ∧ budget y.2 ≤ budget s) :
    BudgetedKernelStep cap κ C Inv μ budget q s :=
  budgetedKernelStep_of_exact hex fun y hy => hkeep y (hsim ▸ hy)

/-- `BudgetedKernelStep` from exact intertwining when the simulator step is deterministic
(`PMF.pure (r, s')`). -/
theorem budgetedKernelStep_of_exact_pure
    {μ : HComMulSimState × HComMulState → PMF HComMulRealState}
    {q : HComMulExecQ} {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hex : KernelStepEq cap κ C μ q s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hInv' : Inv s') (hbud : budget s' ≤ budget s) :
    BudgetedKernelStep cap κ C Inv μ budget q s :=
  budgetedKernelStep_of_exact_eq hex hsim fun _ hy =>
    ((PMF.mem_support_pure_iff _ _).mp hy).symm ▸ ⟨hInv', hbud⟩

/-- Deterministic single-step `BudgetedKernelStep` constructor for `mkKernel`. -/
theorem budgetedKernelStep_det
    {q : HComMulExecQ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run (sS, sF)) =
        PMF.pure (r, (sS', sF')))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C sS sF (eff sS sF ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C sS' sF' (eff sS' sF' ω)))
    (hInv' : Inv (sS', sF')) (hbud : budget (sS', sF') ≤ budget (sS, sF)) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget q (sS, sF) :=
  budgetedKernelStep_of_exact_pure (mkKernel_step_det hsim hreal) hsim hInv' hbud

/-- Deterministic no-op `BudgetedKernelStep` constructor leaving both ideal and real states
unchanged. -/
theorem budgetedKernelStep_noop
    {q : HComMulExecQ} {s : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hInv : Inv s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s.1 s.2 (eff s.1 s.2 ω))) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget q s :=
  budgetedKernelStep_det hsim hreal hInv le_rfl

/-- Budgeted no-op `BudgetedKernelStep` constructor for outer network queries
`.inr (.inr (.outer q))`. -/
theorem budgetedKernelStep_outer_noop
    {q : MulNetQ} {sS : HComMulSimState} {sF : HComMulState}
    (hInv : Inv (sS, sF)) (r : MulNetR)
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (hsim : simEval cap κ C simOutTag prog sF = PMF.pure (.inr (.inl r), (sS, sF)))
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (eff sS sF ω)
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q t.1) t.2 =
        PMF.pure (.inr (.inl r), t)) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget
      (.inr (.inr (.outer q))) (sS, sF) :=
  budgetedKernelStep_noop (r := (.inr (.inl r) : HComMulExecSpec (.inr (.inr (.outer q))))) hInv
    ((closeEval_sim_outer cap κ C q sS sF hq).trans hsim)
    fun ω => (closeEval_real_outer cap κ C q _).trans (hreal ω)

/-- Budgeted no-op `BudgetedKernelStep` for pure outer queries returning `(r, sS)` and
`(r, t.1)`. -/
theorem budgetedKernelStep_outer_noop_pure
    {q : MulNetQ} {sS : HComMulSimState} {sF : HComMulState}
    (hInv : Inv (sS, sF)) (r : MulNetR)
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (hprog : prog = pure (r, sS))
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (eff sS sF ω)
      hComMulNetHandle (cap κ) κ C q t.1 = pure (r, t.1)) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget
      (.inr (.inr (.outer q))) (sS, sF) :=
  budgetedKernelStep_noop (r := (.inr (.inl r) : HComMulExecSpec (.inr (.inr (.outer q))))) hInv
    (closeEval_sim_outer_pure hq hprog)
    fun ω => by
      dsimp only
      rw [closeEval_real_outer, hreal ω, realOuterEval_pure]

/-- Universal `.inr (.inl (i, x))` `BudgetedKernelStep` constructor leaving the state unchanged. -/
theorem budgetedKernelStep_step_inr_inl
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : Inv (sS, sF)) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget
      (.inr (.inl (i, x))) (sS, sF) := by
  obtain ⟨hex, hsim⟩ := mkKernel_step_inr_inl cap κ C eff i x sS sF
  exact budgetedKernelStep_of_exact_pure hex hsim hInv le_rfl

/-- Universal party-port `.inl (i, x)` `BudgetedKernelStep` constructor handling the corrupt no-op
branch (`i ∈ C`) and exposing the `inl_step_inv` post-state and frame on the honest branch
(`i ∉ C`). -/
theorem budgetedKernelStep_step_inl
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : Inv (sS, sF))
    (hH : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd)
    (hOut : MulOutAgree (cap κ) C sS sF)
    (hEff : ∀ sF', InlFrame sF sF' → ∀ ω, eff sS sF' ω = eff sS sF ω)
    (hPost : i ∉ C →
      let sF' := (sF.stepInput i x).2
      SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF'.hcomAnd →
      InlFrame sF sF' →
      (∀ m q, q ≠ i → (sF'.mulSlots m).req q = (sF.mulSlots m).req q) →
      Inv (sS, sF') ∧ budget (sS, sF') ≤ budget (sS, sF)) :
    BudgetedKernelStep cap κ C Inv (mkKernel (cap κ) κ C eff) budget (.inl (i, x)) (sS, sF) := by
  refine budgetedKernelStep_of_exact_eq (mkKernel_step_inl i x hH hOut hEff)
    (closeEval_sim_inl cap κ C i x sS sF) fun y hy => ?_
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
  · exact ⟨hInv, le_rfl⟩
  · obtain ⟨hH', hfr, hq⟩ := inl_step_inv hH hi x
    exact hPost hi hH' hfr hq

end BudgetedKernelStep

private theorem fin_sum_drop_one {c mId : ℕ} (hm : mId < c) {f' f : ℕ → ℕ}
    (hself : f' mId + 1 = f mId) (hoth : ∀ m < c, m ≠ mId → f' m = f m) :
    (∑ m : Fin c, f' m.val) + 1 = ∑ m : Fin c, f m.val := by
  let mf : Fin c := ⟨mId, hm⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf),
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun m : Fin c => f m.val) (Finset.mem_univ mf),
    Finset.sum_congr rfl fun x hx =>
      hoth x.val x.isLt fun he => (Finset.mem_erase.mp hx).1 (Fin.ext he)]
  dsimp only [mf]
  omega

/-- Lowering one session's `HComMul` bad-event count at `mId < c` by `1` while keeping all other
in-bounds sessions `m < c` fixed consumes one `(2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ` budget unit. -/
theorem hComMulBudget_drop_of_sess {c κ mId : ℕ} (hm : mId < c) {f' f : ℕ → ℕ}
    (hself : f' mId + 1 = f mId) (hoth : ∀ m < c, m ≠ mId → f' m = f m) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ +
        ((∑ m : Fin c, f' m.val : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ =
      ((∑ m : Fin c, f m.val : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ := by
  rw [← fin_sum_drop_one hm hself hoth, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Recording a fresh challenge `es` at index `j < mulCheckReps κ` lowers a session's
remaining-challenge count by `1`. -/
theorem hComMulChalBudget_update_some {κ j : ℕ} (hj : j < mulCheckReps κ)
    {chal : ℕ → Option (List Bool)} (hnone : chal j = none) (es : List Bool) :
    (∑ k : Fin (mulCheckReps κ),
        if (Function.update chal j (some es) k.val).isNone then 1 else 0) + 1 =
      ∑ k : Fin (mulCheckReps κ), if (chal k.val).isNone then 1 else 0 :=
  fin_sum_drop_one (f' := fun k => if (Function.update chal j (some es) k).isNone then 1 else 0)
    (f := fun k => if (chal k).isNone then 1 else 0) hj (by simp [hnone])
    fun k _ hk => by simp [Function.update_of_ne hk]

/-! ### Universal `splitOT` helpers -/

theorem splitOT_backdoor (κ : ℕ) (C : Finset (Fin 2)) (ot : MulOTSID → FixedLenOTState)
    (e : MulEff) (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    multiOTStepBack bq (splitOT κ C ot e) =
      ((multiOTStepBack bq ot).1, splitOT κ C (multiOTStepBack bq ot).2 e) := by
  rcases bq with ⟨sid, cmd⟩
  dsimp only [multiOTStepBack, fotFixedLenBackdoor]
  have hs : (splitOT κ C ot e sid).ot.senderMsgs.isSome = (ot sid).ot.senderMsgs.isSome := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [splitOT, h0]
  have hr : (splitOT κ C ot e sid).ot.receiverChoice.isSome =
      (ot sid).ot.receiverChoice.isSome := by
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp [splitOT, h1]
  cases cmd with
  | query =>
    exact Prod.ext (by
        by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
          simp [OTState.status, splitOT, h0, h1])
      (funext fun s => by by_cases h : s = sid <;> simp [h, splitOT])
  | deliver | abort =>
    simp only [hs, hr, show (splitOT κ C ot e sid).ot.delivered = (ot sid).ot.delivered from rfl,
      show (splitOT κ C ot e sid).ot.aborted = (ot sid).ot.aborted from rfl]
    split_ifs <;> exact Prod.ext rfl (funext fun s => by by_cases h : s = sid <;> simp [h, splitOT])

theorem splitOT_send_honest {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (ot : MulOTSID → FixedLenOTState) (e : MulEff) (sp : MulSpec) (mId j : ℕ)
    (hlen : (ot ⟨sp, mId, j⟩).msgLen = mulOTLen κ) (dummy : OTMessages (List Bool)) :
    (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨e.uList κ mId j, e.m1List κ mId j⟩⟩
        (splitOT κ C ot e)).2 =
      splitOT κ C (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send dummy⟩ ot).2 e := by
  funext s
  dsimp only [multiOTStepIn, fotFixedLenInput]
  by_cases hs : s = ⟨sp, mId, j⟩
  · subst hs
    cases hn : (ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
      simp [splitOT, h0, hn, hlen,
        fitOTMessages_eq (msgs := ⟨e.uList κ mId j, e.m1List κ mId j⟩)
          (e.uList_length κ mId j) (e.m1List_length κ mId j)]
  · split_ifs <;> simp [Function.update_of_ne hs, splitOT]

theorem splitOT_choose_honest {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (ot : MulOTSID → FixedLenOTState) (e : MulEff) (sp : MulSpec) (mId j : ℕ) (dummy : Bool) :
    (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose (e.c mId j)⟩ (splitOT κ C ot e)).2 =
      splitOT κ C (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose dummy⟩ ot).2 e := by
  funext s
  dsimp only [multiOTStepIn, fotFixedLenInput]
  by_cases hs : s = ⟨sp, mId, j⟩
  · subst hs
    cases hn : (ot ⟨sp, mId, j⟩).ot.receiverChoice <;>
      simp [show (1 : Fin 2) ≠ 0 by decide, splitOT, h1, hn]
  · split_ifs <;> simp [Function.update_of_ne hs, splitOT]

theorem splitOT_input0_corrupt {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (ot : MulOTSID → FixedLenOTState) (e : MulEff)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    multiOTStepIn 0 req (splitOT κ C ot e) =
      ((multiOTStepIn 0 req ot).1, splitOT κ C (multiOTStepIn 0 req ot).2 e) := by
  rcases req with ⟨sid, x⟩
  dsimp only [multiOTStepIn, fotFixedLenInput]
  cases x with
  | send _ =>
    cases hn : (ot sid).ot.senderMsgs <;>
      simp only [splitOT, h0, ↓reduceIte, hn, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true] <;>
      exact Prod.ext rfl (funext fun s => by by_cases hs : s = sid <;> simp [splitOT, h0, hs, hn])
  | choose _ | query =>
    exact Prod.ext rfl (funext fun s => by by_cases hs : s = sid <;> simp [hs, splitOT])

/-- Receiver `query` input on OT subsession `sid` leaves the multi-session OT state unchanged. -/
theorem multiOTStepIn_query_snd (ot : MulOTSID → FixedLenOTState) (sid : MulOTSID) :
    (multiOTStepIn 1 ⟨sid, .query⟩ ot).2 = ot :=
  funext fun s => by by_cases hs : s = sid <;> simp [multiOTStepIn, fotFixedLenInput, hs]

/-- Receiver `query` reply on `splitOT` when neither party at `sid` sets `aborted`/`delivered`. -/
theorem splitOT_query_none (κ : ℕ) (C : Finset (Fin 2)) (ot : MulOTSID → FixedLenOTState)
    (e : MulEff) (sid : MulOTSID) (hab : (ot sid).ot.aborted = false)
    (hdel : (ot sid).ot.delivered = false) :
    (multiOTStepIn 1 ⟨sid, .query⟩ (splitOT κ C ot e)).1 = none := by
  simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT, hab, hdel]

/-- Reply of receiver `query` on `splitOT` when `sid` is aborted. -/
theorem splitOT_query_aborted (κ : ℕ) (C : Finset (Fin 2)) (ot : MulOTSID → FixedLenOTState)
    (e : MulEff) (sid : MulOTSID) (hab : (ot sid).ot.aborted = true) :
    (multiOTStepIn 1 ⟨sid, .query⟩ (splitOT κ C ot e)).1 = some .aborted := by
  simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT, hab]

/-- Reply of receiver `query` on `splitOT` when `0 ∉ C`, `1 ∉ C`, and `sid` is delivered. -/
theorem splitOT_query_delivered {κ mId j : ℕ} {sp : MulSpec} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (ot : MulOTSID → FixedLenOTState) (e : MulEff)
    {ms : OTMessages (List Bool)} {rc : Bool}
    (hab : (ot ⟨sp, mId, j⟩).ot.aborted = false) (hdel : (ot ⟨sp, mId, j⟩).ot.delivered = true)
    (hms : (ot ⟨sp, mId, j⟩).ot.senderMsgs = some ms)
    (hrc : (ot ⟨sp, mId, j⟩).ot.receiverChoice = some rc) :
    (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ (splitOT κ C ot e)).1 =
      some (.delivered (if e.c mId j then e.m1List κ mId j else e.uList κ mId j)) := by
  simp [multiOTStepIn, fotFixedLenInput, OTState.receiverOutput, splitOT, h0, h1, hab, hdel,
    hms, hrc, OTMessages.select]

/-! ### Common `HComMulState` abort, frame, and `Option`-update helpers

Covers `markAbort`, `stepBackdoor_abortMul_eq`, `commitListPure_frame`, `commitOT1_bank0`,
`commitOT1_bank1`, `setBitsList_frame`, `update_option_map`, and `update2_option_map`. -/

/-- Pure `abortMul mId i` state update when `mId < sF.cap` and `!(sF.mulSlots mId).delivered i`. -/
@[expose] def HComMulState.markAbort (sF : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  let slot := sF.mulSlots mId
  sF.setMul mId { slot with aborted := Function.update slot.aborted i true }

/-- `HComMulState.markAbort` leaves all multiplication slot requests unchanged. -/
@[simp, scoped grind =]
theorem HComMulState.markAbort_req (sF : HComMulState) (mId m : ℕ) (i : Fin 2) :
    ((sF.markAbort mId i).mulSlots m).req = (sF.mulSlots m).req := by
  by_cases hm : m = mId <;> simp [HComMulState.markAbort, HComMulState.setMul, hm]

/-- `HComMulState.markAbort` leaves all multiplication slot shares unchanged. -/
@[simp, scoped grind =]
theorem HComMulState.markAbort_shares (sF : HComMulState) (mId m : ℕ) (i : Fin 2) :
    ((sF.markAbort mId i).mulSlots m).shares = (sF.mulSlots m).shares := by
  by_cases hm : m = mId <;> simp [HComMulState.markAbort, HComMulState.setMul, hm]

theorem stepBackdoor_abortMul_eq {sF : HComMulState} {mId : ℕ} {i : Fin 2}
    (hm : mId < sF.cap) (hd : (sF.mulSlots mId).delivered i = false) :
    sF.stepBackdoor (.abortMul mId i) = pure (.ack, sF.markAbort mId i) := by
  simp [HComMulState.stepBackdoor, HComMulState.markAbort, hm, hd]

theorem commitListPure_frame (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState),
      (∀ q, ((commitListPure i slotFn bs n h).hcom.bank q).cap = (h.hcom.bank q).cap) ∧
      (∀ q, ((commitListPure i slotFn bs n h).hcom.bank q).opened = (h.hcom.bank q).opened) ∧
      (∀ q, q ≠ i → (commitListPure i slotFn bs n h).hcom.bank q = h.hcom.bank q) ∧
      (∀ k, (∀ t < n, k ≠ slotFn t) →
        ((commitListPure i slotFn bs n h).hcom.bank i).bits k = (h.hcom.bank i).bits k) ∧
      (∀ t < n, slotFn t < (h.hcom.bank i).cap →
        (((commitListPure i slotFn bs n h).hcom.bank i).bits (slotFn t)).isSome = true)
  | 0, _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => by omega⟩
  | n + 1, h => by
    obtain ⟨hcap, hop, hoth, hne, hsome⟩ := commitListPure_frame i slotFn bs n h
    refine ⟨commitListPure_cap i slotFn bs (n + 1) h, ?_⟩
    dsimp only [commitListPure]
    rw [stepInput_commit_eq, hcap i]
    refine ⟨fun q => by split_ifs <;> (by_cases hq : q = i <;> simp [HComAndState.setBit, hq, hop]),
      fun q hq => by split_ifs <;> simp [HComAndState.setBit, hq, hoth q hq],
      fun k hk => by
        split_ifs <;> simp [setBit_bank_self, hk n (Nat.lt_succ_self n),
          hne k fun t ht => hk t (Nat.lt_succ_of_lt ht)],
      fun t ht hlt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · split_ifs
      · by_cases he : slotFn t = slotFn n <;> simp [setBit_bank_self, he, hsome t ht' hlt]
      · exact hsome t ht' hlt
    · cases hb : ((commitListPure i slotFn bs t h).hcom.bank i).bits (slotFn t) <;>
        simp [hlt, setBit_bank_self, hb]

/-- Party-`1` `commitOT1` commitment batch leaves bank `0` unchanged. -/
theorem commitOT1_bank0 (c κ mId j : ℕ) (hS : HComAndState) :
    let zs := List.replicate (mulOTLen κ) false
    let hc1 := (hS.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
    hc2.hcom.bank 0 = hS.hcom.bank 0 := by
  intro zs hc1 hc2
  exact ((commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1).2.2.1 0
    (by decide)).trans
      ((commitListPure_frame 1 (fun _ => slotChoiceC c κ mId j) [false] 1 hS).2.2.1 0 (by decide))

/-- Party-`1` `commitOT1` commitment batch commits `slotChoiceC`/`slotRecvV` on bank `1` and frames
all other slots. -/
theorem commitOT1_bank1 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (hS : HComAndState) (hcap : (hS.hcom.bank 1).cap = c + c * mulSlotStride κ) :
    let zs := List.replicate (mulOTLen κ) false
    let hc1 := (hS.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
    ((hc2.hcom.bank 1).bits (slotChoiceC c κ mId j)).isSome = true ∧
    (∀ t < mulOTLen κ, ((hc2.hcom.bank 1).bits (slotRecvV c κ mId j t)).isSome = true) ∧
    (∀ k, k ≠ slotChoiceC c κ mId j → (∀ t < mulOTLen κ, k ≠ slotRecvV c κ mId j t) →
      (hc2.hcom.bank 1).bits k = (hS.hcom.bank 1).bits k) := by
  intro zs hc1 hc2
  obtain ⟨h1Cap, _, _, h1Ne, h1Some⟩ :=
    commitListPure_frame 1 (fun _ => slotChoiceC c κ mId j) [false] 1 hS
  obtain ⟨_, _, _, h2Ne, h2Some⟩ :=
    commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
  exact ⟨(congrArg Option.isSome
      (h2Ne _ (fun t ht => slotChoiceC_ne_slotRecvV hj hj ht))).trans
        (h1Some 0 Nat.one_pos ((slotChoiceC_lt hm hj).trans_eq hcap.symm)),
    fun t ht => h2Some t ht ((slotRecvV_lt hm hj ht).trans_eq ((h1Cap 1).trans hcap).symm),
    fun k hkC hkV => (h2Ne k hkV).trans (h1Ne k fun _ _ => hkC)⟩

theorem setBitsList_frame (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState),
      (∀ q, q ≠ i → (setBitsList h i slotFn bs n).hcom.bank q = h.hcom.bank q) ∧
      (∀ k, (∀ t < n, k ≠ slotFn t) →
        ((setBitsList h i slotFn bs n).hcom.bank i).bits k = (h.hcom.bank i).bits k) ∧
      ((∀ t₁ < n, ∀ t₂ < n, slotFn t₁ = slotFn t₂ → t₁ = t₂) →
        ∀ t < n, ((setBitsList h i slotFn bs n).hcom.bank i).bits (slotFn t) =
          some (bs.getD t false))
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by omega⟩
  | n + 1, h => by
    obtain ⟨hoth, hne, hval⟩ := setBitsList_frame i slotFn bs n h
    dsimp only [setBitsList]
    refine ⟨fun q hq => by simp [HComAndState.setBit, Function.update_of_ne hq, hoth q hq],
      fun k hk => by
        simp [setBit_bank_self, Function.update_of_ne (hk n (Nat.lt_succ_self n)),
          hne k fun t ht => hk t (Nat.lt_succ_of_lt ht)],
      fun hinj t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · have htn : slotFn t ≠ slotFn n := fun he =>
        Nat.ne_of_lt ht' (hinj t ht n (Nat.lt_succ_self n) he)
      simp only [setBit_bank_self, Function.update_of_ne htn]
      exact hval (fun a ha b hb => hinj a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)) t ht'
    · simp [setBit_bank_self]

/-- Commute `Function.update` with a constant-value `Option.map` when inserting `some`. -/
theorem update_option_map {α β γ : Type*} [DecidableEq α] (f : α → Option β) (g : α → γ)
    (k : α) (d : β) :
    Function.update (fun x => (f x).map fun _ => g x) k (some (g k)) =
      fun x => (Function.update f k (some d) x).map fun _ => g x :=
  funext fun x => by by_cases hx : x = k <;> simp [hx]

theorem update2_option_map {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → Option γ) (g : α → β → δ) (a : α) (b : β) (d : γ) :
    Function.update (fun x y => (f x y).map fun _ => g x y) a
        (Function.update (fun y => (f a y).map fun _ => g a y) b (some (g a b))) =
      fun x y => (Function.update f a (Function.update (f a) b (some d)) x y).map
        fun _ => g x y :=
  funext fun x => funext fun y => by by_cases hx : x = a <;> by_cases hy : y = b <;> simp_all

theorem isSome_update2 {α : Type*} (f : ℕ → ℕ → Option α) (m j m' j' : ℕ) (v : α)
    (h : (f m' j').isSome = true) :
    (Function.update f m (Function.update (f m) j (some v)) m' j').isSome = true := by
  by_cases hmm : m' = m <;> by_cases hjj : j' = j <;> simp_all

/-- Pure ideal state after `abortMul mId i` when `mId < sF.cap`. -/
def HComMulState.abortMulF (sF : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  if !(sF.mulSlots mId).delivered i then sF.markAbort mId i else sF

theorem stepBackdoor_abortMul_total {sF : HComMulState} {mId : ℕ} (hm : mId < sF.cap) (i : Fin 2) :
    sF.stepBackdoor (.abortMul mId i) = pure (.ack, sF.abortMulF mId i) := by
  dsimp only [HComMulState.stepBackdoor, HComMulState.abortMulF, HComMulState.markAbort]
  simp only [hm, ↓reduceIte]
  split_ifs <;> rfl

theorem abortMulF_fields (sF : HComMulState) (mId : ℕ) (i : Fin 2) :
    (sF.abortMulF mId i).corrupt = sF.corrupt ∧ (sF.abortMulF mId i).hcomAnd = sF.hcomAnd ∧
    (∀ m, ((sF.abortMulF mId i).mulSlots m).req = (sF.mulSlots m).req) ∧
    (∀ m, ((sF.abortMulF mId i).mulSlots m).shares = (sF.mulSlots m).shares) ∧
    (∀ m, ((sF.abortMulF mId i).mulSlots m).outCommitted = (sF.mulSlots m).outCommitted) ∧
    (∀ m, ((sF.abortMulF mId i).mulSlots m).delivered = (sF.mulSlots m).delivered) := by
  dsimp only [HComMulState.abortMulF, HComMulState.markAbort, HComMulState.setMul]
  split_ifs
  · refine ⟨rfl, rfl, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
      (by_cases h : m = mId <;> simp [h])
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem abortMulF_aborted_eq {sF : HComMulState} {mId m : ℕ} {i j : Fin 2}
    (hdel : j = i → m = mId → (sF.mulSlots m).delivered i = false) :
    ((sF.abortMulF mId i).mulSlots m).aborted j =
      if j = i ∧ m = mId then true else (sF.mulSlots m).aborted j := by
  dsimp only [HComMulState.abortMulF, HComMulState.markAbort, HComMulState.setMul]
  by_cases hji : j = i <;> by_cases hme : m = mId <;>
    cases hd : (sF.mulSlots mId).delivered i <;> simp_all

/-- When `delivered i = true`, `abortMulF` leaves all `aborted` flags unchanged. -/
theorem abortMulF_aborted_of_delivered {sF : HComMulState} {mId m : ℕ} {i j : Fin 2}
    (hdel : (sF.mulSlots mId).delivered i = true) :
    ((sF.abortMulF mId i).mulSlots m).aborted j = (sF.mulSlots m).aborted j := by
  simp [HComMulState.abortMulF, hdel]

/-- `abortMulF` preserves `cap`. -/
theorem abortMulF_cap (sF : HComMulState) (mId : ℕ) (i : Fin 2) :
    (sF.abortMulF mId i).cap = sF.cap := by
  dsimp only [HComMulState.cap, HComMulState.abortMulF, HComMulState.markAbort, HComMulState.setMul]
  split_ifs <;> rfl

/-- Evaluated ideal-world transition for `qIdealBack (.abortMul mId i)` followed by `pure`. -/
theorem simEval_abortMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sF : HComMulState}
    {mId : ℕ} (hm : mId < sF.cap) (i : Fin 2) (sS' : HComMulSimState) :
    simEval cap κ C simOutTag (qIdealBack (.abortMul mId i) >>= fun _ => pure (.ack, sS')) sF =
      PMF.pure (.inr (.inl .ack), (sS', sF.abortMulF mId i)) := by
  rw [simEval_qIdealBack_bind, stepBackdoor_abortMul_total hm i, ProbComp.eval_pure, PMF.pure_bind,
    simEval_pure]

/-- Evaluated ideal-world transition for `qIdealBack (.abortMul mId i)` when `delivered i = false`,
yielding `sF.markAbort mId i`. -/
theorem simEval_abortMul_markAbort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sF : HComMulState}
    {mId : ℕ} (hm : mId < sF.cap) {i : Fin 2} (hd : (sF.mulSlots mId).delivered i = false)
    (sS' : HComMulSimState) :
    simEval cap κ C simOutTag (qIdealBack (.abortMul mId i) >>= fun _ => pure (.ack, sS')) sF =
      PMF.pure (.inr (.inl .ack), (sS', sF.markAbort mId i)) := by
  rw [simEval_abortMul hm i sS', HComMulState.abortMulF, hd]
  rfl

/-- Evaluated ideal-world transition for a pure `qIdealHComBack (.hcom ⟨i, .queryCommit id⟩)`. -/
theorem simEval_queryCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2) (id : ℕ)
    (sF : HComMulState)
    (k : Option HComAndOutput → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)) :
    simEval cap κ C simOutTag (qIdealHComBack (.hcom ⟨i, .queryCommit id⟩) >>= k) sF =
      simEval cap κ C simOutTag
        (k (sF.hcomAnd.stepBackdoor (.hcom ⟨i, .queryCommit id⟩)).1) sF := by
  rw [simEval_qIdealHComBack_bind, (hcomAnd_stepBackdoor_snd_query sF.hcomAnd).1 i id]

/-- Eager outer `qHComAnd i (.queryOpen ids)` evaluation over `splitHCom` for non-user `ids`. -/
theorem realOuterEval_queryOpen_aux {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {hS hF : HComAndState} {i : Fin 2} (hi : i ∉ C)
    (hInvH : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF)
    {ids : List ℕ} (hnu : ids.all (· < cap κ) = false) (aux : Fin 2 → ℕ → Bool)
    (ot : MulOTSID → FixedLenOTState)
    (k : Option HComAndOutput → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState)) :
    realOuterEval cap κ C (qHComAnd i (.queryOpen ids) >>= k)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) =
      realOuterEval cap κ C (k (hS.stepInput i (.queryOpen ids)).1)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) := by
  rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd hi _ _)]
  dsimp only
  rw [(hcomAnd_stepInput_snd_query i _).2.1, splitHCom_queryOpen_aux hInvH aux i hnu]

/-- Pure ideal state after a successful `commitMulOut mId i` writing `b` to `idOut`. -/
def HComMulState.commitOutF (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    HComMulState :=
  (sF.setMul mId { sF.mulSlots mId with
    outCommitted := Function.update (sF.mulSlots mId).outCommitted i true }).setBankBit i idOut b

theorem commitOutF_corrupt (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    (sF.commitOutF mId i idOut b).corrupt = sF.corrupt := by
  simp [HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul]

theorem commitOutF_shares (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (m : ℕ) : ((sF.commitOutF mId i idOut b).mulSlots m).shares = (sF.mulSlots m).shares := by
  by_cases h : m = mId <;> simp [HComMulState.commitOutF, HComMulState.setBankBit,
    HComMulState.setMul, h]

theorem commitOutF_req (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (m : ℕ) : ((sF.commitOutF mId i idOut b).mulSlots m).req = (sF.mulSlots m).req := by
  by_cases h : m = mId <;> simp [HComMulState.commitOutF, HComMulState.setBankBit,
    HComMulState.setMul, h]

theorem commitOutF_hcom (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    (sF.commitOutF mId i idOut b).hcomAnd = sF.hcomAnd.setBit i idOut b := by
  simp [HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul, HComAndState.setBit]

/-- `commitOutF` preserves `cap`. -/
theorem commitOutF_cap (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    (sF.commitOutF mId i idOut b).cap = sF.cap := by
  by_cases hi : (0 : Fin 2) = i <;>
    simp [HComMulState.cap, HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul,
      hi]

theorem commitOutF_outCommitted (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (q : Fin 2) :
    ((sF.commitOutF mId i idOut b).mulSlots mId).outCommitted q =
      if q = i then true else (sF.mulSlots mId).outCommitted q := by
  by_cases hq : q = i <;>
    simp [HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul, hq]

theorem commitOutF_slot_ne {sF : HComMulState} {mId m : ℕ} (i : Fin 2) (idOut : ℕ) (b : Bool)
    (hne : m ≠ mId) : (sF.commitOutF mId i idOut b).mulSlots m = sF.mulSlots m := by
  simp [HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul, hne]

theorem commitOutF_delivered_aborted (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ)
    (b : Bool) (m : ℕ) :
    ((sF.commitOutF mId i idOut b).mulSlots m).delivered = (sF.mulSlots m).delivered ∧
    ((sF.commitOutF mId i idOut b).mulSlots m).aborted = (sF.mulSlots m).aborted := by
  by_cases h : m = mId <;>
    simp [HComMulState.commitOutF, HComMulState.setBankBit, HComMulState.setMul, h]

theorem stepInput_reqMul_eq {sF : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hm : mId < sF.cap) (hsp : sp.inBounds sF.cap = true) (hnone : (sF.mulSlots mId).req i = none) :
    sF.stepInput i (.reqMul mId sp) =
      (none, sF.setMul mId { sF.mulSlots mId with
        req := Function.update (sF.mulSlots mId).req i (some sp) }) := by
  simp [HComMulState.stepInput, hm, hsp, hnone]

theorem stepBackdoor_computeMul_corrupt {sF : HComMulState} {mId : ℕ} {sp : MulSpec}
    {a b advShare : Bool} (hm : mId < sF.cap) (hsh : (sF.mulSlots mId).shares = none)
    (hq0 : (sF.mulSlots mId).req 0 = some sp) (hq1 : (sF.mulSlots mId).req 1 = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b) (hne : sF.corrupt ≠ ∅) :
    sF.stepBackdoor (.computeMul mId advShare) =
      pure (.ack, sF.setMul mId { sF.mulSlots mId with
        shares := some (sF.corruptMulShares a b advShare) }) := by
  simp [HComMulState.stepBackdoor, hm, hsh, hq0, hq1, ha, hb, hne]

theorem stepBackdoor_commitMulOut_eq {sF : HComMulState} {mId : ℕ} {i : Fin 2} {sp : MulSpec}
    {u v : Bool} (hm : mId < sF.cap) (hq0 : (sF.mulSlots mId).req 0 = some sp)
    (hsh : (sF.mulSlots mId).shares = some (u, v))
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none) :
    sF.stepBackdoor (.commitMulOut mId i) = pure (.ack,
      sF.commitOutF mId i (if i = 0 then sp.idU else sp.idV) (if i = 0 then u else v)) := by
  simp [HComMulState.stepBackdoor, HComMulState.commitOutF, hm, hq0, hsh, hnone]

/-- Pure ideal state after corrupt party `c` registers `reqMul mId sp`, `computeMul` sets shares
`(u, v)`, and honest party `h` commits its output share. -/
def HComMulState.corruptMulCommitF (sF : HComMulState) (c h : Fin 2) (mId : ℕ) (sp : MulSpec)
    (u v : Bool) : HComMulState :=
  (sF.setMul mId { sF.mulSlots mId with
    req := Function.update (sF.mulSlots mId).req c (some sp)
    shares := some (u, v) }).commitOutF mId h (if h = 0 then sp.idU else sp.idV)
    (if h = 0 then u else v)

theorem corruptMulCommitF_fields (sF : HComMulState) (c h : Fin 2) (mId : ℕ) (sp : MulSpec)
    (u v : Bool) :
    let sF' := sF.corruptMulCommitF c h mId sp u v
    sF'.corrupt = sF.corrupt ∧
    sF'.hcomAnd = sF.hcomAnd.setBit h (if h = 0 then sp.idU else sp.idV) (if h = 0 then u else v) ∧
    (sF'.mulSlots mId).req = Function.update (sF.mulSlots mId).req c (some sp) ∧
    (sF'.mulSlots mId).shares = some (u, v) ∧
    (sF'.mulSlots mId).outCommitted h = true ∧
    (sF'.mulSlots mId).delivered = (sF.mulSlots mId).delivered ∧
    (sF'.mulSlots mId).aborted = (sF.mulSlots mId).aborted := by
  dsimp only [HComMulState.corruptMulCommitF]
  refine ⟨commitOutF_corrupt .., commitOutF_hcom .., ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [commitOutF_req, commitOutF_shares, commitOutF_outCommitted,
      (commitOutF_delivered_aborted ..).1, (commitOutF_delivered_aborted ..).2, HComMulState.setMul]

theorem corruptMulCommitF_slot_ne {sF : HComMulState} {mId m : ℕ} (c h : Fin 2) (sp : MulSpec)
    (u v : Bool) (hne : m ≠ mId) :
    (sF.corruptMulCommitF c h mId sp u v).mulSlots m = sF.mulSlots m :=
  (commitOutF_slot_ne h _ _ hne).trans (by simp [HComMulState.setMul, hne])

/-- Simulator evaluation of the 3-step corrupt-party `reqMul`/`computeMul`/`commitMulOut`
sequence. -/
theorem simEval_corruptMulCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {c h : Fin 2}
    {mId : ℕ} {sp : MulSpec} {a b advShare : Bool} {sF : HComMulState} {sS' : HComMulSimState}
    {r : MulNetR} (hc : c ∈ C) (hne : h ≠ c) (hcor : sF.corrupt = C)
    (hm : mId < sF.cap) (hsp : sp.inBounds sF.cap = true)
    (hrcN : (sF.mulSlots mId).req c = none) (hrh : (sF.mulSlots mId).req h = some sp)
    (hshN : (sF.mulSlots mId).shares = none)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hbitOut : (sF.hcomAnd.hcom.bank h).bits (if h = 0 then sp.idU else sp.idV) = none) :
    let sh := sF.corruptMulShares a b advShare
    simEval cap κ C simOutTag (do
        let _ ← qIdealParty c (.reqMul mId sp)
        let _ ← qIdealBack (.computeMul mId advShare)
        let _ ← qIdealBack (.commitMulOut mId h)
        pure (r, sS')) sF =
      PMF.pure (.inr (.inl r), (sS', sF.corruptMulCommitF c h mId sp sh.1 sh.2)) := by
  intro sh
  have hq : ∀ q : Fin 2, (Function.update (sF.mulSlots mId).req c (some sp)) q = some sp := by
    intro q
    rcases eq_or_ne q c with rfl | hqc
    · simp
    · have : q = h := by fin_cases q <;> fin_cases c <;> fin_cases h <;> simp_all
      simp [this, Function.update_of_ne hne, hrh]
  rw [simEval_qIdealParty_bind simOutTag hc, stepInput_reqMul_eq hm hsp hrcN,
    simEval_qIdealBack_bind simOutTag,
    stepBackdoor_computeMul_corrupt (a := a) (b := b)
      (by simpa [HComMulState.cap, HComMulState.setMul] using hm)
      (by simp [HComMulState.setMul, hshN]) (by simpa [HComMulState.setMul] using hq 0)
      (by simpa [HComMulState.setMul] using hq 1) (by simpa [HComMulState.setMul] using ha)
      (by simpa [HComMulState.setMul] using hb)
      (by simpa [HComMulState.setMul, hcor] using Finset.ne_empty_of_mem hc)]
  simp only [ProbComp.eval_pure, PMF.pure_bind, HComMulState.setMul, Function.update_self,
    Function.update_idem, simEval_qIdealBack_bind]
  rw [stepBackdoor_commitMulOut_eq (mId := mId) (i := h) (sp := sp) (u := sh.1) (v := sh.2)
      (by simpa [HComMulState.cap] using hm) (by simpa using hq 0)
      (by simp [sh, HComMulState.corruptMulShares])
      (by simpa using hbitOut),
    ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
  rfl

/-- Pure ideal state after `deliverMul mId i` succeeds. -/
def HComMulState.deliverF (sF : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  sF.setMul mId { sF.mulSlots mId with
    delivered := Function.update (sF.mulSlots mId).delivered i true }

theorem deliverF_fields (sF : HComMulState) (mId : ℕ) (i : Fin 2) :
    (sF.deliverF mId i).corrupt = sF.corrupt ∧ (sF.deliverF mId i).hcomAnd = sF.hcomAnd ∧
    (∀ m, ((sF.deliverF mId i).mulSlots m).req = (sF.mulSlots m).req) ∧
    (∀ m, ((sF.deliverF mId i).mulSlots m).shares = (sF.mulSlots m).shares) ∧
    (∀ m, ((sF.deliverF mId i).mulSlots m).outCommitted = (sF.mulSlots m).outCommitted) ∧
    (∀ m, ((sF.deliverF mId i).mulSlots m).aborted = (sF.mulSlots m).aborted) := by
  dsimp only [HComMulState.deliverF, HComMulState.setMul]
  refine ⟨rfl, rfl, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
    (by_cases h : m = mId <;> simp [h])

theorem deliverF_delivered (sF : HComMulState) (mId m : ℕ) (i j : Fin 2) :
    ((sF.deliverF mId i).mulSlots m).delivered j =
      if m = mId ∧ j = i then true else (sF.mulSlots m).delivered j := by
  by_cases hme : m = mId <;> by_cases hji : j = i <;>
    simp [HComMulState.deliverF, HComMulState.setMul, hme, hji]

theorem deliverF_slot_ne {sF : HComMulState} {mId m : ℕ} (i : Fin 2) (hne : m ≠ mId) :
    (sF.deliverF mId i).mulSlots m = sF.mulSlots m := by
  simp [HComMulState.deliverF, HComMulState.setMul, hne]

/-- `deliverF` preserves `cap`. -/
theorem deliverF_cap (sF : HComMulState) (mId : ℕ) (i : Fin 2) :
    (sF.deliverF mId i).cap = sF.cap := by
  simp [HComMulState.cap, HComMulState.deliverF, HComMulState.setMul]

theorem stepBackdoor_deliverMul_eq {sF : HComMulState} {mId : ℕ} {i : Fin 2} {sp : MulSpec}
    {u v : Bool} (hm : mId < sF.cap) (hab : (sF.mulSlots mId).aborted i = false)
    (hq0 : (sF.mulSlots mId).req 0 = some sp) (hsh : (sF.mulSlots mId).shares = some (u, v))
    (hoc0 : (0 : Fin 2) ∈ sF.corrupt ∨ (sF.mulSlots mId).outCommitted 0 = true)
    (hoc1 : (1 : Fin 2) ∈ sF.corrupt ∨ (sF.mulSlots mId).outCommitted 1 = true)
    (hb0 : (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u)
    (hb1 : (sF.hcomAnd.hcom.bank 1).bits sp.idV = some v) :
    sF.stepBackdoor (.deliverMul mId i) = pure (.ack, sF.deliverF mId i) := by
  cases hdel : (sF.mulSlots mId).delivered i
  · simp [HComMulState.stepBackdoor, HComMulState.deliverF, hm, hab, hdel, hq0, hsh, hoc0, hoc1,
      hb0, hb1]
  · have hupd : Function.update (sF.mulSlots mId).delivered i true = (sF.mulSlots mId).delivered :=
      Function.update_eq_self_iff.mpr hdel.symm
    simp [HComMulState.stepBackdoor, HComMulState.deliverF, HComMulState.setMul, hm, hdel, hupd]

private theorem c1_linPair_allCommitted {b : HComState} {s1 s2 : ℕ} (e : Bool)
    (h1 : (b.bits s1).isSome = true) (h2 : (b.bits s2).isSome = true) :
    b.allCommitted (s1 :: (if e then [s2] else [])) = true := by
  cases e <;> simp [HComState.allCommitted, h1, h2]

private theorem c1_linPair_splitHCom {c extCap : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {hS hF : HComAndState} {aux : Fin 2 → ℕ → Bool}
    {s1 s2 : ℕ} (e : Bool) (hge1 : c ≤ s1) (hge2 : c ≤ s2)
    (h1 : ((hS.hcom.bank 0).bits s1).isSome = true)
    (h2 : ((hS.hcom.bank 0).bits s2).isSome = true) :
    let b := (splitHCom c extCap C hS hF aux).hcom.bank 0
    let ids := s1 :: (if e then [s2] else [])
    b.allCommitted ids = true ∧
      xorBits b.bits ids = (aux 0 s1 ^^ (e && aux 0 s2)) := by
  have hb1 := splitHCom_bits_aux_some (extCap := extCap) (hF := hF) (aux := aux) h0 hge1 h1
  have hb2 := splitHCom_bits_aux_some (extCap := extCap) (hF := hF) (aux := aux) h0 hge2 h2
  refine ⟨c1_linPair_allCommitted e (by simp [hb1]) (by simp [hb2]), ?_⟩
  cases e <;> simp [xorBits_cons, xorBits_nil, hb1, hb2]

/-- Commute `openCheckPairPure` past `splitHCom` for `respondChal1` and `sendChal2`. -/
theorem c1_openCheckPair_splitHCom {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (hj : j < mulCheckReps κ)
    (hS hF : HComAndState) (ef : MulEff)
    (idx : ℕ → ℕ) (hidx : ∀ t < mulCheckReps κ, idx t < 2 * mulCheckReps κ)
    (linY linA : ℕ → Bool → List ℕ) (es ys as : List Bool)
    (hRS : ((hS.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmRS : ∀ t < 2 * mulCheckReps κ,
      ((hS.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmUS : ∀ t < mulOTLen κ,
      ((hS.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true)
    (hY : ∀ t e, linY t e = slotMaskR c κ mId j (idx t) :: (if e then [slotR c κ mId] else []))
    (hA : ∀ t e, linA t e =
      slotMaskU c κ mId j (idx t + 1) :: (if e then [slotMaskU c κ mId j 0] else []))
    (hys : ∀ t < mulCheckReps κ,
      ys.getD t false = (ef.mR mId j (idx t) ^^ (es.getD t false && ef.r mId)))
    (has : ∀ t < mulCheckReps κ,
      as.getD t false = (ef.mU mId j (idx t + 1) ^^ (es.getD t false && ef.mU mId j 0))) :
    openCheckPairPure linY linA es (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C hS hF (ef.aux c κ)) =
      splitHCom c (c + c * mulSlotStride κ) C
        (setOpenedPairLoop linY linA es ys as (mulCheckReps κ) hS) hF (ef.aux c κ) := by
  have hidxU t (ht : t < mulCheckReps κ) : idx t + 1 < mulOTLen κ :=
    Nat.succ_lt_succ (hidx t ht)
  have hpY t (ht : t < mulCheckReps κ) := c1_linPair_splitHCom
    (extCap := c + c * mulSlotStride κ) (hF := hF) (aux := ef.aux c κ) h0 (es.getD t false)
    (c_le_slotMaskR c κ mId j (idx t)) (c_le_slotR c κ mId) (hmRS _ (hidx t ht)) hRS
  have hpA t (ht : t < mulCheckReps κ) := c1_linPair_splitHCom
    (extCap := c + c * mulSlotStride κ) (hF := hF) (aux := ef.aux c κ) h0 (es.getD t false)
    (c_le_slotMaskU c κ mId j (idx t + 1)) (c_le_slotMaskU c κ mId j 0) (hmUS _ (hidxU t ht))
    (hmUS 0 (Nat.zero_lt_succ _))
  rw [openCheckPairPure_eq_setOpenedPairLoop (ys := ys) (as := as)
    (fun t ht => hY t _ ▸ (hpY t ht).1) (fun t ht => hA t _ ▸ (hpA t ht).1)
    (fun t ht => by
      simp only [hY, (hpY t ht).2, hys t ht, MulEff.aux,
        decodeAuxBit0_slotMaskR _ _ _ hj (hidx t ht), decodeAuxBit0_slotR])
    (fun t ht => by
      simp only [hA, (hpA t ht).2, has t ht, MulEff.aux,
        decodeAuxBit0_slotMaskU _ _ _ hj (hidxU t ht),
        decodeAuxBit0_slotMaskU _ _ _ hj (Nat.zero_lt_succ _)])]
  exact splitHCom_setOpenedPairLoop_aux hF _ _ _ _ _ _ _ _
    (fun t _ => by simp [hY, List.all_cons, Nat.not_lt.mpr (c_le_slotMaskR _ _ _ _ _)])
    (fun t _ => by simp [hA, List.all_cons, Nat.not_lt.mpr (c_le_slotMaskU _ _ _ _ _)])

private theorem splitHCom_slotChoiceC_bits {c extCap κ mId : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) {k : ℕ} (hk : k < mulCheckReps κ)
    (hC : ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true) :
    ((splitHCom c extCap C hS hF (ef.aux c κ)).hcom.bank 1).bits (slotChoiceC c κ mId k) =
      some (ef.c mId k) :=
  (splitHCom_bits_aux_some h1 (c_le_slotChoiceC c κ mId k) hC).trans
    (congrArg some (decodeAuxBit1_slotChoiceC c κ mId hk ef.c ef.rV))

/-- Party-`1` `linE` commitment and XOR value in `splitHCom` for honest `1 ∉ C`. -/
theorem splitHCom_linE_spec {c extCap κ mId idB : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) {b : Bool} (hidB : idB < c)
    (hb : (hF.hcom.bank 1).bits idB = some b)
    (hC : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true) :
    let bk := (splitHCom c extCap C hS hF (ef.aux c κ)).hcom.bank 1
    bk.allCommitted (linE c κ mId idB) = true ∧
      xorBits bk.bits (linE c κ mId idB) = (xorRange (ef.c mId) (mulCheckReps κ) ^^ b) := by
  dsimp only
  have hCb k hk := splitHCom_slotChoiceC_bits (extCap := extCap) (hF := hF) h1 ef hk (hC k hk)
  have hB : ((splitHCom c extCap C hS hF (ef.aux c κ)).hcom.bank 1).bits idB = some b :=
    (splitHCom_bits_user_honest h1 hidB).trans hb
  refine ⟨(allCommitted_eq_true_iff ..).mpr fun id hid => ?_, ?_⟩
  · simp only [linE, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
    rcases hid with ⟨k, hk, rfl⟩ | rfl
    · simp [hCb k hk]
    · simp [hB]
  · rw [xorBits_linE, hB, Option.getD_some]
    exact congrArg (· ^^ b) (xorRange_congr fun k hk => by simp [hCb k hk])

/-- Party-`1` `linCheckV` commitment and zero-XOR check in `splitHCom` after committing `vStar`
at `idV`, for honest `1 ∉ C`. -/
theorem splitHCom_linCheckV_spec {c extCap κ mId idV : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) (d vStar : Bool) (hidV : idV < c)
    (hV : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotRecvV c κ mId k 0)).isSome = true)
    (hC : ∀ k < mulCheckReps κ, ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true)
    (hv : (xorRange (fun k => ef.rV mId k 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) = vStar) :
    let bk := (splitHCom c extCap C hS (hF.setBit 1 idV vStar) (ef.aux c κ)).hcom.bank 1
    bk.allCommitted (linCheckV c κ mId idV d) = true ∧
      xorBits bk.bits (linCheckV c κ mId idV d) = false := by
  intro bk
  have hCb k hk : bk.bits (slotChoiceC c κ mId k) = some (ef.c mId k) :=
    splitHCom_slotChoiceC_bits (extCap := extCap) (hF := hF.setBit 1 idV vStar) h1 ef hk (hC k hk)
  have hVb k (hk : k < mulCheckReps κ) :
      bk.bits (slotRecvV c κ mId k 0) = some (ef.rV mId k 0) :=
    (splitHCom_bits_aux_some h1 (c_le_slotRecvV c κ mId k 0) (hV k hk)).trans
      (congrArg some (decodeAuxBit1_slotRecvV c κ mId hk (Nat.succ_pos _) ef.c ef.rV))
  have hIdV : bk.bits idV = some vStar := by
    simp [bk, splitHCom_bits_user_honest h1 hidV, setBit_bank_self]
  refine ⟨(allCommitted_eq_true_iff ..).mpr fun id hid => ?_, ?_⟩
  · simp only [linCheckV, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
    rcases hid with (⟨k, hk, rfl⟩ | h) | rfl
    · simp [hVb k hk]
    · cases d
      · exact False.elim (List.not_mem_nil h)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
        simp [hCb k (List.mem_range.mp hk)]
    · simp [hIdV]
  · rw [xorBits_linCheckV, hIdV, Option.getD_some,
      xorRange_congr (f := fun k => (bk.bits (slotRecvV c κ mId k 0)).getD false)
        (g := fun k => ef.rV mId k 0) (fun k hk => by simp [hVb k hk]),
      xorRange_congr (f := fun k => (bk.bits (slotChoiceC c κ mId k)).getD false)
        (g := ef.c mId) (fun k hk => by simp [hCb k hk]), hv, Bool.xor_self]

end Cslib.Crypto.Protocols.UC
