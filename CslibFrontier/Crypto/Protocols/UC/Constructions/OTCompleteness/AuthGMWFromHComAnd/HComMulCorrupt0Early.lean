/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0State
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.UpdateSimp

/-!
# Corrupt-Party-`0` Step Drivers and Early Transitions (`hComMulProtocol`)

Proves the budgeted `C0Step` intertwining obligation for `0 ∈ C ∧ 1 ∉ C` on the universal ports
and honest party `1`'s early OT actions in the `(fHComAnd, fotFixedLen.multiSession)`-hybrid,
static-corruption, pull-only, call-bounded UC model. `HComMulCorrupt0Mid` completes the middle
honest party-`1` barrier and challenge steps, while the remaining late party-`1` Beaver/output
transitions and corrupt-`0` `CloseTo` / `Realizes` proof remain open under `#1212`.

## Main definitions

* `C0Step`: single-step budgeted `CloseTo` obligation for the `0 ∈ C ∧ 1 ∉ C` kernel.

## Main results

* `c0Step_det`, `c0Step_uniformList_bad`, `c0_outer_noop`, `c0_outer_noop_pure`: step constructors.
* `c0BranchOk_congr_bank0`, `c0HonestIdx_congr`: `bank 0` bit congruence helpers.
* `c0Inv_update_sess`, `c0Inv_update_p1`, `c0Sess_of_not_allReady`: invariant update helpers.
* `c0_step_sub0`, `c0_step_inl`, `c0_step_inr_inl`, `c0_step_sub1`, `c0_step_p0_corrupt`:
  universal port and corrupt party-`0` outer transitions.
* `c0_step_startOT1`, `c0_step_commitOT1`: honest party-`1` early OT transitions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### `C0Step` predicate and compact step constructors -/

/-- Single-step budgeted `CloseTo` obligation for the `0 ∈ C ∧ 1 ∉ C` kernel. -/
@[expose] def C0Step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (s : HComMulSimState × HComMulState) : Prop :=
  BudgetedKernelStep cap κ C (C0Inv (cap κ) κ C) (c0Kernel (cap κ) κ C) (c0Budget (cap κ) κ) q s

theorem c0Step_of_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    (hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C) q s)
    (hkeep : ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
      C0Inv (cap κ) κ C y.2 ∧ c0Budget (cap κ) κ y.2 ≤ c0Budget (cap κ) κ s) :
    C0Step cap κ C q s :=
  budgetedKernelStep_of_exact hex hkeep

theorem c0Step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (c0Eff (cap κ) κ s'.1 s'.2 ω)))
    (hInv' : C0Inv (cap κ) κ C s') (hbud : c0Budget (cap κ) κ s' ≤ c0Budget (cap κ) κ s) :
    C0Step cap κ C q s :=
  budgetedKernelStep_det hsim hreal hInv' hbud

theorem c0Step_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState} {r : HComMulExecSpec q} (hInv : C0Inv (cap κ) κ C s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s.1 s.2 (c0Eff (cap κ) κ s.1 s.2 ω))) :
    C0Step cap κ C q s :=
  budgetedKernelStep_noop hInv hsim hreal

/-- Budgeted no-op `C0Step` constructor for outer network queries `.inr (.inr (.outer q))`. -/
theorem c0_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) (r : MulNetR)
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (hsim : simEval cap κ C simOutTag prog sF = PMF.pure (.inr (.inl r), (sS, sF)))
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q t.1) t.2 =
        PMF.pure (.inr (.inl r), t)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) :=
  budgetedKernelStep_outer_noop hInv r hq hsim hreal

/-- Budgeted no-op `C0Step` for pure outer queries returning `(r, sS)` and `(r, t.1)`. -/
theorem c0_outer_noop_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) (r : MulNetR)
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (hprog : prog = pure (r, sS))
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)
      hComMulNetHandle (cap κ) κ C q t.1 = pure (r, t.1)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) :=
  budgetedKernelStep_outer_noop_pure hInv r hq hprog hreal

theorem c0Step_uniformList_bad {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    {rFn : List Bool → HComMulExecSpec q}
    {sFn : List Bool → HComMulSimState × HComMulState}
    (bad : List Bool) (δ : ℝ≥0∞)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        (uniformList (mulCheckReps κ)).bind fun ls => PMF.pure (rFn ls, sFn ls))
    (hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C) q s)
    (hbud : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + δ ≤ c0Budget (cap κ) κ s)
    (hgood : ∀ ls, ls.length = mulCheckReps κ → ls ≠ bad →
      C0Inv (cap κ) κ C (sFn ls) ∧ c0Budget (cap κ) κ (sFn ls) ≤ δ) :
    C0Step cap κ C q s := fun k₁ k₂ hIH => by
  dsimp only [KernelStepEq] at hex
  uc_norm! [← PMF.bind_bind, hex, hsim]
  refine closeTo_bind_uniformList_singleton bad hbud fun ls hls hne => ?_
  obtain ⟨hI, hB⟩ := hgood ls (length_of_mem_support_uniformList hls) hne
  exact (hIH (rFn ls) (sFn ls) hI).mono hB

/-- Congruence of `mkRealState` on `c` and `rV` when `(r, mR, mU)` agree. -/
private theorem c0_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {e₁ e₂ : MulEff}
    (hot : C0OTInv κ sS.hyb.p1 sS.ot) (hsupp : C0Bank1Supp c κ sS.hyb.p1 sS.hcom)
    (hrvCh : ∀ m j, (sS.hyb.p1.recvV m j).isSome = true → (sS.hyb.p1.choice m j).isSome = true)
    (hr : e₁.r = e₂.r) (hmR : e₁.mR = e₂.mR) (hmU : e₁.mU = e₂.mU)
    (hc : ∀ m j, (sS.hyb.p1.choice m j).isSome = true → e₁.c m j = e₂.c m j)
    (hv : ∀ m j t, (sS.hyb.p1.recvV m j).isSome = true → t < mulOTLen κ →
      e₁.rV m j t = e₂.rV m j t) :
    mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂ :=
  mkRealState_congr (fun _ m _ => congrFun hr m)
    (fun _ m j t _ _ => congrFun (congrFun (congrFun hmR m) j) t)
    (fun _ m j t _ _ => congrFun (congrFun (congrFun hmU m) j) t)
    (fun _ => hc) (fun _ => hv)
    (fun i _ id hge hs => by
      fin_cases i
      · dsimp only [MulEff.aux, decodeAuxBit0]
        rw [hr, hmR, hmU]
      · rcases hsupp id hge hs with ⟨m, _, j, hj, hrv, rfl | ⟨t, ht, rfl⟩⟩
        · simp only [MulEff.aux, decodeAuxBit1_slotChoiceC c κ m hj]
          exact hc m j (hrvCh m j hrv)
        · simp only [MulEff.aux, decodeAuxBit1_slotRecvV c κ m hj ht]
          exact hv m j t hrv ht)
    (fun _ sid _ => ⟨congrFun hr sid.mId,
      fun t _ => congrFun (congrFun (congrFun hmR sid.mId) sid.rep) t,
      fun t _ => congrFun (congrFun (congrFun hmU sid.mId) sid.rep) t⟩)
    (fun _ sid hrc => hc sid.mId sid.rep (hot.recvImp sid hrc))

/-- Helper for `mkRealState` after updating `p1.aborted mId := true` and `sF.markAbort mId 1`. -/
theorem c0_mkReal_abort1 {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (sS : HComMulSimState) (sF : HComMulState) (mId : ℕ) (e : MulEff) :
    mkRealState c κ C
      { sS with hyb := { sS.hyb with p1 :=
          { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } }
      (sF.markAbort mId 1) e =
      (⟨sS.hyb.p0, { mkP1 κ sS.hyb.p1 sF e with
          aborted := Function.update sS.hyb.p1.aborted mId true }⟩,
       (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ),
        splitOT κ C sS.ot e)) := by
  simp only [mkRealState, h0, h1, ↓reduceIte, mkP1, HComMulState.markAbort_req,
    HComMulState.markAbort_shares]
  rfl

/-- `c0BranchOk` depends on `h` only through `(h.hcom.bank 0).bits`. -/
theorem c0BranchOk_congr_bank0 {c κ : ℕ} {h₁ h₂ : HComAndState}
    {ot : MulOTSID → FixedLenOTState} {sp : MulSpec} {m j : ℕ} {b : Bool}
    (hb0 : (h₁.hcom.bank 0).bits = (h₂.hcom.bank 0).bits) :
    c0BranchOk c κ h₁ ot sp m j b = c0BranchOk c κ h₂ ot sp m j b := by
  simp only [c0BranchOk, c0BaseOk, c0MaskOk, c0BitR, c0BitMaskR, c0BitMaskU, hb0]

/-- `c0HonestIdx` depends on `sS` only through `p1.req m`, `ot`, and `(hcom.hcom.bank 0).bits`. -/
theorem c0HonestIdx_congr {c κ : ℕ} {sS₁ sS₂ : HComMulSimState} {m : ℕ}
    (hreq : sS₁.hyb.p1.req m = sS₂.hyb.p1.req m) (hot : sS₁.ot = sS₂.ot)
    (hb0 : (sS₁.hcom.hcom.bank 0).bits = (sS₂.hcom.hcom.bank 0).bits) :
    c0HonestIdx c κ sS₁ m = c0HonestIdx c κ sS₂ m := by
  simp only [c0HonestIdx, hreq, hot, c0SessHonest, c0BranchOk_congr_bank0 hb0]

/-- Single-session `C0Inv` frame update when only session `mId` of `(p1, sF.mulSlots)` and
optionally `(hcom, sF.hcomAnd)` change with `bank 1` bits, `choice`, and `recvV` fixed. -/
theorem c0Inv_update_sess {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF sF' : HComMulState} {p1' : MulP1State} {hcom' : HComAndState}
    (hInv : C0Inv c κ C (sS, sF)) (hcor : sF'.corrupt = C)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C hcom' sF'.hcomAnd)
    (hb0 : OptExt (sS.hcom.hcom.bank 0).bits (hcom'.hcom.bank 0).bits)
    (hb1 : (hcom'.hcom.bank 1).bits = (sS.hcom.hcom.bank 1).bits)
    (hb1F : OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits)
    (hch : p1'.choice = sS.hyb.p1.choice) (hrv : p1'.recvV = sS.hyb.p1.recvV)
    (hothP1 : ∀ m, m ≠ mId → C0SessInv.P1SameAt sS.hyb.p1 p1' m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hself : C0SessInv c κ { sS with hcom := hcom' } { sF with hcomAnd := sF'.hcomAnd } mId →
      C0SessInv c κ { sS with hyb := { sS.hyb with p1 := p1' }, hcom := hcom' } sF' mId) :
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := p1' }, hcom := hcom' }, sF') := by
  refine ⟨hcor, hH', ⟨hInv.ot.msgLen, hInv.ot.msgsLen, fun sid h => by
      dsimp only
      rw [hch]
      exact hInv.ot.recvImp sid h⟩,
    fun id hge hid => by
      dsimp only
      rw [hrv]
      exact hInv.bank1Supp id hge (hb1 ▸ hid), fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    exact hself ((hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl hb0 hb1F
      (OptExt.refl _) (fun _ _ => congrFun hb1 _) (fun _ _ _ _ => congrFun hb1 _))
  · exact (hInv.sess m).frame (hothP1 m hmm) (hothSl m hmm) hb0 hb1F
      (OptExt.refl _) (fun _ _ => congrFun hb1 _) (fun _ _ _ _ => congrFun hb1 _)

/-- Single-session `C0Inv` update when only `p1` changes at session `mId` with `choice` and
`recvV` preserved. -/
theorem c0Inv_update_p1 {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {p1' : MulP1State}
    (hInv : C0Inv c κ C (sS, sF)) (hch : p1'.choice = sS.hyb.p1.choice)
    (hrv : p1'.recvV = sS.hyb.p1.recvV)
    (hothP1 : ∀ m, m ≠ mId → C0SessInv.P1SameAt sS.hyb.p1 p1' m)
    (hself : C0SessInv c κ sS sF mId →
      C0SessInv c κ { sS with hyb := { sS.hyb with p1 := p1' } } sF mId) :
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := p1' } }, sF) :=
  c0Inv_update_sess hInv hInv.corruptEq hInv.hcom (OptExt.refl _) rfl (OptExt.refl _)
    hch hrv hothP1 (fun _ _ => rfl) hself

/-! ### Universal ports: `sub0`, `inl`, `inr.inl`, `sub1`, and corrupt `P0` outer -/

theorem c0_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.sub 0 subQ))) (sS, sF) := by
  have ⟨hH', hfr⟩ := splitHCom_sub0_inv hInv.hcom subQ
  have hEff : ∀ hS' hF', Sub0Frame C sS.hcom sF.hcomAnd hS' hF' →
      ∀ ω, c0Eff (cap κ) κ { sS with hcom := hS' } { sF with hcomAnd := hF' } ω =
        c0Eff (cap κ) κ sS sF ω := fun hS' hF' hf ω =>
    hInv.eff_eq_of_ext (sS' := { sS with hcom := hS' }) (sF' := { sF with hcomAnd := hF' })
      rfl rfl rfl rfl rfl (hf.bitsExtS 0) (hf.bitsExtF 1) (OptExt.refl _) ω
  refine c0Step_of_exact (mkKernel_step_sub0 subQ hInv.hcom hEff) fun y hy => ?_
  replace hy := (congrArg (y ∈ PMF.support ·)
    (closeEval_sim_sub0 cap κ C subQ sS sF (hInv.hcom.capF 0))).mp hy
  rw [PMF.mem_support_pure_iff] at hy
  subst hy
  refine ⟨⟨hInv.corruptEq, hH', hInv.ot, fun id hge hs => ?_, fun m => ?_⟩, le_rfl⟩
  · exact hInv.bank1Supp id hge ((hfr.honestBitsS 1 h1) ▸ hs)
  · exact (hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl (hfr.bitsExtS 0) (hfr.bitsExtF 1)
      (OptExt.refl _) (fun _ _ => congrFun (hfr.honestBitsS 1 h1) _)
      (fun _ _ _ _ => congrFun (hfr.honestBitsS 1 h1) _)

theorem c0_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (i : Fin 2) (x : HComMulInput)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inl (i, x)) (sS, sF) :=
  budgetedKernelStep_step_inl i x hInv hInv.hcom (hInv.toMulOutAgree h0)
    (fun sF' hf ω => hInv.eff_eq_of_ext (sS' := sS) (sF' := sF')
      rfl rfl rfl rfl rfl (OptExt.refl _) (hf.bitsExtF 1) (OptExt.refl _) ω)
    fun hi hH' hfr hq0 => by
      have h0ne : (0 : Fin 2) ≠ i := fun he => hi (he ▸ h0)
      have hcap : sF.cap = cap κ := hInv.hcom.capF 0
      refine ⟨⟨hfr.corruptEq.trans hInv.corruptEq, hH', hInv.ot, hInv.bank1Supp, fun m => ?_⟩,
        le_rfl⟩
      have hs := hInv.sess m
      exact { hs with
        req1Bounds := fun sp hr => (hfr.reqOther m 1 sp hr).elim (hs.req1Bounds sp)
          (fun hb => hcap ▸ hb)
        reqSim := fun sp hr => hfr.reqExt m 1 sp (hs.reqSim sp hr)
        beaverEImp := fun e he => by
          obtain ⟨hc2, hhi, hb⟩ := hs.beaverEImp e he
          exact ⟨hc2, hhi, fun sp hr => (hfr.bitsExtF 1).isSome (hb sp hr)⟩
        beaverVNone := fun hv => by
          rw [hq0 m 0 h0ne, hfr.sharesEq m]
          exact hs.beaverVNone hv
        beaverVSome := fun hv => by
          rcases hs.beaverVSome hv with ⟨sp, e, a, u, v, hr, he, hr0, ha, hsh, hu, hbv, hoc⟩
          exact ⟨sp, e, a, u, v, hr, he, (hq0 m 0 h0ne).trans hr0, ha,
            (hfr.sharesEq m).trans hsh, hu, hfr.bitsExtF 1 _ _ hbv,
            (congrFun (hfr.outComEq m) 1).trans hoc⟩
        delivEq := by
          rw [hfr.delivEq m]
          exact hs.delivEq
        abortEq := by
          rw [hfr.abortEq m]
          exact hs.abortEq }

theorem c0_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inl (i, x))) (sS, sF) :=
  budgetedKernelStep_step_inr_inl i x hInv

/-- Replacing the single OT session `sid` by `st'` preserves `C0OTInv` and only extends
`senderMsgs` (`OptExt`) when `st'` keeps `msgLen` and `receiverChoice`, any `senderMsgs` of `st'`
have length `mulOTLen κ`, and `st'` retains `senderMsgs` already set at `sid`. -/
private theorem c0OTInv_update {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (hot : C0OTInv κ p1 ot) (sid : MulOTSID) (st' : FixedLenOTState)
    (hml : st'.msgLen = (ot sid).msgLen)
    (hrc : st'.ot.receiverChoice = (ot sid).ot.receiverChoice)
    (hlen : ∀ m, st'.ot.senderMsgs = some m →
      m.m₀.length = mulOTLen κ ∧ m.m₁.length = mulOTLen κ)
    (hsm : ∀ m, (ot sid).ot.senderMsgs = some m → st'.ot.senderMsgs = some m) :
    C0OTInv κ p1 (Function.update ot sid st') ∧
      OptExt (fun s => (ot s).ot.senderMsgs)
        (fun s => (Function.update ot sid st' s).ot.senderMsgs) :=
  ⟨⟨fun s => by by_cases h : s = sid <;> simp [h, hml, hot.msgLen],
    fun s m hm => by
      by_cases h : s = sid
      · exact hlen m (by simpa [h] using hm)
      · exact hot.msgsLen s m (by simpa [h] using hm),
    fun s hs => by by_cases h : s = sid <;> simp_all [hot.recvImp]⟩,
   fun s m hm => by by_cases h : s = sid <;> simp_all⟩

private theorem c0Inv_of_ot_ext {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : C0Inv c κ C (sS, sF)) {ot' : MulOTSID → FixedLenOTState}
    (hot' : C0OTInv κ sS.hyb.p1 ot')
    (hext : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs)) :
    C0Inv c κ C ({ sS with ot := ot' }, sF) :=
  ⟨hInv.corruptEq, hInv.hcom, hot', hInv.bank1Supp, fun m =>
    (hInv.sess m).frame (C0SessInv.P1SameAt.refl _ _) rfl
      (OptExt.refl _) (OptExt.refl _) hext (fun _ _ => rfl) (fun _ _ _ _ => rfl)⟩

private theorem c0OTInv_send0 {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (hot : C0OTInv κ p1 ot) (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    let ot' := (multiOTStepIn 0 req ot).2
    C0OTInv κ p1 ot' ∧ OptExt (fun s => (ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs) := by
  rcases req with ⟨sid, msgs | _ | _⟩ <;> dsimp only [multiOTStepIn, fotFixedLenInput]
  · cases hn : (ot sid).ot.senderMsgs
    · simp only [↓reduceIte, Option.isNone_none]
      refine c0OTInv_update hot sid _ rfl rfl (fun m hm => ?_)
        (fun _ hm => nomatch hn.symm.trans hm)
      obtain rfl := Option.some.inj hm
      simp [hot.msgLen]
    · simp only [↓reduceIte, Option.isNone_some, Bool.false_eq_true, Function.update_eq_self]
      exact ⟨hot, OptExt.refl _⟩
  all_goals
    simp only [↓reduceIte, Function.update_eq_self]
    exact ⟨hot, OptExt.refl _⟩

private theorem c0OTInv_back {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (hot : C0OTInv κ p1 ot) (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    let ot' := (multiOTStepBack bq ot).2
    C0OTInv κ p1 ot' ∧ OptExt (fun s => (ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs) := by
  rcases bq with ⟨sid, _ | _ | _⟩ <;> dsimp only [multiOTStepBack, fotFixedLenBackdoor]
  · exact c0OTInv_update hot sid _ rfl rfl (hot.msgsLen sid) fun _ h => h
  all_goals
    split_ifs <;> exact c0OTInv_update hot sid _ rfl rfl (hot.msgsLen sid) fun _ h => h

theorem c0_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.sub 1 subQ))) (sS, sF) := by
  have hdet (ot' : MulOTSID → FixedLenOTState) (r : HComMulExecSpec (.inr (.inr (.sub 1 subQ))))
      (hot' : C0OTInv κ sS.hyb.p1 ot')
      (hext : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs))
      (hsim : Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.sub 1 subQ)))).run (sS, sF)) = PMF.pure (r, ({ sS with ot := ot' }, sF)))
      (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.sub 1 subQ)))).run
          (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C { sS with ot := ot' } sF (c0Eff (cap κ) κ sS sF ω))) :
      C0Step cap κ C (.inr (.inr (.sub 1 subQ))) (sS, sF) :=
    c0Step_det hsim (fun ω => (hreal ω).trans (by
      rw [hInv.eff_eq_of_ext (sS' := { sS with ot := ot' }) (sF' := sF)
        rfl rfl rfl rfl rfl (OptExt.refl _) (OptExt.refl _) hext ω]))
      (c0Inv_of_ot_ext hInv hot' hext) le_rfl
  rcases subQ with ⟨i, req⟩ | bq
  · by_cases hi : i ∈ C
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · obtain ⟨hot', hext⟩ := c0OTInv_send0 hInv.ot req
        exact hdet _ (.inr (.inr ⟨1, .inl (multiOTStepIn 0 req sS.ot).1⟩)) hot' hext
          ((closeEval_sim_sub1 cap κ C _ sS sF).trans (by
            simp only [hComMulSimSub1, hi, ↓reduceIte, simEval_pure]
            rfl))
          fun _ => (congrArg Machine.closeEval (hComMulReal_handle_sub1 cap κ C _ _)).trans (by
            simp only [hi, ↓reduceIte, Machine.closeEval_pure, mkRealState,
              splitOT_input0_corrupt hi]
            rfl)
      · exact (h1 hi).elim
    · exact c0Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv
        ((closeEval_sim_sub1 cap κ C _ sS sF).trans (by
          simp only [hComMulSimSub1, hi, ↓reduceIte, simEval_pure]
          rfl))
        fun _ => (congrArg Machine.closeEval (hComMulReal_handle_sub1 cap κ C _ _)).trans (by
          simp only [hi, ↓reduceIte, Machine.closeEval_pure]
          rfl)
  · obtain ⟨hot', hext⟩ := c0OTInv_back hInv.ot bq
    refine hdet _ (.inr (.inr ⟨1, .inr (multiOTStepBack bq sS.ot).1⟩)) hot' hext
      ((closeEval_sim_sub1 cap κ C _ sS sF).trans ?_) fun _ =>
      (congrArg Machine.closeEval (hComMulReal_handle_sub1 cap κ C _ _)).trans ?_
    · rcases bq with ⟨⟨_, _, _⟩, cmd⟩
      cases cmd
      · simp only [hComMulSimSub1, simEval_pure]
        rfl
      · simp only [hComMulSimSub1, h1, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, simEval_pure]
        rfl
      · simp only [hComMulSimSub1, simEval_pure]
        rfl
    · dsimp only [mkRealState]
      rw [splitOT_backdoor, Machine.closeEval_pure]
      rfl

theorem c0_step_p0_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (q : MulNetQ) {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _
      | .openD _ | .commitU _ | .finish0 _ | .abortParty _ 0 => True
      | _ => False) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let r : MulNetR := match q with | .sendChal2 _ _ => .challenge none | _ => .ack
  cases q <;> try exact hq.elim
  case abortParty p =>
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact c0_outer_noop_pure hInv r rfl (by simp only [hComMulSimNetP0, h0, ↓reduceIte, r])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, h0, ↓reduceIte, r]
    · exact hq.elim
  all_goals
    exact c0_outer_noop_pure hInv r rfl (by simp only [hComMulSimNetP0, h0, ↓reduceIte, r])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP0, h0, ↓reduceIte, r]

/-! ### Honest party-`1` action 1: `startOT1` -/

/-- Builds `C0SessInv` at session `m` from pre-barrier failure (`allNat ready0 K = false`), an
explicit `barrierPop` proof for the post-state, and unchanged post-barrier `MulP1State` fields. -/
theorem c0Sess_of_not_allReady {c κ m : ℕ} {sS sS' : HComMulSimState} {sF : HComMulState}
    (hs : C0SessInv c κ sS sF m)
    (hallF : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = false)
    (hreqS : ∀ sp, sS'.hyb.p1.req m = some sp → (sF.mulSlots m).req 1 = some sp)
    (hch : ∀ j, (sS'.hyb.p1.choice m j).isSome = true →
      j < mulCheckReps κ ∧ (sS'.hyb.p1.req m).isSome = true)
    (hrv : ∀ j, (sS'.hyb.p1.recvV m j).isSome = true →
      (sS'.hyb.p1.choice m j).isSome = true ∧
      (∀ sp, sS'.hyb.p1.req m = some sp → (sS'.ot ⟨sp, m, j⟩).ot.senderMsgs.isSome = true) ∧
      ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true ∧
      ∀ t < mulOTLen κ, ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true)
    (hready : ∀ j, sS'.hyb.p1.ready0 m j = true →
      (sS'.hyb.p1.recvV m j).isSome = true ∧
      ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = true ∧
      (∀ t < 2 * mulCheckReps κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = true) ∧
      (∀ t < mulOTLen κ, ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true))
    (hbarrier : allNat (sS'.hyb.p1.ready0 m) (mulCheckReps κ) = true →
      ∃ sp, sS'.hyb.p1.req m = some sp ∧
        (∀ j < mulCheckReps κ, ∃ ch, sS'.hyb.p1.choice m j = some ch ∧
          sS'.hyb.p1.recvV m j = some (c0OTOutput κ sS'.ot sp m j ch) ∧
          (sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j) = some ch ∧
          ∀ t < mulOTLen κ, (sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t) =
            some ((c0OTOutput κ sS'.ot sp m j ch).getD t false)) ∧
        (c0HonestIdx c κ sS' m = none →
          ∃ j < mulCheckReps κ,
            c0BranchOk c κ sS'.hcom sS'.ot sp m j ((sS'.hyb.p1.choice m j).getD false) = false))
    (hc1Eq : sS'.hyb.p1.chal1 m = sS.hyb.p1.chal1 m)
    (hk1Eq : sS'.hyb.p1.check1Ok m = sS.hyb.p1.check1Ok m)
    (hk2Eq : sS'.hyb.p1.check2Ok m = sS.hyb.p1.check2Ok m)
    (hbeEq : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hbvEq : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m)
    (houtEq : sS'.hyb.p1.outShare m = sS.hyb.p1.outShare m)
    (habEq : sS'.hyb.p1.aborted m = sS.hyb.p1.aborted m) :
    C0SessInv c κ sS' sF m where
  req1Bounds := hs.req1Bounds
  reqSim := hreqS
  choiceImp := hch
  recvImp := hrv
  readyImp := hready
  barrierPop := hbarrier
  chal1Imp k es h := nomatch hallF.symm.trans (hs.chal1Imp k es (hc1Eq ▸ h)).2.1
  check1Imp k h := nomatch hallF.symm.trans (hs.check1Imp k (hk1Eq ▸ h)).2.1
  check2Imp k h := nomatch hallF.symm.trans (hs.check1Imp k (hs.check2Imp k (hk2Eq ▸ h)).1).2.1
  beaverEImp _ h := by simp [hbeEq, hs.beaverE_none_of_not_allReady hallF] at h
  beaverVNone h := hs.beaverVNone (hbvEq ▸ h)
  beaverVSome h :=
    let ⟨_, _, _, _, _, _, he, _⟩ := hs.beaverVSome (hbvEq ▸ h)
    nomatch (hs.beaverE_none_of_not_allReady hallF).symm.trans he
  outImp h := hbvEq.symm ▸ hs.outImp (houtEq ▸ h)
  delivEq := houtEq.symm ▸ hs.delivEq
  abortEq := habEq.symm ▸ hs.abortEq

private theorem c0_ot_choose_senderMsgs (ot : MulOTSID → FixedLenOTState)
    (sid : MulOTSID) (b : Bool) (s : MulOTSID) :
    ((multiOTStepIn 1 ⟨sid, .choose b⟩ ot).2 s).ot.senderMsgs = (ot s).ot.senderMsgs := by
  dsimp only [multiOTStepIn, fotFixedLenInput]
  split_ifs <;> by_cases hs : s = sid <;> simp [hs]

private theorem c0_not_allReady_of_recvV_none {c κ m j : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : C0SessInv c κ sS sF m) (hj : j < mulCheckReps κ)
    (hrvN : sS.hyb.p1.recvV m j = none) :
    allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = false :=
  C0SessInv.not_allReady_of_ready_false hj <| Bool.eq_false_iff.mpr fun ht =>
    by simpa [hrvN] using (hs.readyImp j ht).1

private theorem c0_not_allReady_of_choice_none {c κ m j : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : C0SessInv c κ sS sF m) (hj : j < mulCheckReps κ)
    (hchN : sS.hyb.p1.choice m j = none) :
    allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = false :=
  c0_not_allReady_of_recvV_none hs hj <| Option.eq_none_iff_forall_ne_some.mpr fun _ hrv =>
    by simpa [hchN] using (hs.recvImp j (hrv ▸ rfl)).1

private theorem c0_startOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C0Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hchN : sS.hyb.p1.choice mId j = none) (hreqF : (sF.mulSlots mId).req 1 = some sp) :
    let ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2
    let p1' := { sS.hyb.p1 with
      req := Function.update sS.hyb.p1.req mId (some sp)
      choice := Function.update sS.hyb.p1.choice mId
        (Function.update (sS.hyb.p1.choice mId) j (some false)) }
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := p1' }, ot := ot' }, sF) := by
  dsimp only
  set ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2
  have hsmEq := c0_ot_choose_senderMsgs sS.ot ⟨sp, mId, j⟩ false
  have hs := hInv.sess mId
  have hreqOld : ∀ sp', sS.hyb.p1.req mId = some sp' → sp' = sp := fun sp' h' =>
    Option.some.inj ((hs.reqSim sp' h').symm.trans hreqF)
  have hallF := c0_not_allReady_of_choice_none hs hj hchN
  refine ⟨hInv.corruptEq, hInv.hcom,
    ⟨fun s => by
        have hml : ∀ sid, (sS.ot sid).msgLen = mulOTLen κ := hInv.ot.msgLen
        dsimp only [ot', multiOTStepIn, fotFixedLenInput]
        split_ifs <;> by_cases h : s = ⟨sp, mId, j⟩ <;> simp [h, hml],
      fun s m hm => hInv.ot.msgsLen s m (hsmEq s ▸ hm),
      fun s hrc => by
        dsimp only [ot', multiOTStepIn, fotFixedLenInput] at hrc
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hrc
        by_cases h : s = ⟨sp, mId, j⟩
        · subst h
          simp [Function.update_self]
        · exact isSome_update2 sS.hyb.p1.choice mId j s.mId s.rep false
            (hInv.ot.recvImp s (by simpa [Function.update_of_ne h] using hrc))⟩,
    hInv.bank1Supp, fun m => ?_⟩
  · by_cases hm : m = mId
    · subst hm
      refine c0Sess_of_not_allReady hs hallF
        (fun sp' h' => by
          simp only [Function.update_self, Option.some.injEq] at h'
          exact h' ▸ hreqF)
        (fun k hk => by
          simp only [Function.update_self, Option.isSome_some, and_true] at hk ⊢
          by_cases hkj : k = j
          · exact hkj ▸ hj
          · rw [Function.update_of_ne hkj] at hk
            exact (hs.choiceImp k hk).1)
        (fun k hk => by
          obtain ⟨hc, hsm, hbC, hbV⟩ := hs.recvImp k hk
          refine ⟨isSome_update2 sS.hyb.p1.choice m j m k false hc,
            fun sp' h' => ?_, hbC, hbV⟩
          simp only [Function.update_self, Option.some.injEq] at h'
          subst h'
          rcases Option.isSome_iff_exists.mp (hs.choiceImp k hc).2 with ⟨sp0, hsp0⟩
          rw [hsmEq, ← hreqOld sp0 hsp0]
          exact hsm sp0 hsp0)
        hs.readyImp (fun h => absurd h (by simp [hallF])) rfl rfl rfl rfl rfl rfl rfl
    · exact (hInv.sess m).frame
        ⟨Function.update_of_ne hm _ _, Function.update_of_ne hm _ _,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (OptExt.refl _) (OptExt.refl _) (fun s v hv => (hsmEq s).trans hv)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)

private theorem c0_startOT1_sim {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {mId j : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hcap : sF.cap = cap κ) (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hchN : sS.hyb.p1.choice mId j = none) (hbot : sS.hyb.p1.aborted mId = false)
    {sp : MulSpec} (hreq : (sF.mulSlots mId).req 1 = some sp) :
    Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer (.startOT1 mId j))))).run (sS, sF)) =
      PMF.pure (.inr (.inl .ack),
        ({ sS with
          hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            req := Function.update sS.hyb.p1.req mId (some sp)
            choice := Function.update sS.hyb.p1.choice mId
              (Function.update (sS.hyb.p1.choice mId) j (some false)) } }
          ot := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 }, sF)) := by
  have hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.choice mId j).isNone && !sS.hyb.p1.aborted mId) = true := by
    simp [hm, hj, hchN, hbot]
  refine (closeEval_sim_outer cap κ C (.startOT1 mId j) sS sF rfl).trans ?_
  simp only [hComMulSimNetP1, h1, hg, ↓reduceIte]
  rw [simEval_qIdealBack_bind simOutTag]
  simp only [HComMulState.stepBackdoor, hcap, hm, ↓reduceIte, ProbComp.eval_pure,
    PMF.pure_bind, hreq, simEval_pure]
  rfl

private theorem c0_startOT1_kernel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {mId j : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF)) (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hchN : sS.hyb.p1.choice mId j = none) (hbot : sS.hyb.p1.aborted mId = false)
    {sp : MulSpec} (hreq : (sF.mulSlots mId).req 1 = some sp) :
    KernelStepEq cap κ C (c0Kernel (cap κ) κ C) (.inr (.inr (.outer (.startOT1 mId j))))
      (sS, sF) := by
  have hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.choice mId j).isNone && !sS.hyb.p1.aborted mId) = true := by
    simp [hm, hj, hchN, hbot]
  have hsim := c0_startOT1_sim h1 (hInv.hcom.capF 0) hm hj hchN hbot hreq
  set sS' : HComMulSimState :=
    { sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        req := Function.update sS.hyb.p1.req mId (some sp)
        choice := Function.update sS.hyb.p1.choice mId
          (Function.update (sS.hyb.p1.choice mId) j (some false)) } }
      ot := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 }
  have hallF := c0_not_allReady_of_choice_none (hInv.sess mId) hj hchN
  have hsmEq := c0_ot_choose_senderMsgs sS.ot ⟨sp, mId, j⟩ false
  let L := c0LensChoice (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  refine mkKernel_step_resample_bool L hsim fun ω => ?_
  refine (closeEval_real_outer cap κ C (.startOT1 mId j) _).trans ?_
  simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
    Option.isNone_map, hg, hreq]
  rw [realOuterEval_sample_bind]
  congr 1
  funext ch
  set e' := c0Eff (cap κ) κ sS' sF (L.set ω ch)
  have heqC_self : e'.c mId j = ch := by
    simp only [e', c0Eff, c0EffC, hm, hj, ↓reduceDIte, sS', hallF, Bool.false_eq_true, ↓reduceIte]
    exact L.get_set ω ch
  have heqC_oth : ∀ m' j', (sS.hyb.p1.choice m' j').isSome = true →
      (c0Eff (cap κ) κ sS sF ω).c m' j' = e'.c m' j' := fun m' j' hcs => by
    by_cases hmm : m' = mId
    · subst hmm
      have hjj : j' ≠ j := fun he => by
        rw [he, hchN] at hcs
        cases hcs
      have hj' := ((hInv.sess m').choiceImp j' hcs).1
      simp only [e', c0Eff, c0EffC, hm, hj', ↓reduceDIte, sS', hallF, Bool.false_eq_true,
        ↓reduceIte, L, c0LensChoice, StateLens.comp, StateLens.funUpdate, Function.update_self]
      have hne : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne hjj
      update_simp
    · dsimp only [e', c0Eff]
      rw [((hInv.sess m').eff_eq_of_ext (sS' := sS') (sF' := sF)
        (Function.update_of_ne hmm _ _) (Function.update_of_ne hmm _ _) rfl rfl rfl
        (OptExt.refl _) (OptExt.refl _) (fun s v hv => (hsmEq s).trans hv) (L.set ω ch)).1 j']
      by_cases hm' : m' < cap κ
      · have hne : (⟨m', hm'⟩ : Fin (cap κ)) ≠ ⟨mId, hm⟩ := Fin.ne_of_val_ne hmm
        simp [c0EffC, hm', L, c0LensChoice, StateLens.comp, StateLens.funUpdate,
          Function.update_of_ne hne]
      · simp [c0EffC, hm']
  have heqV_oth : ∀ m' j' t, (sS.hyb.p1.recvV m' j').isSome = true → t < mulOTLen κ →
      (c0Eff (cap κ) κ sS sF ω).rV m' j' t = e'.rV m' j' t := fun m' j' t hrv _ => by
    have hcs := ((hInv.sess m').recvImp j' hrv).1
    have hc' := heqC_oth m' j' hcs
    simp only [e', c0Eff, c0EffV, sS', hrv, ↓reduceIte] at hc' ⊢
    by_cases hmm : m' = mId
    · subst hmm
      rcases Option.isSome_iff_exists.mp ((hInv.sess m').choiceImp j' hcs).2 with ⟨sp0, hsp0⟩
      dsimp only at hsp0
      have hspEq : sp0 = sp := Option.some.inj (((hInv.sess m').reqSim sp0 hsp0).symm.trans hreq)
      simp only [hsp0, hspEq, Function.update_self, ← hc', c0OTOutput, hsmEq]
    · simp only [Function.update_of_ne hmm, ← hc', c0OTOutput, hsmEq]
  have hmk := c0_mkReal_congr (C := C) (sS := sS) (sF := sF) (e₁ := c0Eff (cap κ) κ sS sF ω)
    (e₂ := e') hInv.ot hInv.bank1Supp (fun m' j' h => ((hInv.sess m').recvImp j' h).1)
    rfl rfl rfl heqC_oth heqV_oth
  have ⟨h1', h2'⟩ := Prod.mk.inj hmk
  have ⟨hp0, hp1⟩ := HComMulHybridState.mk.inj h1'
  have ⟨hhcom, hot⟩ := Prod.mk.inj h2'
  simp only [h1, ↓reduceIte] at hp1
  have hchEq := congrArg MulP1State.choice hp1
  have hrvEq := congrArg MulP1State.recvV hp1
  dsimp only [mkP1] at hchEq hrvEq
  rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure]
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  simp only [sS', hhcom, hot, ← heqC_self,
    splitOT_choose_honest h1 sS.ot e' sp mId j false, hp0, hchEq, congrFun hchEq mId, hrvEq,
    update2_option_map sS.hyb.p1.choice e'.c mId j false]

private theorem c0_early_p1_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {mId j : ℕ} {q : MulNetQ} {opt : Bool} {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq : (q = .startOT1 mId j ∧ opt = (sS.hyb.p1.choice mId j).isNone) ∨
      (q = .commitOT1 mId j ∧ opt = (sS.hyb.p1.recvV mId j).isNone))
    (htrue : (1 : Fin 2) ∉ C →
      (decide (mId < cap κ) && decide (j < mulCheckReps κ) && opt &&
        !sS.hyb.p1.aborted mId) = true →
      C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact c0_outer_noop_pure hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte]
  · by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) && opt &&
        !sS.hyb.p1.aborted mId) = true
    · exact htrue h1 hg
    · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact c0_outer_noop_pure hInv .ack rfl
          (by simp only [hComMulSimNetP1, h1, hg, Bool.false_eq_true, ↓reduceIte])
          fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, Bool.false_eq_true]

theorem c0_step_startOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.startOT1 mId j)))) (sS, sF) :=
  c0_early_p1_guard hInv (.inl ⟨rfl, rfl⟩) fun h1 hg => by
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    have ⟨⟨⟨hm, hj⟩, hchN⟩, hbot⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p1.choice mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hreq : (sF.mulSlots mId).req 1 with
    | none =>
      refine c0_outer_noop hInv .ack rfl ?_ fun _ => ?_
      · simp only [hComMulSimNetP1, h1, hg, ↓reduceIte]
        rw [simEval_qIdealBack_bind simOutTag]
        simp [HComMulState.stepBackdoor, hcap, hm, hreq, simEval_pure]
      · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreq, realOuterEval_pure]
    | some sp =>
      refine c0Step_of_exact (c0_startOT1_kernel h1 hInv hm hj hchN hbot hreq) fun y hy => ?_
      cases (PMF.mem_support_pure_iff _ _).mp
        ((congrArg (y ∈ PMF.support ·) (c0_startOT1_sim h1 hcap hm hj hchN hbot hreq)).mp hy)
      exact ⟨c0_startOT1_inv hInv hj hchN hreq, le_rfl⟩

/-! ### Honest party-`1` action 2: `commitOT1` -/

private theorem c0_commitOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hreq : sS.hyb.p1.req mId = some sp) (hchS : (sS.hyb.p1.choice mId j).isSome = true)
    (hrvN : sS.hyb.p1.recvV mId j = none)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true) :
    let zs := List.replicate (mulOTLen κ) false
    let h1' := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let h2' := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) h1'
    let rv' := Function.update sS.hyb.p1.recvV mId
      (Function.update (sS.hyb.p1.recvV mId) j (some zs))
    C0Inv c κ C
      ({ sS with
          hyb := { sS.hyb with p1 := { sS.hyb.p1 with recvV := rv' } }
          hcom := h2' }, sF) := by
  dsimp only
  set zs := List.replicate (mulOTLen κ) false
  set hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
  set hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
  have hInv1 := hInv.hcom.commitS_honest h1 (slotChoiceC c κ mId j) false
  have hInv2 := SplitHComInv.commitListS_honest h1 (slotRecvV c κ mId j) zs (mulOTLen κ) hInv1
  have h2b0 := commitOT1_bank0 c κ mId j sS.hcom
  obtain ⟨h2C, h2V, h2Same⟩ := commitOT1_bank1 hm hj sS.hcom (hInv.hcom.capS 1)
  have hs := hInv.sess mId
  have hallF := c0_not_allReady_of_recvV_none hs hj hrvN
  refine ⟨hInv.corruptEq, hInv2, ⟨hInv.ot.msgLen, hInv.ot.msgsLen, hInv.ot.recvImp⟩,
    fun id hge hid => ?_, fun m => ?_⟩
  · by_cases heC : id = slotChoiceC c κ mId j
    · exact ⟨mId, hm, j, hj, by simp, Or.inl heC⟩
    · by_cases heV : ∃ t < mulOTLen κ, id = slotRecvV c κ mId j t
      · exact ⟨mId, hm, j, hj, by simp, Or.inr heV⟩
      · push Not at heV
        rw [h2Same id heC heV] at hid
        rcases hInv.bank1Supp id hge hid with ⟨m', hm', j', hj', hrv', hform⟩
        exact ⟨m', hm', j', hj', isSome_update2 sS.hyb.p1.recvV mId j m' j' zs hrv', hform⟩
  · by_cases hmm : m = mId
    · subst hmm
      refine c0Sess_of_not_allReady hs hallF hs.reqSim hs.choiceImp
        (fun k hk => by
          simp only [Function.update_self] at hk
          by_cases hkj : k = j
          · subst hkj
            exact ⟨hchS, fun sp' h' => by
              rw [hreq] at h'
              cases h'
              exact hsm, h2C, h2V⟩
          · rw [Function.update_of_ne hkj] at hk
            obtain ⟨hc, hsm', hbC, hbV⟩ := hs.recvImp k hk
            have hkl := (hs.choiceImp k hc).1
            refine ⟨hc, hsm', ?_, fun t ht => ?_⟩
            · rw [h2Same _ (fun he => hkj (slotChoiceC_inj hkl hj he).2)
                (fun t ht => slotChoiceC_ne_slotRecvV hkl hj ht)]
              exact hbC
            · rw [h2Same _ (slotChoiceC_ne_slotRecvV hj hkl ht).symm
                (fun t' ht' he => hkj (slotRecvV_inj hkl ht hj ht' he).2.1)]
              exact hbV t ht)
        (fun k hk => by
          obtain ⟨hrv, hR, hmR, hmU⟩ := hs.readyImp k hk
          refine ⟨isSome_update2 sS.hyb.p1.recvV m j m k zs hrv,
            h2b0 ▸ hR, fun t ht => h2b0 ▸ hmR t ht, fun t ht => h2b0 ▸ hmU t ht⟩)
        (fun h => absurd h (by simp [hallF])) rfl rfl rfl rfl rfl rfl rfl
    · exact (hInv.sess m).frame
        ⟨rfl, rfl, Function.update_of_ne hmm _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (h2b0 ▸ OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
        (fun k hk => h2Same _ (fun he => hmm (slotChoiceC_inj hk hj he).1)
          (fun t ht => slotChoiceC_ne_slotRecvV hk hj ht))
        (fun k hk t ht => h2Same _ (slotChoiceC_ne_slotRecvV hj hk ht).symm
          (fun t' ht' he => hmm (slotRecvV_inj hk ht hj ht' he).1))

private theorem c0_ot_query_fst (ot : MulOTSID → FixedLenOTState) (sid : MulOTSID) :
    (multiOTStepIn 1 ⟨sid, .query⟩ ot).1 = (ot sid).ot.receiverOutput := by
  simp [multiOTStepIn, fotFixedLenInput]

private theorem c0_commitOT1_deliver {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) {mId j : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p1.recvV mId j).isNone && !sS.hyb.p1.aborted mId) = true)
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hrvN : sS.hyb.p1.recvV mId j = none)
    {chSim : Bool} (hch : sS.hyb.p1.choice mId j = some chSim) {sp : MulSpec}
    (hreqS : sS.hyb.p1.req mId = some sp)
    (hab : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered = true) {msgs : OTMessages (List Bool)}
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs = some msgs) {bSim : Bool}
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some bSim) :
    C0Step cap κ C (.inr (.inr (.outer (.commitOT1 mId j)))) (sS, sF) := by
  have hreqF : (sF.mulSlots mId).req 1 = some sp := (hInv.sess mId).reqSim sp hreqS
  have hselLen (b : Bool) : (msgs.select b).length = mulOTLen κ := by
    simpa [c0OTOutput, hsm] using hInv.ot.otOutput_length sp mId j b
  let zs := List.replicate (mulOTLen κ) false
  let hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC (cap κ) κ mId j) false)).2
  let hc2 := commitListPure 1 (slotRecvV (cap κ) κ mId j) zs (mulOTLen κ) hc1
  let sS' : HComMulSimState :=
    { sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        recvV := Function.update sS.hyb.p1.recvV mId
          (Function.update (sS.hyb.p1.recvV mId) j (some zs)) } }
      hcom := hc2 }
  have hInv' := c0_commitOT1_inv h1 hInv hm hj hreqS (by simp [hch]) hrvN (by simp [hsm])
  refine c0Step_det (s' := (sS', sF)) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) hInv' le_rfl
  · exact closeEval_sim_outer_pure rfl (by
      simp only [hComMulSimNetP1, h1, hg, hreqS, hch, c0_ot_query_fst, OTState.receiverOutput,
        hab, hdel, hsm, hrc, hselLen bSim, Bool.false_eq_true, ↓reduceIte]
      rfl)
  · set e := c0Eff (cap κ) κ sS sF ω
    set e' := c0Eff (cap κ) κ sS' sF ω
    have h2b0 : hc2.hcom.bank 0 = sS.hcom.hcom.bank 0 := commitOT1_bank0 (cap κ) κ mId j sS.hcom
    have hcEq : e'.c = e.c := funext fun m' => funext fun j' => by
      simp only [e, e', c0Eff, c0EffC, sS', c0HonestIdx, c0SessHonest,
        c0BranchOk, c0BaseOk, c0MaskOk, c0BitR, c0BitMaskR, c0BitMaskU, h2b0]
    have hvOth : ∀ m' j' t, (sS.hyb.p1.recvV m' j').isSome = true → t < mulOTLen κ →
        e.rV m' j' t = e'.rV m' j' t := fun m' j' t hrv _ => by
      have hce : c0EffC (cap κ) κ sS' sF ω m' j' = c0EffC (cap κ) κ sS sF ω m' j' :=
        congrFun (congrFun hcEq m') j'
      simp only [e, e', c0Eff, c0EffV, sS', isSome_update2 _ mId j _ _ _ hrv, hrv, ↓reduceIte, hce]
    have hmk := c0_mkReal_congr (C := C) (sS := sS) (sF := sF) (e₁ := e) (e₂ := e')
      hInv.ot hInv.bank1Supp (fun m' j' h => ((hInv.sess m').recvImp j' h).1) rfl rfl rfl
      (fun m' j' _ => (congrFun (congrFun hcEq m') j').symm) hvOth
    refine (closeEval_real_outer cap κ C (.commitOT1 mId j) _).trans ?_
    rw [hmk]
    simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
      Option.isNone_map, hg, hreqF, hch, Option.map_some]
    rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
    simp only [multiOTStepIn_query_snd, c0_ot_query_fst, splitOT, h0, h1,
      OTState.receiverOutput, hab, hdel, hsm, hrc, Option.map_some, hselLen, Bool.false_eq_true,
      ↓reduceIte]
    rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
      realOuterEval_bind_of_pure (runFrom_eager_commitList h1 _ _ _ _), realOuterEval_pure]
    have hauxC : e'.c mId j = e'.aux (cap κ) κ 1 (slotChoiceC (cap κ) κ mId j) :=
      (decodeAuxBit1_slotChoiceC (cap κ) κ mId hj e'.c e'.rV).symm
    have hvsEq : msgs.select (e'.c mId j) = e'.vList κ mId j := by
      rw [← List.ofFn_getD_eq_of_length false (hselLen (e'.c mId j))]
      congr 1
      funext t
      simp [e', c0Eff, c0EffV, sS', hreqS, c0OTOutput, hsm, OTMessages.select]
    dsimp only
    rw [hauxC, splitHCom_commit_aux (hInv.hcom.capS 1) (e'.aux (cap κ) κ) h1
      (c_le_slotChoiceC _ _ _ _) false, ← hauxC,
      splitHCom_commitList_aux (e'.aux (cap κ) κ) h1 (slotRecvV (cap κ) κ mId j)
        (msgs.select (e'.c mId j)) zs (mulOTLen κ) hc1 ((hInv.hcom.commitS_honest h1 _ _).capS 1)
        (fun t _ => c_le_slotRecvV _ _ _ _ t)
        (fun t ht => by
          rw [hvsEq, e'.vList_getD κ mId j ht]
          exact (decodeAuxBit1_slotRecvV (cap κ) κ mId hj ht e'.c e'.rV).symm),
      hvsEq, update2_option_map sS.hyb.p1.recvV (e'.vList κ) mId j zs]

theorem c0_step_commitOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (mId j : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.commitOT1 mId j)))) (sS, sF) :=
  c0_early_p1_guard hInv (.inr ⟨rfl, rfl⟩) fun h1 hg => by
    have ⟨⟨⟨hm, hj⟩, hrvN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p1.recvV mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hch : sS.hyb.p1.choice mId j with
    | none =>
      exact c0_outer_noop_pure hInv .ack rfl
        (by
          simp only [hComMulSimNetP1, h1, hg, hch, ↓reduceIte]
          cases sS.hyb.p1.req mId <;> rfl)
        fun _ => by
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hch, Option.map_none]
          cases (sF.mulSlots mId).req 1 <;> rfl
    | some chSim =>
      have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
      rcases Option.isSome_iff_exists.mp (hs.choiceImp j (by simp [hch])).2 with ⟨sp, hreqS⟩
      have hreqF : (sF.mulSlots mId).req 1 = some sp := hs.reqSim sp hreqS
      cases hab : (sS.ot ⟨sp, mId, j⟩).ot.aborted
      · cases hro : (sS.ot ⟨sp, mId, j⟩).ot.receiverOutput with
        | none =>
          have hroReal (e) : (splitOT κ C sS.ot e ⟨sp, mId, j⟩).ot.receiverOutput = none := by
            dsimp only [OTState.receiverOutput, splitOT] at hro ⊢
            split_ifs <;>
              cases hd : (sS.ot ⟨sp, mId, j⟩).ot.delivered <;>
              cases hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
              cases hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;> simp_all
          refine c0_outer_noop hInv .ack rfl ?_ fun _ => ?_
          · simp only [hComMulSimNetP1, h1, hg, hreqS, hch, c0_ot_query_fst, hro, ↓reduceIte,
              simEval_pure]
          · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
              Option.isNone_map, hg, hreqF, hch, Option.map_some]
            rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
            simp only [multiOTStepIn_query_snd, c0_ot_query_fst, hroReal, realOuterEval_pure]
        | some _ =>
          dsimp only [OTState.receiverOutput] at hro
          cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered <;>
            cases hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
            cases hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;>
            simp [hab, hdel, hsm, hrc] at hro
          exact c0_commitOT1_deliver h0 h1 hInv hg hm hj hrvN hch hreqS hab hdel hsm hrc
      · refine c0Step_det (r := .inr (.inl .ack))
          (s' := ({ sS with hyb := { sS.hyb with p1 :=
            { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } },
            sF.markAbort mId 1)) ?_ (fun ω => ?_) (hInv.abort1 mId) le_rfl
        · refine (closeEval_sim_outer cap κ C (.commitOT1 mId j) sS sF rfl).trans ?_
          simp only [hComMulSimNetP1, h1, hg, hreqS, hch, c0_ot_query_fst, OTState.receiverOutput,
            hab, ↓reduceIte]
          exact simEval_abortMul_markAbort (hm.trans_eq (hInv.hcom.capF 0).symm)
            (hs.deliv_false_of_recv_none hj hrvN) _
        · rw [closeEval_real_outer]
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
            Option.isNone_map, hg, hreqF, hch, Option.map_some]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _)]
          simp only [multiOTStepIn_query_snd, c0_ot_query_fst, splitOT, OTState.receiverOutput,
            hab, ↓reduceIte, realOuterEval_pure]
          simp only [HComMulState.markAbort_req, HComMulState.markAbort_shares]
          rfl

end Cslib.Crypto.Protocols.UC
