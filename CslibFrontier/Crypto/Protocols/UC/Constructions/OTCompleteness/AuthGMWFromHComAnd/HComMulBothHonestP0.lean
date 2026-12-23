/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestDrivers
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Both-Honest Party-`0` Outer Network Steps for `hComMulProtocol`

Proves single-step exact `bhKernel` intertwining and `BHInv` preservation (`BHStepOk`) for every
party-`0` outer network `MulNetQ` action in the library's call-bounded, static-corruption,
pull-only UC execution model (not full `eval_exec`, `Realizes`, or running-time bounds). All nine
theorems handle corrupt party `0` (`0 ∈ C`) unconditionally via matching pure no-op branches;
`initR`, `startOT0`, `verifyChal2`, `openD`, `finish0`, and `abort0` require no honesty hypothesis
on party `1`, whereas `respondChal1`, `sendChal2`, and `commitU` require `1 ∉ C`. The sibling
modules `HComMulBothHonestP1` and `HComMulBothHonest` assemble the party-`1` outer steps and
both-honest `eval_exec`.

## Main results

* `bh_step_initR`, `bh_step_startOT0`, `bh_step_respondChal1`, `bh_step_sendChal2`,
  `bh_step_verifyChal2`, `bh_step_openD`, `bh_step_commitU`, `bh_step_finish0`, `bh_step_abort0`:
  `BHStepOk` theorems for all nine party-`0` outer network actions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open Cslib.ForMathlib.Function (update_update_apply_of_ne)

/-! ### Party-`0` coin lenses and coordinate-projection helpers -/

private def bhLensRBit {c κ : ℕ} (m : Fin c) : StateLens (BHCoinSpace c κ) Bool :=
  (StateLens.funUpdate m).comp
    { get := MulSessCoins.rBit, set := fun s b => { s with rBit := b }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }

private def bhChalLens (isU p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  ((StateLens.funUpdate m).comp
    { get := fun s => match isU, p2 with
        | false, false => s.r1 | false, true => s.r2 | true, false => s.u1 | true, true => s.u2
      set := fun s f => match isU, p2 with
        | false, false => { s with r1 := f } | false, true => { s with r2 := f }
        | true, false => { s with u1 := f } | true, true => { s with u2 := f }
      set_get := fun _ => by cases isU <;> cases p2 <;> rfl
      get_set := fun _ _ => by cases isU <;> cases p2 <;> rfl
      set_set := fun _ _ _ => by cases isU <;> cases p2 <;> rfl }).comp (StateLens.funUpdate j)

private def bhLensSub {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) (C1SubCoins (mulCheckReps κ)) :=
  (StateLens.funUpdate m).comp
    { get := fun s => ⟨s.u0 j, s.r1 j, s.r2 j, s.u1 j, s.u2 j⟩
      set := fun s v =>
        { s with
          u0 := Function.update s.u0 j v.u0, r1 := Function.update s.r1 j v.r1
          r2 := Function.update s.r2 j v.r2, u1 := Function.update s.u1 j v.u1
          u2 := Function.update s.u2 j v.u2 }
      set_get := fun ⟨_, _, _, _, _, _, _⟩ => by simp only [Function.update_eq_self]
      get_set := fun _ ⟨_, _, _, _, _⟩ => by simp
      set_set := fun _ _ _ => by simp [Function.update_idem] }

@[local simp]
private theorem bhLensRBit_set {c κ : ℕ} (m : Fin c) (ω : BHCoinSpace c κ) (b : Bool) :
    (bhLensRBit m).set ω b = Function.update ω m { ω m with rBit := b } := rfl

@[local simp]
private theorem bhChalLens_get (isU p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) :
    (bhChalLens isU p2 m j).get ω = match isU, p2 with
      | false, false => (ω m).r1 j | false, true => (ω m).r2 j
      | true, false => (ω m).u1 j | true, true => (ω m).u2 j := by
  cases isU <;> cases p2 <;> rfl

@[local simp]
private theorem bhChalLens_set (isU p2 : Bool) {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (f : Fin (mulCheckReps κ) → Bool) :
    (bhChalLens isU p2 m j).set ω f = Function.update ω m (match isU, p2 with
      | false, false => { ω m with r1 := Function.update (ω m).r1 j f }
      | false, true => { ω m with r2 := Function.update (ω m).r2 j f }
      | true, false => { ω m with u1 := Function.update (ω m).u1 j f }
      | true, true => { ω m with u2 := Function.update (ω m).u2 j f }) := by
  cases isU <;> cases p2 <;> rfl

/-! ### Party-`0` slot-lookup and outer-step helpers -/

private theorem bh_bits_slotR {c κ m : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState} (e : MulEff)
    (h0 : (0 : Fin 2) ∉ C) (hs : ((hS.hcom.bank 0).bits (slotR c κ m)).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C hS hF (e.aux c κ)).hcom.bank 0).bits
      (slotR c κ m) = some (e.r m) :=
  (splitHCom_bits_aux_some h0 (c_le_slotR c κ m) hs).trans
    (congrArg some (decodeAuxBit0_slotR c κ m e.r e.mR e.mU))

private theorem BHSessInv.shares_eq_none_of_beaverD_none {c κ m : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : BHSessInv c κ sS sF m) (hd : sS.hyb.p0.beaverD m = none) :
    (sF.mulSlots m).shares = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hsh =>
    let ⟨_, _, _, _, _, _, _, _, _, hd', _, _⟩ := hs.sharesImp u v hsh
    by simp [hd] at hd'

private theorem bh_p0_req_of_rBit {c κ m : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hrb : (sS.hyb.p0.rBit m).isSome = true) :
    ∃ sp, sS.hyb.p0.req m = some sp ∧ (sF.mulSlots m).req 0 = some sp ∧
      sp.inBounds c = true :=
  let ⟨sp, hq⟩ := Option.isSome_iff_exists.mp (hs.rBitReq hrb)
  ⟨sp, hq, hs.p0ReqSub sp hq, (hs.reqInB 0 sp (hs.p0ReqSub sp hq)).2⟩

private theorem BHOpenSound.of_setOpenedPairLoop {c κ : ℕ} {C : Finset (Fin 2)} {hF : HComAndState}
    {eff : BHCoinSpace c κ → MulEff} (h0 : (0 : Fin 2) ∉ C)
    {linY linA : ℕ → Bool → List ℕ} {es ys as : List Bool} :
    ∀ (n : ℕ) {hS : HComAndState}, BHOpenSound c κ C hS hF eff →
      (∀ t < n, ∀ ω,
        let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank 0
        (b.allCommitted (linY t (es.getD t false)) = true ∧
          xorBits b.bits (linY t (es.getD t false)) = ys.getD t false) ∧
        (b.allCommitted (linA t (es.getD t false)) = true ∧
          xorBits b.bits (linA t (es.getD t false)) = as.getD t false)) →
      BHOpenSound c κ C (setOpenedPairLoop linY linA es ys as n hS) hF eff
  | 0, _, h, _ => h
  | k + 1, hS, h, hnew =>
    let hb0 := (setOpenedPairLoop_bits_other linY linA es ys as k hS).1 0
    ((BHOpenSound.of_setOpenedPairLoop h0 k h fun t ht =>
        hnew t (Nat.lt_succ_of_lt ht)).setOpened 0 _ _ fun ω =>
      openSound_of_optExt (fun _ _ hw => by simpa [splitHCom, h0, splitBank, hb0] using hw)
        (hnew k (Nat.lt_succ_self k) ω).1.1 (hnew k (Nat.lt_succ_self k) ω).1.2).setOpened
      0 _ _ fun ω => openSound_of_optExt
        (fun _ _ hw => by simpa [splitHCom, h0, splitBank, setOpened_bits, hb0] using hw)
        (hnew k (Nat.lt_succ_self k) ω).2.1 (hnew k (Nat.lt_succ_self k) ω).2.2

private def p0Guard (c κ : ℕ) (q : MulNetQ) (p0 : MulP0State) : Bool :=
  let K := mulCheckReps κ
  match q with
  | .initR mId => mId < c && (p0.rBit mId).isNone && !p0.aborted mId
  | .startOT0 mId j => mId < c && j < K && (p0.otData mId j).isNone && !p0.aborted mId
  | .respondChal1 mId j es =>
    mId < c && j < K && (p0.otData mId j).isSome && !p0.chal1Done mId j &&
      es.length = K && !p0.aborted mId
  | .sendChal2 mId j => mId < c && j < K && !p0.aborted mId
  | .verifyChal2 mId j => mId < c && j < K && (p0.sessOk mId j).isNone && !p0.aborted mId
  | .openD mId =>
    mId < c && (p0.beaverD mId).isNone && !p0.aborted mId &&
      allNat (fun j => p0.sessOk mId j == some true) K
  | .commitU mId => mId < c && (p0.beaverU mId).isNone && !p0.aborted mId
  | .finish0 mId => mId < c && (p0.outShare mId).isNone && !p0.aborted mId
  | .abortParty mId _ => mId < c && (p0.outShare mId).isNone
  | _ => false

private theorem bh_p0_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS)
    (hnet : ∀ s, hComMulNetHandle (cap κ) κ C q s = hComMulNetP0 (cap κ) κ C q s)
    (h : (0 : Fin 2) ∉ C → p0Guard (cap κ) κ q sS.hyb.p0 = true →
      BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact bh_outer_pure_noop hInv (match q with | .sendChal2 _ _ => .challenge none | _ => .ack) hq
      (by cases q <;> simp only [hComMulSimNetP0, h0, ↓reduceIte])
      fun _ => (hnet _).trans (by cases q <;> simp only [hComMulNetP0, h0, ↓reduceIte])
  · let r : MulNetR := match q with | .sendChal2 _ _ => .challenge none | _ => .ack
    cases hg : p0Guard (cap κ) κ q sS.hyb.p0
    · refine bh_outer_pure_noop hInv r hq
        (by cases q <;> (
              dsimp only [p0Guard] at hg
              simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, Bool.false_eq_true, r]))
        fun _ => (hnet _).trans ?_
      cases q with
      | initR mId =>
        dsimp only [p0Guard] at hg
        simp only [hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, Option.isNone_map,
          show (decide (mId < cap κ) && ((sF.mulSlots mId).req 0).isSome &&
            (sS.hyb.p0.rBit mId).isNone && !sS.hyb.p0.aborted mId) = false by grind,
          Bool.false_eq_true, r]
      | _ =>
        dsimp only [p0Guard] at hg
        simp only [hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, Option.isNone_map,
          Option.isSome_map, hg, Bool.false_eq_true, r]
    · exact h h0 hg

private theorem bh_mkReal_congr_parts {c κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {e₁ e₂ : MulEff}
    (h : mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂) :
    splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e₁.aux c κ) =
        splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e₂.aux c κ) ∧
      splitOT κ C sS.ot e₁ = splitOT κ C sS.ot e₂ ∧
      (if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e₁) =
        (if (1 : Fin 2) ∈ C then sS.hyb.p1 else mkP1 κ sS.hyb.p1 sF e₂) ∧
      (fun m => (sS.hyb.p0.rBit m).map fun _ => e₁.r m) =
        (fun m => (sS.hyb.p0.rBit m).map fun _ => e₂.r m) ∧
      (fun m j => (sS.hyb.p0.otData m j).map fun _ => (e₁.rList κ m j, e₁.uList κ m j)) =
        (fun m j => (sS.hyb.p0.otData m j).map fun _ => (e₂.rList κ m j, e₂.uList κ m j)) := by
  simp only [mkRealState, h0, ↓reduceIte, mkP0, Prod.mk.injEq, HComMulHybridState.mk.injEq,
    MulP0State.mk.injEq] at h
  exact ⟨h.2.1, h.2.2, h.1.2, h.1.1.2.2.1, h.1.1.2.2.2.1⟩

private theorem bh_p0_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {mId : ℕ} (hm : mId < cap κ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = simEval cap κ C simOutTag
      (qIdealBack (.abortMul mId 0) >>= fun _ => pure (.ack,
        bhAbortS sS mId 0 sS.hyb.p0.sessOk sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok)) sF)
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C
          (bhAbortS sS mId 0 sS.hyb.p0.sessOk sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok)
          sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_abort 0 hInv _ _ _ (fun _ _ h => h) (fun _ _ h => h) hq
    (hsim.trans (simEval_abortMul (hInv.capF_eq.symm ▸ hm) 0 _)) hreal

private theorem bh_p0_eval_branch {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : MulNetQ} {sS : HComMulSimState} {sF : HComMulState} (v : α)
    (p : BHCoinSpace (cap κ) κ → ProbOracleComp MulPartySpec α)
    (kR : BHCoinSpace (cap κ) κ → α → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState))
    (hreal : ∀ ω, hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1 = (p ω >>= kR ω))
    (heval : ∀ ω,
      realOuterEval cap κ C (p ω >>= kR ω)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((bhEff sS sF ω).aux (cap κ) κ), splitOT κ C sS.ot (bhEff sS sF ω)) =
      realOuterEval cap κ C (kR ω v)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((bhEff sS sF ω).aux (cap κ) κ), splitOT κ C sS.ot (bhEff sS sF ω)))
    (hk : (∀ ω, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
      realOuterEval cap κ C (kR ω v)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((bhEff sS sF ω).aux (cap κ) κ), splitOT κ C sS.ot (bhEff sS sF ω))) →
      BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  hk fun ω => (congrArg (fun x => realOuterEval cap κ C x _) (hreal ω)).trans (heval ω)

private theorem bh_p0_queryOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) {mId : ℕ} (hm : mId < cap κ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    {ids : List ℕ} (hnu : ids.all (· < cap κ) = false)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (kR : BHCoinSpace (cap κ) κ → Option HComAndOutput →
      ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState))
    (hreal : ∀ ω, hComMulNetHandle (cap κ) κ C q
      (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1 = (qHComAnd 0 (.queryOpen ids) >>= kR ω))
    (hwaitS : (sS.hcom.stepInput 0 (.queryOpen ids)).1 = none →
      simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl .ack), (sS, sF)))
    (habS : (sS.hcom.stepInput 0 (.queryOpen ids)).1 = some .aborted →
      simEval cap κ C simOutTag net sF = simEval cap κ C simOutTag (qIdealBack (.abortMul mId 0) >>=
        fun _ => pure (.ack, bhAbortS sS mId 0 sS.hyb.p0.sessOk sS.hyb.p1.check1Ok
          sS.hyb.p1.check2Ok)) sF)
    (hopen : ∀ b, (sS.hcom.stepInput 0 (.queryOpen ids)).1 = some (.openedLin ids b) →
      (∀ ω, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        realOuterEval cap κ C (kR ω (some (.openedLin ids b)))
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2) →
      BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF)
    (hwaitR : ∀ ω, kR ω none = pure (.ack, (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1) := by
      intro _
      simp [mkRealState, mkP0, h0])
    (habR : ∀ ω, kR ω (some .aborted) = pure (.ack, (mkRealState (cap κ) κ C
      (bhAbortS sS mId 0 sS.hyb.p0.sessOk sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok)
      sF (bhEff sS sF ω)).1) := by
      intro _
      simp [mkRealState, mkP0, bhAbortS, h0]) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_p0_eval_branch (sS.hcom.stepInput 0 (.queryOpen ids)).1
    (fun _ => qHComAnd 0 (.queryOpen ids)) kR hreal
    (fun _ => realOuterEval_queryOpen_aux h0 hInv.hcom hnu _ _ _) fun hrealEval => by
      rcases queryOpen_cases sS.hcom 0 ids with ho | ho | ⟨b, ho⟩
      · exact bh_outer_noop hInv .ack hq (hwaitS ho) fun ω => by
          simp only [hrealEval ω, ho, hwaitR ω, realOuterEval_pure]
          rfl
      · exact bh_p0_abort hm hInv hq (habS ho) fun ω => by
          simp only [hrealEval ω, ho, habR ω, realOuterEval_pure]
          rfl
      · exact hopen b ho fun ω => by
          simp only [hrealEval ω, ho]
          rfl

/-! ### 1. `initR` -/

private def bhInitRState (c κ mId : ℕ) (sp : MulSpec) (sS : HComMulSimState) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      req := Function.update sS.hyb.p0.req mId (some sp)
      rBit := Function.update sS.hyb.p0.rBit mId (some false) } }
    hcom := (sS.hcom.stepInput 0 (.commit (slotR c κ mId) false)).2 }

private theorem bh_initR_inv {c κ mId : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec}
    (hrb : sS.hyb.p0.rBit mId = none) (hreqF : (sF.mulSlots mId).req 0 = some sp)
    (hbd : sS.hyb.p0.beaverD mId = none) :
    let sS' := bhInitRState c κ mId sp sS
    (∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω) ∧ BHInv c κ C sS' sF := by
  intro sS'
  have hcomEq : sS'.hcom = sS.hcom.setBit 0 (slotR c κ mId) false := by
    simp [sS', bhInitRState, stepInput_commit_eq, hInv.hcom.capS 0, slotR_lt hm,
      Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none,
      (hInv.sess mId).rBitSlot hm, hrb]
  have hsh := (hInv.sess mId).shares_eq_none_of_beaverD_none hbd
  have hr (ω : BHCoinSpace c κ) : bhEffR sS' sF ω = bhEffR sS sF ω := funext fun m => by
    by_cases hme : m = mId <;> simp [bhEffR, sS', bhInitRState, hme, hbd]
  have heff (ω : BHCoinSpace c κ) : bhEff sS' sF ω = bhEff sS sF ω :=
    bhEff_eq_of_base (hr ω) rfl (bhEffU0_eq_of_eq_r hsh (hr ω) (fun _ _ => rfl)
      (fun _ _ => rfl) fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
  have hqExt : OptExt sS.hyb.p0.req sS'.hyb.p0.req := OptExt.update_of_eq fun sp' hsp =>
    (Option.some.inj (hreqF ▸ (hInv.sess mId).p0ReqSub sp' hsp)).symm
  have hb0 : (sS'.hcom.hcom.bank 0).bits =
      Function.update (sS.hcom.hcom.bank 0).bits (slotR c κ mId) (some false) := by
    simp [hcomEq, HComAndState.setBit]
  have hb1 : (sS'.hcom.hcom.bank 1).bits = (sS.hcom.hcom.bank 1).bits := by
    simp [hcomEq, HComAndState.setBit]
  refine ⟨heff, hInv.corrupt, hInv.hcom.commitS_honest h0 _ _,
    { hInv.ot with send := fun s m j h =>
        let r := hInv.ot.send s m j h
        ⟨r.1, r.2.1, hqExt m s r.2.2.1, r.2.2.2⟩ },
    fun m => ?_,
    hInv.openSound.mono (commit_opened _ 0 _ _) (fun _ => OptExt.refl _)
      (commit_optExt _ 0 _ _) (fun ω => ⟨ω, heff ω⟩),
    hInv.openTag.of_same (commit_opened _ 0 _ _ 0) (commit_opened _ 0 _ _ 1) rfl rfl rfl rfl⟩
  rcases eq_or_ne m mId with rfl | hme
  · have hs := hInv.sess m
    exact { hs with
      p0ReqSub := fun s' h => (Option.some.inj (by simpa [sS', bhInitRState] using h)) ▸ hreqF
      rBitReq := fun _ => by simp [sS', bhInitRState]
      rBitSlot := fun _ => by
        rw [hb0]
        simp [sS', bhInitRState]
      otDataImp := fun j h => ⟨(hs.otDataImp j h).1, by simp [sS', bhInitRState]⟩
      otDataSlotR := fun hm' j hj t ht => by
        rw [hb0]
        simp [(slotR_ne_slotMaskR hj ht).symm, hs.otDataSlotR hm' j hj t ht, sS', bhInitRState]
      otDataSlotU := fun hm' j hj t ht => by
        rw [hb0]
        simp [(slotR_ne_slotMaskU hj ht).symm, hs.otDataSlotU hm' j hj t ht, sS', bhInitRState]
      recvVImp := fun j h => absurd (hs.otDataImp j (hs.recvVImp j h).2.1).2 (by simp [hrb])
      recvVSlotC := fun hm' j hj => hb1 ▸ hs.recvVSlotC hm' j hj
      recvVSlotV := fun hm' j hj t ht => hb1 ▸ hs.recvVSlotV hm' j hj t ht
      beaverDImp := fun _ hd => absurd hd (by simp [sS', bhInitRState, hbd])
      beaverEImp := fun e he =>
        let ⟨ha, sp', hq0, hq1, hb⟩ := hs.beaverEImp e he
        ⟨ha, sp', hqExt m _ hq0, hq1, hb⟩
      sharesImp := fun _ _ hv => absurd hv (by simp [hsh])
      beaverUImp := fun hu =>
        let ⟨_, _, _, _, hsh', _⟩ := hs.beaverUImp hu
        absurd hsh' (by simp [hsh]) }
  · exact (hInv.sess m).frame
      { req0 := Function.update_of_ne hme _ _, rBit := Function.update_of_ne hme _ _
        slot0 := fun _ => ⟨by simp only [hb0, Function.update_of_ne (fun h => hme (slotR_inj h))],
          fun _ hj _ ht => by simp [hb0, (slotR_ne_slotMaskR hj ht).symm],
          fun _ hj _ ht => by simp [hb0, (slotR_ne_slotMaskU hj ht).symm]⟩
        slot1 := fun _ => by simp [hb1] }

/-- Both-honest `BHStepOk` lemma for `MulNetQ.initR`. -/
theorem bh_step_initR {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.initR mId)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨⟨hm, hrb⟩, hab⟩ :
      (mId < cap κ ∧ sS.hyb.p0.rBit mId = none) ∧ sS.hyb.p0.aborted mId = false := by
    simpa [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] using hg
  rcases hreq : (sF.mulSlots mId).req 0 with _ | sp
  · exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, simEval_qIdealBack_bind,
            HComMulState.stepBackdoor, hInv.capF_eq.symm ▸ hm, ProbComp.eval_pure, PMF.pure_bind,
            hreq, simEval_pure])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, hreq,
        Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        realOuterEval_pure]
  · have hbd := Option.eq_none_iff_forall_ne_some.mpr fun d hd => by
      simpa [hrb] using ((hInv.sess mId).beaverDImp d hd).1
    have ⟨heff, hInv'⟩ := bh_initR_inv h0 hInv hm hrb hreq hbd
    refine bh_outer_resample_bool (r := .ack) (sS' := bhInitRState (cap κ) κ mId sp sS)
      (bhLensRBit ⟨mId, hm⟩)
      ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
        simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, simEval_qIdealBack_bind,
          HComMulState.stepBackdoor, hInv.capF_eq.symm ▸ hm, ProbComp.eval_pure, Fin.isValue,
          PMF.pure_bind, hreq, simEval_pure, bhInitRState]
        rfl) heff hInv' fun ω => ?_
    simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, hm, decide_true,
      hreq, Option.isSome_some, hrb, Option.map_none, Option.isNone_none, hab, Bool.not_false,
      Bool.and_self, realOuterEval_sample_bind]
    refine congrArg (PMF.bind unifBool.eval) (funext fun R => ?_)
    set ω' := (bhLensRBit ⟨mId, hm⟩).set ω R
    have ⟨hhc, hot, hp1, hrbEq, hodEq⟩ := bh_mkReal_congr_parts h0
      (bh_mkReal_congr_coins (ω₁ := ω) (ω₂ := ω') hInv
        (fun m hm' hs => by by_cases h : (⟨m, hm'⟩ : Fin (cap κ)) = ⟨mId, hm⟩ <;> simp_all [ω'])
        (fun m hm' _ _ _ => by by_cases h : (⟨m, hm'⟩ : Fin _) = ⟨mId, hm⟩ <;> simp [ω', h])
        (fun m hm' _ _ _ => by by_cases h : (⟨m, hm'⟩ : Fin _) = ⟨mId, hm⟩ <;> simp [ω', h])
        (fun m hm' _ _ _ => by by_cases h : (⟨m, hm'⟩ : Fin _) = ⟨mId, hm⟩ <;> simp [ω', h])
        (fun m hm' _ _ _ => by by_cases h : (⟨m, hm'⟩ : Fin _) = ⟨mId, hm⟩ <;> simp [ω', h]))
    have hRval' : (bhEff sS sF ω').r mId = R := by simp [bhEff, bhEffR, hm, hbd, ω']
    have hRval : (bhEff sS sF ω').aux (cap κ) κ 0 (slotR (cap κ) κ mId) = R :=
      (decodeAuxBit0_slotR ..).trans hRval'
    rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
    dsimp only
    rw [hhc, hot, ← hRval, splitHCom_commit_aux (hInv.hcom.capS 0) _ h0 (c_le_slotR _ _ _) false]
    refine congrArg (fun p => PMF.pure ((.inr (.inl MulNetR.ack) :
        RoutedNetR HComMulOutput HComMulCompNetR), p)) ?_
    simp only [← hp1, bhInitRState, hrbEq, hodEq,
      HComMulHybridState.mk.injEq, MulP0State.mk.injEq, true_and, and_true, Prod.mk.injEq]
    rw [hRval, ← hRval', ← update_option_map sS.hyb.p0.rBit (bhEff sS sF ω').r mId false]

/-! ### 2. `startOT0` -/

private def bhStartOT0State (c κ mId j : ℕ) (sp : MulSpec) (sS : HComMulSimState) :
    HComMulSimState :=
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      otData := Function.update sS.hyb.p0.otData mId
        (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU))) } }
    hcom := commitListPure 0 (slotMaskU c κ mId j) zsU (mulOTLen κ)
      (commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom)
    ot := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2 }

private theorem bh_startOT0_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ) {sp : MulSpec}
    (hq0 : sS.hyb.p0.req mId = some sp) (hrb : (sS.hyb.p0.rBit mId).isSome = true) :
    BHInv c κ C (bhStartOT0State c κ mId j sp sS) sF := by
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  have hf1 := commitListPure_frame 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  have hf2 := commitListPure_frame 0 (slotMaskU c κ mId j) zsU (mulOTLen κ)
    (commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom)
  have hopen q := (hf2.2.1 q).trans (hf1.2.1 q)
  have hb1 := (hf2.2.2.1 1 (by decide)).trans (hf1.2.2.1 1 (by decide))
  have hodExt m' j' hs := isSome_update2 sS.hyb.p0.otData mId j m' j' (zsR, zsU) hs
  dsimp only [bhStartOT0State]
  refine ⟨hInv.corrupt,
    SplitHComInv.commitListS_honest h0 _ _ _ (SplitHComInv.commitListS_honest h0 _ _ _ hInv.hcom),
    hInv.ot.send_honest hm hj rfl rfl rfl rfl hq0 (by simp) hodExt, fun m => ?_,
    hInv.openSound.mono hopen (fun _ => OptExt.refl _)
      (fun q => (commitListPure_optExt 0 _ _ _ _ q).trans (commitListPure_optExt 0 _ _ _ _ q))
      (fun ω => ⟨ω, rfl⟩),
    hInv.openTag.of_same (hopen 0) (hopen 1) rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  exact { hs with
    rBitSlot := fun hm' => by
      rw [hf2.2.2.2.1 _ fun _ ht => slotR_ne_slotMaskU hj ht,
        hf1.2.2.2.1 _ fun _ ht => slotR_ne_slotMaskR hj ht]
      exact hs.rBitSlot hm'
    otDataImp := fun j' h => if hp : m = mId ∧ j' = j then ⟨hp.2 ▸ hj, hp.1 ▸ hrb⟩
      else hs.otDataImp j' (by simpa only [update_update_apply_of_ne hp] using h)
    otDataSlotR := fun hm' j' hj' t ht => by
      rw [hf2.2.2.2.1 _ fun _ ht' => slotMaskR_ne_slotMaskU hj' ht hj ht']
      by_cases hp : m = mId ∧ j' = j
      · rcases hp with ⟨rfl, rfl⟩
        simpa using hf1.2.2.2.2 t ht ((hInv.hcom.capS 0).symm ▸ slotMaskR_lt hm hj ht)
      · rw [hf1.2.2.2.1 _ fun _ ht' he =>
          hp ⟨(slotMaskR_inj hj' ht hj ht' he).1, (slotMaskR_inj hj' ht hj ht' he).2.1⟩]
        simpa only [update_update_apply_of_ne hp] using hs.otDataSlotR hm' j' hj' t ht
    otDataSlotU := fun hm' j' hj' t ht => by
      by_cases hp : m = mId ∧ j' = j
      · rcases hp with ⟨rfl, rfl⟩
        simpa using
          hf2.2.2.2.2 t ht (((hf1.1 0).trans (hInv.hcom.capS 0)).symm ▸ slotMaskU_lt hm hj ht)
      · rw [hf2.2.2.2.1 _ fun _ ht' he =>
            hp ⟨(slotMaskU_inj hj' ht hj ht' he).1, (slotMaskU_inj hj' ht hj ht' he).2.1⟩,
          hf1.2.2.2.1 _ fun _ ht' => (slotMaskR_ne_slotMaskU hj ht' hj' ht).symm]
        simpa only [update_update_apply_of_ne hp] using hs.otDataSlotU hm' j' hj' t ht
    recvVImp := fun j' h => (hs.recvVImp j' h).imp id (And.imp (hodExt m j') id)
    recvVSlotC := fun hm' j' hj' => hb1 ▸ hs.recvVSlotC hm' j' hj'
    recvVSlotV := fun hm' j' hj' t ht => hb1 ▸ hs.recvVSlotV hm' j' hj' t ht
    chal1Imp := fun j' e y a h => (hs.chal1Imp j' e y a h).imp (hodExt m j') id
    chal2Imp := fun j' e y a h => (hs.chal2Imp j' e y a h).imp (hodExt m j') id }

private theorem bh_startOT0_coins {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF) (hm : mId < c)
    (hj : j < mulCheckReps κ) (hod : sS.hyb.p0.otData mId j = none) (ω : BHCoinSpace c κ)
    {rM uM : List Bool} (hrM : rM.length = 2 * mulCheckReps κ) (huM : uM.length = mulOTLen κ) :
    let ω' := (bhLensSub ⟨mId, hm⟩ ⟨j, hj⟩).set ω (packSubCoins (mulCheckReps κ) rM uM)
    mkRealState c κ C sS sF (bhEff sS sF ω) = mkRealState c κ C sS sF (bhEff sS sF ω') ∧
      (bhEff sS sF ω').r mId = (bhEff sS sF ω).r mId ∧
      (bhEff sS sF ω').rList κ mId j = rM ∧
      (bhEff sS sF ω').uList κ mId j = uM := by
  intro ω'
  have hc1N := (Option.eq_none_iff_forall_ne_some (o := sS.chal1Data mId j)).mpr
    fun ⟨e, y, a⟩ hx => by simpa [hod] using ((hInv.sess mId).chal1Imp j e y a hx).1
  have hc2N := (Option.eq_none_iff_forall_ne_some (o := sS.chal2Data mId j)).mpr
    fun ⟨e, y, a⟩ hx => by simpa [hod] using ((hInv.sess mId).chal2Imp j e y a hx).1
  let p := packSubCoins (mulCheckReps κ) rM uM
  have hω' : ω' = Function.update ω ⟨mId, hm⟩
      { ω ⟨mId, hm⟩ with
        u0 := Function.update (ω ⟨mId, hm⟩).u0 ⟨j, hj⟩ p.u0
        r1 := Function.update (ω ⟨mId, hm⟩).r1 ⟨j, hj⟩ p.r1
        r2 := Function.update (ω ⟨mId, hm⟩).r2 ⟨j, hj⟩ p.r2
        u1 := Function.update (ω ⟨mId, hm⟩).u1 ⟨j, hj⟩ p.u1
        u2 := Function.update (ω ⟨mId, hm⟩).u2 ⟨j, hj⟩ p.u2 } := rfl
  have hsub (m) (hm' : m < c) (j') (hj' : j' < mulCheckReps κ)
      (hne : m = mId → j' ≠ j) :
      ((ω' ⟨m, hm'⟩).u0 ⟨j', hj'⟩ = (ω ⟨m, hm'⟩).u0 ⟨j', hj'⟩) ∧
      ((ω' ⟨m, hm'⟩).r1 ⟨j', hj'⟩ = (ω ⟨m, hm'⟩).r1 ⟨j', hj'⟩ ∧
        (ω' ⟨m, hm'⟩).r2 ⟨j', hj'⟩ = (ω ⟨m, hm'⟩).r2 ⟨j', hj'⟩) ∧
      ((ω' ⟨m, hm'⟩).u1 ⟨j', hj'⟩ = (ω ⟨m, hm'⟩).u1 ⟨j', hj'⟩ ∧
        (ω' ⟨m, hm'⟩).u2 ⟨j', hj'⟩ = (ω ⟨m, hm'⟩).u2 ⟨j', hj'⟩) := by
    rcases eq_or_ne m mId with rfl | hme
    · simp [hω', show (⟨j', hj'⟩ : Fin _) ≠ ⟨j, hj⟩ from fun h => hne rfl (Fin.mk.inj h)]
    · simp [hω', Fin.ext_iff, hme]
  have hneOf (m j') (hs : (sS.hyb.p0.otData m j').isSome = true) : m = mId → j' ≠ j := by
    rintro rfl rfl
    simp [hod] at hs
  have hcong := bh_mkReal_congr_coins hInv
    (fun m hm' _ => by by_cases h : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩ <;> simp [hω', h])
    (fun m hm' _ _ _ => by by_cases h : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩ <;> simp [hω', h])
    (fun m hm' j' hj' hs => (hsub m hm' j' hj' (hneOf m j' hs)).1.symm)
    (fun m hm' j' hj' hs => ⟨(hsub m hm' j' hj' (hneOf m j' hs)).2.1.1.symm,
      (hsub m hm' j' hj' (hneOf m j' hs)).2.1.2.symm⟩)
    (fun m hm' j' hj' hs => ⟨(hsub m hm' j' hj' (hneOf m j' hs)).2.2.1.symm,
      (hsub m hm' j' hj' (hneOf m j' hs)).2.2.2.symm⟩)
  have hshN := (hInv.sess mId).shares_eq_none_of_beaverD_none
    (Option.eq_none_iff_forall_ne_some.mpr fun d hd => by
      simpa [hod] using
        ((hInv.sess mId).recvVImp j (((hInv.sess mId).beaverDImp d hd).2.1 j hj)).2.1)
  refine ⟨hcong, by cases hbd : sS.hyb.p0.beaverD mId <;>
      simp only [bhEff, bhEffR, hm, ↓reduceDIte, hbd, hω', Function.update_self],
    List.ext_getElem (by simp [MulEff.rList, hrM]) fun t _ ht2 => ?_,
    List.ext_getElem (by simp [MulEff.uList, huM]) fun t _ ht2 => ?_⟩
  · simp only [MulEff.rList, List.getElem_ofFn, bhEff, bhEffMaskR, hm, hj, ↓reduceDIte, hc1N,
      hc2N, hω', Function.update_self, p, packSubCoins, List.getD_eq_getElem?_getD]
    split_ifs with htk _ <;>
      first | omega | simp [List.getElem?_eq_getElem ht2,
        Nat.add_sub_cancel' (Nat.le_of_not_lt (by assumption))] |
        simp [List.getElem?_eq_getElem ht2]
  · simp only [MulEff.uList, List.getElem_ofFn, bhEff, bhEffMaskU, hm, hj, ↓reduceDIte, hc1N,
      hc2N, hω', Function.update_self, p, packSubCoins, List.getD_eq_getElem?_getD]
    split_ifs with ht0 htk hsub'
    · subst ht0
      simp only [bhEffU0, hm, hj, ↓reduceDIte, hshN, Function.update_self,
        List.getElem?_eq_getElem ht2, Option.getD_some]
      split_ifs <;> rfl
    · simp [List.getElem?_eq_getElem ht2, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
    · simp [List.getElem?_eq_getElem ht2,
        show mulCheckReps κ + (t - mulCheckReps κ - 1) + 1 = t by omega]
    · dsimp only [mulOTLen] at huM
      omega

/-- Both-honest `BHStepOk` lemma for `MulNetQ.startOT0`. -/
theorem bh_step_startOT0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.startOT0 mId j)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨⟨hm, hj⟩, hod⟩ := (by simpa [Bool.and_eq_true, Option.isNone_iff_eq_none] using hg :
    ((mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p0.otData mId j = none) ∧ _).1
  rcases hrb : sS.hyb.p0.rBit mId with _ | rb
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hrb]
          cases sS.hyb.p0.req mId <;> rfl) fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
          Option.isNone_map, hg, hrb, Option.map_none]
        cases (sF.mulSlots mId).req 0 <;> rfl
  · obtain ⟨sp, hq0, hqF, _⟩ := bh_p0_req_of_rBit (hInv.sess mId) (by simp [hrb])
    let sS' := bhStartOT0State (cap κ) κ mId j sp sS
    refine bhStepOk_bind (PMF.pure ()) (fun _ => .inr (.inl .ack)) (fun _ => sS') (fun _ => sF)
      ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
        simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, simEval_pure, PMF.pure_bind]
        rfl) ?_
      fun _ _ => bh_startOT0_inv h0 hInv hm hj hq0 (by simp [hrb])
    rw [PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun ω => ?_)).trans
      (resample_subCoins (bhLensSub (c := cap κ) (κ := κ) ⟨mId, hm⟩ ⟨j, hj⟩) fun ω => PMF.pure
        ((.inr (.inl MulNetR.ack) : RoutedNetR HComMulOutput HComMulCompNetR),
          mkRealState (cap κ) κ C sS' sF (bhEff sS' sF ω)))
    rw [closeEval_real_outer]
    simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0,
      ↓reduceIte, Option.isNone_map, hg, hqF, hrb, Option.map_some, realOuterEval_sample_bind,
      eval_uniformBits]
    refine PMF.bind_congr_on_support _ _ _ fun rM hrM =>
      PMF.bind_congr_on_support _ _ _ fun uM huM => ?_
    obtain ⟨hcong, hRe, hRL, hUL⟩ := bh_startOT0_coins hInv hm hj hod ω
      (length_of_mem_support_uniformList hrM) (length_of_mem_support_uniformList huM)
    set ω' := (bhLensSub ⟨mId, hm⟩ ⟨j, hj⟩).set ω (packSubCoins (mulCheckReps κ) rM uM)
    have ⟨hhc, hot, hp1, hrbEq, hodEq⟩ := bh_mkReal_congr_parts h0 hcong
    let zsR := List.replicate (2 * mulCheckReps κ) false
    let zsU := List.replicate (mulOTLen κ) false
    rw [realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
      realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
      realOuterEval_bind_of_pure (runFrom_eager_qOT h0 _ _ _), realOuterEval_pure, hhc, hot,
      splitHCom_commitList_aux _ h0 _ rM zsR (2 * mulCheckReps κ) sS.hcom (hInv.hcom.capS 0)
        (fun _ _ => c_le_slotMaskR ..) (fun k hk => (hRL ▸ MulEff.rList_getD _ _ _ _ hk).trans
          (decodeAuxBit0_slotMaskR _ _ _ hj hk _ _ _).symm),
      splitHCom_commitList_aux _ h0 _ uM zsU (mulOTLen κ) _
        ((commitListPure_cap 0 _ _ _ _ 0).trans (hInv.hcom.capS 0))
        (fun _ _ => c_le_slotMaskU ..) (fun k hk => (hUL ▸ MulEff.uList_getD _ _ _ _ hk).trans
          (decodeAuxBit0_slotMaskU _ _ _ hj hk _ _ _).symm),
      show List.zipWith (· ^^ ·) uM ((bhEff sS sF ω).r mId :: rM) =
        (bhEff sS sF ω').m1List κ mId j by simp [MulEff.m1List, hUL, hRL, hRe],
      ← hUL, splitOT_send_honest h0 sS.ot (bhEff sS sF ω') sp mId j (hInv.ot.len _) ⟨zsU, zsU⟩,
      hUL, show bhEff sS' sF ω' = bhEff sS sF ω' from rfl]
    refine congrArg (fun p => PMF.pure ((.inr (.inl MulNetR.ack) :
        RoutedNetR HComMulOutput HComMulCompNetR), p)) ?_
    simp only [sS', bhStartOT0State, ← hp1, hrbEq, hodEq, ← hRL, ← hUL,
      HComMulHybridState.mk.injEq, MulP0State.mk.injEq, true_and, and_true, Prod.mk.injEq]
    exact ⟨(congrFun hodEq mId).symm ▸ update2_option_map sS.hyb.p0.otData _ mId j _, rfl, rfl⟩

/-! ### 3. `respondChal1` and 4. `sendChal2` -/

private def bhChalState (p2 : Bool) (c κ mId j : ℕ) (sS : HComMulSimState) (es ys as : List Bool) :
    HComMulSimState :=
  match p2 with
  | false =>
    { sS with
      hyb := { sS.hyb with p0 := { sS.hyb.p0 with
        chal1Done := Function.update sS.hyb.p0.chal1Done mId
          (Function.update (sS.hyb.p0.chal1Done mId) j true) } }
      hcom := setOpenedPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es ys as (mulCheckReps κ)
        sS.hcom
      chal1Data := Function.update sS.chal1Data mId
        (Function.update (sS.chal1Data mId) j (some (es, ys, as))) }
  | true =>
    { sS with
      hyb := { sS.hyb with p0 := { sS.hyb.p0 with
        chal2 := Function.update sS.hyb.p0.chal2 mId
          (Function.update (sS.hyb.p0.chal2 mId) j (some es)) } }
      hcom := setOpenedPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es ys as (mulCheckReps κ)
        sS.hcom
      chal2Data := Function.update sS.chal2Data mId
        (Function.update (sS.chal2Data mId) j (some (es, ys, as))) }

private theorem bh_eff_chal_eq (p2 : Bool) {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} {sF : HComMulState}
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (es ys as : List Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhChalState p2 c κ mId j sS es ys as) sF ω =
      bhEff sS sF ((bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩).set
        ((bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω
          fun t => ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId))
        fun t => as.getD t.val false ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)) := by
  let K := mulCheckReps κ
  set sS' := bhChalState p2 c κ mId j sS es ys as
  let fR (t : Fin K) := ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId)
  let fU (t : Fin K) := as.getD t.val false ^^ (es.getD t.val false && bhEffU0 sS sF ω mId j)
  set ω' := (bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩).set
    ((bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω fR) fU
  have hbase (m' : Fin c) : (ω' m').rBit = (ω m').rBit ∧ (ω' m').choice = (ω m').choice ∧
      (ω' m').u0 = (ω m').u0 := by
    by_cases h : m' = ⟨mId, hm⟩ <;> cases p2 <;> simp [ω', h]
  have hR0 : bhEffR sS sF ω' = bhEffR sS sF ω := funext fun _ => by simp only [bhEffR, (hbase _).1]
  have hr : bhEffR sS' sF ω = bhEffR sS sF ω' := by cases p2 <;> exact hR0.symm
  have hc : bhEffC sS' sF ω = bhEffC sS sF ω' := funext fun _ => funext fun _ => by
    cases p2 <;> simp only [sS', bhChalState, bhEffC, (hbase _).2.1]
  have hU00 : bhEffU0 sS sF ω' = bhEffU0 sS sF ω := funext fun _ => funext fun _ => by
    simp only [bhEffU0, hR0, (hbase _).2.2]
  have hu0 : bhEffU0 sS' sF ω = bhEffU0 sS sF ω' := by cases p2 <;> exact hU00.symm
  have hbr (isU is2 : Bool) (g : _ → _ → _ → Bool) {m' j'} (hm' : m' < c) (hj' : j' < K)
      (k : Fin K) (hg : m' = mId → j' = j → g es ys as = (if isU then fU else fR) k) :
      (match (if is2 then sS'.chal2Data else sS'.chal1Data) m' j' with
        | some (e, y, a) => g e y a
        | none => (bhChalLens isU is2 ⟨m', hm'⟩ ⟨j', hj'⟩).get ω k) =
      (match (if is2 then sS.chal2Data else sS.chal1Data) m' j' with
        | some (e, y, a) => g e y a
        | none => (bhChalLens isU is2 ⟨m', hm'⟩ ⟨j', hj'⟩).get ω' k) := by
    by_cases hp : is2 = p2 ∧ m' = mId ∧ j' = j
    · rcases hp with ⟨rfl, rfl, rfl⟩
      cases isU <;> cases is2 <;> simp [sS', bhChalState, ω', hcn, hg rfl rfl]
    · rw [show (if is2 then sS'.chal2Data else sS'.chal1Data) m' j' =
          (if is2 then sS.chal2Data else sS.chal1Data) m' j' by
        cases is2 <;> cases p2 <;> first | rfl |
          exact update_update_apply_of_ne fun h => hp ⟨rfl, h⟩,
        show (bhChalLens isU is2 ⟨m', hm'⟩ ⟨j', hj'⟩).get ω' =
          (bhChalLens isU is2 ⟨m', hm'⟩ ⟨j', hj'⟩).get ω by
          rcases eq_or_ne (⟨m', hm'⟩ : Fin c) ⟨mId, hm⟩ with hm2 | hm2
          · rcases eq_or_ne (⟨j', hj'⟩ : Fin K) ⟨j, hj⟩ with hj2 | hj2
            · cases isU <;> cases is2 <;> cases p2 <;>
                first | exact (hp ⟨rfl, Fin.mk.inj hm2, Fin.mk.inj hj2⟩).elim | simp [ω', hm2, hj2]
            · cases isU <;> cases is2 <;> cases p2 <;> simp [ω', hm2, hj2]
          · cases isU <;> cases is2 <;> cases p2 <;> simp [ω', hm2]]
  have hmR : bhEffMaskR sS' sF ω = bhEffMaskR sS sF ω' :=
    funext fun m' => funext fun j' => funext fun t => by
      dsimp only [bhEffMaskR]
      rw [congrFun hr m', congrFun hR0 m']
      split_ifs with hm' hj'
      · exact hbr false false _ hm' hj' _ fun h _ => h ▸ rfl
      · exact hbr false true _ hm' hj' _ fun h _ => h ▸ rfl
      all_goals rfl
  have hmU : bhEffMaskU sS' sF ω = bhEffMaskU sS sF ω' :=
    funext fun m' => funext fun j' => funext fun t => by
      dsimp only [bhEffMaskU]
      rw [congrFun (congrFun hu0 m') j', congrFun (congrFun hU00 m') j']
      split_ifs with hm' hj'
      · rfl
      · exact hbr true false _ hm' hj' _ fun h1 h2 => h1 ▸ h2 ▸ rfl
      · exact hbr true true _ hm' hj' _ fun h1 h2 => h1 ▸ h2 ▸ rfl
      all_goals rfl
  exact MulEff.ext hr hmR hmU hc (funext fun _ => funext fun _ => funext fun _ => by
    simp only [bhEff, bhEffRecvV, hr, hc, hu0, hmR, hmU])

private theorem bh_eff_chal2_bits {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) {sS : HComMulSimState} {sF : HComMulState}
    {es ys as : List Bool} (hc2 : sS.chal2Data mId j = some (es, ys, as))
    (ω : BHCoinSpace c κ) :
    let K := mulCheckReps κ
    let ef := bhEff sS sF ω
    (ef.mR mId j (K + t) ^^ (es.getD t false && ef.r mId)) = ys.getD t false ∧
    (ef.mU mId j (K + t + 1) ^^ (es.getD t false && ef.mU mId j 0)) = as.getD t false :=
  ⟨by simp [bhEff, bhEffMaskR, hm, hj, show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega,
        ht, hc2],
   by dsimp only [bhEff]
      rw [bhEff_mU_zero]
      simp [bhEffMaskU, hm, hj, show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega,
        show mulCheckReps κ + t + 1 - mulCheckReps κ - 1 = t by omega, ht, hc2]⟩

private theorem bh_chal_inv (p2 : Bool) {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hrv : p2 = true → (sS.hyb.p1.recvV mId j).isSome = true)
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    {es ys as : List Bool} (hle : es.length = mulCheckReps κ)
    (hly : ys.length = mulCheckReps κ) (hla : as.length = mulCheckReps κ) :
    BHInv c κ C (bhChalState p2 c κ mId j sS es ys as) sF := by
  have hbits (q) : ((bhChalState p2 c κ mId j sS es ys as).hcom.hcom.bank q).bits =
      (sS.hcom.hcom.bank q).bits := by
    cases p2 <;> exact (setOpenedPairLoop_bits_other _ _ es ys as (mulCheckReps κ) sS.hcom).1 q
  have hmono := hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _)
    (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_chal_eq p2 hm hj hcn es ys as ω⟩)
  refine ⟨hInv.corrupt,
    by cases p2 <;> exact SplitHComInv.setOpenedPairLoopS h0 _ _ _ _ _ _ hInv.hcom,
    by cases p2 <;> exact hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_,
    by cases p2 <;> exact hInv.openTag.of_opened_has_user (fun i _ _ hx hlt =>
      setOpenedPairLoop_opened_of_has_user hx hlt
        (fun _ e _ hy => by cases e <;> dsimp only [linY1, linY2] at hy <;>
          grind [c_le_slotMaskR, c_le_slotR])
        (fun _ e _ hy => by cases e <;> dsimp only [linA1, linA2] at hy <;>
          grind [c_le_slotMaskU]) (mulCheckReps κ) sS.hcom i) rfl rfl rfl rfl⟩
  · have hs := (hInv.sess m).of_same_bits
      (sS' := { sS with hcom := (bhChalState p2 c κ mId j sS es ys as).hcom })
      rfl rfl rfl rfl hbits (fun _ => OptExt.refl _)
    cases p2
    · exact { hs with
        chal1Iff := fun j' => by
          by_cases hp : m = mId ∧ j' = j <;>
            simp [bhChalState, hp, update_update_apply_of_ne, hs.chal1Iff j']
        chal1Imp := fun j' e' y' a' h => if hp : m = mId ∧ j' = j then by
            rcases hp with ⟨rfl, rfl⟩
            rcases (by simpa [bhChalState] using h : es = e' ∧ ys = y' ∧ as = a') with
              ⟨rfl, rfl, rfl⟩
            exact ⟨hod, hle, hly, hla⟩
          else (hInv.sess m).chal1Imp j' e' y' a'
            (by simpa only [bhChalState, update_update_apply_of_ne hp] using h) }
    · exact { hs with
        chal2Eq := fun j' => by
          by_cases hp : m = mId ∧ j' = j <;>
            simp [bhChalState, hp, update_update_apply_of_ne, (hInv.sess m).chal2Eq j']
        chal2Imp := fun j' e' y' a' h => if hp : m = mId ∧ j' = j then by
            rcases hp with ⟨rfl, rfl⟩
            rcases (by simpa [bhChalState] using h : es = e' ∧ ys = y' ∧ as = a') with
              ⟨rfl, rfl, rfl⟩
            exact ⟨hod, hrv rfl, hle, hly, hla⟩
          else (hInv.sess m).chal2Imp j' e' y' a'
            (by simpa only [bhChalState, update_update_apply_of_ne hp] using h) }
  · cases p2 <;> refine hmono.of_setOpenedPairLoop h0 (mulCheckReps κ) fun t ht ω => ?_
    · have hsp := bh_linYA1_spec h0 (hInv.sess mId) ht hod
        (bhEff (bhChalState false c κ mId j sS es ys as) sF ω) (es.getD t false)
      exact ⟨⟨hsp.1.1, hsp.1.2.trans (by simp [bhEff, bhEffMaskR, hm, hj, ht, bhChalState])⟩,
        ⟨hsp.2.1, hsp.2.2.trans (by simp [bhEff, bhEffMaskU, hm, hj, ht, bhChalState])⟩⟩
    · have hsp := bh_linYA2_spec h0 (hInv.sess mId) ht hod
        (bhEff (bhChalState true c κ mId j sS es ys as) sF ω) (es.getD t false)
      have hcb := bh_eff_chal2_bits hm hj ht (sS := bhChalState true c κ mId j sS es ys as)
        (sF := sF) (es := es) (ys := ys) (as := as) (by simp [bhChalState]) ω
      exact ⟨⟨hsp.1.1, hsp.1.2.trans hcb.1⟩, ⟨hsp.2.1, hsp.2.2.trans hcb.2⟩⟩

private theorem bhStepOk_chal (p2 : Bool) {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {mId j : ℕ} (q : MulNetQ)
    (resp : List Bool → MulNetR) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hrv : p2 = true → (sS.hyb.p1.recvV mId j).isSome = true)
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (p_es : PMF (List Bool)) (hp_es : ∀ es ∈ p_es.support, es.length = mulCheckReps κ)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      p_es.bind fun es => (uniformList (mulCheckReps κ)).bind fun ys =>
        (uniformList (mulCheckReps κ)).bind fun as =>
          PMF.pure (.inr (.inl (resp es)), (bhChalState p2 (cap κ) κ mId j sS es ys as, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
      p_es.bind fun es =>
        let ys := List.ofFn fun t => (bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffR sS sF ω mId)
        let as := List.ofFn fun t => (bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && bhEffU0 sS sF ω mId j)
        PMF.pure (.inr (.inl (resp es)),
          mkRealState (cap κ) κ C (bhChalState p2 (cap κ) κ mId j sS es ys as) sF
            (bhEff (bhChalState p2 (cap κ) κ mId j sS es ys as) sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  let K := mulCheckReps κ
  let p : PMF (List Bool × List Bool × List Bool) := p_es.bind fun es =>
    (uniformList K).bind fun ys => (uniformList K).bind fun as => PMF.pure (es, ys, as)
  refine bhStepOk_bind p (fun x => .inr (.inl (resp x.1)))
    (fun x => bhChalState p2 (cap κ) κ mId j sS x.1 x.2.1 x.2.2) (fun _ => sF)
    (by rw [closeEval_sim_outer _ _ _ _ _ _ hq, hsim]
        dsimp only [p]
        pmf_swap) ?_
    fun x hx => by
      dsimp only [p] at hx
      supp_cases hx with ⟨es, hes, ys, hys, as, has, rfl⟩
      exact bh_chal_inv p2 h0 hInv hm hj hod hrv hcn (hp_es es hes)
        (length_of_mem_support_uniformList hys) (length_of_mem_support_uniformList has)
  rw [show (fun ω => Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer q)))).run (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)))) =
          _ from funext fun ω => (closeEval_real_outer ..).trans (hreal ω)]
  dsimp only [p]
  pmf_swap with es
  let LR := bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩
  let LU := bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩
  have hRU (isU : Bool) ω x :
      bhEffR sS sF ((bhChalLens isU p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) mId = bhEffR sS sF ω mId ∧
      bhEffU0 sS sF ((bhChalLens isU p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) mId j =
        bhEffU0 sS sF ω mId j := by
    have hr : bhEffR sS sF ((bhChalLens isU p2 ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) mId =
        bhEffR sS sF ω mId := by
      cases isU <;> cases p2 <;>
        simp only [bhEffR, hm, ↓reduceDIte, bhChalLens_set, Function.update_self]
    exact ⟨hr, by dsimp only [bhEffU0]
                  rw [hr]
                  split_ifs <;> cases isU <;> cases p2 <;> simp [Function.update_self]⟩
  exact (StateLens.uniform_expose_xor_uniformList_pair LR LU
    (fun ω t => es.getD t.val false && bhEffR sS sF ω mId)
    (fun ω t => es.getD t.val false && bhEffU0 sS sF ω mId j)
    (fun ω x => funext fun _ => congrArg _ (hRU false ω x).1)
    (fun ω x => funext fun _ => congrArg _ (hRU true ω x).2)
    (fun ω x => funext fun _ => congrArg _ (hRU false ω x).2)
    (fun ω x => by cases p2 <;> simp [LR, LU])
    (fun ys as ω => PMF.pure ((.inr (.inl (resp es)) :
        RoutedNetR HComMulOutput HComMulCompNetR),
      mkRealState (cap κ) κ C (bhChalState p2 (cap κ) κ mId j sS es ys as) sF
        (bhEff (bhChalState p2 (cap κ) κ mId j sS es ys as) sF ω)))
    (fun ys as ω x => by
      rw [bh_eff_chal_eq p2 hm hj hcn es ys as (LR.set ω x), bh_eff_chal_eq p2 hm hj hcn es ys as ω,
        (hRU false ω x).1, (hRU false ω x).2]
      simp only [LR, StateLens.set_set])
    (fun ys as ω x => by
      rw [bh_eff_chal_eq p2 hm hj hcn es ys as (LU.set ω x), bh_eff_chal_eq p2 hm hj hcn es ys as ω,
        (hRU true ω x).1, (hRU true ω x).2, show ∀ fr fu,
          LU.set (LR.set (LU.set ω x) fr) fu = LU.set (LR.set ω fr) fu from
          fun _ _ => by cases p2 <;> simp [LR, LU, Function.update_idem]])).trans (by pmf_swap)

private theorem bh_real_openCheckPair (p2 : Bool) {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF)
    (hod : (sS.hyb.p0.otData mId j).isSome = true)
    (hcn : (match p2 with | false => sS.chal1Data | true => sS.chal2Data) mId j = none)
    (es : List Bool) (ω : BHCoinSpace c κ) :
    let K := mulCheckReps κ
    let ys := List.ofFn fun t => (bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
      (es.getD t.val false && bhEffR sS sF ω mId)
    let as := List.ofFn fun t => (bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
      (es.getD t.val false && bhEffU0 sS sF ω mId j)
    let sS' := bhChalState p2 c κ mId j sS es ys as
    openCheckPairPure (if p2 then linY2 c κ mId j else linY1 c κ mId j)
        (if p2 then linA2 c κ mId j else linA1 c κ mId j) es K
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd ((bhEff sS sF ω).aux c κ)) =
      splitHCom c (c + c * mulSlotStride κ) C sS'.hcom sF.hcomAnd ((bhEff sS' sF ω).aux c κ) ∧
    bhEff sS' sF ω = bhEff sS sF ω := by
  intro K ys as sS'
  have hxor (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
  have heff : bhEff sS' sF ω = bhEff sS sF ω := by
    rw [bh_eff_chal_eq p2 hm hj hcn es ys as ω,
      show (fun t : Fin K => ys.getD t.val false ^^ (es.getD t.val false && bhEffR sS sF ω mId)) =
        (bhChalLens false p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω from funext fun t => by
          simp only [ys, List.getD_ofFn_of_lt _ t.isLt false, hxor],
      show (fun t : Fin K => as.getD t.val false ^^
          (es.getD t.val false && bhEffU0 sS sF ω mId j)) =
        (bhChalLens true p2 ⟨mId, hm⟩ ⟨j, hj⟩).get ω from funext fun t => by
          simp only [as, List.getD_ofFn_of_lt _ t.isLt false, hxor],
      StateLens.set_get, StateLens.set_get]
  have hs := hInv.sess mId
  rw [heff]
  refine ⟨(c1_openCheckPair_splitHCom h0 hj sS.hcom sF.hcomAnd (bhEff sS sF ω)
      (if p2 then (K + ·) else id) (fun t ht => by cases p2 <;> simp [K] <;> omega)
      (if p2 then linY2 c κ mId j else linY1 c κ mId j)
      (if p2 then linA2 c κ mId j else linA1 c κ mId j) es ys as
      ((hs.rBitSlot hm).trans (hs.otDataImp j hod).2)
      (fun t ht => (hs.otDataSlotR hm j hj t ht).trans hod)
      (fun t ht => (hs.otDataSlotU hm j hj t ht).trans hod)
      (fun _ _ => by cases p2 <;> rfl) (fun _ _ => by cases p2 <;> rfl)
      (fun t ht => by
        simp only [ys, List.getD_ofFn_of_lt _ ht false]
        cases p2 <;> simp [bhEff, bhEffMaskR, hm, hj, ht, hcn, K,
          show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega])
      (fun t ht => by
        simp only [as, List.getD_ofFn_of_lt _ ht false]
        dsimp only [bhEff]
        rw [bhEff_mU_zero]
        cases p2 <;> simp [bhEffMaskU, hm, hj, ht, hcn, K,
          show ¬(mulCheckReps κ + t < mulCheckReps κ) by omega,
          show mulCheckReps κ + t + 1 - mulCheckReps κ - 1 = t by omega])).trans
      (by cases p2 <;> rfl), rfl⟩

/-- Both-honest `BHStepOk` lemma for `MulNetQ.respondChal1`. -/
theorem bh_step_respondChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.respondChal1 mId j es)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  obtain ⟨⟨⟨⟨hm, hj⟩, hod⟩, hc1f⟩, hle⟩ :=
    (by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg :
      ((((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p0.otData mId j).isSome = true) ∧
        sS.hyb.p0.chal1Done mId j = false) ∧ es.length = mulCheckReps κ) ∧ _).1
  have hc1 := Option.not_isSome_iff_eq_none.mp (by simpa [hc1f] using (hInv.sess mId).chal1Iff j)
  obtain ⟨sp, hq0, _, _⟩ := bh_p0_req_of_rBit (hInv.sess mId) ((hInv.sess mId).otDataImp j hod).2
  refine bhStepOk_chal false h0 (.respondChal1 mId j es) (fun _ => .ack) hInv hm hj hod
    (fun h => nomatch h) hc1 (PMF.pure es)
    (fun _ he => ((PMF.mem_support_pure_iff _ _).mp he) ▸ hle) rfl
    (by
      simp only [PMF.pure_bind, hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, simEval_sample_bind,
        eval_uniformBits, sampleOrDeriveA, h1, decide_false, Bool.false_and, Bool.false_eq_true,
        simEval_pure]
      rfl) fun ω => ?_
  simp only [PMF.pure_bind, hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
    Option.isSome_map, hg, realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _),
    realOuterEval_pure]
  obtain ⟨hop, heff⟩ := bh_real_openCheckPair false h0 hm hj hInv hod hc1 es ω
  simp only [Bool.false_eq_true, ↓reduceIte] at hop
  rw [hop, heff]
  simp only [bhChalState]

/-- Both-honest `BHStepOk` lemma for `MulNetQ.sendChal2`. -/
theorem bh_step_sendChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨hm, hj⟩ := (by simpa [Bool.and_eq_true] using hg : (mId < cap κ ∧ j < mulCheckReps κ) ∧ _).1
  rcases hch2 : sS.hyb.p0.chal2 mId j with _ | es
  · have hc2 := Option.map_eq_none_iff.mp ((hInv.sess mId).chal2Eq j |>.symm.trans hch2)
    by_cases hod : (sS.hyb.p0.otData mId j).isSome = true
    · obtain ⟨sp, hq0, _, _⟩ :=
        bh_p0_req_of_rBit (hInv.sess mId) ((hInv.sess mId).otDataImp j hod).2
      refine bh_p0_eval_branch (sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1
        (fun _ => qHComAnd 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))) _
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
            hg, hch2, Option.isSome_map, hod]
          rfl)
        (fun _ => (realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _) _).trans <| by
          rw [(hcomAnd_stepInput_snd_query 0 _).1,
            splitHCom_queryCommit_aux hInv.hcom _ 0 (c_le_slotChoiceC ..)]) fun hrealQ => ?_
      by_cases hok : (((sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
          some (.committed (slotChoiceC (cap κ) κ mId j))) &&
          pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true
      · have hrv : (sS.hyb.p1.recvV mId j).isSome = true :=
          (hInv.sess mId).recvVSlotC hm j hj ▸ hInv.hcom.comDelivS 1 _ (queryCommit_eq_committed_imp
            (by simpa [beq_iff_eq] using ((Bool.and_eq_true _ _).mp hok).1))
        refine bhStepOk_chal true h0 (.sendChal2 mId j) (fun es => .challenge (some es))
          hInv hm hj hod (fun _ => hrv) hc2 (uniformList (mulCheckReps κ))
          (fun _ hes => length_of_mem_support_uniformList hes) rfl
          (by
            simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hch2, hod, hq0, hok,
              simEval_sample_bind, eval_uniformBits, sampleOrDeriveA, h1, decide_false,
              Bool.false_and, Bool.false_eq_true, simEval_pure]
            rfl) fun ω => by
            rw [hrealQ ω, realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _),
              splitHCom_pollCommits_aux _ 0 _ (mulOTLen κ) (fun _ _ => c_le_slotRecvV ..)]
            simp only [hok, ↓reduceIte, realOuterEval_sample_bind, eval_uniformBits]
            refine congrArg (PMF.bind _) (funext fun es => ?_)
            obtain ⟨hop, heff⟩ := bh_real_openCheckPair true h0 hm hj hInv hod hc2 es ω
            simp only [↓reduceIte] at hop
            rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _),
              realOuterEval_pure]
            dsimp only
            rw [hop, heff]
            simp only [mkRealState, bhChalState, mkP0, h0, ↓reduceIte]
      · exact bh_outer_noop hInv (.challenge none) rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hch2, hod, hq0,
                Bool.eq_false_iff.mpr hok, Bool.false_eq_true, simEval_pure]) fun ω => by
            rw [hrealQ ω, realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _),
              splitHCom_pollCommits_aux _ 0 _ (mulOTLen κ) (fun _ _ => c_le_slotRecvV ..)]
            simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
              realOuterEval_pure, mkRealState, mkP0, h0]
    · exact bh_outer_pure_noop hInv (.challenge none) rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hch2, hod, Bool.false_eq_true])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0,
          h0, ↓reduceIte, hg, hch2, Option.isSome_map, hod, Bool.false_eq_true]
  · exact bh_outer_pure_noop hInv (.challenge (some es)) rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hch2]) fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, hg, hch2]

/-! ### 5. `verifyChal2` -/

/-- Both-honest `BHStepOk` lemma for `MulNetQ.verifyChal2`. -/
theorem bh_step_verifyChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.verifyChal2 mId j)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨hm, hj⟩ :=
    (by simpa [Bool.and_eq_true] using hg : ((mId < cap κ ∧ j < mulCheckReps κ) ∧ _) ∧ _).1.1
  rcases hc2 : sS.chal2Data mId j with _ | ⟨es, ys, as⟩
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2]) fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, hg,
          (hInv.sess mId).chal2Eq j, hc2, Option.map_none]
        cases sS.hyb.p0.rBit mId <;> cases sS.hyb.p0.otData mId j <;> rfl
  · obtain ⟨hod, hrv, _, _, _⟩ := (hInv.sess mId).chal2Imp j es ys as hc2
    obtain ⟨⟨_, hodE⟩, _, hrbE⟩ := And.intro (Option.isSome_iff_exists.mp hod)
      (Option.isSome_iff_exists.mp ((hInv.sess mId).otDataImp j hod).2)
    refine bh_p0_eval_branch (verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom)
      (fun ω => verifyB2Loop (cap κ) κ mId j ((bhEff sS sF ω).r mId)
        ((bhEff sS sF ω).rList κ mId j) ((bhEff sS sF ω).uList κ mId j) es (mulCheckReps κ)) _
      (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
          hg, hrbE, hodE, (hInv.sess mId).chal2Eq j, hc2, Option.map_some]
        rfl)
      (fun ω => by
        rw [realOuterEval_bind_of_pure (runFrom_eager_verifyB2 h0 _ _ _ _ _ _ _ _ _ _),
          verifyB2Pure_eq_verifyB2SimPure (n := mulCheckReps κ) (ys := ys) (as := as)
            (fun t ht => (by rw [MulEff.rList_getD _ κ mId j (t := mulCheckReps κ + t) (by omega)] :
              _ = _).trans (bh_eff_chal2_bits (sF := sF) hm hj ht hc2 ω).1)
            (fun t ht => (by rw [MulEff.uList_getD _ κ mId j (Nat.succ_lt_succ (by omega)),
              MulEff.uList_getD _ κ mId j (Nat.succ_pos _)] : _ = _).trans
              (bh_eff_chal2_bits hm hj ht hc2 ω).2),
          splitHCom_verifyB2Sim_aux hInv.hcom _ κ mId j es ys as (mulCheckReps κ)]) fun hrealV => ?_
    let ok' (b : Bool) := Function.update sS.hyb.p0.sessOk mId
      (Function.update (sS.hyb.p0.sessOk mId) j (some b))
    rcases hv : verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom with _ | _ | _
    · exact bh_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv, simEval_pure]) fun ω =>
          (hrealV ω).trans (by
            rw [hv, realOuterEval_pure]
            simp only [mkRealState, mkP0, h0, ↓reduceIte])
    · exact bh_outer_det (r := .ack) (sF' := sF)
        (sS' := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with sessOk := ok' true } } }) rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv, simEval_pure, ok'])
        (fun ω => (hrealV ω).trans (by
          rw [hv, realOuterEval_pure]
          simp only [mkRealState, mkP0, h0, ↓reduceIte, ok']
          rfl))
        ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl, fun m =>
          { hInv.sess m with
            sessOkImp := fun j' h => if hp : m = mId ∧ j' = j then hp.1 ▸ hp.2 ▸ hrv
              else (hInv.sess m).sessOkImp j'
                (by simpa only [ok', update_update_apply_of_ne hp] using h) },
          hInv.openSound, hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
    · exact bh_outer_abort (mId := mId) 0 hInv (ok' false) sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok
        (fun m j' h => if hp : m = mId ∧ j' = j then
            absurd (by simpa only [ok', hp.1, hp.2, Function.update_self] using h) (by decide)
          else by simpa only [ok', update_update_apply_of_ne hp] using h)
        (fun _ _ h => h) rfl
        (by
          simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hc2, hv]
          exact (simEval_abortMul (hInv.capF_eq.symm ▸ hm) 0 _).trans (by
            simp only [bhAbortS, ok', Fin.reduceEq, ↓reduceIte]))
        fun ω => (hrealV ω).trans (by
          rw [hv, realOuterEval_pure]
          simp only [mkRealState, mkP0, bhAbortS, ok', h0, Fin.reduceEq, ↓reduceIte])

/-! ### 6. `openD` -/

private def bhOpenDState (c κ mId idA : ℕ) (sS : HComMulSimState) (d : Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      beaverD := Function.update sS.hyb.p0.beaverD mId (some d) } }
    hcom := sS.hcom.setOpened 0 (linD c κ mId idA) d }

private theorem bh_linD_spec {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF mId) (hm : mId < c)
    {sp : MulSpec} {a : Bool} (hidA : sp.idA < c) (hrb : (sS.hyb.p0.rBit mId).isSome = true)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a) (ef : MulEff) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    b.allCommitted (linD c κ mId sp.idA) = true ∧
      xorBits b.bits (linD c κ mId sp.idA) = (ef.r mId ^^ a) := by
  have hR := bh_bits_slotR (hF := sF.hcomAnd) ef h0 ((hs.rBitSlot hm).trans hrb)
  have hA := (splitHCom_bits_user_honest (extCap := c + c * mulSlotStride κ) (hS := sS.hcom)
    (aux := ef.aux c κ) h0 hidA).trans ha
  exact ⟨by simp [allCommitted_eq_true_iff, linD, hR, hA], by simp [xorBits_linD, hR, hA]⟩

private theorem bh_eff_openD_eq {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {a : Bool} (hbd : sS.hyb.p0.beaverD mId = none)
    (hsh : (sF.mulSlots mId).shares = none) (hq0 : sS.hyb.p0.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a) (d : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhOpenDState c κ mId sp.idA sS d) sF ω =
      bhEff sS sF ((bhLensRBit ⟨mId, hm⟩).set ω (a ^^ d)) := by
  set ω' := (bhLensRBit ⟨mId, hm⟩).set ω (a ^^ d)
  have hoth (m' : Fin c) : (ω' m').choice = (ω m').choice ∧ (ω' m').u0 = (ω m').u0 ∧
      (ω' m').r1 = (ω m').r1 ∧ (ω' m').r2 = (ω m').r2 ∧
      (ω' m').u1 = (ω m').u1 ∧ (ω' m').u2 = (ω m').u2 := by
    by_cases h : m' = ⟨mId, hm⟩ <;> simp [ω', h]
  have hr : bhEffR (bhOpenDState c κ mId sp.idA sS d) sF ω = bhEffR sS sF ω' := funext fun m' => by
    dsimp only [bhEffR, bhOpenDState]
    split_ifs with hm' <;> try rfl
    by_cases hme : m' = mId <;> simp [hme, hq0, ha, hbd, ω', Fin.ext_iff]
  exact bhEff_eq_of_base hr (funext fun m' => funext fun j' => by
      by_cases hm' : m' < c <;> by_cases hj' : j' < mulCheckReps κ <;>
        simp only [bhEffC, bhOpenDState, hm', hj', ↓reduceDIte, (hoth _).1])
    (bhEffU0_eq_of_eq_r hsh hr (fun _ hne => Function.update_of_ne hne _ _)
      (fun _ _ => rfl) fun m' => (hoth m').2.1)
    rfl rfl (fun m' => (hoth m').2.2.1.symm) (fun m' => (hoth m').2.2.2.1.symm)
    (fun m' => (hoth m').2.2.2.2.1.symm) (fun m' => (hoth m').2.2.2.2.2.symm)

private theorem bh_openD_inv {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {a : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (hidA : sp.idA < c) (hrb : (sS.hyb.p0.rBit mId).isSome = true)
    (hbd : sS.hyb.p0.beaverD mId = none) (hsh : (sF.mulSlots mId).shares = none)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (d : Bool) :
    BHInv c κ C (bhOpenDState c κ mId sp.idA sS d) sF := by
  have hbits := setOpened_bits sS.hcom 0 (linD c κ mId sp.idA) d
  refine ⟨hInv.corrupt, hInv.hcom.setOpenedS_honest h0 _ _,
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
    (hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _) (fun _ => OptExt.refl _)
      (fun ω => ⟨_, bh_eff_openD_eq hm hbd hsh hq0 ha d ω⟩)).setOpened 0 _ d fun ω =>
      (bh_linD_spec h0 (hInv.sess mId) hm hidA hrb ha
        (bhEff (bhOpenDState c κ mId sp.idA sS d) sF ω)).imp id fun h => h.trans (by
          simp only [bhEff, bhEffR, hm, ↓reduceDIte, bhOpenDState, Function.update_self, hq0, ha]
          cases a <;> cases d <;> rfl),
    hInv.openTag.of_setOpened 0 (linD c κ mId sp.idA) d rfl
      (fun m _ _ _ _ heq => slotR_inj (by simpa [linD] using congrArg List.head? heq) ▸
        by simp [bhOpenDState])
      (OptExt.update_of_none hbd d) (fun _ _ _ _ h1 _ => absurd h1 (by decide)) (fun _ _ h => h)
      (fun m idU e _ _ _ heq => (linD_ne_linCheckU c κ mId sp.idA m idU e heq.symm).elim)
      (fun _ h => h) (fun _ _ _ _ _ h1 _ => absurd h1 (by decide)) fun _ h => h⟩
  rcases eq_or_ne m mId with rfl | hme
  · exact { (hInv.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened 0 (linD c κ m sp.idA) d })
        rfl rfl rfl rfl hbits (fun _ => OptExt.refl _) with
      beaverDImp := fun _ _ => ⟨hrb, hrvAll, sp, hq0, hq1, by simp [ha]⟩
      sharesImp := fun _ _ hv => by simp [hsh] at hv }
  · exact (hInv.sess m).frame
      { bd := Function.update_of_ne hme _ _
        slot0 := fun _ => by simp [bhOpenDState, hbits 0]
        slot1 := fun _ => by simp [bhOpenDState, hbits 1] }

/-- Both-honest `BHStepOk` lemma for `MulNetQ.openD`. -/
theorem bh_step_openD {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.openD mId)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨⟨⟨hm, hbd⟩, _⟩, hall⟩ :
      ((mId < cap κ ∧ sS.hyb.p0.beaverD mId = none) ∧ sS.hyb.p0.aborted mId = false) ∧
      allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ) = true := by
    simpa [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] using hg
  have hrvAll j hj : (sS.hyb.p1.recvV mId j).isSome = true :=
    (hInv.sess mId).sessOkImp j (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hall j hj))
  obtain ⟨_, hod0, sp, hq0, hq1⟩ := (hInv.sess mId).recvVImp 0 (hrvAll 0 (Nat.succ_pos κ))
  have hrbS := ((hInv.sess mId).otDataImp 0 hod0).2
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hrbS
  have hqF := (hInv.sess mId).p0ReqSub sp hq0
  have hidA := (mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF).2).1
  have hsh := (hInv.sess mId).shares_eq_none_of_beaverD_none hbd
  rcases ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA with _ | a
  · exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, simEval_queryCommit,
            backdoor_queryCommit_beq_isSome, ha, Option.isSome_none, Bool.false_eq_true,
            simEval_pure]) fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState,
        mkP0, h0, ↓reduceIte, hg, hqF, hrb, Option.map_some, ha, realOuterEval_pure]
  · let L := bhLensRBit (c := cap κ) (κ := κ) ⟨mId, hm⟩
    refine bhStepOk_unifBool (r := .ack) L (fun _ => a) (fun _ _ => rfl)
      (bhOpenDState (cap κ) κ mId sp.idA sS)
      ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
        simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, ha, Option.isSome_some, simEval_sample_bind,
          simEval_pure, bhOpenDState]
        rfl) (fun ω => ?_)
      (fun d ω z => by rw [bh_eff_openD_eq hm hbd hsh hq0 ha d (L.set ω z),
        bh_eff_openD_eq hm hbd hsh hq0 ha d ω, L.set_set])
      (bh_openD_inv h0 hInv hm hq0 hq1 hidA hrbS hbd hsh ha hrvAll)
    rw [closeEval_real_outer]
    simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0,
      ↓reduceIte, hg, hqF, hrb, Option.map_some, ha,
      realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
    have hD := bh_linD_spec h0 (hInv.sess mId) hm hidA hrbS ha (bhEff sS sF ω)
    have hRval : (bhEff sS sF ω).r mId = L.get ω := by
      simp [bhEff, bhEffR, hm, hbd, L, bhLensRBit, StateLens.comp, StateLens.funUpdate]
    rw [stepInput_openLin_eq_setOpened (val := L.get ω ^^ a) hD.1 (hD.2.trans (by rw [hRval])),
      splitHCom_setOpened_aux _ _ _ (linD_not_user ..), hRval, Bool.xor_comm a (L.get ω),
      bh_eff_openD_eq hm hbd hsh hq0 ha (L.get ω ^^ a) ω,
      show (a ^^ (L.get ω ^^ a)) = L.get ω by cases a <;> cases L.get ω <;> rfl, L.set_get ω]
    rfl

/-! ### 7. `commitU` -/

private theorem bh_linCheckU_spec {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF mId)
    (hm : mId < c) {sp : MulSpec} (hidU : sp.idU < c) {d e uI vI : Bool}
    (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom (sF.hcomAnd.setBit 0 sp.idU uI)
      ((bhEff sS sF ω).aux c κ)).hcom.bank 0
    b.allCommitted (linCheckU c κ mId sp.idU e) = true ∧
      xorBits b.bits (linCheckU c κ mId sp.idU e) = (d && e) := by
  intro b
  have hR : b.bits (slotR c κ mId) = some ((bhEff sS sF ω).r mId) :=
    bh_bits_slotR (hF := sF.hcomAnd.setBit 0 sp.idU uI) _ h0
      ((hs.rBitSlot hm).trans (hs.beaverDImp d hd).1)
  have hU0 (j : ℕ) (hj : j < mulCheckReps κ) :
      b.bits (slotMaskU c κ mId j 0) = some ((bhEff sS sF ω).mU mId j 0) :=
    (splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ mId j 0)
      ((hs.otDataSlotU hm j hj 0 (Nat.succ_pos _)).trans
        (hs.recvVImp j ((hs.beaverDImp d hd).2.1 j hj)).2.1)).trans
      (congrArg some (decodeAuxBit0_slotMaskU c κ mId hj (Nat.succ_pos _) _ _ _))
  have hIdU : b.bits sp.idU = some uI := by
    simp [b, splitHCom_bits_user_honest h0 hidU, HComAndState.setBit]
  refine ⟨(allCommitted_eq_true_iff ..).mpr fun x hx => by
      cases e <;> simp only [linCheckU, List.mem_append, List.mem_map, List.mem_range,
        List.mem_singleton, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false] at hx
      · rcases hx with ⟨j, hj, rfl⟩ | rfl
        · simp [hU0 j hj]
        · simp [hIdU]
      · rcases hx with (⟨j, hj, rfl⟩ | rfl) | rfl
        · simp [hU0 j hj]
        · simp [hR]
        · simp [hIdU], ?_⟩
  rw [xorBits_linCheckU, hR, hIdU, xorRange_congr (g := bhEffU0 sS sF ω mId)
      (fun j hj => by simp [hU0 j hj, bhEff, bhEff_mU_zero]),
    Option.getD_some, Option.getD_some, bh_xor_u0_of_shares hm hsh hd he ω]
  dsimp only [bhEff]
  cases uI <;> cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl

/-- Both-honest `BHStepOk` lemma for `MulNetQ.commitU`. -/
theorem bh_step_commitU {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (mId : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitU mId)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have hm : mId < cap κ := (by simpa [Bool.and_eq_true] using hg : (mId < cap κ ∧ _) ∧ _).1.1
  rcases hbd : sS.hyb.p0.beaverD mId with _ | d
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hbd]
          cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.rBit mId <;> rfl) fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
          Option.isNone_map, hg, hbd]
        cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.rBit mId <;> rfl
  · obtain ⟨hrbS, hrvAll, sp, hq0, hq1, haS⟩ := (hInv.sess mId).beaverDImp d hbd
    obtain ⟨⟨rb, hrb⟩, a, ha⟩ :=
      And.intro (Option.isSome_iff_exists.mp hrbS) (Option.isSome_iff_exists.mp haS)
    have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
    have ⟨_, hidB, hidU, _⟩ := mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF0).2
    rcases hu : (sF.hcomAnd.hcom.bank 0).bits sp.idU with _ | _
    · refine bh_p0_queryOpen (q := .commitU mId) h0 hm hInv
        (linE_not_user (cap κ) κ mId sp.idB) rfl _
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
            Option.isNone_map, hg, hqF0, hrb, Option.map_some, hbd, hu, Option.isNone_none]
          rfl)
        (fun ho => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd,
          simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hu, Option.isSome_none,
          Bool.not_false, ho, simEval_pure])
        (fun ho => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd,
          simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hu, Option.isSome_none,
          Bool.not_false, ho, bhAbortS, Fin.reduceEq]) fun e hoe hrealO => ?_
      have hbe := hInv.openTag.openE mId sp.idB e hm hidB (queryOpen_eq_openedLin_imp hoe)
      obtain ⟨_, _, _, hq1', hbS⟩ := (hInv.sess mId).beaverEImp e hbe
      cases Option.some.inj (hq1'.symm.trans hq1)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbS
      refine bhStepOk_commitOut 0 h0 h1 hInv hq0 ha hb hbd hbe (by simpa using hu) rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd, simEval_queryCommit,
              bne, backdoor_queryCommit_beq_isSome, hu, Option.isSome_none, Bool.not_false, hoe,
              h1, bhCommitOutS, Fin.reduceEq])
        (fun ω => (hrealO ω).trans <| by
          have hpx : p0XorU (mkP0 κ sS.hyb.p0 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
              xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) := xorRange_congr fun j hj => by
            obtain ⟨_, hodE⟩ :=
              Option.isSome_iff_exists.mp ((hInv.sess mId).recvVImp j (hrvAll j hj)).2.1
            simp only [mkP0, hodE, Option.map_some, Option.getD_some,
              MulEff.uList_getD _ κ mId j (Nat.succ_pos _), bhEff, bhEff_mU_zero]
          rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _),
            realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
          simp only [mkP0] at hpx
          simp only [hpx, bhCommitOutReal, mkP0, h1, ↓reduceIte]
          rfl)
        fun _ _ _ hInv1 _ hsh1 _ ω => bh_linCheckU_spec h0 (hInv1.sess mId) hm hidU hsh1 hbd hbe ω
    · exact bh_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hrb, hbd, simEval_queryCommit,
              bne, backdoor_queryCommit_beq_isSome, hu, Option.isSome_some, Bool.not_true,
              Bool.false_eq_true, simEval_pure]) fun _ => by simp only [hComMulNetHandle,
          hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte, Option.isNone_map, hg, hqF0, hrb,
          Option.map_some, hbd, hu, Option.isNone_some, Bool.false_eq_true, realOuterEval_pure]

/-! ### 8. `finish0` and 9. `abortParty _ 0` -/

/-- Both-honest `BHStepOk` lemma for `MulNetQ.finish0`. -/
theorem bh_step_finish0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.finish0 mId)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have ⟨⟨hm, hosN⟩, hab⟩ : (mId < cap κ ∧ (sS.hyb.p0.outShare mId).isNone = true) ∧
      sS.hyb.p0.aborted mId = false := by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
  rcases hbu : sS.hyb.p0.beaverU mId with _ | uSim
  · exact bh_outer_pure_noop hInv .ack rfl
      (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hbu]
          cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.beaverD mId <;> rfl) fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
          Option.isNone_map, hg, hbu, Option.map_none]
        cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.beaverD mId <;> rfl
  · obtain ⟨sp, uI, vI, hq0, hsh, hbitU, hocU⟩ := (hInv.sess mId).beaverUImp (by simp [hbu])
    obtain ⟨_, _, _, d, _, hq0', hq1, _, _, hbd, _, _⟩ := (hInv.sess mId).sharesImp uI vI hsh
    cases Option.some.inj (hq0'.symm.trans hq0)
    have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
    have hidV := (mulSpec_bounds ((hInv.sess mId).reqInB 0 sp hqF0).2).2.2.2
    refine bh_p0_queryOpen (q := .finish0 mId) h0 hm hInv
      (linCheckV_not_user (cap κ) κ mId sp.idV d) rfl _
      (fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0, ↓reduceIte,
          Option.isNone_map, hg, hqF0, hbd, hbu, Option.map_some]
        rfl)
      (fun ho => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, ho,
        simEval_pure])
      (fun ho => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, ho, bhAbortS,
        Fin.reduceEq]) fun b hov hrealO => ?_
    cases b
    · obtain ⟨_, _, _, hq1', hsh2, hbitV, hocV⟩ := (hInv.sess mId).beaverVImp
        (hInv.openTag.openCheckV mId sp.idV d false hm hidV (queryOpen_eq_openedLin_imp hov))
      cases Option.some.inj (hq1'.symm.trans hq1)
      rcases Prod.mk.inj (Option.some.inj (hsh2.symm.trans hsh)) with ⟨rfl, rfl⟩
      refine bhStepOk_finish 0 mId hInv hsh uSim rfl
        (by
          simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, hov,
            simEval_qIdealBack_bind, stepBackdoor_deliverMul_eq (hInv.capF_eq.symm ▸ hm)
              (((hInv.sess mId).ab0 hm hosN).symm.trans hab) hqF0 hsh (Or.inr hocU)
              (Or.inr hocV) hbitU hbitV, ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
          rfl) fun ω => ?_
      rw [hrealO ω, realOuterEval_pure]
      obtain ⟨hp0, hp1⟩ := HComMulHybridState.mk.inj
        (bh_mkP_deliverF (κ := κ) (sS := sS) 0 hsh uSim (bhEff sS sF ω))
      simp only [↓reduceIte, mkP0] at hp0 hp1
      simp only [hsh, Option.map_some, Option.getD_some, mkRealState, mkP0, bhDeliverS,
        Fin.reduceEq, h0, ↓reduceIte, (deliverF_fields sF mId 0).2.1, hp0, hp1]
    · exact bh_p0_abort hm hInv rfl
        (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hq0, hbd, hbu, hov, bhAbortS,
          Fin.reduceEq]) fun ω => (hrealO ω).trans
          (by simp only [realOuterEval_pure, mkRealState, mkP0, bhAbortS, h0, Fin.reduceEq,
            ↓reduceIte])

/-- Both-honest `BHStepOk` lemma for `MulNetQ.abortParty _ 0`. -/
theorem bh_step_abort0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.abortParty mId 0)))) sS sF :=
  bh_p0_guard hInv rfl (fun _ => rfl) fun h0 hg => by
  dsimp only [p0Guard] at hg
  have hm : mId < cap κ := (by simpa [Bool.and_eq_true] using hg : mId < cap κ ∧ _).1
  refine bh_p0_abort hm hInv rfl
    (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, bhAbortS, Fin.reduceEq])
    fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, bhAbortS, h0,
      Fin.reduceEq, ↓reduceIte, Option.isNone_map, hg, realOuterEval_pure]

end Cslib.Crypto.Protocols.UC
