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
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.List.GetD

/-!
# Both-Honest Party-`1` Outer Network Steps for `hComMulProtocol`

Proves intermediate single-step `BHStepOk` intertwining and `BHInv`-preservation lemmas for every
party-`1` outer network action (`startOT1` through `abortParty _ 1`) in `hComMulProtocol` over the
library's call-bounded, static-corruption, pull-only UC execution model (not a full `Realizes` or
running-time result). Five steps (`commitOT1`, `check0Com`, `verifyChal1`, `respondChal2`,
`commitV`) assume `0 ∉ C`; `1 ∉ C` is unnecessary on all ten steps because when `1 ∈ C` both
`hComMulNetP1` and `hComMulSimNetP1` return the identical pure no-op. `HComMulBothHonest`
assembles these steps with `HComMulBothHonestP0` into `eval_exec_hComMul_bothHonest`.

## Main results

* `bh_step_startOT1`, `bh_step_commitOT1`, `bh_step_check0Com`, `bh_step_sendChal1`,
  `bh_step_verifyChal1`, `bh_step_respondChal2`, `bh_step_openE`, `bh_step_commitV`,
  `bh_step_finish1`, `bh_step_abort1`: both-honest `BHStepOk` step lemmas for all ten party-`1`
  outer network actions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open Cslib.ForMathlib.Function (update_update_apply_of_ne)

/-! ### Party-`1` coin lens and shared helpers -/

private def bhLensChoice {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) Bool :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.choice, set := fun s f => { s with choice := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private theorem bhLensChoice_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensChoice m j).set ω b) m').rBit = (ω m').rBit ∧
    (((bhLensChoice m j).set ω b) m').u0 = (ω m').u0 ∧
    (((bhLensChoice m j).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensChoice m j).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensChoice m j).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensChoice m j).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensChoice, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensChoice_set_choice {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensChoice m j).set ω b) m').choice =
      if m' = m then Function.update (ω m).choice j b else (ω m').choice := by
  dsimp only [bhLensChoice, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bh_bits_slotChoiceC {c κ m j : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} {hF : HComAndState} (e : MulEff) (h1 : (1 : Fin 2) ∉ C)
    (hs : BHSessInv c κ sS sF m) (hrv : (sS.hyb.p1.recvV m j).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom hF (e.aux c κ)).hcom.bank 1).bits
      (slotChoiceC c κ m j) = some (e.c m j) := by
  obtain ⟨hch, _, sp, _, hq1⟩ := hs.recvVImp j hrv
  exact (splitHCom_bits_aux_some h1 (c_le_slotChoiceC c κ m j)
    ((hs.recvVSlotC (hs.reqInB 1 sp (hs.p1ReqSub sp hq1)).1 j (hs.choiceImp j hch).1).trans
      hrv)).trans (congrArg some (decodeAuxBit1_slotChoiceC c κ m (hs.choiceImp j hch).1 e.c e.rV))

private theorem bh_bits_slotRecvV {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} {hF : HComAndState} (e : MulEff) (h1 : (1 : Fin 2) ∉ C)
    (hs : BHSessInv c κ sS sF m) (ht : t < mulOTLen κ)
    (hrv : (sS.hyb.p1.recvV m j).isSome = true) :
    ((splitHCom c (c + c * mulSlotStride κ) C sS.hcom hF (e.aux c κ)).hcom.bank 1).bits
      (slotRecvV c κ m j t) = some (e.rV m j t) := by
  obtain ⟨hch, _, sp, _, hq1⟩ := hs.recvVImp j hrv
  exact (splitHCom_bits_aux_some h1 (c_le_slotRecvV c κ m j t)
    ((hs.recvVSlotV (hs.reqInB 1 sp (hs.p1ReqSub sp hq1)).1 j (hs.choiceImp j hch).1 t ht).trans
      hrv)).trans
    (congrArg some (decodeAuxBit1_slotRecvV c κ m (hs.choiceImp j hch).1 ht e.c e.rV))

private def p1Guard (c κ : ℕ) (q : MulNetQ) (p1 : MulP1State) : Bool :=
  let K := mulCheckReps κ
  match q with
  | .startOT1 mId j => mId < c && j < K && (p1.choice mId j).isNone && !p1.aborted mId
  | .commitOT1 mId j => mId < c && j < K && (p1.recvV mId j).isNone && !p1.aborted mId
  | .check0Com mId j =>
    mId < c && j < K && (p1.recvV mId j).isSome && !p1.ready0 mId j && !p1.aborted mId
  | .sendChal1 mId j => mId < c && j < K && !p1.aborted mId
  | .verifyChal1 mId j => mId < c && j < K && (p1.check1Ok mId j).isNone && !p1.aborted mId
  | .respondChal2 mId j es =>
    mId < c && j < K && p1.check1Ok mId j == some true && (p1.check2Ok mId j).isNone &&
      es.length = K && !p1.aborted mId
  | .openE mId =>
    mId < c && (p1.beaverE mId).isNone && !p1.aborted mId &&
      allNat (fun j => p1.check2Ok mId j == some true) K
  | .commitV mId => mId < c && (p1.beaverV mId).isNone && !p1.aborted mId
  | .finish1 mId => mId < c && (p1.outShare mId).isNone && !p1.aborted mId
  | .abortParty mId _ => mId < c && (p1.outShare mId).isNone
  | _ => false

private def p1Ready (q : MulNetQ) (p1 : MulP1State) : Bool :=
  match q with
  | .commitOT1 mId j => (p1.choice mId j).isSome
  | .verifyChal1 mId j =>
    (p1.choice mId j).isSome && (p1.recvV mId j).isSome && (p1.chal1 mId j).isSome
  | .respondChal2 mId j _ => (p1.choice mId j).isSome && (p1.recvV mId j).isSome
  | .commitV mId => (p1.beaverE mId).isSome
  | .finish1 mId => (p1.beaverV mId).isSome
  | _ => true

private theorem bh_p1_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (hqS : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP1 (cap κ) κ C q sS)
    (hqR : ∀ hyb, hComMulNetHandle (cap κ) κ C q hyb = hComMulNetP1 (cap κ) κ C q hyb)
    (hon : (1 : Fin 2) ∉ C → p1Guard (cap κ) κ q sS.hyb.p1 = true →
      BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  let r : MulNetR := match q with | .sendChal1 _ _ => .challenge none | _ => .ack
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact bh_outer_pure_noop hInv r hqS
      (by cases q <;> simp only [hComMulSimNetP1, h1, ↓reduceIte, r])
      fun _ => (hqR _).trans (by cases q <;> simp only [hComMulNetP1, h1, ↓reduceIte, r])
  · cases hg : p1Guard (cap κ) κ q sS.hyb.p1
    · exact bh_outer_pure_noop hInv r hqS
        (by cases q <;> (
              dsimp only [p1Guard] at hg
              simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true, r]))
        fun _ => (hqR _).trans (by
          cases q <;> (
            dsimp only [p1Guard] at hg
            simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, Option.isNone_map,
              Option.isSome_map, hg, Bool.false_eq_true, r]))
    · exact hon h1 hg

private theorem bh_p1_ready {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (hqS : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP1 (cap κ) κ C q sS)
    (hqR : ∀ hyb, hComMulNetHandle (cap κ) κ C q hyb = hComMulNetP1 (cap κ) κ C q hyb)
    (hon : (1 : Fin 2) ∉ C → p1Guard (cap κ) κ q sS.hyb.p1 = true →
      p1Ready q sS.hyb.p1 = true → BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_p1_guard hInv hqS hqR fun h1 hg => by
  cases hr : p1Ready q sS.hyb.p1
  · dsimp only [p1Ready] at hr
    have hnoop (hS : hComMulSimNetP1 (cap κ) κ C q sS = pure (.ack, sS))
        (hR : ∀ ω, hComMulNetP1 (cap κ) κ C q
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1 =
          pure (.ack, (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)) :=
      bh_outer_pure_noop hInv .ack hqS hS fun ω => (hqR _).trans (hR ω)
    cases q with
    | commitOT1 m j =>
      have h := Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp hr)
      exact hnoop (by cases hq : sS.hyb.p1.req m <;>
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hq, h, ite_self])
        fun _ => by cases hq : (sF.mulSlots m).req 1 <;>
          simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hq, h, Option.map_none,
            ite_self]
    | verifyChal1 m j =>
      rcases hch : sS.hyb.p1.choice m j with _ | _
      · exact hnoop (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hch, ite_self])
          fun _ => by simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hch,
            Option.map_none, ite_self]
      · rcases hrv : sS.hyb.p1.recvV m j with _ | _
        · exact hnoop (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hch, hrv, ite_self])
            fun _ => by simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hch, hrv,
              Option.map_some, Option.map_none, ite_self]
        · have hes : sS.hyb.p1.chal1 m j = none := by simpa [hch, hrv] using hr
          exact hnoop (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hch, hrv, hes, ite_self])
            fun _ => by simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hch, hrv, hes,
              Option.map_some, ite_self]
    | respondChal2 m j _ =>
      rcases hch : sS.hyb.p1.choice m j with _ | _
      · exact hnoop (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hch, ite_self])
          fun _ => by simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hch,
            Option.map_none, ite_self]
      · have hrv : sS.hyb.p1.recvV m j = none := by simpa [hch] using hr
        exact hnoop (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hch, hrv, ite_self])
          fun _ => by simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hch, hrv,
            Option.map_some, Option.map_none, ite_self]
    | commitV m =>
      have h := Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp hr)
      exact hnoop (by cases hq : sS.hyb.p1.req m <;>
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hq, h, ite_self])
        fun _ => by cases hq : (sF.mulSlots m).req 1 <;>
          simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hq, h, ite_self]
    | finish1 m =>
      have h := Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp hr)
      exact hnoop (by cases hq : sS.hyb.p1.req m <;> cases he : sS.hyb.p1.beaverE m <;>
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hq, he, h, ite_self])
        fun _ => by cases hq : (sF.mulSlots m).req 1 <;> cases he : sS.hyb.p1.beaverE m <;>
          simp only [hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hq, he, h, Option.map_none,
            ite_self]
    | _ => exact Bool.noConfusion hr
  · exact hon h1 hg hr

private theorem bh_p1_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ} {mId : ℕ}
    (hm : mId < cap κ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (c1' c2' : ℕ → ℕ → Option Bool)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true)
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP1 (cap κ) κ C q sS)
    (hsim : simEval cap κ C simOutTag (hComMulSimNetP1 (cap κ) κ C q sS) sF =
      simEval cap κ C simOutTag (do
        let _ ← qIdealBack (.abortMul mId 1)
        pure (.ack, { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          check1Ok := c1', check2Ok := c2',
          aborted := Function.update sS.hyb.p1.aborted mId true } } })) sF)
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 = PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            check1Ok := c1', check2Ok := c2',
            aborted := Function.update sS.hyb.p1.aborted mId true } } } sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_abort 1 hInv sS.hyb.p0.sessOk c1' c2' (fun _ _ h => h) hc2 hq
    (by simpa only [bhAbortS, Fin.reduceEq, ↓reduceIte] using
      hsim.trans (simEval_abortMul (hInv.capF_eq.symm ▸ hm) 1 _))
    (fun ω => by simpa only [bhAbortS, Fin.reduceEq, ↓reduceIte] using hreal ω)

private theorem queryOpen_pair_cases (h : HComAndState) (i : Fin 2) (ids₁ ids₂ : List ℕ) :
    let o₁ := (h.stepInput i (.queryOpen ids₁)).1
    let o₂ := (h.stepInput i (.queryOpen ids₂)).1
    (∃ v₁ v₂, o₁ = some (.openedLin ids₁ v₁) ∧ o₂ = some (.openedLin ids₂ v₂)) ∨
    ((o₁ = some .aborted ∧ o₂ = none) ∨ (o₁ = some .aborted ∧ o₂ = some .aborted) ∨
      (∃ v₂, o₁ = some .aborted ∧ o₂ = some (.openedLin ids₂ v₂)) ∨
      (o₁ = none ∧ o₂ = some .aborted) ∨
      (∃ v₁, o₁ = some (.openedLin ids₁ v₁) ∧ o₂ = some .aborted)) ∨
    ((o₁ = none ∧ o₂ = none) ∨ (∃ v₂, o₁ = none ∧ o₂ = some (.openedLin ids₂ v₂)) ∨
      (∃ v₁, o₁ = some (.openedLin ids₁ v₁) ∧ o₂ = none)) := by
  rcases queryOpen_cases h i ids₁ with h₁ | h₁ | ⟨v₁, h₁⟩ <;>
    rcases queryOpen_cases h i ids₂ with h₂ | h₂ | ⟨v₂, h₂⟩ <;> grind

private theorem BHSessInv.shares_eq_none_of_beaverE_none {c κ m : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : BHSessInv c κ sS sF m) (he : sS.hyb.p1.beaverE m = none) :
    (sF.mulSlots m).shares = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hsh => by
    have ⟨_, _, _, _, _, _, _, _, _, _, he', _⟩ := hs.sharesImp u v hsh
    simp [he] at he'

private theorem bh_p1XorCV_eq {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF mId)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true)
    (ω : BHCoinSpace c κ) :
    p1XorC (mkP1 κ sS.hyb.p1 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
      xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) ∧
    p1XorV (mkP1 κ sS.hyb.p1 sF (bhEff sS sF ω)) mId (mulCheckReps κ) =
      xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) := by
  refine ⟨xorRange_congr fun j hj => ?_, xorRange_congr fun j hj => ?_⟩
  · obtain ⟨_, hch⟩ := Option.isSome_iff_exists.mp (hs.recvVImp j (hrvAll j hj)).1
    simp only [mkP1, hch, Option.map_some, Option.getD_some, bhEff]
  · obtain ⟨_, hvs⟩ := Option.isSome_iff_exists.mp (hrvAll j hj)
    simp only [mkP1, hvs, Option.map_some, Option.getD_some]
    exact MulEff.vList_getD (bhEff sS sF ω) κ mId j (Nat.succ_pos _)

private theorem bhEff_vList_eq {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) {m j : ℕ} :
    (if bhEffC sS sF ω m j then (bhEff sS sF ω).m1List κ m j
      else (bhEff sS sF ω).uList κ m j) = (bhEff sS sF ω).vList κ m j := by
  refine List.ext_getElem (by
    cases bhEffC sS sF ω m j
    · exact (MulEff.uList_length ..).trans (MulEff.vList_length ..).symm
    · exact (MulEff.m1List_length ..).trans (MulEff.vList_length ..).symm) fun t _ _ => ?_
  by_cases hch : bhEffC sS sF ω m j <;> cases t <;>
    simp [MulEff.m1List, MulEff.uList, MulEff.rList, MulEff.vList, List.getElem_zipWith,
      List.getElem_ofFn, bhEff, bhEffRecvV, hch, bhEff_mU_zero sS sF ω]

private theorem BHOpenSound.of_setOpenedB2Loop {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {hF : HComAndState} {eff : BHCoinSpace c κ → MulEff} {es ys as : List Bool} :
    ∀ (n : ℕ) {hS : HComAndState}, BHOpenSound c κ C hS hF eff →
      (∀ t < n, ∀ ω,
        let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank 1
        b.allCommitted (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = true ∧
          xorBits b.bits (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) =
            as.getD t false) →
      BHOpenSound c κ C (setOpenedB2Loop c κ mId j es ys as n hS) hF eff
  | 0, _, h, _ => h
  | k + 1, hS, h, hnew =>
    let hb1 := (setOpenedB2Loop_bits_other c κ mId j es ys as k hS).1 1
    (BHOpenSound.of_setOpenedB2Loop k h fun t ht => hnew t (Nat.lt_succ_of_lt ht)).setOpened
      1 _ _ fun ω => openSound_of_optExt
        (fun _ _ hw => by by_cases h1 : (1 : Fin 2) ∈ C <;> simpa [splitHCom, h1, splitBank, hb1]
          using hw) (hnew k (Nat.lt_succ_self k) ω).1 (hnew k (Nat.lt_succ_self k) ω).2

/-! ### 1. `startOT1` -/

private theorem bh_startOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) (hj : j < mulCheckReps κ) {sp : MulSpec}
    (hreqF : (sF.mulSlots mId).req 1 = some sp) (hbe : sS.hyb.p1.beaverE mId = none) :
    let ch' := Function.update sS.hyb.p1.choice mId
      (Function.update (sS.hyb.p1.choice mId) j (some false))
    let sS' : HComMulSimState := { sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        req := Function.update sS.hyb.p1.req mId (some sp), choice := ch' } },
      ot := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ sS.ot).2 }
    (∀ ω : BHCoinSpace c κ, bhEff sS' sF ω = bhEff sS sF ω) ∧ BHInv c κ C sS' sF := by
  intro ch' sS'
  have hm := ((hInv.sess mId).reqInB 1 sp hreqF).1
  have heff (ω : BHCoinSpace c κ) : bhEff sS' sF ω = bhEff sS sF ω :=
    bhEff_eq_of_base rfl (funext fun m' => funext fun _ => by
      by_cases hme : m' = mId <;> simp [bhEffC, sS', hme, hbe]) rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hqExt : OptExt sS.hyb.p1.req sS'.hyb.p1.req := OptExt.update_of_eq fun sp' hsp =>
    Option.some.inj (((hInv.sess mId).p1ReqSub sp' hsp).symm.trans hreqF)
  refine ⟨heff, hInv.corrupt, hInv.hcom,
    hInv.ot.choose_honest hm hj false rfl rfl rfl hqExt (by simp [sS'])
      (by simp [sS', ch']) (fun m' j' h => isSome_update2 _ mId j m' j' false h), fun m => ?_,
    hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _) (fun _ => OptExt.refl _)
      (fun ω => ⟨ω, heff ω⟩), hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  rcases eq_or_ne m mId with rfl | hme
  · exact { hs with
      p1ReqSub := fun s' h => (Option.some.inj (by simpa [sS'] using h) : sp = s') ▸ hreqF
      choiceImp := fun j' h => ⟨if hje : j' = j then hje ▸ hj else
        (hs.choiceImp j' (by simpa [sS', ch', hje] using h)).1, by simp [sS']⟩
      recvVImp := fun j' h => let ⟨hc, ho, s', hq0, hq1⟩ := hs.recvVImp j' h
        ⟨isSome_update2 _ m j m j' false hc, ho, s', hq0, hqExt m s' hq1⟩
      beaverDImp := fun d hd => let ⟨hrb, hrv, s', hq0, hq1, ha⟩ := hs.beaverDImp d hd
        ⟨hrb, hrv, s', hq0, hqExt m s' hq1, ha⟩
      beaverEImp := fun _ he => by simp [sS', hbe] at he
      sharesImp := fun _ _ hv => by simp [hs.shares_eq_none_of_beaverE_none hbe] at hv
      beaverVImp := fun hv => let ⟨s', u, v, hq1, hsh, hb⟩ := hs.beaverVImp hv
        ⟨s', u, v, hqExt m s' hq1, hsh, hb⟩ }
  · exact hs.frame
      { req1 := Function.update_of_ne hme _ _, choice := Function.update_of_ne hme _ _
        slot0 := fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        slot1 := fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ }

/-- Both-honest outer `startOT1` step lemma (`1 ∈ C` collapses cleanly without assuming `1 ∉ C`). -/
theorem bh_step_startOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.startOT1 mId j)))) sS sF :=
  bh_p1_guard hInv rfl (fun _ => rfl) fun h1 hg => by
  dsimp only [p1Guard] at hg
  have ⟨⟨hm, hj⟩, hch⟩ := (by simpa [Bool.and_eq_true, Option.isNone_iff_eq_none] using hg :
    ((mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.choice mId j = none) ∧ _).1
  have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
  cases hreq : (sF.mulSlots mId).req 1 with
  | none =>
    exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, simEval_qIdealBack_bind,
        HComMulState.stepBackdoor, hmF, ProbComp.eval_pure, PMF.pure_bind, hreq, simEval_pure])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        Option.isNone_map, hg, hreq, realOuterEval_pure]
  | some sp =>
    have hbe := Option.eq_none_iff_forall_ne_some.mpr fun e hx => by
      simpa [hch] using ((hInv.sess mId).recvVImp j (((hInv.sess mId).beaverEImp e hx).1 j hj)).1
    have ⟨heff, hInv'⟩ := bh_startOT1_inv hInv hj hreq hbe
    refine bh_outer_resample_bool (bhLensChoice ⟨mId, hm⟩ ⟨j, hj⟩)
      ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
        simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, simEval_qIdealBack_bind,
          HComMulState.stepBackdoor, hmF, ProbComp.eval_pure, PMF.pure_bind, hreq, simEval_pure]
        rfl) heff hInv' fun ω => ?_
    simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
      Option.isNone_map, hg, hreq, realOuterEval_sample_bind]
    refine congrArg (PMF.bind unifBool.eval) (funext fun ch => ?_)
    set ω' := (bhLensChoice ⟨mId, hm⟩ ⟨j, hj⟩).set ω ch
    have hoth := bhLensChoice_set_other ⟨mId, hm⟩ ⟨j, hj⟩ ω ch
    have hcong := bh_mkReal_congr_coins hInv (ω₂ := ω')
      (fun m hm' _ => (hoth ⟨m, hm'⟩).1.symm)
      (fun m hm' j' hj' hs => by
        by_cases hme : (⟨m, hm'⟩ : Fin _) = ⟨mId, hm⟩
        · cases hme
          simp [ω', bhLensChoice_set_choice,
            show (⟨j', hj'⟩ : Fin _) ≠ ⟨j, hj⟩ from fun h => by simp [Fin.mk.inj h, hch] at hs]
        · simp [ω', bhLensChoice_set_choice, hme])
      (fun m hm' j' hj' _ => (congrFun (hoth ⟨m, hm'⟩).2.1 ⟨j', hj'⟩).symm)
      (fun m hm' j' hj' _ => ⟨(congrFun (hoth ⟨m, hm'⟩).2.2.1 ⟨j', hj'⟩).symm,
        (congrFun (hoth ⟨m, hm'⟩).2.2.2.1 ⟨j', hj'⟩).symm⟩)
      (fun m hm' j' hj' _ => ⟨(congrFun (hoth ⟨m, hm'⟩).2.2.2.2.1 ⟨j', hj'⟩).symm,
        (congrFun (hoth ⟨m, hm'⟩).2.2.2.2.2 ⟨j', hj'⟩).symm⟩)
    simp only [mkRealState, mkP1, h1, ↓reduceIte, Prod.mk.injEq, HComMulHybridState.mk.injEq,
      MulP1State.mk.injEq] at hcong
    obtain ⟨⟨hp0, _, _, hchEq, hrvEq, _⟩, hhc, hot⟩ := hcong
    have hCval : (bhEff sS sF ω').c mId j = ch := by
      simp [bhEff, bhEffC, hm, hj, hbe, ω', bhLensChoice_set_choice]
    simp only [realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure, hhc,
      hot, ← hCval, splitOT_choose_honest h1 sS.ot (bhEff sS sF ω') sp mId j false, ← hp0, hchEq,
      congrFun hchEq mId, hrvEq]
    congr 5
    exact update2_option_map sS.hyb.p1.choice (bhEff sS sF ω').c mId j false

/-! ### 2. `commitOT1` -/

private theorem bh_commitOT1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF) {sp : MulSpec}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (hod : (sS.hyb.p0.otData mId j).isSome = true) (hch : (sS.hyb.p1.choice mId j).isSome = true) :
    let zs := List.replicate (mulOTLen κ) false
    let hc1 := (sS.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
    let hc2 := commitListPure 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1
    let rv' := Function.update sS.hyb.p1.recvV mId
      (Function.update (sS.hyb.p1.recvV mId) j (some zs))
    BHInv c κ C
      { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with recvV := rv' } }, hcom := hc2 } sF := by
  intro zs hc1 hc2 rv'
  have hm := ((hInv.sess mId).reqInB 1 sp ((hInv.sess mId).p1ReqSub sp hq1)).1
  have hj := ((hInv.sess mId).choiceImp j hch).1
  have hopen q := ((commitListPure_frame 1 (slotRecvV c κ mId j) zs (mulOTLen κ) hc1).2.1 q).trans
    (commit_opened sS.hcom 1 _ _ q)
  have hb0 : (hc2.hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits :=
    congrArg HComState.bits (commitOT1_bank0 c κ mId j sS.hcom)
  obtain ⟨h2C, h2V, h2Same⟩ := commitOT1_bank1 hm hj sS.hcom (hInv.hcom.capS 1)
  have hCne {m' j'} (hj' : j' < mulCheckReps κ) (hne : m' ≠ mId ∨ j' ≠ j) :=
    h2Same (slotChoiceC c κ m' j')
      (fun he => hne.elim (· (slotChoiceC_inj hj' hj he).1) (· (slotChoiceC_inj hj' hj he).2))
      (fun _ ht => slotChoiceC_ne_slotRecvV hj' hj ht)
  have hVne {m' j' t} (hj' : j' < mulCheckReps κ) (ht : t < mulOTLen κ) (hne : m' ≠ mId ∨ j' ≠ j) :=
    h2Same (slotRecvV c κ m' j' t) (slotChoiceC_ne_slotRecvV hj hj' ht).symm (fun _ ht' he =>
      hne.elim (· (slotRecvV_inj hj' ht hj ht' he).1) (· (slotRecvV_inj hj' ht hj ht' he).2.1))
  refine ⟨hInv.corrupt, SplitHComInv.commitListS_honest h1 _ zs _ (hInv.hcom.commitS_honest h1 _ _),
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, hInv.openSound.mono hopen
      (fun _ => OptExt.refl _) (fun q => (commit_optExt sS.hcom 1 _ _ q).trans
        (commitListPure_optExt 1 _ _ _ hc1 q)) (fun ω => ⟨ω, rfl⟩),
    hInv.openTag.of_same (hopen 0) (hopen 1) rfl rfl rfl rfl⟩
  have hs := hInv.sess m
  rcases eq_or_ne m mId with rfl | hme
  · let up {j'} := isSome_update2 sS.hyb.p1.recvV m j m j' zs
    exact { hs with
      rBitSlot := fun hm' => hb0 ▸ hs.rBitSlot hm'
      otDataSlotR := fun hm' j' hj' t ht => hb0 ▸ hs.otDataSlotR hm' j' hj' t ht
      otDataSlotU := fun hm' j' hj' t ht => hb0 ▸ hs.otDataSlotU hm' j' hj' t ht
      recvVImp := fun j' h => (eq_or_ne j' j).elim (fun hje => hje ▸ ⟨hch, hod, sp, hq0, hq1⟩)
        (fun hje => hs.recvVImp j' (by simpa [rv', hje] using h))
      recvVSlotC := fun hm' j' hj' => (eq_or_ne j' j).elim
        (fun hje => by simp [hje, hc2, hc1, zs, rv', h2C])
        (fun hje => by simp [hc2, hc1, zs, rv', hje, hCne hj' (.inr hje), hs.recvVSlotC hm' j' hj'])
      recvVSlotV := fun hm' j' hj' t ht => (eq_or_ne j' j).elim
        (fun hje => by simp [hje, hc2, hc1, zs, rv', h2V t ht])
        (fun hje => by simp [hc2, hc1, zs, rv', hje, hVne hj' ht (.inr hje),
          hs.recvVSlotV hm' j' hj' t ht])
      chal2Imp := fun j' es ys as h => (hs.chal2Imp j' es ys as h).imp id (And.imp up id)
      sessOkImp := fun j' h => up (hs.sessOkImp j' h)
      check2OkImp := fun j' h => up (hs.check2OkImp j' h)
      beaverDImp := fun d hd => (hs.beaverDImp d hd).imp id
        (And.imp (fun hr j' hj' => up (hr j' hj')) id)
      beaverEImp := fun e he => (hs.beaverEImp e he).imp (fun hr j' hj' => up (hr j' hj')) id }
  · exact hs.frame
      { recvV := Function.update_of_ne hme _ _
        slot0 := fun _ => by simp [hb0]
        slot1 := fun _ => ⟨fun j' hj' => congrArg Option.isSome (hCne hj' (.inl hme)),
          fun j' hj' t ht => congrArg Option.isSome (hVne hj' ht (.inl hme))⟩ }

/-- Both-honest outer `commitOT1` step lemma. -/
theorem bh_step_commitOT1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (mId j : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitOT1 mId j)))) sS sF :=
  bh_p1_ready hInv rfl (fun _ => rfl) fun h1 hg hr => by
  dsimp only [p1Guard, p1Ready] at hg hr
  obtain ⟨chS, hch⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨hj, sp, hq1⟩ := ((hInv.sess mId).choiceImp j hr).imp id Option.isSome_iff_exists.mp
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases hab : (sS.ot ⟨sp, mId, j⟩).ot.aborted
  · cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
    · exact bh_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, multiOTStepIn,
          fotFixedLenInput, OTState.receiverOutput, h10, hab, hdel, Bool.false_eq_true,
          simEval_pure])
        (fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hch, Option.map_some, multiOTStepIn_query_snd,
          realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure,
          splitOT_query_none κ C sS.ot (bhEff sS sF ω) ⟨sp, mId, j⟩ hab hdel])
    · obtain ⟨⟨ms, hms⟩, ⟨rc, hrc⟩⟩ := (hInv.ot.deliv ⟨sp, mId, j⟩ hdel).imp
        Option.isSome_iff_exists.mp Option.isSome_iff_exists.mp
      obtain ⟨_, _, hq0, hod⟩ := hInv.ot.send sp mId j (hms ▸ Option.isSome_some)
      have hlen : (ms.select rc).length = mulOTLen κ := by
        cases rc <;> simp [OTMessages.select, hInv.ot.msgLen _ ms hms]
      refine bh_outer_det (r := .ack) (sF' := sF) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, multiOTStepIn,
          fotFixedLenInput, OTState.receiverOutput, h10, hab, hdel, hms, hrc, Bool.false_eq_true,
          hlen, simEval_pure])
        (fun ω => ?_) (bh_commitOT1_inv h1 hInv hq0 hq1 hod hr)
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        Option.isNone_map, hg, hqF1, hch, Option.map_some,
        realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _),
        (splitOT_query_delivered h0 h1 sS.ot (bhEff sS sF ω) hab hdel hms hrc).trans
          (congrArg (fun l => some (OTOutput.delivered l)) (bhEff_vList_eq sS sF ω)),
        multiOTStepIn_query_snd, MulEff.vList_length,
        realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
        realOuterEval_bind_of_pure (runFrom_eager_commitList h1 _ _ _ _), realOuterEval_pure]
      rw [show (bhEff sS sF ω).c mId j = (bhEff sS sF ω).aux (cap κ) κ 1
          (slotChoiceC (cap κ) κ mId j) from (decodeAuxBit1_slotChoiceC _ _ _ hj _ _).symm,
        splitHCom_commit_aux (hInv.hcom.capS 1) ((bhEff sS sF ω).aux (cap κ) κ) h1
          (c_le_slotChoiceC ..) false,
        splitHCom_commitList_aux _ h1 _ _ _ (mulOTLen κ) _
          ((hInv.hcom.commitS_honest h1 _ _).capS 1) (fun _ _ => c_le_slotRecvV ..)
          (fun k hk => (MulEff.vList_getD _ _ _ _ hk).trans
            (decodeAuxBit1_slotRecvV _ _ _ hj hk _ _).symm)]
      congr 5
      exact update2_option_map sS.hyb.p1.recvV (fun m' j' => (bhEff sS sF ω).vList κ m' j') mId j _
  · exact bh_p1_abort ((hInv.sess mId).reqInB 1 sp hqF1).1 hInv sS.hyb.p1.check1Ok
      sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hch, multiOTStepIn,
        fotFixedLenInput, OTState.receiverOutput, h10, hab])
      (fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        Option.isNone_map, hg, hqF1, hch, Option.map_some, multiOTStepIn_query_snd,
        realOuterEval_bind_of_pure (runFrom_eager_qOT h1 _ _ _), realOuterEval_pure,
        splitOT_query_aborted κ C sS.ot (bhEff sS sF ω) ⟨sp, mId, j⟩ hab])

/-! ### 3. `check0Com` and 4. `sendChal1` -/

/-- Both-honest outer `check0Com` step lemma. -/
theorem bh_step_check0Com {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (mId j : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.check0Com mId j)))) sS sF :=
  bh_p1_guard hInv rfl (fun _ => rfl) fun h1 hg => by
  dsimp only [p1Guard] at hg
  let okRU := ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
      some (.committed (slotR (cap κ) κ mId))) &&
      pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
      pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom
  let rd' := Function.update sS.hyb.p1.ready0 mId (Function.update (sS.hyb.p1.ready0 mId) j true)
  let sSa := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with ready0 := rd' } } }
  have hreal (ω : BHCoinSpace (cap κ) κ) :
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C (.check0Com mId j)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
      (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
      PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C (if okRU then sSa else sS) sF
        (bhEff sS sF ω)) := by
    simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
      Option.isSome_map, hg, realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
      realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _),
      (hcomAnd_stepInput_snd_query 1 _).1, splitHCom_queryCommit_aux hInv.hcom _ 1 (c_le_slotR ..),
      splitHCom_pollCommits_aux _ 1 _ _ (fun _ _ => c_le_slotMaskR ..),
      splitHCom_pollCommits_aux _ 1 _ _ (fun _ _ => c_le_slotMaskU ..), okRU, sSa, rd']
    split_ifs <;> exact realOuterEval_pure _ _ _
  cases hok : okRU
  · exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, show okRU = false from hok,
        Bool.false_eq_true, simEval_pure, okRU])
      fun ω => (hreal ω).trans (by simp [hok])
  · exact bh_outer_det (r := .ack) (sF' := sF) (sS' := sSa) rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, show okRU = true from hok,
        decide_false, Bool.false_and, Bool.false_eq_true, simEval_pure, okRU, sSa, rd'])
      (fun ω => (hreal ω).trans (by
        simp only [hok, ↓reduceIte]
        rfl))
      ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
        fun m => { (hInv.sess m) with }, hInv.openSound,
        hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩

/-- Both-honest outer `sendChal1` step lemma. -/
theorem bh_step_sendChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.sendChal1 mId j)))) sS sF :=
  bh_p1_guard hInv rfl (fun _ => rfl) fun h1 hg => by
  dsimp only [p1Guard] at hg
  cases hc1 : sS.hyb.p1.chal1 mId j with
  | some es =>
    exact bh_outer_pure_noop hInv (.challenge (some es)) rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hc1]
  | none =>
    cases hall : allNat (fun j' => sS.hyb.p1.ready0 mId j') (mulCheckReps κ)
    · exact bh_outer_pure_noop hInv (.challenge none) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1, hall, Bool.false_eq_true])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          hg, hc1, hall, Bool.false_eq_true]
    · let mkS (es : List Bool) : HComMulSimState :=
        { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
            chal1 := Function.update sS.hyb.p1.chal1 mId
              (Function.update (sS.hyb.p1.chal1 mId) j (some es)) } } }
      refine bhStepOk_bind (uniformList (mulCheckReps κ))
        (fun es => .inr (.inl (.challenge (some es)))) mkS (fun _ => sF)
        ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hc1, hall, simEval_sample_bind,
            eval_uniformBits, simEval_pure, mkS]
          rfl)
        (by
          have hreal (ω : BHCoinSpace (cap κ) κ) :
              Machine.closeEval (((hComMulRealEager cap κ C).handle
                (.inr (.inr (.outer (.sendChal1 mId j))))).run
                (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
              (uniformList (mulCheckReps κ)).bind fun es =>
                PMF.pure (.inr (.inl (.challenge (some es))),
                  mkRealState (cap κ) κ C (mkS es) sF (bhEff (mkS es) sF ω)) := by
            rw [closeEval_real_outer]
            simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte, hg, hc1,
              hall, realOuterEval_sample_bind, eval_uniformBits, realOuterEval_pure]
            rfl
          simp only [hreal]
          pmf_swap)
        fun _ _ => ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
          fun m => { (hInv.sess m) with }, hInv.openSound,
          hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩

/-! ### 5. `verifyChal1` and 6. `respondChal2` (shared `checkRecvPure` bridge) -/

private theorem bh_checkRecvPure_eq_honest {c κ m j vShift : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF)
    (linY linA : ℕ → Bool → List ℕ) (es : List Bool)
    (hYnu : ∀ t eb, (linY t eb).all (· < c) = false)
    (hAnu : ∀ t eb, (linA t eb).all (· < c) = false)
    (hYA : ∀ t < mulCheckReps κ, ∀ (ef : MulEff) (eb : Bool),
      let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
      xorBits b.bits (linY t eb) = (ef.mR m j (vShift + t) ^^ (eb && ef.r m)) ∧
      xorBits b.bits (linA t eb) = (ef.mU m j (vShift + t + 1) ^^ (eb && ef.mU m j 0))) :
    ∀ (n : ℕ), n ≤ mulCheckReps κ → vShift ≤ mulCheckReps κ →
      let run (ω : BHCoinSpace c κ) := checkRecvPure linY linA vShift es
        ((bhEff sS sF ω).vList κ m j) ((bhEff sS sF ω).c m j) n
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd ((bhEff sS sF ω).aux c κ))
      match checkRecvHonestPure linY linA es n sS.hcom with
      | .waiting => ∀ ω, run ω = .waiting
      | .failed => ∀ ω, run ω = .failed
      | .passed ys as =>
          ys.length = n ∧ as.length = n ∧ (∀ ω, run ω = .passed ys) ∧
          ∀ t < n, ∀ ω : BHCoinSpace c κ,
            ((bhEffRecvV sS sF ω m j (vShift + t + 1) ^^
              (es.getD t false && bhEffRecvV sS sF ω m j 0)) ^^
              (ys.getD t false && bhEffC sS sF ω m j)) = as.getD t false
  | 0, _, _ => ⟨rfl, rfl, fun _ => rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | k + 1, hn, hv => by
    have ih :=
      bh_checkRecvPure_eq_honest hInv linY linA es hYnu hAnu hYA k (Nat.le_of_succ_le hn) hv
    dsimp only [checkRecvHonestPure] at ih ⊢
    cases hprev : checkRecvHonestPure linY linA es k sS.hcom with
    | waiting | failed =>
      rw [hprev] at ih
      exact fun ω => by simp only [checkRecvPure, ih ω]
    | passed ys as =>
      rw [hprev] at ih
      rcases ih with ⟨hly, hla, hR, hval⟩
      dsimp only
      have hY (ω : BHCoinSpace c κ) :=
        splitHCom_queryOpen_aux hInv.hcom ((bhEff sS sF ω).aux c κ) 1 (hYnu k (es.getD k false))
      have hA (ω : BHCoinSpace c κ) :=
        splitHCom_queryOpen_aux hInv.hcom ((bhEff sS sF ω).aux c κ) 1 (hAnu k (es.getD k false))
      rcases queryOpen_pair_cases sS.hcom 1 (linY k (es.getD k false))
          (linA k (es.getD k false)) with ⟨y, a, hoy, hoa⟩ | hrest
      · simp only [hoy, hoa]
        have hok (ω : BHCoinSpace c κ) : a = ((bhEffRecvV sS sF ω m j (vShift + k + 1) ^^
            (es.getD k false && bhEffRecvV sS sF ω m j 0)) ^^ (y && bhEffC sS sF ω m j)) := by
          have hsp := hYA k hn (bhEff sS sF ω) (es.getD k false)
          rw [(hInv.openSound 0 _ y (hYnu ..) (queryOpen_eq_openedLin_imp hoy) ω).2.symm.trans
              hsp.1,
            (hInv.openSound 0 _ a (hAnu ..) (queryOpen_eq_openedLin_imp hoa) ω).2.symm.trans hsp.2]
          simp only [bhEff, bhEffRecvV, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            bhEff_mU_zero sS sF ω]
          cases bhEffR sS sF ω m <;> cases bhEffMaskR sS sF ω m j (vShift + k) <;>
            cases bhEffU0 sS sF ω m j <;> cases bhEffMaskU sS sF ω m j (vShift + k + 1) <;>
            cases bhEffC sS sF ω m j <;> cases es.getD k false <;> rfl
        refine ⟨by simp [hly], by simp [hla], fun ω => ?_, fun t ht ω => ?_⟩
        · dsimp only [checkRecvPure]
          rw [hR ω, hY ω, hA ω, hoy, hoa]
          simp only [
            MulEff.vList_getD _ _ _ _ (show vShift + k + 1 < 2 * mulCheckReps κ + 1 by omega),
            MulEff.vList_getD _ _ _ _ (Nat.succ_pos _), bhEff, ← hok ω, beq_self_eq_true,
            ↓reduceIte]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htk | rfl
          · rw [List.getD_append _ _ _ _ (hly ▸ htk), List.getD_append _ _ _ _ (hla ▸ htk)]
            exact hval t htk ω
          · rw [show (ys ++ [y]).getD t false = y from hly ▸ List.getD_append_cons_length ys [] y _,
              show (as ++ [a]).getD t false = a from hla ▸ List.getD_append_cons_length as [] a _]
            exact (hok ω).symm
      · rcases hrest with (⟨hoy, hoa⟩ | ⟨hoy, hoa⟩ | ⟨_, hoy, hoa⟩ | ⟨hoy, hoa⟩ | ⟨_, hoy, hoa⟩) |
            (⟨hoy, hoa⟩ | ⟨_, hoy, hoa⟩ | ⟨_, hoy, hoa⟩) <;> (
          simp only [hoy, hoa]
          exact fun ω => by simp only [checkRecvPure, hR ω, hY ω, hA ω, hoy, hoa])

private theorem bh_checkRecv_inst (p2 : Bool) {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv c κ C sS sF)
    (hrv : (sS.hyb.p1.recvV mId j).isSome = true) (es : List Bool) :
    let linY := if p2 then linY2 c κ mId j else linY1 c κ mId j
    let linA := if p2 then linA2 c κ mId j else linA1 c κ mId j
    let vShift := if p2 then mulCheckReps κ else 0
    mId < c ∧
    match checkRecvHonestPure linY linA es (mulCheckReps κ) sS.hcom with
    | .waiting => ∀ ω : BHCoinSpace c κ, checkRecvPure linY linA vShift es
        ((bhEff sS sF ω).vList κ mId j) ((bhEff sS sF ω).c mId j) (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd ((bhEff sS sF ω).aux c κ)) =
        .waiting
    | .failed => ∀ ω : BHCoinSpace c κ, checkRecvPure linY linA vShift es
        ((bhEff sS sF ω).vList κ mId j) ((bhEff sS sF ω).c mId j) (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd ((bhEff sS sF ω).aux c κ)) =
        .failed
    | .passed ys as =>
        (∀ ω : BHCoinSpace c κ, checkRecvPure linY linA vShift es ((bhEff sS sF ω).vList κ mId j)
          ((bhEff sS sF ω).c mId j) (mulCheckReps κ)
          (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
            ((bhEff sS sF ω).aux c κ)) = .passed ys) ∧
        ∀ t < mulCheckReps κ, ∀ ω : BHCoinSpace c κ,
          ((bhEffRecvV sS sF ω mId j (vShift + t + 1) ^^
            (es.getD t false && bhEffRecvV sS sF ω mId j 0)) ^^
            (ys.getD t false && bhEffC sS sF ω mId j)) = as.getD t false := by
  obtain ⟨_, hod, sp, _, hq1⟩ := (hInv.sess mId).recvVImp j hrv
  refine ⟨((hInv.sess mId).reqInB 1 sp ((hInv.sess mId).p1ReqSub sp hq1)).1, ?_⟩
  have hbr := bh_checkRecvPure_eq_honest (m := mId) (j := j)
    (vShift := if p2 then mulCheckReps κ else 0) hInv
    (if p2 then linY2 c κ mId j else linY1 c κ mId j)
    (if p2 then linA2 c κ mId j else linA1 c κ mId j) es
    (fun _ _ => Bool.rec (linY1_not_user ..) (linY2_not_user ..) p2)
    (fun _ _ => Bool.rec (linA1_not_user ..) (linA2_not_user ..) p2)
    (fun t ht ef eb => by
      cases p2
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using
          And.imp And.right And.right (bh_linYA1_spec h0 (hInv.sess mId) ht hod ef eb)
      · simpa only [↓reduceIte] using
          And.imp And.right And.right (bh_linYA2_spec h0 (hInv.sess mId) ht hod ef eb))
    (mulCheckReps κ) le_rfl (by cases p2 <;> simp)
  cases h : checkRecvHonestPure (if p2 then linY2 c κ mId j else linY1 c κ mId j)
      (if p2 then linA2 c κ mId j else linA1 c κ mId j) es (mulCheckReps κ) sS.hcom with
  | waiting | failed =>
    rw [h] at hbr
    exact hbr
  | passed _ _ =>
    rw [h] at hbr
    exact hbr.2.2

/-- Both-honest outer `verifyChal1` step lemma. -/
theorem bh_step_verifyChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (mId j : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.verifyChal1 mId j)))) sS sF :=
  bh_p1_ready hInv rfl (fun _ => rfl) fun h1 hg hr => by
  dsimp only [p1Guard, p1Ready] at hg hr
  obtain ⟨⟨⟨_, hch⟩, _, hrv⟩, es, hes⟩ := ((Bool.and_eq_true _ _).mp hr).imp
    (fun h => ((Bool.and_eq_true _ _).mp h).imp Option.isSome_iff_exists.mp
      Option.isSome_iff_exists.mp) Option.isSome_iff_exists.mp
  obtain ⟨hm, hbr⟩ := bh_checkRecv_inst false h0 hInv (hrv ▸ Option.isSome_some) es
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr
  let upd (v : Bool) := Function.update sS.hyb.p1.check1Ok mId
    (Function.update (sS.hyb.p1.check1Ok mId) j (some v))
  generalize hcr : checkRecvHonestPure (linY1 (cap κ) κ mId j) (linA1 (cap κ) κ mId j) es
    (mulCheckReps κ) sS.hcom = cr at hbr
  cases cr with
  | waiting =>
    exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr, simEval_pure])
      fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hch, hrv, hes, Option.map_some, realOuterEval_pure,
        realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω]
  | passed _ _ =>
    exact bh_outer_det (r := .ack) (sF' := sF)
      (sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with check1Ok := upd true } } }) rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr, simEval_pure,
        upd])
      (fun ω => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          hg, hch, hrv, hes, Option.map_some, realOuterEval_pure, upd,
          realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr.1 ω]
        rfl)
      ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl,
        fun m => { (hInv.sess m) with }, hInv.openSound,
        hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  | failed =>
    exact bh_p1_abort hm hInv (upd false) sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hes, hcr, upd])
      fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hch, hrv, hes, Option.map_some, upd, realOuterEval_pure,
        realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω]

private theorem bh_linB2_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h1 : (1 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (ht : t < mulCheckReps κ) (hrv : (sS.hyb.p1.recvV m j).isSome = true)
    (ef : MulEff) (eb yb : Bool) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 1
    b.allCommitted (linB2 c κ m j t eb yb) = true ∧
      xorBits b.bits (linB2 c κ m j t eb yb) =
        ((ef.rV m j (mulCheckReps κ + t + 1) ^^ (eb && ef.rV m j 0)) ^^ (yb && ef.c m j)) := by
  have hC := bh_bits_slotChoiceC (hF := sF.hcomAnd) ef h1 hs hrv
  have hV0 := bh_bits_slotRecvV (hF := sF.hcomAnd) (t := 0) ef h1 hs (Nat.succ_pos _) hrv
  have hVt := bh_bits_slotRecvV (hF := sF.hcomAnd) (t := mulCheckReps κ + t + 1) ef h1 hs
    (Nat.succ_lt_succ (by omega)) hrv
  exact ⟨by cases eb <;> cases yb <;> simp [allCommitted_eq_true_iff, linB2, hC, hV0, hVt],
    by simp [xorBits_linB2, hVt, hV0, hC]⟩

/-- Both-honest outer `respondChal2` step lemma. -/
theorem bh_step_respondChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (mId j : ℕ) (es : List Bool) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.respondChal2 mId j es)))) sS sF :=
  bh_p1_ready hInv rfl (fun _ => rfl) fun h1 hg hr => by
  dsimp only [p1Guard, p1Ready] at hg hr
  obtain ⟨⟨_, hch⟩, _, hrv⟩ :=
    ((Bool.and_eq_true _ _).mp hr).imp Option.isSome_iff_exists.mp Option.isSome_iff_exists.mp
  obtain ⟨hm, hbr⟩ := bh_checkRecv_inst true h0 hInv (hrv ▸ Option.isSome_some) es
  simp only [↓reduceIte] at hbr
  let upd (v : Bool) := Function.update sS.hyb.p1.check2Ok mId
    (Function.update (sS.hyb.p1.check2Ok mId) j (some v))
  generalize hcr : checkRecvHonestPure (linY2 (cap κ) κ mId j) (linA2 (cap κ) κ mId j) es
    (mulCheckReps κ) sS.hcom = cr at hbr
  cases cr with
  | waiting =>
    exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr, simEval_pure])
      fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hch, hrv, Option.map_some, realOuterEval_pure,
        realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω]
  | passed ys as =>
    let hcom' := setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
    have hB2 t (ht : t < mulCheckReps κ) (ω : BHCoinSpace (cap κ) κ) :=
      (bh_linB2_spec h1 (hInv.sess mId) ht (hrv ▸ Option.isSome_some) (bhEff sS sF ω)
        (es.getD t false) (ys.getD t false)).imp id (·.trans (hbr.2 t ht ω))
    exact bh_outer_det (r := .ack) (sF' := sF) (sS' := { sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with check2Ok := upd true } }, hcom := hcom' }) rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr, simEval_pure,
        upd, hcom'])
      (fun ω => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          hg, hch, hrv, Option.map_some, realOuterEval_pure, upd, hcom',
          realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr.1 ω,
          realOuterEval_bind_of_pure (runFrom_eager_openB2 h1 _ _ _ _ _ _ _ _),
          (openB2Pure_eq_setOpenedB2Loop (as := as) (fun t ht => (hB2 t ht ω).1)
            fun t ht => (hB2 t ht ω).2),
          splitHCom_setOpenedB2Loop_aux _ _ _ _ _ _ _ _ (mulCheckReps κ) _]
        rfl)
      ⟨hInv.corrupt, SplitHComInv.setOpenedB2LoopS h1 _ _ _ _ _ _ _ hInv.hcom,
        hInv.ot.of_same rfl rfl rfl rfl rfl,
        fun m => { (hInv.sess m).of_same_bits (sS' := { sS with hcom := hcom' }) (sF' := sF)
            rfl rfl rfl rfl (setOpenedB2Loop_bits_other ..).1 (fun _ => OptExt.refl _) with
          check2OkImp := fun j' h => if hmj : m = mId ∧ j' = j then
              hmj.1 ▸ hmj.2 ▸ hrv ▸ Option.isSome_some
            else (hInv.sess m).check2OkImp j'
              (by simpa only [upd, update_update_apply_of_ne hmj] using h) },
        hInv.openSound.of_setOpenedB2Loop (mulCheckReps κ) hB2,
        hInv.openTag.of_opened_has_user (fun i _ _ hx hlt =>
          setOpenedB2Loop_opened_of_has_user hx hlt ..) rfl rfl rfl rfl⟩
  | failed =>
    exact bh_p1_abort hm hInv sS.hyb.p1.check1Ok (upd false)
      (fun m j' h => if hmj : m = mId ∧ j' = j then by simp [upd, hmj.1, hmj.2] at h
        else by simpa only [upd, update_update_apply_of_ne hmj] using h) rfl
      (by simp only [hComMulSimNetP1, h1, h0, ↓reduceIte, hg, hch, hrv, hcr, upd])
      fun ω => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hch, hrv, Option.map_some, upd, realOuterEval_pure,
        realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _), hbr ω]

/-! ### 7. `openE` -/

private def bhOpenEState (c κ mId idB : ℕ) (sS : HComMulSimState) (e : Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p1 := { sS.hyb.p1 with
      beaverE := Function.update sS.hyb.p1.beaverE mId (some e) } }
    hcom := sS.hcom.setOpened 1 (linE c κ mId idB) e }

private theorem bh_eff_openE_eq {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {b : Bool} (hbe : sS.hyb.p1.beaverE mId = none)
    (hsh : (sF.mulSlots mId).shares = none) (hq1 : sS.hyb.p1.req mId = some sp)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b) (e : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhOpenEState c κ mId sp.idB sS e) sF ω =
      bhEff sS sF ((bhLensChoice ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω
        ((e ^^ b) ^^ xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice)) := by
  set v := (e ^^ b) ^^ xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice
  set ω' := (bhLensChoice ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω v
  have hf := bhLensChoice_set_other ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩ ω v
  have hr : bhEffR (bhOpenEState c κ mId sp.idB sS e) sF ω = bhEffR sS sF ω' := funext fun m' => by
    by_cases hm' : m' < c <;> simp [bhEffR, bhOpenEState, ω', hm', fun h => (hf ⟨m', h⟩).1]
  have hc : bhEffC (bhOpenEState c κ mId sp.idB sS e) sF ω = bhEffC sS sF ω' :=
    funext fun m' => funext fun j' => by
      dsimp only [bhEffC, bhOpenEState]
      split_ifs with hm' hj' hj0 <;> try rfl
      · subst hj0
        by_cases hme : m' = mId <;>
          simp [hme, hq1, hb, hbe, ω', bhLensChoice_set_choice, v, Fin.ext_iff]
      · have hjne : (⟨j', hj'⟩ : Fin _) ≠ ⟨0, Nat.succ_pos κ⟩ := fun h => hj0 (congrArg Fin.val h)
        by_cases hme : m' = mId <;>
          simp [hme, ω', bhLensChoice_set_choice, hjne, Fin.ext_iff]
  exact bhEff_eq_of_base hr hc
    (bhEffU0_eq_of_eq_r hsh hr (fun _ _ => rfl) (fun _ hne => Function.update_of_ne hne _ _)
      fun m' => (hf m').2.1)
    rfl rfl (fun m' => (hf m').2.2.1.symm) (fun m' => (hf m').2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.1.symm) fun m' => (hf m').2.2.2.2.2.symm

private theorem bh_openE_inv {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv c κ C sS sF) {sp : MulSpec} {b : Bool}
    (hq1 : sS.hyb.p1.req mId = some sp) (hbe : sS.hyb.p1.beaverE mId = none)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hrvAll : ∀ j < mulCheckReps κ, (sS.hyb.p1.recvV mId j).isSome = true) (e : Bool) :
    BHInv c κ C (bhOpenEState c κ mId sp.idB sS e) sF := by
  obtain ⟨_, _, _, hq0', hq1'⟩ := (hInv.sess mId).recvVImp 0 (hrvAll 0 (Nat.succ_pos κ))
  have hq0 : sS.hyb.p0.req mId = some sp := Option.some.inj (hq1'.symm.trans hq1) ▸ hq0'
  have ⟨hm, hbd⟩ := (hInv.sess mId).reqInB 1 sp ((hInv.sess mId).p1ReqSub sp hq1)
  have hsh := (hInv.sess mId).shares_eq_none_of_beaverE_none hbe
  have hbits := setOpened_bits sS.hcom 1 (linE c κ mId sp.idB) e
  refine ⟨hInv.corrupt, hInv.hcom.setOpenedS_honest h1 _ _,
    hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
    (hInv.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _) (fun _ => OptExt.refl _)
      (fun ω => ⟨_, bh_eff_openE_eq hm hbe hsh hq1 hb e ω⟩)).setOpened 1 _ e fun ω =>
      (splitHCom_linE_spec (extCap := c + c * mulSlotStride κ) h1
        (bhEff (bhOpenEState c κ mId sp.idB sS e) sF ω) (mulSpec_bounds hbd).2.1 hb
        fun k hk => ((hInv.sess mId).recvVSlotC hm k hk).trans (hrvAll k hk)).imp id fun h =>
        h.trans (by
          dsimp only [bhEff]
          rw [bh_xor_c_of_beaverE (sS := bhOpenEState c κ mId sp.idB sS e) (e := e) hm hq1
            (by simp [bhOpenEState]) hb ω]
          cases e <;> cases b <;> rfl),
    hInv.openTag.of_setOpened 1 (linE c κ mId sp.idB) e rfl
      (fun _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ _ h => h)
      (fun m _ _ _ _ heq => by simp [(slotChoiceC_inj (Nat.succ_pos κ) (Nat.succ_pos κ)
        (Option.some.inj ((linE_head ..).symm.trans ((congrArg List.head? heq).trans
          (linE_head ..))))).1, bhOpenEState])
      (OptExt.update_of_none hbe e) (fun _ _ _ _ _ h0 _ => absurd h0 (by decide)) (fun _ h => h)
      (fun _ _ _ _ _ _ heq => (linE_ne_linCheckV _ _ _ _ _ _ _ heq.symm).elim) fun _ h => h⟩
  rcases eq_or_ne m mId with rfl | hme
  · exact { (hInv.sess m).of_same_bits
        (sS' := { sS with hcom := sS.hcom.setOpened 1 (linE c κ m sp.idB) e }) (sF' := sF)
        rfl rfl rfl rfl hbits (fun _ => OptExt.refl _) with
      beaverEImp := fun _ _ => ⟨hrvAll, sp, hq0, hq1, by simp [hb]⟩
      sharesImp := fun _ _ hv => by simp [hsh] at hv }
  · exact (hInv.sess m).frame
      { be := Function.update_of_ne hme _ _
        slot0 := fun _ => by simp [bhOpenEState, hbits 0]
        slot1 := fun _ => by simp [bhOpenEState, hbits 1] }

/-- Both-honest outer `openE` step lemma (`1 ∈ C` collapses cleanly without `0 ∉ C` or `1 ∉ C`). -/
theorem bh_step_openE {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.openE mId)))) sS sF :=
  bh_p1_guard hInv rfl (fun _ => rfl) fun h1 hg => by
  dsimp only [p1Guard] at hg
  have ⟨⟨⟨hm, hbe⟩, _⟩, hall⟩ : ((mId < cap κ ∧ sS.hyb.p1.beaverE mId = none) ∧
      sS.hyb.p1.aborted mId = false) ∧
      allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ) = true := by
    simpa [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] using hg
  have hrvAll j (hj : j < mulCheckReps κ) :=
    (hInv.sess mId).check2OkImp j (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hall j hj))
  obtain ⟨_, _, sp, _, hq1⟩ := (hInv.sess mId).recvVImp 0 (hrvAll 0 (Nat.succ_pos κ))
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  have hidB := (mulSpec_bounds ((hInv.sess mId).reqInB 1 sp hqF1).2).2.1
  have hsh := (hInv.sess mId).shares_eq_none_of_beaverE_none hbe
  cases hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB with
  | none =>
    exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, simEval_queryCommit,
        backdoor_queryCommit_beq_isSome, hb, Option.isSome_none, Bool.false_eq_true, simEval_pure])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        hg, hqF1, hb, realOuterEval_pure]
  | some b =>
    let L := bhLensChoice (c := cap κ) (κ := κ) ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩
    let mask (ω : BHCoinSpace (cap κ) κ) :=
      xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice ^^ b
    have hxo_inv (ω : BHCoinSpace (cap κ) κ) (z : Bool) :
        xorOther ⟨0, Nat.succ_pos κ⟩ ((L.set ω z) ⟨mId, hm⟩).choice =
          xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice := by
      rw [show ((L.set ω z) ⟨mId, hm⟩).choice =
        Function.update (ω ⟨mId, hm⟩).choice ⟨0, Nat.succ_pos κ⟩ z by
        simp [L, bhLensChoice_set_choice]]
      exact xorOther_update_self ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice z
    refine bhStepOk_unifBool (r := .ack) L mask (fun ω z => by simp only [mask, hxo_inv])
      (bhOpenEState (cap κ) κ mId sp.idB sS)
      ((closeEval_sim_outer cap κ C _ sS sF rfl).trans <| by
        simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, hb, Option.isSome_some, simEval_sample_bind,
          simEval_pure, bhOpenEState]
        rfl)
      (fun ω => ?_)
      (fun e ω z => by rw [bh_eff_openE_eq hm hbe hsh hq1 hb e (L.set ω z),
        bh_eff_openE_eq hm hbe hsh hq1 hb e ω, hxo_inv, L.set_set])
      (bh_openE_inv h1 hInv hq1 hbe hb hrvAll)
    rw [closeEval_real_outer]
    simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1,
      ↓reduceIte, hg, hqF1, hb, realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
      realOuterEval_pure]
    have hval : (xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) ^^ b) = (L.get ω ^^ mask ω) := by
      rw [(xorRange_congr fun j hj => by simp [bhEffC, hm, hj, hbe]).trans
        (xorRange_eq_xor_xorOther (K := mulCheckReps κ) ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).choice)]
      dsimp only [mulCheckReps, mask, L, bhLensChoice, StateLens.comp, StateLens.funUpdate]
      exact Bool.xor_assoc _ _ _
    have hsp := splitHCom_linE_spec (extCap := cap κ + cap κ * mulSlotStride κ) h1
      (bhEff sS sF ω) hidB hb fun k hk => ((hInv.sess mId).recvVSlotC hm k hk).trans (hrvAll k hk)
    have hpx := (bh_p1XorCV_eq (hInv.sess mId) hrvAll ω).1
    dsimp only [mkP1] at hpx
    rw [stepInput_openLin_eq_setOpened hsp.1 (hsp.2.trans hval),
      splitHCom_setOpened_aux _ _ _ (linE_not_user ..), hpx, Bool.xor_comm b, hval,
      bh_eff_openE_eq hm hbe hsh hq1 hb (L.get ω ^^ mask ω) ω]
    simp only [mask, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [(L.set_get ω : (bhLensChoice ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω (L.get ω) = ω)]
    rfl

/-! ### 8. `commitV` -/

private theorem bh_v_eq_u_xor_ab {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {a b d e : Bool}
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    (xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) ^^
      (d && xorRange (bhEffC sS sF ω mId) (mulCheckReps κ))) =
      (((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^ (e && bhEffR sS sF ω mId)) ^^
        (d && e)) ^^ (a && b)) := by
  have hv0 : xorRange (fun j => bhEffRecvV sS sF ω mId j 0) (mulCheckReps κ) =
      (xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
        (bhEffR sS sF ω mId && xorRange (bhEffC sS sF ω mId) (mulCheckReps κ))) := by
    rw [xorRange_congr (g := fun j => bhEffU0 sS sF ω mId j ^^
        (bhEffR sS sF ω mId && bhEffC sS sF ω mId j))
      (fun j _ => by simp [bhEffRecvV, Bool.and_comm]), xorRange_xor, xorRange_and_left]
  rw [hv0, bh_xor_c_of_beaverE hm hq1 he hb ω,
    show bhEffR sS sF ω mId = (a ^^ d) by simp [bhEffR, hm, hd, hq0, ha]]
  cases xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) <;>
    cases a <;> cases b <;> cases d <;> cases e <;> rfl

/-- Both-honest outer `commitV` step lemma. -/
theorem bh_step_commitV {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (mId : ℕ) {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.commitV mId)))) sS sF :=
  bh_p1_ready hInv rfl (fun _ => rfl) fun h1 hg hr => by
  dsimp only [p1Guard, p1Ready] at hg hr
  obtain ⟨e, hbe⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨hrvAll, sp, hq0, hq1, hbS⟩ := (hInv.sess mId).beaverEImp e hbe
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbS
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  have ⟨hm, hbd⟩ := (hInv.sess mId).reqInB 1 sp hqF1
  have ⟨hidA, _, _, hidV⟩ := mulSpec_bounds hbd
  cases hv : (sF.hcomAnd.hcom.bank 1).bits sp.idV with
  | some _ =>
    exact bh_outer_noop hInv .ack rfl
      (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, simEval_queryCommit, bne,
        backdoor_queryCommit_beq_isSome, hv, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, simEval_pure])
      (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
        Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_some, Bool.false_eq_true,
        realOuterEval_pure])
  | none =>
    have hqD := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
      (linD_not_user (cap κ) κ mId sp.idA)
    have hqV : ((sF.hcomAnd.stepBackdoor (.hcom ⟨1, .queryCommit sp.idV⟩)).1 !=
        some (.committed sp.idV)) = true := by simp [bne, backdoor_queryCommit_beq_isSome, hv]
    rcases queryOpen_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA) with hod | hod | ⟨d, hod⟩
    · exact bh_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, simEval_queryCommit, hqV,
          hod, simEval_pure])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none, hqD, hod, realOuterEval_pure])
    · exact bh_p1_abort hm hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, simEval_queryCommit, hqV,
          hod])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none, hqD, hod, realOuterEval_pure])
    · have hbd := hInv.openTag.openD mId sp.idA d hm hidA (queryOpen_eq_openedLin_imp hod)
      obtain ⟨_, _, sp', hq0', _, haS⟩ := (hInv.sess mId).beaverDImp d hbd
      cases Option.some.inj (hq0'.symm.trans hq0)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haS
      refine bhStepOk_commitOut 1 h0 h1 hInv hq0 ha hb hbd hbe (by simpa using hv) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, simEval_queryCommit, hqV,
          hod, h0, bhCommitOutS, Fin.reduceEq])
        (fun ω => ?_) (fun sF1 uI vI hInv1 hhcom hsh1 hvRel ω => ?_)
      · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h0, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hbe, hv, Option.isNone_none, hqD, hod,
          realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure]
        obtain ⟨hpc, hpv⟩ := bh_p1XorCV_eq (hInv.sess mId) hrvAll ω
        dsimp only [mkP1] at hpc hpv
        rw [hpc, hpv, bh_v_eq_u_xor_ab hm hq0 hq1 ha hb hbd hbe ω]
        rfl
      · refine splitHCom_linCheckV_spec (extCap := cap κ + cap κ * mulSlotStride κ) h1
          (bhEff sS sF1 ω) d (if (1 : Fin 2) = 0 then uI else vI) hidV
          (fun k hk => ((hInv1.sess mId).recvVSlotV hm k hk 0 (Nat.succ_pos _)).trans (hrvAll k hk))
          (fun k hk => ((hInv1.sess mId).recvVSlotC hm k hk).trans (hrvAll k hk)) ?_
        simp only [bhEff, Fin.reduceEq, ↓reduceIte]
        rw [bh_v_eq_u_xor_ab hm hq0 hq1 (hhcom ▸ ha) (hhcom ▸ hb) hbd hbe ω,
          bh_xor_u0_of_shares hm hsh1 hbd hbe ω, hvRel]
        cases uI <;> cases (d && e) <;> cases (e && bhEffR sS sF1 ω mId) <;> cases (a && b) <;> rfl

/-! ### 9. `finish1` and 10. `abortParty _ 1` -/

/-- Both-honest outer `finish1` step lemma (`1 ∈ C` collapses cleanly without `0 ∉ C`). -/
theorem bh_step_finish1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.finish1 mId)))) sS sF :=
  bh_p1_ready hInv rfl (fun _ => rfl) fun h1 hg hr => by
  dsimp only [p1Guard, p1Ready] at hg hr
  have ⟨⟨hm, hosN⟩, hab⟩ : (mId < cap κ ∧ (sS.hyb.p1.outShare mId).isNone = true) ∧
      sS.hyb.p1.aborted mId = false := by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg
  obtain ⟨vSim, hbv⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨sp, uI, vI, hq1, hsh, hbitV, hocV⟩ := (hInv.sess mId).beaverVImp hr
  obtain ⟨_, _, _, _, e, hq0, hq1', _, _, _, hbe, _⟩ := (hInv.sess mId).sharesImp uI vI hsh
  cases Option.some.inj (hq1'.symm.trans hq1)
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  have hqD := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
    (linD_not_user (cap κ) κ mId sp.idA)
  have hqU := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
    (linCheckU_not_user (cap κ) κ mId sp.idU e)
  rcases queryOpen_pair_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA)
      (linCheckU (cap κ) κ mId sp.idU e) with ⟨d, w, hod, hou⟩ | hab' | hwt
  · by_cases hw : (w == (d && e)) = true
    · obtain ⟨_, _, _, hq0', hsh2, hbitU, hocU⟩ := (hInv.sess mId).beaverUImp
        (hInv.openTag.openCheckU mId sp.idU e w hm (mulSpec_bounds
          ((hInv.sess mId).reqInB 1 sp hqF1).2).2.2.1 (queryOpen_eq_openedLin_imp hou))
      cases Option.some.inj (hq0'.symm.trans hq0)
      rcases Prod.mk.inj (Option.some.inj (hsh2.symm.trans hsh)) with ⟨rfl, rfl⟩
      refine bhStepOk_finish 1 mId hInv hsh vSim rfl ?_ fun ω => ?_
      · simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou, hw,
          simEval_qIdealBack_bind, stepBackdoor_deliverMul_eq (hInv.capF_eq.symm ▸ hm)
            (((hInv.sess mId).ab1 hm hosN).symm.trans hab) ((hInv.sess mId).p0ReqSub sp hq0) hsh
            (Or.inr hocU) (Or.inr hocV) hbitU hbitV, ProbComp.eval_pure, PMF.pure_bind,
          simEval_pure]
        rfl
      · have ⟨_, hhcom, hreq, hshF, _, _⟩ := deliverF_fields sF mId 1
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hbe, hbv, hsh, Option.map_some, Option.getD_some,
          hqD, hqU, hod, hou, hw, realOuterEval_pure, hhcom]
        refine congrArg (fun p => PMF.pure (Sum.inr (Sum.inl MulNetR.ack), (p, _)))
          (congrArg₂ HComMulHybridState.mk
            (by by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, bhDeliverS, mkP0, hhcom, hreq, hshF])
            (by simpa only [Fin.reduceEq, ↓reduceIte, mkP1, hhcom] using
              congrArg HComMulHybridState.p1 (bh_mkP_deliverF 1 hsh vSim (bhEff sS sF ω))))
    · exact bh_p1_abort hm hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
        (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou, eq_false hw])
        (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
          Option.isNone_map, hg, hqF1, hbe, hbv, hsh, Option.map_some, Option.getD_some,
          hqD, hqU, hod, hou, eq_false hw, realOuterEval_pure])
  · exact bh_p1_abort hm hInv sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
      (by rcases hab' with ⟨hod, hou⟩ | ⟨hod, hou⟩ | ⟨_, hod, hou⟩ | ⟨hod, hou⟩ | ⟨_, hod, hou⟩ <;>
            simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou])
      fun _ => by
        rcases hab' with ⟨hod, hou⟩ | ⟨hod, hou⟩ | ⟨_, hod, hou⟩ | ⟨hod, hou⟩ | ⟨_, hod, hou⟩ <;>
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF1, hbe, hbv, hsh, Option.map_some, Option.getD_some,
            hqD, hqU, hod, hou, realOuterEval_pure]
  · exact bh_outer_noop hInv .ack rfl
      (by rcases hwt with ⟨hod, hou⟩ | ⟨_, hod, hou⟩ | ⟨_, hod, hou⟩ <;>
            simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hq1, hbe, hbv, hod, hou, simEval_pure])
      fun _ => by
        rcases hwt with ⟨hod, hou⟩ | ⟨_, hod, hou⟩ | ⟨_, hod, hou⟩ <;>
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
            Option.isNone_map, hg, hqF1, hbe, hbv, hsh, Option.map_some, Option.getD_some,
            hqD, hqU, hod, hou, realOuterEval_pure]

/-- Both-honest outer `abortParty _ 1` step lemma (`1 ∈ C` collapses cleanly without `0 ∉ C`). -/
theorem bh_step_abort1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.outer (.abortParty mId 1)))) sS sF :=
  bh_p1_guard hInv rfl (fun _ => rfl) fun h1 hg => by
  dsimp only [p1Guard] at hg
  exact bh_p1_abort (by simpa [Bool.and_eq_true] using hg : mId < cap κ ∧ _).1 hInv
    sS.hyb.p1.check1Ok sS.hyb.p1.check2Ok (fun _ _ h => h) rfl
    (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg])
    (fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
      Option.isNone_map, hg, realOuterEval_pure])

end Cslib.Crypto.Protocols.UC
