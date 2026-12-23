/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Mid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Chal2
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Tactic.SuppCases

/-!
# Corrupt-Party-`1` Beaver Steps and Main Security Bound (`hComMulProtocol`)

Completes the `0 ∉ C ∧ 1 ∈ C` simulation proof by establishing `C1Step` for `verifyChal2`,
`openD`, `commitU`, `finish0`, and `abortParty _ 0`, and combines all transitions into
`closeTo_exec_hComMul_corrupt1` with concrete statistical error
`(cap κ : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_exec_hComMul_corrupt1`: statistical closeness of
  `hComMulProtocol cap` and `fHComMul cap` (with `hComMulSim cap`) for `0 ∉ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Shared `setOpened` and abort helpers -/

private theorem c1Eff_congr_R {c κ : ℕ} {sS₁ sS₂ : HComMulSimState} {sF : HComMulState}
    {ω₁ ω₂ : C1CoinSpace c κ}
    (hR : ∀ m, c1EffR c κ sS₁ sF ω₁ m = c1EffR c κ sS₂ sF ω₂ m)
    (hdel : ∀ m < c, ∀ j < mulCheckReps κ, c1OTDeliv sS₁ m j = c1OTDeliv sS₂ m j)
    (hcd1 : sS₁.chal1Data = sS₂.chal1Data) (hcd2 : sS₁.chal2Data = sS₂.chal2Data)
    (hsnd : ∀ m, (ω₁ m).2 = (ω₂ m).2) :
    c1Eff c κ sS₁ sF ω₁ = c1Eff c κ sS₂ sF ω₂ :=
  c1Eff_congr_of_fields hR hdel
    (fun m _ j _ => congrFun (congrFun hcd1 m) j) (fun m _ j _ => congrFun (congrFun hcd2 m) j)
    fun m j => by
      have h := congrFun (hsnd m) j
      exact ⟨Or.inr (congrArg _ h), Or.inr (congrArg _ h), Or.inr (congrArg _ h),
        Or.inr (Or.inr (congrArg _ h)), Or.inr (Or.inr (congrArg _ h))⟩

private theorem c1_inv_setOpened0 {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF sF' : HComMulState} {p0' : MulP0State}
    {ids : List ℕ} {val : Bool}
    (hInv : C1Inv c κ C (sS, sF)) (hcor : sF'.corrupt = C)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C (sS.hcom.setOpened 0 ids val) sF'.hcomAnd)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits)
    (hreqEq : p0'.req = sS.hyb.p0.req)
    (hrbEq : p0'.rBit = sS.hyb.p0.rBit)
    (hodEq : p0'.otData = sS.hyb.p0.otData)
    (hothP0 : ∀ m, m ≠ mId → P0SameAt sS
      { sS with hyb := { sS.hyb with p0 := p0' }, hcom := sS.hcom.setOpened 0 ids val } m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hself : (sS.hcom.setOpened 0 ids val).hcom.bank 1 = sS.hcom.hcom.bank 1 →
      C1SessInv c κ { sS with hcom := sS.hcom.setOpened 0 ids val }
        { sF with hcomAnd := sF'.hcomAnd } mId →
      C1SessInv c κ { sS with
        hyb := { sS.hyb with p0 := p0' }
        hcom := sS.hcom.setOpened 0 ids val } sF' mId) :
    C1Inv c κ C ({ sS with
      hyb := { sS.hyb with p0 := p0' }
      hcom := sS.hcom.setOpened 0 ids val }, sF') := by
  have hb0 : ((sS.hcom.setOpened 0 ids val).hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits := by
    simp [setOpened_bank_self]
  have hb1 : (sS.hcom.setOpened 0 ids val).hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    setOpened_bank_other sS.hcom 0 _ _
  exact hInv.updateAt mId hcor hH'
    ⟨hInv.ot.msgLen, fun s hs => hreqEq ▸ hodEq ▸ hInv.ot.sendImp s hs, hInv.ot.delivImp⟩
    (fun id hge hid => hrbEq ▸ hodEq ▸ hInv.bank0Supp id hge (hb0 ▸ hid))
    (hb0 ▸ OptExt.refl _) (hb1 ▸ OptExt.refl _) hb0F hothP0 hothSl
    (fun _ _ _ => by simp only [c1OTDeliv, hreqEq])
    (hself hb1 ((hInv.sess mId).frame
      (sS' := { sS with hcom := sS.hcom.setOpened 0 ids val })
      (sF' := { sF with hcomAnd := sF'.hcomAnd })
      {} rfl (fun _ => rfl) (hb0 ▸ OptExt.refl _) (hb1 ▸ OptExt.refl _) hb0F))

private abbrev c1AbortP0State (mId : ℕ) (sS : HComMulSimState) : HComMulSimState :=
  { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
    aborted := Function.update sS.hyb.p0.aborted mId true } } }

private theorem c1_step_p0_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hdF : (sF.mulSlots mId).delivered 0 = false)
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS)
    (hsim : simEval cap κ C simOutTag (hComMulSimNetP0 (cap κ) κ C q sS) sF =
      simEval cap κ C simOutTag
        (qIdealBack (.abortMul mId 0) >>= fun _ => pure (.ack, c1AbortP0State mId sS)) sF)
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q t.1) t.2 =
        PMF.pure (.inr (.inl .ack),
          (⟨{ mkP0 κ sS.hyb.p0 sF (c1Eff (cap κ) κ sS sF ω) with
              aborted := Function.update sS.hyb.p0.aborted mId true }, sS.hyb.p1⟩, t.2))) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  refine c1Step_det (r := .inr (.inl .ack))
    (s' := ({ sS with hyb := { sS.hyb with p0 :=
      { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } },
      sF.markAbort mId 0))
    ((closeEval_sim_outer cap κ C q sS sF hq).trans
      (hsim.trans (simEval_abortMul_markAbort (hm.trans_eq (hInv.hcom.capF 0).symm) hdF _)))
    (fun ω => ?_) (hInv.abort0 mId) le_rfl
  refine (closeEval_real_outer cap κ C q _).trans ((hreal ω).trans ?_)
  have hab' := c1_mkReal_abort0 (c := cap κ) (κ := κ) h0 h1 sS sF mId (c1Eff (cap κ) κ sS sF ω)
  simp only [mkRealState, h0, h1, ↓reduceIte, mkP0] at hab' ⊢
  exact congrArg PMF.pure (Prod.ext rfl hab'.symm)

private def c1P0Guard (c κ : ℕ) (q : MulNetQ) (p0 : MulP0State) : Bool :=
  let K := mulCheckReps κ
  match q with
  | .verifyChal2 mId j =>
    decide (mId < c) && decide (j < K) && (p0.sessOk mId j).isNone && !p0.aborted mId
  | .openD mId =>
    decide (mId < c) && (p0.beaverD mId).isNone && !p0.aborted mId &&
      allNat (fun j => p0.sessOk mId j == some true) K
  | .commitU mId => decide (mId < c) && (p0.beaverU mId).isNone && !p0.aborted mId
  | .finish0 mId => decide (mId < c) && (p0.outShare mId).isNone && !p0.aborted mId
  | .abortParty mId _ => decide (mId < c) && (p0.outShare mId).isNone
  | _ => false

private theorem c1_p0_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hq5 : (∃ m j, q = .verifyChal2 m j) ∨ (∃ m, q = .openD m) ∨ (∃ m, q = .commitU m) ∨
      (∃ m, q = .finish0 m) ∨ (∃ m, q = .abortParty m 0))
    (htrue : c1P0Guard (cap κ) κ q sS.hyb.p0 = true →
      C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  cases hg : c1P0Guard (cap κ) κ q sS.hyb.p0
  · dsimp only [c1P0Guard] at hg
    rcases hq5 with ⟨m, j, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      exact budgetedKernelStep_outer_noop_pure (prog := hComMulSimNetP0 ..) hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, Bool.false_eq_true]
  · exact htrue hg

/-! ### Action 5: `verifyChal2` -/

private theorem c1_verifyChal2_realEval {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {mId j : ℕ}
    {sS : HComMulSimState} {sF : HComMulState}
    (hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      (sS.hyb.p0.sessOk mId j).isNone && !sS.hyb.p0.aborted mId) = true)
    {rSim : Bool} (hrb : sS.hyb.p0.rBit mId = some rSim)
    {odSim : List Bool × List Bool} (hod : sS.hyb.p0.otData mId j = some odSim)
    {es ys as : List Bool} (hc2S : sS.hyb.p0.chal2 mId j = some es)
    (ω : C1CoinSpace (cap κ) κ)
    (hvb : verifyB2Pure (cap κ) κ mId j
        ((c1Eff (cap κ) κ sS sF ω).r mId) ((c1Eff (cap κ) κ sS sF ω).rList κ mId j)
        ((c1Eff (cap κ) κ sS sF ω).uList κ mId j) es (mulCheckReps κ)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c1Eff (cap κ) κ sS sF ω).aux (cap κ) κ)) =
      verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom) :
    Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.verifyChal2 mId j))))).run
          (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
    let rs := mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)
    let p0' := match verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom with
      | .waiting => rs.1.p0
      | .passed _ =>
        { rs.1.p0 with
          sessOk := Function.update rs.1.p0.sessOk mId
            (Function.update (rs.1.p0.sessOk mId) j (some true)) }
      | .failed =>
        { rs.1.p0 with
          sessOk := Function.update rs.1.p0.sessOk mId
            (Function.update (rs.1.p0.sessOk mId) j (some false))
          aborted := Function.update rs.1.p0.aborted mId true }
    PMF.pure (.inr (.inl .ack), (⟨p0', rs.1.p1⟩, rs.2)) := by
  rw [closeEval_real_outer]
  simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
    hg, hrb, hod, hc2S, Option.map_some,
    realOuterEval_bind_of_pure (runFrom_eager_verifyB2 h0 _ _ _ _ _ _ _ _ _ _), hvb]
  cases verifyB2SimPure (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom <;>
    exact realOuterEval_pure _ _ _

private theorem c1_setSessOk_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {ok : Bool}
    (hInv : C1Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hokN : sS.hyb.p0.sessOk mId j = none)
    (hok : ok = true → (sS.chal2Data mId j).isSome = true ∧
      ∃ c' vs, c1OTDeliv sS mId j = some (c', vs) ∧
        c' = c1BitC c κ sS.hcom mId j ∧ vs.getD 0 false = c1BitV c κ sS.hcom mId j 0) :
    C1Inv c κ C ({ sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      sessOk := Function.update sS.hyb.p0.sessOk mId
        (Function.update (sS.hyb.p0.sessOk mId) j (some ok)) } } }, sF) :=
  hInv.updateP0 mId hInv.corruptEq rfl rfl rfl rfl rfl rfl
    (fun _ hmm => { sessOk := Function.update_of_ne hmm _ _ }) (fun _ _ => rfl)
    { hInv.sess mId with
      sessOkImp := fun k hk => by
        by_cases hkj : k = j
        · subst hkj
          exact hok (by simpa using hk)
        · exact (hInv.sess mId).sessOkImp k (by simpa [hkj] using hk)
      beaverDImp := fun d hd => absurd ((allNat_eq_true_iff _ _).mp
        ((hInv.sess mId).beaverDImp d hd).1 j hj) (by simp [hokN]) }

private theorem c1_step_verifyChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.verifyChal2 mId j)))) (sS, sF) :=
  c1_p0_guard h0 hInv (.inl ⟨mId, j, rfl⟩) fun hg => by
    let K := mulCheckReps κ
    dsimp only [c1P0Guard] at hg
    have ⟨⟨⟨hm, hj⟩, hokN⟩, _⟩ : ((mId < cap κ ∧ j < K) ∧ sS.hyb.p0.sessOk mId j = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    cases hcd2 : sS.chal2Data mId j with
    | none =>
      have hc2N : sS.hyb.p0.chal2 mId j = none := by simpa [hcd2] using hs.chal2Eq j
      refine budgetedKernelStep_outer_noop_pure (prog := hComMulSimNetP0 ..) hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, hg, hcd2, ↓reduceIte]) fun _ => ?_
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2N]
      cases sS.hyb.p0.rBit mId <;> cases sS.hyb.p0.otData mId j <;> rfl
    | some d =>
      rcases d with ⟨es, ys, as⟩
      have hc2S : sS.hyb.p0.chal2 mId j = some es := by simpa [hcd2] using hs.chal2Eq j
      obtain ⟨hodS, _, _, _, hgood⟩ := hs.chal2Imp j es ys as hcd2
      rcases Option.isSome_iff_exists.mp hodS with ⟨odSim, hod⟩
      rcases Option.isSome_iff_exists.mp (hs.otDataImp j hodS).2.1 with ⟨rSim, hrb⟩
      have hvbEq (ω) : verifyB2Pure (cap κ) κ mId j
          ((c1Eff (cap κ) κ sS sF ω).r mId) ((c1Eff (cap κ) κ sS sF ω).rList κ mId j)
          ((c1Eff (cap κ) κ sS sF ω).uList κ mId j) es K
          (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
            ((c1Eff (cap κ) κ sS sF ω).aux (cap κ) κ)) =
          verifyB2SimPure (cap κ) κ mId j es ys as K sS.hcom := by
        set ef := c1Eff (cap κ) κ sS sF ω
        exact (verifyB2Pure_eq_verifyB2SimPure
          (fun t ht => by
            rw [ef.rList_getD κ mId j (by omega)]
            simp only [ef, c1Eff, c1EffMR, hm, hj, Nat.not_lt.mpr (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, show t < mulCheckReps κ from ht, ↓reduceDIte, hcd2, K,
              Bool.xor_assoc, Bool.xor_self, Bool.xor_false])
          (fun t ht => by
            rw [ef.uList_getD κ mId j
                (Nat.add_lt_add_right (by omega : mulCheckReps κ + t < 2 * mulCheckReps κ) 1),
              ef.uList_getD κ mId j (Nat.zero_lt_succ _)]
            simp only [ef, c1Eff, c1EffMU, hm, hj,
              show ¬mulCheckReps κ + t < mulCheckReps κ by omega,
              Nat.add_sub_cancel_left, show t < mulCheckReps κ from ht, ↓reduceDIte, hcd2, K,
              Bool.xor_assoc, Bool.xor_self, Bool.xor_false])).trans
          (splitHCom_verifyB2Sim_aux hInv.hcom (ef.aux (cap κ) κ) κ mId j es ys as K)
      cases hres : verifyB2SimPure (cap κ) κ mId j es ys as K sS.hcom with
      | waiting =>
        exact c1Step_noop (r := .inr (.inl .ack)) hInv
          (closeEval_sim_outer_pure rfl
            (by simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]))
          fun ω => (c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)).trans
            (by
              dsimp only [K] at hres
              simp only [hres]
              rfl)
      | passed _ =>
        exact c1Step_det (r := .inr (.inl .ack))
          (s' := ({ sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            sessOk := Function.update sS.hyb.p0.sessOk mId
              (Function.update (sS.hyb.p0.sessOk mId) j (some true)) } } }, sF))
          (closeEval_sim_outer_pure rfl
            (by simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]))
          (fun ω => (c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)).trans
            (by
              dsimp only [K] at hres
              simp only [hres, mkRealState, h0, h1, ↓reduceIte, mkP0]
              rfl))
          (c1_setSessOk_inv hInv hj hokN fun _ => ⟨by simp [hcd2],
            hgood.resolve_left fun ⟨t, ht, hne⟩ => hne <| by
              simpa only [xorBits_linB2, c1BitV, c1BitC] using
                (hInv.hcom.corruptOpenSound 1 h1 _ _
                  (verifyB2SimPure_passed_imp hres t ht)).2.symm⟩)
          le_rfl
      | failed =>
        refine c1Step_det (r := .inr (.inl .ack))
          (s' := ({ sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            sessOk := Function.update sS.hyb.p0.sessOk mId
              (Function.update (sS.hyb.p0.sessOk mId) j (some false))
            aborted := Function.update sS.hyb.p0.aborted mId true } } }, sF.markAbort mId 0))
          ((closeEval_sim_outer cap κ C _ sS sF
              (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl).trans (by
            simp only [hComMulSimNetP0, h0, hg, hcd2, hres, ↓reduceIte, K]
            exact simEval_abortMul_markAbort (hm.trans_eq (hInv.hcom.capF 0).symm)
              (hs.deliv_false_of_sessOk_none hj hokN) _))
          (fun ω => (c1_verifyChal2_realEval h0 h1 hg hrb hod hc2S ω (hvbEq ω)).trans ?_)
          (c1_setSessOk_inv (ok := false) (hInv.abort0 mId) hj hokN fun h => nomatch h) le_rfl
        have hab' := c1_mkReal_abort0 (c := cap κ) (κ := κ) h0 h1
          { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
              sessOk := Function.update sS.hyb.p0.sessOk mId
                (Function.update (sS.hyb.p0.sessOk mId) j (some false)) } } }
          sF mId (c1Eff (cap κ) κ sS sF ω)
        simp only [mkRealState, h0, h1, ↓reduceIte, mkP0, K, hres] at hab' ⊢
        exact congrArg PMF.pure (Prod.ext rfl hab'.symm)

/-! ### Action 6: `openD` -/

private theorem c1_step_openD {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.openD mId)))) (sS, sF) :=
  c1_p0_guard h0 hInv (.inr (.inl ⟨mId, rfl⟩)) fun hg => by
    dsimp only [c1P0Guard] at hg
    have ⟨⟨⟨hm, hbdN⟩, _⟩, hallOk⟩ :
        ((mId < cap κ ∧ sS.hyb.p0.beaverD mId = none) ∧ sS.hyb.p0.aborted mId = false) ∧
          allNat (fun j => sS.hyb.p0.sessOk mId j == some true) (mulCheckReps κ) = true := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    rcases Option.isSome_iff_exists.mp
      (hs.sessOkImp 0 (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk 0 (Nat.succ_pos κ)))).1
      with ⟨⟨e0, y0, a0⟩, hcd0⟩
    have hrbS := (hs.otDataImp 0 (hs.chal2Imp 0 e0 y0 a0 hcd0).1).2.1
    rcases Option.isSome_iff_exists.mp hrbS with ⟨rSim, hrb⟩
    obtain ⟨_, hreqIS, hRS⟩ := hs.rBitImp hrbS
    rcases Option.isSome_iff_exists.mp hreqIS with ⟨sp, hreqS⟩
    have hreqF := hs.reqSim sp hreqS
    have hidA : sp.idA < cap κ := (mulSpec_bounds (hs.req0Bounds sp hreqF).2).1
    cases ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA with
    | none =>
      exact budgetedKernelStep_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, ↓reduceIte, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, ha, Option.isSome_none, Bool.false_eq_true,
          simEval_pure])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          hg, hreqF, hrb, Option.map_some, ha, realOuterEval_pure]
    | some a =>
      let sS' (d : Bool) : HComMulSimState := { sS with
        hyb := { sS.hyb with p0 :=
          { sS.hyb.p0 with beaverD := Function.update sS.hyb.p0.beaverD mId (some d) } }
        hcom := sS.hcom.setOpened 0 (linD (cap κ) κ mId sp.idA) d }
      let L := c1LensR (cap κ) κ ⟨mId, hm⟩
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.openD mId))))).run (sS, sF)) =
          unifBool.eval.bind fun d => PMF.pure (.inr (.inl .ack), (sS' d, sF)) :=
        (closeEval_sim_outer cap κ C _ sS sF
            (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl).trans (by
          simp only [hComMulSimNetP0, h0, hg, hreqS, hrb, ↓reduceIte, simEval_queryCommit,
            backdoor_queryCommit_beq_isSome, ha, Option.isSome_some, simEval_sample_bind]
          exact congrArg (PMF.bind unifBool.eval) (funext fun _ => simEval_pure simOutTag _ _))
      have heffMatch (ω) : c1Eff (cap κ) κ (sS' (L.get ω ^^ a)) sF ω = c1Eff (cap κ) κ sS sF ω :=
        c1Eff_congr_R (fun m => by
          by_cases hmm : m = mId <;>
            simp [hmm, c1EffR, hm, sS', hreqS, ha, hbdN, L])
          (fun _ _ _ _ => rfl) rfl rfl (fun _ => rfl)
      have heffIndep d ω x :
          c1Eff (cap κ) κ (sS' d) sF (L.set ω x) = c1Eff (cap κ) κ (sS' d) sF ω :=
        c1Eff_congr_R (fun m => by
          by_cases hm' : m < cap κ
          · by_cases hmm : m = mId
            · simp [hmm, c1EffR, hm, sS', hreqS]
            · simp only [c1EffR, hm', ↓reduceDIte, c1LensR_get, L,
                c1LensR_set_fst_ne (m := ⟨mId, hm⟩) (m' := ⟨m, hm'⟩)
                  (mt (congrArg Fin.val) hmm) ω x]
          · simp [c1EffR, hm']) (fun _ _ _ _ => rfl) rfl rfl (c1LensR_set_snd ⟨mId, hm⟩ ω x)
      refine budgetedKernelStep_of_exact_eq
        (mkKernel_step_expose_xor_unifBool L (fun _ => a) (fun _ _ => rfl) hsim (fun ω => ?_)
          fun d ω x => heffIndep d ω x) hsim fun y hy => ?_
      · set ef := c1Eff (cap κ) κ sS sF ω
        have hRv : ef.r mId = L.get ω := by simp [ef, c1Eff, c1EffR, hm, hbdN, L]
        rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0, hg,
          hreqF, hrb, Option.map_some, ha,
          realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
        let bank0 := (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          (ef.aux (cap κ) κ)).hcom.bank 0
        have hbR : bank0.bits (slotR (cap κ) κ mId) = some (L.get ω) := by
          simp [bank0, splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hRS,
            MulEff.aux, decodeAuxBit0_slotR, hRv]
        have hbA : bank0.bits sp.idA = some a := by
          simp [bank0, splitHCom_bits_user_honest h0 hidA, ha]
        dsimp only [bank0] at hbR hbA
        rw [stepInput_openLin_eq_setOpened (val := L.get ω ^^ a)
            (by simp [allCommitted_eq_true_iff, linD, hbR, hbA])
            (by simp [xorBits_linD, hbR, hbA]),
          splitHCom_setOpened_aux _ _ _ (linD_not_user _ _ _ _), heffMatch ω, hRv,
          Bool.xor_comm a (L.get ω)]
      · supp_cases hy with ⟨d, _, hy⟩
        subst hy
        exact ⟨c1_inv_setOpened0 hInv hInv.corruptEq (hInv.hcom.setOpenedS_honest h0 _ _)
          (OptExt.refl _) rfl rfl rfl (fun _ hmm => { beaverD := Function.update_of_ne hmm _ _ })
          (fun _ _ => rfl) fun _ hfr => { hfr with
            beaverDImp := fun _ _ => ⟨hallOk, hrbS, fun _ h' =>
              Option.some.inj (hreqS.symm.trans h') ▸ by simp [ha]⟩
            beaverUSome := fun hu =>
              let ⟨_, _, _, _, _, hd, _⟩ := hs.beaverUSome hu
              by simp [hbdN] at hd }, le_rfl⟩

/-! ### Action 7: `commitU` -/

private theorem c1_beaver_share_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {d a b e : Bool}
    (hInv : C1Inv c κ C (sS, sF)) (hm : mId < c) (hreqS : sS.hyb.p0.req mId = some sp)
    (hbd : sS.hyb.p0.beaverD mId = some d) (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (he : e = (xorRange (fun k => c1BitC c κ sS.hcom mId k) (mulCheckReps κ) ^^ b))
    (ω : C1CoinSpace c κ) :
    let ef := c1Eff c κ sS sF ω
    ((xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) ^^ (e && ef.r mId)) ^^ (d && e)) =
      (c1ExtractV c κ sS.hcom mId d ^^ (a && b)) := by
  dsimp only
  have hs : C1SessInv c κ sS sF mId := hInv.sess mId
  have hallOk := (hs.beaverDImp d hbd).1
  set R0 := c1EffR c κ sS sF ω mId
  set U0 := xorRange (fun k => c1EffU0 c κ sS sF ω mId k) (mulCheckReps κ)
  set C1 := xorRange (fun k => c1BitC c κ sS.hcom mId k) (mulCheckReps κ)
  set V1 := xorRange (fun k => c1BitV c κ sS.hcom mId k 0) (mulCheckReps κ)
  have hcorr : (U0 ^^ V1) = (R0 && C1) := by
    rw [← xorRange_xor, ← xorRange_and_left]
    refine xorRange_congr fun k hk => ?_
    have hok := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk k hk)
    rcases (hs.sessOkImp k hok).2 with ⟨c', vs, hdel, hcEq, hvEq⟩
    have hu : c1EffU0 c κ sS sF ω mId k = (vs.getD 0 false ^^ (c' && R0)) := by
      simp [c1EffU0, hm, hk, hdel, R0]
    rw [hu, hcEq, hvEq]
    cases c1BitV c κ sS.hcom mId k 0 <;> cases c1BitC c κ sS.hcom mId k <;> cases R0 <;> rfl
  have hdEq : d = (a ^^ R0) := by
    have hRv : R0 = (d ^^ a) := by simp [R0, c1EffR, hm, hbd, hreqS, ha]
    rw [hRv, Bool.xor_comm a (d ^^ a), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have heEq : e = (b ^^ C1) := he.trans (Bool.xor_comm C1 b)
  have hbc := beaver_complete (a := a) (b := b) hcorr
  dsimp only at hbc
  rw [← hdEq, ← heEq] at hbc
  change (((U0 ^^ (e && R0)) ^^ (d && e)) = ((V1 ^^ (d && C1)) ^^ (a && b)))
  rw [← hbc, Bool.xor_comm (V1 ^^ _), Bool.xor_assoc _ (V1 ^^ _), Bool.xor_self, Bool.xor_false]

private theorem c1_splitHCom_openLin_checkU {c extCap κ mId idU : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {hS hF : HComAndState} (ef : MulEff) (d e uStar : Bool)
    (hidU : idU < c)
    (hU : ∀ k < mulCheckReps κ, ((hS.hcom.bank 0).bits (slotMaskU c κ mId k 0)).isSome = true)
    (hR : ((hS.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hu : ((xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) ^^ (e && ef.r mId)) ^^
      (d && e)) = uStar) :
    ((splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)).stepInput 0
        (.openLin (linCheckU c κ mId idU e))).2 =
      (splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)).setOpened 0
        (linCheckU c κ mId idU e) (d && e) := by
  set hMid := splitHCom c extCap C hS (hF.setBit 0 idU uStar) (ef.aux c κ)
  refine stepInput_openLin_eq_setOpened ?_ ?_
  · rw [allCommitted_eq_true_iff]
    intro id hid
    simp only [linCheckU, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hid
    rcases hid with (⟨k, hk, rfl⟩ | hmem) | rfl
    · rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hU k hk)]
      rfl
    · cases e <;> simp only [↓reduceIte, Bool.false_eq_true, List.not_mem_nil,
        List.mem_singleton] at hmem
      subst hmem
      rw [splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hR]
      rfl
    · rw [splitHCom_bits_user_honest h0 hidU, setBit_bank_self]
      simp
  · have hxU : xorRange (fun k => ((hMid.hcom.bank 0).bits
        (slotMaskU c κ mId k 0)).getD false) (mulCheckReps κ) =
        xorRange (fun k => ef.mU mId k 0) (mulCheckReps κ) :=
      xorRange_congr fun k hk => by
        rw [splitHCom_bits_aux_some h0 (c_le_slotMaskU _ _ _ _ _) (hU k hk), Option.getD_some]
        exact decodeAuxBit0_slotMaskU _ _ _ hk (by simp [mulOTLen]) ef.r ef.mR ef.mU
    rw [xorBits_linCheckU, splitHCom_bits_user_honest h0 hidU, setBit_bank_self,
      splitHCom_bits_aux_some h0 (c_le_slotR _ _ _) hR]
    simp only [Function.update_self, Option.getD_some, hxU, MulEff.aux, decodeAuxBit0_slotR]
    rw [← hu, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private def c1CommitUState (c κ mId idU : ℕ) (d e : Bool) (sS : HComMulSimState) :
    HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      beaverU := Function.update sS.hyb.p0.beaverU mId (some false) } }
    hcom := sS.hcom.setOpened 0 (linCheckU c κ mId idU e) (d && e) }

private theorem c1_p0_queryOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {q : MulNetQ} {mId : ℕ} (hm : mId < cap κ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hdF : (sF.mulSlots mId).delivered 0 = false) {ids : List ℕ} (hnu : ids.all (· < cap κ) = false)
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS)
    (kR : C1CoinSpace (cap κ) κ → Option HComAndOutput →
      ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState))
    (hreal : ∀ ω, hComMulNetHandle (cap κ) κ C q
      (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).1 =
      (qHComAnd 0 (.queryOpen ids) >>= kR ω))
    (hwaitS : (sS.hcom.stepInput 0 (.queryOpen ids)).1 = none →
      simEval cap κ C simOutTag (hComMulSimNetP0 (cap κ) κ C q sS) sF =
        PMF.pure (.inr (.inl .ack), (sS, sF)))
    (habS : (sS.hcom.stepInput 0 (.queryOpen ids)).1 = some .aborted →
      simEval cap κ C simOutTag (hComMulSimNetP0 (cap κ) κ C q sS) sF =
        simEval cap κ C simOutTag (qIdealBack (.abortMul mId 0) >>= fun _ =>
          pure (.ack, c1AbortP0State mId sS)) sF)
    (hopen : ∀ v, (sS.hcom.stepInput 0 (.queryOpen ids)).1 = some (.openedLin ids v) →
      (∀ ω, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
          (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).1)
          (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).2 =
        realOuterEval cap κ C (kR ω (some (.openedLin ids v)))
          (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).2) →
      C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF))
    (hwaitR : ∀ ω, kR ω none = pure (.ack,
      (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).1) := by
      intro _
      simp [mkRealState, mkP0, h0])
    (habR : ∀ ω, kR ω (some .aborted) = pure (.ack,
      (mkRealState (cap κ) κ C (c1AbortP0State mId sS) sF
        (c1Eff (cap κ) κ sS sF ω)).1) := by
      intro _
      simp [mkRealState, mkP0, c1AbortP0State, h0]) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  have hrealQ (ω) : realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).2 =
      realOuterEval cap κ C (kR ω (sS.hcom.stepInput 0 (.queryOpen ids)).1)
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)).2 :=
    (congrArg (realOuterEval cap κ C · _) (hreal ω)).trans
      (realOuterEval_queryOpen_aux h0 hInv.hcom hnu _ _ _)
  rcases queryOpen_cases sS.hcom 0 ids with ho | ho | ⟨v, ho⟩
  · exact budgetedKernelStep_outer_noop hInv .ack hq (hwaitS ho) fun ω => by
      dsimp only
      rw [hrealQ ω, ho, hwaitR ω, realOuterEval_pure]
  · exact c1_step_p0_abort h0 h1 hInv hm hdF hq (habS ho) fun ω => by
      dsimp only
      rw [hrealQ ω, ho, habR ω, realOuterEval_pure]
      simp [mkRealState, mkP0, h0, h1]
  · exact hopen v ho fun ω => by rw [hrealQ ω, ho]

private theorem c1_step_commitU {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.commitU mId)))) (sS, sF) :=
  c1_p0_guard h0 hInv (.inr (.inr (.inl ⟨mId, rfl⟩))) fun hg => by
    dsimp only [c1P0Guard] at hg
    have ⟨hm, hbuN⟩ := (by simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
      using hg : (mId < cap κ ∧ sS.hyb.p0.beaverU mId = none) ∧ _).1
    cases hbd : sS.hyb.p0.beaverD mId with
    | none =>
      exact budgetedKernelStep_outer_noop_pure (prog := hComMulSimNetP0 ..) hInv .ack rfl
        (by cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.rBit mId <;>
          simp [hComMulSimNetP0, h0, hg, hbd])
        fun _ => by cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.rBit mId <;>
          simp [hComMulNetHandle, hComMulNetP0, mkRealState, h0, mkP0, hg, hbd]
    | some d =>
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      obtain ⟨hallOk, hrbS, haIS⟩ := hs.beaverDImp d hbd
      obtain ⟨_, hreqS0, hRS⟩ := hs.rBitImp hrbS
      obtain ⟨⟨rSim, hrb⟩, sp, hreqS⟩ :=
        And.intro (Option.isSome_iff_exists.mp hrbS) (Option.isSome_iff_exists.mp hreqS0)
      have hreqF := hs.reqSim sp hreqS
      have ⟨_, hidB, hidU, _⟩ := mulSpec_bounds (hs.req0Bounds sp hreqF).2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (haIS sp hreqS)
      have hodAll k (hk : k < mulCheckReps κ) : (sS.hyb.p0.otData mId k).isSome = true :=
        let ⟨⟨e0, y0, a0⟩, hc⟩ := Option.isSome_iff_exists.mp
          (hs.sessOkImp k (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallOk k hk))).1
        (hs.chal2Imp k e0 y0 a0 hc).1
      cases hbitU : (sF.hcomAnd.hcom.bank 0).bits sp.idU with
      | some _ =>
        exact budgetedKernelStep_outer_noop (q := .commitU mId) hInv .ack rfl
          (by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, hrb, hbd,
            simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbitU,
            Option.isSome_some, Bool.not_true, Bool.false_eq_true, simEval_pure])
          fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, mkP0, h0,
            ↓reduceIte, Option.isNone_map, hg, hreqF, hrb, Option.map_some, hbd, hbitU,
            Option.isNone_some, Bool.false_eq_true, realOuterEval_pure]
      | none =>
        refine c1_p0_queryOpen (q := .commitU mId) h0 h1 hm hInv
          (hs.deliv_false_of_beaverU_none hbuN) (linE_not_user ..) rfl _
          (fun _ => by
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte,
              mkP0, Option.isNone_map, hg, hreqF, hrb, Option.map_some, hbd, hbitU,
              Option.isNone_none]
            rfl)
          (fun hoe => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, hrb, hbd,
            simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbitU, Option.isSome_none,
            Bool.not_false, hoe, simEval_pure])
          (fun hoe => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, hrb, hbd,
            simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbitU, Option.isSome_none,
            Bool.not_false, hoe, c1AbortP0State]) fun e hoe hrealO => ?_
        obtain ⟨hcomE, hxorE⟩ :=
          hInv.hcom.corruptOpenSound 1 h1 _ _ (queryOpen_eq_openedLin_imp hoe)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
          ((allCommitted_eq_true_iff _ _).mp hcomE sp.idB (by simp [linE]))
        obtain ⟨hr1N, hshN⟩ := hs.beaverUNone hbuN
        let vStar := c1ExtractV (cap κ) κ sS.hcom mId d
        let sF' := sF.corruptMulCommitF 1 0 mId sp (vStar ^^ (a && b)) vStar
        let sS' := c1CommitUState (cap κ) κ mId sp.idU d e sS
        have ⟨hcor', hhcom0, hreq', hsh', hoc', hdel', hab'⟩ :=
          corruptMulCommitF_fields sF 1 0 mId sp (vStar ^^ (a && b)) vStar
        have hhcom' : sF'.hcomAnd = sF.hcomAnd.setBit 0 sp.idU (vStar ^^ (a && b)) := by
          simpa using hhcom0
        have hb0FExt := hhcom' ▸ setBit_optExt (vStar ^^ (a && b)) hbitU 0
        refine c1Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_)
          (c1_inv_setOpened0 hInv (hcor'.trans hInv.corruptEq)
            ((hhcom' ▸ hInv.hcom.setBitF_honest h0 hidU _).setOpenedS_honest h0 _ _)
            hb0FExt rfl rfl rfl (fun _ hmm => { beaverU := Function.update_of_ne hmm _ _ })
            (fun _ hmm => corruptMulCommitF_slot_ne 1 0 sp _ vStar hmm) fun hb1Eq hfr =>
            { hfr with
              req0Bounds := by simpa [sF', hreq'] using hfr.req0Bounds,
              reqSim := by simpa [sF', hreq'] using hfr.reqSim,
              beaverUNone := fun h => by simp at h, outImp := fun _ => by simp,
              beaverUSome := fun _ => ⟨sp, d, vStar ^^ (a && b), vStar, hreqS, hbd,
                by simp [sF', hreq'], by simp [sF', hsh'],
                by simp [vStar, c1ExtractV, c1BitV, c1BitC, hb1Eq],
                by simp [sF', hhcom', HComAndState.setBit], by simp [sF', hoc']⟩,
              delivEq := hdel'.symm ▸ hfr.delivEq, abortEq := hab'.symm ▸ hfr.abortEq }) le_rfl
        · have hcap : sF.cap = cap κ := hInv.hcom.capF 0
          have hcm := simEval_corruptMulCommit (cap := cap) (κ := κ) (c := 1) (h := 0) (r := .ack)
            (sS' := sS') (advShare := vStar) h1 (by decide) hInv.corruptEq
            (hcap ▸ hm) (hcap ▸ (hs.req0Bounds sp hreqF).2)
            hr1N hreqF hshN ha ((hInv.hcom.corruptBits 1 h1 sp.idB hidB).symm.trans hb)
            (by simpa using hbitU)
          simp only [HComMulState.corruptMulShares, show (0 : Fin 2) ∉ sF.corrupt from
            hInv.corruptEq ▸ h0, ↓reduceIte] at hcm
          refine (closeEval_sim_outer cap κ C (.commitU mId) sS sF rfl).trans ?_
          simp only [hComMulSimNetP0, h0, h1, hg, hreqS, hrb, hbd, ↓reduceIte,
            simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbitU, Option.isSome_none,
            Bool.not_false, hoe]
          dsimp only [sS', c1CommitUState, sF', vStar, c1ExtractV, c1BitV, c1BitC] at hcm ⊢
          exact hcm
        · set ef := c1Eff (cap κ) κ sS sF ω
          dsimp only at hb
          have hbeav := c1_beaver_share_eq (b := b) hInv hm hreqS hbd ha
            (by simpa [xorBits_linE, hb, c1BitC] using hxorE.symm) ω
          have huEq : ((p0XorU (mkP0 κ sS.hyb.p0 sF ef) mId (mulCheckReps κ) ^^
              (e && ef.r mId)) ^^ (d && e)) = (vStar ^^ (a && b)) :=
            (congrArg (fun x => (x ^^ (e && ef.r mId)) ^^ (d && e))
              (xorRange_congr fun k hk => by
                obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp (hodAll k hk)
                simpa [mkP0, hv] using ef.uList_getD κ mId k (Nat.zero_lt_succ _))).trans hbeav
          dsimp only [mkP0] at huEq
          rw [closeEval_real_outer, hrealO ω,
            realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _),
            realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure, huEq]
          dsimp only [mkRealState]
          rw [splitHCom_commit_user_honest hInv.hcom.leCap (ef.aux (cap κ) κ) h0 hidU hbitU _,
            c1_splitHCom_openLin_checkU h0 ef d e _ hidU
              (fun k hk => (hs.otDataImp k (hodAll k hk)).2.2.2 0 (Nat.zero_lt_succ _)) hRS hbeav,
            splitHCom_setOpened_aux _ _ _ (linCheckU_not_user ..),
            hInv.eff_eq_of_same (sS' := sS') (sF' := sF') rfl rfl rfl rfl (fun _ _ => rfl)
              hb0FExt ω]
          dsimp only [mkP0, sS', c1CommitUState]
          simp only [h0, h1, ↓reduceIte, hhcom', HComAndState.setBit, Function.update_self, vStar]
          refine congrArg PMF.pure
            (Prod.ext rfl (Prod.ext (congrArg (HComMulHybridState.mk · _) ?_) rfl))
          congr 1 <;> exact funext fun m => by
            by_cases hmm : m = mId <;>
              simp [sF', vStar, hmm, hreq', hsh', corruptMulCommitF_slot_ne,
                Option.not_isSome_iff_eq_none.mp fun h => by simpa [hbuN] using hs.outImp h]

/-! ### Actions 8 & 9: `finish0` and `abortParty _ 0` -/

private theorem c1_step_finish0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.finish0 mId)))) (sS, sF) :=
  c1_p0_guard h0 hInv (.inr (.inr (.inr (.inl ⟨mId, rfl⟩)))) fun hg => by
    dsimp only [c1P0Guard] at hg
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    have ⟨⟨hm, hosN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p0.outShare mId = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hdF : (sF.mulSlots mId).delivered 0 = false := hs.delivEq.symm.trans (by simp [hosN])
    have habFF : (sF.mulSlots mId).aborted 0 = false := hs.abortEq.symm.trans habF
    cases hbu : sS.hyb.p0.beaverU mId with
    | none =>
      refine budgetedKernelStep_outer_noop_pure (prog := hComMulSimNetP0 ..) hInv .ack rfl
        (by cases sS.hyb.p0.req mId <;> cases sS.hyb.p0.beaverD mId <;>
          simp [hComMulSimNetP0, h0, hg, hbu])
        fun _ => by
          cases (sF.mulSlots mId).req 0 <;> cases sS.hyb.p0.beaverD mId <;>
            simp [hComMulNetHandle, hComMulNetP0, mkRealState, h0, mkP0, hg, hbu]
    | some uSim =>
      rcases hs.beaverUSome (by simp [hbu]) with
        ⟨sp, d, u, v, hreqS, hbd, _, hsh, hvEq, huF, hoc0⟩
      have hreqF := hs.reqSim sp hreqS
      have hidV := (mulSpec_bounds (hs.req0Bounds sp hreqF).2).2.2.2
      refine c1_p0_queryOpen (q := .finish0 mId) h0 h1 hm hInv hdF (linCheckV_not_user ..) rfl _
        (fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
            Option.isNone_map, hg, hreqF, hbd, hbu, Option.map_some]
          rfl)
        (fun hov => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, hbd, hbu, hov,
          simEval_pure])
        (fun hov => by simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, hbd, hbu, hov,
          c1AbortP0State])
        fun w hov hrealO => ?_
      cases w
      · obtain ⟨hcomV, hxorV⟩ :=
          hInv.hcom.corruptOpenSound 1 h1 _ _ (queryOpen_eq_openedLin_imp hov)
        rcases Option.isSome_iff_exists.mp
          ((allCommitted_eq_true_iff _ _).mp hcomV sp.idV (by simp [linCheckV])) with ⟨v0, hv0⟩
        have hv0Eq : v0 = v := by
          rw [xorBits_linCheckV, hv0, Option.getD_some] at hxorV
          rw [hvEq]
          dsimp only [c1ExtractV, c1BitV, c1BitC] at hxorV ⊢
          grind
        have hvF := (hInv.hcom.corruptBits 1 h1 sp.idV hidV).symm.trans (hv0Eq ▸ hv0)
        let sS' := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          outShare := Function.update sS.hyb.p0.outShare mId (some uSim) } } }
        let sF' := sF.deliverF mId 0
        obtain ⟨hcor, hhcom, hreqD, hshD, hocD, habD⟩ := deliverF_fields sF mId 0
        refine c1Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_)
          (hInv.updateP0 mId (hcor.trans hInv.corruptEq) rfl hhcom rfl rfl rfl rfl
            (fun _ hmm => { outShare := Function.update_of_ne hmm _ _ })
            (fun _ hmm => deliverF_slot_ne 0 hmm)
            { hs with
              req0Bounds := by simpa [sF', hreqD] using hs.req0Bounds,
              reqSim := by simpa [sF', hreqD] using hs.reqSim,
              beaverDImp := by simpa [sF', hhcom] using hs.beaverDImp,
              beaverUNone := by simpa [sF', hreqD, hshD] using hs.beaverUNone,
              beaverUSome := by simpa [sF', hhcom, hreqD, hshD, hocD] using hs.beaverUSome,
              outImp := fun _ => by simp [sS', hbu],
              delivEq := by simp [sS', sF', deliverF_delivered],
              abortEq := by simpa [sF', habD] using hs.abortEq }) le_rfl
        · refine (closeEval_sim_outer cap κ C (.finish0 mId) sS sF rfl).trans ?_
          simp only [hComMulSimNetP0, h0, hg, hreqS, hbd, hbu, hov, ↓reduceIte,
            simEval_qIdealBack_bind, stepBackdoor_deliverMul_eq (hcap ▸ hm) habFF hreqF hsh
              (Or.inr hoc0) (Or.inl (hInv.corruptEq ▸ h1)) huF hvF,
            ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
          rfl
        · rw [closeEval_real_outer, hrealO ω, realOuterEval_pure]
          rw [hInv.eff_eq_of_same (sS' := sS') (sF' := sF') rfl rfl rfl rfl
            (fun _ _ => rfl) (hhcom ▸ OptExt.refl _) ω]
          dsimp only [mkRealState, mkP0, sS', sF']
          simp only [h0, h1, ↓reduceIte, hhcom, hreqD, hshD]
          refine congrArg PMF.pure
            (Prod.ext rfl (Prod.ext (congrArg (HComMulHybridState.mk · _) ?_) rfl))
          congr 1
          funext m
          by_cases hmm : m = mId <;> simp [hmm]
      · exact c1_step_p0_abort h0 h1 hInv hm hdF rfl
          (by simp only [hComMulSimNetP0, h0, hg, hreqS, hbd, hbu, hov, ↓reduceIte])
          fun ω => (hrealO ω).trans (by simp only [realOuterEval_pure, mkP0, h1, ↓reduceIte])

private theorem c1_step_abortParty0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.abortParty mId 0)))) (sS, sF) :=
  c1_p0_guard h0 hInv (.inr (.inr (.inr (.inr ⟨mId, rfl⟩)))) fun hg => by
    dsimp only [c1P0Guard] at hg
    have ⟨hm, hosN⟩ : mId < cap κ ∧ sS.hyb.p0.outShare mId = none := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    exact c1_step_p0_abort h0 h1 hInv hm ((hInv.sess mId).delivEq.symm.trans (by simp [hosN])) rfl
      (by simp only [hComMulSimNetP0, h0, hg, ↓reduceIte])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        Option.isNone_map, hg, realOuterEval_pure]

/-! ### Main corrupt-party-`1` statistical closeness theorem -/

/-- Statistical security of `hComMulProtocol cap` against a statically corrupt party `1`
(`0 ∉ C ∧ 1 ∈ C`), with error at most `cap κ * (κ + 1) * 2⁻¹ ^ (κ + 1)` against any environment. -/
theorem closeTo_exec_hComMul_corrupt1 (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    CloseTo (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval
      ((cap κ : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) := by
  rw [eval_exec_hComMul_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (C1Inv (cap κ) κ C) (c1Kernel (cap κ) κ C) (c1Budget (cap κ) κ) _ (Z κ z)
    (mkKernel_init cap κ C (c1Eff (cap κ) κ))
    (fun s hs => by
      have hs' : s = (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) C) :=
        (PMF.mem_support_pure_iff _ _).mp
          ((congrArg (fun p : PMF _ => s ∈ p.support) (hComMul_sim_init_eval cap κ C)).mp hs)
      subst hs'
      exact ⟨C1Inv.init (cap κ) κ C, c1Budget_init_le (cap κ) κ _⟩)
    (fun q ⟨sS, sF⟩ k₁ k₂ hInv hIH => ?_)
  have hstep : C1Step cap κ C q (sS, sF) := by
    rcases q with ⟨i, x⟩ | nq
    · exact c1_step_inl h1 i x hInv
    · rcases nq with ⟨i, x⟩ | cq
      · exact c1_step_inr_inl i x hInv
      · cases cq with
        | sub idx subQ =>
          fin_cases idx
          · exact c1_step_sub0 h0 subQ hInv
          · exact c1_step_sub1 h0 h1 subQ hInv
        | outer oq =>
          cases oq with
          | initR m => exact c1_step_initR h0 h1 m hInv
          | startOT0 m j => exact c1_step_startOT0 h0 h1 m j hInv
          | respondChal1 m j es => exact c1_step_respondChal1 h0 h1 m j es hInv
          | sendChal2 m j => exact c1_step_sendChal2 h0 h1 m j hInv
          | verifyChal2 m j => exact c1_step_verifyChal2 h0 h1 m j hInv
          | openD m => exact c1_step_openD h0 h1 m hInv
          | commitU m => exact c1_step_commitU h0 h1 m hInv
          | finish0 m => exact c1_step_finish0 h0 h1 m hInv
          | abortParty m p =>
            rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
            · exact c1_step_abortParty0 h0 h1 m hInv
            · exact c1_step_p1_corrupt h1 _ hInv trivial
          | _ => exact c1_step_p1_corrupt h1 _ hInv trivial
  exact hstep k₁ k₂ hIH

end Cslib.Crypto.Protocols.UC
