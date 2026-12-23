/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Early
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Corrupt-Party-`1` Setup and Sub-Check 1 Steps (`hComMulProtocol`)

Proves `C1Step` for honest party-`0` actions `initR`, `startOT0`, and `respondChal1` when
`0 ∉ C ∧ 1 ∈ C`, together with shared challenge-opening, simulator-evaluation, and coin-exposure
lemmas reused by the `sendChal2` soundness step in `HComMulCorrupt1Chal2`.

## Main results

* `Cslib.Crypto.Protocols.UC.c1_step_initR`: `C1Step` for `initR` (proved via exact kernel
  intertwining, consuming no `c1Budget`).
* `Cslib.Crypto.Protocols.UC.c1_step_startOT0`: `C1Step` for `startOT0` (proved via exact kernel
  intertwining, consuming no `c1Budget`).
* `Cslib.Crypto.Protocols.UC.c1_step_respondChal1`: `C1Step` for `respondChal1` (proved via exact
  kernel intertwining, consuming no `c1Budget`).
* `Cslib.Crypto.Protocols.UC.c1_eff_chal_match`,
  `c1_eff_set_chal_eq`, `c1_chal_expose_undeliv`, `c1_chal_expose_deliv`,
  `c1_simEval_sampleOrDeriveA_undeliv`, `c1_simEval_sampleOrDeriveA_deliv`,
  `c1_inv_setOpenedPairLoop`: shared challenge-opening, simulator-evaluation, and coin-exposure
  helpers.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability

/-! ### Small congruence and invariant helpers -/

private theorem c1_ot_not_delivered_of_otData_none {c κ m k : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (sp : MulSpec) (hodN : sS.hyb.p0.otData m k = none) :
    (sS.ot ⟨sp, m, k⟩).ot.delivered = false :=
  Bool.eq_false_iff.mpr fun ht => by
    rcases (hInv.ot.delivImp ⟨sp, m, k⟩ ht).2.2 with ⟨msgs, hms, _⟩
    dsimp only at hms
    simpa [hodN] using (hInv.ot.sendImp ⟨sp, m, k⟩ (by simp [hms])).2.2.2

private theorem c1_mid_p0_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP0 (cap κ) κ C q sS)
    (hsim : hComMulSimNetP0 (cap κ) κ C q sS = pure (.ack, sS))
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)
      hComMulNetHandle (cap κ) κ C q t.1 = pure (.ack, t.1)) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) :=
  budgetedKernelStep_outer_noop_pure hInv .ack hq hsim hreal

private theorem c1_mkReal_parts_congr {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS sS' : HComMulSimState} {sF : HComMulState} {ω ω' : C1CoinSpace c κ}
    (hInv : C1Inv c κ C (sS, sF))
    (hcd1 : sS'.chal1Data = sS.chal1Data) (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hdel : ∀ m k, c1OTDeliv sS' m k = c1OTDeliv sS m k)
    (hR : ∀ m, (sS.hyb.p0.rBit m).isSome = true →
      c1EffR c κ sS sF ω m = c1EffR c κ sS' sF ω' m)
    (hSub : ∀ m k (hm : m < c) (hk : k < mulCheckReps κ),
      (sS.hyb.p0.otData m k).isSome = true →
      (ω' ⟨m, hm⟩).2 ⟨k, hk⟩ = (ω ⟨m, hm⟩).2 ⟨k, hk⟩) :
    let e := c1Eff c κ sS sF ω
    let e' := c1Eff c κ sS' sF ω'
    splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ) =
        splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e'.aux c κ) ∧
      splitOT κ C sS.ot e = splitOT κ C sS.ot e' ∧
      (fun m => (sS.hyb.p0.rBit m).map fun _ => e.r m) =
        (fun m => (sS.hyb.p0.rBit m).map fun _ => e'.r m) ∧
      (fun m k => (sS.hyb.p0.otData m k).map fun _ => (e.rList κ m k, e.uList κ m k)) =
        (fun m k => (sS.hyb.p0.otData m k).map fun _ => (e'.rList κ m k, e'.uList κ m k)) := by
  dsimp only
  set e := c1Eff c κ sS sF ω
  set e' := c1Eff c κ sS' sF ω'
  have hMR : ∀ m k t, (sS.hyb.p0.otData m k).isSome = true → t < 2 * mulCheckReps κ →
      e.mR m k t = e'.mR m k t := fun m k t hod _ => by
    have hrb := ((hInv.sess m).otDataImp k hod).2.1
    have hm := ((hInv.sess m).rBitImp hrb).1
    have hk := ((hInv.sess m).otDataImp k hod).1
    dsimp only [e, e', c1Eff, c1EffMR]
    simp only [hm, hk, ↓reduceDIte, hcd1, hcd2, (hR m hrb).symm, c1LensR1_get, c1LensR2_get,
      hSub m k hm hk hod]
  have hMU : ∀ m k t, (sS.hyb.p0.otData m k).isSome = true → t < mulOTLen κ →
      e.mU m k t = e'.mU m k t := fun m k t hod ht => by
    have hrb := ((hInv.sess m).otDataImp k hod).2.1
    have hm := ((hInv.sess m).rBitImp hrb).1
    have hk := ((hInv.sess m).otDataImp k hod).1
    have hu0 : c1EffU0 c κ sS' sF ω' m k = c1EffU0 c κ sS sF ω m k := by
      simp only [c1EffU0, hm, hk, ↓reduceDIte, hdel m k, (hR m hrb).symm, c1LensU0_get,
        hSub m k hm hk hod]
    cases t with
    | zero => exact hu0.symm
    | succ t =>
      have hmr : c1EffMR c κ sS' sF ω' m k t = c1EffMR c κ sS sF ω m k t :=
        (hMR m k t hod (Nat.lt_of_succ_lt_succ ht)).symm
      simp only [e, e', c1Eff, c1EffMU, hm, hk, ↓reduceDIte, hcd1, hcd2, hdel m k, hu0, hmr,
        c1LensU1_get, c1LensU2_get, hSub m k hm hk hod]
  have hmk := c1_mkReal_congr h1 sF hInv.ot hInv.bank0Supp
    (fun m k h => ((hInv.sess m).otDataImp k h).2.1) hR hMR hMU
  dsimp only [mkRealState] at hmk
  simp only [h0, h1, ↓reduceIte] at hmk
  exact ⟨congrArg (fun x => x.2.1) hmk, congrArg (fun x => x.2.2) hmk,
    congrArg (fun x => x.1.p0.rBit) hmk, congrArg (fun x => x.1.p0.otData) hmk⟩

private def c1MidGuard (c κ : ℕ) (q : MulNetQ) (p0 : MulP0State) : Bool :=
  let K := mulCheckReps κ
  match q with
  | .initR mId => decide (mId < c) && (p0.rBit mId).isNone && !p0.aborted mId
  | .startOT0 mId j =>
    decide (mId < c) && decide (j < K) && (p0.otData mId j).isNone && !p0.aborted mId
  | .respondChal1 mId j es =>
    decide (mId < c) && decide (j < K) && (p0.otData mId j).isSome &&
      !p0.chal1Done mId j && decide (es.length = K) && !p0.aborted mId
  | _ => false

private theorem c1_mid_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hq3 : (∃ m, q = .initR m) ∨ (∃ m j, q = .startOT0 m j) ∨ (∃ m j es, q = .respondChal1 m j es))
    (htrue : c1MidGuard (cap κ) κ q sS.hyb.p0 = true →
      C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  cases hg : c1MidGuard (cap κ) κ q sS.hyb.p0
  · dsimp only [c1MidGuard] at hg
    rcases hq3 with ⟨mId, rfl⟩ | ⟨mId, j, rfl⟩ | ⟨mId, j, es, rfl⟩
    · refine c1_mid_p0_noop hInv rfl
        (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte]) fun _ => ?_
      have hgf : (decide (mId < cap κ) && ((sF.mulSlots mId).req 0).isSome &&
          (sS.hyb.p0.rBit mId).isNone && !sS.hyb.p0.aborted mId) = false := by grind
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
        Option.isNone_map, hgf, Bool.false_eq_true]
    · exact c1_mid_p0_noop hInv rfl
        (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isNone_map, hg, Bool.false_eq_true]
    · exact c1_mid_p0_noop hInv rfl
        (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0,
          Option.isSome_map, hg, Bool.false_eq_true]
  · exact htrue hg

/-! ### Action 1: `initR` -/

/-- `C1Step` for honest party-`0` action `initR` (proved via exact kernel intertwining, consuming no
`c1Budget`). -/
theorem c1_step_initR {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.initR mId)))) (sS, sF) :=
  c1_mid_guard h0 hInv (.inl ⟨mId, rfl⟩) fun hg => by
    dsimp only [c1MidGuard] at hg
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    have ⟨⟨hm, hrN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p0.rBit mId = none) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hreq : (sF.mulSlots mId).req 0 with
    | none =>
      refine c1Step_noop (r := .inr (.inl .ack)) hInv
        ((closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl).trans
          (by
            simp only [hComMulSimNetP0, h0, ↓reduceIte, hm, decide_true, hrN, Option.isNone_none,
              habF, Bool.not_false, Bool.and_self, simEval_qIdealBack_bind,
              HComMulState.stepBackdoor, hcap, ProbComp.eval_pure, PMF.pure_bind, hreq,
              simEval_pure]
            rfl))
        fun _ => (closeEval_real_outer cap κ C _ _).trans (by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hm,
            decide_true, hreq, Option.isSome_none, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, realOuterEval_pure]
          rfl)
    | some sp =>
      let sS' : HComMulSimState := { sS with
        hyb := { sS.hyb with p0 := { sS.hyb.p0 with
          req := Function.update sS.hyb.p0.req mId (some sp)
          rBit := Function.update sS.hyb.p0.rBit mId (some false) } }
        hcom := (sS.hcom.stepInput 0 (.commit (slotR (cap κ) κ mId) false)).2 }
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      have hbdN : sS.hyb.p0.beaverD mId = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun d hd => by
          simpa [hrN] using (hs.beaverDImp d hd).2.1
      have hodN k : sS.hyb.p0.otData mId k = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun _ ho => by
          simpa [hrN] using (hs.otDataImp k (ho ▸ rfl)).2.1
      have hdelEq m k : c1OTDeliv sS' m k = c1OTDeliv sS m k := by
        by_cases hmm : m = mId
        · subst hmm
          cases h : sS.hyb.p0.req m <;> simp [c1OTDeliv, sS', h,
            c1_ot_not_delivered_of_otData_none hInv _ (hodN k)]
        · simp [c1OTDeliv, sS', Function.update_of_ne hmm]
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.initR mId))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack), (sS', sF)) :=
        (closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl).trans
          (by
            simp only [hComMulSimNetP0, h0, ↓reduceIte, hm, decide_true, hrN, Option.isNone_none,
              habF, Bool.not_false, Bool.and_self, simEval_qIdealBack_bind,
              HComMulState.stepBackdoor, hcap, ProbComp.eval_pure, PMF.pure_bind, hreq,
              simEval_pure, sS']
            rfl)
      let L := c1LensR (cap κ) κ ⟨mId, hm⟩
      refine budgetedKernelStep_of_exact_pure (mkKernel_step_resample_bool L hsim fun ω => ?_) hsim
        (hInv.updateAt mId hInv.corruptEq (hInv.hcom.commitS_honest h0 _ _)
          ⟨hInv.ot.msgLen, fun s hsm =>
            let ⟨hm', hj', hr', hod'⟩ := hInv.ot.sendImp s hsm
            ⟨hm', hj', by simpa [sS', (Function.update_of_ne
              fun he : s.mId = mId => by simp [he, hodN] at hod')] using hr', hod'⟩,
            hInv.ot.delivImp⟩
          (fun id hge hid => by
            by_cases he : id = slotR (cap κ) κ mId
            · exact ⟨mId, hm, Or.inl ⟨he, by simp [sS']⟩⟩
            · dsimp only [sS'] at hid
              rw [stepInput_commit_eq] at hid
              have hid0 : ((sS.hcom.hcom.bank 0).bits id).isSome = true := by
                split_ifs at hid <;> simp_all [setBit_bank_self]
              rcases hInv.bank0Supp id hge hid0 with ⟨m', hm', ⟨rfl, hrb⟩ | hrest⟩
              · exact ⟨m', hm', Or.inl ⟨rfl, by
                  by_cases hmm : m' = mId <;> simp [sS', hmm, hrb]⟩⟩
              · exact ⟨m', hm', Or.inr hrest⟩)
          (commit_optExt _ 0 _ _ 0) (commit_optExt _ 0 _ _ 1) (OptExt.refl _)
          (fun _ hmm =>
            { req := Function.update_of_ne hmm _ _, rBit := Function.update_of_ne hmm _ _ })
          (fun _ _ => rfl) (fun m _ => hdelEq m)
          { hs with
            reqSim := fun _ h' => (Option.some.inj (by simpa [sS'] using h')) ▸ hreq
            rBitImp := fun _ => ⟨hm, by simp [sS'], by
              dsimp only [sS']
              rw [stepInput_commit_eq, hInv.hcom.capS 0]
              cases hb : (sS.hcom.hcom.bank 0).bits (slotR (cap κ) κ mId) <;>
                simp [slotR_lt hm, setBit_bank_self, hb]⟩
            otDataImp := fun k h => by simp [sS', hodN k] at h
            chal1Imp := fun k e y a h => by simpa [hodN k] using (hs.chal1Imp k e y a h).1
            chal2Imp := fun k e y a h => by simpa [hodN k] using (hs.chal2Imp k e y a h).1
            sessOkImp := fun k h =>
              let ⟨⟨e, y, a⟩, hc⟩ := Option.isSome_iff_exists.mp (hs.sessOkImp k h).1
              by simpa [hodN k] using (hs.chal2Imp k e y a hc).1
            beaverDImp := fun _ h => by simp [sS', hbdN] at h
            beaverUSome := fun h =>
              let ⟨_, _, _, _, _, hd, _⟩ := hs.beaverUSome h
              by simp [hbdN] at hd }) le_rfl
      rw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        hm, decide_true, hreq, Option.isSome_some, hrN, Option.map_none, Option.isNone_none,
        habF, Bool.not_false, Bool.and_self, realOuterEval_sample_bind]
      refine congrArg (PMF.bind unifBool.eval) (funext fun R => ?_)
      set e' := c1Eff (cap κ) κ sS' sF (L.set ω R)
      have hRself : e'.r mId = R := by
        simp [e', c1Eff, c1EffR, hm, sS', hbdN, L, c1LensR, StateLens.comp,
          StateLens.funUpdate]
      obtain ⟨hsub1, hsub2, hrbM, hodM⟩ :=
        c1_mkReal_parts_congr (sS' := sS') (ω := ω) (ω' := L.set ω R) h0 h1 hInv rfl rfl hdelEq
          (fun m' hrb => by
            have hne : m' ≠ mId := fun he => by simp [he, hrN] at hrb
            have hm' := ((hInv.sess m').rBitImp hrb).1
            simp only [c1EffR, hm', ↓reduceDIte, sS', Function.update_of_ne hne,
              c1LensR_get, L,
              c1LensR_set_fst_ne (Fin.ne_of_val_ne hne : (⟨m', hm'⟩ : Fin (cap κ)) ≠ ⟨mId, hm⟩)
                ω R])
          (fun m' _ hm' _ _ => congrFun (c1LensR_set_snd ⟨mId, hm⟩ ω R ⟨m', hm'⟩) _)
      rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _), realOuterEval_pure]
      dsimp only [sS', mkP0]
      have hauxR : R = e'.aux (cap κ) κ 0 (slotR (cap κ) κ mId) :=
        hRself ▸ (decodeAuxBit0_slotR (cap κ) κ mId e'.r e'.mR e'.mU).symm
      rw [hsub1, hsub2, hrbM, hodM, show c1Eff (cap κ) κ sS' sF (L.set ω R) = e' from rfl,
        hauxR, splitHCom_commit_aux (hInv.hcom.capS 0) (e'.aux (cap κ) κ) h0
          (c_le_slotR _ _ _) false, ← hauxR, ← hRself,
        update_option_map sS.hyb.p0.rBit e'.r mId false]

/-! ### Action 2: `startOT0` -/

private def c1StartOT0State (c κ mId j : ℕ) (sp : MulSpec) (sS : HComMulSimState) :
    HComMulSimState :=
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  let hc1 := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  let hc2 := commitListPure 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
  let ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      otData := Function.update sS.hyb.p0.otData mId
        (Function.update (sS.hyb.p0.otData mId) j (some (zsR, zsU))) } }
    hcom := hc2, ot := ot' }

private theorem c1_startOT0_deliv_eq {c κ mId j : ℕ} {sS : HComMulSimState} {sp : MulSpec}
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false) (m k : ℕ) :
    c1OTDeliv (c1StartOT0State c κ mId j sp sS) m k = c1OTDeliv sS m k := by
  dsimp only [c1OTDeliv, c1StartOT0State, multiOTStepIn, fotFixedLenInput]
  cases sS.hyb.p0.req m with
  | none => rfl
  | some sp' =>
    simp only [↓reduceIte]
    by_cases hn : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isNone = true
    · simp only [hn, ↓reduceIte]
      by_cases hs : (⟨sp', m, k⟩ : MulOTSID) = ⟨sp, mId, j⟩
      · cases hs
        simp [hdelF]
      · simp [Function.update_of_ne hs]
    · simp [hn, Function.update_eq_self]

private theorem c1_startOT0_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    (hInv : C1Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hreqS : sS.hyb.p0.req mId = some sp) (hrbS : (sS.hyb.p0.rBit mId).isSome = true)
    (hodN : sS.hyb.p0.otData mId j = none) :
    C1Inv c κ C (c1StartOT0State c κ mId j sp sS, sF) := by
  set zsR := List.replicate (2 * mulCheckReps κ) false
  set zsU := List.replicate (mulOTLen κ) false
  set hc1 := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  have hInv1 := SplitHComInv.commitListS_honest h0 (slotMaskR c κ mId j) zsR
    (2 * mulCheckReps κ) hInv.hcom
  have hb0Ext2 := commitListPure_optExt 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1 0
  have hbExt i :=
    (commitListPure_optExt 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom i).trans
      (commitListPure_optExt 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1 i)
  obtain ⟨_, _, _, h1Ne, h1Some⟩ :=
    commitListPure_frame 0 (slotMaskR c κ mId j) zsR (2 * mulCheckReps κ) sS.hcom
  obtain ⟨_, _, _, h2Ne, h2Some⟩ :=
    commitListPure_frame 0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hc1
  have hdelF := c1_ot_not_delivered_of_otData_none hInv sp hodN
  have hdelEq := c1_startOT0_deliv_eq (c := c) (κ := κ) (mId := mId) (j := j) hdelF
  have hodExt m k (h : (sS.hyb.p0.otData m k).isSome = true) :
      ((c1StartOT0State c κ mId j sp sS).hyb.p0.otData m k).isSome = true :=
    isSome_update2 sS.hyb.p0.otData mId j m k (zsR, zsU) h
  refine ⟨hInv.corruptEq,
    SplitHComInv.commitListS_honest h0 (slotMaskU c κ mId j) zsU (mulOTLen κ) hInv1,
    ⟨fun s => by
        dsimp only [c1StartOT0State, multiOTStepIn, fotFixedLenInput]
        by_cases h : s = ⟨sp, mId, j⟩
        · subst h
          simp only [Function.update_self, ↓reduceIte]
          split_ifs <;> exact hInv.ot.msgLen _
        · simpa [Function.update_of_ne h] using hInv.ot.msgLen s,
      fun s hsm => by
        dsimp only [c1StartOT0State, multiOTStepIn, fotFixedLenInput] at hsm
        by_cases h : s = ⟨sp, mId, j⟩
        · exact h ▸ ⟨hm, hj, hreqS, by simp [c1StartOT0State]⟩
        · obtain ⟨hm', hj', hr', hod'⟩ :=
            hInv.ot.sendImp s (by simpa [Function.update_of_ne h] using hsm)
          exact ⟨hm', hj', hr', hodExt s.mId s.rep hod'⟩,
      fun s hd => by
        dsimp only [c1StartOT0State, multiOTStepIn, fotFixedLenInput] at hd ⊢
        by_cases h : s = ⟨sp, mId, j⟩
        · subst h
          split_ifs at hd <;> simp [hdelF] at hd
        · simpa [Function.update_of_ne h] using
            hInv.ot.delivImp s (by simpa [Function.update_of_ne h] using hd)⟩,
    fun id hge hid => by
      by_cases heU : ∃ t < mulOTLen κ, id = slotMaskU c κ mId j t
      · exact ⟨mId, hm, Or.inr ⟨j, hj, by simp [c1StartOT0State], Or.inr heU⟩⟩
      · by_cases heR : ∃ t < 2 * mulCheckReps κ, id = slotMaskR c κ mId j t
        · exact ⟨mId, hm, Or.inr ⟨j, hj, by simp [c1StartOT0State], Or.inl heR⟩⟩
        · push Not at heU heR
          dsimp only [c1StartOT0State] at hid ⊢
          rw [h2Ne id heU, h1Ne id heR] at hid
          rcases hInv.bank0Supp id hge hid with ⟨m', hm', hR | ⟨k, hk, hod, hform⟩⟩
          · exact ⟨m', hm', Or.inl hR⟩
          · exact ⟨m', hm', Or.inr ⟨k, hk, hodExt m' k hod, hform⟩⟩,
    fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    have hfr := (hInv.sess m).frame (sS' := { sS with
        hcom := (c1StartOT0State c κ m j sp sS).hcom, ot := (c1StartOT0State c κ m j sp sS).ot })
      (sF' := sF) {} rfl (hdelEq m) (hbExt 0) (hbExt 1) (OptExt.refl _)
    exact { hfr with
      otDataImp := fun k hk => by
        dsimp only [c1StartOT0State] at hk
        rw [Function.update_self] at hk
        by_cases hkj : k = j
        · subst hkj
          exact ⟨hj, hrbS,
            fun t ht => hb0Ext2.isSome (h1Some t ht (hInv.hcom.capS 0 ▸ slotMaskR_lt hm hj ht)),
            fun t ht => h2Some t ht (hInv1.capS 0 ▸ slotMaskU_lt hm hj ht)⟩
        · exact hfr.otDataImp k (by rwa [Function.update_of_ne hkj] at hk)
      chal1Imp := fun k e y a hc =>
        ⟨hodExt m k (hfr.chal1Imp k e y a hc).1, (hfr.chal1Imp k e y a hc).2⟩
      chal2Imp := fun k e y a hc =>
        ⟨hodExt m k (hfr.chal2Imp k e y a hc).1, (hfr.chal2Imp k e y a hc).2⟩ }
  · exact (hInv.sess m).frame { otData := Function.update_of_ne hmm _ _ }
      rfl (hdelEq m) (hbExt 0) (hbExt 1) (OptExt.refl _)

/-- `C1Step` for honest party-`0` action `startOT0` (proved via exact kernel intertwining, consuming
no `c1Budget`). -/
theorem c1_step_startOT0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.startOT0 mId j)))) (sS, sF) :=
  c1_mid_guard h0 hInv (.inr (.inl ⟨mId, j, rfl⟩)) fun hg => by
    dsimp only [c1MidGuard] at hg
    have ⟨⟨⟨hm, hj⟩, hodN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p0.otData mId j = none) ∧ sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    cases hrb : sS.hyb.p0.rBit mId with
    | none =>
      refine c1_mid_p0_noop hInv rfl
        (by cases sS.hyb.p0.req mId <;> simp [hComMulSimNetP0, h0, hg, hrb]) fun _ => ?_
      cases (sF.mulSlots mId).req 0 <;>
        simp [hComMulNetHandle, hComMulNetP0, mkRealState, h0, mkP0, hg, hrb]
    | some _ =>
      have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
      rcases Option.isSome_iff_exists.mp (hs.rBitImp (by simp [hrb])).2.1 with ⟨sp, hreqS⟩
      have hreqF := hs.reqSim sp hreqS
      let K := mulCheckReps κ
      let sS' := c1StartOT0State (cap κ) κ mId j sp sS
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.startOT0 mId j))))).run (sS, sF)) =
          PMF.pure (.inr (.inl .ack), (sS', sF)) :=
        closeEval_sim_outer_pure rfl
          (by simp [hComMulSimNetP0, h0, hg, hreqS, hrb, sS', c1StartOT0State])
      have hcd1N : sS.chal1Data mId j = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun d h => by
          simpa [hodN] using (hs.chal1Imp j d.1 d.2.1 d.2.2 h).1
      have hcd2N : sS.chal2Data mId j = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun d h => by
          simpa [hodN] using (hs.chal2Imp j d.1 d.2.1 d.2.2 h).1
      have hdelF := c1_ot_not_delivered_of_otData_none hInv sp hodN
      have hdelEq := c1_startOT0_deliv_eq (c := cap κ) (κ := κ) (mId := mId) (j := j) hdelF
      have hdelN : c1OTDeliv sS' mId j = none :=
        (hdelEq mId j).trans (by simp [c1OTDeliv, hreqS, hdelF])
      let L := c1LensSub (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
      refine budgetedKernelStep_of_exact_pure (mkKernel_step_of_eq hsim ?_) hsim
        (c1_startOT0_inv h0 hInv hm hj hreqS (by simp [hrb]) hodN) le_rfl
      rw [PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun ω => ?_)).trans (resample_subCoins L _)
      rw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        Option.isNone_map, hg, hreqF, hrb, Option.map_some, realOuterEval_sample_bind,
        eval_uniformBits]
      refine PMF.bind_congr_on_support _ _ _ fun rM hrM =>
        PMF.bind_congr_on_support _ _ _ fun uM huM => ?_
      set ω' := L.set ω (packSubCoins K rM uM)
      set e' := c1Eff (cap κ) κ sS' sF ω'
      have hωSelf : (ω' ⟨mId, hm⟩).2 ⟨j, hj⟩ = packSubCoins K rM uM := L.get_set ω _
      have hReq m' : c1EffR (cap κ) κ sS sF ω m' = c1EffR (cap κ) κ sS' sF ω' m' :=
        (c1EffR_set_c1LensSub ⟨mId, hm⟩ ⟨j, hj⟩ sS sF ω _ m').symm
      obtain ⟨hsub1, hsub2, hrbM, hodM⟩ :=
        c1_mkReal_parts_congr (sS' := sS') (ω := ω) (ω' := ω') h0 h1 hInv rfl rfl hdelEq
          (fun m' _ => hReq m') (fun m' k hm' hk' hod =>
            c1LensSub_set_snd_ne ⟨mId, hm⟩ ⟨j, hj⟩ ω _ fun he => by
              rcases Prod.mk.inj he with ⟨⟨rfl⟩, ⟨rfl⟩⟩
              simp [hodN] at hod)
      have hrSelf t (ht : t < 2 * K) : rM.getD t false = e'.mR mId j t := by
        by_cases ht1 : t < K
        · simp [e', c1Eff, c1EffMR, sS', c1StartOT0State, hm, hj, ht1, hcd1N, hωSelf,
            packSubCoins, K]
        · simp [e', c1Eff, c1EffMR, sS', c1StartOT0State, hm, hj, ht1,
            show t - K < K by omega, hcd2N, hωSelf, packSubCoins, K,
            Nat.add_sub_cancel' (Nat.le_of_not_lt ht1)]
      have huSelf t (ht : t < mulOTLen κ) : uM.getD t false = e'.mU mId j t := by
        rcases t with _ | t
        · simp [e', c1Eff, c1EffMU, c1EffU0, hm, hj, hdelN, hωSelf, packSubCoins]
        · dsimp only [mulOTLen] at ht
          dsimp only [e', c1Eff, c1EffMU]
          simp only [hm, hj, ↓reduceDIte, hdelN]
          by_cases ht1 : t < K
          · simp [sS', c1StartOT0State, ht1, hcd1N, hωSelf, packSubCoins, K]
          · simp [sS', c1StartOT0State, ht1, show t - K < K by omega, hcd2N, hωSelf, packSubCoins,
              K, Nat.add_sub_cancel' (Nat.le_of_not_lt ht1)]
      have hrList : rM = e'.rList κ mId j :=
        (List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList hrM)).symm.trans
          (congrArg List.ofFn (funext fun t => hrSelf t.val t.isLt))
      have huList : uM = e'.uList κ mId j :=
        (List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList huM)).symm.trans
          (congrArg List.ofFn (funext fun t => huSelf t.val t.isLt))
      rw [realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
        realOuterEval_bind_of_pure (runFrom_eager_commitList h0 _ _ _ _),
        realOuterEval_bind_of_pure (runFrom_eager_qOT h0 _ _ _), realOuterEval_pure]
      dsimp only [sS', c1StartOT0State, mkP0]
      rw [hsub1, hsub2,
        splitHCom_commitList_aux (e'.aux (cap κ) κ) h0 (slotMaskR (cap κ) κ mId j) rM
          (List.replicate (2 * K) false) (2 * K) sS.hcom (hInv.hcom.capS 0)
          (fun t _ => c_le_slotMaskR _ _ _ _ t)
          (fun t ht => (hrSelf t ht).trans
            (decodeAuxBit0_slotMaskR (cap κ) κ mId hj ht e'.r e'.mR e'.mU).symm),
        splitHCom_commitList_aux (e'.aux (cap κ) κ) h0 (slotMaskU (cap κ) κ mId j) uM
          (List.replicate (mulOTLen κ) false) (mulOTLen κ) _
          ((commitListPure_cap 0 _ _ _ sS.hcom 0).trans (hInv.hcom.capS 0))
          (fun t _ => c_le_slotMaskU _ _ _ _ t)
          (fun t ht => (huSelf t ht).trans
            (decodeAuxBit0_slotMaskU (cap κ) κ mId hj ht e'.r e'.mR e'.mU).symm),
        hrList, huList]
      have hotEq := splitOT_send_honest h0 sS.ot e' sp mId j (hInv.ot.msgLen ⟨sp, mId, j⟩)
        ⟨List.replicate (mulOTLen κ) false, List.replicate (mulOTLen κ) false⟩
      dsimp only [MulEff.m1List] at hotEq ⊢
      rw [show (c1Eff (cap κ) κ sS sF ω).r mId = e'.r mId from hReq mId,
        show c1Eff (cap κ) κ sS' sF ω' = e' from rfl, hotEq, hrbM, hodM, congrFun hodM mId,
        update2_option_map sS.hyb.p0.otData (fun m k => (e'.rList κ m k, e'.uList κ m k)) mId j _]

/-! ### Shared Sub-check 1 / Sub-check 2 helpers -/

private theorem c1_chal_derA_bit (vt v0 c' e r mr : Bool) :
    ((vt ^^ (c' && mr)) ^^ (e && (v0 ^^ (c' && r)))) =
      ((vt ^^ (e && v0)) ^^ ((mr ^^ (e && r)) && c')) := by
  cases vt <;> cases v0 <;> cases c' <;> cases e <;> cases r <;> cases mr <;> rfl

/-- When OT `⟨sp, mId, j⟩` is delivered with `(c', vs)` and `chal1Data`/`chal2Data` is unset,
the effective challenge opening `as` equals the derived XOR expression in `ys`. -/
private theorem c1_chal_as_der_eq {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) {c' : Bool} {vs : List Bool} (es : List Bool)
    (hcdN : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j) = none)
    (hdelS : c1OTDeliv sS mId j = some (c', vs)) (ω : C1CoinSpace c κ)
    (t : Fin (mulCheckReps κ)) :
    (c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
        (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) =
      ((vs.getD ((if p2 then mulCheckReps κ else 0) + t.val + 1) false ^^
          (es.getD t.val false && vs.getD 0 false)) ^^
        ((c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
            (es.getD t.val false && c1EffR c κ sS sF ω mId)) && c')) := by
  have hU0 : c1EffU0 c κ sS sF ω mId j =
      (vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω mId)) := by
    simp [c1EffU0, hm, hj, hdelS]
  cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at hcdN ⊢
  · have hU : c1EffMU c κ sS sF ω mId j (t.val + 1) =
        (vs.getD (t.val + 1) false ^^ (c' && c1EffMR c κ sS sF ω mId j t.val)) := by
      simp [c1EffMU, hm, hj, t.isLt, hcdN, hdelS]
    rw [hU0, hU]
    exact c1_chal_derA_bit _ _ _ _ _ _
  · have hnl : ¬ mulCheckReps κ + t.val < mulCheckReps κ := by omega
    have hU : c1EffMU c κ sS sF ω mId j (mulCheckReps κ + t.val + 1) =
        (vs.getD (mulCheckReps κ + t.val + 1) false ^^
          (c' && c1EffMR c κ sS sF ω mId j (mulCheckReps κ + t.val))) := by
      simp [c1EffMU, hm, hj, hnl, hcdN, hdelS]
    rw [hU0, hU]
    exact c1_chal_derA_bit _ _ _ _ _ _

/-- Caching consistent `(es, ys, as)` into `chal1Data`/`chal2Data` leaves `c1Eff` unchanged. -/
theorem c1_eff_chal_match {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS sS' : HComMulSimState} (sF : HComMulState) (es ys as : List Bool)
    (ω : C1CoinSpace c κ)
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hot : sS'.ot = sS.ot)
    (hcd1 : sS'.chal1Data = if p2 then sS.chal1Data else
      Function.update sS.chal1Data mId (Function.update (sS.chal1Data mId) j (some (es, ys, as))))
    (hcd2 : sS'.chal2Data = if p2 then
      Function.update sS.chal2Data mId (Function.update (sS.chal2Data mId) j (some (es, ys, as)))
      else sS.chal2Data)
    (hys : ∀ t < mulCheckReps κ, ys.getD t false =
      (c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t) ^^
        (es.getD t false && c1EffR c κ sS sF ω mId)))
    (has : ∀ t < mulCheckReps κ, as.getD t false =
      (c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t + 1) ^^
        (es.getD t false && c1EffU0 c κ sS sF ω mId j))) :
    c1Eff c κ sS' sF ω = c1Eff c κ sS sF ω := by
  have hR m : c1EffR c κ sS' sF ω m = c1EffR c κ sS sF ω m := by simp only [c1EffR, hreq, hbd]
  have hdel m k : c1OTDeliv sS' m k = c1OTDeliv sS m k := by simp only [c1OTDeliv, hreq, hot]
  have hU0 m k : c1EffU0 c κ sS' sF ω m k = c1EffU0 c κ sS sF ω m k := by
    simp only [c1EffU0, hdel m k, hR m]
  have hcdNe m k (hne : (m, k) ≠ (mId, j)) :
      sS'.chal1Data m k = sS.chal1Data m k ∧ sS'.chal2Data m k = sS.chal2Data m k := by
    by_cases hmm : m = mId
    · cases p2 <;> simp [hcd1, hcd2, hmm, Function.update_of_ne (fun hk => hne (Prod.ext hmm hk))]
    · cases p2 <;> simp [hcd1, hcd2, Function.update_of_ne hmm]
  have hMR m k t : c1EffMR c κ sS' sF ω m k t = c1EffMR c κ sS sF ω m k t := by
    by_cases hmk : (m, k) = (mId, j)
    · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      by_cases ht1 : t < mulCheckReps κ
      · cases p2
        · simp only [Bool.false_eq_true, ↓reduceIte] at hcd1 hys
          conv_lhs => simp only [c1EffMR, hm, hj, ht1, ↓reduceDIte, hcd1, Function.update_self,
            hR m]
          rw [hys t ht1, Nat.zero_add, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · simp only [↓reduceIte] at hcd1
          simp only [c1EffMR, hm, hj, ht1, ↓reduceDIte, hcd1, hR m]
      · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
        · cases p2
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcd2
            simp only [c1EffMR, hm, hj, ht1, ht2, ↓reduceDIte, hcd2, hR m]
          · simp only [↓reduceIte] at hcd2 hys
            conv_lhs => simp only [c1EffMR, hm, hj, ht1, ht2, ↓reduceDIte, hcd2,
              Function.update_self, hR m]
            rw [hys _ ht2, Nat.add_sub_cancel' (Nat.le_of_not_lt ht1), Bool.xor_assoc,
              Bool.xor_self, Bool.xor_false]
        · simp only [c1EffMR, hm, hj, ht1, ht2, ↓reduceDIte]
    · simp only [c1EffMR, (hcdNe m k hmk).1, (hcdNe m k hmk).2, hR m]
  ext m k t
  · exact hR m
  · exact hMR m k t
  · cases t with
    | zero => exact hU0 m k
    | succ t =>
      dsimp only [c1Eff]
      by_cases hmk : (m, k) = (mId, j)
      · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        by_cases ht1 : t < mulCheckReps κ
        · cases p2
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcd1 has
            conv_lhs => simp only [c1EffMU, hm, hj, ht1, ↓reduceDIte, hcd1, Function.update_self,
              hU0 m k]
            rw [has t ht1, Nat.zero_add, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · simp only [↓reduceIte] at hcd1
            simp only [c1EffMU, hm, hj, ht1, ↓reduceDIte, hcd1, hdel m k, hU0 m k, hMR m k t]
        · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
          · cases p2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcd2
              simp only [c1EffMU, hm, hj, ht1, ht2, ↓reduceDIte, hcd2, hdel m k, hU0 m k,
                hMR m k t]
            · simp only [↓reduceIte] at hcd2 has
              conv_lhs => simp only [c1EffMU, hm, hj, ht1, ht2, ↓reduceDIte, hcd2,
                Function.update_self, hU0 m k]
              rw [has _ ht2, Nat.add_sub_cancel' (Nat.le_of_not_lt ht1), Bool.xor_assoc,
                Bool.xor_self, Bool.xor_false]
          · simp only [c1EffMU, hm, hj, ht1, ht2, ↓reduceDIte]
      · simp only [c1EffMU, (hcdNe m k hmk).1, (hcdNe m k hmk).2, hdel m k, hU0 m k, hMR m k t]
  · rfl
  · rfl

/-- Once `chal1Data`/`chal2Data` is cached, overwriting `c1LensR1`/`U1` (resp. `R2`/`U2`) preserves
`c1Eff`. -/
theorem c1_eff_set_chal_eq {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState)
    (hcd : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω ∧
    c1Eff c κ sS sF ((if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω := by
  cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcd ⊢
  · exact ⟨c1Eff_set_sub hm hj sF (C1SubCoins.r1Lens _) (Or.inr fun _ _ => rfl) (Or.inl hcd)
      (Or.inr fun _ _ => rfl) (Or.inr (Or.inr fun _ _ => rfl))
      (Or.inr (Or.inr fun _ _ => rfl)) ω x,
    c1Eff_set_sub hm hj sF (C1SubCoins.u1Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
      (Or.inr fun _ _ => rfl) (Or.inl hcd) (Or.inr (Or.inr fun _ _ => rfl)) ω x⟩
  · exact ⟨c1Eff_set_sub hm hj sF (C1SubCoins.r2Lens _) (Or.inr fun _ _ => rfl)
      (Or.inr fun _ _ => rfl) (Or.inl hcd) (Or.inr (Or.inr fun _ _ => rfl))
      (Or.inr (Or.inr fun _ _ => rfl)) ω x,
    c1Eff_set_sub hm hj sF (C1SubCoins.u2Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
      (Or.inr fun _ _ => rfl) (Or.inr (Or.inr fun _ _ => rfl)) (Or.inl hcd) ω x⟩

private theorem c1_chal_ys_eq {c κ mId j : ℕ} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState) (es : List Bool)
    (hcdN : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j) = none)
    (ω : C1CoinSpace c κ) :
    (List.ofFn fun t : Fin (mulCheckReps κ) =>
        c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
          (es.getD t.val false && c1EffR c κ sS sF ω mId)) =
      List.ofFn fun t : Fin (mulCheckReps κ) =>
        (if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
          else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (es.getD t.val false && c1EffR c κ sS sF ω mId) :=
  congrArg List.ofFn (funext fun t => by
    cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcdN ⊢
    · simp [c1EffMR, hm, hj, t.isLt, hcdN]
    · simp [c1EffMR, hm, hj, show ¬ mulCheckReps κ + t.val < mulCheckReps κ by omega, hcdN])

/-- Expose fresh uniform `(ys, as)` coins from `(c1LensR1/c1LensR2, c1LensU1/c1LensU2)` when OT
`⟨sp, mId, j⟩` is undelivered and `chal1Data`/`chal2Data` is unset. -/
theorem c1_chal_expose_undeliv {c κ mId j : ℕ} {β : Type*} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState) (es : List Bool)
    (hcdN : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j) = none)
    (hdelN : c1OTDeliv sS mId j = none)
    (G : List Bool → List Bool → C1CoinSpace c κ → PMF β)
    (hGR : ∀ ys as ω x, G ys as ((if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = G ys as ω)
    (hGU : ∀ ys as ω x, G ys as ((if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = G ys as ω) :
    (PMF.uniformOfFintype (C1CoinSpace c κ)).bind (fun ω =>
      G (List.ofFn fun t : Fin (mulCheckReps κ) =>
          c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
            (es.getD t.val false && c1EffR c κ sS sF ω mId))
        (List.ofFn fun t : Fin (mulCheckReps κ) =>
          c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
            (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) ω) =
    (uniformList (mulCheckReps κ)).bind fun ys =>
      (uniformList (mulCheckReps κ)).bind fun as =>
        (PMF.uniformOfFintype (C1CoinSpace c κ)).bind fun ω => G ys as ω := by
  let LR := if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩ else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩
  let LU := if p2 then c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩ else c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩
  have has : ∀ ω, (List.ofFn fun t : Fin (mulCheckReps κ) =>
        c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
          (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) =
      List.ofFn fun t : Fin (mulCheckReps κ) =>
        LU.get ω t ^^ (es.getD t.val false && c1EffU0 c κ sS sF ω mId j) := fun ω =>
    congrArg List.ofFn (funext fun t => by
      cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hcdN ⊢
      · simp [c1EffMU, hm, hj, t.isLt, hcdN, hdelN, LU]
      · simp [c1EffMU, hm, hj, show ¬ mulCheckReps κ + t.val < mulCheckReps κ by omega,
          hcdN, hdelN, LU])
  simp_rw [c1_chal_ys_eq p2 hm hj sS sF es hcdN, has]
  rw [LR.uniform_expose_xor_uniformList
    (fun ω t => es.getD t.val false && c1EffR c κ sS sF ω mId)
    (fun ω x => funext fun t => by
      cases p2 <;> simp only [LR, c1LensR1, c1LensR2, StateLens.comp, ↓reduceIte,
        Bool.false_eq_true] <;> rw [c1EffR_set_c1LensSub ⟨mId, hm⟩ ⟨j, hj⟩])
    (fun ys ω => G ys (List.ofFn fun t : Fin (mulCheckReps κ) =>
      LU.get ω t ^^ (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) ω)
    (fun ys ω x => by
      have hu : LU.get (LR.set ω x) = LU.get ω := by
        cases p2 <;> simp [LR, LU, c1LensR1, c1LensR2, c1LensU1, c1LensU2, c1LensSub,
          C1SubCoins.r1Lens, C1SubCoins.r2Lens, C1SubCoins.u1Lens, C1SubCoins.u2Lens,
          StateLens.comp, StateLens.funUpdate, StateLens.snd]
      have hu0 : c1EffU0 c κ sS sF (LR.set ω x) mId j = c1EffU0 c κ sS sF ω mId j := by
        cases p2 <;> simp only [LR, ↓reduceIte, Bool.false_eq_true]
        · exact c1EffU0_set_sub hm hj (C1SubCoins.r1Lens _) (fun _ _ => rfl) sS sF ω x mId j
        · exact c1EffU0_set_sub hm hj (C1SubCoins.r2Lens _) (fun _ _ => rfl) sS sF ω x mId j
      simp only [hu, hu0]
      exact hGR ys _ ω x)]
  congr 1
  funext ys
  exact LU.uniform_expose_xor_uniformList
    (fun ω t => es.getD t.val false && c1EffU0 c κ sS sF ω mId j)
    (fun ω x => funext fun t => by
      cases p2 <;> simp only [LU, ↓reduceIte, Bool.false_eq_true]
      · exact congrArg (es.getD t.val false && ·)
          (c1EffU0_set_sub hm hj (C1SubCoins.u1Lens _) (fun _ _ => rfl) sS sF ω x mId j)
      · exact congrArg (es.getD t.val false && ·)
          (c1EffU0_set_sub hm hj (C1SubCoins.u2Lens _) (fun _ _ => rfl) sS sF ω x mId j))
    (fun as ω => G ys as ω) (fun as ω x => hGU ys as ω x)

/-- Expose fresh uniform `ys` from `c1LensR1`/`c1LensR2` while substituting the derived `as` bit
expression in `ys` when OT `⟨sp, mId, j⟩` is already delivered with `(c', vs)` and
`chal1Data`/`chal2Data` is unset. -/
theorem c1_chal_expose_deliv {c κ mId j : ℕ} {β : Type*} (p2 : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ)
    (sS : HComMulSimState) (sF : HComMulState) (es : List Bool)
    {c' : Bool} {vs : List Bool}
    (hcdN : (if p2 then sS.chal2Data mId j else sS.chal1Data mId j) = none)
    (hdelS : c1OTDeliv sS mId j = some (c', vs))
    (G : List Bool → List Bool → C1CoinSpace c κ → PMF β)
    (hGR : ∀ ys as ω x, G ys as ((if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩
        else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = G ys as ω) :
    (PMF.uniformOfFintype (C1CoinSpace c κ)).bind (fun ω =>
      G (List.ofFn fun t : Fin (mulCheckReps κ) =>
          c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
            (es.getD t.val false && c1EffR c κ sS sF ω mId))
        (List.ofFn fun t : Fin (mulCheckReps κ) =>
          c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
            (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) ω) =
    (uniformList (mulCheckReps κ)).bind fun ys =>
      (PMF.uniformOfFintype (C1CoinSpace c κ)).bind fun ω =>
        G ys (List.ofFn fun t : Fin (mulCheckReps κ) =>
          ((vs.getD ((if p2 then mulCheckReps κ else 0) + t.val + 1) false ^^
              (es.getD t.val false && vs.getD 0 false)) ^^
            (ys.getD t.val false && c'))) ω := by
  let LR := if p2 then c1LensR2 c κ ⟨mId, hm⟩ ⟨j, hj⟩ else c1LensR1 c κ ⟨mId, hm⟩ ⟨j, hj⟩
  have has : ∀ ω, (List.ofFn fun t : Fin (mulCheckReps κ) =>
        c1EffMU c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val + 1) ^^
          (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)) =
      List.ofFn fun t : Fin (mulCheckReps κ) =>
        ((vs.getD ((if p2 then mulCheckReps κ else 0) + t.val + 1) false ^^
            (es.getD t.val false && vs.getD 0 false)) ^^
          ((List.ofFn fun t : Fin (mulCheckReps κ) =>
            c1EffMR c κ sS sF ω mId j ((if p2 then mulCheckReps κ else 0) + t.val) ^^
              (es.getD t.val false && c1EffR c κ sS sF ω mId)).getD t.val false && c')) :=
    fun ω => congrArg List.ofFn (funext fun t => by
      rw [List.getD_ofFn_eq_dite]
      simp only [t.isLt, ↓reduceDIte]
      exact c1_chal_as_der_eq p2 hm hj sF es hcdN hdelS ω t)
  simp_rw [has, c1_chal_ys_eq p2 hm hj sS sF es hcdN]
  exact LR.uniform_expose_xor_uniformList
    (fun ω t => es.getD t.val false && c1EffR c κ sS sF ω mId)
    (fun ω x => funext fun t => by
      cases p2 <;> simp only [LR, c1LensR1, c1LensR2, StateLens.comp, ↓reduceIte,
        Bool.false_eq_true] <;> rw [c1EffR_set_c1LensSub ⟨mId, hm⟩ ⟨j, hj⟩])
    (fun ys ω => G ys (List.ofFn fun t : Fin (mulCheckReps κ) =>
      ((vs.getD ((if p2 then mulCheckReps κ else 0) + t.val + 1) false ^^
          (es.getD t.val false && vs.getD 0 false)) ^^
        (ys.getD t.val false && c'))) ω)
    (fun ys ω x => hGR ys _ ω x)

/-- Evaluate simulator sampling of `(ys, as)` via `sampleOrDeriveA` when OT is undelivered. -/
theorem c1_simEval_sampleOrDeriveA_undeliv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (vShift : ℕ) (otSt : FixedLenOTState) (hdel : otSt.ot.delivered = false) (es : List Bool)
    (k : List Bool → List Bool → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState))
    (sF : HComMulState) :
    simEval cap κ C simOutTag (do
      let ys ← ProbOracleComp.sample (uniformBits (mulCheckReps κ))
      let as ← sampleOrDeriveA (mulCheckReps κ) vShift C otSt es ys
      k ys as) sF =
    (uniformList (mulCheckReps κ)).bind fun ys =>
      (uniformList (mulCheckReps κ)).bind fun as => simEval cap κ C simOutTag (k ys as) sF := by
  rw [simEval_sample_bind simOutTag, eval_uniformBits]
  congr 1
  funext ys
  simp only [sampleOrDeriveA, hdel, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [simEval_sample_bind simOutTag, eval_uniformBits]

/-- Evaluate simulator sampling of `(ys, as)` via `sampleOrDeriveA` when OT is delivered with
`(c', msgs)`. -/
theorem c1_simEval_sampleOrDeriveA_deliv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C) (vShift : ℕ) (otSt : FixedLenOTState)
    {c' : Bool} {msgs : OTMessages (List Bool)}
    (hdel : otSt.ot.delivered = true) (hab : otSt.ot.aborted = false)
    (hrc : otSt.ot.receiverChoice = some c') (hms : otSt.ot.senderMsgs = some msgs)
    (es : List Bool)
    (k : List Bool → List Bool → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState))
    (sF : HComMulState) :
    let vs := msgs.select c'
    simEval cap κ C simOutTag (do
      let ys ← ProbOracleComp.sample (uniformBits (mulCheckReps κ))
      let as ← sampleOrDeriveA (mulCheckReps κ) vShift C otSt es ys
      k ys as) sF =
    (uniformList (mulCheckReps κ)).bind fun ys =>
      simEval cap κ C simOutTag (k ys (List.ofFn fun t : Fin (mulCheckReps κ) =>
        ((vs.getD (vShift + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
          (ys.getD t.val false && c')))) sF := by
  rw [simEval_sample_bind simOutTag, eval_uniformBits]
  congr 1
  funext ys
  simp only [sampleOrDeriveA, h1, hdel, decide_true, Bool.true_and, ↓reduceIte, hrc,
    OTState.receiverOutput, hab, Bool.false_eq_true, hms, pure_bind]

/-- Opening a challenge pair (`p2 = false` for sub-check 1, `p2 = true` for sub-check 2) on
`splitHCom` produces the simulator's `setOpenedPairLoop` state with the effective `(ys, as)`
vectors and leaves `c1Eff` unchanged after caching `(es, ys, as)`. -/
theorem c1_openCheckPair_chal_eq {c κ mId j : ℕ} {C : Finset (Fin 2)} (p2 : Bool)
    (h0 : (0 : Fin 2) ∉ C) (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS sS' : HComMulSimState} (sF : HComMulState) (es : List Bool) (ω : C1CoinSpace c κ)
    (hRS : ((sS.hcom.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmRS : ∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmUS : ∀ t < mulOTLen κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true)
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req) (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hot : sS'.ot = sS.ot)
    (hcd1 : sS'.chal1Data = if p2 then sS.chal1Data else
      Function.update sS.chal1Data mId (Function.update (sS.chal1Data mId) j
        (some (es,
          List.ofFn (fun t : Fin (mulCheckReps κ) =>
            c1EffMR c κ sS sF ω mId j (if p2 then mulCheckReps κ + t.val else t.val) ^^
              (es.getD t.val false && c1EffR c κ sS sF ω mId)),
          List.ofFn (fun t : Fin (mulCheckReps κ) =>
            c1EffMU c κ sS sF ω mId j (if p2 then mulCheckReps κ + t.val + 1 else t.val + 1) ^^
              (es.getD t.val false && c1EffU0 c κ sS sF ω mId j))))))
    (hcd2 : sS'.chal2Data = if p2 then
      Function.update sS.chal2Data mId (Function.update (sS.chal2Data mId) j
        (some (es,
          List.ofFn (fun t : Fin (mulCheckReps κ) =>
            c1EffMR c κ sS sF ω mId j (if p2 then mulCheckReps κ + t.val else t.val) ^^
              (es.getD t.val false && c1EffR c κ sS sF ω mId)),
          List.ofFn (fun t : Fin (mulCheckReps κ) =>
            c1EffMU c κ sS sF ω mId j (if p2 then mulCheckReps κ + t.val + 1 else t.val + 1) ^^
              (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)))))
      else sS.chal2Data) :
    let K := mulCheckReps κ
    let ys := List.ofFn fun t : Fin K =>
      c1EffMR c κ sS sF ω mId j (if p2 then K + t.val else t.val) ^^
        (es.getD t.val false && c1EffR c κ sS sF ω mId)
    let as := List.ofFn fun t : Fin K =>
      c1EffMU c κ sS sF ω mId j (if p2 then K + t.val + 1 else t.val + 1) ^^
        (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)
    let linY := if p2 then linY2 c κ mId j else linY1 c κ mId j
    let linA := if p2 then linA2 c κ mId j else linA1 c κ mId j
    openCheckPairPure linY linA es K
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c1Eff c κ sS sF ω).aux c κ)) =
      splitHCom c (c + c * mulSlotStride κ) C (setOpenedPairLoop linY linA es ys as K sS.hcom)
        sF.hcomAnd ((c1Eff c κ sS' sF ω).aux c κ) ∧
    c1Eff c κ sS' sF ω = c1Eff c κ sS sF ω := by
  dsimp only
  set K := mulCheckReps κ
  set ys : List Bool := List.ofFn fun t : Fin K =>
    c1EffMR c κ sS sF ω mId j (if p2 then K + t.val else t.val) ^^
      (es.getD t.val false && c1EffR c κ sS sF ω mId)
  set as : List Bool := List.ofFn fun t : Fin K =>
    c1EffMU c κ sS sF ω mId j (if p2 then K + t.val + 1 else t.val + 1) ^^
      (es.getD t.val false && c1EffU0 c κ sS sF ω mId j)
  have hmatch : c1Eff c κ sS' sF ω = c1Eff c κ sS sF ω :=
    c1_eff_chal_match p2 hm hj sF es ys as ω hreq hbd hot hcd1 hcd2
      (fun t ht => by cases p2 <;> simp only [ys, List.getD_ofFn_eq_dite, K, ht, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add])
      (fun t ht => by cases p2 <;> simp only [as, List.getD_ofFn_eq_dite, K, ht, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add])
  refine ⟨?_, hmatch⟩
  rw [hmatch]
  cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact c1_openCheckPair_splitHCom h0 hj sS.hcom sF.hcomAnd (c1Eff c κ sS sF ω) id
      (fun _ ht => by
        dsimp only [id]
        omega) (linY1 c κ mId j) (linA1 c κ mId j)
      es ys as hRS hmRS hmUS (fun _ _ => rfl) (fun _ _ => rfl)
      (fun t ht => by simp [ys, ht, K, c1Eff])
      (fun t ht => by simp [as, ht, K, c1Eff, c1EffMU])
  · exact c1_openCheckPair_splitHCom h0 hj sS.hcom sF.hcomAnd (c1Eff c κ sS sF ω) (K + ·)
      (fun _ _ => by omega) (linY2 c κ mId j) (linA2 c κ mId j)
      es ys as hRS hmRS hmUS (fun _ _ => rfl) (fun _ _ => rfl)
      (fun t ht => by simp [ys, ht, K, c1Eff])
      (fun t ht => by simp [as, ht, K, c1Eff, c1EffMU])

/-- Preserve `C1Inv` across `setOpenedPairLoop` and per-session `P0SameAt` updates. -/
theorem c1_inv_setOpenedPairLoop {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS sS' : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv c κ C (sS, sF)) (linY linA : ℕ → Bool → List ℕ)
    (es ys as : List Bool) (n : ℕ)
    (hhc : sS'.hcom = setOpenedPairLoop linY linA es ys as n sS.hcom)
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hrb : sS'.hyb.p0.rBit = sS.hyb.p0.rBit)
    (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hot : sS'.ot = sS.ot)
    (hoth : ∀ m, m ≠ mId → P0SameAt sS sS' m)
    (hself : sS'.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 →
      C1SessInv c κ { sS with hcom := sS'.hcom } sF mId →
      C1SessInv c κ sS' sF mId) :
    C1Inv c κ C (sS', sF) := by
  obtain ⟨hbits, hb1⟩ := setOpenedPairLoop_bits_other linY linA es ys as n sS.hcom
  have hb0' : (sS'.hcom.hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits := hhc ▸ hbits 0
  have hb1' : sS'.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 := hhc ▸ hb1
  exact hInv.updateAt mId hInv.corruptEq
    (hhc ▸ SplitHComInv.setOpenedPairLoopS h0 linY linA es ys as n hInv.hcom)
    ⟨hot ▸ hInv.ot.msgLen, fun s hs => hreq ▸ hod ▸ hInv.ot.sendImp s (hot ▸ hs),
      hot ▸ hInv.ot.delivImp⟩
    (fun id hge hid => hrb ▸ hod ▸ hInv.bank0Supp id hge (hb0' ▸ hid))
    (hb0' ▸ OptExt.refl _) (hb1' ▸ OptExt.refl _) (OptExt.refl _)
    hoth (fun _ _ => rfl) (fun _ _ _ => by simp only [c1OTDeliv, hreq, hot])
    (hself hb1' ((hInv.sess mId).frame (sS' := { sS with hcom := sS'.hcom }) (sF' := sF)
      {} rfl (fun _ => rfl) (hb0' ▸ OptExt.refl _) (hb1' ▸ OptExt.refl _) (OptExt.refl _)))

/-! ### Action 3: `respondChal1` -/

private def c1RespondChal1State (c κ mId j : ℕ) (sS : HComMulSimState)
    (es ys as : List Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      chal1Done := Function.update sS.hyb.p0.chal1Done mId
        (Function.update (sS.hyb.p0.chal1Done mId) j true) } }
    hcom := setOpenedPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es ys as (mulCheckReps κ) sS.hcom
    chal1Data := Function.update sS.chal1Data mId
      (Function.update (sS.chal1Data mId) j (some (es, ys, as))) }

private theorem c1_respondChal1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (hodS : (sS.hyb.p0.otData mId j).isSome = true) (es ys as : List Bool)
    (hcons : ∀ c' vs, c1OTDeliv sS mId j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as) :
    C1Inv c κ C (c1RespondChal1State c κ mId j sS es ys as, sF) :=
  c1_inv_setOpenedPairLoop h0 hInv (linY1 c κ mId j) (linA1 c κ mId j)
    es ys as (mulCheckReps κ) rfl rfl rfl rfl rfl
    (fun _ hmm =>
      { chal1Done := Function.update_of_ne hmm _ _, cd1 := Function.update_of_ne hmm _ _ })
    (fun _ hfr => { hfr with
      chal1Eq := fun k => by
        by_cases hkj : k = j
        · simp [c1RespondChal1State, hkj]
        · simpa [c1RespondChal1State, Function.update_of_ne hkj] using (hInv.sess mId).chal1Eq k
      chal1Imp := fun k e' y' a' hc => by
        simp only [c1RespondChal1State, Function.update_self] at hc
        by_cases hkj : k = j
        · subst hkj
          rcases (by simpa using hc : es = e' ∧ ys = y' ∧ as = a') with ⟨rfl, rfl, rfl⟩
          exact ⟨hodS, hcons⟩
        · exact hfr.chal1Imp k e' y' a' (by simpa [Function.update_of_ne hkj] using hc) })

/-- `C1Step` for honest party-`0` action `respondChal1` (proved via exact kernel intertwining,
consuming no `c1Budget`). -/
theorem c1_step_respondChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.respondChal1 mId j es)))) (sS, sF) :=
  c1_mid_guard h0 hInv (.inr (.inr ⟨mId, j, es, rfl⟩)) fun hg => by
    let K := mulCheckReps κ
    dsimp only [c1MidGuard] at hg
    have ⟨⟨⟨⟨⟨hm, hj⟩, hodS⟩, hc1F⟩, _⟩, _⟩ :
        ((((mId < cap κ ∧ j < K) ∧ (sS.hyb.p0.otData mId j).isSome = true) ∧
          sS.hyb.p0.chal1Done mId j = false) ∧ es.length = K) ∧
          sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
    obtain ⟨_, hrbS, hmRS, hmUS⟩ := hs.otDataImp j hodS
    obtain ⟨_, hreqIS, hRS⟩ := hs.rBitImp hrbS
    rcases Option.isSome_iff_exists.mp hreqIS with ⟨sp, hreqS⟩
    have hcd1N : sS.chal1Data mId j = none :=
      Option.not_isSome_iff_eq_none.mp (by simpa [hc1F] using hs.chal1Eq j)
    let mkS := c1RespondChal1State (cap κ) κ mId j sS es
    let ysOf (ω : C1CoinSpace (cap κ) κ) := List.ofFn fun t : Fin K =>
      c1EffMR (cap κ) κ sS sF ω mId j t.val ^^ (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
    let asOf (ω : C1CoinSpace (cap κ) κ) := List.ofFn fun t : Fin K =>
      c1EffMU (cap κ) κ sS sF ω mId j (t.val + 1) ^^
        (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
    let realOut (ys as : List Bool) (ω : C1CoinSpace (cap κ) κ) :
        PMF (HComMulExecSpec (.inr (.inr (.outer (.respondChal1 mId j es)))) × HComMulRealState) :=
      PMF.pure (.inr (.inl .ack),
        mkRealState (cap κ) κ C (mkS ys as) sF (c1Eff (cap κ) κ (mkS ys as) sF ω))
    have hreal (ω) : Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.respondChal1 mId j es))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
        realOut (ysOf ω) (asOf ω) ω := by
      obtain ⟨hopen, hmatch⟩ := c1_openCheckPair_chal_eq false h0 hm hj
        (sS' := mkS (ysOf ω) (asOf ω)) sF es ω hRS hmRS hmUS rfl rfl rfl rfl rfl
      rw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
        Option.isSome_map, hg]
      rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _), realOuterEval_pure]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
        (by
          rw [hmatch]
          simp only [mkRealState, h0, h1, ↓reduceIte, mkP0, mkS, c1RespondChal1State])
        (Prod.ext hopen (congrArg (splitOT κ C sS.ot) hmatch.symm))))
    have hindep ys as ω x :
        c1Eff (cap κ) κ (mkS ys as) sF ((c1LensR1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
          c1Eff (cap κ) κ (mkS ys as) sF ω ∧
        c1Eff (cap κ) κ (mkS ys as) sF ((c1LensU1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
          c1Eff (cap κ) κ (mkS ys as) sF ω := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        c1_eff_set_chal_eq false hm hj (mkS ys as) sF (by simp [mkS, c1RespondChal1State]) ω x
    have hsimBase : Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
          (.inr (.inr (.outer (.respondChal1 mId j es))))).run (sS, sF)) =
        simEval cap κ C simOutTag (do
          let ys ← ProbOracleComp.sample (uniformBits K)
          let as ← sampleOrDeriveA K 0 C (sS.ot ⟨sp, mId, j⟩) es ys
          pure (.ack, mkS ys as)) sF :=
      (closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl).trans
        (by
          simp only [hComMulSimNetP0, h0, ↓reduceIte, hg, hreqS, K]
          rfl)
    cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
    · have hdelN : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreqS, hdel]
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.respondChal1 mId j es))))).run (sS, sF)) =
          (uniformList K).bind fun ys => (uniformList K).bind fun as =>
            PMF.pure (.inr (.inl .ack), (mkS ys as, sF)) :=
        hsimBase.trans ((c1_simEval_sampleOrDeriveA_undeliv 0 _ hdel es _ sF).trans
          (by simp [simEval_pure, K]))
      refine budgetedKernelStep_of_exact_eq (mkKernel_step_of_eq hsim ?_) hsim fun y hy => ?_
      · have hex := c1_chal_expose_undeliv false hm hj sS sF es hcd1N hdelN realOut
          (fun ys as ω x => by
            simp only [realOut, Bool.false_eq_true, ↓reduceIte, (hindep ys as ω x).1])
          (fun ys as ω x => by
            simp only [realOut, Bool.false_eq_true, ↓reduceIte, (hindep ys as ω x).2])
        dsimp only [ysOf, asOf, realOut, K] at hex ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hex
        simp only [hreal, PMF.bind_bind, PMF.pure_bind]
        exact hex
      · supp_cases hy with ⟨ys, _, as, _, hy⟩
        subst hy
        exact ⟨c1_respondChal1_inv h0 hInv hodS es ys as
          (fun _ _ hd => nomatch hdelN.symm.trans hd), le_rfl⟩
    · obtain ⟨habOT, hrcS, msgs, hmsgs, _, _⟩ := hInv.ot.delivImp ⟨sp, mId, j⟩ hdel
      dsimp only at habOT hrcS hmsgs
      rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
      let vs := msgs.select c'
      let derA (ys : List Bool) := List.ofFn fun t : Fin K =>
        ((vs.getD (0 + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
          (ys.getD t.val false && c'))
      have hdelS : c1OTDeliv sS mId j = some (c', vs) := by
        simp [c1OTDeliv, hreqS, hdel, hrc, hmsgs, vs]
      have hsim : Machine.closeEval
          (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
            (.inr (.inr (.outer (.respondChal1 mId j es))))).run (sS, sF)) =
          (uniformList K).bind fun ys => PMF.pure (.inr (.inl .ack), (mkS ys (derA ys), sF)) :=
        hsimBase.trans ((c1_simEval_sampleOrDeriveA_deliv h1 0 _ hdel habOT hrc hmsgs es _ sF).trans
          (by simp [simEval_pure, K, derA, vs]))
      refine budgetedKernelStep_of_exact_eq (mkKernel_step_of_eq hsim ?_) hsim fun y hy => ?_
      · have hex := c1_chal_expose_deliv false hm hj sS sF es hcd1N hdelS realOut
          (fun ys as ω x => by
            simp only [realOut, Bool.false_eq_true, ↓reduceIte, (hindep ys as ω x).1])
        dsimp only [ysOf, asOf, realOut, derA, vs, K] at hex ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hex
        simp only [hreal, Nat.zero_add, PMF.bind_bind, PMF.pure_bind]
        exact hex
      · supp_cases hy with ⟨ys, _, hy⟩
        subst hy
        refine ⟨c1_respondChal1_inv h0 hInv hodS es ys (derA ys) fun _ _ hd t ht => ?_, le_rfl⟩
        rcases Prod.mk.inj (Option.some.inj (hdelS.symm.trans hd)) with ⟨rfl, rfl⟩
        simp [derA, ht, K]

end Cslib.Crypto.Protocols.UC
