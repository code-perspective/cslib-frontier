/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Early
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1Mid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Corrupt-Party-`1` `sendChal2` Soundness Step (`hComMulProtocol`)

Proves `c1_step_sendChal2` for `0 ∉ C ∧ 1 ∈ C`, handling the three mutually exclusive `2⁻ᴷ` bad
events on `(es, ys, as)`:
1. OT not yet delivered: unique bad `as` given `(es, ys)`.
2. OT delivered with `c' ≠ c_com`: unique bad `ys` given `es`.
3. OT delivered with `c' = c_com` and `vs[0] ≠ v_com[0]`: unique bad `es`.

## Main results

* `Cslib.Crypto.Protocols.UC.c1_step_sendChal2`: `C1Step` for `sendChal2` consuming at most one
  `2⁻ᴷ` unit of `c1Budget`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

private theorem c1_bad_y_unique {vt v0 vt' v0' c' cCom e y : Bool} (hc : c' ≠ cCom)
    (heq : ((vt ^^ (e && v0)) ^^ (y && c')) = ((vt' ^^ (e && v0')) ^^ (y && cCom))) :
    y = ((vt ^^ vt') ^^ (e && (v0 ^^ v0'))) := by
  revert vt v0 vt' v0' c' cCom e y
  decide

private theorem c1_bad_e_unique {vt v0 vt' v0' c e y : Bool} (hv : v0 ≠ v0')
    (heq : ((vt ^^ (e && v0)) ^^ (y && c)) = ((vt' ^^ (e && v0')) ^^ (y && c))) :
    e = (vt ^^ vt') := by
  revert vt v0 vt' v0' c e y
  decide

private theorem c1_exists_ne_of_ne_ofFn {K : ℕ} {ls : List Bool} {g : Fin K → Bool}
    (hls : ls ∈ (uniformList K).support) (hne : ls ≠ List.ofFn g) :
    ∃ (t : ℕ) (ht : t < K), ls.getD t false ≠ g ⟨t, ht⟩ := by
  by_contra hall
  push Not at hall
  exact hne ((List.ofFn_getD_eq_of_length false (length_of_mem_support_uniformList hls)).symm.trans
    (congrArg List.ofFn (funext fun t => hall t.val t.isLt)))

private def c1Chal2NextState (c κ mId j : ℕ) (sS : HComMulSimState)
    (es ys as : List Bool) : HComMulSimState :=
  { sS with
    hyb := { sS.hyb with p0 := { sS.hyb.p0 with
      chal2 := Function.update sS.hyb.p0.chal2 mId
        (Function.update (sS.hyb.p0.chal2 mId) j (some es)) } }
    hcom := setOpenedPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es ys as (mulCheckReps κ) sS.hcom
    chal2Data := Function.update sS.chal2Data mId
      (Function.update (sS.chal2Data mId) j (some (es, ys, as))) }

private theorem c1_sendChal2_real_eq {cap : ℕ → ℕ} {κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (habF : sS.hyb.p0.aborted mId = false)
    (hc2N : sS.hyb.p0.chal2 mId j = none) (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (ω : C1CoinSpace (cap κ) κ) :
    let K := mulCheckReps κ
    let ysOf := fun es : List Bool => List.ofFn fun t : Fin K =>
      c1EffMR (cap κ) κ sS sF ω mId j (K + t.val) ^^
        (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
    let asOf := fun es : List Bool => List.ofFn fun t : Fin K =>
      c1EffMU (cap κ) κ sS sF ω mId j (K + t.val + 1) ^^
        (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
    Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer (.sendChal2 mId j))))).run
        (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
      if (sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
          some (.committed (slotChoiceC (cap κ) κ mId j)) &&
          pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom then
        (uniformList K).bind fun es =>
          let s' := c1Chal2NextState (cap κ) κ mId j sS es (ysOf es) (asOf es)
          PMF.pure (.inr (.inl (.challenge (some es))),
            mkRealState (cap κ) κ C s' sF (c1Eff (cap κ) κ s' sF ω))
      else
        PMF.pure (.inr (.inl (.challenge none)),
          mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω)) := by
  dsimp only
  have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
  obtain ⟨_, hrbS, hmRS, hmUS⟩ := hs.otDataImp j hodS
  obtain ⟨_, _, hRS⟩ := hs.rBitImp hrbS
  refine (closeEval_real_outer cap κ C _ _).trans ?_
  simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, h1, ↓reduceIte, mkP0,
    hm, hj, habF, decide_true, Bool.not_false, Bool.and_self, hc2N, Option.isSome_map, hodS]
  rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h0 _ _)]
  simp only [(hcomAnd_stepInput_snd_query 0 _).1,
    splitHCom_queryCommit_aux hInv.hcom _ 0 (c_le_slotChoiceC _ _ _ _)]
  rw [realOuterEval_bind_of_pure (runFrom_eager_pollCommits h0 _ _ _)]
  simp only [splitHCom_pollCommits_aux _ 0 _ _ (fun t _ => c_le_slotRecvV _ _ _ _ t)]
  split_ifs
  · rw [realOuterEval_sample_bind, eval_uniformBits]
    refine congrArg (PMF.bind _) (funext fun es => ?_)
    rw [realOuterEval_bind_of_pure (runFrom_eager_openCheckPair h0 _ _ _ _ _), realOuterEval_pure]
    obtain ⟨hopen, hmatch⟩ := c1_openCheckPair_chal_eq true h0 hm hj
      (sS' := c1Chal2NextState (cap κ) κ mId j sS es _ _) sF es ω hRS hmRS hmUS
      rfl rfl rfl rfl rfl
    simp only [↓reduceIte] at hopen hmatch
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ (Prod.ext hopen ?_)))
    · exact congrArg (fun ef => (⟨{ mkP0 κ sS.hyb.p0 sF ef with
        chal2 := Function.update sS.hyb.p0.chal2 mId
          (Function.update (sS.hyb.p0.chal2 mId) j (some es)) },
        sS.hyb.p1⟩ : HComMulHybridState)) hmatch.symm
    · exact congrArg (splitOT κ C sS.ot) hmatch.symm
  · exact realOuterEval_pure _ _ _

private theorem c1_sendChal2_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (hbC : ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).isSome = true)
    (hbV : ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId j t)).isSome = true)
    (es ys as : List Bool)
    (hcons : ∀ c' vs, c1OTDeliv sS mId j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as)
    (hgood : c1Chal2Good c κ mId j sS es ys as) :
    C1Inv c κ C (c1Chal2NextState c κ mId j sS es ys as, sF) := by
  have hs : C1SessInv c κ sS sF mId := hInv.sess mId
  exact c1_inv_setOpenedPairLoop h0 hInv (linY2 c κ mId j) (linA2 c κ mId j)
    es ys as (mulCheckReps κ) rfl rfl rfl rfl rfl
    (fun _ hmm =>
      { chal2 := Function.update_of_ne hmm _ _, cd2 := Function.update_of_ne hmm _ _ })
    (fun hb1 hfr => { hfr with
      chal2Eq := fun k => by
        by_cases hkj : k = j
        · simp [c1Chal2NextState, hkj]
        · simpa [c1Chal2NextState, Function.update_of_ne hkj] using hs.chal2Eq k
      chal2Imp := fun k e' y' a' hc => by
        simp only [c1Chal2NextState, Function.update_self] at hc
        by_cases hkj : k = j
        · subst hkj
          rcases (by simpa using hc : es = e' ∧ ys = y' ∧ as = a') with ⟨rfl, rfl, rfl⟩
          exact ⟨hodS, hb1 ▸ hbC, fun t ht => hb1 ▸ hbV t ht, hcons, by
            dsimp only [c1Chal2Good, c1OTDeliv, c1Chal2NextState, c1BitC, c1BitV] at hb1 hgood ⊢
            simpa only [hb1] using hgood⟩
        · exact hfr.chal2Imp k e' y' a' (by simpa [Function.update_of_ne hkj] using hc)
      sessOkImp := fun k hk =>
        let ⟨hcd, hrest⟩ := hfr.sessOkImp k hk
        ⟨by by_cases hkj : k = j <;> simp [c1Chal2NextState, hkj, hcd], hrest⟩ })

private theorem c1_sendChal2_deliv_bound {c κ mId j : ℕ} {sS : HComMulSimState}
    {c' : Bool} {vs : List Bool} {δ ε : ℝ≥0∞}
    (hdelS : c1OTDeliv sS mId j = some (c', vs))
    (hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + δ ≤ ε)
    {f g : List Bool → List Bool → PMF Bool}
    (hstep : ∀ es ys, c1Chal2Good c κ mId j sS es ys
        (List.ofFn fun t : Fin (mulCheckReps κ) =>
          ((vs.getD (mulCheckReps κ + t.val + 1) false ^^
              (es.getD t.val false && vs.getD 0 false)) ^^
            (ys.getD t.val false && c'))) →
      CloseTo (f es ys) (g es ys) δ) :
    CloseTo ((uniformList (mulCheckReps κ)).bind fun es =>
        (uniformList (mulCheckReps κ)).bind fun ys => f es ys)
      ((uniformList (mulCheckReps κ)).bind fun es =>
        (uniformList (mulCheckReps κ)).bind fun ys => g es ys) ε := by
  let K := mulCheckReps κ
  let cCom := c1BitC c κ sS.hcom mId j
  let vCom := fun t => c1BitV c κ sS.hcom mId j t
  by_cases hcEq : c' = cCom
  · by_cases hvEq : vs.getD 0 false = vCom 0
    · peel_binds es ys
      exact (hstep es ys (Or.inr ⟨c', vs, hdelS, hcEq, hvEq⟩)).mono
        (le_trans le_add_self hbudDrop)
    · let badE : List Bool := List.ofFn fun t : Fin K =>
        vs.getD (K + t.val + 1) false ^^ vCom (K + t.val + 1)
      refine closeTo_bind_uniformList_singleton badE hbudDrop fun es hes hne =>
        CloseTo.bind_right _ fun ys _ => hstep es ys (Or.inl ?_)
      obtain ⟨t, ht, hne'⟩ := c1_exists_ne_of_ne_ofFn hes hne
      exact ⟨t, ht, fun he => hne' (c1_bad_e_unique hvEq (by
        simpa only [hcEq, List.getD_ofFn_eq_dite, ht, ↓reduceDIte] using he))⟩
  · refine CloseTo.bind_right _ fun es _ => ?_
    let badY : List Bool := List.ofFn fun t : Fin K =>
      (vs.getD (K + t.val + 1) false ^^ vCom (K + t.val + 1)) ^^
        (es.getD t.val false && (vs.getD 0 false ^^ vCom 0))
    refine closeTo_bind_uniformList_singleton badY hbudDrop fun ys hys hne =>
      hstep es ys (Or.inl ?_)
    obtain ⟨t, ht, hne'⟩ := c1_exists_ne_of_ne_ofFn hys hne
    exact ⟨t, ht, fun he => hne' (c1_bad_y_unique hcEq (by
      simpa only [List.getD_ofFn_eq_dite, ht, ↓reduceDIte] using he))⟩

private theorem c1_sendChal2_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ) (sp : MulSpec)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (habF : sS.hyb.p0.aborted mId = false)
    (hc2N : sS.hyb.p0.chal2 mId j = none) (hodS : (sS.hyb.p0.otData mId j).isSome = true)
    (hreqS : sS.hyb.p0.req mId = some sp)
    (hok : ((sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
        some (.committed (slotChoiceC (cap κ) κ mId j)) &&
        pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true) :
    C1Step cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) (sS, sF) := by
  let K := mulCheckReps κ
  have hcd2N : sS.chal2Data mId j = none :=
    Option.map_eq_none_iff.mp (((hInv.sess mId).chal2Eq j).symm.trans hc2N)
  have hbC := hInv.hcom.comDelivS 1 _
    (queryCommit_eq_committed_imp (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1))
  have hbV t (ht : t < mulOTLen κ) := hInv.hcom.comDelivS 1 _
    (queryCommit_eq_committed_imp
      ((pollCommitsPure_eq_true_iff _ _ _ _).mp (Bool.and_eq_true _ _ |>.mp hok).2 t ht))
  let mkS := c1Chal2NextState (cap κ) κ mId j sS
  let ysOf (es : List Bool) (ω : C1CoinSpace (cap κ) κ) := List.ofFn fun t : Fin K =>
    c1EffMR (cap κ) κ sS sF ω mId j (K + t.val) ^^
      (es.getD t.val false && c1EffR (cap κ) κ sS sF ω mId)
  let asOf (es : List Bool) (ω : C1CoinSpace (cap κ) κ) := List.ofFn fun t : Fin K =>
    c1EffMU (cap κ) κ sS sF ω mId j (K + t.val + 1) ^^
      (es.getD t.val false && c1EffU0 (cap κ) κ sS sF ω mId j)
  have hindep es ys as ω x :
      c1Eff (cap κ) κ (mkS es ys as) sF ((c1LensR2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff (cap κ) κ (mkS es ys as) sF ω ∧
      c1Eff (cap κ) κ (mkS es ys as) sF ((c1LensU2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) =
        c1Eff (cap κ) κ (mkS es ys as) sF ω := by
    simpa only [↓reduceIte] using c1_eff_set_chal_eq true hm hj (mkS es ys as) sF
      (by simp [mkS, c1Chal2NextState]) ω x
  have hbud es ys as :=
    c1Budget_chal2_drop (s := (sS, sF)) (s' := (mkS es ys as, sF)) hm hj es hc2N rfl
  let δ := c1Budget (cap κ) κ (mkS [] [] [], sF)
  have hbudEq es ys as : c1Budget (cap κ) κ (mkS es ys as, sF) = δ :=
    (ENNReal.add_right_inj (by simp)).mp ((hbud es ys as).trans (hbud [] [] []).symm)
  have hbudDrop : (2 : ℝ≥0∞)⁻¹ ^ K + δ ≤ c1Budget (cap κ) κ (sS, sF) := (hbud [] [] []).le
  intro k₁ k₂ hIH
  let G (es ys as : List Bool) (ω : C1CoinSpace (cap κ) κ) : PMF Bool :=
    k₁ (.inr (.inl (.challenge (some es))),
      mkRealState (cap κ) κ C (mkS es ys as) sF (c1Eff (cap κ) κ (mkS es ys as) sF ω))
  have hKBind es ys as : (PMF.uniformOfFintype (C1CoinSpace (cap κ) κ)).bind (G es ys as) =
      (c1Kernel (cap κ) κ C (mkS es ys as, sF)).bind fun t =>
        k₁ (.inr (.inl (.challenge (some es))), t) := by
    simp only [G, c1Kernel, mkKernel, pmf_norm]
  have hrealEq : (c1Kernel (cap κ) κ C (sS, sF)).bind (fun t =>
        (Machine.closeEval (((hComMulRealEager cap κ C).handle
          (.inr (.inr (.outer (.sendChal2 mId j))))).run t)).bind k₁) =
      (uniformList K).bind fun es => (PMF.uniformOfFintype (C1CoinSpace (cap κ) κ)).bind
        fun ω => G es (ysOf es ω) (asOf es ω) ω := by
    dsimp only [c1Kernel, mkKernel, G]
    refine (PMF.bind_map _ _ _).trans ?_
    simp only [Function.comp_def, c1_sendChal2_real_eq h0 h1 hInv hm hj habF hc2N hodS,
      hok, ↓reduceIte, ysOf, asOf, mkS, K]
    pmf_swap
  have hsimEq : (Machine.closeEval (((execMachine (fHComMul cap).toProtocol
        (hComMulSim cap) κ C).handle (.inr (.inr (.outer (.sendChal2 mId j))))).run
      (sS, sF))).bind k₂ =
      (uniformList K).bind fun es => (simEval cap κ C simOutTag (do
        let ys ← ProbOracleComp.sample (uniformBits K)
        let as ← sampleOrDeriveA K K C (sS.ot ⟨sp, mId, j⟩) es ys
        pure (.challenge (some es), mkS es ys as)) sF).bind k₂ :=
    (congrArg (PMF.bind · k₂)
      (closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP0 (cap κ) κ C _ sS) rfl)).trans
      (by
        simp only [hComMulSimNetP0, h0, hm, hj, habF, decide_true, Bool.not_false, Bool.and_self,
          ↓reduceIte, hc2N, hodS, hreqS, hok, K, simEval_sample_bind, eval_uniformBits,
          PMF.bind_bind]
        rfl)
  refine Eq.mp (congrArg₂ (CloseTo · · (c1Budget (cap κ) κ (sS, sF))) hrealEq.symm hsimEq.symm) ?_
  cases hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered
  · have hdelN : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreqS, hdel]
    have hexp es := by
      simpa only [↓reduceIte] using c1_chal_expose_undeliv true hm hj sS sF es hcd2N hdelN (G es)
        (fun ys as ω x => by
          dsimp only [G]
          simp only [↓reduceIte, (hindep es ys as ω x).1])
        (fun ys as ω x => by
          dsimp only [G]
          simp only [↓reduceIte, (hindep es ys as ω x).2])
    dsimp only [ysOf, asOf, K]
    simp_rw [hexp, hKBind, c1_simEval_sampleOrDeriveA_undeliv (mulCheckReps κ) _ hdel,
      simEval_pure, PMF.bind_bind, PMF.pure_bind]
    peel_binds es ys
    refine closeTo_bind_uniformList_singleton (List.ofFn fun t : Fin K =>
        ((c1BitV (cap κ) κ sS.hcom mId j (K + t.val + 1) ^^
            (es.getD t.val false && c1BitV (cap κ) κ sS.hcom mId j 0)) ^^
          (ys.getD t.val false && c1BitC (cap κ) κ sS.hcom mId j)))
      hbudDrop fun as has hne => ?_
    obtain ⟨t, ht, hne'⟩ := c1_exists_ne_of_ne_ofFn has hne
    exact (hIH _ _ (c1_sendChal2_inv h0 hInv hodS hbC hbV es ys as
      (fun _ _ hd => nomatch hdelN.symm.trans hd) (Or.inl ⟨t, ht, hne'⟩))).mono (hbudEq es ys as).le
  · obtain ⟨habOT, hrcS, msgs, hmsgs, _, _⟩ := hInv.ot.delivImp ⟨sp, mId, j⟩ hdel
    dsimp only at habOT hrcS hmsgs
    rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
    let vs := msgs.select c'
    let derA (es ys : List Bool) := List.ofFn fun t : Fin K =>
      ((vs.getD (K + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
        (ys.getD t.val false && c'))
    have hdelS : c1OTDeliv sS mId j = some (c', vs) := by
      simp [c1OTDeliv, hreqS, hdel, hrc, hmsgs, vs]
    have hexp es := by
      simpa only [↓reduceIte] using c1_chal_expose_deliv true hm hj sS sF es hcd2N hdelS (G es)
        (fun ys as ω x => by
          dsimp only [G]
          simp only [↓reduceIte, (hindep es ys as ω x).1])
    dsimp only [ysOf, asOf, K]
    simp_rw [hexp, hKBind,
      c1_simEval_sampleOrDeriveA_deliv h1 (mulCheckReps κ) _ hdel habOT hrc hmsgs,
      simEval_pure, PMF.bind_bind, PMF.pure_bind]
    exact c1_sendChal2_deliv_bound hdelS hbudDrop fun es ys hgood =>
      (hIH _ _ (c1_sendChal2_inv h0 hInv hodS hbC hbV es ys (derA es ys)
        (fun _ _ hd t ht => by
          rcases Prod.mk.inj (Option.some.inj (hdelS.symm.trans hd)) with ⟨rfl, rfl⟩
          simp only [derA, List.getD_ofFn_eq_dite, K, ht, ↓reduceDIte])
        hgood)).mono (hbudEq es ys (derA es ys)).le

/-- `C1Step` for `sendChal2`, consuming at most `(2 : ℝ≥0∞)⁻¹ ^ (κ + 1)` of `c1Budget`. -/
theorem c1_step_sendChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.outer (.sendChal2 mId j)))) (sS, sF) := by
  by_cases hg : (decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
      !sS.hyb.p0.aborted mId) = true
  · have ⟨⟨hm, hj⟩, habF⟩ : (mId < cap κ ∧ j < mulCheckReps κ) ∧
        sS.hyb.p0.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
    cases hc2 : sS.hyb.p0.chal2 mId j with
    | some es =>
      exact budgetedKernelStep_outer_noop_pure hInv (.challenge (some es)) rfl
        (by simp only [hComMulSimNetP0, h0, hg, hc2, ↓reduceIte])
        fun _ => by
          simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2]
    | none =>
      by_cases hod : (sS.hyb.p0.otData mId j).isSome = true
      · have hs : C1SessInv (cap κ) κ sS sF mId := hInv.sess mId
        rcases Option.isSome_iff_exists.mp (hs.rBitImp (hs.otDataImp j hod).2.1).2.1 with
          ⟨sp, hreqS⟩
        by_cases hok : ((sS.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ mId j))).1 ==
            some (.committed (slotChoiceC (cap κ) κ mId j)) &&
            pollCommitsPure 0 (slotRecvV (cap κ) κ mId j) (mulOTLen κ) sS.hcom) = true
        · exact c1_sendChal2_active h0 h1 mId j sp hInv hm hj habF hc2 hod hreqS hok
        · exact c1Step_noop (r := .inr (.inl (.challenge none))) hInv
            (closeEval_sim_outer_pure rfl (by
              simp only [hComMulSimNetP0, h0, hg, hc2, hod, hreqS, hok, Bool.false_eq_true,
                ↓reduceIte]))
            fun ω => by
              simpa only [hok, Bool.false_eq_true, ↓reduceIte] using
                c1_sendChal2_real_eq h0 h1 hInv hm hj habF hc2 hod ω
      · exact budgetedKernelStep_outer_noop_pure hInv (.challenge none) rfl
          (by simp only [hComMulSimNetP0, h0, hg, hc2, hod, Bool.false_eq_true, ↓reduceIte])
          fun _ => by
            simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg, hc2,
              Option.isSome_map, hod, Bool.false_eq_true]
  · exact budgetedKernelStep_outer_noop_pure hInv (.challenge none) rfl
      (by simp only [hComMulSimNetP0, h0, hg, Bool.false_eq_true, ↓reduceIte])
      fun _ => by
        simp only [hComMulNetHandle, hComMulNetP0, mkRealState, h0, ↓reduceIte, mkP0, hg,
          Bool.false_eq_true]

end Cslib.Crypto.Protocols.UC
