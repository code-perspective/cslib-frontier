/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0Early
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Corrupt-Party-`0` Barrier and Consistency-Check Steps (`hComMulProtocol`)

Let `K := mulCheckReps κ = κ + 1`. Proves `C0Step` for the four middle honest party-`1` actions
when `0 ∈ C` (and unconditionally across `C` for `sendChal1`, handling `1 ∈ C` as a no-op) in
the `(fHComAnd, fotFixedLen.multiSession)`-hybrid, static-corruption, pull-only, call-bounded UC
model, as an intermediate step toward `#1212` (not asymptotic `Realizes`).

## Main results

* `c0_step_check0Com`: the `2⁻ᴷ` barrier (partial row exposure keeping `j*` hidden when
  `c0HonestIdx` is `some j*`, or full row exposure excluding `c0BadChoices` when it is `none`).
* `c0_step_sendChal1`: excludes the unique `c0BadChal1` with probability `2⁻ᴷ` when
  `c0BaseOk = false`.
* `c0_step_p1_abort`: shared party-`1` abort-on-failure transition.
* `c0_step_verifyChal1`: soundness of Sub-check 1.
* `c0_step_respondChal2`: soundness and `openB2Pure` agreement for Sub-check 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Shared corrupt-party-`0` middle guard -/

private def c0MidGuard (c κ : ℕ) (q : MulNetQ) (p1 : MulP1State) : Bool :=
  let K := mulCheckReps κ
  match q with
  | .check0Com m j => decide (m < c) && decide (j < K) && (p1.recvV m j).isSome &&
    !p1.ready0 m j && !p1.aborted m
  | .sendChal1 m j => decide (m < c) && decide (j < K) && !p1.aborted m
  | .verifyChal1 m j =>
    decide (m < c) && decide (j < K) && (p1.check1Ok m j).isNone && !p1.aborted m
  | .respondChal2 m j es => decide (m < c) && decide (j < K) &&
    (p1.check1Ok m j == some true) && (p1.check2Ok m j).isNone &&
    decide (es.length = K) && !p1.aborted m
  | _ => false

private theorem c0_mid_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq4 : (∃ m j, q = .check0Com m j) ∨ (∃ m j, q = .sendChal1 m j) ∨
      (∃ m j, q = .verifyChal1 m j) ∨ (∃ m j es, q = .respondChal2 m j es))
    (htrue : (1 : Fin 2) ∉ C → c0MidGuard (cap κ) κ q sS.hyb.p1 = true →
      C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let r : MulNetR := match q with | .sendChal1 _ _ => .challenge none | _ => .ack
  by_cases h1 : (1 : Fin 2) ∈ C
  · rcases hq4 with ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, es, rfl⟩ <;>
      exact c0_outer_noop_pure hInv r rfl (by simp [hComMulSimNetP1, h1, r])
        fun _ => by simp [hComMulNetHandle, hComMulNetP1, h1, r]
  · cases hg : c0MidGuard (cap κ) κ q sS.hyb.p1
    · dsimp only [c0MidGuard] at hg
      rcases hq4 with ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, es, rfl⟩ <;>
        exact c0_outer_noop_pure hInv r rfl
          (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true, r])
          fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1,
            ↓reduceIte, Option.isSome_map, hg, Bool.false_eq_true, r]
    · exact htrue h1 hg

/-! ### Helper: `c0_step_check0Com` -/

private theorem c0_optGrid_map_const_eq {α β : Type*} {n mId : ℕ}
    {f' f : ℕ → ℕ → Option α} {v : ℕ → α}
    (hoth : ∀ m, m ≠ mId → f' m = f m) (hlt : ∀ k < n, f' mId k = some (v k))
    (hge : ∀ k, n ≤ k → f' mId k = f mId k) (hsrc : ∀ k < n, (f mId k).isSome = true)
    (g : ℕ → ℕ → β) :
    (fun m k => (f' m k).map fun _ => g m k) = fun m k => (f m k).map fun _ => g m k := by
  funext m k
  by_cases hmm : m = mId
  · subst hmm
    by_cases hk : k < n
    · rcases Option.isSome_iff_exists.mp (hsrc k hk) with ⟨w, hw⟩
      simp [hlt k hk, hw]
    · rw [hge k (Nat.le_of_not_lt hk)]
  · rw [hoth m hmm]

private theorem c0_optGrid_isSome_eq {α : Type*} {n mId : ℕ}
    {f' f : ℕ → ℕ → Option α} {v : ℕ → α}
    (hoth : ∀ m, m ≠ mId → f' m = f m) (hlt : ∀ k < n, f' mId k = some (v k))
    (hge : ∀ k, n ≤ k → f' mId k = f mId k) (hsrc : ∀ k < n, (f mId k).isSome = true)
    (m k : ℕ) :
    (f' m k).isSome = (f m k).isSome := by
  simpa [Option.isSome_map] using
    congrArg Option.isSome
      (congrFun (congrFun (c0_optGrid_map_const_eq hoth hlt hge hsrc fun _ _ => ()) m) k)

private theorem c0_check0Com_pop_inv {c κ mId j : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} (cs : List Bool)
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hrvAll : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true)
    (hrdF : sS.hyb.p1.ready0 mId j = false) (hreqS : sS.hyb.p1.req mId = some sp)
    (hR : ((sS.hcom.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmR : ∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmU : ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true)
    (hbadOk : c0HonestIdx c κ sS mId = none →
      ∃ k < mulCheckReps κ, c0BranchOk c κ sS.hcom sS.ot sp mId k (cs.getD k false) = false) :
    let rd' := Function.update sS.hyb.p1.ready0 mId
      (Function.update (sS.hyb.p1.ready0 mId) j true)
    let p1a := { sS.hyb.p1 with ready0 := rd' }
    let r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }, sF) := by
  intro rd' p1a r
  have hps := populateP1Choices_spec c κ mId sp cs sS.ot p1a sS.hcom (mulCheckReps κ) le_rfl
  have hs : C0SessInv c κ sS sF mId := hInv.sess mId
  have hallOld := C0SessInv.not_allReady_of_ready_false hj hrdF
  have hH' := (populateP1Choices_splitHCom h1 sp cs sS.ot sF.hcomAnd (fun _ _ => false)
    p1a sS.hcom hInv.hcom (mulCheckReps κ) fun k hk => (hs.recvImp k (hrvAll k hk)).2.2).1
  have hf := hps.p1Fields
  have hreq' : r.1.req = sS.hyb.p1.req := by rw [hf]
  have hrd' : r.1.ready0 = rd' := by rw [hf]
  have hchSome := c0_optGrid_isSome_eq hps.chOtherM hps.chSelfLt hps.chSelfGe fun k hk =>
    (hs.recvImp k (hrvAll k hk)).1
  have hrvSome := c0_optGrid_isSome_eq hps.rvOtherM hps.rvSelfLt hps.rvSelfGe hrvAll
  refine ⟨hInv.corruptEq, hH',
    ⟨hInv.ot.msgLen, hInv.ot.msgsLen, fun s h => hchSome s.mId s.rep ▸ hInv.ot.recvImp s h⟩,
    fun id hge hid => ?_, fun m => ?_⟩
  · by_cases hex : ∃ k < mulCheckReps κ, id = slotChoiceC c κ mId k ∨
        ∃ t < mulOTLen κ, id = slotRecvV c κ mId k t
    · rcases hex with ⟨k, hk, hform⟩
      exact ⟨mId, hm, k, hk, hrvSome mId k ▸ hrvAll k hk, hform⟩
    · rw [hps.bitOther id fun k hk =>
        ⟨fun he => hex ⟨k, hk, Or.inl he⟩, fun t ht he => hex ⟨k, hk, Or.inr ⟨t, ht, he⟩⟩⟩] at hid
      rcases hInv.bank1Supp id hge hid with ⟨m', hm', k, hk, hrv', hform⟩
      exact ⟨m', hm', k, hk, hrvSome m' k ▸ hrv', hform⟩
  · by_cases hmm : m = mId
    · subst hmm
      have hhiEq := c0HonestIdx_congr (c := c) (κ := κ) (m := m)
        (sS₁ := { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }) (sS₂ := sS)
        (congrFun hreq' m) rfl (congrArg HComState.bits hps.bank0Eq)
      refine c0Sess_of_not_allReady hs hallOld
        (fun sp' h => hs.reqSim sp' (hreq' ▸ h))
        (fun k h => hreq'.symm ▸ hs.choiceImp k (hchSome m k ▸ h))
        (fun k h => by
          obtain ⟨hc, hsm, _, _⟩ := hs.recvImp k (hrvSome m k ▸ h)
          have hk := (hs.choiceImp k hc).1
          exact ⟨hchSome m k ▸ hc, fun sp' hr => hsm sp' (hreq' ▸ hr),
            (hps.bitCLt k hk) ▸ rfl, fun t ht => (hps.bitVLt k hk t ht) ▸ rfl⟩)
        (fun k h => by
          simp only [hrd', rd', Function.update_self] at h
          rw [hrvSome, hps.bank0Eq]
          by_cases hkj : k = j
          · exact hkj ▸ ⟨hrvAll j hj, hR, hmR, hmU⟩
          · exact hs.readyImp k (by rwa [Function.update_of_ne hkj] at h))
        (fun _ => ⟨sp, hreq'.symm ▸ hreqS, fun k hk =>
          ⟨cs.getD k false, hps.chSelfLt k hk, hps.rvSelfLt k hk, hps.bitCLt k hk,
            hps.bitVLt k hk⟩, fun hni => by
          obtain ⟨k, hk, hbf⟩ := hbadOk (hhiEq ▸ hni)
          exact ⟨k, hk, by
            rw [show r.1.choice m k = some (cs.getD k false) from hps.chSelfLt k hk,
              Option.getD_some,
              c0BranchOk_congr_bank0 (h₁ := r.2) (congrArg HComState.bits hps.bank0Eq)]
            exact hbf⟩⟩)
        (hf ▸ rfl) (hf ▸ rfl) (hf ▸ rfl) (hf ▸ rfl) (hf ▸ rfl) (hf ▸ rfl) (hf ▸ rfl)
    · exact (hInv.sess m).frame
        ⟨congrFun hreq' m, hps.chOtherM m hmm, hps.rvOtherM m hmm,
          (congrFun hrd' m).trans (Function.update_of_ne hmm _ _),
          hf ▸ rfl, hf ▸ rfl, hf ▸ rfl, hf ▸ rfl, hf ▸ rfl, hf ▸ rfl, hf ▸ rfl⟩
        rfl (hps.bank0Eq ▸ OptExt.refl _) (OptExt.refl _) (OptExt.refl _)
        (fun k hk => hps.bitOther _ fun k' hk' => ⟨fun he => hmm (slotChoiceC_inj hk hk' he).1,
          fun t ht => slotChoiceC_ne_slotRecvV hk hk' ht⟩)
        (fun k hk t ht => hps.bitOther _ fun k' hk' => ⟨(slotChoiceC_ne_slotRecvV hk' hk ht).symm,
          fun t' ht' he => hmm (slotRecvV_inj hk ht hk' ht' he).1⟩)

private theorem c0Eff_congr_c {c κ : ℕ} {sS₁ sS₂ : HComMulSimState} {sF : HComMulState}
    {ω₁ ω₂ : C0CoinSpace c κ} (hreq : sS₁.hyb.p1.req = sS₂.hyb.p1.req) (hot : sS₁.ot = sS₂.ot)
    (hrv : ∀ m k, (sS₁.hyb.p1.recvV m k).isSome = (sS₂.hyb.p1.recvV m k).isSome)
    (hc : ∀ m k, c0EffC c κ sS₁ sF ω₁ m k = c0EffC c κ sS₂ sF ω₂ m k) :
    c0Eff c κ sS₁ sF ω₁ = c0Eff c κ sS₂ sF ω₂ := by
  ext m k t <;> first | rfl | exact hc m k | simp only [c0Eff, c0EffV, hrv m k, hreq, hot, hc m k]

private theorem c0_check0Com_pop_mkReal {c κ mId j : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} (cs : List Bool)
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hrvAll : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true)
    (hrdF : sS.hyb.p1.ready0 mId j = false)
    (hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true) (mulCheckReps κ) = true)
    (ω : C0CoinSpace c κ) :
    let rd' := Function.update sS.hyb.p1.ready0 mId
      (Function.update (sS.hyb.p1.ready0 mId) j true)
    let p1a := { sS.hyb.p1 with ready0 := rd' }
    let sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
    let r := populateP1Choices c κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
    let sSb := { sS with hyb := { sS.hyb with p1 := r.1 }, hcom := r.2 }
    let row : Fin (mulCheckReps κ) → Bool := fun k =>
      match c0HonestIdx c κ sS mId with
      | some jStar => if k.val = jStar then ω ⟨mId, hm⟩ k else cs.getD k.val false
      | none => cs.getD k.val false
    mkRealState c κ C sSb sF (c0Eff c κ sSb sF ω) =
      mkRealState c κ C sSa sF
        (c0Eff c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
          StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row)) := by
  intro rd' p1a sSa r sSb row
  have hps := populateP1Choices_spec c κ mId sp cs sS.ot p1a sS.hcom (mulCheckReps κ) le_rfl
  have hs : C0SessInv c κ sS sF mId := hInv.sess mId
  have hallOld := C0SessInv.not_allReady_of_ready_false hj hrdF
  have hbeN := hs.beaverE_none_of_not_allReady hallOld
  have hreq' : r.1.req = sS.hyb.p1.req := by rw [hps.p1Fields]
  have hrd' : r.1.ready0 = rd' := by rw [hps.p1Fields]
  have hbe' : r.1.beaverE = sS.hyb.p1.beaverE := by rw [hps.p1Fields]
  have hhiEq (m) : c0HonestIdx c κ sSb m = c0HonestIdx c κ sS m :=
    c0HonestIdx_congr (congrFun hreq' m) rfl (congrArg HComState.bits hps.bank0Eq)
  have heff := c0Eff_congr_c (sS₁ := sSb) (sS₂ := sS) (sF := sF) (ω₁ := ω)
    (ω₂ := (StateLens.funUpdate ⟨mId, hm⟩ :
      StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row)
    hreq' rfl (c0_optGrid_isSome_eq hps.rvOtherM hps.rvSelfLt hps.rvSelfGe hrvAll) fun m k => by
      dsimp only [c0EffC, StateLens.funUpdate, row]
      by_cases hmm : m = mId
      · subst hmm
        by_cases hk : k < mulCheckReps κ
        · simp only [hm, hk, ↓reduceDIte, hhiEq m]
          dsimp only [sSb]
          simp only [hrd', rd', Function.update_self, hallNew, hallOld,
            Bool.false_eq_true, ↓reduceIte, hbe', hbeN,
            show r.1.choice m k = some (cs.getD k false) from hps.chSelfLt k hk, Option.getD_some]
          rfl
        · simp only [hm, hk, ↓reduceDIte]
      · by_cases hm' : m < c <;> by_cases hk : k < mulCheckReps κ
        · simp only [hm', hk, ↓reduceDIte, hhiEq m]
          dsimp only [sSb]
          simp only [hreq', hbe',
            show r.1.choice m = sS.hyb.p1.choice m from hps.chOtherM m hmm,
            (congrFun hrd' m).trans (Function.update_of_ne hmm _ _),
            Function.update_of_ne (Fin.ne_of_val_ne hmm : (⟨m, hm'⟩ : Fin c) ≠ ⟨mId, hm⟩)]
        all_goals simp only [hm', hk, ↓reduceDIte]
  rw [heff]
  set e := c0Eff c κ sS sF ((StateLens.funUpdate ⟨mId, hm⟩ :
    StateLens (C0CoinSpace c κ) (Fin (mulCheckReps κ) → Bool)).set ω row)
  dsimp only [mkRealState, sSb, sSa, mkP1]
  simp only [h0, h1, ↓reduceIte]
  rw [c0_optGrid_map_const_eq hps.chOtherM hps.chSelfLt hps.chSelfGe
        (fun k hk => (hs.recvImp k (hrvAll k hk)).1) e.c,
      c0_optGrid_map_const_eq hps.rvOtherM hps.rvSelfLt hps.rvSelfGe hrvAll (e.vList κ),
      hps.p1Fields, (populateP1Choices_splitHCom h1 sp cs sS.ot sF.hcomAnd (e.aux c κ)
        p1a sS.hcom hInv.hcom (mulCheckReps κ) fun k hk => (hs.recvImp k (hrvAll k hk)).2.2).2.1]

theorem c0_step_check0Com {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.check0Com mId j)))) (sS, sF) :=
  c0_mid_guard hInv (.inl ⟨mId, j, rfl⟩) fun h1 hg => by
    dsimp only [c0MidGuard] at hg
    have ⟨⟨⟨hm, hj⟩, hrvJ⟩, hrdF⟩ := (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hg :
      (((mId < cap κ ∧ j < mulCheckReps κ) ∧ (sS.hyb.p1.recvV mId j).isSome = true) ∧
        sS.hyb.p1.ready0 mId j = false) ∧ _).1
    let okRU := ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 ==
        some (.committed (slotR (cap κ) κ mId))) &&
      pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom &&
      pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom
    let p1a :=
      { sS.hyb.p1 with
        ready0 :=
          Function.update sS.hyb.p1.ready0 mId (Function.update (sS.hyb.p1.ready0 mId) j true) }
    let sSa := { sS with hyb := { sS.hyb with p1 := p1a } }
    have hrealPoll (ω) : realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C (.check0Com mId j)
          (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)).2 = PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (if okRU then sSa else sS) sF (c0Eff (cap κ) κ sS sF ω)) := by
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
        Option.isSome_map, hg, realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
        realOuterEval_bind_of_pure (runFrom_eager_pollCommits h1 _ _ _),
        (hcomAnd_stepInput_snd_query 1 _).1,
        splitHCom_queryCommit_aux hInv.hcom _ 1 (c_le_slotR ..),
        splitHCom_pollCommits_aux _ 1 _ _ (fun k _ => c_le_slotMaskR _ _ _ _ k),
        splitHCom_pollCommits_aux _ 1 _ _ (fun k _ => c_le_slotMaskU _ _ _ _ k), okRU]
      split_ifs <;> exact realOuterEval_pure _ _ _
    by_cases hokF : okRU = false
    · have hok' := hokF
      dsimp only [okRU] at hok'
      exact c0_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, hg, hok', Bool.false_eq_true, ↓reduceIte, simEval_pure])
        fun ω => (hrealPoll ω).trans (by simp [hokF])
    · have hok : okRU = true := Bool.eq_true_of_ne_false hokF
      have hok' := hok
      dsimp only [okRU] at hok'
      have ⟨⟨hoR, hokR⟩, hokU⟩ :
          ((sS.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ mId))).1 =
              some (.committed (slotR (cap κ) κ mId)) ∧
            pollCommitsPure 1 (slotMaskR (cap κ) κ mId j) (2 * mulCheckReps κ) sS.hcom = true) ∧
            pollCommitsPure 1 (slotMaskU (cap κ) κ mId j) (mulOTLen κ) sS.hcom = true := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hok'
      have hR := hInv.hcom.comDelivS 0 _ (queryCommit_eq_committed_imp hoR)
      have hmR k hk := hInv.hcom.comDelivS 0 _
        (queryCommit_eq_committed_imp ((pollCommitsPure_eq_true_iff ..).mp hokR k hk))
      have hmU k hk := hInv.hcom.comDelivS 0 _
        (queryCommit_eq_committed_imp ((pollCommitsPure_eq_true_iff ..).mp hokU k hk))
      have hallOld := C0SessInv.not_allReady_of_ready_false hj hrdF
      cases hallNew : allNat (Function.update (sS.hyb.p1.ready0 mId) j true) (mulCheckReps κ)
      · have heff (ω) : c0Eff (cap κ) κ sSa sF ω = c0Eff (cap κ) κ sS sF ω :=
          c0Eff_congr_c rfl rfl (fun _ _ => rfl) fun m _ => by
            by_cases hmm : m = mId <;> simp [hmm, c0EffC, sSa, p1a, hallNew, hallOld, c0HonestIdx]
        exact c0Step_det (s' := (sSa, sF)) (r := .inr (.inl .ack))
          (closeEval_sim_outer_pure (prog := hComMulSimNetP1 (cap κ) κ C (.check0Com mId j) sS) rfl
            (by
              simp only [hComMulSimNetP1, h1, hg, hok', h0, decide_true, Bool.true_and,
                Function.update_self, hallNew, Bool.false_eq_true, ↓reduceIte]
              rfl))
          (fun ω => by
            rw [closeEval_real_outer, hrealPoll ω]
            simp only [hok, ↓reduceIte, heff ω]
            rfl)
          (c0Inv_update_p1 hInv rfl rfl (fun _ hmm => ⟨rfl, rfl, rfl, Function.update_of_ne hmm _ _,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun hs' =>
            c0Sess_of_not_allReady hs' hallOld hs'.reqSim hs'.choiceImp hs'.recvImp
              (fun k hk => if hkj : k = j then hkj ▸ ⟨hrvJ, hR, hmR, hmU⟩
                else hs'.readyImp k (by simpa [p1a, hkj] using hk))
              (fun h => by simp [p1a, hallNew] at h) rfl rfl rfl rfl rfl rfl rfl)
          (c0Budget_congr (s := (sS, sF)) (s' := (sSa, sF)) (fun m _ => by
            by_cases hmm : m = mId <;> simp [hmm, sSa, p1a, hallNew, hallOld]) rfl).le
      · obtain ⟨sp, hreqS⟩ := Option.isSome_iff_exists.mp
          ((hInv.sess mId).choiceImp j ((hInv.sess mId).recvImp j hrvJ).1).2
        dsimp only at hreqS
        let pop cs := populateP1Choices (cap κ) κ mId sp cs sS.ot (mulCheckReps κ) (p1a, sS.hcom)
        let sSb cs : HComMulSimState :=
          { sS with hyb := { sS.hyb with p1 := (pop cs).1 }, hcom := (pop cs).2 }
        have hsim := (closeEval_sim_outer cap κ C (.check0Com mId j) sS sF rfl).trans <| by
          simp only [hComMulSimNetP1, h1, hg, h0, decide_true, Bool.true_and, hok', ↓reduceIte,
            Function.update_self, hallNew, hreqS, simEval_sample_bind, eval_uniformBits,
            simEval_pure]
          rfl
        have hrvAll k (hk : k < mulCheckReps κ) : (sS.hyb.p1.recvV mId k).isSome = true :=
          if hkj : k = j then hkj ▸ hrvJ
          else ((hInv.sess mId).readyImp k
            (by simpa [hkj] using (allNat_eq_true_iff _ _).mp hallNew k hk)).1
        let L : StateLens (C0CoinSpace (cap κ) κ) _ := StateLens.funUpdate ⟨mId, hm⟩
        let G g ω : PMF (HComMulExecSpec (.inr (.inr (.outer (.check0Com mId j)))) × _) :=
          PMF.pure
            (.inr (.inl .ack), mkRealState (cap κ) κ C sSa sF (c0Eff (cap κ) κ sS sF (L.set ω g)))
        refine c0Step_uniformList_bad (match c0HonestIdx (cap κ) κ sS mId with
            | some _ => [] | none => c0BadChoices (cap κ) κ sS.hcom sS.ot sp mId)
          (c0Budget (cap κ) κ (sSa, sF)) hsim ?_
          (c0Budget_barrier_drop (s := (sS, sF)) (s' := (sSa, sF)) hm hallOld
            (by simp [sSa, p1a, hallNew]) (fun _ hmm => Function.update_of_ne hmm _ _) rfl)
          fun cs hlen hne => ?_
        · have h1Eq : ((PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω =>
              Machine.closeEval (((hComMulRealEager cap κ C).handle
                (.inr (.inr (.outer (.check0Com mId j))))).run
                (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)))) =
              (PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω => G (L.get ω) ω :=
            congrArg (PMF.bind _) (funext fun ω => by
              dsimp only [G]
              rw [closeEval_real_outer, hrealPoll ω]
              simp only [hok, ↓reduceIte, L.set_get]
              rfl)
          have h2Eq : ((PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω => G (L.get ω) ω) =
              (uniformList (mulCheckReps κ)).bind fun cs =>
                (PMF.uniformOfFintype (C0CoinSpace (cap κ) κ)).bind fun ω =>
                  G (fun k => match c0HonestIdx (cap κ) κ sS mId with
                    | some jStar => if k.val = jStar then ω ⟨mId, hm⟩ k else cs.getD k.val false
                    | none => cs.getD k.val false) ω := by
            cases hhi : c0HonestIdx (cap κ) κ sS mId with
            | some jStar =>
              have hjS := (c0HonestIdx_some_imp hreqS hhi).1
              exact (L.uniform_expose_row_except ⟨jStar, hjS⟩ G
                  fun _ _ _ => by
                    dsimp only [G]
                    simp only [L.set_set]).trans
                (congrArg (PMF.bind _) (funext fun cs => congrArg (PMF.bind _) (funext fun ω =>
                  congrArg (G · ω) (funext fun k => by
                    by_cases hkj : k = ⟨jStar, hjS⟩
                    · simp [L, StateLens.funUpdate, hkj]
                    · simp [L, StateLens.funUpdate, hkj, Fin.val_ne_of_ne hkj]))))
            | none =>
              exact (congrArg (PMF.bind _) (funext fun ω => congrArg (G · ω) (funext fun k =>
                (List.getD_ofFn_of_lt _ k.isLt false).symm))).trans
                (L.uniform_expose_uniformList L.get
                  (fun ω => (funext (L.get_set ω) ▸ Function.bijective_id))
                  (fun cs ω => G (fun k => cs.getD k.val false) ω) fun _ _ _ => by
                    dsimp only [G]
                    simp only [L.set_set])
          refine mkKernel_step_of_eq hsim (h1Eq.trans (h2Eq.trans ?_))
          rw [PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun cs => ?_)
          rw [PMF.pure_bind]
          exact congrArg (PMF.bind _) (funext fun ω => congrArg (fun x => PMF.pure (_, x))
            (c0_check0Com_pop_mkReal h0 h1 cs hInv hm hj hrvAll hrdF hallNew ω).symm)
        · have hp1 := (populateP1Choices_spec (cap κ) κ mId sp cs sS.ot p1a sS.hcom
            (mulCheckReps κ) le_rfl).p1Fields
          exact ⟨c0_check0Com_pop_inv h1 cs hInv hm hj hrvAll hrdF hreqS hR hmR hmU fun hni =>
              c0BadChoices_ne_imp hlen (fun k hk => Bool.eq_false_iff.mpr (List.find?_eq_none.mp
                (by simpa only [c0HonestIdx, hreqS] using hni) k (List.mem_range.mpr hk)))
                (by simpa only [hni] using hne),
            (c0Budget_congr (s := (sSa, sF)) (s' := (sSb cs, sF))
              (fun _ _ => by
                dsimp only [sSb, pop]
                rw [hp1])
              (by
                dsimp only [sSb, pop]
                rw [hp1])).le⟩

/-! ### Honest party-`1` action 4: `sendChal1` -/

theorem c0_step_sendChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.sendChal1 mId j)))) (sS, sF) :=
  c0_mid_guard hInv (.inr (.inl ⟨mId, j, rfl⟩)) fun h1 hg => by
      dsimp only [c0MidGuard] at hg
      have ⟨⟨hm, hj⟩, _⟩ : (mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.aborted mId = false := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hg
      cases hc1 : sS.hyb.p1.chal1 mId j with
      | some es =>
        exact c0_outer_noop_pure hInv (.challenge (some es)) rfl
          (by simp [hComMulSimNetP1, h1, hg, hc1])
          fun _ => by simp [hComMulNetHandle, hComMulNetP1, mkRealState, h1, mkP1, hg, hc1]
      | none =>
        by_cases hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true
        · let sS' (es : List Bool) : HComMulSimState :=
            { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
                chal1 := Function.update sS.hyb.p1.chal1 mId
                  (Function.update (sS.hyb.p1.chal1 mId) j (some es)) } } }
          have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
          rcases hs.barrierPop hall with ⟨sp, hreqS, _, _⟩
          have hsim : Machine.closeEval
              (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
                (.inr (.inr (.outer (.sendChal1 mId j))))).run (sS, sF)) =
              (uniformList (mulCheckReps κ)).bind fun es =>
                PMF.pure (.inr (.inl (.challenge (some es))), (sS' es, sF)) := by
            refine (closeEval_sim_outer cap κ C (.sendChal1 mId j) sS sF rfl).trans ?_
            simp only [hComMulSimNetP1, h1, hg, hc1, hall, ↓reduceIte]
            rw [simEval_sample_bind simOutTag, eval_uniformBits]
            exact congrArg (PMF.bind _) (funext fun _ => simEval_pure simOutTag _ _)
          have hex : KernelStepEq cap κ C (c0Kernel (cap κ) κ C)
              (.inr (.inr (.outer (.sendChal1 mId j)))) (sS, sF) := by
            dsimp only [KernelStepEq, c0Kernel, mkKernel]
            uc_norm! [hsim]
            have hreal (ω) : Machine.closeEval (((hComMulRealEager cap κ C).handle
                (.inr (.inr (.outer (.sendChal1 mId j))))).run
                (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
                (uniformList (mulCheckReps κ)).bind fun es =>
                  PMF.pure (.inr (.inl (.challenge (some es))),
                    mkRealState (cap κ) κ C (sS' es) sF (c0Eff (cap κ) κ (sS' es) sF ω)) := by
              rw [closeEval_real_outer]
              simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg,
                hc1, hall]
              rw [realOuterEval_sample_bind, eval_uniformBits]
              rfl
            simp only [hreal]
            pmf_swap
          exact c0Step_uniformList_bad (c0BadChal1 (cap κ) κ sS.hcom sS.ot sp mId j
              ((sS.hyb.p1.choice mId j).getD false))
            (c0Budget (cap κ) κ (sS' [], sF)) hsim hex (c0Budget_chal1_drop hm hj [] rfl hc1 rfl)
            fun es hlen hne => ⟨c0Inv_update_p1 hInv rfl rfl
              (fun _ hmm => ⟨rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
                rfl, rfl, rfl, rfl, rfl, rfl⟩) fun hs' => { hs' with
                chal1Imp := fun k es' hk => by
                  simp only [Function.update_self] at hk
                  by_cases hkj : k = j
                  · subst hkj
                    rw [Function.update_self, Option.some.injEq] at hk
                    exact hk ▸ ⟨hj, hall, hlen, fun sp' hsp' _ =>
                      Option.some.inj (hreqS.symm.trans hsp') ▸ hne⟩
                  · exact hs'.chal1Imp k es' (by rwa [Function.update_of_ne hkj] at hk) },
              (by
                dsimp only [c0Budget, c0BudgetCount, c0SessBudget, sS']
                refine le_of_eq (congrArg (· * _) (congrArg Nat.cast
                  (Finset.sum_congr rfl fun m _ =>
                    congrArg _ (Finset.sum_congr rfl fun k _ => ?_))))
                by_cases hmm : m.val = mId <;> by_cases hkj : k.val = j <;> simp [hmm, hkj])⟩
        · exact c0_outer_noop_pure hInv (.challenge none) rfl
            (by simp [hComMulSimNetP1, h1, hg, hc1, hall])
            fun _ => by simp [hComMulNetHandle, hComMulNetP1, mkRealState, h1, mkP1, hg, hc1, hall]

/-! ### Shared post-barrier check-equation agreement -/

/-- After the `check0Com` barrier, the real effective `(v, c)` and the simulator's stored
`(vs, ch)` produce the exact same linear-check value at every coordinate `t < 2K`. -/
private theorem c0_check_expect_eq {c κ mId j t : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch e : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < 2 * mulCheckReps κ) (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hreq : sS.hyb.p1.req mId = some sp) (hch : sS.hyb.p1.choice mId j = some ch)
    (hrv : (sS.hyb.p1.recvV mId j).isSome = true) (ω : C0CoinSpace c κ) :
    let ef := c0Eff c κ sS sF ω
    let vs := c0OTOutput κ sS.ot sp mId j ch
    let y := c0BitMaskR c κ sS.hcom mId j t ^^ (e && c0BitR c κ sS.hcom mId)
    (((ef.vList κ mId j).getD (t + 1) false ^^ (e && (ef.vList κ mId j).getD 0 false)) ^^
        (y && ef.c mId j)) =
      ((vs.getD (t + 1) false ^^ (e && vs.getD 0 false)) ^^ (y && ch)) := by
  dsimp only
  have hvEq : (c0Eff c κ sS sF ω).vList κ mId j =
      c0OTOutput κ sS.ot sp mId j (c0EffC c κ sS sF ω mId j) := by
    rw [← List.ofFn_getD_eq_of_length false (hInv.ot.otOutput_length sp mId j _)]
    simp only [MulEff.vList, c0Eff, c0EffV, hrv, ↓reduceIte, hreq]
  simp only [hvEq]
  dsimp only [c0Eff]
  have hhon : ∀ b : Bool, c0BranchOk c κ sS.hcom sS.ot sp mId j b = true →
      (((c0OTOutput κ sS.ot sp mId j b).getD (t + 1) false ^^
          (e && (c0OTOutput κ sS.ot sp mId j b).getD 0 false)) ^^
        ((c0BitMaskR c κ sS.hcom mId j t ^^ (e && c0BitR c κ sS.hcom mId)) && b)) =
      (c0BitMaskU c κ sS.hcom mId j (t + 1) ^^ (e && c0BitMaskU c κ sS.hcom mId j 0)) := by
    intro b hb
    obtain ⟨hbase, hm1, hm2⟩ := c0BranchOk_parts hb
    have hmt : c0MaskOk c κ sS.hcom sS.ot sp mId j t b = true := by
      by_cases htl : t < mulCheckReps κ
      · exact hm1 t htl
      · simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt htl)] using hm2 (t - mulCheckReps κ) (by omega)
    exact ((mulCheck_error_iff (c0BitR c κ sS.hcom mId) (c0BitMaskR c κ sS.hcom mId j t)
      (c0BitMaskU c κ sS.hcom mId j 0) (c0BitMaskU c κ sS.hcom mId j (t + 1))
      ((c0OTOutput κ sS.ot sp mId j b).getD 0 false)
      ((c0OTOutput κ sS.ot sp mId j b).getD (t + 1) false) b e).mpr (by
        change (e && !c0BaseOk c κ sS.hcom sS.ot sp mId j b) =
          !c0MaskOk c κ sS.hcom sS.ot sp mId j t b
        simp [hbase, hmt])).symm
  cases hhi : c0HonestIdx c κ sS mId with
  | some jStar =>
    by_cases hjj : j = jStar
    · subst hjj
      have hsh := (c0HonestIdx_some_imp hreq hhi).2
      exact (hhon _ (c0SessHonest_branch hsh _)).trans (hhon _ (c0SessHonest_branch hsh _)).symm
    · simp [c0EffC, hm, hj, hall, hhi, hjj, hch]
  | none => simp [c0EffC, hm, hj, hall, hhi, hch]

/-! ### Honest party-`1` action 5: `verifyChal1` -/

/-- Shared real-vs-simulated `checkRecvPure` agreement for Sub-check 1 and Sub-check 2. -/
private theorem c0_checkRecv_eq {c κ mId j vShift : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch : Bool} {es : List Bool}
    {linY linA : ℕ → Bool → List ℕ} (hInv : C0Inv c κ C (sS, sF))
    (hm : mId < c) (hj : j < mulCheckReps κ) (hshift : vShift ≤ mulCheckReps κ)
    (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hreq : sS.hyb.p1.req mId = some sp) (hch : sS.hyb.p1.choice mId j = some ch)
    (hrv : (sS.hyb.p1.recvV mId j).isSome = true)
    (hnuY : ∀ t e, (linY t e).all (· < c) = false)
    (hnuA : ∀ t e, (linA t e).all (· < c) = false)
    (hxorY : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linY t e) =
      (c0BitMaskR c κ sS.hcom mId j (vShift + t) ^^ (e && c0BitR c κ sS.hcom mId)))
    (ω : C0CoinSpace c κ) :
    checkRecvPure linY linA vShift es
        ((c0Eff c κ sS sF ω).vList κ mId j) ((c0Eff c κ sS sF ω).c mId j)
        (mulCheckReps κ)
        (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c0Eff c κ sS sF ω).aux c κ)) =
      checkRecvPure linY linA vShift es
        (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom := by
  rw [splitHCom_checkRecv_aux hInv.hcom _ _ _ _ _ _ _ _
    (fun k _ => hnuY k _) (fun k _ => hnuA k _)]
  refine checkRecvPure_congr_expect (mulCheckReps κ) fun t ht y hy => ?_
  have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
  rw [hxorY] at hy'
  rw [← hy']
  exact c0_check_expect_eq hInv hm hj (by omega) hall hreq hch hrv ω

/-- Shared per-coordinate error relation extracted from a passing `checkRecvPure` run. -/
private theorem c0_checkRecv_error_eq {c κ mId j vShift : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec}
    {ch : Bool} {es ys : List Bool} {linY linA : ℕ → Bool → List ℕ}
    (hInv : C0Inv c κ C (sS, sF))
    (hxorY : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linY t e) =
      (c0BitMaskR c κ sS.hcom mId j (vShift + t) ^^ (e && c0BitR c κ sS.hcom mId)))
    (hxorA : ∀ t e, xorBits (sS.hcom.hcom.bank 0).bits (linA t e) =
      (c0BitMaskU c κ sS.hcom mId j (vShift + t + 1) ^^ (e && c0BitMaskU c κ sS.hcom mId j 0)))
    (hpass : checkRecvPure linY linA vShift es
      (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom = .passed ys)
    {t : ℕ} (ht : t < mulCheckReps κ) :
    (es.getD t false && !c0BaseOk c κ sS.hcom sS.ot sp mId j ch) =
      !c0MaskOk c κ sS.hcom sS.ot sp mId j (vShift + t) ch := by
  obtain ⟨_, hy, ha, hrel⟩ := (checkRecvPure_passed_imp hpass).2 t ht
  have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
  have ha' := (hInv.hcom.corruptOpenSound 0 h0 _ _ ha).2
  rw [hxorY] at hy'
  rw [hxorA] at ha'
  rw [← ha', ← hy'] at hrel
  exact (mulCheck_error_iff _ _ _ _ _ _ ch (es.getD t false)).mp hrel

private theorem c0_verifyChal1_sound {c κ mId j : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {ch : Bool} {es ys : List Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hlen : es.length = mulCheckReps κ)
    (hne : c0BaseOk c κ sS.hcom sS.ot sp mId j ch = false →
      es ≠ c0BadChal1 c κ sS.hcom sS.ot sp mId j ch)
    (hpass : checkRecvPure (linY1 c κ mId j) (linA1 c κ mId j) 0 es
      (c0OTOutput κ sS.ot sp mId j ch) ch (mulCheckReps κ) sS.hcom = .passed ys) :
    c0BaseOk c κ sS.hcom sS.ot sp mId j ch = true ∧
    allNat (fun t => c0MaskOk c κ sS.hcom sS.ot sp mId j t ch) (mulCheckReps κ) = true := by
  have heq : ∀ t < mulCheckReps κ,
      (es.getD t false && !c0BaseOk c κ sS.hcom sS.ot sp mId j ch) =
        !c0MaskOk c κ sS.hcom sS.ot sp mId j t ch := fun t ht => by
    simpa [Nat.zero_add] using c0_checkRecv_error_eq h0 hInv
      (fun t e => Nat.zero_add _ ▸ xorBits_linY1 _ c κ mId j t e)
      (fun t e => Nat.zero_add _ ▸ xorBits_linA1 _ c κ mId j t e) hpass ht
  have hbase : c0BaseOk c κ sS.hcom sS.ot sp mId j ch = true := by
    cases hb : c0BaseOk c κ sS.hcom sS.ot sp mId j ch with
    | true => rfl
    | false =>
      exfalso
      apply hne hb
      rw [← List.ofFn_getD_eq_of_length false hlen]
      congr 1
      funext t
      simpa [hb] using heq t.val t.isLt
  refine ⟨hbase, (allNat_eq_true_iff _ _).mpr fun t ht => ?_⟩
  have h := heq t ht
  simp only [hbase, Bool.not_true, Bool.and_false] at h
  cases hm : c0MaskOk c κ sS.hcom sS.ot sp mId j t ch <;> simp [hm] at h ⊢

/-- Shared abort-on-failure `C0Step` constructor for party-`1` actions calling
`qIdealBack (.abortMul mId 1)` and updating `p1Mid.aborted mId := true`. -/
theorem c0_step_p1_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ) (q : MulNetQ)
    {sS : HComMulSimState} {sF : HComMulState} (p1Mid : MulP1State)
    (hm : mId < cap κ)
    (hdF : (sF.mulSlots mId).delivered 1 = false)
    (hrd : p1Mid.ready0 = sS.hyb.p1.ready0) (hch1 : p1Mid.chal1 = sS.hyb.p1.chal1)
    (heff : ∀ ω, c0Eff (cap κ) κ { sS with hyb := { sS.hyb with p1 := { p1Mid with
      aborted := Function.update p1Mid.aborted mId true } } } (sF.markAbort mId 1) ω =
      c0Eff (cap κ) κ sS sF ω)
    (hsim : Machine.closeEval (((execMachine (fHComMul cap).toProtocol
        (hComMulSim cap) κ C).handle (.inr (.inr (.outer q)))).run (sS, sF)) =
      simEval cap κ C simOutTag (qIdealBack (.abortMul mId 1) >>= fun _ => pure (.ack,
        { sS with hyb := { sS.hyb with p1 := { p1Mid with
          aborted := Function.update p1Mid.aborted mId true } } })) sF)
    (hrealMid : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer q)))).run
        (mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω))) =
      PMF.pure (.inr (.inl .ack),
        (⟨sS.hyb.p0, { mkP1 κ p1Mid sF (c0Eff (cap κ) κ sS sF ω) with
          aborted := Function.update p1Mid.aborted mId true }⟩,
         splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
           ((c0Eff (cap κ) κ sS sF ω).aux (cap κ) κ),
         splitOT κ C sS.ot (c0Eff (cap κ) κ sS sF ω))))
    (hInv' : C0Inv (cap κ) κ C
      ({ sS with hyb := { sS.hyb with p1 := { p1Mid with
          aborted := Function.update p1Mid.aborted mId true } } }, sF.markAbort mId 1)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let sS' := { sS with hyb := { sS.hyb with p1 := { p1Mid with
    aborted := Function.update p1Mid.aborted mId true } } }
  have hbud : c0Budget (cap κ) κ (sS', sF.markAbort mId 1) ≤ c0Budget (cap κ) κ (sS, sF) :=
    (c0Budget_congr (fun m _ => congrArg (fun f => allNat (f m) (mulCheckReps κ)) hrd) hch1).le
  refine c0Step_det (s' := (sS', sF.markAbort mId 1)) (r := .inr (.inl .ack)) ?_ (fun ω => ?_)
    hInv' hbud
  · refine hsim.trans ?_
    exact simEval_abortMul_markAbort (sF := sF)
      (by rw [show sF.cap = cap κ from hInv'.hcom.capF 0]; exact hm) hdF _
  · rw [hrealMid ω, heff ω]
    have h := c0_mkReal_abort1 (c := cap κ) (κ := κ) h0 h1
      { sS with hyb := { sS.hyb with p1 := p1Mid } } sF mId (c0Eff (cap κ) κ sS sF ω)
    exact congrArg PMF.pure (Prod.ext rfl h.symm)

/-- Shared invariant update for setting `p1.check1Ok mId j := some ok` (both `passed` and `failed`
branches of `c0_step_verifyChal1`). -/
private theorem c0_setCheck1_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {ok : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hckN : sS.hyb.p1.check1Ok mId j = none)
    (hok : ok = true → allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true ∧
      ∀ sp, sS.hyb.p1.req mId = some sp →
        c0BaseOk c κ sS.hcom sS.ot sp mId j ((sS.hyb.p1.choice mId j).getD false) = true ∧
        allNat (fun t => c0MaskOk c κ sS.hcom sS.ot sp mId j t
          ((sS.hyb.p1.choice mId j).getD false)) (mulCheckReps κ) = true) :
    C0Inv c κ C ({ sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
      check1Ok := Function.update sS.hyb.p1.check1Ok mId
        (Function.update (sS.hyb.p1.check1Ok mId) j (some ok)) } } }, sF) :=
  c0Inv_update_p1 hInv rfl rfl
    (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
      rfl, rfl, rfl, rfl, rfl⟩)
    fun hs => { hs with
      check1Imp := fun k hk => by
        simp only [Function.update_self] at hk
        by_cases hkj : k = j
        · subst hkj
          rw [Function.update_self, Option.some.injEq] at hk
          obtain ⟨hall, hok'⟩ := hok hk
          exact ⟨hj, hall, hok'⟩
        · rw [Function.update_of_ne hkj] at hk
          exact hs.check1Imp k hk
      check2Imp := fun k hk => by
        obtain ⟨h1', hbr⟩ := hs.check2Imp k hk
        refine ⟨?_, hbr⟩
        simp only [Function.update_self]
        by_cases hkj : k = j
        · exact absurd (hkj ▸ h1') (by simp [hckN])
        · rwa [Function.update_of_ne hkj] }

private theorem c0_checkRecv_step {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (isChal2 : Bool) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ)
    (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    {sp : MulSpec} (hreqS : sS.hyb.p1.req mId = some sp)
    {ch : Bool} (hch : sS.hyb.p1.choice mId j = some ch)
    (hrv : sS.hyb.p1.recvV mId j = some (c0OTOutput κ sS.ot sp mId j ch)) (es : List Bool)
    {q : MulNetQ} {linY linA : ℕ → Bool → List ℕ} {vShift : ℕ}
    (hq : isChal2 = false ∧ q = .verifyChal1 mId j ∧ linY = linY1 (cap κ) κ mId j ∧
        linA = linA1 (cap κ) κ mId j ∧ vShift = 0 ∨ isChal2 = true ∧
        q = .respondChal2 mId j es ∧ linY = linY2 (cap κ) κ mId j ∧
        linA = linA2 (cap κ) κ mId j ∧ vShift = mulCheckReps κ)
    (hg : c0MidGuard (cap κ) κ q sS.hyb.p1 = true)
    (hckN : (if isChal2 then sS.hyb.p1.check2Ok mId j else sS.hyb.p1.check1Ok mId j) = none)
    (hc1 : match isChal2 with | false => sS.hyb.p1.chal1 mId j = some es | true => True)
    (hdF : (sF.mulSlots mId).delivered 1 = false)
    (hInvFail : C0Inv (cap κ) κ C ({ sS with hyb := { sS.hyb with p1 := (let p1Fail :=
      match isChal2 with
      | true => { sS.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some false)) }
      | false => { sS.hyb.p1 with
        check1Ok := Function.update sS.hyb.p1.check1Ok mId
          (Function.update (sS.hyb.p1.check1Ok mId) j (some false)) }
      { p1Fail with aborted := Function.update p1Fail.aborted mId true }) } }, sF.markAbort mId 1))
    (hpass : ∀ ys, checkRecvPure linY linA vShift es (c0OTOutput κ sS.ot sp mId j ch) ch
        (mulCheckReps κ) sS.hcom = .passed ys →
      (∀ ω, checkRecvPure linY linA vShift es ((c0Eff (cap κ) κ sS sF ω).vList κ mId j)
        ((c0Eff (cap κ) κ sS sF ω).c mId j) (mulCheckReps κ)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
          ((c0Eff (cap κ) κ sS sF ω).aux (cap κ) κ)) = .passed ys) →
      C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  dsimp only [c0MidGuard] at hg
  have hcrEq := c0_checkRecv_eq (vShift := vShift) (es := es) (linY := linY) (linA := linA)
    h0 hInv hm hj (by rcases hq with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp) hall hreqS
    hch (by simp [hrv])
    (by rcases hq with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ <;>
        first | exact linY1_not_user _ _ _ _ | exact linY2_not_user _ _ _ _)
    (by rcases hq with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
        first | exact linA1_not_user _ _ _ _ | exact linA2_not_user _ _ _ _)
    (by rcases hq with ⟨_, _, rfl, _, rfl⟩ | ⟨_, _, rfl, _, rfl⟩
        · exact fun t e => Nat.zero_add _ ▸ xorBits_linY1 _ (cap κ) κ mId j t e
        · exact xorBits_linY2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j)
  cases hres : checkRecvPure linY linA vShift es (c0OTOutput κ sS.ot sp mId j ch) ch
      (mulCheckReps κ) sS.hcom with
  | waiting =>
    rcases hq with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    · refine c0_outer_noop hInv .ack rfl ?_ fun ω => ?_
      · simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv]
        try rw [hc1]
        simp only [hres, ↓reduceIte]
        exact simEval_pure simOutTag _ _
      · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
          hch, hrv, Option.map_some]
        try rw [hc1]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only
        rw [hcrEq ω, hres, realOuterEval_pure]
  | passed ys => exact hpass ys hres fun ω => (hcrEq ω).trans hres
  | failed =>
    let p1Fail :=
      match isChal2 with
      | true => { sS.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some false)) }
      | false => { sS.hyb.p1 with
        check1Ok := Function.update sS.hyb.p1.check1Ok mId
          (Function.update (sS.hyb.p1.check1Ok mId) j (some false)) }
    rcases hq with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    · refine c0_step_p1_abort h0 h1 mId _ p1Fail hm hdF rfl rfl (fun _ => rfl) ?_ (fun ω => ?_)
        hInvFail
      · refine (closeEval_sim_outer cap κ C _ sS sF rfl).trans ?_
        simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv]
        try rw [hc1]
        simp only [hres, ↓reduceIte, p1Fail]
        rfl
      · rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
          hg, hch, hrv, Option.map_some]
        try rw [hc1]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only [p1Fail]
        rw [hcrEq ω, hres, realOuterEval_pure]
        rfl

theorem c0_step_verifyChal1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.verifyChal1 mId j)))) (sS, sF) :=
  c0_mid_guard hInv (.inr (.inr (.inl ⟨mId, j, rfl⟩))) fun h1 hg => by
  dsimp only [c0MidGuard] at hg
  have ⟨⟨⟨hm, hj⟩, hckN⟩, _⟩ : ((mId < cap κ ∧ j < mulCheckReps κ) ∧
      sS.hyb.p1.check1Ok mId j = none) ∧ sS.hyb.p1.aborted mId = false := by
    simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
  cases hc1 : sS.hyb.p1.chal1 mId j with
  | none =>
    exact c0_outer_noop_pure hInv .ack rfl
      (by
        simp only [hComMulSimNetP1, h1, hg, hc1, ↓reduceIte]
        cases sS.hyb.p1.choice mId j <;> cases sS.hyb.p1.recvV mId j <;> rfl)
      fun _ => by
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg, hc1]
        cases sS.hyb.p1.choice mId j <;> cases sS.hyb.p1.recvV mId j <;> rfl
  | some es =>
    have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
    obtain ⟨_, hall, hlen, hne⟩ := hs.chal1Imp j es hc1
    obtain ⟨sp, hreqS, hpop, _⟩ := hs.barrierPop hall
    obtain ⟨ch, hch, hrv, _, _⟩ := hpop j hj
    refine c0_checkRecv_step false h0 h1 mId j hInv hm hj hall hreqS hch hrv es
      (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hg hckN hc1 (hs.deliv_false_of_check1_none hj hckN)
      (c0_setCheck1_inv (ok := false) (hInv.abort1 mId) hj hckN fun h => by cases h)
      fun ys hres hcrReal => ?_
    have hok := c0_verifyChal1_sound h0 hInv hlen (by simpa [hch] using hne sp hreqS) hres
    refine c0Step_det (r := .inr (.inl .ack))
      (s' := ({ sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        check1Ok := Function.update sS.hyb.p1.check1Ok mId
          (Function.update (sS.hyb.p1.check1Ok mId) j (some true)) } } }, sF))
      (closeEval_sim_outer_pure rfl (by
        simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hc1, hres, ↓reduceIte]))
      (fun ω => by
        rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
          hch, hrv, hc1, Option.map_some]
        rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
        dsimp only
        rw [hcrReal ω, realOuterEval_pure]
        rfl)
      (c0_setCheck1_inv hInv hj hckN fun _ => ⟨hall, fun sp' h' =>
        Option.some.inj (hreqS.symm.trans h') ▸ by simpa [hch] using hok⟩) le_rfl

/-! ### Honest party-`1` action 6: `respondChal2` -/

private theorem c0_linB2_allCommitted {c κ mId j t : ℕ} {b : HComState} {e y : Bool}
    (ht : t < mulCheckReps κ)
    (hC : (b.bits (slotChoiceC c κ mId j)).isSome = true)
    (hV : ∀ k < mulOTLen κ, (b.bits (slotRecvV c κ mId j k)).isSome = true) :
    b.allCommitted (linB2 c κ mId j t e y) = true := by
  rw [allCommitted_eq_true_iff]
  intro id hid
  dsimp only [linB2] at hid
  cases e <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.nil_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hid
  all_goals rcases hid with rfl | hrest
  all_goals first
    | exact hV _ (by dsimp [mulOTLen]; omega)
    | (rcases hrest with rfl | rfl <;> first | exact hV 0 (by simp [mulOTLen]) | exact hC)

/-- Shared invariant update for setting `p1.check2Ok mId j := some ok` (both `passed` and `failed`
branches of `c0_step_respondChal2`). -/
private theorem c0_setCheck2_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {hcom' : HComAndState} {ok : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hj : j < mulCheckReps κ)
    (hck2N : sS.hyb.p1.check2Ok mId j = none)
    (hH' : SplitHComInv c (c + c * mulSlotStride κ) C hcom' sF.hcomAnd)
    (hbitsEq : ∀ i, (hcom'.hcom.bank i).bits = (sS.hcom.hcom.bank i).bits)
    (hok : ok = true → sS.hyb.p1.check1Ok mId j = some true ∧
      ∀ sp, sS.hyb.p1.req mId = some sp →
        c0BranchOk c κ hcom' sS.ot sp mId j ((sS.hyb.p1.choice mId j).getD false) = true) :
    C0Inv c κ C ({ sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok mId
          (Function.update (sS.hyb.p1.check2Ok mId) j (some ok)) } }
      hcom := hcom' }, sF) :=
  c0Inv_update_sess hInv hInv.corruptEq hH' (by rw [hbitsEq 0]; exact OptExt.refl _) (hbitsEq 1)
    (OptExt.refl _) rfl rfl
    (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
      rfl, rfl, rfl, rfl⟩)
    (fun _ _ => rfl) fun hfr => { hfr with
      check2Imp := fun k hk => by
        dsimp only at hk
        rw [Function.update_self] at hk
        by_cases hkj : k = j
        · subst hkj
          rw [Function.update_self, Option.some.injEq] at hk
          exact hok hk
        · exact hfr.check2Imp k (by rwa [Function.update_of_ne hkj] at hk)
      beaverEImp := fun e he =>
        absurd ((allNat_eq_true_iff _ _).mp (hfr.beaverEImp e he).1 j hj) (by simp [hck2N]) }

theorem c0_step_respondChal2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (mId j : ℕ) (es : List Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.respondChal2 mId j es)))) (sS, sF) :=
  c0_mid_guard hInv (.inr (.inr (.inr ⟨mId, j, es, rfl⟩))) fun h1 hg => by
  have ⟨⟨⟨⟨⟨hm, hj⟩, hck1⟩, hck2N⟩, _⟩, _⟩ :
      ((((mId < cap κ ∧ j < mulCheckReps κ) ∧ sS.hyb.p1.check1Ok mId j = some true) ∧
        sS.hyb.p1.check2Ok mId j = none) ∧ es.length = mulCheckReps κ) ∧
        sS.hyb.p1.aborted mId = false := by
    simpa [c0MidGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Option.isNone_iff_eq_none] using hg
  have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
  obtain ⟨_, hall, hck1Ok⟩ := hs.check1Imp j hck1
  obtain ⟨sp, hreqS, hpop, _⟩ := hs.barrierPop hall
  obtain ⟨ch, hch, hrv, hbC, hbV⟩ := hpop j hj
  obtain ⟨hbase, hm1⟩ := by simpa [hch] using hck1Ok sp hreqS
  refine c0_checkRecv_step true h0 h1 mId j hInv hm hj hall hreqS hch hrv es
    (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hg hck2N trivial
    (hs.deliv_false_of_check2_ne hj fun h => nomatch h.symm.trans hck2N)
    (c0_setCheck2_inv (ok := false) (hInv.abort1 mId) hj hck2N (hInv.abort1 mId).hcom (fun _ => rfl)
      fun h => nomatch h)
    fun ys hres hcrReal => ?_
  let vs := c0OTOutput κ sS.ot sp mId j ch
  let as : List Bool := List.ofFn fun t : Fin (mulCheckReps κ) =>
    ((vs.getD (mulCheckReps κ + t.val + 1) false ^^
      (es.getD t.val false && vs.getD 0 false)) ^^ (ys.getD t.val false && ch))
  have htLen {t : ℕ} (ht : t < mulCheckReps κ) : mulCheckReps κ + t + 1 < mulOTLen κ :=
    Nat.add_lt_add_right (by omega : mulCheckReps κ + t < 2 * mulCheckReps κ) 1
  have h0L : 0 < mulOTLen κ := Nat.zero_lt_succ _
  have hopenSim : openB2Pure (cap κ) κ mId j es ys (mulCheckReps κ) sS.hcom =
      setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom :=
    openB2Pure_eq_setOpenedB2Loop
      (fun _ ht => c0_linB2_allCommitted ht (by simp [hbC]) fun k hk => by simp [hbV k hk])
      fun t ht => by
        rw [xorBits_linB2, hbC, hbV 0 h0L, hbV _ (htLen ht), List.getD_ofFn_of_lt _ ht false]
        rfl
  have hbrOk : c0BranchOk (cap κ) κ sS.hcom sS.ot sp mId j ch = true := by
    simp only [c0BranchOk, hbase, hm1, Bool.true_and, allNat_eq_true_iff]
    intro _ ht
    have herr := c0_checkRecv_error_eq (vShift := mulCheckReps κ) h0 hInv
      (xorBits_linY2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j)
      (xorBits_linA2 (sS.hcom.hcom.bank 0).bits (cap κ) κ mId j) hres ht
    simpa [hbase] using herr
  let hcom' := setOpenedB2Loop (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
  obtain ⟨hbitsEq, hb0Eq⟩ :=
    setOpenedB2Loop_bits_other (cap κ) κ mId j es ys as (mulCheckReps κ) sS.hcom
  let sS' := { sS with
    hyb := { sS.hyb with p1 := { sS.hyb.p1 with
      check2Ok := Function.update sS.hyb.p1.check2Ok mId
        (Function.update (sS.hyb.p1.check2Ok mId) j (some true)) } }
    hcom := hcom' }
  dsimp only [c0MidGuard] at hg
  refine c0Step_det (s' := (sS', sF)) (r := .inr (.inl .ack))
    (closeEval_sim_outer_pure rfl (by
      simp only [hComMulSimNetP1, h1, h0, hg, hch, hrv, hres, ↓reduceIte, hopenSim]
      rfl))
    (fun ω => ?_)
    (c0_setCheck2_inv hInv hj hck2N
      (SplitHComInv.setOpenedB2LoopS h1 κ mId j es ys as (mulCheckReps κ) hInv.hcom)
      hbitsEq fun _ => ⟨hck1, fun sp' h' => Option.some.inj (hreqS.symm.trans h') ▸
        by simpa [hcom', hch] using (c0BranchOk_congr_bank0 (hbitsEq 0)).trans hbrOk⟩) le_rfl
  rw [closeEval_real_outer]
  simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
    hch, hrv, Option.map_some]
  rw [realOuterEval_bind_of_pure (runFrom_eager_checkRecv h1 _ _ _ _ _ _ _ _)]
  dsimp only
  rw [hcrReal ω]
  dsimp only
  rw [realOuterEval_bind_of_pure (runFrom_eager_openB2 h1 _ _ _ _ _ _ _ _), realOuterEval_pure]
  set ef := c0Eff (cap κ) κ sS sF ω
  rw [openB2Pure_eq_setOpenedB2Loop (c := cap κ) (κ := κ) (mId := mId) (j := j)
      (es := es) (ys := ys) (as := as) (n := mulCheckReps κ)
      (h := splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom sF.hcomAnd
        (ef.aux (cap κ) κ))
      (fun _ ht => c0_linB2_allCommitted ht
        (by simp [splitHCom_bits_aux_some h1 (c_le_slotChoiceC ..)
          (Option.isSome_iff_exists.mpr ⟨_, hbC⟩)])
        fun k hk => by simp [splitHCom_bits_aux_some h1 (c_le_slotRecvV ..)
          (Option.isSome_iff_exists.mpr ⟨_, hbV k hk⟩)])
      (fun t ht => by
        rw [xorBits_linB2, splitHCom_bits_aux_some h1 (c_le_slotChoiceC ..)
            (Option.isSome_iff_exists.mpr ⟨_, hbC⟩),
          splitHCom_bits_aux_some h1 (c_le_slotRecvV _ _ _ _ 0)
            (Option.isSome_iff_exists.mpr ⟨_, hbV 0 h0L⟩),
          splitHCom_bits_aux_some h1 (c_le_slotRecvV ..)
            (Option.isSome_iff_exists.mpr ⟨_, hbV _ (htLen ht)⟩)]
        simp only [Option.getD_some, MulEff.aux, decodeAuxBit1_slotChoiceC _ _ _ hj,
          decodeAuxBit1_slotRecvV _ _ _ hj h0L, decodeAuxBit1_slotRecvV _ _ _ hj (htLen ht),
          ← ef.vList_getD κ mId j h0L, ← ef.vList_getD κ mId j (htLen ht),
          as, List.getD_ofFn_of_lt _ ht false]
        obtain ⟨_, hy, _, _⟩ := (checkRecvPure_passed_imp hres).2 t ht
        have hy' := (hInv.hcom.corruptOpenSound 0 h0 _ _ hy).2
        rw [xorBits_linY2] at hy'
        exact hy' ▸ c0_check_expect_eq (t := mulCheckReps κ + t) hInv hm hj (by omega) hall hreqS
          hch (by simp [hrv]) ω),
    splitHCom_setOpenedB2Loop_aux sF.hcomAnd _,
    hInv.eff_eq_of_ext (sS' := sS') (sF' := sF) rfl rfl rfl rfl rfl
      (hb0Eq ▸ OptExt.refl _) (OptExt.refl _) (OptExt.refl _) ω]

end Cslib.Crypto.Protocols.UC
