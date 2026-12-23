/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0Mid
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Corrupt-Party-`0` Beaver Steps and Statistical Closeness Bound (`hComMulProtocol`)

Completes the `0 ∈ C ∧ 1 ∉ C` simulation proof by establishing `C0Step` for `openE`, `commitV`,
`finish1`, and `abortParty _ 1`, and combines all transitions into a concrete,
information-theoretic statistical closeness (`CloseTo`) bound between `hComMulProtocol cap` (with
`dummyAdversary`) and `(fHComMul cap).toProtocol` (with `hComMulSim cap`), with error at most
`(cap κ : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)`, in the `(fHComAnd,
fotFixedLen.multiSession)`-hybrid, static-corruption, pull-only, call-bounded UC model. This is
an intermediate closeness theorem for `0 ∈ C ∧ 1 ∉ C`, not full asymptotic `Realizes`: it
combines with the companion static-corruption bounds and `hComMulSim_polyBounded` under a
`PolynomiallyBounded cap` hypothesis toward `#1212` (while computational PPT UC belongs to
`#11047`).

## Main results

* `closeTo_exec_hComMul_corrupt0`: concrete statistical closeness (`CloseTo`) bound for
  `hComMulProtocol` against a statically corrupt party `0` (`0 ∈ C ∧ 1 ∉ C`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Shared corrupt-party-`0` outer helpers -/

private def c0P1Guard (c κ : ℕ) (q : MulNetQ) (p1 : MulP1State) : Bool :=
  match q with
  | .openE mId =>
    decide (mId < c) && (p1.beaverE mId).isNone && !p1.aborted mId &&
      allNat (fun j => p1.check2Ok mId j == some true) (mulCheckReps κ)
  | .commitV mId => decide (mId < c) && (p1.beaverV mId).isNone && !p1.aborted mId
  | .finish1 mId => decide (mId < c) && (p1.outShare mId).isNone && !p1.aborted mId
  | .abortParty mId _ => decide (mId < c) && (p1.outShare mId).isNone
  | _ => false

private def c0P1Ready (q : MulNetQ) (p1 : MulP1State) : Bool :=
  match q with
  | .commitV mId => (p1.beaverE mId).isSome
  | .finish1 mId => (p1.beaverV mId).isSome
  | _ => true

private theorem c0_p1_guard {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq4 : (∃ m, q = .openE m) ∨ (∃ m, q = .commitV m) ∨ (∃ m, q = .finish1 m) ∨
      (∃ m, q = .abortParty m 1))
    (htrue : c0P1Guard (cap κ) κ q sS.hyb.p1 = true →
      C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  cases hg : c0P1Guard (cap κ) κ q sS.hyb.p1
  · rcases hq4 with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      (dsimp only [c0P1Guard] at hg
       exact c0_outer_noop_pure hInv .ack rfl
         (by simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, Bool.false_eq_true])
         fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
           Option.isNone_map, hg, Bool.false_eq_true])
  · exact htrue hg

private theorem c0_p1_ready {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hq2 : (∃ m, q = .commitV m) ∨ (∃ m, q = .finish1 m))
    (hgo : c0P1Guard (cap κ) κ q sS.hyb.p1 = true → c0P1Ready q sS.hyb.p1 = true →
      C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) :=
  c0_p1_guard h1 hInv (hq2.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))))
    fun hg => by
  cases hr : c0P1Ready q sS.hyb.p1
  · rcases hq2 with ⟨mId, rfl⟩ | ⟨mId, rfl⟩
    · have hbe := Option.not_isSome_iff_eq_none.mp (by simpa [c0P1Ready] using hr)
      dsimp only [c0P1Guard] at hg
      exact c0_outer_noop_pure hInv .ack rfl
        (by cases hq : sS.hyb.p1.req mId <;>
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hbe, hq])
        fun _ => by cases hq : (sF.mulSlots mId).req 1 <;>
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
            Option.isNone_map, hg, hbe, hq]
    · have hbv := Option.not_isSome_iff_eq_none.mp (by simpa [c0P1Ready] using hr)
      dsimp only [c0P1Guard] at hg
      exact c0_outer_noop_pure hInv .ack rfl
        (by cases hq : sS.hyb.p1.req mId <;> cases he : sS.hyb.p1.beaverE mId <;>
          simp only [hComMulSimNetP1, h1, ↓reduceIte, hg, hbv, hq, he])
        fun _ => by cases hq : (sF.mulSlots mId).req 1 <;> cases he : sS.hyb.p1.beaverE mId <;>
          simp only [hComMulNetHandle, hComMulNetP1, mkRealState, mkP1, h1, ↓reduceIte,
            Option.isNone_map, hg, hbv, Option.map_none, hq, he]
  · exact hgo hg hr

private theorem c0_p1_abort_outer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {mId : ℕ}
    {q : MulNetQ} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hdF : (sF.mulSlots mId).delivered 1 = false)
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS =
      simOutTag <$> hComMulSimNetP1 (cap κ) κ C q sS)
    (hsim : simEval cap κ C simOutTag (hComMulSimNetP1 (cap κ) κ C q sS) sF =
      simEval cap κ C simOutTag (do
        let _ ← qIdealBack (.abortMul mId 1)
        pure (.ack, { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
          aborted := Function.update sS.hyb.p1.aborted mId true } } })) sF)
    (hreal : ∀ ω, let t := mkRealState (cap κ) κ C sS sF (c0Eff (cap κ) κ sS sF ω)
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q t.1) t.2 =
        PMF.pure (.inr (.inl .ack), ({ t.1 with p1 := { t.1.p1 with
          aborted := Function.update t.1.p1.aborted mId true } }, t.2))) :
    C0Step cap κ C (.inr (.inr (.outer q))) (sS, sF) :=
  c0_step_p1_abort h0 h1 mId q sS.hyb.p1 hm hdF rfl rfl (fun _ => rfl)
    ((closeEval_sim_outer cap κ C q sS sF hq).trans hsim)
    (fun ω => by
      rw [closeEval_real_outer, hreal ω]
      simp only [mkRealState, h0, h1, ↓reduceIte, mkP1]
      rfl) (hInv.abort1 mId)

private theorem c0_pop_isSome {c κ mId : ℕ} {sS : HComMulSimState} {sp : MulSpec}
    (hpop : ∀ j < mulCheckReps κ, ∃ ch,
      sS.hyb.p1.choice mId j = some ch ∧
      sS.hyb.p1.recvV mId j = some (c0OTOutput κ sS.ot sp mId j ch) ∧
      (sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j) = some ch ∧
      ∀ t < mulOTLen κ, (sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId j t) =
        some ((c0OTOutput κ sS.ot sp mId j ch).getD t false)) :
    (∀ k < mulCheckReps κ, (sS.hyb.p1.choice mId k).isSome = true) ∧
    (∀ k < mulCheckReps κ, (sS.hyb.p1.recvV mId k).isSome = true) ∧
    (∀ k < mulCheckReps κ, ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true) ∧
    (∀ k < mulCheckReps κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ mId k 0)).isSome = true) :=
  ⟨fun k hk => (hpop k hk).elim fun _ h => h.1 ▸ rfl,
   fun k hk => (hpop k hk).elim fun _ h => h.2.1 ▸ rfl,
   fun k hk => (hpop k hk).elim fun _ h => h.2.2.1 ▸ rfl,
   fun k hk => (hpop k hk).elim fun _ h => h.2.2.2 0 (by simp [mulOTLen]) ▸ rfl⟩

private theorem c0_xorRange_effC_split {c κ mId jStar : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hm : mId < c) (hjS : jStar < mulCheckReps κ)
    (hall : allNat (sS.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hhi : c0HonestIdx c κ sS mId = some jStar) (ω : C0CoinSpace c κ) :
    xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ) =
      (c0EffC c κ sS sF ω mId jStar ^^
        xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false) := by
  have h1 : xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ) =
      xorRange (fun k => if hk : k < mulCheckReps κ then
        (fun i : Fin (mulCheckReps κ) => c0EffC c κ sS sF ω mId i.val) ⟨k, hk⟩ else false)
        (mulCheckReps κ) := xorRange_congr fun k hk => by simp [hk]
  rw [h1, xorRange_eq_xor_xorOther ⟨jStar, hjS⟩ (fun i => c0EffC c κ sS sF ω mId i.val)]
  congr 1
  dsimp only [xorOther]
  refine xorRange_congr fun k _ => ?_
  split_ifs with h
  · simp [c0EffC, hm, h.1, hall, hhi, h.2]
  · rfl

private theorem c0_linD_opened_sound {c κ mId idA : ℕ} {C : Finset (Fin 2)} {d : Bool}
    {sS : HComMulSimState} {sF : HComMulState} (h0 : (0 : Fin 2) ∈ C)
    (hInv : C0Inv c κ C (sS, sF))
    (hod : (sS.hcom.stepInput 1 (.queryOpen (linD c κ mId idA))).1 =
      some (.openedLin (linD c κ mId idA) d)) :
    ∃ a, (sS.hcom.hcom.bank 0).bits idA = some a ∧ d = (c0BitR c κ sS.hcom mId ^^ a) := by
  obtain ⟨hcomD, hxorD⟩ := hInv.hcom.corruptOpenSound 0 h0 _ _ (queryOpen_eq_openedLin_imp hod)
  have haS := (allCommitted_eq_true_iff _ _).mp hcomD idA (by simp [linD])
  rcases Option.isSome_iff_exists.mp haS with ⟨a, ha⟩
  rw [xorBits_linD, ha, Option.getD_some] at hxorD
  exact ⟨a, ha, hxorD.symm⟩

/-! ### Honest party-`1` action 7: `openE` -/

private theorem c0_step_openE {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.openE mId)))) (sS, sF) :=
  c0_p1_guard h1 hInv (.inl ⟨mId, rfl⟩) fun hg => by
  dsimp only [c0P1Guard] at hg
  have ⟨⟨⟨hm, hbeN⟩, _⟩, hallC2⟩ : ((mId < cap κ ∧ sS.hyb.p1.beaverE mId = none) ∧
      sS.hyb.p1.aborted mId = false) ∧
      allNat (fun j => sS.hyb.p1.check2Ok mId j == some true) (mulCheckReps κ) = true := by
    simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
  have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
  have hc2All k (hk : k < mulCheckReps κ) := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallC2 k hk)
  have hall := (hs.check1Imp 0 (hs.check2Imp 0 (hc2All 0 (Nat.succ_pos κ))).1).2.1
  obtain ⟨sp, hreqS, hpop, hbad⟩ := hs.barrierPop hall
  have hreqF := hs.reqSim sp hreqS
  have ⟨jStar, hhi⟩ : ∃ jStar, c0HonestIdx (cap κ) κ sS mId = some jStar := by
    cases hh : c0HonestIdx (cap κ) κ sS mId with
    | some jStar => exact ⟨jStar, rfl⟩
    | none =>
      obtain ⟨k, hk, hbf⟩ := hbad hh
      exact absurd hbf (by simp [(hs.check2Imp k (hc2All k hk)).2 sp hreqS])
  have hjS := (c0HonestIdx_some_imp hreqS hhi).1
  cases hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB with
  | none =>
    exact c0_outer_noop hInv .ack rfl (by simp only [hComMulSimNetP1, h1, hg, hreqS, ↓reduceIte,
      simEval_queryCommit, backdoor_queryCommit_beq_isSome, hb, Option.isSome_none,
      Bool.false_eq_true, simEval_pure]) fun _ => by simp only [hComMulNetHandle, hComMulNetP1,
        mkRealState, h1, ↓reduceIte, mkP1, hg, hreqF, hb, realOuterEval_pure]
  | some b =>
    let sS' (e : Bool) : HComMulSimState := { sS with
      hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        beaverE := Function.update sS.hyb.p1.beaverE mId (some e) } }
      hcom := sS.hcom.setOpened 1 (linE (cap κ) κ mId sp.idB) e }
    let oth := xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false
    let L := c0LensChoice (cap κ) κ ⟨mId, hm⟩ ⟨jStar, hjS⟩
    have hhiAll e m : c0HonestIdx (cap κ) κ (sS' e) m = c0HonestIdx (cap κ) κ sS m :=
      c0HonestIdx_congr rfl rfl (setOpened_bits sS.hcom 1 (linE (cap κ) κ mId sp.idB) e 0)
    have heffEq e ω : c0Eff (cap κ) κ (sS' e) sF ω =
        c0Eff (cap κ) κ sS sF (L.set ω (e ^^ (b ^^ oth))) := by
      have hc m k : c0EffC (cap κ) κ (sS' e) sF ω m k =
          c0EffC (cap κ) κ sS sF (L.set ω (e ^^ (b ^^ oth))) m k := by
        dsimp only [c0EffC]
        by_cases hmm : m = mId
        · subst hmm
          by_cases hkj : k = jStar
          · simp [hkj, sS', hm, hjS, hall, hhiAll, hhi, hbeN, hreqS, hb, L, c0LensChoice,
              StateLens.comp, StateLens.funUpdate, oth]
          · by_cases hk : k < mulCheckReps κ <;> simp [sS', hm, hk, hall, hhiAll, hhi, hkj]
        · by_cases hm' : m < cap κ <;> by_cases hk : k < mulCheckReps κ <;>
            simp [sS', hm', hk, hhiAll, hmm, L, c0LensChoice, StateLens.comp, StateLens.funUpdate,
              Fin.ext_iff]
      ext m k t <;> first | rfl | exact hc m k | simp [c0Eff, c0EffV, sS', hc m k]
    have hsim : Machine.closeEval (((execMachine (fHComMul cap).toProtocol
        (hComMulSim cap) κ C).handle (.inr (.inr (.outer (.openE mId))))).run (sS, sF)) =
        unifBool.eval.bind fun e => PMF.pure (.inr (.inl .ack), (sS' e, sF)) :=
      (closeEval_sim_outer cap κ C (.openE mId) sS sF rfl).trans (by
        simp only [hComMulSimNetP1, h1, hg, hreqS, ↓reduceIte, simEval_queryCommit,
          backdoor_queryCommit_beq_isSome, hb, Option.isSome_some, simEval_sample_bind]
        exact congrArg (PMF.bind _) (funext fun _ => simEval_pure simOutTag _ _))
    have ⟨hch, _, hCBit, _⟩ := c0_pop_isSome hpop
    refine budgetedKernelStep_of_exact_eq
      (mkKernel_step_expose_xor_unifBool L (fun _ => b ^^ oth) (fun _ _ => rfl) hsim (fun ω => ?_)
        fun e ω x => by rw [heffEq, heffEq, L.set_set]) hsim fun y hy => ?_
    · set ef := c0Eff (cap κ) κ sS sF ω
      have hval : (xorRange (ef.c mId) (mulCheckReps κ) ^^ b) = (L.get ω ^^ (b ^^ oth)) := by
        dsimp only [ef, c0Eff, oth]
        rw [c0_xorRange_effC_split (sF := sF) hm hjS hall hhi ω,
          show c0EffC (cap κ) κ sS sF ω mId jStar = L.get ω by simp [c0EffC, hm, hjS, hall, hhi,
            hbeN, L, c0LensChoice, StateLens.comp, StateLens.funUpdate],
          Bool.xor_comm _ b, Bool.xor_left_comm b]
      have hsp := splitHCom_linE_spec (extCap := cap κ + cap κ * mulSlotStride κ) (C := C)
        h1 ef (mulSpec_bounds (hs.req1Bounds sp hreqF).2).2.1 hb hCBit
      have hp1C := p1XorC_mkP1 (sF := sF) ef hch
      rw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1, hg,
        hreqF, hb]
      rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure,
        stepInput_openLin_eq_setOpened hsp.1 (hsp.2.trans hval),
        splitHCom_setOpened_aux _ _ _ (linE_not_user ..), heffEq,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false, L.set_get]
      dsimp only [sS', mkP1] at hp1C ⊢
      rw [hp1C, Bool.xor_comm b, hval]
    · obtain ⟨e, _, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      cases (PMF.mem_support_pure_iff _ _).mp hy'
      exact ⟨c0Inv_update_sess hInv hInv.corruptEq
        (hInv.hcom.setOpenedS_honest h1 (linE (cap κ) κ mId sp.idB) e)
        ((setOpened_bits sS.hcom 1 (linE (cap κ) κ mId sp.idB) e 0) ▸ OptExt.refl _)
        (setOpened_bits sS.hcom 1 (linE (cap κ) κ mId sp.idB) e 1) (OptExt.refl _) rfl rfl
        (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hmm _ _,
          rfl, rfl, rfl⟩) (fun _ _ => rfl) fun hfr =>
        { hfr with
          beaverEImp := fun _ _ => ⟨hallC2, ((hhiAll e mId).trans hhi).symm ▸ rfl,
            fun sp' h' => Option.some.inj (hreqS.symm.trans h') ▸ by simp [hb]⟩
          beaverVSome := fun hv => by
            rcases hs.beaverVSome hv with ⟨_, _, _, _, _, _, hbe, _⟩
            exact absurd (hbeN.symm.trans hbe) (by simp) }, le_rfl⟩

/-! ### Honest party-`1` action 8: `commitV` -/

private theorem c0_beaver_share_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {e a b d : Bool}
    (hInv : C0Inv c κ C (sS, sF)) (hm : mId < c) (hreqS : sS.hyb.p1.req mId = some sp)
    (hbe : sS.hyb.p1.beaverE mId = some e) (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : d = (c0BitR c κ sS.hcom mId ^^ a)) (ω : C0CoinSpace c κ) :
    let ef := c0Eff c κ sS sF ω
    (xorRange (fun k => ef.rV mId k 0) (mulCheckReps κ) ^^
      (d && xorRange (ef.c mId) (mulCheckReps κ))) =
      (c0ExtractU c κ sS.hcom mId e d ^^ (a && b)) := by
  dsimp only
  have hs : C0SessInv c κ sS sF mId := hInv.sess mId
  have hall := hs.allReady_of_beaverE hbe
  obtain ⟨hallC2, hhiS, _⟩ := hs.beaverEImp e hbe
  rcases Option.isSome_iff_exists.mp hhiS with ⟨jStar, hhi⟩
  obtain ⟨hjS, hsh⟩ := c0HonestIdx_some_imp hreqS hhi
  set R0 := c0BitR c κ sS.hcom mId
  set U0 := xorRange (fun k => c0BitMaskU c κ sS.hcom mId k 0) (mulCheckReps κ)
  set C1 := xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ)
  set V1 := xorRange (fun k => c0EffV c κ sS sF ω mId k 0) (mulCheckReps κ)
  have hcorr : (U0 ^^ V1) = (R0 && C1) := by
    rw [← xorRange_xor, ← xorRange_and_left]
    refine xorRange_congr fun k hk => ?_
    have hrvK := (hs.readyImp k ((allNat_eq_true_iff _ _).mp hall k hk)).1
    have hbaseK : c0BaseOk c κ sS.hcom sS.ot sp mId k (c0EffC c κ sS sF ω mId k) = true := by
      by_cases hkj : k = jStar
      · exact hkj ▸ (c0BranchOk_parts (c0SessHonest_branch hsh _)).1
      · rw [show c0EffC c κ sS sF ω mId k = (sS.hyb.p1.choice mId k).getD false by
          simp [c0EffC, hm, hk, hall, hhi, hkj]]
        exact (c0BranchOk_parts ((hs.check2Imp k
          (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hallC2 k hk))).2 sp hreqS)).1
    rw [show c0EffV c κ sS sF ω mId k 0 =
        (c0BitMaskU c κ sS.hcom mId k 0 ^^ (c0EffC c κ sS sF ω mId k && R0)) from by
      simp only [c0EffV, hrvK, ↓reduceIte, hreqS]
      exact beq_iff_eq.mp hbaseK]
    grind
  have heEq : e = (b ^^ C1) := by
    change e = (b ^^ xorRange (c0EffC c κ sS sF ω mId) (mulCheckReps κ))
    rw [c0_xorRange_effC_split (sF := sF) hm hjS hall hhi ω,
      show c0EffC c κ sS sF ω mId jStar =
        (e ^^ (b ^^ xorOther ⟨jStar, hjS⟩ fun k => (sS.hyb.p1.choice mId k.val).getD false)) by
        simp [c0EffC, hm, hjS, hall, hhi, hbe, hreqS, hb]]
    generalize xorOther ⟨jStar, hjS⟩ (fun k => (sS.hyb.p1.choice mId k.val).getD false) = x
    cases e <;> cases b <;> cases x <;> rfl
  have hbc := beaver_complete (a := a) (b := b) hcorr
  dsimp only at hbc
  rw [← (hd.trans (Bool.xor_comm R0 a)), ← heEq] at hbc
  change (V1 ^^ (d && C1)) = (((U0 ^^ (e && R0)) ^^ (d && e)) ^^ (a && b))
  rw [← hbc]
  grind

private theorem c0_step_commitV {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.commitV mId)))) (sS, sF) :=
  c0_p1_ready h1 hInv (.inl ⟨mId, rfl⟩) fun hg hr => by
  dsimp only [c0P1Guard, c0P1Ready] at hg hr
  have ⟨hm, hbvN⟩ := (by simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    using hg : (mId < cap κ ∧ sS.hyb.p1.beaverV mId = none) ∧ _).1
  obtain ⟨e, hbe⟩ := Option.isSome_iff_exists.mp hr
  have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
  obtain ⟨sp, hreqS, hpop, _⟩ := hs.barrierPop (hs.allReady_of_beaverE hbe)
  have hreqF := hs.reqSim sp hreqS
  have ⟨hidA, _, _, hidV⟩ := mulSpec_bounds (hs.req1Bounds sp hreqF).2
  rcases Option.isSome_iff_exists.mp ((hs.beaverEImp e hbe).2.2 sp hreqS) with ⟨b, hb⟩
  cases hbitV : (sF.hcomAnd.hcom.bank 1).bits sp.idV with
  | some _ =>
    exact c0_outer_noop hInv .ack rfl (by simp only [hComMulSimNetP1, h1, hg, hreqS, hbe,
      ↓reduceIte, simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbitV,
      Option.isSome_some, Bool.not_true, Bool.false_eq_true, simEval_pure]) fun _ => by
      simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1, hg, hreqF,
        hbe, hbitV, Option.isNone_map, Option.isNone_some, Bool.false_eq_true, realOuterEval_pure]
  | none =>
    have hqD := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
      (linD_not_user (cap κ) κ mId sp.idA)
    rcases queryOpen_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA) with hod | hod | ⟨d, hod⟩
    · exact c0_outer_noop hInv .ack rfl
        (by simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, ↓reduceIte, simEval_queryCommit, bne,
          backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none, Bool.not_false, hod,
          simEval_pure])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none, hqD, hod,
          realOuterEval_pure]
    · exact c0_p1_abort_outer h0 h1 hInv hm (hs.deliv_false_of_beaverV_none hbvN) rfl
        (by simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, ↓reduceIte, simEval_queryCommit, bne,
          backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none, Bool.not_false, hod])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none, hqD, hod,
          realOuterEval_pure]
    · obtain ⟨a, ha, hdEq⟩ := c0_linD_opened_sound h0 hInv hod
      obtain ⟨hr0N, hshN⟩ := hs.beaverVNone hbvN
      have ⟨hch, hrv, hCBit, hVBit⟩ := c0_pop_isSome hpop
      let uStar := c0ExtractU (cap κ) κ sS.hcom mId e d
      let sF' := sF.corruptMulCommitF 0 1 mId sp uStar (uStar ^^ (a && b))
      let sS' := { sS with
        hyb := { sS.hyb with p1 :=
          { sS.hyb.p1 with beaverV := Function.update sS.hyb.p1.beaverV mId (some false) } }
        hcom := sS.hcom.setOpened 1 (linCheckV (cap κ) κ mId sp.idV d) false }
      have ⟨hcor', hhcom', hreq', hsh', hoc', hdel', hab'⟩ :=
        corruptMulCommitF_fields sF 0 1 mId sp uStar (uStar ^^ (a && b))
      simp only [Fin.reduceEq, ↓reduceIte] at hhcom'
      have hb0Eq := setOpened_bits sS.hcom 1 (linCheckV (cap κ) κ mId sp.idV d) false 0
      have hb1FExt := hhcom' ▸ setBit_optExt (uStar ^^ (a && b)) hbitV 1
      have hosN := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hbvN] using hs.outImp h
      refine c0Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
      · have hcap : sF.cap = cap κ := hInv.hcom.capF 0
        have hcm := simEval_corruptMulCommit (cap := cap) (κ := κ) (c := 0) (h := 1) (r := .ack)
          (sS' := sS') (advShare := uStar) h0 (by decide) hInv.corruptEq (hcap ▸ hm)
          (hcap ▸ (hs.req1Bounds sp hreqF).2) hr0N hreqF hshN
          ((hInv.hcom.corruptBits 0 h0 sp.idA hidA).symm.trans ha) hb (by simpa using hbitV)
        simp only [HComMulState.corruptMulShares, show (0 : Fin 2) ∈ sF.corrupt from
          hInv.corruptEq ▸ h0, ↓reduceIte] at hcm
        refine (closeEval_sim_outer cap κ C (.commitV mId) sS sF rfl).trans ?_
        simp only [hComMulSimNetP1, h1, h0, hg, hreqS, hbe, ↓reduceIte, simEval_queryCommit, bne,
          backdoor_queryCommit_beq_isSome, hbitV, Option.isSome_none, Bool.not_false, hod]
        dsimp only [sS', sF', uStar, c0ExtractU, c0BitR, c0BitMaskU] at hcm ⊢
        exact hcm
      · set ef := c0Eff (cap κ) κ sS sF ω
        have hshEq := c0_beaver_share_eq hInv hm hreqS hbe hb hdEq ω
        have hck := splitHCom_linCheckV_spec (extCap := cap κ + cap κ * mulSlotStride κ)
          (C := C) (hF := sF.hcomAnd) h1 ef d (uStar ^^ (a && b)) hidV hVBit hCBit hshEq
        have hvEq := (congrArg₂ (fun x y => x ^^ (d && y))
          (p1XorV_mkP1 (sF := sF) ef hrv) (p1XorC_mkP1 (sF := sF) ef hch)).trans hshEq
        dsimp only [mkP1] at hvEq
        rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbitV, Option.isNone_none, hqD, hod]
        rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _),
          realOuterEval_bind_of_pure (runFrom_eager_qHComAnd h1 _ _), realOuterEval_pure, hvEq,
          splitHCom_commit_user_honest hInv.hcom.leCap (ef.aux (cap κ) κ) h1 hidV hbitV _,
          stepInput_openLin_eq_setOpened hck.1 hck.2,
          splitHCom_setOpened_aux _ _ _ (linCheckV_not_user ..),
          hInv.eff_eq_of_ext (sS' := sS') (sF' := sF') rfl rfl rfl rfl rfl
            (hb0Eq ▸ OptExt.refl _) hb1FExt (OptExt.refl _) ω]
        simp only [sS', sF', hhcom', HComAndState.setBit, Function.update_self]
        refine congrArg PMF.pure
          (Prod.ext rfl (Prod.ext (congrArg (HComMulHybridState.mk _) ?_) rfl))
        congr 1 <;> funext m <;> by_cases hmm : m = mId <;>
          simp [hmm, hreq', hsh', hosN, corruptMulCommitF_slot_ne, uStar]
      · exact c0Inv_update_sess hInv (hcor'.trans hInv.corruptEq)
          (hhcom' ▸ (hInv.hcom.setBitF_honest h1 hidV _).setOpenedS_honest h1 _ false)
          (hb0Eq ▸ OptExt.refl _) (setOpened_bits sS.hcom 1 _ false 1) hb1FExt rfl rfl
          (fun _ h =>
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne h _ _, rfl, rfl⟩)
          (fun _ hmm => corruptMulCommitF_slot_ne 0 1 sp uStar _ hmm) fun hfr =>
          { hfr with
            req1Bounds := by simpa [sF', hreq'] using hfr.req1Bounds,
            reqSim := by simpa [sF', hreq'] using hfr.reqSim,
            beaverVNone := fun h => by simp at h, outImp := fun _ => by simp,
            beaverVSome := fun _ => ⟨sp, e, a, uStar, uStar ^^ (a && b), hreqS, hbe,
              by simp [sF', hreq'], hb0Eq ▸ ha, hsh', by
                simpa only [uStar, c0ExtractU, c0BitR, c0BitMaskU, hb0Eq] using
                  congrArg (c0ExtractU (cap κ) κ sS.hcom mId e) hdEq,
              by simp [sF', hhcom', HComAndState.setBit], hoc'⟩,
            delivEq := hdel'.symm ▸ hfr.delivEq, abortEq := hab'.symm ▸ hfr.abortEq }

/-! ### Honest party-`1` actions 9 & 10: `finish1` and `abortParty` -/

private theorem c0_step_finish1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.finish1 mId)))) (sS, sF) :=
  c0_p1_ready h1 hInv (.inr ⟨mId, rfl⟩) fun hg hr => by
    dsimp only [c0P1Guard, c0P1Ready] at hg hr
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    have ⟨⟨hm, hosN⟩, habF⟩ : (mId < cap κ ∧ sS.hyb.p1.outShare mId = none) ∧
        sS.hyb.p1.aborted mId = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    obtain ⟨vSim, hbv⟩ := Option.isSome_iff_exists.mp hr
    have hs : C0SessInv (cap κ) κ sS sF mId := hInv.sess mId
    have hdF : (sF.mulSlots mId).delivered 1 = false := hs.delivEq.symm.trans (by simp [hosN])
    have habFF : (sF.mulSlots mId).aborted 1 = false := hs.abortEq.symm.trans habF
    rcases hs.beaverVSome hr with ⟨sp, e, a, u, v, hreqS, hbe, hr0, ha, hsh, huEq, hvF, hoc1⟩
    have hreqF := hs.reqSim sp hreqS
    have hidU := (mulSpec_bounds (hs.req1Bounds sp hreqF).2).2.2.1
    have hqD := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
      (linD_not_user (cap κ) κ mId sp.idA)
    have hqU := realOuterEval_queryOpen_aux (cap := cap) h1 hInv.hcom
      (linCheckU_not_user (cap κ) κ mId sp.idU e)
    rcases queryOpen_cases sS.hcom 1 (linD (cap κ) κ mId sp.idA) with hod | hod | ⟨d, hod⟩
    swap
    · exact c0_p1_abort_outer h0 h1 hInv hm hdF rfl
        (by simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte, hod])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some, hqD, hqU, hod,
          realOuterEval_pure]
    all_goals
      rcases queryOpen_cases sS.hcom 1 (linCheckU (cap κ) κ mId sp.idU e) with
        hou | hou | ⟨_w, hou⟩
    all_goals try
      refine c0_outer_noop hInv .ack rfl ?_ fun _ => ?_
      · simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte, hod, hou,
          simEval_pure]
      · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some, hqD, hqU, hod, hou,
          realOuterEval_pure]
    all_goals try
      refine c0_p1_abort_outer h0 h1 hInv hm hdF rfl ?_ fun _ => ?_
      · simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte, hod, hou]
      · simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some, hqD, hqU, hod, hou,
          realOuterEval_pure]
    by_cases hw : _w = (d && e)
    · obtain ⟨a', ha', hdEq⟩ := c0_linD_opened_sound h0 hInv hod
      cases Option.some.inj (ha'.symm.trans ha)
      obtain ⟨hcomU, hxorU⟩ :=
        hInv.hcom.corruptOpenSound 0 h0 _ _ (queryOpen_eq_openedLin_imp hou)
      rcases Option.isSome_iff_exists.mp
          ((allCommitted_eq_true_iff _ _).mp hcomU sp.idU (by simp [linCheckU])) with ⟨u0, hu0⟩
      have huF : (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u := by
        rw [xorBits_linCheckU, hu0, Option.getD_some, hw, hdEq] at hxorU
        dsimp only [c0ExtractU, c0BitR, c0BitMaskU] at hxorU huEq
        rw [← hInv.hcom.corruptBits 0 h0 sp.idU hidU, hu0, huEq, ← hxorU,
          ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      let sS' := { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        outShare := Function.update sS.hyb.p1.outShare mId (some vSim) } } }
      let sF' := sF.deliverF mId 1
      have ⟨hcor', hhcom', hreq', hsh', hoc', hab'⟩ := deliverF_fields sF mId 1
      refine c0Step_det (s' := (sS', sF')) (r := .inr (.inl .ack)) ?_ (fun ω => ?_) ?_ le_rfl
      · refine (closeEval_sim_outer cap κ C (.finish1 mId) sS sF rfl).trans ?_
        simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte, hod, hou, hw,
          beq_self_eq_true]
        rw [simEval_qIdealBack_bind simOutTag,
          stepBackdoor_deliverMul_eq (hcap ▸ hm) habFF hr0 hsh
            (Or.inl (hInv.corruptEq ▸ h0)) (Or.inr hoc1) huF hvF,
          ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
      · rw [closeEval_real_outer]
        simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h0, h1, ↓reduceIte, mkP1,
          Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some, hqD, hqU, hod, hou, hw,
          beq_self_eq_true, realOuterEval_pure]
        rw [hInv.eff_eq_of_ext (sS' := sS') (sF' := sF') rfl rfl rfl rfl rfl (OptExt.refl _)
          (hhcom' ▸ OptExt.refl _) (OptExt.refl _) ω]
        dsimp only [mkRealState, mkP1, sS', sF']
        simp only [hhcom', hreq', hsh']
        refine congrArg PMF.pure
          (Prod.ext rfl (Prod.ext (congrArg (HComMulHybridState.mk _) ?_) rfl))
        congr 1
        exact funext fun m => by by_cases hmm : m = mId <;> simp [hmm]
      · exact c0Inv_update_sess hInv (hcor'.trans hInv.corruptEq) (hhcom' ▸ hInv.hcom)
          (OptExt.refl _) rfl (hhcom' ▸ OptExt.refl _) rfl rfl
          (fun _ hmm => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            Function.update_of_ne hmm _ _, rfl⟩)
          (fun _ hmm => deliverF_slot_ne 1 hmm) fun hfr =>
          { hfr with
            req1Bounds := (hreq' mId) ▸ hfr.req1Bounds, reqSim := (hreq' mId) ▸ hfr.reqSim
            beaverVNone := by simpa [sF', hreq', hsh'] using hfr.beaverVNone
            beaverVSome := by simpa [sF', hhcom', hreq', hsh', hoc'] using hfr.beaverVSome
            outImp := fun _ => by simp [hbv], delivEq := by simp [sF', deliverF_delivered]
            abortEq := (hab' mId) ▸ hs.abortEq }
    · exact c0_p1_abort_outer h0 h1 hInv hm hdF rfl
        (by simp only [hComMulSimNetP1, h1, hg, hreqS, hbe, hbv, ↓reduceIte, hod, hou,
              beq_eq_false_iff_ne.mpr hw, Bool.false_eq_true])
        fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte,
          mkP1, Option.isNone_map, hg, hreqF, hbe, hbv, Option.map_some, hqD, hqU, hod, hou,
          beq_eq_false_iff_ne.mpr hw, Bool.false_eq_true, realOuterEval_pure]

private theorem c0_step_abortParty1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C0Inv (cap κ) κ C (sS, sF)) :
    C0Step cap κ C (.inr (.inr (.outer (.abortParty mId 1)))) (sS, sF) :=
  c0_p1_guard h1 hInv (.inr (.inr (.inr ⟨mId, rfl⟩))) fun hg => by
    dsimp only [c0P1Guard] at hg
    have ⟨hm, hosN⟩ : mId < cap κ ∧ sS.hyb.p1.outShare mId = none := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hg
    exact c0_p1_abort_outer h0 h1 hInv hm
      ((hInv.sess mId).delivEq.symm.trans (by simp [hosN])) rfl
      (by simp only [hComMulSimNetP1, h1, hg, ↓reduceIte])
      fun _ => by simp only [hComMulNetHandle, hComMulNetP1, mkRealState, h1, ↓reduceIte,
        mkP1, Option.isNone_map, hg, realOuterEval_pure]

/-! ### Main corrupt-party-`0` statistical closeness theorem -/

/-- Concrete, information-theoretic statistical closeness (`CloseTo`) bound between
`hComMulProtocol cap` (with `dummyAdversary`) and `(fHComMul cap).toProtocol` (with
`hComMulSim cap`) against a statically corrupt party `0` (`0 ∈ C ∧ 1 ∉ C`), with error at most
`cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` in the `(fHComAnd, fotFixedLen.multiSession)`-hybrid,
pull-only, call-bounded UC model. -/
theorem closeTo_exec_hComMul_corrupt0 (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    CloseTo (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval
      ((cap κ : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) := by
  rw [eval_exec_hComMul_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComMulRealEager cap κ C)
    (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (C0Inv (cap κ) κ C) (c0Kernel (cap κ) κ C) (c0Budget (cap κ) κ) _ (Z κ z)
    (mkKernel_init cap κ C (c0Eff (cap κ) κ))
    (fun s hs => by
      cases (PMF.mem_support_pure_iff _ _).mp (hComMul_sim_init_eval cap κ C ▸ hs)
      exact ⟨C0Inv.init (cap κ) κ C, c0Budget_init_le (cap κ) κ _⟩)
    (fun q ⟨sS, sF⟩ k₁ k₂ hInv hIH => ?_)
  have hstep : C0Step cap κ C q (sS, sF) := by
    rcases q with ⟨i, x⟩ | nq
    · exact c0_step_inl h0 i x hInv
    · rcases nq with ⟨i, x⟩ | cq
      · exact c0_step_inr_inl i x hInv
      · cases cq with
        | sub idx subQ =>
          fin_cases idx
          · exact c0_step_sub0 h1 subQ hInv
          · exact c0_step_sub1 h1 subQ hInv
        | outer oq =>
          cases oq with
          | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
          | openD _ | commitU _ | finish0 _ => exact c0_step_p0_corrupt h0 _ hInv trivial
          | startOT1 m j => exact c0_step_startOT1 m j hInv
          | commitOT1 m j => exact c0_step_commitOT1 h0 m j hInv
          | check0Com m j => exact c0_step_check0Com h0 m j hInv
          | sendChal1 m j => exact c0_step_sendChal1 m j hInv
          | verifyChal1 m j => exact c0_step_verifyChal1 h0 m j hInv
          | respondChal2 m j es => exact c0_step_respondChal2 h0 m j es hInv
          | openE m => exact c0_step_openE h0 h1 m hInv
          | commitV m => exact c0_step_commitV h0 h1 m hInv
          | finish1 m => exact c0_step_finish1 h0 h1 m hInv
          | abortParty m p =>
            fin_cases p
            · exact c0_step_p0_corrupt h0 _ hInv trivial
            · exact c0_step_abortParty1 h0 h1 m hInv
  exact hstep k₁ k₂ hIH

end Cslib.Crypto.Protocols.UC
