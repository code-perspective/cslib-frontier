/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestState

/-!
# Both-Honest Outer-Step Drivers and Algebraic Helpers for `hComMulProtocol`

Provides shared `commitOut` (`commitU`/`commitV`) and `finish` (`finish0`/`finish1`) outer-step
drivers and shared `linY1`/`linA1`/`linY2`/`linA2` commitment/XOR specifications over
`HComMulBothHonestState` in the library's call-bounded, static-corruption, pull-only UC execution
model.

## Main definitions

* `bhCommitOutS`, `bhCommitOutReal`, `bhDeliverS`: simulator and post-step real-state builders for
  `commitU`/`commitV` and `finish0`/`finish1`.

## Main results

* `bhStepOk_commitOut`: shared `computeMul` / `commitMulOut` driver for `commitU` and `commitV`.
* `bhStepOk_finish`, `bh_mkP_deliverF`: shared `deliverMul` driver for `finish0` and `finish1`.
* `bh_linYA1_spec`, `bh_linYA2_spec`, `bh_xor_u0_of_shares`, `bh_xor_c_of_beaverE`: shared
  Beaver-share and linear-check specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Private `u0` coin lens -/

private def bhLensU0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) Bool :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.u0, set := fun s f => { s with u0 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private theorem bhLensU0_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').rBit = (ω m').rBit ∧
    (((bhLensU0 m j).set ω b) m').choice = (ω m').choice ∧
    (((bhLensU0 m j).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensU0 m j).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensU0 m j).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensU0 m j).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensU0_set_u0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').u0 =
      if m' = m then Function.update (ω m).u0 j b else (ω m').u0 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

/-! ### Shared `computeMul` and Beaver-share algebraic helpers (used by `commitU` and `commitV`) -/

/-- Ideal state after setting `shares := some (u, v)` at session `mId`. -/
private def bhSetShares (sF : HComMulState) (mId : ℕ) (u v : Bool) : HComMulState :=
  sF.setMul mId { sF.mulSlots mId with shares := some (u, v) }

private theorem bh_xorRange_of_zero {κ : ℕ} (g : ℕ → Bool) (raw : Fin (mulCheckReps κ) → Bool)
    (target : Bool)
    (h0 : g 0 = (target ^^ xorOther (⟨0, Nat.succ_pos κ⟩ : Fin (mulCheckReps κ)) raw))
    (hne : ∀ k (hk : k < mulCheckReps κ), k ≠ 0 → g k = raw ⟨k, hk⟩) :
    xorRange g (mulCheckReps κ) = target := by
  let j0 : Fin (mulCheckReps κ) := ⟨0, Nat.succ_pos κ⟩
  let f : Fin (mulCheckReps κ) → Bool := fun j => g j.val
  rw [xorRange_congr (g := fun k => if hk : k < mulCheckReps κ then f ⟨k, hk⟩ else false)
      (fun k hk => by simp [hk, f]),
    xorRange_eq_xor_xorOther j0 f, show f j0 = g 0 from rfl, h0]
  have hoth : xorOther j0 f = xorOther j0 raw :=
    xorRange_congr fun k _ => by split_ifs with h <;> first | rfl | exact hne k h.1 h.2
  rw [hoth]
  cases target <;> cases xorOther j0 raw <;> rfl

theorem bh_xor_u0_of_shares {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {uI vI d e : Bool} (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) =
      ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).u0 _
    (by simp [bhEffU0, hm, hsh, hd, he, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffU0, hm, hk, hne])

theorem bh_xor_c_of_beaverE {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {b e : Bool} (hq1 : sS.hyb.p1.req mId = some sp)
    (he : sS.hyb.p1.beaverE mId = some e) (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (ω : BHCoinSpace c κ) : xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) = (e ^^ b) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).choice _
    (by simp [bhEffC, hm, hq1, he, hb, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffC, hm, hk, hne])

private theorem bh_eff_setShares_eq_set_u0 {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {d e uI vI : Bool} (hnone : (sF.mulSlots mId).shares = none)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    bhEff sS (bhSetShares sF mId uI vI) ω =
      bhEff sS sF ((bhLensU0 ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω
        (((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
          xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0)) := by
  set x := ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
    xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0
  set ω' := (bhLensU0 ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩).set ω x
  have hf := bhLensU0_set_other ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩ ω x
  have hr : bhEffR sS (bhSetShares sF mId uI vI) ω = bhEffR sS sF ω' := funext fun m' => by
    by_cases hm' : m' < c <;>
      simp [bhEffR, bhSetShares, HComMulState.setMul, hm', ω', fun h => (hf ⟨m', h⟩).1]
  have hc : bhEffC sS (bhSetShares sF mId uI vI) ω = bhEffC sS sF ω' :=
    funext fun m' => funext fun j' => by
      by_cases hm' : m' < c <;>
        simp [bhEffC, bhSetShares, HComMulState.setMul, hm', ω', fun h => (hf ⟨m', h⟩).2.1]
  have hu0 : bhEffU0 sS (bhSetShares sF mId uI vI) ω = bhEffU0 sS sF ω' := by
    funext m' j'
    dsimp only [bhEffU0]
    split_ifs with hm' hj' hj0 <;> try rfl
    · subst hj0
      rw [congrFun hr m', show bhEffR sS sF ω' m' = bhEffR sS sF ω m' by
        simp [bhEffR, hm', ω', (hf ⟨m', hm'⟩).1]]
      by_cases hme : m' = mId <;>
        simp [bhSetShares, HComMulState.setMul, hme, hd, he, hnone, ω', bhLensU0_set_u0, x,
          Fin.ext_iff]
    · have hjne : (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ ⟨0, Nat.succ_pos κ⟩ :=
        fun h => hj0 (congrArg Fin.val h)
      by_cases hme : m' = mId <;>
        simp [hme, ω', bhLensU0_set_u0, hjne, Fin.ext_iff]
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun m' => (hf m').2.2.1.symm)
    (fun m' => (hf m').2.2.2.1.symm) (fun m' => (hf m').2.2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.2.symm)

/-- Exposing `u0[0]` when `computeMul` samples a fresh uniform share `uI` (shared by `commitU` and
`commitV`). -/
private theorem bh_computeMul_expose {c κ mId : ℕ} {β : Type} (hm : mId < c)
    {sS : HComMulSimState} {sF : HComMulState} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none) (hd : sS.hyb.p0.beaverD mId = some d)
    (he : sS.hyb.p1.beaverE mId = some e) (g : Bool → MulEff → PMF β) :
    (PMF.uniformOfFintype (BHCoinSpace c κ)).bind (fun ω =>
        g ((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^ (e && bhEffR sS sF ω mId)) ^^
            (d && e)) (bhEff sS sF ω)) =
      unifBool.eval.bind (fun uI =>
        (PMF.uniformOfFintype (BHCoinSpace c κ)).bind fun ω =>
          g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) := by
  let L := bhLensU0 (c := c) (κ := κ) ⟨mId, hm⟩ ⟨0, Nat.succ_pos κ⟩
  let mask : BHCoinSpace c κ → Bool := fun ω =>
    (xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)
  have hxInv (ω z) : xorOther ⟨0, Nat.succ_pos κ⟩ ((L.set ω z) ⟨mId, hm⟩).u0 =
      xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 := by
    rw [show ((L.set ω z) ⟨mId, hm⟩).u0 =
      Function.update (ω ⟨mId, hm⟩).u0 ⟨0, Nat.succ_pos κ⟩ z by simp [L, bhLensU0_set_u0]]
    exact xorOther_update_self ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 z
  have hrInv (ω z) : bhEffR sS sF (L.set ω z) mId = bhEffR sS sF ω mId := by
    simp [bhEffR, hm, L, (bhLensU0_set_other ..).1]
  refine (congrArg (PMF.bind _) (funext fun ω => ?_)).trans
    (uniform_expose_xor_unifBool L mask (fun ω z => by simp only [mask, hxInv, hrInv])
      (fun uI ω => g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) fun uI ω z => by
        rw [bh_eff_setShares_eq_set_u0 hm hnone hd he (L.set ω z),
          bh_eff_setShares_eq_set_u0 hm hnone hd he ω, hrInv, hxInv, L.set_set])
  rw [(xorRange_congr fun k (hk : k < mulCheckReps κ) => by
      by_cases hk0 : k = 0
      · subst hk0
        simp [bhEffU0, hm, hk, hnone]
      · simp [bhEffU0, hm, hk, hk0]).trans
      (xorRange_eq_xor_xorOther (K := mulCheckReps κ) ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0),
    bh_eff_setShares_eq_set_u0 hm hnone hd he ω]
  exact congrArg₂ g (by
      simp only [mask, Bool.xor_assoc]
      rfl)
    (congrArg (bhEff sS sF) ((congrArg (L.set ω) (by
      dsimp only [mask]
      cases L.get ω <;> cases xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨mId, hm⟩).u0 <;>
        cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl)).trans (L.set_get ω)).symm)

private theorem BHInv.setShares {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none)
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (uI : Bool) : BHInv c κ C sS (bhSetShares sF mId uI (uI ^^ (a && b))) := by
  refine ⟨h.corrupt, h.hcom, h.ot, fun m => ?_,
    h.openSound.mono (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_setShares_eq_set_u0 hm hnone hd he ω⟩),
    h.openTag⟩
  by_cases hme : m = mId
  · subst hme
    have hs := h.sess m
    exact { hs with
      reqInB := fun i s' hq => hs.reqInB i s' (by simpa [bhSetShares, HComMulState.setMul] using hq)
      p0ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p0ReqSub s' hq
      p1ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p1ReqSub s' hq
      sharesImp := fun u v hv => by
        simp only [bhSetShares, HComMulState.setMul, Function.update_self,
          Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, rfl⟩
      beaverUImp := fun hu =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverUImp hu
        absurd (hsh.symm.trans hnone) (by simp)
      beaverVImp := fun hv =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverVImp hv
        absurd (hsh.symm.trans hnone) (by simp)
      out0 := by simp [bhSetShares, HComMulState.setMul, hs.out0.1]
      out1 := by simp [bhSetShares, HComMulState.setMul, hs.out1.1]
      ab0 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab0 hm' hn
      ab1 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab1 hm' hn }
  · exact (h.sess m).of_same_bits rfl rfl rfl
      (by simp [bhSetShares, HComMulState.setMul, hme]) (fun _ => rfl) (fun _ => OptExt.refl _)

private theorem bh_mkP_setShares {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF mId) (hsh : (sF.mulSlots mId).shares = none)
    (u v : Bool) (ef : MulEff) :
    mkP0 κ sS.hyb.p0 (bhSetShares sF mId u v) ef = mkP0 κ sS.hyb.p0 sF ef ∧
    mkP1 κ sS.hyb.p1 (bhSetShares sF mId u v) ef = mkP1 κ sS.hyb.p1 sF ef := by
  have hbu := Option.not_isSome_iff_eq_none.mp fun h =>
    let ⟨_, _, _, _, hsh', _⟩ := hs.beaverUImp h
    Option.some_ne_none _ (hsh'.symm.trans hsh)
  have hbv := Option.not_isSome_iff_eq_none.mp fun h =>
    let ⟨_, _, _, _, hsh', _⟩ := hs.beaverVImp h
    Option.some_ne_none _ (hsh'.symm.trans hsh)
  have hos0 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out0.2 h
  have hos1 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out1.2 h
  refine ⟨?_, ?_⟩ <;>
    · simp only [mkP0, mkP1, bhSetShares, HComMulState.setMul, MulP0State.mk.injEq,
        MulP1State.mk.injEq, true_and, and_true]
      refine ⟨funext fun m => ?_, funext fun m => ?_, funext fun m => ?_⟩ <;>
        (by_cases h : m = mId <;> simp [h, hbu, hbv, hos0, hos1])

/-- Simulator state after honest party `i` opens its `linCheckU`/`linCheckV` check and sets
`beaverU`/`beaverV`. -/
@[expose] def bhCommitOutS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2) (ids : List ℕ)
    (openVal : Bool) : HComMulSimState :=
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          beaverU := if i = 0 then Function.update sS.hyb.p0.beaverU mId (some false)
            else sS.hyb.p0.beaverU }
        p1 := { sS.hyb.p1 with
          beaverV := if i = 1 then Function.update sS.hyb.p1.beaverV mId (some false)
            else sS.hyb.p1.beaverV } }
    hcom := sS.hcom.setOpened i ids openVal }

/-- Post-step reconstructed real state after honest party `i` commits output `outVal` at `idOut`
and opens its linear check `ids`. -/
@[expose] def bhCommitOutReal (c κ mId : ℕ) (C : Finset (Fin 2)) (sS : HComMulSimState)
    (sF : HComMulState) (i : Fin 2) (idOut : ℕ) (outVal : Bool) (ids : List ℕ)
    (ef : MulEff) : HComMulRealState :=
  (HComMulHybridState.mk
    (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
        bits := Function.update (sF.hcomAnd.hcom.bank 0).bits idOut (some outVal)
        beaverU := Function.update (mkP0 κ sS.hyb.p0 sF ef).beaverU mId (some outVal) }
      else mkP0 κ sS.hyb.p0 sF ef)
    (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
    else { mkP1 κ sS.hyb.p1 sF ef with
      bits := Function.update (sF.hcomAnd.hcom.bank 1).bits idOut (some outVal)
      beaverV := Function.update (mkP1 κ sS.hyb.p1 sF ef).beaverV mId (some outVal) }),
   (((splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
       (ef.aux c κ)).stepInput i (.commit idOut outVal)).2.stepInput i (.openLin ids)).2,
   splitOT κ C sS.ot ef)

/-- Shared invariant step for `commitU` (`i = 0`) and `commitV` (`i = 1`). -/
private theorem bh_commitOut_inv {c κ mId : ℕ} {C : Finset (Fin 2)} (i : Fin 2) (hi : i ∉ C)
    {sS : HComMulSimState} {sF1 : HComMulState} (hInv1 : BHInv c κ C sS sF1)
    {sp : MulSpec} (hq : if i = 0 then sS.hyb.p0.req mId = some sp else sS.hyb.p1.req mId = some sp)
    {uI vI : Bool} (hsh : (sF1.mulSlots mId).shares = some (uI, vI))
    (ids : List ℕ) (openVal : Bool)
    (hTag : BHOpenTag c κ sS → BHOpenTag c κ (bhCommitOutS sS mId i ids openVal)) :
    let idOut := if i = 0 then sp.idU else sp.idV
    let outVal := if i = 0 then uI else vI
    idOut < c →
    (sF1.hcomAnd.hcom.bank i).bits idOut = none →
    (∀ ω : BHCoinSpace c κ,
      let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom
        (sF1.hcomAnd.setBit i idOut outVal) ((bhEff sS sF1 ω).aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = openVal) →
    (∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i idOut outVal) ω =
        bhEff sS sF1 ω) ∧
    BHInv c κ C (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i idOut outVal) := by
  intro idOut outVal hid hnone hspec
  have hbF : ∀ q, OptExt (sF1.hcomAnd.hcom.bank q).bits
      ((sF1.commitOutF mId i idOut outVal).hcomAnd.hcom.bank q).bits := fun q =>
    (commitOutF_hcom sF1 mId i idOut outVal).symm ▸ setBit_optExt outVal hnone q
  have hshF := commitOutF_shares sF1 mId i idOut outVal
  have heff : ∀ ω : BHCoinSpace c κ,
      bhEff (bhCommitOutS sS mId i ids openVal) (sF1.commitOutF mId i idOut outVal) ω =
        bhEff sS sF1 ω := fun ω => hInv1.eff_eq_of_bitsExt hbF hshF ω
  have hbitsS := setOpened_bits sS.hcom i ids openVal
  have hhcom' : SplitHComInv c (c + c * mulSlotStride κ) C (sS.hcom.setOpened i ids openVal)
      (sF1.commitOutF mId i idOut outVal).hcomAnd :=
    (commitOutF_hcom sF1 mId i idOut outVal).symm ▸
      (hInv1.hcom.setBitF_honest hi hid outVal).setOpenedS_honest hi ids openVal
  refine ⟨heff, (commitOutF_corrupt sF1 mId i idOut outVal).trans hInv1.corrupt, hhcom',
    hInv1.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_, ?_, hTag hInv1.openTag⟩
  · by_cases hme : m = mId
    · subst hme
      have hda := commitOutF_delivered_aborted sF1 m i idOut outVal m
      have hreq := commitOutF_req sF1 m i idOut outVal m
      exact (hInv1.sess m).of_core rfl rfl rfl rfl rfl rfl rfl
        (by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · exact fun _ => ⟨sp, uI, vI, hq, (hshF m).trans hsh,
              by simp [idOut, outVal, commitOutF_hcom, HComAndState.setBit],
              by simp [commitOutF_outCommitted]⟩
          · exact fun h => let ⟨sp', u', v', hq', hsh0, hu', hoc'⟩ := (hInv1.sess m).beaverUImp h
              ⟨sp', u', v', hq', (hshF m).trans hsh0, hbF 0 _ _ hu',
                by simpa [commitOutF_outCommitted] using hoc'⟩)
        rfl rfl rfl
        (by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · exact fun h => let ⟨sp', u', v', hq', hsh0, hv', hoc'⟩ := (hInv1.sess m).beaverVImp h
              ⟨sp', u', v', hq', (hshF m).trans hsh0, hbF 1 _ _ hv',
                by simpa [commitOutF_outCommitted] using hoc'⟩
          · exact fun _ => ⟨sp, uI, vI, hq, (hshF m).trans hsh,
              by simp [idOut, outVal, commitOutF_hcom, HComAndState.setBit],
              by simp [commitOutF_outCommitted]⟩)
        rfl rfl (hreq ▸ OptExt.refl _) (fun q s' h => (hInv1.sess m).reqInB q s' (hreq ▸ h))
        (hshF m) hbF (fun _ => by simp [bhCommitOutS, hbitsS 0])
        (fun _ => by simp [bhCommitOutS, hbitsS 1])
        (hInv1.sess m).sessOkImp (hInv1.sess m).check2OkImp
        (hda.1 ▸ hshF m ▸ (hInv1.sess m).out0) (hda.1 ▸ hshF m ▸ (hInv1.sess m).out1)
        (fun hm' hn => hda.2 ▸ (hInv1.sess m).ab0 hm' hn)
        (fun hm' hn => hda.2 ▸ (hInv1.sess m).ab1 hm' hn)
    · exact (hInv1.sess m).frame
        { bu := by by_cases h0' : i = 0 <;> simp [bhCommitOutS, h0', hme]
          bv := by by_cases h1' : i = 1 <;> simp [bhCommitOutS, h1', hme]
          slot := commitOutF_slot_ne (sF := sF1) i idOut outVal hme, bitsF := hbF
          slot0 := fun _ => by simp [bhCommitOutS, hbitsS 0]
          slot1 := fun _ => by simp [bhCommitOutS, hbitsS 1] }
  · exact (hInv1.openSound.mono (fun _ => rfl) hbF (fun _ => OptExt.refl _)
      (fun ω => ⟨ω, heff ω⟩)).setOpened i ids openVal fun ω => by
      simpa only [heff ω, commitOutF_hcom] using hspec ω

/-- Shared real-world step equality for `commitU` (`i = 0`) and `commitV` (`i = 1`). -/
private theorem bh_commitOut_real_eq {c κ mId : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComMulSimState} {sF : HComMulState}
    (i : Fin 2) {sp : MulSpec} (hid : (if i = 0 then sp.idU else sp.idV) < c)
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    {ids : List ℕ} {openVal : Bool} (hnu : ids.all (· < c) = false)
    {uI vI : Bool} (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (ef : MulEff)
    (hsp :
      let idOut := if i = 0 then sp.idU else sp.idV
      let outVal := if i = 0 then uI else vI
      let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom
        (sF.hcomAnd.setBit i idOut outVal) (ef.aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = openVal) :
    let idOut := if i = 0 then sp.idU else sp.idV
    let outVal := if i = 0 then uI else vI
    bhCommitOutReal c κ mId C sS sF i idOut outVal ids ef =
      mkRealState c κ C (bhCommitOutS sS mId i ids openVal)
        (sF.commitOutF mId i idOut outVal) ef := by
  intro idOut outVal
  dsimp only [bhCommitOutReal, idOut, outVal] at *
  have hi : i ∉ C := (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ q : Fin 2, q ∉ C) i
  rw [splitHCom_commit_user_honest (Nat.le_add_right _ _) _ hi hid hnone _,
    stepInput_openLin_eq_setOpened hsp.1 hsp.2, splitHCom_setOpened_aux _ _ _ hnu]
  simp only [mkRealState, bhCommitOutS, h0, h1, ↓reduceIte, commitOutF_hcom]
  refine Prod.ext ?_ rfl
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [mkP0, mkP1, commitOutF_req, commitOutF_shares, commitOutF_hcom,
        HComAndState.setBit, one_ne_zero, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      congr 2
      funext m'
      by_cases hme : m' = mId <;> simp [hme, hsh]

private theorem bh_commitOut_openTag {c κ mId : ℕ} (i : Fin 2) (sS : HComMulSimState)
    (sp : MulSpec) (d e : Bool) :
    let ids := if i = 0 then linCheckU c κ mId sp.idU e else linCheckV c κ mId sp.idV d
    let openVal := if i = 0 then d && e else false
    BHOpenTag c κ sS → BHOpenTag c κ (bhCommitOutS sS mId i ids openVal) := fun ht =>
  ht.of_setOpened i _ _ rfl
    (fun m idA _ _ hi0 heq =>
      (linD_ne_linCheckU c κ m idA mId sp.idU e (by simpa [hi0] using heq)).elim)
    (fun _ _ h => h)
    (fun m idB _ _ hi1 heq =>
      (linE_ne_linCheckV c κ m idB mId sp.idV d (by simpa [hi1] using heq)).elim)
    (fun _ _ h => h)
    (fun m _ _ _ _ hi0 heq => by
      subst hi0
      obtain ⟨rfl, _⟩ := slotMaskU_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ) (Nat.succ_pos _)
        (Nat.succ_pos κ) (Nat.succ_pos _)
        (Option.some.inj (by simpa [linCheckU_head] using congrArg List.head? heq))
      simp [bhCommitOutS])
    (fun m h => by by_cases hme : m = mId <;> dsimp only [bhCommitOutS] <;> split_ifs <;> simp_all)
    (fun m _ _ _ _ hi1 heq => by
      subst hi1
      obtain ⟨rfl, _⟩ := slotRecvV_inj (t₁ := 0) (t₂ := 0) (Nat.succ_pos κ) (Nat.succ_pos _)
        (Nat.succ_pos κ) (Nat.succ_pos _)
        (Option.some.inj (by simpa [linCheckV_head] using congrArg List.head? heq))
      simp [bhCommitOutS])
    (fun m h => by by_cases hme : m = mId <;> dsimp only [bhCommitOutS] <;> split_ifs <;> simp_all)

/-- Shared `computeMul` + `commitMulOut` step driver for party-`0` (`commitU`) and party-`1`
(`commitV`), handling both already-sampled (`some`) and freshly-exposed (`none`) ideal shares,
invariant and real-state transport, and `BHOpenTag` updates. -/
theorem bhStepOk_commitOut {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} {mId : ℕ} {sp : MulSpec} {a b d e : Bool}
    (i : Fin 2) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (hInv : BHInv (cap κ) κ C sS sF)
    (hq0 : sS.hyb.p0.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hbd : sS.hyb.p0.beaverD mId = some d) (hbe : sS.hyb.p1.beaverE mId = some e)
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim :
      let ids := if i = 0 then linCheckU (cap κ) κ mId sp.idU e
        else linCheckV (cap κ) κ mId sp.idV d
      let openVal := if i = 0 then d && e else false
      simEval cap κ C simOutTag net sF = simEval cap κ C simOutTag
        (do let _ ← qIdealBack (.computeMul mId false)
            let _ ← qIdealBack (.commitMulOut mId i)
            pure (.ack, bhCommitOutS sS mId i ids openVal)) sF)
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      let ef := bhEff sS sF ω
      let u := (xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
        (e && bhEffR sS sF ω mId)) ^^ (d && e)
      let idOut := if i = 0 then sp.idU else sp.idV
      let outVal := if i = 0 then u else u ^^ (a && b)
      let ids := if i = 0 then linCheckU (cap κ) κ mId sp.idU e
        else linCheckV (cap κ) κ mId sp.idV d
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF ef).1)
        (mkRealState (cap κ) κ C sS sF ef).2 =
        PMF.pure (.inr (.inl .ack),
          bhCommitOutReal (cap κ) κ mId C sS sF i idOut outVal ids ef))
    (hspec : ∀ (sF1 : HComMulState) (uI vI : Bool),
      BHInv (cap κ) κ C sS sF1 → sF1.hcomAnd = sF.hcomAnd →
      (sF1.mulSlots mId).shares = some (uI, vI) → vI = (uI ^^ (a && b)) →
      ∀ ω : BHCoinSpace (cap κ) κ,
        let ids := if i = 0 then linCheckU (cap κ) κ mId sp.idU e
          else linCheckV (cap κ) κ mId sp.idV d
        let openVal := if i = 0 then d && e else false
        let b := (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C sS.hcom
          (sF1.hcomAnd.setBit i (if i = 0 then sp.idU else sp.idV)
            (if i = 0 then uI else vI))
          ((bhEff sS sF1 ω).aux (cap κ) κ)).hcom.bank i
        b.allCommitted ids = true ∧ xorBits b.bits ids = openVal) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hi : i ∉ C := (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ q : Fin 2, q ∉ C) i
  have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
  have ⟨hm, hinB⟩ := (hInv.sess mId).reqInB 0 sp hqF0
  have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
  have hid : (if i = 0 then sp.idU else sp.idV) < cap κ := by
    split_ifs <;> simp [(mulSpec_bounds hinB).2.2.1, (mulSpec_bounds hinB).2.2.2]
  obtain ⟨_, _, _, hq0', hq1', _⟩ := (hInv.sess mId).beaverDImp d hbd
  have hq1 : sS.hyb.p1.req mId = some sp := Option.some.inj (hq0'.symm.trans hq0) ▸ hq1'
  let ids := if i = 0 then linCheckU (cap κ) κ mId sp.idU e else linCheckV (cap κ) κ mId sp.idV d
  let openVal := if i = 0 then d && e else false
  have hnu : ids.all (· < cap κ) = false := by
    fin_cases i <;> [exact linCheckU_not_user ..; exact linCheckV_not_user ..]
  let sS' := bhCommitOutS sS mId i ids openVal
  let g (u : Bool) (ef : MulEff) :
      PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) :=
    PMF.pure (.inr (.inl .ack), bhCommitOutReal (cap κ) κ mId C sS sF i
      (if i = 0 then sp.idU else sp.idV) (if i = 0 then u else u ^^ (a && b)) ids ef)
  have hqF : if i = 0 then sS.hyb.p0.req mId = some sp else sS.hyb.p1.req mId = some sp := by
    split_ifs <;> assumption
  have hstep (sF1 : HComMulState) (uI vI : Bool) (hInv1 : BHInv (cap κ) κ C sS sF1)
      (hhcom : sF1.hcomAnd = sF.hcomAnd) (hsh1 : (sF1.mulSlots mId).shares = some (uI, vI))
      (hvRel : vI = (uI ^^ (a && b)))
      (hmk : ∀ ef, mkP0 κ sS.hyb.p0 sF1 ef = mkP0 κ sS.hyb.p0 sF ef ∧
        mkP1 κ sS.hyb.p1 sF1 ef = mkP1 κ sS.hyb.p1 sF ef) :
      let sF' := sF1.commitOutF mId i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI)
      (∀ ω : BHCoinSpace (cap κ) κ, g uI (bhEff sS sF1 ω) =
        PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω))) ∧
      BHInv (cap κ) κ C sS' sF' := by
    have hsp := hspec sF1 uI vI hInv1 hhcom hsh1 hvRel
    have ⟨heff, hInv'⟩ := bh_commitOut_inv i hi hInv1 hqF hsh1 ids openVal
      (bh_commitOut_openTag i sS sp d e) hid (hhcom ▸ hnone) hsp
    refine ⟨fun ω => ?_, hInv'⟩
    dsimp only [g]
    rw [show bhCommitOutReal (cap κ) κ mId C sS sF i (if i = 0 then sp.idU else sp.idV)
          (if i = 0 then uI else uI ^^ (a && b)) ids (bhEff sS sF1 ω) =
        bhCommitOutReal (cap κ) κ mId C sS sF1 i (if i = 0 then sp.idU else sp.idV)
          (if i = 0 then uI else vI) ids (bhEff sS sF1 ω) by
      dsimp only [bhCommitOutReal]
      rw [← hvRel, ← hhcom, ← (hmk (bhEff sS sF1 ω)).1, ← (hmk (bhEff sS sF1 ω)).2],
      bh_commitOut_real_eq h0 h1 i hid (hhcom ▸ hnone) hnu hsh1 (bhEff sS sF1 ω) (hsp ω), heff ω]
  have hcommitSim (sF1 : HComMulState) (uI vI : Bool) (hcap1 : sF1.cap = cap κ)
      (hq1F : (sF1.mulSlots mId).req 0 = some sp)
      (hsh1 : (sF1.mulSlots mId).shares = some (uI, vI))
      (hn1 : (sF1.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none) :
      simEval cap κ C simOutTag
        (qIdealBack (.commitMulOut mId i) >>= fun _ => pure (.ack, sS')) sF1 =
        PMF.pure (.inr (.inl .ack), (sS', sF1.commitOutF mId i
          (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else vI))) := by
    rw [simEval_qIdealBack_bind, stepBackdoor_commitMulOut_eq (hcap1.symm ▸ hm) hq1F hsh1 hn1,
      ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
  cases hsh : (sF.mulSlots mId).shares with
  | some uv =>
    obtain ⟨_, _, _, _, _, hq02, _, ha2, hb2, _, _, hvRel⟩ :=
      (hInv.sess mId).sharesImp uv.1 uv.2 hsh
    cases Option.some.inj (hq02.symm.trans hq0)
    cases Option.some.inj (ha2.symm.trans ha)
    cases Option.some.inj (hb2.symm.trans hb)
    have ⟨hgEq, hInv'⟩ := hstep sF uv.1 uv.2 hInv rfl hsh hvRel fun _ => ⟨rfl, rfl⟩
    refine bh_outer_det (r := .ack) hq ?_ (fun ω => ?_) hInv'
    · rw [hsim, simEval_qIdealBack_bind, show sF.stepBackdoor (.computeMul mId false) =
          pure (.ack, sF) by simp [HComMulState.stepBackdoor, hmF, hsh],
        ProbComp.eval_pure, PMF.pure_bind]
      exact hcommitSim sF uv.1 uv.2 hInv.capF_eq hqF0 hsh hnone
    · rw [hreal ω, bh_xor_u0_of_shares hm hsh hbd hbe ω, show ((((uv.1 ^^ (d && e)) ^^
        (e && bhEffR sS sF ω mId)) ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)) = uv.1 by
          cases uv.1 <;> cases d <;> cases e <;> cases bhEffR sS sF ω mId <;> rfl]
      exact hgEq ω
  | none =>
    have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
    have hCemp : sF.corrupt = ∅ := hInv.corrupt.trans
      (Finset.eq_empty_iff_forall_notMem.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    have hU (uI : Bool) := hstep (bhSetShares sF mId uI (uI ^^ (a && b))) uI (uI ^^ (a && b))
      (hInv.setShares hm hsh hq0 hq1 ha hb hbd hbe uI) rfl
      (by simp [bhSetShares, HComMulState.setMul]) rfl
      (bh_mkP_setShares (hInv.sess mId) hsh uI (uI ^^ (a && b)))
    refine bhStepOk_bind unifBool.eval (fun _ => .inr (.inl .ack)) (fun _ => sS')
      (fun uI => (bhSetShares sF mId uI (uI ^^ (a && b))).commitOutF
        mId i (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else uI ^^ (a && b)))
      ?_ ?_ fun uI _ => (hU uI).2
    · rw [closeEval_sim_outer _ _ _ _ _ _ hq, hsim, simEval_qIdealBack_bind]
      simp only [HComMulState.stepBackdoor, hmF, hsh, Option.isNone_none, hqF0, hqF1, ha, hb,
        hCemp, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind unifBool.eval) (funext fun uI =>
        hcommitSim _ uI (uI ^^ (a && b)) hInv.capF_eq
          (by simpa [bhSetShares, HComMulState.setMul] using hqF0)
          (by simp [HComMulState.setMul]) hnone)
    · exact (congrArg (PMF.bind _) (funext fun ω =>
          (closeEval_real_outer ..).trans (hreal ω))).trans
        ((bh_computeMul_expose (κ := κ) (a := a) (b := b) hm hsh hbd hbe g).trans
          (congrArg (PMF.bind unifBool.eval) (funext fun uI =>
            congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun ω => (hU uI).1 ω))))

/-- Simulator state after honest party `i` records its delivered output share at `mId`. -/
@[expose] def bhDeliverS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2) (outVal : Bool) :
    HComMulSimState :=
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          outShare := if i = 0 then Function.update sS.hyb.p0.outShare mId (some outVal)
            else sS.hyb.p0.outShare }
        p1 := { sS.hyb.p1 with
          outShare := if i = 1 then Function.update sS.hyb.p1.outShare mId (some outVal)
            else sS.hyb.p1.outShare } } }

/-- `mkP0` and `mkP1` agree before and after `HComMulState.deliverF`, updating only the
delivered party's `outShare` at `mId`. -/
theorem bh_mkP_deliverF {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {uI vI : Bool} (i : Fin 2) (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (outVal : Bool) (ef : MulEff) :
    (HComMulHybridState.mk
      (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
        outShare := Function.update (mkP0 κ sS.hyb.p0 sF ef).outShare mId (some uI) }
        else mkP0 κ sS.hyb.p0 sF ef)
      (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
        else { mkP1 κ sS.hyb.p1 sF ef with
          outShare := Function.update (mkP1 κ sS.hyb.p1 sF ef).outShare mId (some vI) })) =
    HComMulHybridState.mk
      (mkP0 κ (bhDeliverS sS mId i outVal).hyb.p0 (sF.deliverF mId i) ef)
      (mkP1 κ (bhDeliverS sS mId i outVal).hyb.p1 (sF.deliverF mId i) ef) := by
  have ⟨_, hhcom, hreq, hshF, _, _⟩ := deliverF_fields sF mId i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [bhDeliverS, mkP0, mkP1, hhcom, hreq, hshF, one_ne_zero, ↓reduceIte]
      congr 2
      funext m
      by_cases h : m = mId <;> simp [h, hsh]

/-- Shared `finish0` / `finish1` step driver preserving `bhEff`, `BHInv`, and `KernelStepEq`. -/
theorem bhStepOk_finish {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (i : Fin 2) (mId : ℕ) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) {uI vI : Bool}
    (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (outVal : Bool)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      PMF.pure (.inr (.inl .ack), (bhDeliverS sS mId i outVal, sF.deliverF mId i)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (bhDeliverS sS mId i outVal) (sF.deliverF mId i)
            (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have ⟨hcor, hhcom, hreq, hshF, hoc, hab⟩ := deliverF_fields sF mId i
  have heff : ∀ ω : BHCoinSpace (cap κ) κ,
      bhEff (bhDeliverS sS mId i outVal) (sF.deliverF mId i) ω = bhEff sS sF ω :=
    bhEff_eq_of_same_fields rfl rfl rfl rfl rfl rfl (by rw [hhcom]) (by rw [hhcom]) hshF
  refine bh_outer_det hq hsim (fun ω => by rw [hreal ω, heff ω])
    ⟨hcor.trans hInv.corrupt, hhcom ▸ hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
      hInv.openSound.mono (fun _ => rfl) (fun _ => hhcom ▸ OptExt.refl _)
        (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
      hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  refine (hInv.sess m).of_core rfl rfl rfl rfl rfl rfl rfl
    (fun h => let ⟨sp, u, v, hq0, hsh', hu, hoc'⟩ := (hInv.sess m).beaverUImp h
      ⟨sp, u, v, hq0, hshF m ▸ hsh', hhcom ▸ hu, hoc m ▸ hoc'⟩)
    rfl rfl rfl
    (fun h => let ⟨sp, u, v, hq1, hsh', hv, hoc'⟩ := (hInv.sess m).beaverVImp h
      ⟨sp, u, v, hq1, hshF m ▸ hsh', hhcom ▸ hv, hoc m ▸ hoc'⟩)
    rfl rfl (hreq m ▸ OptExt.refl _) (fun q sp h => (hInv.sess m).reqInB q sp (hreq m ▸ h))
    (hshF m) (fun _ => hhcom ▸ OptExt.refl _)
    (fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (hInv.sess m).sessOkImp (hInv.sess m).check2OkImp ?_ ?_ (fun hm' hn => ?_) (fun hm' hn => ?_)
  · have ⟨ho1, ho2⟩ := (hInv.sess m).out0
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases eq_or_ne m mId with rfl | hme <;>
      simp_all [bhDeliverS, deliverF_delivered]
  · have ⟨ho1, ho2⟩ := (hInv.sess m).out1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases eq_or_ne m mId with rfl | hme <;>
      simp_all [bhDeliverS, deliverF_delivered]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases eq_or_ne m mId with rfl | hme <;>
      simpa [bhDeliverS, hab m] using (hInv.sess m).ab0 hm' (by simp_all [bhDeliverS])
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases eq_or_ne m mId with rfl | hme <;>
      simpa [bhDeliverS, hab m] using (hInv.sess m).ab1 hm' (by simp_all [bhDeliverS])

/-! ### Shared `linY1`/`linA1`/`linY2`/`linA2` commitment and XOR specifications -/

private theorem bh_linYA_bits {c κ m j s : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (hlt : s < 2 * mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true) (ef : MulEff) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    b.bits (slotR c κ m) = some (ef.r m) ∧ b.bits (slotMaskR c κ m j s) = some (ef.mR m j s) ∧
      b.bits (slotMaskU c κ m j 0) = some (ef.mU m j 0) ∧
      b.bits (slotMaskU c κ m j (s + 1)) = some (ef.mU m j (s + 1)) := by
  obtain ⟨hj, hrb⟩ := hs.otDataImp j hod
  obtain ⟨sp, hq⟩ := Option.isSome_iff_exists.mp (hs.rBitReq hrb)
  have hm : m < c := (hs.reqInB 0 sp (hs.p0ReqSub sp hq)).1
  exact ⟨(splitHCom_bits_aux_some h0 (c_le_slotR c κ m) ((hs.rBitSlot hm).trans hrb)).trans
      (congrArg some (decodeAuxBit0_slotR ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskR c κ m j s)
      ((hs.otDataSlotR hm j hj s hlt).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskR c κ m hj hlt ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ m j 0)
      ((hs.otDataSlotU hm j hj 0 (Nat.succ_pos _)).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskU c κ m hj (Nat.succ_pos _) ..)),
    (splitHCom_bits_aux_some h0 (c_le_slotMaskU c κ m j (s + 1))
      ((hs.otDataSlotU hm j hj (s + 1) (Nat.succ_lt_succ hlt)).trans hod)).trans
      (congrArg some (decodeAuxBit0_slotMaskU c κ m hj (Nat.succ_lt_succ hlt) ..))⟩

/-- Commitment and XOR specification for `linY1` / `linA1` in reconstructed bank `0`. -/
theorem bh_linYA1_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (ht : t < mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true)
    (ef : MulEff) (eb : Bool) :
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    (b.allCommitted (linY1 c κ m j t eb) = true ∧
      xorBits b.bits (linY1 c κ m j t eb) = (ef.mR m j t ^^ (eb && ef.r m))) ∧
    (b.allCommitted (linA1 c κ m j t eb) = true ∧
      xorBits b.bits (linA1 c κ m j t eb) = (ef.mU m j (t + 1) ^^ (eb && ef.mU m j 0))) := by
  obtain ⟨hR, hMR, hU0, hUt⟩ := bh_linYA_bits (s := t) h0 hs (by omega) hod ef
  exact ⟨⟨by cases eb <;> simp [allCommitted_eq_true_iff, linY1, hMR, hR],
      by simp [xorBits_linY1, hMR, hR]⟩,
    ⟨by cases eb <;> simp [allCommitted_eq_true_iff, linA1, hUt, hU0],
      by simp [xorBits_linA1, hUt, hU0]⟩⟩

/-- Commitment and XOR specification for `linY2` / `linA2` in reconstructed bank `0`. -/
theorem bh_linYA2_spec {c κ m j t : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (hs : BHSessInv c κ sS sF m)
    (ht : t < mulCheckReps κ) (hod : (sS.hyb.p0.otData m j).isSome = true)
    (ef : MulEff) (eb : Bool) :
    let K := mulCheckReps κ
    let b := (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (ef.aux c κ)).hcom.bank 0
    (b.allCommitted (linY2 c κ m j t eb) = true ∧
      xorBits b.bits (linY2 c κ m j t eb) = (ef.mR m j (K + t) ^^ (eb && ef.r m))) ∧
    (b.allCommitted (linA2 c κ m j t eb) = true ∧
      xorBits b.bits (linA2 c κ m j t eb) = (ef.mU m j (K + t + 1) ^^ (eb && ef.mU m j 0))) := by
  obtain ⟨hR, hMR, hU0, hUt⟩ := bh_linYA_bits (s := mulCheckReps κ + t) h0 hs (by omega) hod ef
  exact ⟨⟨by cases eb <;> simp [allCommitted_eq_true_iff, linY2, hMR, hR],
      by simp [xorBits_linY2, hMR, hR]⟩,
    ⟨by cases eb <;> simp [allCommitted_eq_true_iff, linA2, hUt, hU0],
      by simp [xorBits_linA2, hUt, hU0]⟩⟩

end Cslib.Crypto.Protocols.UC
