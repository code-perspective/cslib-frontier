/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Tactic.SuppCases

/-!
# Both-Honest Kernel, Invariant, and Non-Outer Steps for `hComMulProtocol`

Instantiates the universal `mkRealState` / `mkKernel` machinery of `HComMulKernel` for the
both-honest case (`0 ∉ C ∧ 1 ∉ C`) in the library's call-bounded, static-corruption, pull-only UC
execution model; shared commit-output, finish, and linear-check drivers live in
`HComMulBothHonestDrivers`.

## Main definitions

* `MulSessCoins`, `BHCoinSpace`: fixed finite coin space for the both-honest kernel.
* `bhEff`, `bhKernel`: effective secret-bit bundle and Markov kernel.
* `BHOTInv`, `BHSessInv`, `BHOpenSound`, `BHOpenTag`, `BHInv`: modular invariant suite combining
  `SplitHComInv`, simulated OT invariants, per-session bounds, universal non-user opening soundness,
  and Beaver opening provenance tags.
* `BHSessSame`, `BHStepOk`, `bhAbortS`: per-session frame predicate, single-step kernel
  intertwining/invariant obligation, and abort simulator-state update.

## Main results

* Frame/monotonicity lemmas (`BHOTInv.send_honest`, `BHOTInv.choose_honest`, `BHSessInv.frame`),
  active-coin congruence `bh_mkReal_congr_coins`, and shared outer-step `BHStepOk` combinators
  (`bhStepOk_bind`, `bhStepOk_unifBool`, `bh_outer_resample_bool`, `bh_outer_pure_noop`,
  `bh_outer_det`, `bh_outer_abort`).
* Non-outer step proofs (`bh_step_inl`, `bh_step_inr_inl`, `bh_step_sub0`, `bh_step_sub1`) and
  `BHInv.init`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Fixed coin space -/

/-- Per-session random coins for the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation kernel. -/
structure MulSessCoins (κ : ℕ) : Type where
  /-- Party `0`'s random mask bit `R`. -/
  rBit : Bool
  /-- Party `1`'s OT choice bits `c^{(j)}`. -/
  choice : Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s base OT mask bits `u_0^{(j)}`. -/
  u0 : Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 1 `r`-mask bits. -/
  r1 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 2 `r`-mask bits. -/
  r2 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 1 `u`-mask bits. -/
  u1 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 2 `u`-mask bits. -/
  u2 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  deriving DecidableEq

/-- `Fintype` instance for `MulSessCoins κ`. -/
instance instFintypeMulSessCoins (κ : ℕ) : Fintype (MulSessCoins κ) :=
  Fintype.ofEquiv (Bool × (Fin (mulCheckReps κ) → Bool) × (Fin (mulCheckReps κ) → Bool) ×
      (Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool) ×
      (Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool) ×
      (Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool) ×
      (Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool))
    { toFun := fun (r, ch, u0, r1, r2, u1, u2) => ⟨r, ch, u0, r1, r2, u1, u2⟩
      invFun := fun s => (s.rBit, s.choice, s.u0, s.r1, s.r2, s.u1, s.u2)
      left_inv := fun (_, _, _, _, _, _, _) => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `MulSessCoins κ`. -/
instance instNonemptyMulSessCoins (κ : ℕ) : Nonempty (MulSessCoins κ) :=
  ⟨⟨false, fun _ => false, fun _ => false, fun _ _ => false, fun _ _ => false,
    fun _ _ => false, fun _ _ => false⟩⟩

/-- Global fixed coin space across all `c` multiplication sessions. -/
abbrev BHCoinSpace (c κ : ℕ) : Type := Fin c → MulSessCoins κ

/-! ### Effective coins `bhEff` and Markov kernel `bhKernel` -/

/-- Effective `R` bit for session `m`: `a ⊕ d` once `openD` reveals `d`, else `ω.rBit`. -/
@[expose] def bhEffR {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m : ℕ) : Bool :=
  if hm : m < c then match sS.hyb.p0.beaverD m, sS.hyb.p0.req m with
    | some d, some sp => ((sF.hcomAnd.hcom.bank 0).bits sp.idA).getD false ^^ d
    | _, _ => (ω ⟨m, hm⟩).rBit
  else false

/-- Effective choice bit `c^{(j)}`: at `j = 0`, adjusted to satisfy `b ⊕ C = e` after `openE`. -/
@[expose] def bhEffC {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j : ℕ) : Bool :=
  if hm : m < c then if hj : j < mulCheckReps κ then
    if j = 0 then match sS.hyb.p1.beaverE m, sS.hyb.p1.req m with
      | some e, some sp => (e ^^ ((sF.hcomAnd.hcom.bank 1).bits sp.idB).getD false) ^^
          xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨m, hm⟩).choice
      | _, _ => (ω ⟨m, hm⟩).choice ⟨j, hj⟩
    else (ω ⟨m, hm⟩).choice ⟨j, hj⟩
  else false else false

/-- Effective base mask `u_0^{(j)}`: at `j = 0`, adjusted to match ideal share `uI` once
`computeMul` has populated `shares = some (uI, _)`. -/
@[expose] def bhEffU0 {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j : ℕ) : Bool :=
  if hm : m < c then if hj : j < mulCheckReps κ then
    if j = 0 then match (sF.mulSlots m).shares with
      | some (uI, _) => (((uI ^^ ((sS.hyb.p0.beaverD m).getD false &&
          (sS.hyb.p1.beaverE m).getD false)) ^^
          ((sS.hyb.p1.beaverE m).getD false && bhEffR sS sF ω m)) ^^
          xorOther ⟨0, Nat.succ_pos κ⟩ (ω ⟨m, hm⟩).u0)
      | none => (ω ⟨m, hm⟩).u0 ⟨j, hj⟩
    else (ω ⟨m, hm⟩).u0 ⟨j, hj⟩
  else false else false

/-- Effective `r_t^{(j)}` mask for `t < 2K`, derived from `chal1Data` / `chal2Data` when set. -/
@[expose] def bhEffMaskR {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then if hj : j < K then
    if ht1 : t < K then match sS.chal1Data m j with
      | some (es, ys, _) => ys.getD t false ^^ (es.getD t false && bhEffR sS sF ω m)
      | none => (ω ⟨m, hm⟩).r1 ⟨j, hj⟩ ⟨t, ht1⟩
    else if ht2 : t - K < K then match sS.chal2Data m j with
      | some (es, ys, _) => ys.getD (t - K) false ^^ (es.getD (t - K) false && bhEffR sS sF ω m)
      | none => (ω ⟨m, hm⟩).r2 ⟨j, hj⟩ ⟨t - K, ht2⟩
    else false
  else false else false

/-- Effective `u_t^{(j)}` mask for `t < 2K + 1`, derived from `chal1Data` / `chal2Data` when set. -/
@[expose] def bhEffMaskU {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then if hj : j < K then
    if t = 0 then bhEffU0 sS sF ω m j
    else if ht1 : t - 1 < K then match sS.chal1Data m j with
      | some (es, _, as) => as.getD (t - 1) false ^^ (es.getD (t - 1) false && bhEffU0 sS sF ω m j)
      | none => (ω ⟨m, hm⟩).u1 ⟨j, hj⟩ ⟨t - 1, ht1⟩
    else if ht2 : t - K - 1 < K then match sS.chal2Data m j with
      | some (es, _, as) =>
        as.getD (t - K - 1) false ^^ (es.getD (t - K - 1) false && bhEffU0 sS sF ω m j)
      | none => (ω ⟨m, hm⟩).u2 ⟨j, hj⟩ ⟨t - K - 1, ht2⟩
    else false
  else false else false

/-- Effective OT output `v_t^{(j)} = u_t^{(j)} ⊕ (c^{(j)} ∧ R_t^{(j)})`. -/
@[expose] def bhEffRecvV {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  if t = 0 then bhEffU0 sS sF ω m j ^^ (bhEffC sS sF ω m j && bhEffR sS sF ω m)
  else bhEffMaskU sS sF ω m j t ^^ (bhEffC sS sF ω m j && bhEffMaskR sS sF ω m j (t - 1))

/-- Bundled effective secret bits for the both-honest kernel. -/
@[expose] def bhEff {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) : MulEff where
  r := bhEffR sS sF ω
  mR := bhEffMaskR sS sF ω
  mU := bhEffMaskU sS sF ω
  c := bhEffC sS sF ω
  rV := bhEffRecvV sS sF ω

/-- Both-honest simulation kernel `mkKernel c κ C bhEff`. -/
@[expose] noncomputable def bhKernel (c κ : ℕ) (C : Finset (Fin 2)) :
    HComMulSimState × HComMulState → PMF HComMulRealState :=
  mkKernel c κ C (bhEff (c := c) (κ := κ))

/-- Helper: `bhEff` equality follows from equality of `r`, `c`, `u0`, `chal1Data`, `chal2Data`,
and the raw `r1, r2, u1, u2` coins. -/
theorem bhEff_eq_of_base {c κ : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    {ω ω' : BHCoinSpace c κ}
    (hr : bhEffR sS sF ω = bhEffR sS' sF' ω')
    (hc : bhEffC sS sF ω = bhEffC sS' sF' ω')
    (hu0 : bhEffU0 sS sF ω = bhEffU0 sS' sF' ω')
    (hcd1 : sS.chal1Data = sS'.chal1Data) (hcd2 : sS.chal2Data = sS'.chal2Data)
    (hr1 : ∀ m, (ω m).r1 = (ω' m).r1) (hr2 : ∀ m, (ω m).r2 = (ω' m).r2)
    (hu1 : ∀ m, (ω m).u1 = (ω' m).u1) (hu2 : ∀ m, (ω m).u2 = (ω' m).u2) :
    bhEff sS sF ω = bhEff sS' sF' ω' := by
  have hmR : bhEffMaskR sS sF ω = bhEffMaskR sS' sF' ω' :=
    funext fun _ => funext fun _ => funext fun _ => by
      dsimp only [bhEffMaskR]
      split_ifs <;> simp_all
  have hmU : bhEffMaskU sS sF ω = bhEffMaskU sS' sF' ω' :=
    funext fun _ => funext fun _ => funext fun _ => by
      dsimp only [bhEffMaskU]
      split_ifs <;> simp_all
  exact MulEff.ext hr hmR hmU hc
    (funext fun _ => funext fun _ => funext fun _ => by
      dsimp only [bhEff, bhEffRecvV]
      rw [hu0, hc, hr, hmU, hmR])

/-- Helper: `bhEff` is preserved when all observed session/bank/slot fields agree. -/
theorem bhEff_eq_of_same_fields {c κ : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hreq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hreq1 : sS'.hyb.p1.req = sS.hyb.p1.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD) (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hcd1 : sS'.chal1Data = sS.chal1Data) (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hb0 : (sF'.hcomAnd.hcom.bank 0).bits = (sF.hcomAnd.hcom.bank 0).bits)
    (hb1 : (sF'.hcomAnd.hcom.bank 1).bits = (sF.hcomAnd.hcom.bank 1).bits)
    (hsh : ∀ m, (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (ω : BHCoinSpace c κ) :
    bhEff sS' sF' ω = bhEff sS sF ω := by
  have hr : bhEffR sS' sF' ω = bhEffR sS sF ω :=
    funext fun _ => by simp only [bhEffR, hreq0, hbd, hb0]
  exact bhEff_eq_of_base hr
    (funext fun _ => funext fun _ => by simp only [bhEffC, hreq1, hbe, hb1])
    (funext fun _ => funext fun _ => by simp only [bhEffU0, hsh, hbd, hbe, hr])
    hcd1 hcd2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem bhEff_mU_zero {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) {m j : ℕ} :
    bhEffMaskU sS sF ω m j 0 = bhEffU0 sS sF ω m j := by
  simp only [bhEffMaskU, bhEffU0, ↓reduceIte]
  split_ifs <;> rfl

/-- `bhEffU0` agrees across coin vectors that preserve `u0` whenever `bhEffR` agrees and
any modified `beaverD` / `beaverE` sits on a session with `shares = none`. -/
theorem bhEffU0_eq_of_eq_r {c κ mId : ℕ} {sS sS' : HComMulSimState} {sF : HComMulState}
    {ω ω' : BHCoinSpace c κ} (hsh : (sF.mulSlots mId).shares = none)
    (hr : bhEffR sS' sF ω = bhEffR sS sF ω')
    (hbd : ∀ m ≠ mId, sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m)
    (hbe : ∀ m ≠ mId, sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hu0 : ∀ m' : Fin c, (ω' m').u0 = (ω m').u0) :
    bhEffU0 sS' sF ω = bhEffU0 sS sF ω' :=
  funext fun m' => funext fun j' => by
    by_cases hme : m' = mId <;>
      simp [bhEffU0, congrFun hr m', hme, hsh, hbd, hbe, hu0]

/-! ### Modular both-honest invariant `BHInv` -/

/-- Invariant on the simulated multi-session OT state `sS.ot` when both parties are honest. -/
structure BHOTInv (c κ : ℕ) (sS : HComMulSimState) : Prop where
  /-- Every OT session carries message length `mulOTLen κ`. -/
  len : ∀ sid, (sS.ot sid).msgLen = mulOTLen κ
  /-- Stored dummy sender messages have length `mulOTLen κ`. -/
  msgLen : ∀ sid msgs, (sS.ot sid).ot.senderMsgs = some msgs →
    msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ
  /-- Sender messages exist only for active honest party-`0` sessions with matching `req`. -/
  send : ∀ sp m j, (sS.ot ⟨sp, m, j⟩).ot.senderMsgs.isSome = true →
    m < c ∧ j < mulCheckReps κ ∧ sS.hyb.p0.req m = some sp ∧
      (sS.hyb.p0.otData m j).isSome = true
  /-- Receiver choices exist only for active honest party-`1` sessions with matching `req`. -/
  recv : ∀ sp m j, (sS.ot ⟨sp, m, j⟩).ot.receiverChoice.isSome = true →
    m < c ∧ j < mulCheckReps κ ∧ sS.hyb.p1.req m = some sp ∧
      (sS.hyb.p1.choice m j).isSome = true
  /-- A delivered OT session has both sender messages and receiver choice recorded. -/
  deliv : ∀ sid, (sS.ot sid).ot.delivered = true →
    (sS.ot sid).ot.senderMsgs.isSome = true ∧ (sS.ot sid).ot.receiverChoice.isSome = true

/-- Per-session state/slot invariant for session `m` in the both-honest execution. -/
structure BHSessInv (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (m : ℕ) : Prop where
  /-- Ideal multiplication requests are in bounds. -/
  reqInB : ∀ i sp, (sF.mulSlots m).req i = some sp → m < c ∧ sp.inBounds c = true
  /-- Simulated party-`0` request agrees with the ideal slot. -/
  p0ReqSub : ∀ sp, sS.hyb.p0.req m = some sp → (sF.mulSlots m).req 0 = some sp
  /-- Simulated party-`1` request agrees with the ideal slot. -/
  p1ReqSub : ∀ sp, sS.hyb.p1.req m = some sp → (sF.mulSlots m).req 1 = some sp
  /-- `rBit` implies `p0.req` is recorded. -/
  rBitReq : (sS.hyb.p0.rBit m).isSome = true → (sS.hyb.p0.req m).isSome = true
  /-- Auxiliary slot `slotR` tracks `p0.rBit`. -/
  rBitSlot : m < c →
    ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = (sS.hyb.p0.rBit m).isSome
  /-- `otData` implies `j < K` and `rBit` is set. -/
  otDataImp : ∀ j, (sS.hyb.p0.otData m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p0.rBit m).isSome = true
  /-- Auxiliary slots `slotMaskR` track `p0.otData`. -/
  otDataSlotR : m < c → ∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
    ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = (sS.hyb.p0.otData m j).isSome
  /-- Auxiliary slots `slotMaskU` track `p0.otData`. -/
  otDataSlotU : m < c → ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
    ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = (sS.hyb.p0.otData m j).isSome
  /-- `choice` implies `j < K` and `p1.req` is set. -/
  choiceImp : ∀ j, (sS.hyb.p1.choice m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p1.req m).isSome = true
  /-- `recvV` implies matching `req` on both parties plus `choice` and `otData`. -/
  recvVImp : ∀ j, (sS.hyb.p1.recvV m j).isSome = true →
    (sS.hyb.p1.choice m j).isSome = true ∧ (sS.hyb.p0.otData m j).isSome = true ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp
  /-- Auxiliary slot `slotChoiceC` tracks `p1.recvV`. -/
  recvVSlotC : m < c → ∀ j < mulCheckReps κ,
    ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = (sS.hyb.p1.recvV m j).isSome
  /-- Auxiliary slots `slotRecvV` track `p1.recvV`. -/
  recvVSlotV : m < c → ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
    ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = (sS.hyb.p1.recvV m j).isSome
  /-- `chal1Data` presence equals `p0.chal1Done`. -/
  chal1Iff : ∀ j, (sS.chal1Data m j).isSome = sS.hyb.p0.chal1Done m j
  /-- `chal1Data` implies `otData` is set and all three lists have length `K`. -/
  chal1Imp : ∀ j es ys as, sS.chal1Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
      es.length = mulCheckReps κ ∧ ys.length = mulCheckReps κ ∧ as.length = mulCheckReps κ
  /-- `p0.chal2` equals the first component of `chal2Data`. -/
  chal2Eq : ∀ j, sS.hyb.p0.chal2 m j = (sS.chal2Data m j).map Prod.fst
  /-- `chal2Data` implies `otData` and `recvV` are set and all three lists have length `K`. -/
  chal2Imp : ∀ j es ys as, sS.chal2Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧ (sS.hyb.p1.recvV m j).isSome = true ∧
      es.length = mulCheckReps κ ∧ ys.length = mulCheckReps κ ∧ as.length = mulCheckReps κ
  /-- `sessOk = some true` implies `recvV` is set. -/
  sessOkImp : ∀ j, sS.hyb.p0.sessOk m j = some true → (sS.hyb.p1.recvV m j).isSome = true
  /-- `check2Ok = some true` implies `recvV` is set. -/
  check2OkImp : ∀ j, sS.hyb.p1.check2Ok m j = some true → (sS.hyb.p1.recvV m j).isSome = true
  /-- `beaverD = some d` implies all `K` sessions received OT and `sp.idA` is committed. -/
  beaverDImp : ∀ d, sS.hyb.p0.beaverD m = some d →
    (sS.hyb.p0.rBit m).isSome = true ∧
      (∀ j < mulCheckReps κ, (sS.hyb.p1.recvV m j).isSome = true) ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
        ((sF.hcomAnd.hcom.bank 0).bits sp.idA).isSome = true
  /-- `beaverE = some e` implies all `K` sessions received OT and `sp.idB` is committed. -/
  beaverEImp : ∀ e, sS.hyb.p1.beaverE m = some e →
    (∀ j < mulCheckReps κ, (sS.hyb.p1.recvV m j).isSome = true) ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
        ((sF.hcomAnd.hcom.bank 1).bits sp.idB).isSome = true
  /-- Ideal `shares = some (u, v)` implies both `beaverD` and `beaverE` are set and `v = u ⊕ ab`. -/
  sharesImp : ∀ u v, (sF.mulSlots m).shares = some (u, v) →
    ∃ sp a b d e, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
      (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
      (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b ∧
      sS.hyb.p0.beaverD m = some d ∧ sS.hyb.p1.beaverE m = some e ∧
      v = (u ^^ (a && b))
  /-- `beaverU` implies `shares = some (u, v)`, `sp.idU` holds `u`, and `outCommitted 0 = true`. -/
  beaverUImp : (sS.hyb.p0.beaverU m).isSome = true →
    ∃ sp u v, sS.hyb.p0.req m = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧ (sF.mulSlots m).outCommitted 0 = true
  /-- `beaverV` implies `shares = some (u, v)`, `sp.idV` holds `v`, and `outCommitted 1 = true`. -/
  beaverVImp : (sS.hyb.p1.beaverV m).isSome = true →
    ∃ sp u v, sS.hyb.p1.req m = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      (sF.hcomAnd.hcom.bank 1).bits sp.idV = some v ∧ (sF.mulSlots m).outCommitted 1 = true
  /-- Party `0` output-share presence tracks ideal `delivered 0`. -/
  out0 : (sS.hyb.p0.outShare m).isSome = (sF.mulSlots m).delivered 0 ∧
    ((sS.hyb.p0.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true)
  /-- Party `1` output-share presence tracks ideal `delivered 1`. -/
  out1 : (sS.hyb.p1.outShare m).isSome = (sF.mulSlots m).delivered 1 ∧
    ((sS.hyb.p1.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true)
  /-- Party `0` abort flag matches ideal `aborted 0` before delivery. -/
  ab0 : m < c → (sS.hyb.p0.outShare m).isNone = true →
    sS.hyb.p0.aborted m = (sF.mulSlots m).aborted 0
  /-- Party `1` abort flag matches ideal `aborted 1` before delivery. -/
  ab1 : m < c → (sS.hyb.p1.outShare m).isNone = true →
    sS.hyb.p1.aborted m = (sF.mulSlots m).aborted 1

/-- Universal soundness of all non-user linear openings recorded in `hS` with respect to the
reconstructed `splitHCom` bank under every coin vector `ω`. -/
@[expose] def BHOpenSound (c κ : ℕ) (C : Finset (Fin 2)) (hS hF : HComAndState)
    (eff : BHCoinSpace c κ → MulEff) : Prop :=
  ∀ (i : Fin 2) (ids : List ℕ) (v : Bool),
    (ids.all fun x => decide (x < c)) = false →
    (hS.hcom.bank i).opened ids = some v →
    ∀ ω,
      let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = v

/-- Provenance tags for the four Beaver-phase openings (`linD`, `linE`, `linCheckU`,
`linCheckV`). -/
structure BHOpenTag (c κ : ℕ) (sS : HComMulSimState) : Prop where
  /-- An opened `linD` records `p0.beaverD`. -/
  openD : ∀ m idA d, m < c → idA < c →
    (sS.hcom.hcom.bank 0).opened (linD c κ m idA) = some d → sS.hyb.p0.beaverD m = some d
  /-- An opened `linE` records `p1.beaverE`. -/
  openE : ∀ m idB e, m < c → idB < c →
    (sS.hcom.hcom.bank 1).opened (linE c κ m idB) = some e → sS.hyb.p1.beaverE m = some e
  /-- An opened `linCheckU` witnesses `p0.beaverU.isSome`. -/
  openCheckU : ∀ m idU e w, m < c → idU < c →
    (sS.hcom.hcom.bank 0).opened (linCheckU c κ m idU e) = some w →
    (sS.hyb.p0.beaverU m).isSome = true
  /-- An opened `linCheckV` witnesses `p1.beaverV.isSome`. -/
  openCheckV : ∀ m idV d w, m < c → idV < c →
    (sS.hcom.hcom.bank 1).opened (linCheckV c κ m idV d) = some w →
    (sS.hyb.p1.beaverV m).isSome = true

/-- Global invariant for the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation kernel. -/
structure BHInv (c κ : ℕ) (C : Finset (Fin 2)) (sS : HComMulSimState)
    (sF : HComMulState) : Prop where
  /-- Ideal corruption set equals `C`. -/
  corrupt : sF.corrupt = C
  /-- Split commitment-and-AND invariant between `sS.hcom` and `sF.hcomAnd`. -/
  hcom : SplitHComInv c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
  /-- Simulated OT invariant. -/
  ot : BHOTInv c κ sS
  /-- Per-session invariant for every `m : ℕ`. -/
  sess : ∀ m, BHSessInv c κ sS sF m
  /-- Every non-user opening in `sS.hcom` matches the reconstructed XOR for all coins `ω`. -/
  openSound : BHOpenSound c κ C sS.hcom sF.hcomAnd (bhEff sS sF)
  /-- Beaver-phase opening provenance tags. -/
  openTag : BHOpenTag c κ sS

theorem BHInv.init (c κ : ℕ) (C : Finset (Fin 2)) :
    BHInv c κ C (HComMulSimState.init c κ) (HComMulState.init c C) :=
  ⟨rfl, SplitHComInv.init (Nat.le_add_right _ _) C,
    by refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩ <;> intro <;> simp [HComMulSimState.init] at *,
    fun _ => by
      refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        ?_, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, ?_, fun _ => rfl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩ <;>
        intro <;> simp [HComMulSimState.init, HComMulState.init] at *,
    fun i _ _ _ h => by
      fin_cases i <;> simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h,
    by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro <;>
        simp [HComMulSimState.init, HComAndState.init, HCom2State.init]⟩

private theorem BHInv.toMulOutAgree {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) : MulOutAgree c C sS sF where
  out0 _ m := ⟨(h.sess m).out0.1, (h.sess m).out0.2, (h.sess m).ab0⟩
  out1 _ m := ⟨(h.sess m).out1.1, (h.sess m).out1.2, (h.sess m).ab1⟩

theorem BHInv.capF_eq {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) : sF.cap = c := h.hcom.capF 0

/-! ### `BHOpenSound` and `BHOpenTag` preservation helpers -/

private theorem splitHCom_bits_optExt {c extCap : ℕ} {C : Finset (Fin 2)}
    {hS hS' hF hF' : HComAndState} {aux : Fin 2 → ℕ → Bool} {i : Fin 2}
    (hbF : OptExt (hF.hcom.bank i).bits (hF'.hcom.bank i).bits)
    (hbS : OptExt (hS.hcom.bank i).bits (hS'.hcom.bank i).bits) :
    OptExt ((splitHCom c extCap C hS hF aux).hcom.bank i).bits
      ((splitHCom c extCap C hS' hF' aux).hcom.bank i).bits := fun id v hv => by
  by_cases hi : i ∈ C
  · simpa only [splitHCom, hi, ↓reduceIte] using hbS id v (by simpa [splitHCom, hi] using hv)
  · simp only [splitHCom, hi, ↓reduceIte, splitBank] at hv ⊢
    split_ifs at hv ⊢
    · exact hbF id v hv
    · rcases hs : (hS.hcom.bank i).bits id with _ | _ <;> simp_all [hbS id _]

theorem BHOpenSound.mono {c κ : ℕ} {C : Finset (Fin 2)} {hS hS' hF hF' : HComAndState}
    {eff eff' : BHCoinSpace c κ → MulEff} (h : BHOpenSound c κ C hS hF eff)
    (hopen : ∀ i, (hS'.hcom.bank i).opened = (hS.hcom.bank i).opened)
    (hbF : ∀ i, OptExt (hF.hcom.bank i).bits (hF'.hcom.bank i).bits)
    (hbS : ∀ i, OptExt (hS.hcom.bank i).bits (hS'.hcom.bank i).bits)
    (heff : ∀ ω, ∃ ω₀, eff' ω = eff ω₀) : BHOpenSound c κ C hS' hF' eff' :=
  fun i ids v hnu ho ω => by
    obtain ⟨ω₀, hω⟩ := heff ω
    have hprev := h i ids v hnu (hopen i ▸ ho) ω₀
    exact hω ▸ openSound_of_optExt (splitHCom_bits_optExt (hbF i) (hbS i)) hprev.1 hprev.2

private theorem bh_openTag_setOpened_aux {h h' : HComAndState} {sender i : Fin 2}
    {ids₀ ids : List ℕ} {v₀ v : Bool} {P : Prop}
    (hh : h' = h.setOpened sender ids₀ v₀)
    (ho : (h'.hcom.bank i).opened ids = some v)
    (hnew : sender = i → ids = ids₀ → v = v₀ → P)
    (hold : (h.hcom.bank i).opened ids = some v → P) : P := by
  rw [hh] at ho
  by_cases hhit : sender = i ∧ ids = ids₀
  · rcases hhit with ⟨rfl, rfl⟩
    simp only [HComAndState.setOpened, Function.update_self, Option.some.injEq] at ho
    exact hnew rfl rfl ho.symm
  · rw [setOpened_opened_of_ne (fun hi he => hhit ⟨hi.symm, he⟩)] at ho
    exact hold ho

theorem BHOpenSound.setOpened {c κ : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {eff : BHCoinSpace c κ → MulEff} (h : BHOpenSound c κ C hS hF eff)
    (sender : Fin 2) (ids₀ : List ℕ) (v₀ : Bool)
    (hnew : ∀ ω,
      let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank sender
      b.allCommitted ids₀ = true ∧ xorBits b.bits ids₀ = v₀) :
    BHOpenSound c κ C (hS.setOpened sender ids₀ v₀) hF eff := fun i ids v hnu ho ω => by
  have hb := bh_openTag_setOpened_aux rfl ho (fun hi he hv => hi ▸ he ▸ hv ▸ hnew ω)
    (fun ho' => h i ids v hnu ho' ω)
  exact openSound_of_optExt (splitHCom_bits_optExt (OptExt.refl _)
    (fun _ _ hw => (setOpened_bits hS sender ids₀ v₀ i).symm ▸ hw)) hb.1 hb.2

theorem BHOpenTag.of_same {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (ho0 : (sS'.hcom.hcom.bank 0).opened = (sS.hcom.hcom.bank 0).opened)
    (ho1 : (sS'.hcom.hcom.bank 1).opened = (sS.hcom.hcom.bank 1).opened)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD) (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hbu : sS'.hyb.p0.beaverU = sS.hyb.p0.beaverU) (hbv : sS'.hyb.p1.beaverV = sS.hyb.p1.beaverV) :
    BHOpenTag c κ sS' where
  openD m idA d hm hi ho := hbd ▸ h.openD m idA d hm hi (ho0 ▸ ho)
  openE m idB e hm hi ho := hbe ▸ h.openE m idB e hm hi (ho1 ▸ ho)
  openCheckU m idU e w hm hi ho := hbu ▸ h.openCheckU m idU e w hm hi (ho0 ▸ ho)
  openCheckV m idV d w hm hi ho := hbv ▸ h.openCheckV m idV d w hm hi (ho1 ▸ ho)

theorem BHOpenTag.of_opened_has_user {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (hopen : ∀ i ids x, x ∈ ids → x < c →
      (sS'.hcom.hcom.bank i).opened ids = (sS.hcom.hcom.bank i).opened ids)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD) (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hbu : sS'.hyb.p0.beaverU = sS.hyb.p0.beaverU) (hbv : sS'.hyb.p1.beaverV = sS.hyb.p1.beaverV) :
    BHOpenTag c κ sS' where
  openD m idA d hm hi ho :=
    hbd ▸ h.openD m idA d hm hi (hopen 0 (linD c κ m idA) idA (by simp [linD]) hi ▸ ho)
  openE m idB e hm hi ho :=
    hbe ▸ h.openE m idB e hm hi (hopen 1 (linE c κ m idB) idB (by simp [linE]) hi ▸ ho)
  openCheckU m idU e w hm hi ho := hbu ▸ h.openCheckU m idU e w hm hi
    (hopen 0 (linCheckU c κ m idU e) idU (by simp [linCheckU]) hi ▸ ho)
  openCheckV m idV d w hm hi ho := hbv ▸ h.openCheckV m idV d w hm hi
    (hopen 1 (linCheckV c κ m idV d) idV (by simp [linCheckV]) hi ▸ ho)

/-- Preserves `BHOpenTag` across `sS.hcom.setOpened sender ids₀ v₀` given new-tag and old-tag
obligations. -/
theorem BHOpenTag.of_setOpened {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (sender : Fin 2) (ids₀ : List ℕ) (v₀ : Bool)
    (hhcom : sS'.hcom = sS.hcom.setOpened sender ids₀ v₀)
    (hDnew : ∀ m idA, m < c → idA < c → sender = 0 → linD c κ m idA = ids₀ →
      sS'.hyb.p0.beaverD m = some v₀)
    (hDold : ∀ m d, sS.hyb.p0.beaverD m = some d → sS'.hyb.p0.beaverD m = some d)
    (hEnew : ∀ m idB, m < c → idB < c → sender = 1 → linE c κ m idB = ids₀ →
      sS'.hyb.p1.beaverE m = some v₀)
    (hEold : ∀ m e, sS.hyb.p1.beaverE m = some e → sS'.hyb.p1.beaverE m = some e)
    (hUnew : ∀ m idU e, m < c → idU < c → sender = 0 → linCheckU c κ m idU e = ids₀ →
      (sS'.hyb.p0.beaverU m).isSome = true)
    (hUold : ∀ m, (sS.hyb.p0.beaverU m).isSome = true → (sS'.hyb.p0.beaverU m).isSome = true)
    (hVnew : ∀ m idV d, m < c → idV < c → sender = 1 → linCheckV c κ m idV d = ids₀ →
      (sS'.hyb.p1.beaverV m).isSome = true)
    (hVold : ∀ m, (sS.hyb.p1.beaverV m).isSome = true → (sS'.hyb.p1.beaverV m).isSome = true) :
    BHOpenTag c κ sS' where
  openD m idA d hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h0 he hv => hv ▸ hDnew m idA hm hi h0 he)
    (fun ho' => hDold m d (h.openD m idA d hm hi ho'))
  openE m idB e hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h1 he hv => hv ▸ hEnew m idB hm hi h1 he)
    (fun ho' => hEold m e (h.openE m idB e hm hi ho'))
  openCheckU m idU e w hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h0 he _ => hUnew m idU e hm hi h0 he)
    (fun ho' => hUold m (h.openCheckU m idU e w hm hi ho'))
  openCheckV m idV d w hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h1 he _ => hVnew m idV d hm hi h1 he)
    (fun ho' => hVold m (h.openCheckV m idV d w hm hi ho'))

/-! ### `BHSessInv` frame and `bhEff` monotonicity -/

/-- Session-`m` frame condition for `BHSessInv.frame`. -/
structure BHSessSame (c κ : ℕ) (sS sS' : HComMulSimState) (sF sF' : HComMulState)
    (m : ℕ) : Prop where
  /-- `p0.req m` unchanged. -/
  req0 : sS'.hyb.p0.req m = sS.hyb.p0.req m := by rfl
  /-- `p1.req m` unchanged. -/
  req1 : sS'.hyb.p1.req m = sS.hyb.p1.req m := by rfl
  /-- `p0.rBit m` unchanged. -/
  rBit : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m := by rfl
  /-- `p0.otData m` unchanged. -/
  otData : sS'.hyb.p0.otData m = sS.hyb.p0.otData m := by rfl
  /-- `p0.chal1Done m` unchanged. -/
  c1Done : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m := by rfl
  /-- `p0.chal2 m` unchanged. -/
  chal2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m := by rfl
  /-- `p0.sessOk m` unchanged. -/
  sessOk : sS'.hyb.p0.sessOk m = sS.hyb.p0.sessOk m := by rfl
  /-- `p0.beaverD m` unchanged. -/
  bd : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m := by rfl
  /-- `p0.beaverU m` unchanged. -/
  bu : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m := by rfl
  /-- `p0.outShare m` unchanged. -/
  os0 : sS'.hyb.p0.outShare m = sS.hyb.p0.outShare m := by rfl
  /-- `p0.aborted m` unchanged. -/
  ab0 : sS'.hyb.p0.aborted m = sS.hyb.p0.aborted m := by rfl
  /-- `p1.choice m` unchanged. -/
  choice : sS'.hyb.p1.choice m = sS.hyb.p1.choice m := by rfl
  /-- `p1.recvV m` unchanged. -/
  recvV : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m := by rfl
  /-- `p1.check2Ok m` unchanged. -/
  c2Ok : sS'.hyb.p1.check2Ok m = sS.hyb.p1.check2Ok m := by rfl
  /-- `p1.beaverE m` unchanged. -/
  be : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m := by rfl
  /-- `p1.beaverV m` unchanged. -/
  bv : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m := by rfl
  /-- `p1.outShare m` unchanged. -/
  os1 : sS'.hyb.p1.outShare m = sS.hyb.p1.outShare m := by rfl
  /-- `p1.aborted m` unchanged. -/
  ab1 : sS'.hyb.p1.aborted m = sS.hyb.p1.aborted m := by rfl
  /-- `chal1Data m` unchanged. -/
  cd1 : sS'.chal1Data m = sS.chal1Data m := by rfl
  /-- `chal2Data m` unchanged. -/
  cd2 : sS'.chal2Data m = sS.chal2Data m := by rfl
  /-- Ideal `mulSlots m` unchanged. -/
  slot : sF'.mulSlots m = sF.mulSlots m := by rfl
  /-- Ideal user bits grow monotonically. -/
  bitsF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits := by
    exact fun _ => OptExt.refl _
  /-- Bank-`0` auxiliary slots of session `m` keep the same `isSome` status. -/
  slot0 : m < c →
    ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome =
      ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome ∧
    (∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome) ∧
    (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome)
  /-- Bank-`1` auxiliary slots of session `m` keep the same `isSome` status. -/
  slot1 : m < c →
    (∀ j < mulCheckReps κ,
      ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome =
        ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome) ∧
    (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome)

/-- Core constructor for updating `BHSessInv` across preserved fields. -/
theorem BHSessInv.of_core {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hreq0 : sS'.hyb.p0.req m = sS.hyb.p0.req m)
    (hreq1 : sS'.hyb.p1.req m = sS.hyb.p1.req m) (hrb : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m)
    (hod : sS'.hyb.p0.otData m = sS.hyb.p0.otData m)
    (hc1d : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m)
    (hch2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m)
    (hbd : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m)
    (hbuImp : (sS'.hyb.p0.beaverU m).isSome = true → ∃ sp u v, sS'.hyb.p0.req m = some sp ∧
      (sF'.mulSlots m).shares = some (u, v) ∧ (sF'.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
      (sF'.mulSlots m).outCommitted 0 = true)
    (hch : sS'.hyb.p1.choice m = sS.hyb.p1.choice m) (hrv : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m)
    (hbe : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hbvImp : (sS'.hyb.p1.beaverV m).isSome = true → ∃ sp u v, sS'.hyb.p1.req m = some sp ∧
      (sF'.mulSlots m).shares = some (u, v) ∧ (sF'.hcomAnd.hcom.bank 1).bits sp.idV = some v ∧
      (sF'.mulSlots m).outCommitted 1 = true)
    (hcd1 : sS'.chal1Data m = sS.chal1Data m)
    (hcd2 : sS'.chal2Data m = sS.chal2Data m)
    (hreqExt : OptExt (sF.mulSlots m).req (sF'.mulSlots m).req)
    (hreqInB : ∀ i sp, (sF'.mulSlots m).req i = some sp → m < c ∧ sp.inBounds c = true)
    (hshF : (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits)
    (hslot0 : m < c → ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome ∧
      (∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome) ∧
      (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome))
    (hslot1 : m < c → (∀ j < mulCheckReps κ,
        ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome =
          ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome) ∧
      (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
        ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome))
    (hsok : ∀ j, sS'.hyb.p0.sessOk m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hc2ok : ∀ j, sS'.hyb.p1.check2Ok m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hout0 : (sS'.hyb.p0.outShare m).isSome = (sF'.mulSlots m).delivered 0 ∧
      ((sS'.hyb.p0.outShare m).isSome = true → (sF'.mulSlots m).shares.isSome = true))
    (hout1 : (sS'.hyb.p1.outShare m).isSome = (sF'.mulSlots m).delivered 1 ∧
      ((sS'.hyb.p1.outShare m).isSome = true → (sF'.mulSlots m).shares.isSome = true))
    (hab0 : m < c → (sS'.hyb.p0.outShare m).isNone = true →
      sS'.hyb.p0.aborted m = (sF'.mulSlots m).aborted 0)
    (hab1 : m < c → (sS'.hyb.p1.outShare m).isNone = true →
      sS'.hyb.p1.aborted m = (sF'.mulSlots m).aborted 1) : BHSessInv c κ sS' sF' m where
  reqInB := hreqInB
  p0ReqSub sp h := hreqExt 0 sp (hs.p0ReqSub sp (hreq0 ▸ h))
  p1ReqSub sp h := hreqExt 1 sp (hs.p1ReqSub sp (hreq1 ▸ h))
  rBitReq h := hreq0 ▸ hs.rBitReq (hrb ▸ h)
  rBitSlot hm := (hslot0 hm).1.trans ((hs.rBitSlot hm).trans (congrArg Option.isSome hrb.symm))
  otDataImp j h := hrb ▸ hs.otDataImp j (hod ▸ h)
  otDataSlotR hm j hj t ht := ((hslot0 hm).2.1 j hj t ht).trans
    ((hs.otDataSlotR hm j hj t ht).trans (congrArg Option.isSome (congrFun hod.symm j)))
  otDataSlotU hm j hj t ht := ((hslot0 hm).2.2 j hj t ht).trans
    ((hs.otDataSlotU hm j hj t ht).trans (congrArg Option.isSome (congrFun hod.symm j)))
  choiceImp j h := hreq1 ▸ hs.choiceImp j (hch ▸ h)
  recvVImp j h := hch ▸ hod ▸ hreq0 ▸ hreq1 ▸ hs.recvVImp j (hrv ▸ h)
  recvVSlotC hm j hj := ((hslot1 hm).1 j hj).trans
    ((hs.recvVSlotC hm j hj).trans (congrArg Option.isSome (congrFun hrv.symm j)))
  recvVSlotV hm j hj t ht := ((hslot1 hm).2 j hj t ht).trans
    ((hs.recvVSlotV hm j hj t ht).trans (congrArg Option.isSome (congrFun hrv.symm j)))
  chal1Iff j := hcd1 ▸ hc1d ▸ hs.chal1Iff j
  chal1Imp j es ys as h := hod ▸ hs.chal1Imp j es ys as (hcd1 ▸ h)
  chal2Eq j := hch2 ▸ hcd2 ▸ hs.chal2Eq j
  chal2Imp j es ys as h := hod ▸ hrv ▸ hs.chal2Imp j es ys as (hcd2 ▸ h)
  sessOkImp := hsok
  check2OkImp := hc2ok
  beaverDImp d h := let ⟨hr, hrv', sp, hq0, hq1, ha⟩ := hs.beaverDImp d (hbd ▸ h)
    ⟨hrb ▸ hr, hrv ▸ hrv', sp, hreq0 ▸ hq0, hreq1 ▸ hq1, (hbF 0).isSome ha⟩
  beaverEImp e h := let ⟨hrv', sp, hq0, hq1, hb⟩ := hs.beaverEImp e (hbe ▸ h)
    ⟨hrv ▸ hrv', sp, hreq0 ▸ hq0, hreq1 ▸ hq1, (hbF 1).isSome hb⟩
  sharesImp u v h :=
    let ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, hv⟩ := hs.sharesImp u v (hshF ▸ h)
    ⟨sp, a, b, d, e, hreq0 ▸ hq0, hreq1 ▸ hq1, hbF 0 _ _ ha, hbF 1 _ _ hb, hbd ▸ hd, hbe ▸ he, hv⟩
  beaverUImp := hbuImp
  beaverVImp := hbvImp
  out0 := hout0
  out1 := hout1
  ab0 := hab0
  ab1 := hab1

theorem BHSessInv.frame {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hf : BHSessSame c κ sS sS' sF sF' m) :
    BHSessInv c κ sS' sF' m :=
  hs.of_core hf.req0 hf.req1 hf.rBit hf.otData hf.c1Done hf.chal2 hf.bd
    (fun h => let ⟨sp, u, v, hq0, hsh, hu, hoc⟩ := hs.beaverUImp (hf.bu ▸ h)
      ⟨sp, u, v, hf.req0 ▸ hq0, hf.slot ▸ hsh, hf.bitsF 0 _ _ hu, hf.slot ▸ hoc⟩)
    hf.choice hf.recvV hf.be
    (fun h => let ⟨sp, u, v, hq1, hsh, hv, hoc⟩ := hs.beaverVImp (hf.bv ▸ h)
      ⟨sp, u, v, hf.req1 ▸ hq1, hf.slot ▸ hsh, hf.bitsF 1 _ _ hv, hf.slot ▸ hoc⟩)
    hf.cd1 hf.cd2 (hf.slot ▸ OptExt.refl _) (fun i sp h => hs.reqInB i sp (hf.slot ▸ h))
    (congrArg (·.shares) hf.slot) hf.bitsF
    hf.slot0 hf.slot1 (fun j h => hf.recvV ▸ hs.sessOkImp j (hf.sessOk ▸ h))
    (fun j h => hf.recvV ▸ hs.check2OkImp j (hf.c2Ok ▸ h))
    (hf.os0 ▸ hf.slot ▸ hs.out0) (hf.os1 ▸ hf.slot ▸ hs.out1)
    (fun hm h => hf.ab0 ▸ hf.slot ▸ hs.ab0 hm (hf.os0 ▸ h))
    (fun hm h => hf.ab1 ▸ hf.slot ▸ hs.ab1 hm (hf.os1 ▸ h))

theorem BHSessInv.of_same_bits {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m)
    (hhyb : sS'.hyb = sS.hyb) (hcd1 : sS'.chal1Data = sS.chal1Data)
    (hcd2 : sS'.chal2Data = sS.chal2Data) (hslot : sF'.mulSlots m = sF.mulSlots m)
    (hbS : ∀ i, (sS'.hcom.hcom.bank i).bits = (sS.hcom.hcom.bank i).bits)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits) :
    BHSessInv c κ sS' sF' m := by
  obtain ⟨_, _, _, _, _⟩ := sS
  obtain ⟨_, _, _, _, _⟩ := sS'
  dsimp only at hhyb hcd1 hcd2 hs hbS ⊢
  subst hhyb hcd1 hcd2
  exact hs.frame
    { slot := hslot, bitsF := hbF,
      slot0 := fun _ => by
        rw [hbS 0]
        exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      slot1 := fun _ => by
        rw [hbS 1]
        exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ }

/-- `bhEff` is unchanged when `sF`'s committed user bits grow monotonically and `shares` stay
fixed (because `bhEff` only reads `sp.idA` / `sp.idB` when already committed). -/
theorem BHInv.eff_eq_of_bitsExt {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF sF' : HComMulState} (h : BHInv c κ C sS sF)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits)
    (hsh : ∀ m, (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (ω : BHCoinSpace c κ) : bhEff sS sF' ω = bhEff sS sF ω := by
  have hr : bhEffR sS sF' ω = bhEffR sS sF ω := funext fun m => by
    dsimp only [bhEffR]
    split_ifs with hm <;> try rfl
    rcases hd : sS.hyb.p0.beaverD m with _ | d
    · rfl
    · obtain ⟨_, _, sp, hq0, _, ha⟩ := (h.sess m).beaverDImp d hd
      simp only [hq0, (hbF 0).getD_eq ha]
  have hc : bhEffC sS sF' ω = bhEffC sS sF ω := funext fun m => funext fun j => by
    dsimp only [bhEffC]
    split_ifs with hm hj hj0 <;> try rfl
    rcases he : sS.hyb.p1.beaverE m with _ | e
    · rfl
    · obtain ⟨_, sp, _, hq1, hb⟩ := (h.sess m).beaverEImp e he
      simp only [hq1, (hbF 1).getD_eq hb]
  exact bhEff_eq_of_base hr hc (funext fun _ => funext fun _ => by simp only [bhEffU0, hsh, hr])
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Active-coin congruence for `mkRealState` -/

private theorem bh_aux0_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hR : ∀ m, (sS.hyb.p0.rBit m).isSome = true → bhEffR sS sF ω₁ m = bhEffR sS sF ω₂ m)
    (hMR : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < 2 * mulCheckReps κ →
      bhEffMaskR sS sF ω₁ m j t = bhEffMaskR sS sF ω₂ m j t)
    (hMU : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < mulOTLen κ →
      bhEffMaskU sS sF ω₁ m j t = bhEffMaskU sS sF ω₂ m j t)
    (id : ℕ) (hid : c ≤ id) (hsome : ((sS.hcom.hcom.bank 0).bits id).isSome = true) :
    (bhEff sS sF ω₁).aux c κ 0 id = (bhEff sS sF ω₂).aux c κ 0 id := by
  dsimp only [MulEff.aux, decodeAuxBit0]
  set m := (id - c) / mulSlotStride κ
  set j := ((id - c) % mulSlotStride κ - 1) / (2 * mulOTLen κ)
  set off := ((id - c) % mulSlotStride κ - 1) % (2 * mulOTLen κ)
  by_cases hm : m < c
  · by_cases hr0 : (id - c) % mulSlotStride κ = 0
    · have hidEq : id = slotR c κ m := by
        have hdiv : mulSlotStride κ * m + (id - c) % mulSlotStride κ = id - c :=
          Nat.div_add_mod (id - c) (mulSlotStride κ)
        rw [slotR, Nat.mul_comm]
        omega
      simpa [hr0, bhEff] using hR m ((hInv.sess m).rBitSlot hm ▸ hidEq ▸ hsome)
    · obtain ⟨hj, hdecomp⟩ : j < mulCheckReps κ ∧
          id = slotR c κ m + 1 + j * (2 * mulOTLen κ) + off :=
        decodeAux_slot_bounds (c := c) (κ := κ) hid hr0
      by_cases hof : off < 2 * mulCheckReps κ
      · have hidEq : id = slotMaskR c κ m j off := hdecomp
        simpa [hr0, hof, bhEff] using
          hMR m j off ((hInv.sess m).otDataSlotR hm j hj off hof ▸ hidEq ▸ hsome) hof
      · by_cases ht : off - 2 * mulCheckReps κ < mulOTLen κ
        · have hidEq : id = slotMaskU c κ m j (off - 2 * mulCheckReps κ) := by
            dsimp only [slotMaskU]
            omega
          simpa [hr0, hof, bhEff] using
            hMU m j _ ((hInv.sess m).otDataSlotU hm j hj _ ht ▸ hidEq ▸ hsome) ht
        · dsimp only [mulOTLen] at ht
          simp [hr0, hof, bhEff, bhEffMaskU, show off - 2 * mulCheckReps κ ≠ 0 by omega,
            show ¬(off - 2 * mulCheckReps κ - 1 < mulCheckReps κ) by omega,
            show ¬(off - 2 * mulCheckReps κ - mulCheckReps κ - 1 < mulCheckReps κ) by omega]
  · split_ifs <;> simp [bhEff, bhEffR, bhEffMaskR, bhEffMaskU, hm]

private theorem bh_aux1_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hC : ∀ m j, (sS.hyb.p1.choice m j).isSome = true → bhEffC sS sF ω₁ m j = bhEffC sS sF ω₂ m j)
    (hV : ∀ m j t, (sS.hyb.p1.recvV m j).isSome = true → t < mulOTLen κ →
      bhEffRecvV sS sF ω₁ m j t = bhEffRecvV sS sF ω₂ m j t)
    (id : ℕ) (hid : c ≤ id) (hsome : ((sS.hcom.hcom.bank 1).bits id).isSome = true) :
    (bhEff sS sF ω₁).aux c κ 1 id = (bhEff sS sF ω₂).aux c κ 1 id := by
  dsimp only [MulEff.aux, decodeAuxBit1]
  set m := (id - c) / mulSlotStride κ
  set j := ((id - c) % mulSlotStride κ - 1) / (2 * mulOTLen κ)
  set off := ((id - c) % mulSlotStride κ - 1) % (2 * mulOTLen κ)
  by_cases hm : m < c
  · by_cases hr0 : (id - c) % mulSlotStride κ = 0
    · simp [hr0]
    · obtain ⟨hj, hdecomp⟩ : j < mulCheckReps κ ∧
          id = slotR c κ m + 1 + j * (2 * mulOTLen κ) + off :=
        decodeAux_slot_bounds (c := c) (κ := κ) hid hr0
      by_cases hof : off = 0
      · have hidEq : id = slotChoiceC c κ m j := by
          dsimp only [slotChoiceC]
          omega
        simpa [hr0, hof, bhEff] using
          hC m j ((hInv.sess m).recvVImp j ((hInv.sess m).recvVSlotC hm j hj ▸ hidEq ▸ hsome)).1
      · by_cases ht : off - 1 < mulOTLen κ
        · have hidEq : id = slotRecvV c κ m j (off - 1) := by
            dsimp only [slotRecvV]
            omega
          simpa [hr0, hof, bhEff] using
            hV m j _ ((hInv.sess m).recvVSlotV hm j hj _ ht ▸ hidEq ▸ hsome) ht
        · dsimp only [mulOTLen] at ht
          simp [hr0, hof, bhEff, bhEffRecvV, bhEffMaskU, bhEffMaskR, show off - 1 ≠ 0 by omega,
            show ¬(off - 1 - 1 < mulCheckReps κ) by omega,
            show ¬(off - 1 - 1 - mulCheckReps κ < mulCheckReps κ) by omega,
            show ¬(off - 1 - mulCheckReps κ - 1 < mulCheckReps κ) by omega]
  · split_ifs <;> simp [bhEff, bhEffC, bhEffRecvV, bhEffU0, bhEffMaskU, bhEffMaskR, hm]

/-- `mkRealState` depends on `bhEff sS sF ω` only through currently active (`isSome`) `rBit`,
`otData`, and `choice` entries. -/
private theorem bh_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hR : ∀ m < c, (sS.hyb.p0.rBit m).isSome = true → bhEffR sS sF ω₁ m = bhEffR sS sF ω₂ m)
    (hMR : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p0.otData m j).isSome = true →
      ∀ t < 2 * mulCheckReps κ, bhEffMaskR sS sF ω₁ m j t = bhEffMaskR sS sF ω₂ m j t)
    (hMU : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p0.otData m j).isSome = true →
      ∀ t < mulOTLen κ, bhEffMaskU sS sF ω₁ m j t = bhEffMaskU sS sF ω₂ m j t)
    (hC : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p1.choice m j).isSome = true →
      bhEffC sS sF ω₁ m j = bhEffC sS sF ω₂ m j) :
    mkRealState c κ C sS sF (bhEff sS sF ω₁) = mkRealState c κ C sS sF (bhEff sS sF ω₂) := by
  have hR' m hs := if hm : m < c then hR m hm hs else by simp [bhEffR, hm]
  have hMR' m j t hs ht := if hm : m < c then
    hMR m hm j ((hInv.sess m).otDataImp j hs).1 hs t ht else by simp [bhEffMaskR, hm]
  have hMU' m j t hs ht := if hm : m < c then
    hMU m hm j ((hInv.sess m).otDataImp j hs).1 hs t ht else by simp [bhEffMaskU, hm]
  have hC' m j hs := if hm : m < c then
    hC m hm j ((hInv.sess m).choiceImp j hs).1 hs else by simp [bhEffC, hm]
  have hV' m j t (hs : (sS.hyb.p1.recvV m j).isSome = true) (ht : t < mulOTLen κ) :
      bhEffRecvV sS sF ω₁ m j t = bhEffRecvV sS sF ω₂ m j t := by
    obtain ⟨hch, hod, _⟩ := (hInv.sess m).recvVImp j hs
    obtain ⟨hj, hrb⟩ := (hInv.sess m).otDataImp j hod
    by_cases hm : m < c
    · rcases t with _ | k
      · simpa [bhEffRecvV, bhEff_mU_zero, hC m hm j hj hch, hR m hm hrb] using
          hMU m hm j hj hod 0 (Nat.succ_pos _)
      · simp [bhEffRecvV, hMU m hm j hj hod _ ht, hC m hm j hj hch,
          hMR m hm j hj hod k (Nat.lt_of_succ_lt_succ ht)]
    · simp [bhEffRecvV, bhEffU0, bhEffC, bhEffR, bhEffMaskU, bhEffMaskR, hm]
  refine mkRealState_congr (fun _ => hR') (fun _ m j t hs ht => hMR' m j t hs ht)
    (fun _ m j t hs ht => hMU' m j t hs ht) (fun _ => hC') (fun _ => hV')
    (fun i _ id hid hs => by
      fin_cases i
      · exact bh_aux0_congr hInv hR' hMR' hMU' id hid hs
      · exact bh_aux1_congr hInv hC' hV' id hid hs)
    (fun _ sid hsm =>
      let hod := (hInv.ot.send sid.spec sid.mId sid.rep hsm).2.2.2
      ⟨hR' sid.mId ((hInv.sess sid.mId).otDataImp sid.rep hod).2,
        fun t ht => hMR' sid.mId sid.rep t hod ht, fun t ht => hMU' sid.mId sid.rep t hod ht⟩)
    (fun _ sid hrc => hC' sid.mId sid.rep (hInv.ot.recv sid.spec sid.mId sid.rep hrc).2.2.2)

/-- Congruence of `mkRealState` under `bhEff` when raw coins agree on active (`isSome`)
entries. -/
theorem bh_mkReal_congr_coins {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hr : ∀ m (hm : m < c), (sS.hyb.p0.rBit m).isSome = true →
      (ω₁ ⟨m, hm⟩).rBit = (ω₂ ⟨m, hm⟩).rBit)
    (hch : ∀ m (hm : m < c) j (hj : j < mulCheckReps κ), (sS.hyb.p1.choice m j).isSome = true →
      (ω₁ ⟨m, hm⟩).choice ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).choice ⟨j, hj⟩)
    (hu0 : ∀ m (hm : m < c) j (hj : j < mulCheckReps κ), (sS.hyb.p0.otData m j).isSome = true →
      (ω₁ ⟨m, hm⟩).u0 ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).u0 ⟨j, hj⟩)
    (hr12 : ∀ m (hm : m < c) j (hj : j < mulCheckReps κ), (sS.hyb.p0.otData m j).isSome = true →
      (ω₁ ⟨m, hm⟩).r1 ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).r1 ⟨j, hj⟩ ∧
      (ω₁ ⟨m, hm⟩).r2 ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).r2 ⟨j, hj⟩)
    (hu12 : ∀ m (hm : m < c) j (hj : j < mulCheckReps κ), (sS.hyb.p0.otData m j).isSome = true →
      (ω₁ ⟨m, hm⟩).u1 ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).u1 ⟨j, hj⟩ ∧
      (ω₁ ⟨m, hm⟩).u2 ⟨j, hj⟩ = (ω₂ ⟨m, hm⟩).u2 ⟨j, hj⟩) :
    mkRealState c κ C sS sF (bhEff sS sF ω₁) = mkRealState c κ C sS sF (bhEff sS sF ω₂) := by
  have hR m (hm : m < c) (hs : (sS.hyb.p0.rBit m).isSome = true) :
      bhEffR sS sF ω₁ m = bhEffR sS sF ω₂ m := by
    cases sS.hyb.p0.beaverD m <;> cases sS.hyb.p0.req m <;> simp [bhEffR, hm, hr m hm hs]
  have hC m (hm : m < c) j (hj : j < mulCheckReps κ) (hs : (sS.hyb.p1.choice m j).isSome = true) :
      bhEffC sS sF ω₁ m j = bhEffC sS sF ω₂ m j := by
    simp only [bhEffC, hm, hj, ↓reduceDIte]
    split_ifs with hj0
    · rcases hbe : sS.hyb.p1.beaverE m with _ | e <;> cases sS.hyb.p1.req m <;>
        try exact hch m hm j hj hs
      exact congrArg (fun f => _ ^^ xorOther ⟨0, Nat.succ_pos κ⟩ f) (funext fun k =>
        hch m hm k.val k.isLt ((hInv.sess m).recvVImp k.val
          (((hInv.sess m).beaverEImp e hbe).1 k.val k.isLt)).1)
    · exact hch m hm j hj hs
  have hU0 m (hm : m < c) j (hj : j < mulCheckReps κ) (hs : (sS.hyb.p0.otData m j).isSome = true) :
      bhEffU0 sS sF ω₁ m j = bhEffU0 sS sF ω₂ m j := by
    simp only [bhEffU0, hm, hj, ↓reduceDIte]
    split_ifs with hj0
    · subst hj0
      rcases hsh : (sF.mulSlots m).shares with _ | ⟨u, v⟩
      · exact hu0 m hm 0 hj hs
      · obtain ⟨_, _, _, d, _, _, _, _, _, hd, _, _⟩ := (hInv.sess m).sharesImp u v hsh
        obtain ⟨hrb, hrv, _⟩ := (hInv.sess m).beaverDImp d hd
        rw [hR m hm hrb, show (ω₁ ⟨m, hm⟩).u0 = (ω₂ ⟨m, hm⟩).u0 from funext fun k =>
          hu0 m hm k.val k.isLt ((hInv.sess m).recvVImp k.val (hrv k.val k.isLt)).2.1]
    · exact hu0 m hm j hj hs
  refine bh_mkReal_congr hInv hR (fun m hm j hj hs _ _ => ?_) (fun m hm j hj hs _ _ => ?_) hC
  · simp only [bhEffMaskR, hm, hj, ↓reduceDIte, hR m hm ((hInv.sess m).otDataImp j hs).2,
      (hr12 m hm j hj hs).1, (hr12 m hm j hj hs).2]
  · simp only [bhEffMaskU, hm, hj, ↓reduceDIte, hU0 m hm j hj hs, (hu12 m hm j hj hs).1,
      (hu12 m hm j hj hs).2]

/-! ### Combined step-and-invariant predicate `BHStepOk` and abort helpers -/

/-- Combined exact kernel intertwining and `BHInv` preservation for a single activation `q`. -/
@[expose] def BHStepOk (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (sS : HComMulSimState) (sF : HComMulState) : Prop :=
  KernelStepEq cap κ C (bhKernel (cap κ) κ C) q (sS, sF) ∧
    ∀ y ∈ (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run
        (sS, sF))).support,
      let (_, sS', sF') := y
      BHInv (cap κ) κ C sS' sF'

private theorem bhStepOk_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {sS sS' : HComMulSimState} {sF sF' : HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run (sS, sF)) =
        PMF.pure (r, (sS', sF')))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
          PMF.pure (r, mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω)))
    (hInv' : BHInv (cap κ) κ C sS' sF') :
    BHStepOk cap κ C q sS sF := by
  refine ⟨mkKernel_step_det hsim hreal, fun y hy => ?_⟩
  cases (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy)
  exact hInv'

private theorem bhKernel_rhs_bind {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : HComMulExecQ} (p : PMF α) (r : α → HComMulExecSpec q)
    (sS' : α → HComMulSimState) (sF' : α → HComMulState) :
    (p.bind fun a => PMF.pure (r a, (sS' a, sF' a))).bind
        (fun x => (bhKernel (cap κ) κ C x.2).map fun t => (x.1, t)) =
      p.bind fun a => (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (r a, mkRealState (cap κ) κ C (sS' a) (sF' a) (bhEff (sS' a) (sF' a) ω)) := by
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind p) (funext fun a => ?_)
  rw [PMF.pure_bind, bhKernel, mkKernel, PMF.map_comp]
  rfl

/-- Shared `BHStepOk` driver for sampling steps whose simulator and real-world distributions match
across an auxiliary `PMF α`. -/
theorem bhStepOk_bind {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {sS : HComMulSimState} {sF : HComMulState} (p : PMF α)
    (r : α → HComMulExecSpec q) (sS' : α → HComMulSimState) (sF' : α → HComMulState)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run (sS, sF)) =
      p.bind fun a => PMF.pure (r a, (sS' a, sF' a)))
    (hmatch : (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind (fun ω => Machine.closeEval
        (((hComMulRealEager cap κ C).handle q).run
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)))) =
      p.bind fun a => (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (r a, mkRealState (cap κ) κ C (sS' a) (sF' a) (bhEff (sS' a) (sF' a) ω)))
    (hInv' : ∀ a ∈ p.support, BHInv (cap κ) κ C (sS' a) (sF' a)) : BHStepOk cap κ C q sS sF := by
  refine ⟨(PMF.bind_map _ _ _).trans (hmatch.trans ((bhKernel_rhs_bind p r sS' sF').symm.trans
    (congrArg (fun (m : PMF (HComMulExecSpec q × HComMulSimState × HComMulState)) =>
      m.bind fun x => (bhKernel (cap κ) κ C x.2).map fun t => (x.1, t))
      hsim.symm))), fun y hy => ?_⟩
  rw [hsim] at hy
  supp_cases hy with ⟨a, ha, rfl⟩
  exact hInv' a ha

/-- Shared `BHStepOk` driver for outer steps that sample a single uniform bit and mask one coin
coordinate via `uniform_expose_xor_unifBool` (e.g., Beaver mask openings `openD` and `openE`). -/
theorem bhStepOk_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {r : MulNetR} {sS : HComMulSimState} {sF : HComMulState}
    (L : StateLens (BHCoinSpace (cap κ) κ) Bool)
    (mask : BHCoinSpace (cap κ) κ → Bool) (hmask : ∀ ω z, mask (L.set ω z) = mask ω)
    (sS' : Bool → HComMulSimState)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      unifBool.eval.bind fun b => PMF.pure (.inr (.inl r), (sS' b, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer q)))).run (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
        PMF.pure (.inr (.inl r),
          mkRealState (cap κ) κ C (sS' (L.get ω ^^ mask ω)) sF
            (bhEff (sS' (L.get ω ^^ mask ω)) sF ω)))
    (heff_lens : ∀ b ω z, bhEff (sS' b) sF (L.set ω z) = bhEff (sS' b) sF ω)
    (hInv' : ∀ b, BHInv (cap κ) κ C (sS' b) sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bhStepOk_bind unifBool.eval (fun _ => .inr (.inl r)) sS' (fun _ => sF) hsim
    ((congrArg (PMF.bind _) (funext hreal)).trans
      (uniform_expose_xor_unifBool L mask hmask
        (fun b ω => PMF.pure ((.inr (.inl r) : HComMulExecSpec (.inr (.inr (.outer q)))),
          mkRealState (cap κ) κ C (sS' b) sF (bhEff (sS' b) sF ω)))
        (fun b ω z => by simp only [heff_lens])))
    (fun b _ => hInv' b)

/-- Shared `BHStepOk` driver for outer steps that resample one boolean coordinate via
`mkKernel_step_resample_bool` (`initR` and `startOT1`). -/
theorem bh_outer_resample_bool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {r : MulNetR} {sS sS' : HComMulSimState} {sF : HComMulState}
    (L : StateLens (BHCoinSpace (cap κ) κ) Bool)
    (hsim : Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
      (.inr (.inr (.outer q)))).run (sS, sF)) = PMF.pure (.inr (.inl r), (sS', sF)))
    (heff : ∀ ω : BHCoinSpace (cap κ) κ, bhEff sS' sF ω = bhEff sS sF ω)
    (hInv' : BHInv (cap κ) κ C sS' sF)
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        unifBool.eval.bind fun b => PMF.pure (.inr (.inl r),
          mkRealState (cap κ) κ C sS' sF (bhEff sS sF (L.set ω b)))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  ⟨mkKernel_step_resample_bool L hsim fun ω => (closeEval_real_outer ..).trans ((hreal ω).trans
      (congrArg (PMF.bind unifBool.eval) (funext fun b => by rw [heff (L.set ω b)]))),
    fun _ hy => (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy) ▸ hInv'⟩

theorem BHOTInv.of_same {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOTInv c κ sS)
    (hot : sS'.ot = sS.ot) (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hq1 : sS'.hyb.p1.req = sS.hyb.p1.req) (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hch : sS'.hyb.p1.choice = sS.hyb.p1.choice) : BHOTInv c κ sS' where
  len s := hot ▸ h.len s
  msgLen s ms hm := h.msgLen s ms (hot ▸ hm)
  send sp m j hm := hq0 ▸ hod ▸ h.send sp m j (hot ▸ hm)
  recv sp m j hm := hq1 ▸ hch ▸ h.recv sp m j (hot ▸ hm)
  deliv s hd := hot ▸ h.deliv s (hot ▸ hd)

private theorem BHOTInv.of_update {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (st : FixedLenOTState)
    (hotEq : sS'.ot = Function.update sS.ot ⟨sp, mId, j⟩ st) (hlen : st.msgLen = mulOTLen κ)
    (hmsg : ∀ ms, st.ot.senderMsgs = some ms →
      ms.m₀.length = mulOTLen κ ∧ ms.m₁.length = mulOTLen κ)
    (hsendAt : st.ot.senderMsgs.isSome = true →
      mId < c ∧ j < mulCheckReps κ ∧ sS'.hyb.p0.req mId = some sp ∧
        (sS'.hyb.p0.otData mId j).isSome = true)
    (hsendOther : ∀ s m' j', (⟨s, m', j'⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ →
      (sS.ot ⟨s, m', j'⟩).ot.senderMsgs.isSome = true →
      m' < c ∧ j' < mulCheckReps κ ∧ sS'.hyb.p0.req m' = some s ∧
        (sS'.hyb.p0.otData m' j').isSome = true)
    (hrecvAt : st.ot.receiverChoice.isSome = true →
      mId < c ∧ j < mulCheckReps κ ∧ sS'.hyb.p1.req mId = some sp ∧
        (sS'.hyb.p1.choice mId j).isSome = true)
    (hrecvOther : ∀ s m' j', (⟨s, m', j'⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ →
      (sS.ot ⟨s, m', j'⟩).ot.receiverChoice.isSome = true →
      m' < c ∧ j' < mulCheckReps κ ∧ sS'.hyb.p1.req m' = some s ∧
        (sS'.hyb.p1.choice m' j').isSome = true)
    (hdelivAt : st.ot.delivered = true →
      st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true) :
    BHOTInv c κ sS' where
  len s := by by_cases hs : s = ⟨sp, mId, j⟩ <;> simp [hotEq, hs, hlen, h.len]
  msgLen s ms hms :=
    if hs : s = ⟨sp, mId, j⟩ then hmsg ms (by simpa [hotEq, hs] using hms)
    else h.msgLen s ms (by simpa [hotEq, hs] using hms)
  send s m' j' hms := by
    by_cases hs : (⟨s, m', j'⟩ : MulOTSID) = ⟨sp, mId, j⟩
    · cases hs
      exact hsendAt (by simpa [hotEq] using hms)
    · exact hsendOther s m' j' hs (by simpa [hotEq, hs] using hms)
  recv s m' j' hrc := by
    by_cases hs : (⟨s, m', j'⟩ : MulOTSID) = ⟨sp, mId, j⟩
    · cases hs
      exact hrecvAt (by simpa [hotEq] using hrc)
    · exact hrecvOther s m' j' hs (by simpa [hotEq, hs] using hrc)
  deliv s hd :=
    if hs : s = ⟨sp, mId, j⟩ then
      by simpa [hotEq, hs] using hdelivAt (by simpa [hotEq, hs] using hd)
    else by simpa [hotEq, hs] using h.deliv s (by simpa [hotEq, hs] using hd)

/-- Preserves `BHOTInv` when honest party `0` registers `fitOTMessages`-normalized sender
messages at `(sp, mId, j)` while extending `p0.otData`. -/
theorem BHOTInv.send_honest {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (hm : mId < c) (hj : j < mulCheckReps κ)
    {ms₀ : OTMessages (List Bool)}
    (hot : sS'.ot = (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ms₀⟩ sS.ot).2)
    (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hq1 : sS'.hyb.p1.req = sS.hyb.p1.req)
    (hch : sS'.hyb.p1.choice = sS.hyb.p1.choice)
    (hreqAt : sS.hyb.p0.req mId = some sp)
    (hodAt : (sS'.hyb.p0.otData mId j).isSome = true)
    (hodExt : ∀ m' j', (sS.hyb.p0.otData m' j').isSome = true →
      (sS'.hyb.p0.otData m' j').isSome = true) : BHOTInv c κ sS' :=
  h.of_update _ hot
    (by cases hs : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;> simp [fotFixedLenInput, hs, h.len])
    (fun ms hms => by
      cases hs : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs
      · rw [← (by simpa [multiOTStepIn, fotFixedLenInput, hs] using hms :
            fitOTMessages (sS.ot ⟨sp, mId, j⟩).msgLen ms₀ = ms), h.len]
        exact ⟨length_fitOTMessages_m₀ _ _, length_fitOTMessages_m₁ _ _⟩
      · exact h.msgLen ⟨sp, mId, j⟩ ms (by simpa [multiOTStepIn, fotFixedLenInput, hs] using hms))
    (fun _ => ⟨hm, hj, hq0 ▸ hreqAt, hodAt⟩)
    (fun s m' j' _ hms => let ⟨a, b, c', d⟩ := h.send s m' j' hms
      ⟨a, b, hq0 ▸ c', hodExt m' j' d⟩)
    (fun hrc => hq1 ▸ hch ▸ h.recv sp mId j (by
      cases hs : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
        simpa [multiOTStepIn, fotFixedLenInput, hs] using hrc))
    (fun s m' j' _ hrc => hq1 ▸ hch ▸ h.recv s m' j' hrc)
    (fun hd => by
      cases hs : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs <;>
        simpa [multiOTStepIn, fotFixedLenInput, hs] using
          (h.deliv ⟨sp, mId, j⟩ (by simpa [multiOTStepIn, fotFixedLenInput, hs] using hd)).2)

/-- Preserves `BHOTInv` when honest party `1` registers receiver choice `b` at `(sp, mId, j)`
while extending `p1.req` and `p1.choice`. -/
theorem BHOTInv.choose_honest {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (hm : mId < c) (hj : j < mulCheckReps κ) (b : Bool)
    (hot : sS'.ot = (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose b⟩ sS.ot).2)
    (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hq1Ext : OptExt sS.hyb.p1.req sS'.hyb.p1.req) (hq1At : sS'.hyb.p1.req mId = some sp)
    (hchAt : (sS'.hyb.p1.choice mId j).isSome = true)
    (hchExt : ∀ m' j', (sS.hyb.p1.choice m' j').isSome = true →
      (sS'.hyb.p1.choice m' j').isSome = true) : BHOTInv c κ sS' :=
  h.of_update _ hot
    (by cases hc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;> simp [fotFixedLenInput, hc, h.len])
    (fun ms hms => h.msgLen ⟨sp, mId, j⟩ ms (by
      cases hc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;>
        simpa [multiOTStepIn, fotFixedLenInput, hc] using hms))
    (fun hms => hq0 ▸ hod ▸ h.send sp mId j (by
      cases hc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;>
        simpa [multiOTStepIn, fotFixedLenInput, hc] using hms))
    (fun s m' j' _ hms => hq0 ▸ hod ▸ h.send s m' j' hms) (fun _ => ⟨hm, hj, hq1At, hchAt⟩)
    (fun s m' j' _ hrc => let ⟨a, b', c', d⟩ := h.recv s m' j' hrc
      ⟨a, b', hq1Ext m' s c', hchExt m' j' d⟩)
    (fun hd => by
      cases hc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice <;>
        simpa [multiOTStepIn, fotFixedLenInput, hc] using
          (h.deliv ⟨sp, mId, j⟩ (by simpa [multiOTStepIn, fotFixedLenInput, hc] using hd)).1)

/-- Simulator state after honest party `i` aborts session `mId` with updated check flags. -/
@[expose] def bhAbortS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2)
    (ok' c1' c2' : ℕ → ℕ → Option Bool) : HComMulSimState :=
  { sS with hyb := (HComMulHybridState.mk
      { sS.hyb.p0 with sessOk := ok', aborted :=
          if i = 0 then Function.update sS.hyb.p0.aborted mId true else sS.hyb.p0.aborted }
      { sS.hyb.p1 with check1Ok := c1', check2Ok := c2', aborted :=
          if i = 1 then Function.update sS.hyb.p1.aborted mId true else sS.hyb.p1.aborted }) }

private theorem BHSessInv.of_slot_ext {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m)
    (hreq0 : sS'.hyb.p0.req m = sS.hyb.p0.req m) (hreq1 : sS'.hyb.p1.req m = sS.hyb.p1.req m)
    (hrb : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m) (hod : sS'.hyb.p0.otData m = sS.hyb.p0.otData m)
    (hc1d : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m)
    (hch2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m)
    (hbd : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m)
    (hbu : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m)
    (hos0 : sS'.hyb.p0.outShare m = sS.hyb.p0.outShare m)
    (hch : sS'.hyb.p1.choice m = sS.hyb.p1.choice m) (hrv : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m)
    (hbe : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hbv : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m)
    (hos1 : sS'.hyb.p1.outShare m = sS.hyb.p1.outShare m)
    (hcd1 : sS'.chal1Data m = sS.chal1Data m) (hcd2 : sS'.chal2Data m = sS.chal2Data m)
    (hhcomS : sS'.hcom = sS.hcom)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits)
    (hreqExt : OptExt (sF.mulSlots m).req (sF'.mulSlots m).req)
    (hreqInB : ∀ i sp, (sF'.mulSlots m).req i = some sp → m < c ∧ sp.inBounds c = true)
    (hshF : (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (hocF : (sF'.mulSlots m).outCommitted = (sF.mulSlots m).outCommitted)
    (hdelF : (sF'.mulSlots m).delivered = (sF.mulSlots m).delivered)
    (hsok : ∀ j, sS'.hyb.p0.sessOk m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hc2ok : ∀ j, sS'.hyb.p1.check2Ok m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hab0 : m < c → (sS'.hyb.p0.outShare m).isNone = true →
      sS'.hyb.p0.aborted m = (sF'.mulSlots m).aborted 0)
    (hab1 : m < c → (sS'.hyb.p1.outShare m).isNone = true →
      sS'.hyb.p1.aborted m = (sF'.mulSlots m).aborted 1) : BHSessInv c κ sS' sF' m :=
  hs.of_core hreq0 hreq1 hrb hod hc1d hch2 hbd
    (fun h' => let ⟨sp, u, v, hq0, hsh', hu, hoc'⟩ := hs.beaverUImp (hbu ▸ h')
      ⟨sp, u, v, hreq0 ▸ hq0, hshF ▸ hsh', hbF 0 _ _ hu, hocF ▸ hoc'⟩)
    hch hrv hbe
    (fun h' => let ⟨sp, u, v, hq1, hsh', hv, hoc'⟩ := hs.beaverVImp (hbv ▸ h')
      ⟨sp, u, v, hreq1 ▸ hq1, hshF ▸ hsh', hbF 1 _ _ hv, hocF ▸ hoc'⟩)
    hcd1 hcd2 hreqExt hreqInB hshF hbF
    (fun _ => hhcomS ▸ ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (fun _ => hhcomS ▸ ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    hsok hc2ok (hos0 ▸ hdelF ▸ hshF ▸ hs.out0) (hos1 ▸ hdelF ▸ hshF ▸ hs.out1) hab0 hab1

private theorem BHInv.of_abort {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) (mId : ℕ) (i : Fin 2)
    (ok' c1' c2' : ℕ → ℕ → Option Bool)
    (hok : ∀ m j, ok' m j = some true → sS.hyb.p0.sessOk m j = some true)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true) :
    BHInv c κ C (bhAbortS sS mId i ok' c1' c2') (sF.abortMulF mId i) := by
  have ⟨hcor, hhcom, hreq, hsh, hoc, hdel⟩ := abortMulF_fields sF mId i
  have heff (ω : BHCoinSpace c κ) :
      bhEff (bhAbortS sS mId i ok' c1' c2') (sF.abortMulF mId i) ω = bhEff sS sF ω :=
    bhEff_eq_of_same_fields rfl rfl rfl rfl rfl rfl (by rw [hhcom]) (by rw [hhcom]) hsh ω
  refine ⟨hcor.trans h.corrupt, hhcom ▸ h.hcom, h.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
    h.openSound.mono (fun _ => rfl) (fun _ => hhcom ▸ OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
    h.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  refine (h.sess m).of_slot_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun _ => hhcom ▸ OptExt.refl _) (hreq m ▸ OptExt.refl _)
    (fun i' sp' hq => (h.sess m).reqInB i' sp' (hreq m ▸ hq)) (hsh m) (hoc m) (hdel m)
    (fun j hj => (h.sess m).sessOkImp j (hok m j hj))
    (fun j hj => (h.sess m).check2OkImp j (hc2 m j hj)) (fun hm hnone => ?_) (fun hm hnone => ?_)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [abortMulF_aborted_eq fun _ _ => (h.sess m).out0.1 ▸
        Bool.eq_false_iff.mpr (by simpa [bhAbortS, Option.isNone_iff_eq_none] using hnone)]
      by_cases hme : m = mId <;> simp [bhAbortS, hme, (h.sess m).ab0 hm hnone]
    · rw [abortMulF_aborted_eq fun h01 _ => absurd h01 (by decide)]
      simp [bhAbortS, (h.sess m).ab0 hm hnone]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [abortMulF_aborted_eq fun h10 _ => absurd h10 (by decide)]
      simp [bhAbortS, (h.sess m).ab1 hm hnone]
    · rw [abortMulF_aborted_eq fun _ _ => (h.sess m).out1.1 ▸
        Bool.eq_false_iff.mpr (by simpa [bhAbortS, Option.isNone_iff_eq_none] using hnone)]
      by_cases hme : m = mId <;> simp [bhAbortS, hme, (h.sess m).ab1 hm hnone]

/-- Shared deterministic outer-step wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS sS' : HComMulSimState} {sF sF' : HComMulState} {r : MulNetR}
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl r), (sS', sF')))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl r), mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω)))
    (hInv' : BHInv (cap κ) κ C sS' sF') : BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bhStepOk_det ((closeEval_sim_outer _ _ _ _ _ _ hq).trans hsim)
    (fun ω => (closeEval_real_outer ..).trans (hreal ω)) hInv'

/-- Shared outer-step no-op wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) (r : MulNetR)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl r), (sS, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl r), mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := bh_outer_det hq hsim hreal hInv

/-- Shared pure no-op wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_pure_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) (r : MulNetR)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : net = pure (r, sS))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, hComMulNetHandle (cap κ) κ C q
      (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1 =
      pure (r, (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_noop hInv r hq (hsim ▸ simEval_pure _ _ _) (fun ω => hreal ω ▸ realOuterEval_pure _ _ _)

/-- Shared party-`0`/`1` outer abort step wrapper (supporting optional check-flag updates). -/
theorem bh_outer_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (i : Fin 2) {mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) (ok' c1' c2' : ℕ → ℕ → Option Bool)
    (hok : ∀ m j, ok' m j = some true → sS.hyb.p0.sessOk m j = some true)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      PMF.pure (.inr (.inl .ack), (bhAbortS sS mId i ok' c1' c2', sF.abortMulF mId i)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 = PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (bhAbortS sS mId i ok' c1' c2') sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_det hq hsim (fun ω => by
    have ⟨_, hhcom, hreq, hsh, _⟩ := abortMulF_fields sF mId i
    have heff := bhEff_eq_of_same_fields (sS := sS) (sS' := bhAbortS sS mId i ok' c1' c2')
      (sF := sF) (sF' := sF.abortMulF mId i) rfl rfl rfl rfl rfl rfl
      (by rw [hhcom]) (by rw [hhcom]) hsh ω
    rw [hreal ω, heff]
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [bhAbortS, mkRealState, h0, h1, ↓reduceIte, mkP0, mkP1, hhcom, hreq, hsh])
    (hInv.of_abort mId i ok' c1' c2' hok hc2)

/-! ### Non-outer steps: `inl`, `inr.inl`, `sub 0`, and `sub 1` -/

theorem bh_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) : BHStepOk cap κ C (.inl (i, x)) sS sF := by
  refine ⟨mkKernel_step_inl (eff := bhEff) i x hInv.hcom hInv.toMulOutAgree
      (fun sF' hf => hInv.eff_eq_of_bitsExt hf.bitsExtF hf.sharesEq), fun y hy => ?_⟩
  rw [closeEval_sim_inl] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
    rcases (PMF.mem_support_pure_iff _ _).mp hy with rfl
  · exact hInv
  · obtain ⟨hhcom', hfr, _⟩ := inl_step_inv hInv.hcom hi x
    exact ⟨hfr.corruptEq.trans hInv.corrupt, hhcom', hInv.ot, fun m =>
      (hInv.sess m).of_slot_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hfr.bitsExtF (hfr.reqExt m)
        (fun q sp hq => (hfr.reqOther m q sp hq).elim ((hInv.sess m).reqInB q sp)
          (hInv.capF_eq ▸ ·))
        (hfr.sharesEq m) (hfr.outComEq m) (hfr.delivEq m)
        (hInv.sess m).sessOkImp (hInv.sess m).check2OkImp
        (fun hm hn => hfr.abortEq m ▸ (hInv.sess m).ab0 hm hn)
        (fun hm hn => hfr.abortEq m ▸ (hInv.sess m).ab1 hm hn),
      hInv.openSound.mono (fun _ => rfl) hfr.bitsExtF (fun _ => OptExt.refl _)
        (fun ω => ⟨ω, hInv.eff_eq_of_bitsExt hfr.bitsExtF hfr.sharesEq ω⟩), hInv.openTag⟩

theorem bh_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) : BHStepOk cap κ C (.inr (.inl (i, x))) sS sF :=
  let ⟨hstep, hsim⟩ := mkKernel_step_inr_inl cap κ C (bhEff (c := cap κ) (κ := κ)) i x sS sF
  ⟨hstep, fun _ hy => (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy) ▸ hInv⟩

theorem bh_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.sub 0 subQ))) sS sF := by
  have hno : ∀ i : Fin 2, i ∉ C := Fin.forall_fin_two.mpr ⟨h0, h1⟩
  have heff hS' hF' (hf : Sub0Frame C sS.hcom sF.hcomAnd hS' hF') :=
    bhEff_eq_of_same_fields (c := cap κ) (κ := κ) (sS := sS) (sS' := { sS with hcom := hS' })
      (sF := sF) (sF' := { sF with hcomAnd := hF' })
      rfl rfl rfl rfl rfl rfl (hf.honestBitsF 0 h0) (hf.honestBitsF 1 h1) (fun _ => rfl)
  refine ⟨mkKernel_step_sub0 (eff := bhEff (c := cap κ) (κ := κ)) subQ hInv.hcom heff,
    fun y hy => ?_⟩
  have hsub := splitHCom_sub0_inv hInv.hcom subQ
  have hsim := closeEval_sim_sub0 cap κ C subQ sS sF hInv.capF_eq
  rcases hr : simSub0Pure (cap κ) C subQ sS.hcom sF.hcomAnd with ⟨resp, hS', hF'⟩
  rw [hr] at hsub hsim
  cases (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy)
  exact ⟨hInv.corrupt, hsub.1, hInv.ot.of_same rfl rfl rfl rfl rfl,
    fun m => (hInv.sess m).of_same_bits rfl rfl rfl rfl (fun i => hsub.2.honestBitsS i (hno i))
      hsub.2.bitsExtF,
    hInv.openSound.mono (fun i => hsub.2.honestOpenS i (hno i)) hsub.2.bitsExtF hsub.2.bitsExtS
      (fun ω => ⟨ω, heff _ _ hsub.2 ω⟩),
    hInv.openTag.of_same (hsub.2.honestOpenS 0 h0) (hsub.2.honestOpenS 1 h1) rfl rfl rfl rfl⟩

private theorem bhOTInv_back {c κ : ℕ} {sS : HComMulSimState} (hot : BHOTInv c κ sS)
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    BHOTInv c κ { sS with ot := (multiOTStepBack bq sS.ot).2 } := by
  rcases bq with ⟨⟨sp, mId, j⟩, cmd⟩
  let sid : MulOTSID := ⟨sp, mId, j⟩
  let st := (fotFixedLenBackdoor cmd (sS.ot sid)).2
  have hp : st.msgLen = mulOTLen κ ∧ st.ot.senderMsgs = (sS.ot sid).ot.senderMsgs ∧
      st.ot.receiverChoice = (sS.ot sid).ot.receiverChoice ∧
      (st.ot.delivered = true →
        st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true) := by
    cases cmd <;> dsimp only [st, fotFixedLenBackdoor]
    · exact ⟨hot.len sid, rfl, rfl, hot.deliv sid⟩
    · split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        exact ⟨hot.len sid, rfl, rfl, fun _ => ⟨hc.1.1, hc.1.2⟩⟩
      · exact ⟨hot.len sid, rfl, rfl, hot.deliv sid⟩
    · split_ifs <;> exact ⟨hot.len sid, rfl, rfl, hot.deliv sid⟩
  exact hot.of_update st rfl hp.1 (fun ms hm => hot.msgLen sid ms (hp.2.1 ▸ hm))
    (fun hm => hot.send sp mId j (hp.2.1 ▸ hm)) (fun s m' j' _ => hot.send s m' j')
    (fun hm => hot.recv sp mId j (hp.2.2.1 ▸ hm)) (fun s m' j' _ => hot.recv s m' j') hp.2.2.2

theorem bh_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.sub 1 subQ))) sS sF := by
  rcases subQ with ⟨i, x⟩ | bq
  · have hi := (Fin.forall_fin_two.mpr ⟨h0, h1⟩ : ∀ i : Fin 2, i ∉ C) i
    exact bhStepOk_det (r := .inr (.inr ⟨1, .inl none⟩)) (sS' := sS) (sF' := sF)
      ((closeEval_sim_sub1 cap κ C _ sS sF).trans (by
        simp only [hComMulSimSub1, hi, ↓reduceIte, simEval_pure]
        rfl))
      (fun _ => (congrArg Machine.closeEval (hComMulReal_handle_sub1 cap κ C _ _)).trans (by
        simp only [hi, ↓reduceIte, Machine.closeEval_pure]
        rfl)) hInv
  · refine bhStepOk_det (r := .inr (.inr ⟨1, .inr (multiOTStepBack bq sS.ot).1⟩))
      (sS' := { sS with ot := (multiOTStepBack bq sS.ot).2 }) (sF' := sF)
      ((closeEval_sim_sub1 cap κ C (.inr bq) sS sF).trans ?_)
      (fun _ => (congrArg Machine.closeEval (hComMulReal_handle_sub1 cap κ C (.inr bq) _)).trans
        (by
          dsimp only [mkRealState]
          rw [splitOT_backdoor, Machine.closeEval_pure]
          rfl))
      ⟨hInv.corrupt, hInv.hcom, bhOTInv_back hInv.ot bq,
        fun m => (hInv.sess m).of_same_bits rfl rfl rfl rfl (fun _ => rfl) (fun _ => OptExt.refl _),
        hInv.openSound, hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
    rcases bq with ⟨⟨_, _, _⟩, cmd⟩
    cases cmd
    · simp only [hComMulSimSub1, simEval_pure]
      rfl
    · simp only [hComMulSimSub1, h1, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, simEval_pure]
      rfl
    · simp only [hComMulSimSub1, simEval_pure]
      rfl

end Cslib.Crypto.Protocols.UC
