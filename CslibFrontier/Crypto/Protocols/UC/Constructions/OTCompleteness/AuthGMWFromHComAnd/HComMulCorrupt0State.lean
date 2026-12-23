/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel

/-!
# Corrupt-Party-`0` Kernel, Invariant, and Budget for `hComMulProtocol`

This module sets up the statistical simulation kernel and per-session invariant for the static
corruption case `0 ∈ C ∧ 1 ∉ C` in the library's call-bounded, static-corruption, pull-only UC
execution model. The remaining honest party-`1` barrier/check/beaver transitions and full
corrupt-`0` `CloseTo` / `Realizes` proof remain open under `#1212`.

## Main definitions

* `C0CoinSpace`, `c0LensChoice`: hidden choice-bit coin space and coordinate lens for honest party
  `1`.
* `c0OTOutput`, `c0BitR`, `c0BitMaskR`, `c0BitMaskU`, `c0ExtractU`: bank-`0` and OT view helpers.
* `c0BaseOk`, `c0MaskOk`, `c0BranchOk`, `c0SessHonest`, `c0HonestIdx`, `c0BadChoices`, `c0BadChal1`:
  branch-honesty predicates and unique bad-event lists.
* `c0Eff`, `c0Kernel`, `C0SessInv`, `C0OTInv`, `C0Inv`, `c0Budget`: effective coins, simulation
  kernel, per-session/global invariants, and error budget bounded by `c * (κ + 2) * 2⁻¹ ^ (κ + 1)`.

## Main results

* `C0SessInv.frame`, `C0Inv.eff_eq_of_ext`, `C0Inv.abort1`, `C0OTInv.otOutput_length`:
  monotonicity, frame, and length lemmas.
* `c0Budget_init_le`, `c0Budget_barrier_drop`, `c0Budget_chal1_drop`: error-budget bounds.
* `populateP1Choices_spec`, `populateP1Choices_splitHCom`, `checkRecvPure_congr_expect`,
  `checkRecvPure_passed_imp`: shared `populateP1Choices` and `checkRecvPure` specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Coin space and choice-bit coordinate lens -/

/-- Hidden choice-bit coin space for honest party `1` when `0 ∈ C ∧ 1 ∉ C`. -/
abbrev C0CoinSpace (c κ : ℕ) : Type := Fin c → Fin (mulCheckReps κ) → Bool

/-- Lens selecting a single choice bit `(m, j)`. -/
@[expose] def c0LensChoice (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C0CoinSpace c κ) Bool :=
  (StateLens.funUpdate m).comp (StateLens.funUpdate j)

/-! ### Branch-honesty predicates and unique bad events -/

/-- Exact error-form equivalence of the linear multiplication check equation. -/
theorem mulCheck_error_iff (R r u₀ uₜ v₀ vₜ ch e : Bool) :
    ((uₜ ^^ (e && u₀)) = ((vₜ ^^ (e && v₀)) ^^ ((r ^^ (e && R)) && ch))) ↔
      (e && !(v₀ == (u₀ ^^ (ch && R)))) = !(vₜ == (uₜ ^^ (ch && r))) := by
  revert R r u₀ uₜ v₀ vₜ ch e
  decide

/-- OT message selected by choice bit `ch` in session `⟨sp, mId, j⟩` (zero-padded if absent). -/
@[expose] def c0OTOutput (κ : ℕ) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j : ℕ) (ch : Bool) : List Bool :=
  match (ot ⟨sp, mId, j⟩).ot.senderMsgs with
  | some msgs => msgs.select ch
  | none => List.replicate (mulOTLen κ) false

/-- Party `0`'s committed base mask bit at `slotR c κ mId` (defaulting to `false` if absent). -/
@[expose] def c0BitR (c κ : ℕ) (hcom : HComAndState) (mId : ℕ) : Bool :=
  ((hcom.hcom.bank 0).bits (slotR c κ mId)).getD false

/-- Party `0`'s committed check mask bit at `slotMaskR c κ mId j t` (defaulting to `false`). -/
@[expose] def c0BitMaskR (c κ : ℕ) (hcom : HComAndState) (mId j t : ℕ) : Bool :=
  ((hcom.hcom.bank 0).bits (slotMaskR c κ mId j t)).getD false

/-- Party `0`'s committed output mask bit at `slotMaskU c κ mId j t` (defaulting to `false`). -/
@[expose] def c0BitMaskU (c κ : ℕ) (hcom : HComAndState) (mId j t : ℕ) : Bool :=
  ((hcom.hcom.bank 0).bits (slotMaskU c κ mId j t)).getD false

/-- Extracted corrupt-`0` output share given Beaver masks `(e, d)`. -/
@[expose] def c0ExtractU (c κ : ℕ) (hcom : HComAndState) (mId : ℕ) (e d : Bool) : Bool :=
  let R0 := c0BitR c κ hcom mId
  let U0 := xorRange (fun j => c0BitMaskU c κ hcom mId j 0) (mulCheckReps κ)
  (U0 ^^ (e && R0)) ^^ (d && e)

/-- Whether OT branch `ch` matches bank `0`'s committed base pair `(R, u₀)`. -/
@[expose] def c0BaseOk (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j : ℕ) (ch : Bool) : Bool :=
  (c0OTOutput κ ot sp mId j ch).getD 0 false ==
    (c0BitMaskU c κ hcom mId j 0 ^^ (ch && c0BitR c κ hcom mId))

/-- Whether OT branch `ch` matches bank `0`'s committed mask pair at index `t < 2K`. -/
@[expose] def c0MaskOk (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j t : ℕ) (ch : Bool) : Bool :=
  (c0OTOutput κ ot sp mId j ch).getD (t + 1) false ==
    (c0BitMaskU c κ hcom mId j (t + 1) ^^ (ch && c0BitMaskR c κ hcom mId j t))

/-- Whether OT branch `ch` matches bank `0` on all `2K + 1` coordinates. -/
@[expose] def c0BranchOk (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j : ℕ) (ch : Bool) : Bool :=
  let K := mulCheckReps κ
  c0BaseOk c κ hcom ot sp mId j ch &&
  allNat (fun t => c0MaskOk c κ hcom ot sp mId j t ch) K &&
  allNat (fun t => c0MaskOk c κ hcom ot sp mId j (K + t) ch) K

/-- Whether sub-session `(mId, j)` is consistent with bank `0` on both OT branches. -/
@[expose] def c0SessHonest (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j : ℕ) : Bool :=
  c0BranchOk c κ hcom ot sp mId j false && c0BranchOk c κ hcom ot sp mId j true

/-- Least honest sub-session `j* < K` for multiplication `mId`. -/
@[expose] def c0HonestIdx (c κ : ℕ) (sS : HComMulSimState) (mId : ℕ) : Option ℕ :=
  match sS.hyb.p1.req mId with
  | some sp => (List.range (mulCheckReps κ)).find? fun j => c0SessHonest c κ sS.hcom sS.ot sp mId j
  | none => none

/-- If `c0HonestIdx` returns `some j`, then `j < mulCheckReps κ` and sub-session `j` is honest. -/
theorem c0HonestIdx_some_imp {c κ mId j : ℕ} {sS : HComMulSimState} {sp : MulSpec}
    (hreq : sS.hyb.p1.req mId = some sp) (h : c0HonestIdx c κ sS mId = some j) :
    j < mulCheckReps κ ∧ c0SessHonest c κ sS.hcom sS.ot sp mId j = true := by
  simp only [c0HonestIdx, hreq] at h
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), List.find?_some h⟩

/-- Only choice vector that can avoid every cheated branch when `c0HonestIdx = none`. -/
@[expose] def c0BadChoices (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId : ℕ) : List Bool :=
  List.ofFn fun j : Fin (mulCheckReps κ) => !c0BranchOk c κ hcom ot sp mId j.val false

theorem c0BadChoices_ne_imp {c κ mId : ℕ} {hcom : HComAndState} {ot : MulOTSID → FixedLenOTState}
    {sp : MulSpec} {cs : List Bool} (hlen : cs.length = mulCheckReps κ)
    (hnone : ∀ j < mulCheckReps κ, c0SessHonest c κ hcom ot sp mId j = false)
    (hne : cs ≠ c0BadChoices c κ hcom ot sp mId) :
    ∃ j < mulCheckReps κ, c0BranchOk c κ hcom ot sp mId j (cs.getD j false) = false := by
  by_contra hall
  push Not at hall
  refine hne (List.ext_getElem (by simp [c0BadChoices, hlen]) fun j hj1 _ => ?_)
  have hok := Bool.eq_true_of_not_eq_false (hall j (hlen ▸ hj1))
  have hsh := hnone j (hlen ▸ hj1)
  simp only [c0BadChoices, List.getElem_ofFn,
    show cs[j]'hj1 = cs.getD j false by simp [List.getD_eq_getElem?_getD, hj1]]
  cases hc : cs.getD j false <;> rw [hc] at hok <;> simp_all [c0SessHonest]

/-- Unique Sub-check 1 challenge vector passing when `c0BaseOk ... ch = false`. -/
@[expose] def c0BadChal1 (c κ : ℕ) (hcom : HComAndState) (ot : MulOTSID → FixedLenOTState)
    (sp : MulSpec) (mId j : ℕ) (ch : Bool) : List Bool :=
  List.ofFn fun t : Fin (mulCheckReps κ) => !c0MaskOk c κ hcom ot sp mId j t.val ch

theorem c0SessHonest_branch {c κ mId j : ℕ} {hcom : HComAndState} {ot : MulOTSID → FixedLenOTState}
    {sp : MulSpec} (h : c0SessHonest c κ hcom ot sp mId j = true) (ch : Bool) :
    c0BranchOk c κ hcom ot sp mId j ch = true := by
  cases ch <;> simp_all [c0SessHonest]

theorem c0BranchOk_parts {c κ mId j : ℕ} {hcom : HComAndState} {ot : MulOTSID → FixedLenOTState}
    {sp : MulSpec} {ch : Bool} (h : c0BranchOk c κ hcom ot sp mId j ch = true) :
    c0BaseOk c κ hcom ot sp mId j ch = true ∧
    (∀ t < mulCheckReps κ, c0MaskOk c κ hcom ot sp mId j t ch = true) ∧
    (∀ t < mulCheckReps κ, c0MaskOk c κ hcom ot sp mId j (mulCheckReps κ + t) ch = true) := by
  simpa only [c0BranchOk, Bool.and_eq_true, allNat_eq_true_iff, and_assoc] using h

/-- Monotonicity of `c0OTOutput` under `OptExt` of `senderMsgs` once sent. -/
private theorem c0OTOutput_eq_of_ext {κ mId j : ℕ} {ot ot' : MulOTSID → FixedLenOTState}
    {sp : MulSpec}
    (hs : (ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hext : OptExt (fun s => (ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs)) (ch : Bool) :
    c0OTOutput κ ot' sp mId j ch = c0OTOutput κ ot sp mId j ch := by
  rcases Option.isSome_iff_exists.mp hs with ⟨msgs, hm⟩
  simp only [c0OTOutput, hm, hext _ _ hm]

/-- Monotonicity of `c0BaseOk`, `c0MaskOk`, `c0BranchOk`, `c0SessHonest`, and `c0BadChal1` once
bank-`0` and OT are committed. -/
private theorem c0Preds_eq_of_ext {c κ mId j : ℕ} {h h' : HComAndState}
    {ot ot' : MulOTSID → FixedLenOTState} {sp : MulSpec}
    (hb0 : OptExt (h.hcom.bank 0).bits (h'.hcom.bank 0).bits)
    (hot : OptExt (fun s => (ot s).ot.senderMsgs) (fun s => (ot' s).ot.senderMsgs))
    (hs : (ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hR : ((h.hcom.bank 0).bits (slotR c κ mId)).isSome = true)
    (hmR : ∀ t < 2 * mulCheckReps κ, ((h.hcom.bank 0).bits (slotMaskR c κ mId j t)).isSome = true)
    (hmU : ∀ t < mulOTLen κ, ((h.hcom.bank 0).bits (slotMaskU c κ mId j t)).isSome = true) :
    (∀ ch, c0BaseOk c κ h' ot' sp mId j ch = c0BaseOk c κ h ot sp mId j ch) ∧
    (∀ t < 2 * mulCheckReps κ, ∀ ch,
      c0MaskOk c κ h' ot' sp mId j t ch = c0MaskOk c κ h ot sp mId j t ch) ∧
    (∀ ch, c0BranchOk c κ h' ot' sp mId j ch = c0BranchOk c κ h ot sp mId j ch) ∧
    c0SessHonest c κ h' ot' sp mId j = c0SessHonest c κ h ot sp mId j ∧
    (∀ ch, c0BadChal1 c κ h' ot' sp mId j ch = c0BadChal1 c κ h ot sp mId j ch) := by
  have hbase (ch) : c0BaseOk c κ h' ot' sp mId j ch = c0BaseOk c κ h ot sp mId j ch := by
    simp only [c0BaseOk, c0OTOutput_eq_of_ext hs hot, c0BitMaskU, c0BitR,
      hb0.getD_eq (hmU 0 (Nat.zero_lt_succ _)), hb0.getD_eq hR]
  have hmask (t) (ht : t < 2 * mulCheckReps κ) (ch) :
      c0MaskOk c κ h' ot' sp mId j t ch = c0MaskOk c κ h ot sp mId j t ch := by
    simp only [c0MaskOk, c0OTOutput_eq_of_ext hs hot, c0BitMaskU, c0BitMaskR,
      hb0.getD_eq (hmU (t + 1) (Nat.add_lt_add_right ht 1)), hb0.getD_eq (hmR t ht)]
  have hall {f₁ f₂ : ℕ → Bool} {n : ℕ} (hfg : ∀ t < n, f₁ t = f₂ t) : allNat f₁ n = allNat f₂ n :=
    Bool.eq_iff_iff.mpr ((allNat_eq_true_iff f₁ n).trans
      ((forall₂_congr fun t ht => by rw [hfg t ht]).trans (allNat_eq_true_iff f₂ n).symm))
  have hbr (ch) : c0BranchOk c κ h' ot' sp mId j ch = c0BranchOk c κ h ot sp mId j ch := by
    simp only [c0BranchOk, hbase ch, hall fun t (_ : t < mulCheckReps κ) => hmask t (by omega) ch,
      hall fun t (_ : t < mulCheckReps κ) => hmask (mulCheckReps κ + t) (by omega) ch]
  exact ⟨hbase, hmask, hbr, by simp only [c0SessHonest, hbr],
    fun ch => congrArg List.ofFn (funext fun t => by simp [hmask t.val (by omega) ch])⟩

/-! ### Effective coins and kernel -/

/-- Effective choice bit `c^{(j)}` of honest party `1` in the `0 ∈ C ∧ 1 ∉ C` kernel. -/
@[expose] def c0EffC (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C0CoinSpace c κ) (m j : ℕ) : Bool :=
  if hm : m < c then
    if hj : j < mulCheckReps κ then
      if allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) then
        match c0HonestIdx c κ sS m with
        | some jStar =>
          if j = jStar then
            match sS.hyb.p1.beaverE m, sS.hyb.p1.req m with
            | some e, some sp =>
              let b := ((sF.hcomAnd.hcom.bank 1).bits sp.idB).getD false
              let oth := xorOther ⟨j, hj⟩ fun k => (sS.hyb.p1.choice m k.val).getD false
              e ^^ (b ^^ oth)
            | _, _ => ω ⟨m, hm⟩ ⟨j, hj⟩
          else (sS.hyb.p1.choice m j).getD false
        | none => (sS.hyb.p1.choice m j).getD false
      else ω ⟨m, hm⟩ ⟨j, hj⟩
    else false
  else false

/-- Effective received OT bit `v_t^{(j)}` of honest party `1` in the `0 ∈ C ∧ 1 ∉ C` kernel. -/
@[expose] def c0EffV (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C0CoinSpace c κ) (m j t : ℕ) : Bool :=
  if (sS.hyb.p1.recvV m j).isSome then
    match sS.hyb.p1.req m with
    | some sp => (c0OTOutput κ sS.ot sp m j (c0EffC c κ sS sF ω m j)).getD t false
    | none => false
  else false

/-- Effective coin bundle for `0 ∈ C ∧ 1 ∉ C`. -/
@[expose] def c0Eff (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C0CoinSpace c κ) : MulEff where
  c := c0EffC c κ sS sF ω
  rV := c0EffV c κ sS sF ω

/-- Simulation kernel for `0 ∈ C ∧ 1 ∉ C`. -/
@[expose] noncomputable def c0Kernel (c κ : ℕ) (C : Finset (Fin 2)) :
    HComMulSimState × HComMulState → PMF HComMulRealState :=
  mkKernel c κ C (c0Eff c κ)

/-! ### Per-session and global invariants -/

/-- Per-session coupling and soundness invariant for `0 ∈ C ∧ 1 ∉ C`. -/
structure C0SessInv (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (m : ℕ) : Prop where
  req1Bounds : ∀ sp, (sF.mulSlots m).req 1 = some sp → m < c ∧ sp.inBounds c = true
  reqSim : ∀ sp, sS.hyb.p1.req m = some sp → (sF.mulSlots m).req 1 = some sp
  choiceImp : ∀ j, (sS.hyb.p1.choice m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p1.req m).isSome = true
  recvImp : ∀ j, (sS.hyb.p1.recvV m j).isSome = true →
    (sS.hyb.p1.choice m j).isSome = true ∧
    (∀ sp, sS.hyb.p1.req m = some sp → (sS.ot ⟨sp, m, j⟩).ot.senderMsgs.isSome = true) ∧
    ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true ∧
    ∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true
  readyImp : ∀ j, sS.hyb.p1.ready0 m j = true →
    (sS.hyb.p1.recvV m j).isSome = true ∧
    ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = true ∧
    (∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = true) ∧
    (∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true)
  barrierPop : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true →
    ∃ sp, sS.hyb.p1.req m = some sp ∧
      (∀ j < mulCheckReps κ, ∃ ch,
        sS.hyb.p1.choice m j = some ch ∧
        sS.hyb.p1.recvV m j = some (c0OTOutput κ sS.ot sp m j ch) ∧
        (sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j) = some ch ∧
        ∀ t < mulOTLen κ, (sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t) =
          some ((c0OTOutput κ sS.ot sp m j ch).getD t false)) ∧
      (c0HonestIdx c κ sS m = none →
        ∃ j < mulCheckReps κ,
          c0BranchOk c κ sS.hcom sS.ot sp m j ((sS.hyb.p1.choice m j).getD false) = false)
  chal1Imp : ∀ j es, sS.hyb.p1.chal1 m j = some es →
    j < mulCheckReps κ ∧ allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true ∧
    es.length = mulCheckReps κ ∧
    ∀ sp, sS.hyb.p1.req m = some sp →
      c0BaseOk c κ sS.hcom sS.ot sp m j ((sS.hyb.p1.choice m j).getD false) = false →
        es ≠ c0BadChal1 c κ sS.hcom sS.ot sp m j ((sS.hyb.p1.choice m j).getD false)
  check1Imp : ∀ j, sS.hyb.p1.check1Ok m j = some true →
    j < mulCheckReps κ ∧ allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true ∧
    ∀ sp, sS.hyb.p1.req m = some sp →
      c0BaseOk c κ sS.hcom sS.ot sp m j ((sS.hyb.p1.choice m j).getD false) = true ∧
      allNat (fun t => c0MaskOk c κ sS.hcom sS.ot sp m j t
        ((sS.hyb.p1.choice m j).getD false)) (mulCheckReps κ) = true
  check2Imp : ∀ j, sS.hyb.p1.check2Ok m j = some true →
    sS.hyb.p1.check1Ok m j = some true ∧
    ∀ sp, sS.hyb.p1.req m = some sp →
      c0BranchOk c κ sS.hcom sS.ot sp m j ((sS.hyb.p1.choice m j).getD false) = true
  beaverEImp : ∀ e, sS.hyb.p1.beaverE m = some e →
    allNat (fun j => sS.hyb.p1.check2Ok m j == some true) (mulCheckReps κ) = true ∧
    (c0HonestIdx c κ sS m).isSome = true ∧
    ∀ sp, sS.hyb.p1.req m = some sp → ((sF.hcomAnd.hcom.bank 1).bits sp.idB).isSome = true
  beaverVNone : sS.hyb.p1.beaverV m = none →
    (sF.mulSlots m).req 0 = none ∧ (sF.mulSlots m).shares = none
  beaverVSome : (sS.hyb.p1.beaverV m).isSome = true →
    ∃ sp e a u v, sS.hyb.p1.req m = some sp ∧ sS.hyb.p1.beaverE m = some e ∧
      (sF.mulSlots m).req 0 = some sp ∧ (sS.hcom.hcom.bank 0).bits sp.idA = some a ∧
      (sF.mulSlots m).shares = some (u, v) ∧
      u = c0ExtractU c κ sS.hcom m e (c0BitR c κ sS.hcom m ^^ a) ∧
      (sF.hcomAnd.hcom.bank 1).bits sp.idV = some v ∧
      (sF.mulSlots m).outCommitted 1 = true
  outImp : (sS.hyb.p1.outShare m).isSome = true → (sS.hyb.p1.beaverV m).isSome = true
  delivEq : (sS.hyb.p1.outShare m).isSome = (sF.mulSlots m).delivered 1
  abortEq : sS.hyb.p1.aborted m = (sF.mulSlots m).aborted 1

namespace C0SessInv

variable {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

private theorem init (c κ : ℕ) (C : Finset (Fin 2)) (m : ℕ) :
    C0SessInv c κ (HComMulSimState.init c κ) (HComMulState.init c C) m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  all_goals
    intros
    simp [HComMulSimState.init, HComMulState.init, mulCheckReps, allNat] at *

theorem allReady_of_beaverE (hs : C0SessInv c κ sS sF m) {e : Bool}
    (he : sS.hyb.p1.beaverE m = some e) :
    allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true :=
  (hs.check1Imp 0 (hs.check2Imp 0 (beq_iff_eq.mp
    ((allNat_eq_true_iff _ _).mp (hs.beaverEImp e he).1 0 (Nat.succ_pos κ)))).1).2.1

theorem not_allReady_of_ready_false {p1 : MulP1State} {j : ℕ} (hj : j < mulCheckReps κ)
    (hf : p1.ready0 m j = false) : allNat (p1.ready0 m) (mulCheckReps κ) = false :=
  Bool.eq_false_iff.mpr fun ht => nomatch hf.symm.trans ((allNat_eq_true_iff _ _).mp ht j hj)

theorem beaverE_none_of_not_allReady (hs : C0SessInv c κ sS sF m)
    (hf : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = false) :
    sS.hyb.p1.beaverE m = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ he =>
    nomatch hf.symm.trans (hs.allReady_of_beaverE he)

theorem deliv_false_of_beaverV_none (hs : C0SessInv c κ sS sF m)
    (hv : sS.hyb.p1.beaverV m = none) : (sF.mulSlots m).delivered 1 = false :=
  hs.delivEq.symm.trans (Bool.eq_false_iff.mpr fun ht => by simpa [hv] using hs.outImp ht)

theorem deliv_false_of_check2_ne (hs : C0SessInv c κ sS sF m) {j : ℕ} (hj : j < mulCheckReps κ)
    (hc2 : sS.hyb.p1.check2Ok m j ≠ some true) : (sF.mulSlots m).delivered 1 = false :=
  hs.deliv_false_of_beaverV_none <| Option.eq_none_iff_forall_ne_some.mpr fun _ hv =>
    let ⟨_, e, _, _, _, _, he, _⟩ := hs.beaverVSome (hv ▸ rfl)
    hc2 (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp (hs.beaverEImp e he).1 j hj))

theorem deliv_false_of_check1_none (hs : C0SessInv c κ sS sF m) {j : ℕ} (hj : j < mulCheckReps κ)
    (hc1 : sS.hyb.p1.check1Ok m j = none) : (sF.mulSlots m).delivered 1 = false :=
  hs.deliv_false_of_check2_ne hj fun h => nomatch hc1.symm.trans (hs.check2Imp j h).1

theorem deliv_false_of_recv_none (hs : C0SessInv c κ sS sF m) {j : ℕ} (hj : j < mulCheckReps κ)
    (hr : sS.hyb.p1.recvV m j = none) : (sF.mulSlots m).delivered 1 = false :=
  hs.deliv_false_of_check2_ne hj fun h =>
    let hall := (hs.check1Imp j (hs.check2Imp j h).1).2.1
    by simpa [hr] using (hs.readyImp j ((allNat_eq_true_iff _ _).mp hall j hj)).1

private theorem honestIdx_eq_of_ext (hs : C0SessInv c κ sS sF m)
    (hall : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true)
    (hreq : sS'.hyb.p1.req m = sS.hyb.p1.req m)
    (hb0 : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hot : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (sS'.ot s).ot.senderMsgs)) :
    c0HonestIdx c κ sS' m = c0HonestIdx c κ sS m := by
  dsimp only [c0HonestIdx]
  rw [hreq]
  cases hr : sS.hyb.p1.req m with
  | none => rfl
  | some sp =>
    exact List.find?_congr rfl fun j hj =>
      let ⟨hrv, hR, hmR, hmU⟩ := hs.readyImp j
        ((allNat_eq_true_iff _ _).mp hall j (List.mem_range.mp hj))
      (c0Preds_eq_of_ext hb0 hot ((hs.recvImp j hrv).2.1 sp hr) hR hmR hmU).2.2.2.1

/-- Equality of all per-session `MulP1State` fields at `m` (excluding slot-indexed `bits`). -/
structure P1SameAt (p1 p1' : MulP1State) (m : ℕ) : Prop where
  req : p1'.req m = p1.req m
  choice : p1'.choice m = p1.choice m
  recvV : p1'.recvV m = p1.recvV m
  ready0 : p1'.ready0 m = p1.ready0 m
  chal1 : p1'.chal1 m = p1.chal1 m
  check1Ok : p1'.check1Ok m = p1.check1Ok m
  check2Ok : p1'.check2Ok m = p1.check2Ok m
  beaverE : p1'.beaverE m = p1.beaverE m
  beaverV : p1'.beaverV m = p1.beaverV m
  outShare : p1'.outShare m = p1.outShare m
  aborted : p1'.aborted m = p1.aborted m

theorem P1SameAt.refl (p1 : MulP1State) (m : ℕ) : P1SameAt p1 p1 m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single frame/monotonicity lemma preserving `C0SessInv` at any untouched session `m`. -/
theorem frame (hs : C0SessInv c κ sS sF m)
    (hp1 : P1SameAt sS.hyb.p1 sS'.hyb.p1 m)
    (hsl : sF'.mulSlots m = sF.mulSlots m)
    (hb0 : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1F : OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits)
    (hot : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (sS'.ot s).ot.senderMsgs))
    (hb1C : ∀ j < mulCheckReps κ,
      (sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j) =
        (sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j))
    (hb1V : ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      (sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t) =
        (sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)) :
    C0SessInv c κ sS' sF' m := by
  have hpred {sp j} (hr : sS.hyb.p1.req m = some sp)
      (hall : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ) = true) (hj : j < mulCheckReps κ) :=
    let ⟨hrv, hR, hmR, hmU⟩ := hs.readyImp j ((allNat_eq_true_iff _ _).mp hall j hj)
    c0Preds_eq_of_ext hb0 hot ((hs.recvImp j hrv).2.1 sp hr) hR hmR hmU
  exact
    { req1Bounds := fun sp h => hs.req1Bounds sp (hsl ▸ h)
      reqSim := fun sp h => hsl ▸ hs.reqSim sp (hp1.req ▸ h)
      choiceImp := fun j h => hp1.req ▸ hs.choiceImp j (hp1.choice ▸ h)
      recvImp := fun j h =>
        let ⟨hc, hsm, hbC, hbV⟩ := hs.recvImp j (hp1.recvV ▸ h)
        let hj := (hs.choiceImp j hc).1
        ⟨hp1.choice.symm ▸ hc, fun sp hr => hot.isSome (hsm sp (hp1.req ▸ hr)),
          (hb1C j hj).symm ▸ hbC, fun t ht => (hb1V j hj t ht).symm ▸ hbV t ht⟩
      readyImp := fun j h =>
        let ⟨hrv, hR, hmR, hmU⟩ := hs.readyImp j (hp1.ready0 ▸ h)
        ⟨hp1.recvV.symm ▸ hrv, hb0.isSome hR, fun t ht => hb0.isSome (hmR t ht),
          fun t ht => hb0.isSome (hmU t ht)⟩
      barrierPop := fun hall' =>
        let hall := hp1.ready0 ▸ hall'
        let ⟨sp, hr, hpop, hbad⟩ := hs.barrierPop hall
        ⟨sp, hp1.req.symm ▸ hr, fun j hj =>
            let ⟨ch, hch, hrv, hcB, hvB⟩ := hpop j hj
            let hotEq := c0OTOutput_eq_of_ext (κ := κ)
              ((hs.recvImp j (by simp [hrv])).2.1 sp hr) hot ch
            ⟨ch, hp1.choice.symm ▸ hch, by rw [hp1.recvV, hrv, hotEq], (hb1C j hj).trans hcB,
              fun t ht => by rw [hb1V j hj t ht, hvB t ht, hotEq]⟩,
          fun hni =>
            let ⟨j, hj, hbf⟩ := hbad (hs.honestIdx_eq_of_ext hall hp1.req hb0 hot ▸ hni)
            ⟨j, hj, hp1.choice ▸ ((hpred hr hall hj).2.2.1 _).symm ▸ hbf⟩⟩
      chal1Imp := fun j es h =>
        let ⟨hj, hall, hlen, hne⟩ := hs.chal1Imp j es (hp1.chal1 ▸ h)
        ⟨hj, hp1.ready0.symm ▸ hall, hlen, fun sp hr hbf =>
          let hp := hpred (hp1.req ▸ hr) hall hj
          hp1.choice ▸ (hp.2.2.2.2 _) ▸
            hne sp (hp1.req ▸ hr) ((hp.1 _).symm ▸ hp1.choice.symm ▸ hbf)⟩
      check1Imp := fun j h =>
        let ⟨hj, hall, hok⟩ := hs.check1Imp j (hp1.check1Ok ▸ h)
        ⟨hj, hp1.ready0.symm ▸ hall, fun sp hr =>
          let ⟨hb, hm⟩ := hok sp (hp1.req ▸ hr)
          let hp := hpred (hp1.req ▸ hr) hall hj
          ⟨(hp.1 _) ▸ hp1.choice ▸ hb, (allNat_eq_true_iff _ _).mpr fun t ht =>
            (hp.2.1 t (by omega) _) ▸ hp1.choice ▸ (allNat_eq_true_iff _ _).mp hm t ht⟩⟩
      check2Imp := fun j h =>
        let ⟨hc1, hok⟩ := hs.check2Imp j (hp1.check2Ok ▸ h)
        ⟨hp1.check1Ok.symm ▸ hc1, fun sp hr =>
          ((hpred (hp1.req ▸ hr) (hs.check1Imp j hc1).2.1 (hs.check1Imp j hc1).1).2.2.1 _) ▸
            hp1.choice ▸ hok sp (hp1.req ▸ hr)⟩
      beaverEImp := fun e h =>
        let ⟨hc2, hhi, hbi⟩ := hs.beaverEImp e (hp1.beaverE ▸ h)
        ⟨hp1.check2Ok.symm ▸ hc2, (hs.honestIdx_eq_of_ext (hs.allReady_of_beaverE (hp1.beaverE ▸ h))
          hp1.req hb0 hot).symm ▸ hhi, fun sp hr => hb1F.isSome (hbi sp (hp1.req ▸ hr))⟩
      beaverVNone := fun h => hsl ▸ hs.beaverVNone (hp1.beaverV ▸ h)
      beaverVSome := fun h =>
        let ⟨sp, e, a, u, v, hr, he, hr0, ha, hsh, hu, hv, hoc⟩ := hs.beaverVSome (hp1.beaverV ▸ h)
        let hall := hs.allReady_of_beaverE he
        ⟨sp, e, a, u, v, hp1.req.symm ▸ hr, hp1.beaverE.symm ▸ he, hsl ▸ hr0, hb0 _ _ ha, hsl ▸ hsh,
          hu.trans (by
            have hR : c0BitR c κ sS'.hcom m = c0BitR c κ sS.hcom m :=
              hb0.getD_eq
                (hs.readyImp 0 ((allNat_eq_true_iff _ _).mp hall 0 (Nat.succ_pos κ))).2.1 _
            have hU : xorRange (fun j => c0BitMaskU c κ sS'.hcom m j 0) (mulCheckReps κ) =
                xorRange (fun j => c0BitMaskU c κ sS.hcom m j 0) (mulCheckReps κ) :=
              xorRange_congr fun j hj => hb0.getD_eq
                ((hs.readyImp j ((allNat_eq_true_iff _ _).mp hall j hj)).2.2.2
                  0 (Nat.zero_lt_succ _)) _
            rw [c0ExtractU, c0ExtractU, hR, hU]),
          hb1F _ _ hv, hsl ▸ hoc⟩
      outImp := fun h => hp1.beaverV ▸ hs.outImp (hp1.outShare ▸ h)
      delivEq := hp1.outShare ▸ hsl ▸ hs.delivEq
      abortEq := hp1.aborted ▸ hsl ▸ hs.abortEq }

theorem eff_eq_of_ext (hs : C0SessInv c κ sS sF m)
    (hreq : sS'.hyb.p1.req m = sS.hyb.p1.req m)
    (hch : sS'.hyb.p1.choice m = sS.hyb.p1.choice m)
    (hrv : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m)
    (hrd : sS'.hyb.p1.ready0 m = sS.hyb.p1.ready0 m)
    (hbe : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hb0 : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1F : OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits)
    (hot : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (sS'.ot s).ot.senderMsgs))
    (ω : C0CoinSpace c κ) :
    (∀ j, c0EffC c κ sS' sF' ω m j = c0EffC c κ sS sF ω m j) ∧
    (∀ j t, c0EffV c κ sS' sF' ω m j t = c0EffV c κ sS sF ω m j t) := by
  have hcEq : ∀ j, c0EffC c κ sS' sF' ω m j = c0EffC c κ sS sF ω m j := fun j => by
    dsimp only [c0EffC]
    by_cases hm : m < c <;> by_cases hj : j < mulCheckReps κ <;>
      simp only [hm, hj, ↓reduceDIte, hrd]
    cases hall : allNat (sS.hyb.p1.ready0 m) (mulCheckReps κ)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, hs.honestIdx_eq_of_ext hall hreq hb0 hot, hch, hbe, hreq]
      cases c0HonestIdx c κ sS m with
      | none => rfl
      | some jStar =>
        by_cases hjj : j = jStar <;> simp only [hjj, ↓reduceIte]
        cases he : sS.hyb.p1.beaverE m <;> cases hr : sS.hyb.p1.req m <;> dsimp only
        rw [hb1F.getD_eq ((hs.beaverEImp _ he).2.2 _ hr)]
  refine ⟨hcEq, fun j t => ?_⟩
  simp only [c0EffV, hrv, hreq, hcEq j]
  cases h : (sS.hyb.p1.recvV m j).isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases hr : sS.hyb.p1.req m with
  | none => rfl
  | some sp =>
    exact congrArg (·.getD t false) (c0OTOutput_eq_of_ext ((hs.recvImp j h).2.1 sp hr) hot _)

end C0SessInv

/-- Global OT invariant for `0 ∈ C ∧ 1 ∉ C`. -/
structure C0OTInv (κ : ℕ) (p1 : MulP1State) (ot : MulOTSID → FixedLenOTState) : Prop where
  msgLen : ∀ sid, (ot sid).msgLen = mulOTLen κ
  msgsLen : ∀ sid msgs, (ot sid).ot.senderMsgs = some msgs →
    msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ
  recvImp : ∀ sid, (ot sid).ot.receiverChoice.isSome = true →
    (p1.choice sid.mId sid.rep).isSome = true

theorem C0OTInv.otOutput_length {κ : ℕ} {p1 : MulP1State} {ot : MulOTSID → FixedLenOTState}
    (h : C0OTInv κ p1 ot) (sp : MulSpec) (mId j : ℕ) (ch : Bool) :
    (c0OTOutput κ ot sp mId j ch).length = mulOTLen κ := by
  dsimp only [c0OTOutput]
  cases hm : (ot ⟨sp, mId, j⟩).ot.senderMsgs with
  | none => simp
  | some msgs =>
    obtain ⟨hl0, hl1⟩ := h.msgsLen _ _ hm
    cases ch <;> simp [OTMessages.select, hl0, hl1]

/-- Support invariant for honest bank-`1` auxiliary slots. -/
@[expose] def C0Bank1Supp (c κ : ℕ) (p1 : MulP1State) (hS : HComAndState) : Prop :=
  ∀ id, c ≤ id → ((hS.hcom.bank 1).bits id).isSome = true →
    ∃ m < c, ∃ j < mulCheckReps κ, (p1.recvV m j).isSome = true ∧
      (id = slotChoiceC c κ m j ∨ ∃ t < mulOTLen κ, id = slotRecvV c κ m j t)

/-- Global invariant for the `0 ∈ C ∧ 1 ∉ C` simulation proof. -/
structure C0Inv (c κ : ℕ) (C : Finset (Fin 2)) (s : HComMulSimState × HComMulState) : Prop where
  corruptEq : s.2.corrupt = C
  hcom : SplitHComInv c (c + c * mulSlotStride κ) C s.1.hcom s.2.hcomAnd
  ot : C0OTInv κ s.1.hyb.p1 s.1.ot
  bank1Supp : C0Bank1Supp c κ s.1.hyb.p1 s.1.hcom
  sess : ∀ m, C0SessInv c κ s.1 s.2 m

namespace C0Inv

variable {c κ : ℕ} {C : Finset (Fin 2)} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

theorem init (c κ : ℕ) (C : Finset (Fin 2)) :
    C0Inv c κ C (HComMulSimState.init c κ, HComMulState.init c C) where
  corruptEq := rfl
  hcom := SplitHComInv.init (Nat.le_add_right _ _) C
  ot := ⟨fun _ => rfl, fun _ _ h => by simp [HComMulSimState.init] at h,
    fun _ h => by simp [HComMulSimState.init] at h⟩
  bank1Supp _ _ h := by simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h
  sess := C0SessInv.init c κ C

theorem toMulOutAgree (h : C0Inv c κ C (sS, sF)) (h0 : (0 : Fin 2) ∈ C) :
    MulOutAgree c C sS sF where
  out0 hn := (hn h0).elim
  out1 _ m :=
    ⟨(h.sess m).delivEq,
      fun ho => by
        rcases (h.sess m).beaverVSome ((h.sess m).outImp ho) with
          ⟨_, _, _, _, _, _, _, _, _, hsh, _⟩
        simp [show (sF.mulSlots m).shares = _ from hsh],
      fun _ _ => (h.sess m).abortEq⟩

theorem eff_eq_of_ext (h : C0Inv c κ C (sS, sF))
    (hreq : sS'.hyb.p1.req = sS.hyb.p1.req)
    (hch : sS'.hyb.p1.choice = sS.hyb.p1.choice)
    (hrv : sS'.hyb.p1.recvV = sS.hyb.p1.recvV)
    (hrd : sS'.hyb.p1.ready0 = sS.hyb.p1.ready0)
    (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hb0 : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1F : OptExt (sF.hcomAnd.hcom.bank 1).bits (sF'.hcomAnd.hcom.bank 1).bits)
    (hot : OptExt (fun s => (sS.ot s).ot.senderMsgs) (fun s => (sS'.ot s).ot.senderMsgs))
    (ω : C0CoinSpace c κ) :
    c0Eff c κ sS' sF' ω = c0Eff c κ sS sF ω := by
  ext m j t <;> first
    | rfl
    | exact ((h.sess m).eff_eq_of_ext (congrFun hreq m) (congrFun hch m) (congrFun hrv m)
        (congrFun hrd m) (congrFun hbe m) hb0 hb1F hot ω).1 j
    | exact ((h.sess m).eff_eq_of_ext (congrFun hreq m) (congrFun hch m) (congrFun hrv m)
        (congrFun hrd m) (congrFun hbe m) hb0 hb1F hot ω).2 j t

theorem abort1 (h : C0Inv c κ C (sS, sF)) (mId : ℕ) :
    C0Inv c κ C
      ({ sS with hyb := { sS.hyb with p1 :=
          { sS.hyb.p1 with aborted := Function.update sS.hyb.p1.aborted mId true } } },
       sF.markAbort mId 1) where
  corruptEq := h.corruptEq
  hcom := h.hcom
  ot := ⟨h.ot.msgLen, h.ot.msgsLen, h.ot.recvImp⟩
  bank1Supp := h.bank1Supp
  sess m := by
    by_cases hm : m = mId
    · subst hm
      exact { h.sess m with
        req1Bounds := by
          simpa [HComMulState.markAbort, HComMulState.setMul] using (h.sess m).req1Bounds
        reqSim := by simpa [HComMulState.markAbort, HComMulState.setMul] using (h.sess m).reqSim
        beaverVNone := by
          simpa [HComMulState.markAbort, HComMulState.setMul] using (h.sess m).beaverVNone
        beaverVSome := by
          simpa [HComMulState.markAbort, HComMulState.setMul] using (h.sess m).beaverVSome
        delivEq := by simpa [HComMulState.markAbort, HComMulState.setMul] using (h.sess m).delivEq
        abortEq := by simp [HComMulState.markAbort, HComMulState.setMul] }
    · exact (h.sess m).frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Function.update_of_ne hm _ _⟩ (by simp [HComMulState.markAbort, HComMulState.setMul, hm])
        (OptExt.refl _) (OptExt.refl _) (OptExt.refl _) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

end C0Inv

/-! ### Error budget -/

/-- Remaining bad-event count for a single session `m` (`≤ 1 + K = κ + 2`). -/
@[expose] def c0SessBudget (κ : ℕ) (p1 : MulP1State) (m : ℕ) : ℕ :=
  (if allNat (p1.ready0 m) (mulCheckReps κ) then 0 else 1) +
    ∑ j : Fin (mulCheckReps κ), if (p1.chal1 m j.val).isNone then 1 else 0

/-- Total remaining bad-event count across all `m < c`. -/
@[expose] def c0BudgetCount (c κ : ℕ) (p1 : MulP1State) : ℕ :=
  ∑ m : Fin c, c0SessBudget κ p1 m.val

/-- Statistical error budget for `0 ∈ C ∧ 1 ∉ C`. -/
@[expose] noncomputable def c0Budget (c κ : ℕ) (s : HComMulSimState × HComMulState) : ℝ≥0∞ :=
  (c0BudgetCount c κ s.1.hyb.p1 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ

theorem c0Budget_init_le (c κ : ℕ) (s : HComMulSimState × HComMulState) :
    c0Budget c κ s ≤ (c : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  have hcnt : c0BudgetCount c κ s.1.hyb.p1 ≤ c * (κ + 2) :=
    (Finset.sum_le_sum (g := fun _ : Fin c => 1 + mulCheckReps κ) fun m _ =>
      Nat.add_le_add (by split_ifs <;> omega)
        ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> omega).trans_eq
          (by simp))).trans_eq
      (by
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mulCheckReps]
        ring)
  rw [c0Budget, mulCheckReps, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) zero_le

theorem c0Budget_congr {c κ : ℕ} {s s' : HComMulSimState × HComMulState}
    (hrd : ∀ m < c, allNat (s'.1.hyb.p1.ready0 m) (mulCheckReps κ) =
      allNat (s.1.hyb.p1.ready0 m) (mulCheckReps κ))
    (hc1 : s'.1.hyb.p1.chal1 = s.1.hyb.p1.chal1) :
    c0Budget c κ s' = c0Budget c κ s := by
  dsimp only [c0Budget, c0BudgetCount, c0SessBudget]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by rw [hrd m.val m.isLt, hc1]

private theorem c0Budget_of_sess_drop {c κ mId : ℕ} (hm : mId < c)
    {s s' : HComMulSimState × HComMulState}
    (hself : c0SessBudget κ s'.1.hyb.p1 mId + 1 = c0SessBudget κ s.1.hyb.p1 mId)
    (hoth : ∀ m < c, m ≠ mId → c0SessBudget κ s'.1.hyb.p1 m = c0SessBudget κ s.1.hyb.p1 m) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c0Budget c κ s' ≤ c0Budget c κ s :=
  (hComMulBudget_drop_of_sess hm hself hoth).le

theorem c0Budget_barrier_drop {c κ mId : ℕ} (hm : mId < c) {s s' : HComMulSimState × HComMulState}
    (hold : allNat (s.1.hyb.p1.ready0 mId) (mulCheckReps κ) = false)
    (hnew : allNat (s'.1.hyb.p1.ready0 mId) (mulCheckReps κ) = true)
    (hoth : ∀ m, m ≠ mId → s'.1.hyb.p1.ready0 m = s.1.hyb.p1.ready0 m)
    (hc1 : s'.1.hyb.p1.chal1 = s.1.hyb.p1.chal1) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c0Budget c κ s' ≤ c0Budget c κ s :=
  c0Budget_of_sess_drop hm
    (by
      simp only [c0SessBudget, hold, hnew, hc1, Bool.false_eq_true, ↓reduceIte]
      omega)
    (fun m _ hne => by simp only [c0SessBudget, hoth m hne, hc1])

theorem c0Budget_chal1_drop {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {s s' : HComMulSimState × HComMulState} (es : List Bool)
    (hrd : s'.1.hyb.p1.ready0 = s.1.hyb.p1.ready0)
    (hold : s.1.hyb.p1.chal1 mId j = none)
    (hnew : s'.1.hyb.p1.chal1 = Function.update s.1.hyb.p1.chal1 mId
      (Function.update (s.1.hyb.p1.chal1 mId) j (some es))) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c0Budget c κ s' ≤ c0Budget c κ s :=
  c0Budget_of_sess_drop hm
    (by
      simp only [c0SessBudget, hrd, hnew, Function.update_self]
      have h := hComMulChalBudget_update_some hj hold es
      omega)
    (fun m _ hne => by simp only [c0SessBudget, hrd, hnew, Function.update_of_ne hne])

/-! ### `populateP1Choices` and `checkRecvPure` specifications -/

/-- Specification of `populateP1Choices` after processing `n ≤ K` sub-sessions. -/
structure PopSpec (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTSID → FixedLenOTState) (n : ℕ) (p1 : MulP1State) (h : HComAndState)
    (p1' : MulP1State) (h' : HComAndState) : Prop where
  p1Fields : p1' = { p1 with choice := p1'.choice, recvV := p1'.recvV }
  chOtherM : ∀ m, m ≠ mId → p1'.choice m = p1.choice m
  rvOtherM : ∀ m, m ≠ mId → p1'.recvV m = p1.recvV m
  chSelfLt : ∀ k < n, p1'.choice mId k = some (cs.getD k false)
  chSelfGe : ∀ k, n ≤ k → p1'.choice mId k = p1.choice mId k
  rvSelfLt : ∀ k < n, p1'.recvV mId k = some (c0OTOutput κ ot sp mId k (cs.getD k false))
  rvSelfGe : ∀ k, n ≤ k → p1'.recvV mId k = p1.recvV mId k
  bank0Eq : h'.hcom.bank 0 = h.hcom.bank 0
  bitCLt : ∀ k < n, (h'.hcom.bank 1).bits (slotChoiceC c κ mId k) = some (cs.getD k false)
  bitVLt : ∀ k < n, ∀ t < mulOTLen κ, (h'.hcom.bank 1).bits (slotRecvV c κ mId k t) =
    some ((c0OTOutput κ ot sp mId k (cs.getD k false)).getD t false)
  bitOther : ∀ id, (∀ k < n, id ≠ slotChoiceC c κ mId k ∧
      ∀ t < mulOTLen κ, id ≠ slotRecvV c κ mId k t) →
    (h'.hcom.bank 1).bits id = (h.hcom.bank 1).bits id

theorem populateP1Choices_spec (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTSID → FixedLenOTState) (p1 : MulP1State) (h : HComAndState) :
    ∀ n, n ≤ mulCheckReps κ →
      let r := populateP1Choices c κ mId sp cs ot n (p1, h)
      PopSpec c κ mId sp cs ot n p1 h r.1 r.2
  | 0, _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hk => by omega, fun _ _ => rfl,
      fun _ hk => by omega, fun _ _ => rfl, rfl, fun _ hk => by omega, fun _ hk => by omega,
      fun _ _ => rfl⟩
  | n + 1, hn => by
    have ih := populateP1Choices_spec c κ mId sp cs ot p1 h n (Nat.le_of_succ_le hn)
    set r := populateP1Choices c κ mId sp cs ot n (p1, h)
    set vs := c0OTOutput κ ot sp mId n (cs.getD n false)
    set h1 := r.2.setBit 1 (slotChoiceC c κ mId n) (cs.getD n false)
    change PopSpec c κ mId sp cs ot (n + 1) p1 h
      { r.1 with
        choice := Function.update r.1.choice mId
          (Function.update (r.1.choice mId) n (some (cs.getD n false)))
        recvV := Function.update r.1.recvV mId (Function.update (r.1.recvV mId) n (some vs)) }
      (setBitsList h1 1 (slotRecvV c κ mId n) vs (mulOTLen κ))
    obtain ⟨hfOth, hfNe, hfVal⟩ :=
      setBitsList_frame 1 (slotRecvV c κ mId n) vs (mulOTLen κ) h1
    refine
      { p1Fields := by
          cases p1
          cases hr1 : r.1
          cases hr1 ▸ ih.p1Fields
          rfl
        chOtherM := fun m hm => (Function.update_of_ne hm _ _).trans (ih.chOtherM m hm)
        rvOtherM := fun m hm => (Function.update_of_ne hm _ _).trans (ih.rvOtherM m hm)
        chSelfLt := fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl <;>
            simp [*, Nat.ne_of_lt, ih.chSelfLt]
        chSelfGe := fun k hk => by simp [Nat.ne_of_gt hk, ih.chSelfGe k (Nat.le_of_succ_le hk)]
        rvSelfLt := fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl <;>
            simp [vs, *, Nat.ne_of_lt, ih.rvSelfLt]
        rvSelfGe := fun k hk => by simp [Nat.ne_of_gt hk, ih.rvSelfGe k (Nat.le_of_succ_le hk)]
        bank0Eq := (hfOth 0 (by decide)).trans ((setBit_bank_other r.2 1 _ _).trans ih.bank0Eq)
        bitCLt := fun k hk => by
          rw [hfNe _ (fun t ht => slotChoiceC_ne_slotRecvV (by omega) hn ht), setBit_bank_self]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
          · simpa [show slotChoiceC c κ mId k ≠ slotChoiceC c κ mId n from fun he =>
              Nat.ne_of_lt h' (slotChoiceC_inj (by omega) hn he).2] using ih.bitCLt k h'
          · exact Function.update_self _ _ _
        bitVLt := fun k hk t ht => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
          · rw [hfNe _ (fun t' ht' he =>
              Nat.ne_of_lt h' (slotRecvV_inj (by omega) ht hn ht' he).2.1), setBit_bank_self]
            dsimp only
            rw [Function.update_of_ne (slotChoiceC_ne_slotRecvV hn (Nat.lt_trans h' hn) ht).symm]
            exact ih.bitVLt k h' t ht
          · exact hfVal (fun a _ b _ he => by
              dsimp only [slotRecvV] at he
              omega) t ht
        bitOther := fun id hid => by
          rw [hfNe id (hid n (Nat.lt_succ_self n)).2, setBit_bank_self]
          simp [(hid n (Nat.lt_succ_self n)).1,
            ih.bitOther id fun k hk => hid k (Nat.lt_succ_of_lt hk)] }

theorem populateP1Choices_splitHCom {c extCap κ mId : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sp : MulSpec) (cs : List Bool) (ot : MulOTSID → FixedLenOTState)
    (hF : HComAndState) (aux : Fin 2 → ℕ → Bool) (p1 : MulP1State) (hS : HComAndState)
    (hInv : SplitHComInv c extCap C hS hF) :
    ∀ n, (∀ k < n, ((hS.hcom.bank 1).bits (slotChoiceC c κ mId k)).isSome = true ∧
        ∀ t < mulOTLen κ, ((hS.hcom.bank 1).bits (slotRecvV c κ mId k t)).isSome = true) →
      let hS' := (populateP1Choices c κ mId sp cs ot n (p1, hS)).2
      SplitHComInv c extCap C hS' hF ∧
      splitHCom c extCap C hS' hF aux = splitHCom c extCap C hS hF aux ∧
      (∀ id, ((hS.hcom.bank 1).bits id).isSome = true → ((hS'.hcom.bank 1).bits id).isSome = true)
  | 0, _ => ⟨hInv, rfl, fun _ h => h⟩
  | n + 1, hs => by
    obtain ⟨hi, heq, hmono⟩ := populateP1Choices_splitHCom h1 sp cs ot hF aux p1 hS hInv n
      fun k hk => hs k (Nat.lt_succ_of_lt hk)
    obtain ⟨hc, hv⟩ := hs n (Nat.lt_succ_self n)
    dsimp only [populateP1Choices]
    set hMid := (populateP1Choices c κ mId sp cs ot n (p1, hS)).2.setBit 1
      (slotChoiceC c κ mId n) (cs.getD n false)
    have hMidSome id (hid : ((hS.hcom.bank 1).bits id).isSome = true) :
        ((hMid.hcom.bank 1).bits id).isSome = true := by
      by_cases he : id = slotChoiceC c κ mId n <;> simp [hMid, setBit_bank_self, he, hmono id hid]
    refine ⟨SplitHComInv.setBitsListS_honest h1 _ _ _ (hi.setBitS_honest h1 _ _),
      by rw [splitHCom_setBitsList_of_isSome aux h1 _ _ _ hMid (fun t ht => hMidSome _ (hv t ht)),
          splitHCom_setBit_aux_of_isSome aux h1 _ (hmono _ hc), heq], fun id hid => ?_⟩
    by_cases hex : ∃ t < mulOTLen κ, id = slotRecvV c κ mId n t
    · rcases hex with ⟨t, ht, rfl⟩
      exact (setBitsList_frame 1 (slotRecvV c κ mId n) _ (mulOTLen κ) hMid).2.2
        (fun a _ b _ he => by
          dsimp only [slotRecvV] at he
          omega) t ht ▸ rfl
    · push Not at hex
      exact (setBitsList_frame 1 (slotRecvV c κ mId n) _ (mulOTLen κ) hMid).2.1 id hex ▸
        hMidSome id hid

/-- If both `(vs₁, ch₁)` and `(vs₂, ch₂)` produce the exact same check bit at every opened `t < n`,
`checkRecvPure` returns the same result. -/
theorem checkRecvPure_congr_expect {linY linA : ℕ → Bool → List ℕ} {vShift : ℕ}
    {es vs₁ vs₂ : List Bool} {ch₁ ch₂ : Bool} {h : HComAndState} :
    ∀ n, (∀ t < n, ∀ y, (h.hcom.bank 0).opened (linY t (es.getD t false)) = some y →
        ((vs₁.getD (vShift + t + 1) false ^^ (es.getD t false && vs₁.getD 0 false)) ^^
          (y && ch₁)) =
        ((vs₂.getD (vShift + t + 1) false ^^ (es.getD t false && vs₂.getD 0 false)) ^^
          (y && ch₂))) →
      checkRecvPure linY linA vShift es vs₁ ch₁ n h =
        checkRecvPure linY linA vShift es vs₂ ch₂ n h
  | 0, _ => rfl
  | n + 1, heq => by
    dsimp only [checkRecvPure]
    rw [checkRecvPure_congr_expect n (fun t ht => heq t (Nat.lt_succ_of_lt ht))]
    cases checkRecvPure linY linA vShift es vs₂ ch₂ n h with
    | waiting | failed => rfl
    | passed _ =>
      dsimp only
      cases hy : (h.stepInput 1 (.queryOpen (linY n (es.getD n false)))).1 <;>
        cases (h.stepInput 1 (.queryOpen (linA n (es.getD n false)))).1
      · rfl
      · next oa => cases oa <;> rfl
      · next oy => cases oy <;> rfl
      · next oy oa =>
        cases oy <;> cases oa <;> try rfl
        dsimp only
        rw [heq n (Nat.lt_succ_self n) _ (queryOpen_eq_openedLin_imp hy)]

/-- Extract the opened `(y_t, a_t)` equations from a passing `checkRecvPure` run. -/
theorem checkRecvPure_passed_imp {linY linA : ℕ → Bool → List ℕ} {vShift : ℕ}
    {es vs : List Bool} {ch : Bool} {h : HComAndState} :
    ∀ {n : ℕ} {ys : List Bool},
      checkRecvPure linY linA vShift es vs ch n h = .passed ys →
      ys.length = n ∧ ∀ t < n, ∃ a,
        (h.hcom.bank 0).opened (linY t (es.getD t false)) = some (ys.getD t false) ∧
        (h.hcom.bank 0).opened (linA t (es.getD t false)) = some a ∧
        a = ((vs.getD (vShift + t + 1) false ^^ (es.getD t false && vs.getD 0 false)) ^^
          (ys.getD t false && ch))
  | 0, ys, hp => by
    cases hp
    exact ⟨rfl, fun _ h => by omega⟩
  | n + 1, ys, hp => by
    dsimp only [checkRecvPure] at hp
    cases hprev : checkRecvPure linY linA vShift es vs ch n h <;> rw [hprev] at hp
    case waiting | failed => cases hp
    case passed ys' =>
      obtain ⟨hlen, hih⟩ := checkRecvPure_passed_imp hprev
      rcases queryOpen_cases h 1 (linY n (es.getD n false)) with hy | hy | ⟨y, hy⟩ <;>
        rcases queryOpen_cases h 1 (linA n (es.getD n false)) with ha | ha | ⟨a, ha⟩ <;>
        simp only [hy, ha] at hp
      all_goals try cases hp
      split_ifs at hp with heq
      cases hp
      refine ⟨by simp [hlen], fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · rw [show (ys' ++ [y]).getD t false = ys'.getD t false by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]]
        exact hih t hlt
      · rw [show (ys' ++ [y]).getD t false = y by simp [List.getD_eq_getElem?_getD, hlen]]
        exact ⟨a, queryOpen_eq_openedLin_imp hy, queryOpen_eq_openedLin_imp ha, beq_iff_eq.mp heq⟩

end Cslib.Crypto.Protocols.UC
