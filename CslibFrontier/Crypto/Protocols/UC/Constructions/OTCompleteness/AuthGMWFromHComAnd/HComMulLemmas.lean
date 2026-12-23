/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Languages.Probabilistic.Oracle.Lens
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared `HComAndState` and `unifBool` Resampling Lemmas for `hComMulSim`

This module collects the reusable probability and state-transition lemmas shared across the
both-honest, corrupt-party-`0`, and corrupt-party-`1` simulation proofs for `hComMulProtocol`:

* `UC`-specific `unifBool` resampling/exposition wrappers over `Cslib.StateLens`
  (`uniform_resample_unifBool`, `uniform_expose_xor_unifBool`), and 5-coordinate OT coin packings
  (`C1SubCoins`, `packSubCoins`, `resample_subCoins`).
* `xorOther`, `xorOther_update_self`, `xorRange_eq_xor_xorOther`: `xorRange` algebraic helpers.
* Pure `HComAndState` and loop lemmas (`pollCommitsPure_congr`, `setOpenedPairLoop_bits_other`,
  `setOpenedB2Loop_bits_other`, `openCheckPairPure_eq_setOpenedPairLoop`,
  `openB2Pure_eq_setOpenedB2Loop`, `verifyB2Pure_eq_verifyB2SimPure`).
* Auxiliary slot decoders (`decodeAuxBit0`, `decodeAuxBit1`) and their round-trip equations.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### `unifBool` resampling and lazy-coin exposition along a `StateLens` -/

/-- Resampling a single boolean coordinate with `unifBool.eval`. -/
theorem uniform_resample_unifBool {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    (L : StateLens Ω Bool) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω => unifBool.eval.bind (fun b => k (L.set ω b))) =
      (PMF.uniformOfFintype Ω).bind k := by
  rw [eval_unifBool]
  exact L.uniform_bind_set k

/-- Exposing a single boolean coordinate XORed with an independent mask as `unifBool.eval`. -/
theorem uniform_expose_xor_unifBool {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    (L : StateLens Ω Bool) (mask : Ω → Bool) (hmask : ∀ ω x, mask (L.set ω x) = mask ω)
    (k : Bool → Ω → PMF β) (hk : ∀ b ω x, k b (L.set ω x) = k b ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (L.get ω ^^ mask ω) ω) =
      unifBool.eval.bind fun b => (PMF.uniformOfFintype Ω).bind fun ω => k b ω := by
  rw [eval_unifBool]
  refine L.uniform_expose _ (fun ω => Function.Involutive.bijective fun a => ?_) k hk
  simp only [L.get_set, hmask, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### `xorRange` update helper -/

/-- Updating a single coordinate `j₀ < K` of `xorRange` shifts the XOR by `b ^^ f j₀`. -/
private theorem xorRange_update (f : ℕ → Bool) {j₀ K : ℕ} (hj : j₀ < K) (b : Bool) :
    xorRange (Function.update f j₀ b) K = ((b ^^ f j₀) ^^ xorRange f K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · simp only [xorRange, Function.update_of_ne (Nat.ne_of_gt hlt), ih hlt, Bool.xor_assoc]
    · rw [xorRange, xorRange, xorRange_congr fun j hj' =>
        Function.update_of_ne (Nat.ne_of_lt hj') b f, Function.update_self]
      cases b <;> cases f j₀ <;> cases xorRange f j₀ <;> rfl

/-! ### `HComAndState` and pure-loop equivalence lemmas -/

theorem allCommitted_eq_true_iff (s : HComState) (ids : List ℕ) :
    s.allCommitted ids = true ↔ ∀ id ∈ ids, (s.bits id).isSome = true := by
  simp [HComState.allCommitted]

theorem setBit_bank_other (h : HComAndState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    ((h.setBit sender id b).hcom.bank (1 - sender)) = h.hcom.bank (1 - sender) := by
  have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
  simp [HComAndState.setBit, hne]

theorem setBit_bank_self (h : HComAndState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    ((h.setBit sender id b).hcom.bank sender) =
      { h.hcom.bank sender with
        bits := Function.update (h.hcom.bank sender).bits id (some b) } := by
  simp [HComAndState.setBit]

theorem setOpened_bank_other (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (val : Bool) :
    ((h.setOpened sender ids val).hcom.bank (1 - sender)) = h.hcom.bank (1 - sender) := by
  have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
  simp [HComAndState.setOpened, hne]

theorem setOpened_bank_self (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (val : Bool) :
    ((h.setOpened sender ids val).hcom.bank sender) =
      { h.hcom.bank sender with
        opened := Function.update (h.hcom.bank sender).opened ids (some val) } := by
  simp [HComAndState.setOpened]

/-- Updating `opened` via `setOpened` leaves `bits` unchanged on both banks. -/
theorem setOpened_bits (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (v : Bool) (q : Fin 2) :
    ((h.setOpened sender ids v).hcom.bank q).bits = (h.hcom.bank q).bits := by
  by_cases hq : q = sender <;> simp [HComAndState.setOpened, hq]

/-- `setOpened` leaves other opening lists (or banks) unchanged. -/
theorem setOpened_opened_of_ne {h : HComAndState} {sender i : Fin 2} {ids₀ ids : List ℕ} {v : Bool}
    (hne : i = sender → ids ≠ ids₀) :
    ((h.setOpened sender ids₀ v).hcom.bank i).opened ids = (h.hcom.bank i).opened ids := by
  by_cases hi : i = sender
  · subst hi
    simp [HComAndState.setOpened, Function.update_of_ne (hne rfl)]
  · simp [HComAndState.setOpened, Function.update_of_ne hi]

/-- Single `commit` input leaves `opened` unchanged on both banks. -/
theorem commit_opened (h : HComAndState) (i : Fin 2) (id : ℕ) (b : Bool) (q : Fin 2) :
    ((h.stepInput i (.commit id b)).2.hcom.bank q).opened = (h.hcom.bank q).opened := by
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
  split_ifs <;> by_cases hq : q = i <;> simp [hq]

/-- Exhaustive three-way case split on the reply of `queryOpen`. -/
theorem queryOpen_cases (h : HComAndState) (i : Fin 2) (ids : List ℕ) :
    (h.stepInput i (.queryOpen ids)).1 = none ∨ (h.stepInput i (.queryOpen ids)).1 = some .aborted ∨
      ∃ v, (h.stepInput i (.queryOpen ids)).1 = some (.openedLin ids v) := by
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  cases (h.hcom.bank (1 - i)).openDelivered ids <;>
    cases (h.hcom.bank (1 - i)).opened ids <;>
    cases (h.hcom.bank (1 - i)).aborted <;> simp [HComOutput.toAnd]

theorem pollCommitsPure_eq_true_iff (party : Fin 2) (slotFn : ℕ → ℕ) (n : ℕ) (h : HComAndState) :
    pollCommitsPure party slotFn n h = true ↔
      ∀ k < n, (h.stepInput party (.queryCommit (slotFn k))).1 =
        some (.committed (slotFn k)) := by
  induction n with
  | zero => simp [pollCommitsPure]
  | succ n ih =>
    cases hp : pollCommitsPure party slotFn n h
    · simp only [pollCommitsPure, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun hall =>
        Bool.false_ne_true (hp.symm.trans (ih.mpr fun k hk => hall k (Nat.lt_succ_of_lt hk)))
    · simp only [pollCommitsPure, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact ⟨fun hn k hk =>
          Nat.lt_succ_iff_lt_or_eq.mp hk |>.elim (ih.mp hp k) (· ▸ hn),
        fun hall => hall n (Nat.lt_succ_self n)⟩

/-- `pollCommitsPure` depends only on `comDelivered` at the polled slots, independent of
`aborted`. -/
theorem pollCommitsPure_congr {party : Fin 2} {slotFn : ℕ → ℕ} {n : ℕ}
    {h₁ h₂ : HComAndState}
    (hc : ∀ k < n, (h₁.hcom.bank (1 - party)).comDelivered (slotFn k) =
      (h₂.hcom.bank (1 - party)).comDelivered (slotFn k)) :
    pollCommitsPure party slotFn n h₁ = pollCommitsPure party slotFn n h₂ := by
  have hbeq (h : HComAndState) (id : ℕ) :
      ((h.stepInput party (.queryCommit id)).1 == some (.committed id)) =
        (h.hcom.bank (1 - party)).comDelivered id := by
    cases hcd : (h.hcom.bank (1 - party)).comDelivered id <;>
      cases hab : (h.hcom.bank (1 - party)).aborted <;>
      simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        HComOutput.toAnd, hcd, hab]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pollCommitsPure, ih fun k hk => hc k (Nat.lt_succ_of_lt hk),
      hbeq h₁, hbeq h₂, hc n (Nat.lt_succ_self n)]

theorem stepInput_openLin_eq_setOpened {h : HComAndState} {sender : Fin 2} {ids : List ℕ}
    {val : Bool} (hcom : (h.hcom.bank sender).allCommitted ids = true)
    (hxor : xorBits (h.hcom.bank sender).bits ids = val) :
    (h.stepInput sender (.openLin ids)).2 = h.setOpened sender ids val := by
  simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    HComAndState.setOpened, ↓reduceIte, hcom, hxor]

/-- `setOpenedPairLoop` preserves `bits` at both banks and bank `1` entirely. -/
theorem setOpenedPairLoop_bits_other (linY linA : ℕ → Bool → List ℕ) (es ys as : List Bool) :
    ∀ (n : ℕ) (h : HComAndState),
      (∀ q, ((setOpenedPairLoop linY linA es ys as n h).hcom.bank q).bits =
        (h.hcom.bank q).bits) ∧
      ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 1) = (h.hcom.bank 1)
  | 0, _ => ⟨fun _ => rfl, rfl⟩
  | n + 1, h =>
    let ⟨hb, h1⟩ := setOpenedPairLoop_bits_other linY linA es ys as n h
    ⟨fun q => by fin_cases q <;> simp [setOpenedPairLoop, HComAndState.setOpened, hb],
      by simp [setOpenedPairLoop, HComAndState.setOpened, h1]⟩

/-- `setOpenedB2Loop` preserves `bits` at both banks and bank `0` entirely. -/
theorem setOpenedB2Loop_bits_other (c κ mId j : ℕ) (es ys as : List Bool) :
    ∀ (n : ℕ) (h : HComAndState),
      (∀ q, ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank q).bits = (h.hcom.bank q).bits) ∧
      ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 0) = (h.hcom.bank 0)
  | 0, _ => ⟨fun _ => rfl, rfl⟩
  | n + 1, h =>
    let ⟨hb, h0⟩ := setOpenedB2Loop_bits_other c κ mId j es ys as n h
    ⟨fun q => by fin_cases q <;> simp [setOpenedB2Loop, HComAndState.setOpened, hb],
      by simp [setOpenedB2Loop, HComAndState.setOpened, h0]⟩

private theorem ne_of_mem_lt_of_all_ge {c x : ℕ} {l₁ l₂ : List ℕ} (hx : x ∈ l₁) (hlt : x < c)
    (hge : ∀ y ∈ l₂, c ≤ y) : l₁ ≠ l₂ := fun heq =>
  Nat.not_le_of_lt hlt (hge x (heq ▸ hx))

/-- `setOpenedPairLoop` preserves `opened ids` whenever `ids` contains a user slot `< c`. -/
theorem setOpenedPairLoop_opened_of_has_user {c : ℕ} {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {ids : List ℕ} {x : ℕ} (hx : x ∈ ids) (hlt : x < c)
    (hY : ∀ t e y, y ∈ linY t e → c ≤ y) (hA : ∀ t e y, y ∈ linA t e → c ≤ y) :
    ∀ n h i, ((setOpenedPairLoop linY linA es ys as n h).hcom.bank i).opened ids =
      (h.hcom.bank i).opened ids
  | 0, _, _ => rfl
  | k + 1, h, i => by
    dsimp only [setOpenedPairLoop]
    rw [setOpened_opened_of_ne fun _ => ne_of_mem_lt_of_all_ge hx hlt (hA k _),
      setOpened_opened_of_ne fun _ => ne_of_mem_lt_of_all_ge hx hlt (hY k _)]
    exact setOpenedPairLoop_opened_of_has_user hx hlt hY hA k h i

/-- `setOpenedB2Loop` preserves `opened ids` whenever `ids` contains a user slot `< c`. -/
theorem setOpenedB2Loop_opened_of_has_user {c κ mId j : ℕ} {es ys as : List Bool}
    {ids : List ℕ} {x : ℕ} (hx : x ∈ ids) (hlt : x < c) :
    ∀ n h i, ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank i).opened ids =
      (h.hcom.bank i).opened ids
  | 0, _, _ => rfl
  | k + 1, h, i => by
    dsimp only [setOpenedB2Loop]
    rw [setOpened_opened_of_ne fun _ => ne_of_mem_lt_of_all_ge hx hlt fun y hy => by
      dsimp only [linB2] at hy
      split_ifs at hy <;> grind [c_le_slotRecvV, c_le_slotChoiceC]]
    exact setOpenedB2Loop_opened_of_has_user hx hlt k h i

private theorem stepInput_openLin_of_bits_eq {h h' : HComAndState} {sender : Fin 2}
    {ids : List ℕ} {val : Bool} (hbits : (h'.hcom.bank sender).bits = (h.hcom.bank sender).bits)
    (hcom : (h.hcom.bank sender).allCommitted ids = true)
    (hxor : xorBits (h.hcom.bank sender).bits ids = val) :
    (h'.stepInput sender (.openLin ids)).2 = h'.setOpened sender ids val :=
  stepInput_openLin_eq_setOpened (by simpa [HComState.allCommitted, hbits] using hcom)
    (hbits ▸ hxor)

theorem openCheckPairPure_eq_setOpenedPairLoop {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {n : ℕ} {h : HComAndState}
    (hcY : ∀ k < n, (h.hcom.bank 0).allCommitted (linY k (es.getD k false)) = true)
    (hcA : ∀ k < n, (h.hcom.bank 0).allCommitted (linA k (es.getD k false)) = true)
    (hxY : ∀ k < n, xorBits (h.hcom.bank 0).bits (linY k (es.getD k false)) = ys.getD k false)
    (hxA : ∀ k < n, xorBits (h.hcom.bank 0).bits (linA k (es.getD k false)) = as.getD k false) :
    openCheckPairPure linY linA es n h = setOpenedPairLoop linY linA es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hbits := (setOpenedPairLoop_bits_other linY linA es ys as n h).1 0
    dsimp only [openCheckPairPure, setOpenedPairLoop]
    rw [ih (fun k hk => hcY k (Nat.lt_succ_of_lt hk)) (fun k hk => hcA k (Nat.lt_succ_of_lt hk))
        (fun k hk => hxY k (Nat.lt_succ_of_lt hk)) (fun k hk => hxA k (Nat.lt_succ_of_lt hk)),
      stepInput_openLin_of_bits_eq hbits (hcY n (Nat.lt_succ_self n)) (hxY n (Nat.lt_succ_self n)),
      stepInput_openLin_of_bits_eq (by simp [setOpened_bank_self, hbits])
        (hcA n (Nat.lt_succ_self n)) (hxA n (Nat.lt_succ_self n))]

theorem openB2Pure_eq_setOpenedB2Loop {c κ mId j : ℕ} {es ys as : List Bool} {n : ℕ}
    {h : HComAndState}
    (hc : ∀ k < n, (h.hcom.bank 1).allCommitted
      (linB2 c κ mId j k (es.getD k false) (ys.getD k false)) = true)
    (hx : ∀ k < n, xorBits (h.hcom.bank 1).bits
      (linB2 c κ mId j k (es.getD k false) (ys.getD k false)) = as.getD k false) :
    openB2Pure c κ mId j es ys n h = setOpenedB2Loop c κ mId j es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [openB2Pure, setOpenedB2Loop]
    rw [ih (fun k hk => hc k (Nat.lt_succ_of_lt hk)) (fun k hk => hx k (Nat.lt_succ_of_lt hk))]
    exact stepInput_openLin_of_bits_eq (setOpenedB2Loop_bits_other c κ mId j es ys as n h |>.1 1)
      (hc n (Nat.lt_succ_self n)) (hx n (Nat.lt_succ_self n))

theorem verifyB2Pure_eq_verifyB2SimPure {c κ mId j : ℕ} {R : Bool}
    {rMasks uMasks es ys as : List Bool} {n : ℕ} {h : HComAndState}
    (hy : ∀ k < n, (rMasks.getD (mulCheckReps κ + k) false ^^ (es.getD k false && R)) =
      ys.getD k false)
    (ha : ∀ k < n, (uMasks.getD (mulCheckReps κ + k + 1) false ^^
      (es.getD k false && uMasks.getD 0 false)) = as.getD k false) :
    verifyB2Pure c κ mId j R rMasks uMasks es n h = verifyB2SimPure c κ mId j es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [verifyB2Pure, verifyB2SimPure]
    rw [ih (fun k hk => hy k (Nat.lt_succ_of_lt hk)) (fun k hk => ha k (Nat.lt_succ_of_lt hk))]
    cases verifyB2SimPure c κ mId j es ys as n h with
    | waiting | failed => rfl
    | passed _ =>
      dsimp only
      rw [hy n (Nat.lt_succ_self n), ha n (Nat.lt_succ_self n)]
      rfl

/-! ### `xorOther` and auxiliary-slot bit decoders -/

/-- XOR of `f : Fin K → Bool` over all indices `j ≠ j₀`. -/
@[expose] def xorOther {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) : Bool :=
  xorRange (fun k => if h : k < K ∧ k ≠ j₀.val then f ⟨k, h.1⟩ else false) K

theorem xorOther_update_self {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) (b : Bool) :
    xorOther j₀ (Function.update f j₀ b) = xorOther j₀ f :=
  xorRange_congr fun k _ => by
    split_ifs with h
    · exact Function.update_of_ne (fun heq : (⟨k, h.1⟩ : Fin K) = j₀ => h.2 (congrArg Fin.val heq))
        b f
    · rfl

theorem xorRange_eq_xor_xorOther {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) :
    xorRange (fun k => if h : k < K then f ⟨k, h⟩ else false) K = (f j₀ ^^ xorOther j₀ f) := by
  let g : ℕ → Bool := fun k => if h : k < K then f ⟨k, h⟩ else false
  have h0 : xorOther j₀ f = xorRange (Function.update g j₀.val false) K :=
    xorRange_congr fun k hk => by by_cases heq : k = j₀.val <;> simp [g, hk, heq]
  rw [h0, xorRange_update g j₀.isLt false]
  simp only [g, j₀.isLt, ↓reduceDIte]
  cases f j₀ <;> cases xorRange g K <;> rfl

/-- Decode a bank-`0` auxiliary slot `id ≥ c` back to its `(mId, j, t)` bit. -/
@[expose] def decodeAuxBit0 (c κ : ℕ) (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool)
    (id : ℕ) : Bool :=
  let d := id - c
  let mId := d / mulSlotStride κ
  let rem := d % mulSlotStride κ
  if rem = 0 then fR mId
  else
    let rem' := rem - 1
    let j := rem' / (2 * mulOTLen κ)
    let off := rem' % (2 * mulOTLen κ)
    if off < 2 * mulCheckReps κ then fMaskR mId j off
    else fMaskU mId j (off - 2 * mulCheckReps κ)

/-- Decode a bank-`1` auxiliary slot `id ≥ c` back to its `(mId, j, t)` bit. -/
@[expose] def decodeAuxBit1 (c κ : ℕ) (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool)
    (id : ℕ) : Bool :=
  let d := id - c
  let mId := d / mulSlotStride κ
  let rem := d % mulSlotStride κ
  if rem = 0 then false
  else
    let rem' := rem - 1
    let j := rem' / (2 * mulOTLen κ)
    let off := rem' % (2 * mulOTLen κ)
    if off = 0 then fChoiceC mId j
    else fRecvV mId j (off - 1)

private theorem stride_pos (κ : ℕ) : 0 < mulSlotStride κ := by
  dsimp only [mulSlotStride]
  omega

private theorem two_mulOTLen_pos (κ : ℕ) : 0 < 2 * mulOTLen κ := by
  dsimp only [mulOTLen, mulCheckReps]
  omega

/-- Shared stride decomposition for non-head auxiliary slot indices `id ≥ c`. -/
theorem decodeAux_slot_bounds {c κ id : ℕ} (hid : c ≤ id)
    (hr0 : (id - c) % mulSlotStride κ ≠ 0) :
    let m := (id - c) / mulSlotStride κ
    let r := (id - c) % mulSlotStride κ - 1
    let j := r / (2 * mulOTLen κ)
    let off := r % (2 * mulOTLen κ)
    j < mulCheckReps κ ∧
      id = c + m * mulSlotStride κ + 1 + j * (2 * mulOTLen κ) + off := by
  have hdiv := Nat.div_add_mod (id - c) (mulSlotStride κ)
  have hremLt : (id - c) % mulSlotStride κ < 1 + mulCheckReps κ * (2 * mulOTLen κ) :=
    Nat.mod_lt (id - c) (stride_pos κ)
  have hdiv2 := Nat.div_add_mod ((id - c) % mulSlotStride κ - 1) (2 * mulOTLen κ)
  refine ⟨(Nat.div_lt_iff_lt_mul (two_mulOTLen_pos κ)).mpr (by omega), ?_⟩
  rw [Nat.mul_comm _ (mulSlotStride κ), Nat.mul_comm _ (2 * mulOTLen κ)]
  omega

theorem decodeAuxBit0_slotR (c κ mId : ℕ) (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotR c κ mId) = fR mId := by
  simp [decodeAuxBit0, slotR, Nat.mul_div_cancel _ (stride_pos κ), Nat.mul_mod_left]

private theorem slot_block_unpack (c id mId off : ℕ) {κ j : ℕ} (hj : j < mulCheckReps κ)
    (hsub : id - c = mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + off))
    (hoff : off < 2 * mulOTLen κ) :
    (id - c) / mulSlotStride κ = mId ∧
      (id - c) % mulSlotStride κ ≠ 0 ∧
      ((id - c) % mulSlotStride κ - 1) / (2 * mulOTLen κ) = j ∧
      ((id - c) % mulSlotStride κ - 1) % (2 * mulOTLen κ) = off := by
  have hbl : 1 + j * (2 * mulOTLen κ) + off < mulSlotStride κ := by
    simpa only [Nat.add_assoc] using stride_block_lt hj hoff
  have hmod : (id - c) % mulSlotStride κ = 1 + j * (2 * mulOTLen κ) + off := by
    rw [hsub, Nat.mul_comm mId, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
  have hm1 : (id - c) % mulSlotStride κ - 1 = j * (2 * mulOTLen κ) + off := by omega
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [hsub, Nat.mul_comm mId, Nat.mul_add_div (stride_pos κ), Nat.div_eq_of_lt hbl, Nat.add_zero]
  · rw [hm1, Nat.mul_comm j, Nat.mul_add_div (two_mulOTLen_pos κ), Nat.div_eq_of_lt hoff,
      Nat.add_zero]
  · rw [hm1, Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

theorem decodeAuxBit0_slotMaskR (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < 2 * mulCheckReps κ)
    (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotMaskR c κ mId j t) = fMaskR mId j t := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_block_unpack c (slotMaskR c κ mId j t) mId t hj
    (by dsimp only [slotMaskR, slotR]
        omega)
    (by dsimp only [mulOTLen]
        omega)
  simp [decodeAuxBit0, h1, h2, h3, h4, ht]

theorem decodeAuxBit0_slotMaskU (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotMaskU c κ mId j t) = fMaskU mId j t := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    slot_block_unpack c (slotMaskU c κ mId j t) mId (2 * mulCheckReps κ + t) hj
      (by dsimp only [slotMaskU, slotR]
          omega)
      (by dsimp only [mulOTLen] at ht ⊢
          omega)
  simp [decodeAuxBit0, h1, h2, h3, h4,
    show ¬ 2 * mulCheckReps κ + t < 2 * mulCheckReps κ by omega]

theorem decodeAuxBit1_slotChoiceC (c κ mId : ℕ) {j : ℕ} (hj : j < mulCheckReps κ)
    (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit1 c κ fChoiceC fRecvV (slotChoiceC c κ mId j) = fChoiceC mId j := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_block_unpack c (slotChoiceC c κ mId j) mId 0 hj
    (by dsimp only [slotChoiceC, slotR]
        omega) (two_mulOTLen_pos κ)
  simp [decodeAuxBit1, h1, h2, h3, h4]

theorem decodeAuxBit1_slotRecvV (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit1 c κ fChoiceC fRecvV (slotRecvV c κ mId j t) = fRecvV mId j t := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_block_unpack c (slotRecvV c κ mId j t) mId (1 + t) hj
    (by dsimp only [slotRecvV, slotR]
        omega)
    (by dsimp only [mulOTLen] at ht ⊢
        omega)
  simp [decodeAuxBit1, h1, h2, h3, h4]

/-! ### Shared 5-coordinate OT sub-session mask coins -/

/-- Per-sub-session virtual coins `(u0, r1, r2, u1, u2)` of honest party `0`. -/
structure C1SubCoins (K : ℕ) : Type where
  /-- Base output mask `u₀`. -/
  u0 : Bool
  /-- Sub-check 1 `r`-mask row. -/
  r1 : Fin K → Bool
  /-- Sub-check 2 `r`-mask row. -/
  r2 : Fin K → Bool
  /-- Sub-check 1 `u`-mask row. -/
  u1 : Fin K → Bool
  /-- Sub-check 2 `u`-mask row. -/
  u2 : Fin K → Bool

namespace C1SubCoins

/-- Coordinatewise equivalence with a 5-tuple of Boolean vectors, yielding `Fintype`. -/
@[expose] def equivProd (K : ℕ) :
    C1SubCoins K ≃ Bool × (Fin K → Bool) × (Fin K → Bool) × (Fin K → Bool) × (Fin K → Bool) where
  toFun s := (s.u0, s.r1, s.r2, s.u1, s.u2)
  invFun
    | (u0, r1, r2, u1, u2) => ⟨u0, r1, r2, u1, u2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (K : ℕ) : Fintype (C1SubCoins K) := Fintype.ofEquiv _ (equivProd K).symm

instance (K : ℕ) : Nonempty (C1SubCoins K) :=
  ⟨⟨false, fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩⟩

@[ext] theorem ext {K : ℕ} {a b : C1SubCoins K}
    (hu0 : a.u0 = b.u0) (hr1 : a.r1 = b.r1) (hr2 : a.r2 = b.r2)
    (hu1 : a.u1 = b.u1) (hu2 : a.u2 = b.u2) : a = b := by
  cases a
  cases b
  subst hu0 hr1 hr2 hu1 hu2
  rfl

/-- Single-hop field lens focusing on `C1SubCoins.u0`. -/
@[expose] def u0Lens (K : ℕ) : StateLens (C1SubCoins K) Bool where
  get s := s.u0
  set s x := { s with u0 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.r1`. -/
@[expose] def r1Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.r1
  set s x := { s with r1 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.r2`. -/
@[expose] def r2Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.r2
  set s x := { s with r2 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.u1`. -/
@[expose] def u1Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.u1
  set s x := { s with u1 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.u2`. -/
@[expose] def u2Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.u2
  set s x := { s with u2 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

end C1SubCoins

/-- Pack raw `(rMasks, uMasks)` lists of lengths `2K` and `2K + 1` into `C1SubCoins K`. -/
@[expose] def packSubCoins (K : ℕ) (rMasks uMasks : List Bool) : C1SubCoins K where
  u0 := uMasks.getD 0 false
  r1 t := rMasks.getD t.val false
  r2 t := rMasks.getD (K + t.val) false
  u1 t := uMasks.getD (t.val + 1) false
  u2 t := uMasks.getD (K + t.val + 1) false

open Cslib.BitString in
/-- Resampling a `C1SubCoins K` coordinate from `uniformList (2 * K)` and `uniformList (2 * K + 1)`
preserves the uniform distribution on any finite coin space `Ω`. -/
theorem resample_subCoins {Ω β : Type} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (L : StateLens Ω (C1SubCoins K)) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
      (uniformList (2 * K)).bind fun rM =>
        (uniformList (2 * K + 1)).bind fun uM => k (L.set ω (packSubCoins K rM uM))) =
      (PMF.uniformOfFintype Ω).bind k := by
  let eqv : (Fin (2 * K) → Bool) × (Fin (2 * K + 1) → Bool) ≃ C1SubCoins K :=
    { toFun p := ⟨p.2 ⟨0, by omega⟩, fun t => p.1 ⟨t.val, by omega⟩,
        fun t => p.1 ⟨K + t.val, by omega⟩, fun t => p.2 ⟨t.val + 1, by omega⟩,
        fun t => p.2 ⟨K + t.val + 1, by omega⟩⟩
      invFun s :=
        (fun ⟨i, _⟩ => if hi : i < K then s.r1 ⟨i, hi⟩ else s.r2 ⟨i - K, by omega⟩,
         fun ⟨i, _⟩ => if h0 : i = 0 then s.u0
           else if hi : i - 1 < K then s.u1 ⟨i - 1, hi⟩
           else s.u2 ⟨i - 1 - K, by omega⟩)
      left_inv := fun ⟨fr, fu⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by
          dsimp only
          split_ifs <;> exact congrArg fr (Fin.ext (by grind)))
        (funext fun ⟨i, hi⟩ => by
          dsimp only
          split_ifs <;> exact congrArg fu (Fin.ext (by grind)))
      right_inv := fun ⟨_, _, _, _, _⟩ =>
        C1SubCoins.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht])
          (funext fun ⟨t, _⟩ => by simp [show ¬ K + t < K by omega])
          (funext fun ⟨t, ht⟩ => by simp [ht])
          (funext fun ⟨t, _⟩ => by simp [show ¬ K + t < K by omega]) }
  have hpack (fr : Fin (2 * K) → Bool) (fu : Fin (2 * K + 1) → Bool) :
      packSubCoins K (List.ofFn fr) (List.ofFn fu) = eqv (fr, fu) :=
    C1SubCoins.ext (List.getD_ofFn_of_lt fu (by omega) false)
      (funext fun _ => List.getD_ofFn_of_lt fr (by omega) false)
      (funext fun _ => List.getD_ofFn_of_lt fr (by omega) false)
      (funext fun _ => List.getD_ofFn_of_lt fu (by omega) false)
      (funext fun _ => List.getD_ofFn_of_lt fu (by omega) false)
  simp only [uniformList, PMF.bind_map, Function.comp_def, hpack]
  refine (congrArg _ (funext fun _ => ?_)).trans (L.uniform_bind_set k)
  relabel_uniform eqv

end Cslib.Crypto.Protocols.UC
