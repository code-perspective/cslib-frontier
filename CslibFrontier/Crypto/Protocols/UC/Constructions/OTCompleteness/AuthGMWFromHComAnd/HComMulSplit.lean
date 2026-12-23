/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLemmas
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps

/-!
# Unified Split-Bank `fHComAnd` Abstraction for `hComMulProtocol`

This module provides a corruption-set-parametric reconstruction `splitHCom` and factored per-bank
invariant `SplitHComInv` (`MulBankInv` + `AndSlotInv`) shared by all simulation proofs of
`hComMulProtocol` (both-honest, corrupt-`0`, and corrupt-`1`). All subroutine-`0` (`fHComAnd`)
transitions and honest user-port `fHComAnd` transitions are proved once for arbitrary
`C : Finset (Fin 2)`, together with write-once `OptExt` frame properties (`Sub0Frame`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Write-once `Option` extension and split-update helpers -/

/-- Write-once extension order on `Option`-valued tables: every existing `some` entry persists. -/
@[expose] def OptExt {α β : Type*} (f g : α → Option β) : Prop :=
  ∀ x a, f x = some a → g x = some a

theorem OptExt.refl {α β : Type*} (f : α → Option β) : OptExt f f := fun _ _ h => h

theorem OptExt.trans {α β : Type*} {f g h : α → Option β}
    (h1 : OptExt f g) (h2 : OptExt g h) : OptExt f h := fun x a hx => h2 x a (h1 x a hx)

theorem OptExt.update_of_eq {α β : Type*} [DecidableEq α] {f : α → Option β}
    {x : α} {v : β} (hx : ∀ a, f x = some a → a = v) :
    OptExt f (Function.update f x (some v)) := fun y a hy => by
  by_cases h : y = x
  · rw [h, Function.update_self, hx a (h ▸ hy)]
  · rwa [Function.update_of_ne h]

theorem OptExt.update_of_none {α β : Type*} [DecidableEq α] {f : α → Option β}
    {x : α} (hx : f x = none) (v : β) : OptExt f (Function.update f x (some v)) :=
  OptExt.update_of_eq fun _ ha => nomatch ha.symm.trans hx

theorem OptExt.isSome {α β : Type*} {f g : α → Option β} (h : OptExt f g) {x : α}
    (hx : (f x).isSome = true) : (g x).isSome = true := by
  rcases Option.isSome_iff_exists.mp hx with ⟨a, ha⟩
  simp [h x a ha]

theorem OptExt.getD_eq {α β : Type*} {f g : α → Option β} (h : OptExt f g) {x : α}
    (hx : (f x).isSome = true) (d : β) : (g x).getD d = (f x).getD d := by
  rcases Option.isSome_iff_exists.mp hx with ⟨a, ha⟩
  rw [ha, h x a ha]

theorem openSound_of_optExt {b₁ b₂ : HComState} (hext : OptExt b₁.bits b₂.bits)
    {ids : List ℕ} {v : Bool} (hc : b₁.allCommitted ids = true) (hx : xorBits b₁.bits ids = v) :
    b₂.allCommitted ids = true ∧ xorBits b₂.bits ids = v := by
  have hm := (allCommitted_eq_true_iff b₁ ids).mp hc
  refine ⟨(allCommitted_eq_true_iff b₂ ids).mpr fun id hid => hext.isSome (hm id hid),
    hx ▸ xorBits_congr fun id hid => ?_⟩
  rcases Option.isSome_iff_exists.mp (hm id hid) with ⟨a, ha⟩
  rw [ha, hext id a ha]

/-- Setting an unused slot `id` extends `bits` under `OptExt` on every bank. -/
theorem setBit_optExt {h : HComAndState} {i : Fin 2} {id : ℕ} (b : Bool)
    (hnone : (h.hcom.bank i).bits id = none) (q : Fin 2) :
    OptExt (h.hcom.bank q).bits ((h.setBit i id b).hcom.bank q).bits :=
  if hq : q = i then by simpa [HComAndState.setBit, hq] using OptExt.update_of_none hnone b
  else by simpa [HComAndState.setBit, hq] using OptExt.refl _

private theorem split_update_left {α β : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (f g : α → β) {x : α} (hx : P x) (v : β) :
    Function.update (fun k => if P k then f k else g k) x v =
      fun k => if P k then Function.update f x v k else g k :=
  funext fun k => by by_cases hk : k = x <;> simp [hk, hx]

private theorem split_update_right {α β : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (f g : α → β) {x : α} (hx : ¬ P x) (v : β) :
    Function.update (fun k => if P k then f k else g k) x v =
      fun k => if P k then f k else Function.update g x v k :=
  funext fun k => by by_cases hk : k = x <;> simp [hk, hx]

private theorem hcomAnd_ext {a b : HComAndState}
    (hb : ∀ i, a.hcom.bank i = b.hcom.bank i) (ha : a.andSlots = b.andSlots) : a = b := by
  rcases a with ⟨⟨_⟩, _⟩
  rcases b with ⟨⟨_⟩, _⟩
  simpa only [HComAndState.mk.injEq, HCom2State.mk.injEq] using ⟨funext hb, ha⟩

theorem stepInput_commit_eq {h : HComAndState} (i : Fin 2) (id : ℕ) (b : Bool) :
    (h.stepInput i (.commit id b)).2 =
      if id < (h.hcom.bank i).cap && ((h.hcom.bank i).bits id).isNone then h.setBit i id b
      else h := by
  simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    HComAndState.setBit]
  split_ifs <;> [rfl; exact hcomAnd_ext (fun q => by by_cases hq : q = i <;> simp [hq]) rfl]

/-- Single `commit` step extends `bits` under `OptExt` on every bank. -/
theorem commit_optExt (h : HComAndState) (i : Fin 2) (id : ℕ) (b : Bool) (q : Fin 2) :
    OptExt (h.hcom.bank q).bits ((h.stepInput i (.commit id b)).2.hcom.bank q).bits := by
  rw [stepInput_commit_eq]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    exact setBit_optExt b (Option.isNone_iff_eq_none.mp hc.2) q
  · exact OptExt.refl _

/-- `commitListPure` extends `bits` under `OptExt` on every bank. -/
theorem commitListPure_optExt (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState) (q : Fin 2),
      OptExt (h.hcom.bank q).bits ((commitListPure i slotFn bs n h).hcom.bank q).bits
  | 0, _, _ => OptExt.refl _
  | n + 1, h, q => (commitListPure_optExt i slotFn bs n h q).trans (commit_optExt _ i _ _ q)

theorem stepInput_openLin_eq (h : HComAndState) (i : Fin 2) (ids : List ℕ) :
    (h.stepInput i (.openLin ids)).2 =
      if (h.hcom.bank i).allCommitted ids then
        h.setOpened i ids (xorBits (h.hcom.bank i).bits ids)
      else h := by
  simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    HComAndState.setOpened]
  split_ifs <;> [rfl; exact hcomAnd_ext (fun q => by by_cases hq : q = i <;> simp [hq]) rfl]

/-! ### `splitBank`, `splitHCom`, and factored `MulBankInv` / `AndSlotInv` / `SplitHComInv` -/

/-- Reconstructed honest commitment bank merging user entries (`< c`) from `bF` with auxiliary
entries (`≥ c`) from `bS`, replacing committed auxiliary bit values by `aux`. -/
@[expose] def splitBank (c extCap : ℕ) (bS bF : HComState) (aux : ℕ → Bool) : HComState where
  cap := extCap
  bits id := if id < c then bF.bits id else (bS.bits id).map fun _ => aux id
  comDelivered id := if id < c then bF.comDelivered id else bS.comDelivered id
  opened ids := if ids.all (· < c) = true then bF.opened ids else bS.opened ids
  openDelivered ids := if ids.all (· < c) = true then bF.openDelivered ids else bS.openDelivered ids
  aborted := bF.aborted

/-- Reconstructed `HComAndState` for arbitrary static corruption set `C : Finset (Fin 2)`. -/
@[expose] def splitHCom (c extCap : ℕ) (C : Finset (Fin 2)) (hS hF : HComAndState)
    (aux : Fin 2 → ℕ → Bool) : HComAndState where
  hcom :=
    { bank i := if i ∈ C then hS.hcom.bank i
                else splitBank c extCap (hS.hcom.bank i) (hF.hcom.bank i) (aux i) }
  andSlots i idD :=
    if i ∈ C then hS.andSlots i idD
    else if idD < c then hF.andSlots i idD else hS.andSlots i idD

/-- Per-bank coupling invariant between simulator bank `bS` and ideal bank `bF`. -/
structure MulBankInv (c extCap : ℕ) (corrupt : Prop) (bS bF : HComState) : Prop where
  capF : bF.cap = c
  capS : bS.cap = extCap
  bitsOutF : ∀ id, (bF.bits id).isSome = true → id < c
  comDelivS : ∀ id, bS.comDelivered id = true → (bS.bits id).isSome = true
  abortedEq : bS.aborted = bF.aborted
  cBits : corrupt → ∀ id < c, bS.bits id = bF.bits id
  cComDeliv : corrupt → ∀ id < c, bS.comDelivered id = bF.comDelivered id
  cOpen : corrupt → ∀ ids, ids.all (· < c) = true → bS.opened ids = bF.opened ids
  cOpenDeliv : corrupt → ∀ ids, ids.all (· < c) = true →
    bS.openDelivered ids = bF.openDelivered ids
  cOpenSound : corrupt → ∀ ids v, bS.opened ids = some v →
    bS.allCommitted ids = true ∧ xorBits bS.bits ids = v

/-- Per-slot AND relation at a user target `idD < c` for a corrupt sender. -/
@[expose] def CorruptAndRel (c : ℕ) (stS stF : AndSlotState) : Prop :=
  stS = stF ∨ (stF = .idle ∧ ∃ a b, (c ≤ a ∨ c ≤ b) ∧ (stS = .pending a b ∨ stS = .verified a b))

/-- Per-slot AND coupling invariant at a user target `idD < c`. -/
@[expose] def AndSlotInv (c : ℕ) (corrupt : Prop) (stS stF : AndSlotState) : Prop :=
  (¬ corrupt → ∀ a b, (stF = .pending a b ∨ stF = .verified a b) → a < c ∧ b < c) ∧
  (corrupt → CorruptAndRel c stS stF)

/-- Universal `fHComAnd` coupling invariant for any static corruption set `C : Finset (Fin 2)`. -/
structure SplitHComInv (c extCap : ℕ) (C : Finset (Fin 2)) (hS hF : HComAndState) : Prop where
  leCap : c ≤ extCap
  bank : ∀ i : Fin 2, MulBankInv c extCap (i ∈ C) (hS.hcom.bank i) (hF.hcom.bank i)
  andSlot : ∀ (i : Fin 2) idD, idD < c →
    AndSlotInv c (i ∈ C) (hS.andSlots i idD) (hF.andSlots i idD)

namespace SplitHComInv

variable {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}

theorem capF (h : SplitHComInv c extCap C hS hF) (i : Fin 2) : (hF.hcom.bank i).cap = c :=
  (h.bank i).capF
theorem capS (h : SplitHComInv c extCap C hS hF) (i : Fin 2) : (hS.hcom.bank i).cap = extCap :=
  (h.bank i).capS
theorem bitsOutF (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (id : ℕ)
    (hs : ((hF.hcom.bank i).bits id).isSome = true) : id < c := (h.bank i).bitsOutF id hs
theorem comDelivS (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (id : ℕ)
    (hd : (hS.hcom.bank i).comDelivered id = true) : ((hS.hcom.bank i).bits id).isSome = true :=
  (h.bank i).comDelivS id hd
private theorem abortedEq (h : SplitHComInv c extCap C hS hF) (i : Fin 2) :
    (hS.hcom.bank i).aborted = (hF.hcom.bank i).aborted := (h.bank i).abortedEq
theorem corruptBits (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (hi : i ∈ C)
    (id : ℕ) (hid : id < c) : (hS.hcom.bank i).bits id = (hF.hcom.bank i).bits id :=
  (h.bank i).cBits hi id hid
theorem corruptOpenSound (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (hi : i ∈ C)
    (ids : List ℕ) (v : Bool) (hv : (hS.hcom.bank i).opened ids = some v) :
    (hS.hcom.bank i).allCommitted ids = true ∧ xorBits (hS.hcom.bank i).bits ids = v :=
  (h.bank i).cOpenSound hi ids v hv

theorem init (hle : c ≤ extCap) (C : Finset (Fin 2)) :
    SplitHComInv c extCap C (HComAndState.init extCap) (HComAndState.init c) where
  leCap := hle
  bank _ :=
    { capF := rfl, capS := rfl
      bitsOutF := fun _ h => by simp [HComAndState.init, HCom2State.init] at h
      comDelivS := fun _ h => by simp [HComAndState.init, HCom2State.init] at h
      abortedEq := rfl, cBits := fun _ _ _ => rfl, cComDeliv := fun _ _ _ => rfl
      cOpen := fun _ _ _ => rfl, cOpenDeliv := fun _ _ _ => rfl
      cOpenSound := fun _ _ _ h => by simp [HComAndState.init, HCom2State.init] at h }
  andSlot _ _ _ :=
    ⟨fun _ _ _ h => by rcases h with h | h <;> simp [HComAndState.init] at h, fun _ => Or.inl rfl⟩

private theorem updateBank (h : SplitHComInv c extCap C hS hF) (i : Fin 2) {bS' bF' : HComState}
    (hb : MulBankInv c extCap (i ∈ C) bS' bF') :
    SplitHComInv c extCap C
      { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
      { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } :=
  ⟨h.leCap, fun q => if hq : q = i then by simpa [hq] using hb else by simpa [hq] using h.bank q,
    h.andSlot⟩

private theorem updateBankS (h : SplitHComInv c extCap C hS hF) (i : Fin 2) {bS' : HComState}
    (hb : MulBankInv c extCap (i ∈ C) bS' (hF.hcom.bank i)) :
    SplitHComInv c extCap C
      { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } } hF := by
  simpa only [Function.update_eq_self] using h.updateBank i hb

private theorem updateBankF (h : SplitHComInv c extCap C hS hF) (i : Fin 2) {bF' : HComState}
    (hb : MulBankInv c extCap (i ∈ C) (hS.hcom.bank i) bF') :
    SplitHComInv c extCap C hS
      { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } := by
  simpa only [Function.update_eq_self] using h.updateBank i hb

private theorem updateBank_if (h : SplitHComInv c extCap C hS hF) (i : Fin 2)
    (p : Prop) [Decidable p] {bS' bF' : HComState}
    (hb : MulBankInv c extCap (i ∈ C) bS' (if p then bF' else hF.hcom.bank i)) :
    SplitHComInv c extCap C
      { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
      (if p then { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } else hF) :=
  if hp : p then by simpa only [hp, ↓reduceIte] using h.updateBank i (by simpa [hp] using hb)
  else by simpa only [hp, ↓reduceIte] using h.updateBankS i (by simpa [hp] using hb)

private theorem updateAnd (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (idD : ℕ)
    {stS' stF' : AndSlotState} (ha : idD < c → AndSlotInv c (i ∈ C) stS' stF') :
    SplitHComInv c extCap C (hS.setAnd i idD stS') (hF.setAnd i idD stF') :=
  ⟨h.leCap, h.bank, fun q k hk => by
    rcases eq_or_ne q i with rfl | hq
    · rcases eq_or_ne k idD with rfl | hke
      · simpa [HComAndState.setAnd] using ha hk
      · simpa [HComAndState.setAnd, hke] using h.andSlot q k hk
    · simpa [HComAndState.setAnd, hq] using h.andSlot q k hk⟩

private theorem setAnd_self (h : HComAndState) (i : Fin 2) (idD : ℕ) :
    h.setAnd i idD (h.andSlots i idD) = h := by
  simp [HComAndState.setAnd, Function.update_eq_self]

private theorem updateAnd_if (h : SplitHComInv c extCap C hS hF) (i : Fin 2) (idD : ℕ)
    (p : Prop) [Decidable p] {stS' stF' : AndSlotState}
    (ha : idD < c → AndSlotInv c (i ∈ C) stS' (if p then stF' else hF.andSlots i idD)) :
    SplitHComInv c extCap C (hS.setAnd i idD stS')
      (if p then hF.setAnd i idD stF' else hF) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at ha ⊢
  · exact h.updateAnd i idD ha
  · simpa only [setAnd_self] using h.updateAnd i idD ha

theorem setBitS_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    (id : ℕ) (b : Bool) : SplitHComInv c extCap C (hS.setBit i id b) hF :=
  h.updateBankS i { h.bank i with
    comDelivS k hk := by
      dsimp only at hk ⊢; by_cases hke : k = id
      · rw [hke, Function.update_self]; rfl
      · rw [Function.update_of_ne hke]; exact (h.bank i).comDelivS k hk
    cBits hc := (hi hc).elim, cOpenSound hc := (hi hc).elim }

theorem commitS_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    (id : ℕ) (b : Bool) : SplitHComInv c extCap C (hS.stepInput i (.commit id b)).2 hF := by
  rw [stepInput_commit_eq]; split_ifs <;> [exact h.setBitS_honest hi id b; exact h]

theorem commitListS_honest {i : Fin 2} (hi : i ∉ C) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) {hS : HComAndState}, SplitHComInv c extCap C hS hF →
      SplitHComInv c extCap C (commitListPure i slotFn bs n hS) hF
  | 0, _, h => h
  | n + 1, _, h => (commitListS_honest hi slotFn bs n h).commitS_honest hi _ _

theorem setBitsListS_honest {i : Fin 2} (hi : i ∉ C) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) {hS : HComAndState}, SplitHComInv c extCap C hS hF →
      SplitHComInv c extCap C (setBitsList hS i slotFn bs n) hF
  | 0, _, h => h
  | n + 1, _, h => (setBitsListS_honest hi slotFn bs n h).setBitS_honest hi _ _

theorem setOpenedS_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    (ids : List ℕ) (v : Bool) : SplitHComInv c extCap C (hS.setOpened i ids v) hF :=
  h.updateBankS i { h.bank i with
    cOpen hc := (hi hc).elim, cOpenSound hc := (hi hc).elim }

theorem setOpenedPairLoopS (h0 : (0 : Fin 2) ∉ C) (linY linA : ℕ → Bool → List ℕ)
    (es ys as : List Bool) :
    ∀ (n : ℕ) {hS : HComAndState}, SplitHComInv c extCap C hS hF →
      SplitHComInv c extCap C (setOpenedPairLoop linY linA es ys as n hS) hF
  | 0, _, h => h
  | n + 1, _, h =>
    ((setOpenedPairLoopS h0 linY linA es ys as n h).setOpenedS_honest h0 _ _).setOpenedS_honest
      h0 _ _

theorem setOpenedB2LoopS (h1 : (1 : Fin 2) ∉ C) (κ mId j : ℕ) (es ys as : List Bool) :
    ∀ (n : ℕ) {hS : HComAndState}, SplitHComInv c extCap C hS hF →
      SplitHComInv c extCap C (setOpenedB2Loop c κ mId j es ys as n hS) hF
  | 0, _, h => h
  | n + 1, _, h => (setOpenedB2LoopS h1 κ mId j es ys as n h).setOpenedS_honest h1 _ _

theorem setBitF_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    {id : ℕ} (hid : id < c) (b : Bool) : SplitHComInv c extCap C hS (hF.setBit i id b) :=
  h.updateBankF i { h.bank i with
    bitsOutF k hk := by
      dsimp only at hk; by_cases hke : k = id
      · exact hke ▸ hid
      · rw [Function.update_of_ne hke] at hk; exact (h.bank i).bitsOutF k hk
    cBits hc := (hi hc).elim }

theorem setOpenedF_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    (ids : List ℕ) (v : Bool) : SplitHComInv c extCap C hS (hF.setOpened i ids v) :=
  h.updateBankF i { h.bank i with cOpen hc := (hi hc).elim }

theorem proveAndF_honest (h : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∉ C)
    (idA idB idD : ℕ) : SplitHComInv c extCap C hS (hF.stepInput i (.proveAnd idA idB idD)).2 := by
  dsimp only [HComAndState.stepInput]
  split_ifs with hc
  · obtain ⟨_, _, ha, hb, _⟩ := exists_bits_of_bitsAndHolds ((Bool.and_eq_true _ _).mp hc).2
    simpa only [setAnd_self] using
      h.updateAnd i idD (stS' := hS.andSlots i idD) (stF' := .pending idA idB) fun _ =>
        ⟨fun _ a b hs => by
          rcases hs with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
          exact ⟨h.bitsOutF i idA (by simp [ha]), h.bitsOutF i idB (by simp [hb])⟩,
         fun hm => (hi hm).elim⟩
  · exact h

end SplitHComInv

/-! ### Basic `splitHCom` accessors, queries, and honest mutations -/

theorem splitHCom_init (c extCap : ℕ) (C : Finset (Fin 2)) (aux : Fin 2 → ℕ → Bool) :
    splitHCom c extCap C (HComAndState.init extCap) (HComAndState.init c) aux =
      HComAndState.init extCap := by
  refine hcomAnd_ext (fun i => ?_) (funext fun i => funext fun _ => ?_)
  · by_cases hi : i ∈ C
    · simp [splitHCom, hi]
    · simp only [splitHCom, hi, ↓reduceIte, HComAndState.init, HCom2State.init, splitBank]
      ext <;> simp
  · simp [splitHCom, HComAndState.init]

theorem splitHCom_congr_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {aux₁ aux₂ : Fin 2 → ℕ → Bool}
    (h : ∀ i, i ∉ C → ∀ id, c ≤ id → ((hS.hcom.bank i).bits id).isSome = true →
      aux₁ i id = aux₂ i id) :
    splitHCom c extCap C hS hF aux₁ = splitHCom c extCap C hS hF aux₂ := by
  refine hcomAnd_ext (fun i => ?_) rfl
  by_cases hi : i ∈ C
  · simp [splitHCom, hi]
  · simp only [splitHCom, hi, ↓reduceIte, splitBank, HComState.mk.injEq, true_and, and_true]
    exact funext fun id => by
      by_cases hid : id < c
      · simp [hid]
      · cases hb : (hS.hcom.bank i).bits id <;>
          simp [hid, h i hi id (Nat.le_of_not_lt hid), hb]

private theorem splitHCom_bank_of_mem {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {aux : Fin 2 → ℕ → Bool} {i : Fin 2} (hi : i ∈ C) :
    (splitHCom c extCap C hS hF aux).hcom.bank i = hS.hcom.bank i := by
  simp only [splitHCom, hi, ↓reduceIte]

theorem splitHCom_bits_aux_some {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {aux : Fin 2 → ℕ → Bool} {i : Fin 2} (hi : i ∉ C) {id : ℕ} (hge : c ≤ id)
    (hs : ((hS.hcom.bank i).bits id).isSome = true) :
    ((splitHCom c extCap C hS hF aux).hcom.bank i).bits id = some (aux i id) := by
  rcases Option.isSome_iff_exists.mp hs with ⟨b, hb⟩
  simp only [splitHCom, hi, ↓reduceIte, splitBank, Nat.not_lt.mpr hge, hb, Option.map_some]

theorem splitHCom_bits_user_honest {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {aux : Fin 2 → ℕ → Bool} {i : Fin 2} (hi : i ∉ C) {id : ℕ} (hlt : id < c) :
    ((splitHCom c extCap C hS hF aux).hcom.bank i).bits id = (hF.hcom.bank i).bits id := by
  simp only [splitHCom, hi, ↓reduceIte, splitBank, hlt, ↓reduceIte]

private theorem splitHCom_aborted_eq_S {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (i : Fin 2) :
    ((splitHCom c extCap C hS hF aux).hcom.bank i).aborted = (hS.hcom.bank i).aborted := by
  by_cases hi : i ∈ C <;> simp [splitHCom, splitBank, hi, hInv.abortedEq]

theorem splitHCom_queryCommit_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (party : Fin 2)
    {id : ℕ} (hge : c ≤ id) :
    ((splitHCom c extCap C hS hF aux).stepInput party (.queryCommit id)).1 =
      (hS.stepInput party (.queryCommit id)).1 := by
  by_cases hp : (1 - party) ∈ C <;> simp [HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepReceiver, splitHCom, splitBank, hp, Nat.not_lt.mpr hge, hInv.abortedEq]

theorem splitHCom_queryOpen_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (party : Fin 2)
    {ids : List ℕ} (haux : ids.all (· < c) = false) :
    ((splitHCom c extCap C hS hF aux).stepInput party (.queryOpen ids)).1 =
      (hS.stepInput party (.queryOpen ids)).1 := by
  by_cases hp : (1 - party) ∈ C <;>
    simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, splitHCom,
      splitBank, hp, haux, Bool.false_eq_true, ↓reduceIte, hInv.abortedEq]

theorem splitHCom_pollCommits_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) (party : Fin 2)
    (slotFn : ℕ → ℕ) (n : ℕ) (hge : ∀ k < n, c ≤ slotFn k) :
    pollCommitsPure party slotFn n (splitHCom c extCap C hS hF aux) =
      pollCommitsPure party slotFn n hS :=
  pollCommitsPure_congr fun k hk => by
    by_cases hp : (1 - party) ∈ C <;> simp [splitHCom, splitBank, hp, Nat.not_lt.mpr (hge k hk)]

theorem splitHCom_checkRecv_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool)
    (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ) (es vs : List Bool) (ch : Bool) (n : ℕ)
    (hY : ∀ k < n, (linY k (es.getD k false)).all (· < c) = false)
    (hA : ∀ k < n, (linA k (es.getD k false)).all (· < c) = false) :
    checkRecvPure linY linA vShift es vs ch n (splitHCom c extCap C hS hF aux) =
      checkRecvPure linY linA vShift es vs ch n hS := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [checkRecvPure]
    rw [ih (fun k hk => hY k (Nat.lt_succ_of_lt hk)) (fun k hk => hA k (Nat.lt_succ_of_lt hk))]
    cases checkRecvPure linY linA vShift es vs ch n hS with
    | waiting | failed => rfl
    | passed _ =>
      rw [splitHCom_queryOpen_aux hInv aux 1 (hY n (Nat.lt_succ_self n)),
        splitHCom_queryOpen_aux hInv aux 1 (hA n (Nat.lt_succ_self n))]

theorem splitHCom_verifyB2Sim_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool)
    (κ mId j : ℕ) (es ys as : List Bool) (n : ℕ) :
    verifyB2SimPure c κ mId j es ys as n (splitHCom c extCap C hS hF aux) =
      verifyB2SimPure c κ mId j es ys as n hS := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [verifyB2SimPure]
    rw [ih]
    cases verifyB2SimPure c κ mId j es ys as n hS <;>
      simp [splitHCom_queryOpen_aux hInv aux 0 (linB2_not_user _ _ _ _ _ _ _)]

private theorem splitHCom_updateBank_eq {c extCap : ℕ} {C : Finset (Fin 2)}
    (hS hF : HComAndState) (aux : Fin 2 → ℕ → Bool) (i : Fin 2) (bR bS' bF' : HComState)
    (heq : bR = if i ∈ C then bS' else splitBank c extCap bS' bF' (aux i)) :
    ({ hcom := { bank := Function.update (splitHCom c extCap C hS hF aux).hcom.bank i bR },
       andSlots := (splitHCom c extCap C hS hF aux).andSlots } : HComAndState) =
      splitHCom c extCap C
        { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
        { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } aux :=
  hcomAnd_ext (fun q => by by_cases hq : q = i <;> simp [hq, splitHCom, heq]) rfl

private theorem splitHCom_updateBank_if {c extCap : ℕ} {C : Finset (Fin 2)}
    (hS hF : HComAndState) (aux : Fin 2 → ℕ → Bool) (i : Fin 2) (p : Prop) [Decidable p]
    (bR bS' bF' : HComState)
    (heq : bR = if i ∈ C then bS' else
      splitBank c extCap bS' (if p then bF' else hF.hcom.bank i) (aux i)) :
    ({ hcom := { bank := Function.update (splitHCom c extCap C hS hF aux).hcom.bank i bR },
       andSlots := (splitHCom c extCap C hS hF aux).andSlots } : HComAndState) =
      splitHCom c extCap C
        { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
        (if p then { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } else hF)
        aux := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at heq ⊢
  · exact splitHCom_updateBank_eq hS hF aux i bR bS' bF' heq
  · simpa only [Function.update_eq_self] using
      splitHCom_updateBank_eq hS hF aux i bR bS' (hF.hcom.bank i) heq

theorem splitHCom_commit_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {i : Fin 2} (hcapS : (hS.hcom.bank i).cap = extCap) (aux : Fin 2 → ℕ → Bool)
    (hi : i ∉ C) {id : ℕ} (hge : c ≤ id) (bSim : Bool) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.commit id (aux i id))).2 =
      splitHCom c extCap C (hS.stepInput i (.commit id bSim)).2 hF aux := by
  have hnl : ¬ id < c := Nat.not_lt.mpr hge
  rw [stepInput_commit_eq, stepInput_commit_eq]
  simp only [splitHCom, hi, ↓reduceIte, splitBank, hnl, hcapS, Option.isNone_map]
  split_ifs
  · refine hcomAnd_ext (fun q => ?_) rfl
    by_cases hq : q = i
    · subst hq
      simp only [HComAndState.setBit, Function.update_self, hi, ↓reduceIte,
        HComState.mk.injEq, true_and, and_true]
      exact funext fun k => by by_cases hk : k = id <;> simp [hk, hnl]
    · simp [HComAndState.setBit, Function.update_of_ne hq]
  · rfl

theorem commitListPure_cap (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState) (q : Fin 2),
      ((commitListPure i slotFn bs n h).hcom.bank q).cap = (h.hcom.bank q).cap
  | 0, _, _ => rfl
  | n + 1, h, q => by
    dsimp only [commitListPure]
    rw [stepInput_commit_eq]
    split_ifs
    · by_cases hq : q = i <;> simp [HComAndState.setBit, hq, commitListPure_cap i slotFn bs n h]
    · exact commitListPure_cap i slotFn bs n h q

theorem splitHCom_commitList_aux {c extCap : ℕ} {C : Finset (Fin 2)} {hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C) (slotFn : ℕ → ℕ)
    (bsReal bsSim : List Bool) :
    ∀ (n : ℕ) (hS : HComAndState),
      (hS.hcom.bank i).cap = extCap →
      (∀ k < n, c ≤ slotFn k) →
      (∀ k < n, bsReal.getD k false = aux i (slotFn k)) →
      commitListPure i slotFn bsReal n (splitHCom c extCap C hS hF aux) =
        splitHCom c extCap C (commitListPure i slotFn bsSim n hS) hF aux
  | 0, _, _, _, _ => rfl
  | n + 1, hS, hcap, hge, hval => by
    dsimp only [commitListPure]
    rw [splitHCom_commitList_aux aux hi slotFn bsReal bsSim n hS hcap
      (fun k hk => hge k (Nat.lt_succ_of_lt hk)) (fun k hk => hval k (Nat.lt_succ_of_lt hk)),
      hval n (Nat.lt_succ_self n)]
    exact splitHCom_commit_aux ((commitListPure_cap i slotFn bsSim n hS i).trans hcap) aux hi
      (hge n (Nat.lt_succ_self n)) _

theorem splitHCom_setBit_aux_of_isSome {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C) {id : ℕ} (b : Bool)
    (hs : ((hS.hcom.bank i).bits id).isSome = true) :
    splitHCom c extCap C (hS.setBit i id b) hF aux = splitHCom c extCap C hS hF aux := by
  rcases Option.isSome_iff_exists.mp hs with ⟨v, hv⟩
  refine hcomAnd_ext (fun q => ?_) rfl
  by_cases hq : q = i
  · subst hq
    simp only [splitHCom, hi, ↓reduceIte, setBit_bank_self, splitBank,
      HComState.mk.injEq, true_and, and_true]
    exact funext fun k => by by_cases hke : k = id <;> simp [hke, hv]
  · simp [splitHCom, HComAndState.setBit, Function.update_of_ne hq]

theorem splitHCom_setBitsList_of_isSome {c extCap : ℕ} {C : Finset (Fin 2)} {hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (hS : HComAndState),
      (∀ k < n, ((hS.hcom.bank i).bits (slotFn k)).isSome = true) →
      splitHCom c extCap C (setBitsList hS i slotFn bs n) hF aux =
        splitHCom c extCap C hS hF aux
  | 0, _, _ => rfl
  | n + 1, hS, hs => by
    have his (m k) (hk : ((hS.hcom.bank i).bits k).isSome = true) :
        (((setBitsList hS i slotFn bs m).hcom.bank i).bits k).isSome = true := by
      induction m with
      | zero => exact hk
      | succ m ih => by_cases hke : k = slotFn m <;> simp [setBitsList, setBit_bank_self, hke, ih]
    dsimp only [setBitsList]
    rw [splitHCom_setBit_aux_of_isSome aux hi _ (his n _ (hs n (Nat.lt_succ_self n)))]
    exact splitHCom_setBitsList_of_isSome aux hi slotFn bs n hS
      fun k hk => hs k (Nat.lt_succ_of_lt hk)

theorem splitHCom_setOpened_aux {c extCap : ℕ} {C : Finset (Fin 2)} (hS hF : HComAndState)
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} {ids : List ℕ}
    (haux : ids.all (· < c) = false) (val : Bool) :
    (splitHCom c extCap C hS hF aux).setOpened i ids val =
      splitHCom c extCap C (hS.setOpened i ids val) hF aux := by
  refine hcomAnd_ext (fun q => ?_) rfl
  by_cases hq : q = i
  · subst hq
    by_cases hi : q ∈ C <;> simp only [HComAndState.setOpened, Function.update_self, splitHCom,
      hi, ↓reduceIte, splitBank, HComState.mk.injEq, true_and, and_true]
    exact split_update_right (fun k : List ℕ => k.all (· < c) = true) _ _ (by simp [haux]) _
  · simp only [HComAndState.setOpened, Function.update_of_ne hq, splitHCom]

theorem splitHCom_setOpenedPairLoop_aux {c extCap : ℕ} {C : Finset (Fin 2)} (hF : HComAndState)
    (aux : Fin 2 → ℕ → Bool) (linY linA : ℕ → Bool → List ℕ)
    (es ys as : List Bool) :
    ∀ (n : ℕ) (hS : HComAndState),
      (∀ k < n, (linY k (es.getD k false)).all (· < c) = false) →
      (∀ k < n, (linA k (es.getD k false)).all (· < c) = false) →
      setOpenedPairLoop linY linA es ys as n (splitHCom c extCap C hS hF aux) =
        splitHCom c extCap C (setOpenedPairLoop linY linA es ys as n hS) hF aux
  | 0, _, _, _ => rfl
  | n + 1, hS, hY, hA => by
    dsimp only [setOpenedPairLoop]
    rw [splitHCom_setOpenedPairLoop_aux hF aux linY linA es ys as n hS
      (fun k hk => hY k (Nat.lt_succ_of_lt hk)) (fun k hk => hA k (Nat.lt_succ_of_lt hk)),
      splitHCom_setOpened_aux _ hF aux (hY n (Nat.lt_succ_self n)),
      splitHCom_setOpened_aux _ hF aux (hA n (Nat.lt_succ_self n))]

theorem splitHCom_setOpenedB2Loop_aux {c extCap : ℕ} {C : Finset (Fin 2)} (hF : HComAndState)
    (aux : Fin 2 → ℕ → Bool) (κ mId j : ℕ) (es ys as : List Bool) :
    ∀ (n : ℕ) (hS : HComAndState),
      setOpenedB2Loop c κ mId j es ys as n (splitHCom c extCap C hS hF aux) =
        splitHCom c extCap C (setOpenedB2Loop c κ mId j es ys as n hS) hF aux
  | 0, _ => rfl
  | n + 1, hS => by
    dsimp only [setOpenedB2Loop]
    rw [splitHCom_setOpenedB2Loop_aux hF aux κ mId j es ys as n hS]
    exact splitHCom_setOpened_aux _ hF aux (linB2_not_user _ _ _ _ _ _ _) _

theorem splitHCom_commit_user_honest {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hle : c ≤ extCap) (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C)
    {id : ℕ} (hid : id < c) (hnone : (hF.hcom.bank i).bits id = none) (b : Bool) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.commit id b)).2 =
      splitHCom c extCap C hS (hF.setBit i id b) aux := by
  rw [stepInput_commit_eq]
  simp only [splitHCom, hi, ↓reduceIte, splitBank, hid, lt_of_lt_of_le hid hle, hnone,
    Option.isNone_none, decide_true, Bool.and_self]
  refine hcomAnd_ext (fun q => ?_) rfl
  by_cases hq : q = i
  · rw [hq]; simp only [HComAndState.setBit, Function.update_self, hi, ↓reduceIte,
      HComState.mk.injEq, true_and, and_true]
    exact split_update_left (· < c) _ _ hid (some b)
  · simp only [HComAndState.setBit, Function.update_of_ne hq]

/-! ### `Sub0Frame` and pure `simSub0Pure` -/

/-- Monotonicity/frame property guaranteed by every `hComMulSimSub0` step on `(hS, hF)`. -/
structure Sub0Frame (C : Finset (Fin 2)) (hS hF hS' hF' : HComAndState) : Prop where
  honestBitsS : ∀ i, i ∉ C → (hS'.hcom.bank i).bits = (hS.hcom.bank i).bits
  honestOpenS : ∀ i, i ∉ C → (hS'.hcom.bank i).opened = (hS.hcom.bank i).opened
  honestBitsF : ∀ i, i ∉ C → (hF'.hcom.bank i).bits = (hF.hcom.bank i).bits
  bitsExtS : ∀ i, OptExt (hS.hcom.bank i).bits (hS'.hcom.bank i).bits
  openExtS : ∀ i, OptExt (hS.hcom.bank i).opened (hS'.hcom.bank i).opened
  bitsExtF : ∀ i, OptExt (hF.hcom.bank i).bits (hF'.hcom.bank i).bits

private theorem Sub0Frame.refl (C : Finset (Fin 2)) (hS hF : HComAndState) :
    Sub0Frame C hS hF hS hF :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => OptExt.refl _, fun _ => OptExt.refl _, fun _ => OptExt.refl _⟩

private theorem Sub0Frame.of_same_bits_open {C : Finset (Fin 2)} {hS hF hS' hF' : HComAndState}
    (hbS : ∀ i, (hS'.hcom.bank i).bits = (hS.hcom.bank i).bits)
    (hoS : ∀ i, (hS'.hcom.bank i).opened = (hS.hcom.bank i).opened)
    (hbF : ∀ i, (hF'.hcom.bank i).bits = (hF.hcom.bank i).bits) :
    Sub0Frame C hS hF hS' hF' :=
  ⟨fun i _ => hbS i, fun i _ => hoS i, fun i _ => hbF i,
    fun i => (hbS i).symm ▸ OptExt.refl _, fun i => (hoS i).symm ▸ OptExt.refl _,
    fun i => (hbF i).symm ▸ OptExt.refl _⟩

private theorem Sub0Frame.of_update_bank {C : Finset (Fin 2)} {hS hF : HComAndState}
    (s : Fin 2) {bS' bF' : HComState}
    (h1 : bS'.bits = (hS.hcom.bank s).bits) (h2 : bS'.opened = (hS.hcom.bank s).opened)
    (h3 : bF'.bits = (hF.hcom.bank s).bits) :
    Sub0Frame C hS hF
      { hS with hcom := { bank := Function.update hS.hcom.bank s bS' } }
      { hF with hcom := { bank := Function.update hF.hcom.bank s bF' } } :=
  Sub0Frame.of_same_bits_open
    (fun q => by by_cases hq : q = s <;> simp [hq, h1])
    (fun q => by by_cases hq : q = s <;> simp [hq, h2])
    (fun q => by by_cases hq : q = s <;> simp [hq, h3])

private theorem Sub0Frame.of_update_bank_if {C : Finset (Fin 2)} {hS hF : HComAndState}
    (s : Fin 2) (p : Prop) [Decidable p] {bS' bF' : HComState}
    (h1 : bS'.bits = (hS.hcom.bank s).bits) (h2 : bS'.opened = (hS.hcom.bank s).opened)
    (h3 : (if p then bF' else hF.hcom.bank s).bits = (hF.hcom.bank s).bits) :
    Sub0Frame C hS hF
      { hS with hcom := { bank := Function.update hS.hcom.bank s bS' } }
      (if p then { hF with hcom := { bank := Function.update hF.hcom.bank s bF' } } else hF) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h3 ⊢
  · exact Sub0Frame.of_update_bank s h1 h2 h3
  · simpa only [Function.update_eq_self] using Sub0Frame.of_update_bank s h1 h2 rfl

private theorem Sub0Frame.of_corrupt_bank {C : Finset (Fin 2)} {hS hF : HComAndState}
    {i : Fin 2} (hi : i ∈ C) {bS' bF' : HComState}
    (hbS : OptExt (hS.hcom.bank i).bits bS'.bits)
    (hoS : OptExt (hS.hcom.bank i).opened bS'.opened)
    (hbF : OptExt (hF.hcom.bank i).bits bF'.bits) :
    Sub0Frame C hS hF
      { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
      { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } where
  honestBitsS q hq := by simp [Function.update_of_ne (fun h : q = i => hq (h ▸ hi))]
  honestOpenS q hq := by simp [Function.update_of_ne (fun h : q = i => hq (h ▸ hi))]
  honestBitsF q hq := by simp [Function.update_of_ne (fun h : q = i => hq (h ▸ hi))]
  bitsExtS q := by by_cases hq : q = i <;> [simpa [hq] using hbS; simpa [hq] using OptExt.refl _]
  openExtS q := by by_cases hq : q = i <;> [simpa [hq] using hoS; simpa [hq] using OptExt.refl _]
  bitsExtF q := by by_cases hq : q = i <;> [simpa [hq] using hbF; simpa [hq] using OptExt.refl _]

private theorem Sub0Frame.of_corrupt_bank_if {C : Finset (Fin 2)} {hS hF : HComAndState}
    {i : Fin 2} (hi : i ∈ C) (p : Prop) [Decidable p] {bS' bF' : HComState}
    (hbS : OptExt (hS.hcom.bank i).bits bS'.bits)
    (hoS : OptExt (hS.hcom.bank i).opened bS'.opened)
    (hbF : OptExt (hF.hcom.bank i).bits (if p then bF' else hF.hcom.bank i).bits) :
    Sub0Frame C hS hF
      { hS with hcom := { bank := Function.update hS.hcom.bank i bS' } }
      (if p then { hF with hcom := { bank := Function.update hF.hcom.bank i bF' } } else hF) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at hbF ⊢
  · exact Sub0Frame.of_corrupt_bank hi hbS hoS hbF
  · simpa only [Function.update_eq_self] using Sub0Frame.of_corrupt_bank hi hbS hoS (OptExt.refl _)

/-- Pure deterministic effect of `hComMulSimSub0` composed with `fHComMul` on `(hS, hF)`. -/
@[expose] def simSub0Pure (c : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (hS hF : HComAndState) :
    RoutedNetR HComAndOutput (Option HComAndOutput) × HComAndState × HComAndState :=
  match subQ with
  | .inl (i, x) =>
    if i ∉ C then (.inl none, hS, hF)
    else
      let peer := 1 - i
      match x with
      | .commit id b =>
        (.inl none, (hS.stepInput i (.commit id b)).2,
          if id < c then (hF.stepInput i (.commit id b)).2 else hF)
      | .openLin ids =>
        (.inl none, (hS.stepInput i (.openLin ids)).2,
          if ids.all (· < c) then (hF.stepInput i (.openLin ids)).2 else hF)
      | .proveAnd idA idB idD =>
        (.inl none, (hS.stepInput i (.proveAnd idA idB idD)).2,
          if idA < c && idB < c && idD < c && hS.andSlots i idD == .idle then
            (hF.stepInput i (.proveAnd idA idB idD)).2 else hF)
      | .queryCommit id =>
        if peer ∉ C && id < c then (.inl (hF.stepInput i (.queryCommit id)).1, hS, hF)
        else (.inl (hS.stepInput i (.queryCommit id)).1, hS, hF)
      | .queryOpen ids =>
        if peer ∉ C && ids.all (· < c) then (.inl (hF.stepInput i (.queryOpen ids)).1, hS, hF)
        else (.inl (hS.stepInput i (.queryOpen ids)).1, hS, hF)
      | .queryAnd idA idB idD =>
        if peer ∉ C && idD < c then
          if idA < c && idB < c then (.inl (hF.stepInput i (.queryAnd idA idB idD)).1, hS, hF)
          else
            let o := (hF.stepBackdoor (.queryAnd peer idD)).1
            (.inl (if o == some .aborted || (hS.hcom.bank peer).aborted then some .aborted
              else none), hS, hF)
        else (.inl (hS.stepInput i (.queryAnd idA idB idD)).1, hS, hF)
  | .inr bq =>
    match bq with
    | .hcom ⟨sender, .queryCommit id⟩ =>
      (.inr (if sender ∉ C && id < c then (hF.stepBackdoor bq).1 else (hS.stepBackdoor bq).1),
        hS, hF)
    | .hcom ⟨sender, .queryOpen ids⟩ =>
      (.inr (if sender ∉ C && ids.all (· < c) then (hF.stepBackdoor bq).1
        else (hS.stepBackdoor bq).1), hS, hF)
    | .hcom ⟨_, .deliverCommit id⟩ =>
      (.inr none, (hS.stepBackdoor bq).2, if id < c then (hF.stepBackdoor bq).2 else hF)
    | .hcom ⟨_, .deliverOpen ids⟩ =>
      (.inr none, (hS.stepBackdoor bq).2, if ids.all (· < c) then (hF.stepBackdoor bq).2 else hF)
    | .hcom ⟨_, .abort⟩ =>
      (.inr none, (hS.stepBackdoor bq).2, (hF.stepBackdoor bq).2)
    | .queryAnd sender idD =>
      (.inr (if sender ∉ C && idD < c then (hF.stepBackdoor bq).1 else (hS.stepBackdoor bq).1),
        hS, hF)
    | .deliverAnd _ idD =>
      (.inr none, (hS.stepBackdoor bq).2, if idD < c then (hF.stepBackdoor bq).2 else hF)
    | .abortAnd sender idD =>
      let isVer := match hS.andSlots sender idD with | .verified _ _ => true | _ => false
      (.inr none, (hS.stepBackdoor bq).2,
        if idD < c && !(decide (sender ∈ C) && isVer) then (hF.stepBackdoor bq).2 else hF)

/-! ### Per-bank and per-slot `sub0` commutation -/

private theorem splitHCom_updateAnd_eq {c extCap : ℕ} {C : Finset (Fin 2)}
    (hS hF : HComAndState) (aux : Fin 2 → ℕ → Bool) (i : Fin 2) (idD : ℕ)
    (stR stS' stF' : AndSlotState)
    (heq : stR = if i ∈ C then stS' else if idD < c then stF' else stS') :
    (splitHCom c extCap C hS hF aux).setAnd i idD stR =
      splitHCom c extCap C (hS.setAnd i idD stS') (hF.setAnd i idD stF') aux :=
  hcomAnd_ext (fun _ => rfl) (funext fun q => funext fun k => by
    by_cases hq : q = i <;> by_cases hk : k = idD <;>
      simp [HComAndState.setAnd, splitHCom, hq, hk, heq])

private theorem splitHCom_updateAnd_if {c extCap : ℕ} {C : Finset (Fin 2)}
    (hS hF : HComAndState) (aux : Fin 2 → ℕ → Bool) (i : Fin 2) (idD : ℕ)
    (p : Prop) [Decidable p] (stR stS' stF' : AndSlotState)
    (heq : stR = if i ∈ C then stS' else
      if idD < c then (if p then stF' else hF.andSlots i idD) else stS') :
    (splitHCom c extCap C hS hF aux).setAnd i idD stR =
      splitHCom c extCap C (hS.setAnd i idD stS')
        (if p then hF.setAnd i idD stF' else hF) aux := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at heq ⊢
  · exact splitHCom_updateAnd_eq hS hF aux i idD stR stS' stF' heq
  · simpa only [SplitHComInv.setAnd_self] using
      splitHCom_updateAnd_eq hS hF aux i idD stR stS' (hF.andSlots i idD) heq

private def deliverAndSlot (ab : Bool) (st : AndSlotState) : AndSlotState :=
  if !ab then match st with | .pending a b => .verified a b | _ => st else st

private theorem stepBackdoor_deliverAnd_eq (h : HComAndState) (s : Fin 2) (idD : ℕ) :
    (h.stepBackdoor (.deliverAnd s idD)).2 =
      h.setAnd s idD (deliverAndSlot (h.hcom.bank s).aborted (h.andSlots s idD)) := by
  dsimp only [HComAndState.stepBackdoor, deliverAndSlot]
  cases hs : h.andSlots s idD <;> split_ifs <;>
    simp [← hs, SplitHComInv.setAnd_self]

private def abortAndSlot (st : AndSlotState) : AndSlotState :=
  match st with | .verified a b => .verified a b | _ => .aborted

private theorem stepBackdoor_abortAnd_eq (h : HComAndState) (s : Fin 2) (idD : ℕ) :
    (h.stepBackdoor (.abortAnd s idD)).2 = h.setAnd s idD (abortAndSlot (h.andSlots s idD)) := by
  dsimp only [HComAndState.stepBackdoor, abortAndSlot]
  cases hs : h.andSlots s idD <;> simp [← hs, SplitHComInv.setAnd_self]

private theorem queryAnd_fst_congr {h₁ h₂ : HComAndState} (i : Fin 2) (a b d : ℕ)
    (hs : h₁.andSlots (1 - i) d = h₂.andSlots (1 - i) d)
    (ha : (h₁.hcom.bank (1 - i)).aborted = (h₂.hcom.bank (1 - i)).aborted) :
    (h₁.stepInput i (.queryAnd a b d)).1 = (h₂.stepInput i (.queryAnd a b d)).1 := by
  dsimp only [HComAndState.stepInput]
  rw [hs, ha]
  rcases h₂.andSlots (1 - i) d with _ | _ | _ | _
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · dsimp only
    split_ifs <;> rfl
  · rfl

private theorem back_queryAnd_fst_congr {h₁ h₂ : HComAndState} (s : Fin 2) (d : ℕ)
    (hs : h₁.andSlots s d = h₂.andSlots s d)
    (ha : (h₁.hcom.bank s).aborted = (h₂.hcom.bank s).aborted) :
    (h₁.stepBackdoor (.queryAnd s d)).1 = (h₂.stepBackdoor (.queryAnd s d)).1 := by
  dsimp only [HComAndState.stepBackdoor]
  rw [hs, ha]
  cases h₂.andSlots s d <;> rfl

private theorem stepInput_proveAnd_eq (h : HComAndState) (i : Fin 2) (a b d : ℕ) :
    (h.stepInput i (.proveAnd a b d)).2 =
      h.setAnd i d (if h.andSlots i d = .idle && h.andHolds i a b d
        then .pending a b else h.andSlots i d) := by
  dsimp only [HComAndState.stepInput]
  split_ifs <;> [rfl; exact (SplitHComInv.setAnd_self h i d).symm]

private theorem splitHCom_sub0_inl {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool)
    {i : Fin 2} (hi : i ∈ C) (x : HComAndInput) :
    let r := simSub0Pure c C (.inl (i, x)) hS hF
    routedPure C HComAndState.stepInput HComAndState.stepBackdoor (.inl (i, x))
        (splitHCom c extCap C hS hF aux) =
      (r.1, splitHCom c extCap C r.2.1 r.2.2 aux) := by
  rw [routedPure_inl_of_mem _ _ hi]
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [simSub0Pure]
    refine Prod.ext (by simp [hi, (hcomAnd_stepInput_fst_none i _).1,
        (hcomAnd_stepInput_fst_none i _).2.1]) ?_
    simp only [hi, not_true_eq_false, ↓reduceIte, HComAndState.stepInput,
      HCom2State.stepInput, splitHCom_bank_of_mem hi]
    exact splitHCom_updateBank_if hS hF aux i _ _ _ _ (by simp [hi])
  | proveAnd a b d =>
    dsimp only [simSub0Pure]
    refine Prod.ext (by simp [hi, (hcomAnd_stepInput_fst_none i _).2.2]) ?_
    simp only [hi, not_true_eq_false, ↓reduceIte, stepInput_proveAnd_eq,
      show (splitHCom c extCap C hS hF aux).andSlots i d = hS.andSlots i d by simp [splitHCom, hi],
      show (splitHCom c extCap C hS hF aux).andHolds i a b d = hS.andHolds i a b d by
        simp [HComAndState.andHolds, splitHCom_bank_of_mem hi]]
    exact splitHCom_updateAnd_if hS hF aux i d _ _ _ _ (by simp [hi])
  | queryCommit id =>
    dsimp only [simSub0Pure]
    by_cases hp : (1 - i) ∈ C <;> by_cases hid : id < c <;>
      simp only [hi, hp, hid, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
        Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, splitHCom, splitBank,
        hInv.abortedEq]
  | queryOpen ids =>
    dsimp only [simSub0Pure]
    by_cases hp : (1 - i) ∈ C <;> cases hall : ids.all (· < c) <;>
      simp only [hi, hp, hall, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
        Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, splitHCom, splitBank,
        hInv.abortedEq]
  | queryAnd a b d =>
    intro r
    have hsnd : r.2 = (hS, hF) := by
      dsimp only [r, simSub0Pure]
      simp only [hi, not_true_eq_false, ↓reduceIte]
      split_ifs <;> rfl
    rw [show r.2.1 = hS from congrArg Prod.fst hsnd, show r.2.2 = hF from congrArg Prod.snd hsnd]
    refine Prod.ext ?_ ((hcomAnd_stepInput_snd_query i _).2.2 a b d)
    dsimp only [r, simSub0Pure]
    simp only [hi, not_true_eq_false, ↓reduceIte]
    by_cases hpd : (1 - i) ∉ C ∧ d < c
    · obtain ⟨hp, hd⟩ := hpd
      simp only [hp, hd, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      by_cases hab : a < c ∧ b < c
      · simp only [hab.1, hab.2, decide_true, Bool.and_self, ↓reduceIte]
        exact congrArg Sum.inl (queryAnd_fst_congr i a b d (by simp [splitHCom, hp, hd])
          (by simp [splitHCom, splitBank, hp]))
      · have hbf : (decide (a < c) && decide (b < c)) = false := by grind
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        refine congrArg Sum.inl ?_
        simp only [HComAndState.stepInput, HComAndState.stepBackdoor, splitHCom, splitBank, hp, hd,
          hInv.abortedEq (1 - i)]
        cases hs : hF.andSlots (1 - i) d with
        | idle | pending _ _ | aborted => cases (hF.hcom.bank (1 - i)).aborted <;> simp
        | verified a' b' =>
          have ⟨ha', hb'⟩ := (hInv.andSlot (1 - i) d hd).1 hp a' b' (Or.inr hs)
          have hne : (decide (a' = a) && decide (b' = b)) = false := by grind
          cases (hF.hcom.bank (1 - i)).aborted <;> simp [hne]
    · have hpf : (decide ((1 - i) ∉ C) && decide (d < c)) = false :=
        Bool.eq_false_iff.mpr fun h => hpd (by simpa [Bool.and_eq_true, decide_eq_true_eq] using h)
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Sum.inl (queryAnd_fst_congr i a b d
        (by by_cases hp : (1 - i) ∈ C <;> simp_all [splitHCom])
        (splitHCom_aborted_eq_S hInv aux (1 - i)))

private theorem split_deliver_field {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {ab : Bool} (gS gF : Bool) (fS fF : α → Bool) (x : α) :
    (if (!ab && if P x then gF else gS) = true then
        Function.update (fun k => if P k then fF k else fS k) x true
      else fun k => if P k then fF k else fS k) =
    fun k =>
      if P k then
        (if P x then if (!ab && gF) = true then Function.update fF x true else fF else fF) k
      else (if (!ab && gS) = true then Function.update fS x true else fS) k := by
  funext k
  by_cases hke : k = x <;> by_cases hx : P x <;> by_cases hk : P k <;>
    cases ab <;> cases gF <;> cases gS <;> simp_all

private theorem HComState.back_deliver_eq (b : HComState) :
    (∀ id, (b.stepBackdoor (.deliverCommit id)).2 =
      { b with comDelivered := if !b.aborted && (b.bits id).isSome
        then Function.update b.comDelivered id true else b.comDelivered }) ∧
    (∀ ids, (b.stepBackdoor (.deliverOpen ids)).2 =
      { b with openDelivered := if !b.aborted && (b.opened ids).isSome
        then Function.update b.openDelivered ids true else b.openDelivered }) :=
  ⟨fun _ => by dsimp only [HComState.stepBackdoor]; split_ifs <;> rfl,
   fun _ => by dsimp only [HComState.stepBackdoor]; split_ifs <;> rfl⟩

private theorem splitBank_back_deliver {c extCap : ℕ} (bS bF : HComState) (aux : ℕ → Bool)
    (hab : bS.aborted = bF.aborted) :
    (∀ id, ((splitBank c extCap bS bF aux).stepBackdoor (.deliverCommit id)).2 =
      splitBank c extCap (bS.stepBackdoor (.deliverCommit id)).2
        (if id < c then (bF.stepBackdoor (.deliverCommit id)).2 else bF) aux) ∧
    (∀ ids, ((splitBank c extCap bS bF aux).stepBackdoor (.deliverOpen ids)).2 =
      splitBank c extCap (bS.stepBackdoor (.deliverOpen ids)).2
        (if ids.all (· < c) then (bF.stepBackdoor (.deliverOpen ids)).2 else bF) aux) :=
  ⟨fun id => by
    rw [(HComState.back_deliver_eq _).1, (HComState.back_deliver_eq bS).1,
      (HComState.back_deliver_eq bF).1]
    simp only [splitBank, ← hab,
      show (if id < c then bF.bits id else (bS.bits id).map fun _ => aux id).isSome =
        if id < c then (bF.bits id).isSome else (bS.bits id).isSome by split_ifs <;> simp,
      split_deliver_field (· < c) _ _ _ _ id]
    by_cases hid : id < c <;> simp [hid, hab],
   fun ids => by
    rw [(HComState.back_deliver_eq _).2, (HComState.back_deliver_eq bS).2,
      (HComState.back_deliver_eq bF).2]
    simp only [splitBank, ← hab,
      show (if ids.all (· < c) = true then bF.opened ids else bS.opened ids).isSome =
        if ids.all (· < c) = true then (bF.opened ids).isSome else (bS.opened ids).isSome by
        split_ifs <;> rfl,
      split_deliver_field (fun l : List ℕ => l.all (· < c) = true) _ _ _ _ ids]
    by_cases hall : ids.all (· < c) = true <;> simp [hall, hab]⟩

private theorem splitHCom_sub0_inr {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (bq : HComAndBackdoor) :
    let r := simSub0Pure c C (.inr bq) hS hF
    routedPure C HComAndState.stepInput HComAndState.stepBackdoor (.inr bq)
        (splitHCom c extCap C hS hF aux) =
      (r.1, splitHCom c extCap C r.2.1 r.2.2 aux) := by
  rw [routedPure_inr]
  dsimp only [simSub0Pure]
  cases bq with
  | hcom b =>
    rcases b with ⟨s, cmd⟩
    cases cmd with
    | queryCommit id =>
      dsimp only
      refine Prod.ext (congrArg Sum.inr ?_) ((hcomAnd_stepBackdoor_snd_query _).1 s id)
      by_cases hs : s ∈ C <;> by_cases hid : id < c <;>
        simp only [hs, hid, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor, splitHCom,
          splitBank, Option.isSome_map, hInv.abortedEq]
    | queryOpen ids =>
      dsimp only
      refine Prod.ext (congrArg Sum.inr ?_) ((hcomAnd_stepBackdoor_snd_query _).2.1 s ids)
      by_cases hs : s ∈ C <;> cases hall : ids.all (· < c) <;>
        simp only [hs, hall, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor, splitHCom,
          splitBank, hInv.abortedEq]
    | deliverCommit id =>
      refine Prod.ext (congrArg Sum.inr ((hcomAnd_stepBackdoor_fst_none _).1 s id))
        (splitHCom_updateBank_if hS hF aux s (id < c) _ _ _ ?_)
      by_cases hs : s ∈ C <;>
        simp [splitHCom, hs, (splitBank_back_deliver _ _ (aux s) (hInv.abortedEq s)).1 id]
    | deliverOpen ids =>
      refine Prod.ext (congrArg Sum.inr ((hcomAnd_stepBackdoor_fst_none _).2.1 s ids))
        (splitHCom_updateBank_if hS hF aux s (ids.all (· < c) = true) _ _ _ ?_)
      by_cases hs : s ∈ C <;>
        simp [splitHCom, hs, (splitBank_back_deliver _ _ (aux s) (hInv.abortedEq s)).2 ids]
    | abort =>
      refine Prod.ext rfl (splitHCom_updateBank_eq hS hF aux s _ _ _ ?_)
      by_cases hs : s ∈ C <;> simp [splitHCom, splitBank, HComState.stepBackdoor, hs]
  | queryAnd s idD =>
    dsimp only
    refine Prod.ext (congrArg Sum.inr ?_) ((hcomAnd_stepBackdoor_snd_query _).2.2 s idD)
    by_cases hs : s ∈ C <;> by_cases hid : idD < c <;>
      simp only [hs, hid, not_true_eq_false, not_false_eq_true, decide_true,
        decide_false, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] <;>
      exact back_queryAnd_fst_congr s idD (by simp [splitHCom, hs, hid])
        (by simp [splitHCom, splitBank, hs, hInv.abortedEq])
  | deliverAnd s idD =>
    simp only [stepBackdoor_deliverAnd_eq]
    refine Prod.ext (congrArg Sum.inr ((hcomAnd_stepBackdoor_fst_none _).2.2.2.1 s idD))
      (splitHCom_updateAnd_if hS hF aux s idD (idD < c) _ _ _ ?_)
    by_cases hs : s ∈ C <;> by_cases hid : idD < c <;>
      simp [splitHCom, splitBank, hs, hid, hInv.abortedEq]
  | abortAnd s idD =>
    simp only [stepBackdoor_abortAnd_eq]
    refine Prod.ext (congrArg Sum.inr ((hcomAnd_stepBackdoor_fst_none _).2.2.2.2 s idD))
      (splitHCom_updateAnd_if hS hF aux s idD _ _ _ _ ?_)
    by_cases hs : s ∈ C <;> by_cases hid : idD < c <;> simp [splitHCom, hs, hid]

/-- Universal subroutine-`0` step commutation for `splitHCom` across all `C : Finset (Fin 2)`. -/
theorem splitHCom_sub0_step {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    routedPure C HComAndState.stepInput HComAndState.stepBackdoor subQ
        (splitHCom c extCap C hS hF aux) =
      let (resp, hS', hF') := simSub0Pure c C subQ hS hF
      (resp, splitHCom c extCap C hS' hF' aux) := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · exact splitHCom_sub0_inl hInv aux hi x
    · simp [routedPure, routeNet, hi, simSub0Pure]
  · exact splitHCom_sub0_inr hInv aux bq

/-! ### Per-bank and per-slot `sub0` invariant preservation -/

private theorem MulBankInv.commit_corrupt {c extCap : ℕ} {P : Prop} {bS bF : HComState}
    (hle : c ≤ extCap) (hP : P) (hb : MulBankInv c extCap P bS bF) (id : ℕ) (v : Bool) :
    let bS' := (bS.stepSender (.commit id v)).2
    let bF' := if id < c then (bF.stepSender (.commit id v)).2 else bF
    MulBankInv c extCap P bS' bF' ∧ OptExt bS.bits bS'.bits ∧ bS'.opened = bS.opened ∧
      OptExt bF.bits bF'.bits := by
  intro bS' bF'
  dsimp only [bS', bF', HComState.stepSender]
  rw [hb.capS, hb.capF]
  by_cases hc : (decide (id < extCap) && (bS.bits id).isNone) = true
  · have ⟨_, hn⟩ : id < extCap ∧ bS.bits id = none := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hc
    have heS := OptExt.update_of_none hn v
    have hos (_ : P) l w hw := openSound_of_optExt (b₂ := { bS with cap := extCap, bits := _ })
      heS (hb.cOpenSound hP l w hw).1 (hb.cOpenSound hP l w hw).2
    simp only [hc, ↓reduceIte]
    by_cases hid : id < c
    · have hag := hb.cBits hP id hid
      simp only [hid, ← hag, hn, Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
      exact ⟨{ hb with
        capF := rfl, capS := rfl, comDelivS := fun k hk => heS.isSome (hb.comDelivS k hk),
        bitsOutF := fun k hk =>
          if hke : k = id then hke ▸ hid else hb.bitsOutF k (by simpa [hke] using hk),
        cBits := fun _ k hk => by by_cases hke : k = id <;> simp [hke, hb.cBits hP k hk],
        cOpenSound := hos }, heS, trivial, OptExt.update_of_none (hag.symm.trans hn) v⟩
    · simp only [hid, ↓reduceIte]
      exact ⟨{ hb with
        capS := rfl, comDelivS := fun k hk => heS.isSome (hb.comDelivS k hk),
        cBits := fun _ k hk => by simp [show k ≠ id from fun h => hid (h ▸ hk), hb.cBits hP k hk],
        cOpenSound := hos }, heS, trivial, OptExt.refl _⟩
  · have hcf (hid : id < c) : ¬bF.bits id = none := fun h =>
      hc (by rw [← hb.cBits hP id hid] at h; simp [lt_of_lt_of_le hid hle, h])
    by_cases hid : id < c <;>
      simp [Bool.eq_false_iff.mpr hc, hid, hcf, hb, OptExt.refl]

private theorem MulBankInv.openLin_corrupt {c extCap : ℕ} {P : Prop} {bS bF : HComState}
    (hP : P) (hb : MulBankInv c extCap P bS bF) (ids : List ℕ) :
    let bS' := (bS.stepSender (.openLin ids)).2
    let bF' := if ids.all (· < c) then (bF.stepSender (.openLin ids)).2 else bF
    MulBankInv c extCap P bS' bF' ∧ bS'.bits = bS.bits ∧ OptExt bS.opened bS'.opened ∧
      bF'.bits = bF.bits := by
  intro bS' bF'
  dsimp only [bS', bF', HComState.stepSender]
  have hF_eq (hall : ids.all (· < c) = true) :
      bF.allCommitted ids = bS.allCommitted ids ∧ xorBits bF.bits ids = xorBits bS.bits ids :=
    let hm : ∀ k ∈ ids, k < c := by simpa [List.all_eq_true] using hall
    ⟨allCommitted_congr fun k hk => by rw [hb.cBits hP k (hm k hk)],
      xorBits_congr fun k hk => (hb.cBits hP k (hm k hk)).symm⟩
  by_cases hc : bS.allCommitted ids = true
  · have heO : OptExt bS.opened (Function.update bS.opened ids (some (xorBits bS.bits ids))) :=
      OptExt.update_of_eq fun a ha => (hb.cOpenSound hP ids a ha).2.symm
    have hsnd (_ : P) (l : List ℕ) (w : Bool)
        (hw : Function.update bS.opened ids (some (xorBits bS.bits ids)) l = some w) :
        bS.allCommitted l = true ∧ xorBits bS.bits l = w :=
      if hl : l = ids then hl ▸ ⟨hc, by simpa [hl] using hw⟩
      else hb.cOpenSound hP l w (by simpa [hl] using hw)
    by_cases hall : ids.all (· < c) = true
    · simp only [hc, hall, (hF_eq hall).1, (hF_eq hall).2, ↓reduceIte]
      exact ⟨{ hb with
        cOpen := fun _ l hl => by by_cases hle : l = ids <;> simp [hle, hb.cOpen hP l hl],
        cOpenSound := hsnd }, trivial, heO, trivial⟩
    · simp only [hc, hall, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ hb with
        cOpen := fun _ l hl => by simp [show l ≠ ids from fun h => hall (h ▸ hl), hb.cOpen hP l hl],
        cOpenSound := hsnd }, trivial, heO, trivial⟩
  · by_cases hall : ids.all (· < c) = true <;>
      simp [Bool.eq_false_iff.mpr hc, hall, hF_eq, hb, OptExt.refl]

private theorem cond_deliver_agree {α : Type*} [DecidableEq α] {P : Prop} {Q : α → Prop}
    [DecidablePred Q] {cS cF : Bool} {fS fF : α → Bool} {x : α}
    (hfg : P → ∀ k, Q k → fS k = fF k) (hc : P → Q x → cS = cF) :
    P → ∀ k, Q k →
      (if cS = true then Function.update fS x true else fS) k =
      (if Q x then if cF = true then Function.update fF x true else fF else fF) k := by
  intro hP k hk
  by_cases hx : Q x
  · rw [hc hP hx]
    by_cases hke : k = x <;> cases cF <;> simp_all
  · have hne : k ≠ x := fun h => hx (h ▸ hk)
    cases cS <;> simp [hx, hne, hfg hP k hk]

private theorem MulBankInv.back_deliver {c extCap : ℕ} {P : Prop} {bS bF : HComState}
    (hb : MulBankInv c extCap P bS bF) (cmd : HComBackdoor) :
    let bS' := (bS.stepBackdoor cmd).2
    let bF' := match cmd with
      | .deliverCommit id => if id < c then (bF.stepBackdoor cmd).2 else bF
      | .deliverOpen ids => if ids.all (· < c) then (bF.stepBackdoor cmd).2 else bF
      | .abort => (bF.stepBackdoor cmd).2
      | _ => bF
    MulBankInv c extCap P bS' bF' ∧ bS'.bits = bS.bits ∧ bS'.opened = bS.opened ∧
      bF'.bits = bF.bits := by
  cases cmd with
  | queryCommit _ | queryOpen _ => exact ⟨hb, rfl, rfl, rfl⟩
  | abort => exact ⟨{ hb with abortedEq := rfl }, rfl, rfl, rfl⟩
  | deliverCommit id =>
    dsimp only [HComState.stepBackdoor]
    have hcd k (hk : (if (!bS.aborted && (bS.bits id).isSome) = true then
        Function.update bS.comDelivered id true else bS.comDelivered) k = true) :
        (bS.bits k).isSome = true := by
      split_ifs at hk with h1
      · by_cases hke : k = id
        · exact hke ▸ ((Bool.and_eq_true _ _).mp h1).2
        · exact hb.comDelivS k (by simpa [hke] using hk)
      · exact hb.comDelivS k hk
    have hEq := cond_deliver_agree (P := P) (Q := (· < c))
      (cS := (!bS.aborted && (bS.bits id).isSome)) (cF := (!bF.aborted && (bF.bits id).isSome))
      (x := id) hb.cComDeliv fun hP hid => by rw [hb.abortedEq, hb.cBits hP id hid]
    refine ⟨?_, by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
    by_cases hid : id < c <;> simp only [hid, ↓reduceIte] at hEq ⊢ <;>
      split_ifs at hcd hEq ⊢ <;> exact { hb with comDelivS := hcd, cComDeliv := hEq }
  | deliverOpen ids =>
    dsimp only [HComState.stepBackdoor]
    have hEq := cond_deliver_agree (P := P) (Q := fun l : List ℕ => l.all (· < c) = true)
      (cS := (!bS.aborted && (bS.opened ids).isSome))
      (cF := (!bF.aborted && (bF.opened ids).isSome))
      (x := ids) hb.cOpenDeliv fun hP hall => by rw [hb.abortedEq, hb.cOpen hP ids hall]
    refine ⟨?_, by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
    by_cases hall : ids.all (· < c) = true <;>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hEq ⊢ <;>
      split_ifs at hEq ⊢ <;> exact { hb with cOpenDeliv := hEq }

private theorem AndSlotInv.deliver {c : ℕ} {P : Prop} {stS stF : AndSlotState}
    (h : AndSlotInv c P stS stF) (ab : Bool) :
    AndSlotInv c P (deliverAndSlot ab stS) (deliverAndSlot ab stF) := by
  cases ab
  · refine ⟨fun hP a b hs => ?_, fun hP => ?_⟩
    · cases hf : stF <;> simp only [hf, deliverAndSlot, Bool.not_false, ↓reduceIte] at hs
      all_goals rcases hs with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · exact h.1 hP a b (Or.inl hf)
      · exact h.1 hP a b (Or.inr hf)
    · rcases h.2 hP with rfl | ⟨rfl, a, b, hge, rfl | rfl⟩
      · exact Or.inl rfl
      all_goals exact Or.inr ⟨rfl, a, b, hge, Or.inr rfl⟩
  · exact h

private theorem AndSlotInv.abort {c : ℕ} {P : Prop} [Decidable P] {stS stF : AndSlotState}
    (h : AndSlotInv c P stS stF) :
    AndSlotInv c P (abortAndSlot stS)
      (if !(decide P && match stS with | .verified _ _ => true | _ => false) then
        abortAndSlot stF else stF) := by
  by_cases hP : P
  · simp only [decide_eq_true hP, Bool.true_and]
    refine ⟨fun hn => (hn hP).elim, fun _ => ?_⟩
    rcases h.2 hP with rfl | ⟨rfl, a, b, hge, rfl | rfl⟩
    · cases stS <;> simp [abortAndSlot, CorruptAndRel]
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, a, b, hge, Or.inr rfl⟩
  · simp only [decide_eq_false hP, Bool.false_and, Bool.not_false, ↓reduceIte]
    refine ⟨fun _ a b hs => ?_, fun hp => (hP hp).elim⟩
    cases hf : stF <;> simp only [hf, abortAndSlot] at hs <;> rcases hs with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    exact h.1 hP _ _ (Or.inr hf)

private theorem splitHCom_sub0_inv_inl {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) {i : Fin 2} (hi : i ∈ C) (x : HComAndInput) :
    let st := (simSub0Pure c C (.inl (i, x)) hS hF).2
    SplitHComInv c extCap C st.1 st.2 ∧ Sub0Frame C hS hF st.1 st.2 := by
  cases x with
  | commit id b =>
    obtain ⟨hb, heS, hoS, heF⟩ := (hInv.bank i).commit_corrupt hInv.leCap hi id b
    simp only [simSub0Pure, hi, not_true_eq_false, ↓reduceIte, HComAndState.stepInput,
      HCom2State.stepInput]
    exact ⟨hInv.updateBank_if i (id < c) hb,
      Sub0Frame.of_corrupt_bank_if hi (id < c) heS (hoS ▸ OptExt.refl _) heF⟩
  | openLin ids =>
    obtain ⟨hb, hbS, heO, hbF⟩ := (hInv.bank i).openLin_corrupt hi ids
    simp only [simSub0Pure, hi, not_true_eq_false, ↓reduceIte, HComAndState.stepInput,
      HCom2State.stepInput]
    exact ⟨hInv.updateBank_if i (ids.all (· < c) = true) hb,
      Sub0Frame.of_corrupt_bank_if hi (ids.all (· < c) = true)
        (hbS ▸ OptExt.refl _) heO (hbF ▸ OptExt.refl _)⟩
  | proveAnd a b d =>
    simp only [simSub0Pure, hi, not_true_eq_false, ↓reduceIte, stepInput_proveAnd_eq]
    have hFidle (hd : d < c) (hidle : hS.andSlots i d = .idle) : hF.andSlots i d = .idle := by
      rcases (hInv.andSlot i d hd).2 hi with he | ⟨hf, _⟩ <;> [exact he ▸ hidle; exact hf]
    refine ⟨hInv.updateAnd_if i d _ fun hd => ⟨fun hn => (hn hi).elim, fun _ => ?_⟩,
      Sub0Frame.of_same_bits_open (fun _ => rfl) (fun _ => rfl) (fun _ => by split_ifs <;> rfl)⟩
    by_cases hg : (decide (a < c) && decide (b < c) && decide (d < c) &&
        (hS.andSlots i d == .idle)) = true
    · have ⟨⟨⟨ha, hb⟩, _⟩, hidle⟩ : ((a < c ∧ b < c) ∧ d < c) ∧ hS.andSlots i d = .idle := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hg
      have hh : hS.andHolds i a b d = hF.andHolds i a b d := by
        simp only [HComAndState.andHolds, bitsAndHolds, hInv.corruptBits i hi a ha,
          hInv.corruptBits i hi b hb, hInv.corruptBits i hi d hd]
      exact Or.inl (by simp [ha, hb, hd, hidle, hFidle hd hidle, hh])
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hc
      · have hidle : hS.andSlots i d = .idle := by
          simpa [decide_eq_true_eq] using ((Bool.and_eq_true _ _).mp hc).1
        exact Or.inr ⟨hFidle hd hidle, a, b, by grind, Or.inl rfl⟩
      · exact (hInv.andSlot i d hd).2 hi
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    simp only [simSub0Pure, hi, not_true_eq_false, ↓reduceIte]
    split_ifs <;> exact ⟨hInv, Sub0Frame.refl C hS hF⟩

private theorem splitHCom_sub0_inv_inr {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (bq : HComAndBackdoor) :
    let st := (simSub0Pure c C (.inr bq) hS hF).2
    SplitHComInv c extCap C st.1 st.2 ∧ Sub0Frame C hS hF st.1 st.2 := by
  cases bq with
  | hcom b =>
    rcases b with ⟨s, cmd⟩
    obtain ⟨hb, hbS, hoS, hbF⟩ := (hInv.bank s).back_deliver cmd
    cases cmd with
    | queryCommit _ | queryOpen _ => exact ⟨hInv, Sub0Frame.refl C hS hF⟩
    | abort => exact ⟨hInv.updateBank s hb, Sub0Frame.of_update_bank s hbS hoS hbF⟩
    | deliverCommit id =>
      dsimp only [simSub0Pure, HComAndState.stepBackdoor, HCom2State.stepBackdoor]
      exact ⟨hInv.updateBank_if s (id < c) hb, Sub0Frame.of_update_bank_if s (id < c) hbS hoS hbF⟩
    | deliverOpen ids =>
      dsimp only [simSub0Pure, HComAndState.stepBackdoor, HCom2State.stepBackdoor]
      exact ⟨hInv.updateBank_if s (ids.all (· < c) = true) hb,
        Sub0Frame.of_update_bank_if s (ids.all (· < c) = true) hbS hoS hbF⟩
  | queryAnd _ _ => exact ⟨hInv, Sub0Frame.refl C hS hF⟩
  | deliverAnd s idD =>
    simp only [simSub0Pure, stepBackdoor_deliverAnd_eq]
    exact ⟨hInv.updateAnd_if s idD (idD < c) fun hid => by
        simp only [hid, ↓reduceIte]
        exact (hInv.abortedEq s) ▸ (hInv.andSlot s idD hid).deliver _,
      Sub0Frame.of_same_bits_open (fun _ => rfl) (fun _ => rfl) (fun _ => by split_ifs <;> rfl)⟩
  | abortAnd s idD =>
    simp only [simSub0Pure, stepBackdoor_abortAnd_eq]
    refine ⟨hInv.updateAnd_if s idD _ fun hid => ?_,
      Sub0Frame.of_same_bits_open (fun _ => rfl) (fun _ => rfl) (fun _ => by split_ifs <;> rfl)⟩
    have ha := hInv.andSlot s idD hid
    cases hst : hS.andSlots s idD <;> rw [hst] at ha <;>
      simpa only [hid, decide_true, Bool.true_and] using ha.abort

/-- Every `simSub0Pure` step preserves `SplitHComInv` and satisfies `Sub0Frame`. -/
theorem splitHCom_sub0_inv {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    let (_, hS', hF') := simSub0Pure c C subQ hS hF
    SplitHComInv c extCap C hS' hF' ∧ Sub0Frame C hS hF hS' hF' := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · exact splitHCom_sub0_inv_inl hInv hi x
    · simp only [simSub0Pure, hi, not_false_eq_true, ↓reduceIte]
      exact ⟨hInv, Sub0Frame.refl C hS hF⟩
  · exact splitHCom_sub0_inv_inr hInv bq

/-! ### Honest user-port `fHComAnd` commutation and auxiliary list helpers -/

/-- Commutation of honest user `openLin` on `splitHCom` for in-range user IDs. -/
theorem splitHCom_openLin_user_honest {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C) {ids : List ℕ}
    (hall : ids.all (· < c) = true) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.openLin ids)).2 =
      splitHCom c extCap C hS (hF.stepInput i (.openLin ids)).2 aux := by
  have hmem : ∀ k ∈ ids, k < c := by simpa [List.all_eq_true] using hall
  have hcEq : ((splitHCom c extCap C hS hF aux).hcom.bank i).allCommitted ids =
      (hF.hcom.bank i).allCommitted ids :=
    allCommitted_congr fun k hk =>
      congrArg Option.isSome (splitHCom_bits_user_honest hi (hmem k hk))
  by_cases hcom : (hF.hcom.bank i).allCommitted ids = true
  · rw [stepInput_openLin_eq_setOpened (hcEq.trans hcom)
      (xorBits_congr fun k hk => splitHCom_bits_user_honest hi (hmem k hk)),
      stepInput_openLin_eq_setOpened hcom rfl]
    refine hcomAnd_ext (fun q => ?_) rfl
    by_cases hq : q = i
    · subst hq
      simp only [HComAndState.setOpened, Function.update_self, splitHCom, hi, ↓reduceIte,
        splitBank, HComState.mk.injEq, true_and, and_true]
      exact split_update_left (fun l : List ℕ => l.all (· < c) = true) _ _ hall _
    · simp only [HComAndState.setOpened, Function.update_of_ne hq, splitHCom]
  · simp [stepInput_openLin_eq, hcEq, Bool.eq_false_iff.mpr hcom]

theorem splitHCom_queryCommit_user {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (i : Fin 2)
    {id : ℕ} (hid : id < c) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.queryCommit id)).1 =
      (hF.stepInput i (.queryCommit id)).1 := by
  by_cases hp : (1 - i) ∈ C <;> simp [HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepReceiver, splitHCom, splitBank, hp, hid, (hInv.bank _).cComDeliv, hInv.abortedEq]

theorem splitHCom_queryOpen_user {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (i : Fin 2)
    {ids : List ℕ} (hall : ids.all (· < c) = true) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.queryOpen ids)).1 =
      (hF.stepInput i (.queryOpen ids)).1 := by
  by_cases hp : (1 - i) ∈ C
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, splitHCom, hp,
      ↓reduceIte, (hInv.bank _).cOpenDeliv hp ids hall, (hInv.bank _).cOpen hp ids hall,
      hInv.abortedEq]
  · simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver, splitHCom,
      splitBank, hp, hall, ↓reduceIte]

theorem splitHCom_proveAnd_user_honest {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (aux : Fin 2 → ℕ → Bool) {i : Fin 2} (hi : i ∉ C)
    {idA idB idD : ℕ} (ha : idA < c) (hb : idB < c) (hd : idD < c) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.proveAnd idA idB idD)).2 =
      splitHCom c extCap C hS (hF.stepInput i (.proveAnd idA idB idD)).2 aux := by
  simp only [stepInput_proveAnd_eq,
    show (splitHCom c extCap C hS hF aux).andSlots i idD = hF.andSlots i idD by
      simp [splitHCom, hi, hd],
    show (splitHCom c extCap C hS hF aux).andHolds i idA idB idD = hF.andHolds i idA idB idD by
      simp [HComAndState.andHolds, bitsAndHolds, splitHCom_bits_user_honest hi ha,
        splitHCom_bits_user_honest hi hb, splitHCom_bits_user_honest hi hd]]
  simpa [SplitHComInv.setAnd_self] using
    splitHCom_updateAnd_eq hS hF aux i idD _ (hS.andSlots i idD) _ (by simp [hi, hd])

theorem splitHCom_queryAnd_user {c extCap : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    (hInv : SplitHComInv c extCap C hS hF) (aux : Fin 2 → ℕ → Bool) (i : Fin 2)
    {idA idB idD : ℕ} (ha : idA < c) (hb : idB < c) (hd : idD < c) :
    ((splitHCom c extCap C hS hF aux).stepInput i (.queryAnd idA idB idD)).1 =
      (hF.stepInput i (.queryAnd idA idB idD)).1 := by
  by_cases hp : (1 - i) ∈ C
  · rcases (hInv.andSlot (1 - i) idD hd).2 hp with heq | ⟨hf, a, b, hge, hs | hs⟩
    · exact queryAnd_fst_congr i idA idB idD
        (by simp [splitHCom, hp, heq]) (by simp [splitHCom, hp, hInv.abortedEq])
    · simp [HComAndState.stepInput, splitHCom, hp, hs, hf, hInv.abortedEq]
    · have hne : (decide (a = idA) && decide (b = idB)) = false := by grind
      simp only [HComAndState.stepInput, splitHCom, hp, ↓reduceIte, hs, hf, hInv.abortedEq,
        hne, Bool.false_eq_true]
      split_ifs <;> rfl
  · exact queryAnd_fst_congr i idA idB idD
      (by simp [splitHCom, hp, hd]) (by simp [splitHCom, splitBank, hp])

theorem queryCommit_eq_committed_imp {h : HComAndState} {party : Fin 2} {id : ℕ}
    (hq : (h.stepInput party (.queryCommit id)).1 = some (.committed id)) :
    (h.hcom.bank (1 - party)).comDelivered id = true := by
  cases hd : (h.hcom.bank (1 - party)).comDelivered id <;>
    cases ha : (h.hcom.bank (1 - party)).aborted <;>
    simp_all [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd]

theorem queryOpen_eq_openedLin_imp {h : HComAndState} {party : Fin 2} {ids ids' : List ℕ} {v : Bool}
    (hq : (h.stepInput party (.queryOpen ids)).1 = some (.openedLin ids' v)) :
    (h.hcom.bank (1 - party)).opened ids = some v := by
  cases hd : (h.hcom.bank (1 - party)).openDelivered ids <;>
    cases ho : (h.hcom.bank (1 - party)).opened ids <;>
    cases ha : (h.hcom.bank (1 - party)).aborted <;>
    simp_all [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd]

/-- Boolean check whether `stepBackdoor (.hcom ⟨sender, .queryCommit id⟩)` sees a committed bit. -/
theorem backdoor_queryCommit_beq_isSome (h : HComAndState) (sender : Fin 2) (id : ℕ) :
    ((h.stepBackdoor (.hcom ⟨sender, .queryCommit id⟩)).1 == some (.committed id)) =
      ((h.hcom.bank sender).bits id).isSome := by
  simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  cases hb : ((h.hcom.bank sender).bits id).isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (h.hcom.bank sender).aborted <;> simp [HComOutput.toAnd]
  · simp [HComOutput.toAnd]

end Cslib.Crypto.Protocols.UC
