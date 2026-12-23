/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Foundations.Data.List.OfFnGetD

/-!
# Corrupt-Party-`1` Kernel, Invariant, and Budget for `hComMulProtocol`

Sets up the statistical simulation kernel, per-session invariant, and error budget for the static
corruption case `0 ∉ C ∧ 1 ∈ C`.

## Main definitions

* `C1CoinSpace`, `c1LensR`, `c1LensSub`, `c1LensU0`, `c1LensR1`, `c1LensR2`,
  `c1LensU1`, `c1LensU2`: hidden coin space and single-hop lenses for party `0` (reusing
  `C1SubCoins` and `packSubCoins` from `HComMulLemmas`).
* `c1BitC`, `c1BitV`, `c1ExtractV`, `c1OTDeliv`, `c1ChalConsist`, `c1Chal2Good`: bank-`1`
  accessors, OT delivery view, linear-check consistency, and Sub-check 2 soundness predicate.
* `c1EffR`, `c1EffMR`, `c1EffU0`, `c1EffMU`, `c1Eff`, `c1Kernel`: effective coins and kernel.
* `C1SessInv`, `P0SameAt`, `C1OTInv`, `C1Bank0Supp`, `C1Inv`, `c1BudgetCount`, `c1Budget`:
  invariants and error budget bounded by `c * (κ + 1) * 2⁻¹ ^ (κ + 1)`.

## Main results

* `c1LensSub_set_snd_ne`, `c1EffR_set_c1LensSub`, `c1EffU0_set_sub`, `c1Eff_set_sub`,
  `c1Eff_set_u0`, `c1Eff_set_u1`, `c1Eff_set_u2`: sub-session coin-frame and congruence lemmas.
* `c1_select_eq_vs`: agreement of selected real OT message with delivered corrupt-`1` output.
* `C1SessInv.deliv_false_of_beaverU_none`, `C1SessInv.deliv_false_of_sessOk_none`,
  `C1SessInv.frame`, `C1Inv.init`, `C1Inv.toMulOutAgree`, `C1Inv.eff_eq_of_same`, `C1Inv.abort0`:
  invariant construction, monotonicity, and framing lemmas.
* `c1Budget_init_le`, `c1Budget_chal2_drop`, `verifyB2SimPure_passed_imp`: error-budget bounds
  and Sub-check 2 helper.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Honest party-`0` hidden coin space `C1CoinSpace` -/

/-- Hidden coin space for honest party `0` when `0 ∉ C ∧ 1 ∈ C`. -/
abbrev C1CoinSpace (c κ : ℕ) : Type :=
  Fin c → Bool × (Fin (mulCheckReps κ) → C1SubCoins (mulCheckReps κ))

/-- Lens selecting session `m`'s hidden base mask bit `R`. -/
@[expose] def c1LensR (c κ : ℕ) (m : Fin c) : StateLens (C1CoinSpace c κ) Bool :=
  (StateLens.funUpdate m).comp (StateLens.fst _ _)

/-- Lens selecting sub-session `(m, j)`'s five-field OT mask record. -/
@[expose] def c1LensSub (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (C1SubCoins (mulCheckReps κ)) :=
  ((StateLens.funUpdate m).comp (StateLens.snd _ _)).comp (StateLens.funUpdate j)

/-- Lens selecting sub-session `(m, j)`'s hidden base output mask bit `u₀`. -/
@[expose] def c1LensU0 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) Bool :=
  (c1LensSub c κ m j).comp (C1SubCoins.u0Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 1 `r`-mask row. -/
@[expose] def c1LensR1 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.r1Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 2 `r`-mask row. -/
@[expose] def c1LensR2 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.r2Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 1 `u`-mask row. -/
@[expose] def c1LensU1 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.u1Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 2 `u`-mask row. -/
@[expose] def c1LensU2 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.u2Lens (mulCheckReps κ))

/-- Reading `c1LensR` projects the session's hidden mask bit `R`. -/
@[simp] theorem c1LensR_get {c κ : ℕ} (m : Fin c) (ω : C1CoinSpace c κ) :
    (c1LensR c κ m).get ω = (ω m).1 := rfl

/-- Reading `c1LensU0` projects the sub-session's base mask bit `u₀`. -/
@[simp] theorem c1LensU0_get {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) : (c1LensU0 c κ m j).get ω = ((ω m).2 j).u0 := rfl

/-- Reading `c1LensR1` projects the sub-session's Sub-check 1 `r`-mask row. -/
@[simp] theorem c1LensR1_get {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) : (c1LensR1 c κ m j).get ω = ((ω m).2 j).r1 := rfl

/-- Reading `c1LensR2` projects the sub-session's Sub-check 2 `r`-mask row. -/
@[simp] theorem c1LensR2_get {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) : (c1LensR2 c κ m j).get ω = ((ω m).2 j).r2 := rfl

/-- Reading `c1LensU1` projects the sub-session's Sub-check 1 `u`-mask row. -/
@[simp] theorem c1LensU1_get {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) : (c1LensU1 c κ m j).get ω = ((ω m).2 j).u1 := rfl

/-- Reading `c1LensU2` projects the sub-session's Sub-check 2 `u`-mask row. -/
@[simp] theorem c1LensU2_get {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) : (c1LensU2 c κ m j).get ω = ((ω m).2 j).u2 := rfl

/-- Writing through `c1LensR` leaves every session's sub-session coins unchanged. -/
@[simp] theorem c1LensR_set_snd {c κ : ℕ} (m : Fin c) (ω : C1CoinSpace c κ) (b : Bool)
    (m' : Fin c) : ((c1LensR c κ m).set ω b m').2 = (ω m').2 := by
  by_cases hm : m' = m <;> simp [c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst, hm]

/-- Writing through `c1LensR` at `m` leaves other sessions' `R` bits unchanged. -/
theorem c1LensR_set_fst_ne {c κ : ℕ} {m m' : Fin c} (hne : m' ≠ m) (ω : C1CoinSpace c κ)
    (b : Bool) : ((c1LensR c κ m).set ω b m').1 = (ω m').1 := by
  simp [c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst, hne]

/-! ### Bank-`1` accessors, OT delivery view, and effective coins -/

/-- Party `1`'s committed choice bit at `slotChoiceC c κ mId j` (defaulting to `false`). -/
@[expose] def c1BitC (c κ : ℕ) (hcom : HComAndState) (mId j : ℕ) : Bool :=
  ((hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).getD false

/-- Party `1`'s committed OT output bit at `slotRecvV c κ mId j t` (defaulting to `false`). -/
@[expose] def c1BitV (c κ : ℕ) (hcom : HComAndState) (mId j t : ℕ) : Bool :=
  ((hcom.hcom.bank 1).bits (slotRecvV c κ mId j t)).getD false

/-- Extracted corrupt-`1` output share given Beaver mask `d`. -/
@[expose] def c1ExtractV (c κ : ℕ) (hcom : HComAndState) (mId : ℕ) (d : Bool) : Bool :=
  let V1 := xorRange (fun j => c1BitV c κ hcom mId j 0) (mulCheckReps κ)
  let C1 := xorRange (fun j => c1BitC c κ hcom mId j) (mulCheckReps κ)
  V1 ^^ (d && C1)

/-- Delivered corrupt-receiver OT pair `(c', vs)` for session `(m, j)`, if delivered. -/
@[expose] def c1OTDeliv (sS : HComMulSimState) (m j : ℕ) : Option (Bool × List Bool) :=
  match sS.hyb.p0.req m with
  | some sp =>
    let st := sS.ot ⟨sp, m, j⟩
    if st.ot.delivered then
      match st.ot.receiverChoice, st.ot.senderMsgs with
      | some c', some msgs => some (c', msgs.select c')
      | _, _ => none
    else none
  | none => none

/-- Linear-check consistency between a delivered OT pair `(c', vs)` and cached `(es, ys, as)`. -/
@[expose] def c1ChalConsist (K vShift : ℕ) (c' : Bool) (vs es ys as : List Bool) : Prop :=
  ∀ t < K, as.getD t false =
    ((vs.getD (vShift + t + 1) false ^^ (es.getD t false && vs.getD 0 false)) ^^
      (ys.getD t false && c'))

/-- Post-`sendChal2` soundness predicate: either bank `1` cannot pass all `K` checks, or OT was
already delivered with `(c', vs[0]) = (c_com, v_com[0])`. -/
@[expose] def c1Chal2Good (c κ m j : ℕ) (sS : HComMulSimState) (es ys as : List Bool) : Prop :=
  (∃ t < mulCheckReps κ,
    as.getD t false ≠
      ((c1BitV c κ sS.hcom m j (mulCheckReps κ + t + 1) ^^
          (es.getD t false && c1BitV c κ sS.hcom m j 0)) ^^
        (ys.getD t false && c1BitC c κ sS.hcom m j))) ∨
  (∃ c' vs, c1OTDeliv sS m j = some (c', vs) ∧
    c' = c1BitC c κ sS.hcom m j ∧ vs.getD 0 false = c1BitV c κ sS.hcom m j 0)

/-- Effective `R` bit for honest party `0`. -/
@[expose] def c1EffR (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m : ℕ) : Bool :=
  if hm : m < c then
    match sS.hyb.p0.beaverD m, sS.hyb.p0.req m with
    | some d, some sp => d ^^ ((sF.hcomAnd.hcom.bank 0).bits sp.idA).getD false
    | _, _ => (c1LensR c κ ⟨m, hm⟩).get ω
  else false

/-- Effective `rMasks` bit at index `t < 2K`. -/
@[expose] def c1EffMR (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then
    if hj : j < K then
      if ht1 : t < K then
        match sS.chal1Data m j with
        | some (es, ys, _) => ys.getD t false ^^ (es.getD t false && c1EffR c κ sS sF ω m)
        | none => (c1LensR1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩
      else if ht2 : t - K < K then
        match sS.chal2Data m j with
        | some (es, ys, _) =>
          ys.getD (t - K) false ^^ (es.getD (t - K) false && c1EffR c κ sS sF ω m)
        | none => (c1LensR2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - K, ht2⟩
      else false
    else false
  else false

/-- Effective base mask `u₀^{(j)}`. -/
@[expose] def c1EffU0 (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j : ℕ) : Bool :=
  if hm : m < c then
    if hj : j < mulCheckReps κ then
      match c1OTDeliv sS m j with
      | some (c', vs) => vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω m)
      | none => (c1LensU0 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω
    else false
  else false

/-- Effective `uMasks` bit at index `t < 2K + 1`. -/
@[expose] def c1EffMU (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j : ℕ) : ℕ → Bool
  | 0 => c1EffU0 c κ sS sF ω m j
  | t + 1 =>
    let K := mulCheckReps κ
    if hm : m < c then
      if hj : j < K then
        if ht1 : t < K then
          match sS.chal1Data m j with
          | some (es, _, as) => as.getD t false ^^ (es.getD t false && c1EffU0 c κ sS sF ω m j)
          | none =>
            match c1OTDeliv sS m j with
            | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω m j t)
            | none => (c1LensU1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩
        else if ht2 : t - K < K then
          match sS.chal2Data m j with
          | some (es, _, as) =>
            as.getD (t - K) false ^^ (es.getD (t - K) false && c1EffU0 c κ sS sF ω m j)
          | none =>
            match c1OTDeliv sS m j with
            | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω m j t)
            | none => (c1LensU2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - K, ht2⟩
        else false
      else false
    else false

/-- Effective coin bundle for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] def c1Eff (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) : MulEff where
  r := c1EffR c κ sS sF ω
  mR := c1EffMR c κ sS sF ω
  mU := c1EffMU c κ sS sF ω

/-- Simulation kernel for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] noncomputable def c1Kernel (c κ : ℕ) (C : Finset (Fin 2)) :
    HComMulSimState × HComMulState → PMF HComMulRealState :=
  mkKernel c κ C (c1Eff c κ)

private theorem c1EffR_eq_of_fst {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    {ω' ω : C1CoinSpace c κ} (hR : ∀ m', (ω' m').1 = (ω m').1) (m : ℕ) :
    c1EffR c κ sS sF ω' m = c1EffR c κ sS sF ω m := by
  dsimp only [c1EffR]
  split_ifs with hm <;> simp [hR]

private theorem c1LensSub_set_fst {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ)) (m' : Fin c) :
    ((c1LensSub c κ m j).set ω s m').1 = (ω m').1 := by
  by_cases hm : m' = m <;> simp [c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd, hm]

/-- Writing through `c1LensSub` at `(m, j)` leaves every other sub-session `(m', k')` unchanged.
-/
theorem c1LensSub_set_snd_ne {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ))
    {m' : Fin c} {k' : Fin (mulCheckReps κ)} (hne : (m', k') ≠ (m, j)) :
    ((c1LensSub c κ m j).set ω s m').2 k' = (ω m').2 k' := by
  by_cases hm : m' = m <;> by_cases hk : k' = j <;>
    simp_all [c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]

/-- Writing through `c1LensSub` preserves `c1EffR` everywhere. -/
theorem c1EffR_set_c1LensSub {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ)) (m' : ℕ) :
    c1EffR c κ sS sF ((c1LensSub c κ m j).set ω s) m' = c1EffR c κ sS sF ω m' :=
  c1EffR_eq_of_fst sS sF (c1LensSub_set_fst m j ω s) m'

/-- Congruence of `c1EffU0` from per-session agreement on `c1EffR`, `c1OTDeliv`, and `u0`. -/
private theorem c1EffU0_congr {c κ : ℕ} {sS₁ sS₂ : HComMulSimState} {sF₁ sF₂ : HComMulState}
    {ω₁ ω₂ : C1CoinSpace c κ}
    (hR : ∀ m < c, c1EffR c κ sS₁ sF₁ ω₁ m = c1EffR c κ sS₂ sF₂ ω₂ m)
    (hdel : ∀ m < c, ∀ j < mulCheckReps κ, c1OTDeliv sS₁ m j = c1OTDeliv sS₂ m j)
    (hu0 : ∀ (m : Fin c) (j : Fin (mulCheckReps κ)),
      (c1OTDeliv sS₁ m.val j.val).isSome = true ∨ ((ω₁ m).2 j).u0 = ((ω₂ m).2 j).u0)
    (m k : ℕ) : c1EffU0 c κ sS₁ sF₁ ω₁ m k = c1EffU0 c κ sS₂ sF₂ ω₂ m k := by
  dsimp only [c1EffU0]
  by_cases hm : m < c <;> by_cases hk : k < mulCheckReps κ <;>
    simp only [hm, hk, ↓reduceDIte, c1LensU0_get]
  rw [hR m hm, ← hdel m hm k hk]
  cases hd : c1OTDeliv sS₁ m k
  · simpa [hd] using hu0 ⟨m, hm⟩ ⟨k, hk⟩
  · rfl

/-- Overwriting a `C1SubCoins` coordinate other than `u0` preserves `c1EffU0`. -/
theorem c1EffU0_set_sub {c κ mId j : ℕ} {α : Type*} (hm : mId < c) (hj : j < mulCheckReps κ)
    (L : StateLens (C1SubCoins (mulCheckReps κ)) α) (hu0 : ∀ s x, (L.set s x).u0 = s.u0)
    (sS : HComMulSimState) (sF : HComMulState) (ω : C1CoinSpace c κ) (x : α) (m k : ℕ) :
    c1EffU0 c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) m k =
      c1EffU0 c κ sS sF ω m k :=
  c1EffU0_congr (fun m' _ => c1EffR_set_c1LensSub ⟨mId, hm⟩ ⟨j, hj⟩ sS sF ω _ m')
    (fun _ _ _ _ => rfl) (fun m' k' => Or.inr <| by
      by_cases hmk : (m', k') = (⟨mId, hm⟩, ⟨j, hj⟩)
      · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact (congrArg C1SubCoins.u0 ((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).get_set ω _)).trans
          (hu0 _ x)
      · exact congrArg C1SubCoins.u0 (c1LensSub_set_snd_ne ⟨mId, hm⟩ ⟨j, hj⟩ ω _ hmk)) m k

/-- Congruence of `c1Eff` from per-session agreement on `c1EffR`, `c1OTDeliv`, `chal1Data`,
`chal2Data`, and unmasked sub-session coin coordinates. -/
theorem c1Eff_congr_of_fields {c κ : ℕ} {sS₁ sS₂ : HComMulSimState} {sF₁ sF₂ : HComMulState}
    {ω₁ ω₂ : C1CoinSpace c κ}
    (hR : ∀ m, c1EffR c κ sS₁ sF₁ ω₁ m = c1EffR c κ sS₂ sF₂ ω₂ m)
    (hdel : ∀ m < c, ∀ j < mulCheckReps κ, c1OTDeliv sS₁ m j = c1OTDeliv sS₂ m j)
    (hcd1 : ∀ m < c, ∀ j < mulCheckReps κ, sS₁.chal1Data m j = sS₂.chal1Data m j)
    (hcd2 : ∀ m < c, ∀ j < mulCheckReps κ, sS₁.chal2Data m j = sS₂.chal2Data m j)
    (hsub : ∀ (m : Fin c) (j : Fin (mulCheckReps κ)),
      ((c1OTDeliv sS₁ m.val j.val).isSome = true ∨ ((ω₁ m).2 j).u0 = ((ω₂ m).2 j).u0) ∧
      ((sS₁.chal1Data m.val j.val).isSome = true ∨ ((ω₁ m).2 j).r1 = ((ω₂ m).2 j).r1) ∧
      ((sS₁.chal2Data m.val j.val).isSome = true ∨ ((ω₁ m).2 j).r2 = ((ω₂ m).2 j).r2) ∧
      ((sS₁.chal1Data m.val j.val).isSome = true ∨ (c1OTDeliv sS₁ m.val j.val).isSome = true ∨
        ((ω₁ m).2 j).u1 = ((ω₂ m).2 j).u1) ∧
      ((sS₁.chal2Data m.val j.val).isSome = true ∨ (c1OTDeliv sS₁ m.val j.val).isSome = true ∨
        ((ω₁ m).2 j).u2 = ((ω₂ m).2 j).u2)) :
    c1Eff c κ sS₁ sF₁ ω₁ = c1Eff c κ sS₂ sF₂ ω₂ := by
  have hU0 := c1EffU0_congr (fun m _ => hR m) hdel (fun m j => (hsub m j).1)
  have hMR : ∀ m k t, c1EffMR c κ sS₁ sF₁ ω₁ m k t = c1EffMR c κ sS₂ sF₂ ω₂ m k t := fun m k t => by
    dsimp only [c1EffMR]
    by_cases hm : m < c <;> by_cases hk : k < mulCheckReps κ <;>
      simp only [hm, hk, ↓reduceDIte, c1LensR1_get, c1LensR2_get]
    rw [hR m, ← hcd1 m hm k hk, ← hcd2 m hm k hk]
    by_cases ht1 : t < mulCheckReps κ <;> simp only [ht1, ↓reduceDIte]
    · cases hc : sS₁.chal1Data m k
      · exact congrFun ((hsub ⟨m, hm⟩ ⟨k, hk⟩).2.1.resolve_left (by simp [hc])) _
      · rfl
    · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ <;> simp only [ht2, ↓reduceDIte]
      cases hc : sS₁.chal2Data m k
      · exact congrFun ((hsub ⟨m, hm⟩ ⟨k, hk⟩).2.2.1.resolve_left (by simp [hc])) _
      · rfl
  ext m k t
  · exact hR m
  · exact hMR m k t
  · cases t with
    | zero => exact hU0 m k
    | succ t =>
      dsimp only [c1Eff, c1EffMU]
      by_cases hm : m < c <;> by_cases hk : k < mulCheckReps κ <;>
        simp only [hm, hk, ↓reduceDIte, c1LensU1_get, c1LensU2_get]
      rw [hU0 m k, hMR m k t, ← hcd1 m hm k hk, ← hcd2 m hm k hk, ← hdel m hm k hk]
      by_cases ht1 : t < mulCheckReps κ <;> simp only [ht1, ↓reduceDIte]
      · cases hc : sS₁.chal1Data m k
        · cases hd : c1OTDeliv sS₁ m k
          · exact congrFun (((hsub ⟨m, hm⟩ ⟨k, hk⟩).2.2.2.1.resolve_left
              (by simp [hc])).resolve_left (by simp [hd])) _
          · rfl
        · rfl
      · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ <;> simp only [ht2, ↓reduceDIte]
        cases hc : sS₁.chal2Data m k
        · cases hd : c1OTDeliv sS₁ m k
          · exact congrFun (((hsub ⟨m, hm⟩ ⟨k, hk⟩).2.2.2.2.resolve_left
              (by simp [hc])).resolve_left (by simp [hd])) _
          · rfl
        · rfl
  · rfl
  · rfl

/-- Overwriting a `C1SubCoins` coordinate via `c1LensSub.comp L` preserves `c1Eff` when each
coordinate is either left unchanged by `L` or masked by its corresponding
`chal1Data`/`chal2Data`/`c1OTDeliv` entry. -/
theorem c1Eff_set_sub {c κ mId j : ℕ} {α : Type*} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState)
    (L : StateLens (C1SubCoins (mulCheckReps κ)) α)
    (hu0 : (c1OTDeliv sS mId j).isSome = true ∨ ∀ s x, (L.set s x).u0 = s.u0)
    (hr1 : (sS.chal1Data mId j).isSome = true ∨ ∀ s x, (L.set s x).r1 = s.r1)
    (hr2 : (sS.chal2Data mId j).isSome = true ∨ ∀ s x, (L.set s x).r2 = s.r2)
    (hu1 : (sS.chal1Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ∀ s x, (L.set s x).u1 = s.u1)
    (hu2 : (sS.chal2Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ∀ s x, (L.set s x).u2 = s.u2)
    (ω : C1CoinSpace c κ) (x : α) :
    c1Eff c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) =
      c1Eff c κ sS sF ω := by
  refine c1Eff_congr_of_fields (c1EffR_set_c1LensSub ⟨mId, hm⟩ ⟨j, hj⟩ sS sF ω _)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun m' k' => ?_
  by_cases hmk : (m', k') = (⟨mId, hm⟩, ⟨j, hj⟩)
  · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
    have hs := (c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).get_set ω
      (L.set ((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω) x)
    exact ⟨hu0.imp_right fun h => (congrArg C1SubCoins.u0 hs).trans (h _ x),
      hr1.imp_right fun h => (congrArg C1SubCoins.r1 hs).trans (h _ x),
      hr2.imp_right fun h => (congrArg C1SubCoins.r2 hs).trans (h _ x),
      hu1.imp_right fun h => h.imp_right fun h' => (congrArg C1SubCoins.u1 hs).trans (h' _ x),
      hu2.imp_right fun h => h.imp_right fun h' => (congrArg C1SubCoins.u2 hs).trans (h' _ x)⟩
  · have hne := c1LensSub_set_snd_ne ⟨mId, hm⟩ ⟨j, hj⟩ ω
      (L.set ((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω) x) hmk
    exact ⟨Or.inr (congrArg _ hne), Or.inr (congrArg _ hne), Or.inr (congrArg _ hne),
      Or.inr (Or.inr (congrArg _ hne)), Or.inr (Or.inr (congrArg _ hne))⟩

/-- Overwriting `c1LensU0` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u0 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Bool) :
    c1Eff c κ sS sF ((c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u0Lens _) (Or.inl hdel) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- Overwriting `c1LensU1` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u1 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u1Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- Overwriting `c1LensU2` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u2Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- When OT `⟨sp, m, j⟩` is delivered with `(c', vs)` consistent with `chal1Data`/`chal2Data`,
selecting branch `c'` of the reconstructed real OT messages equals `vs`. -/
theorem c1_select_eq_vs {c κ m j : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {c' : Bool} {vs : List Bool} (hm : m < c) (hj : j < mulCheckReps κ)
    (hdel : c1OTDeliv sS m j = some (c', vs)) (hlen : vs.length = mulOTLen κ)
    (hc1 : ∀ es ys as, sS.chal1Data m j = some (es, ys, as) →
      c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as)
    (hc2 : ∀ es ys as, sS.chal2Data m j = some (es, ys, as) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as)
    (ω : C1CoinSpace c κ) :
    let ef := c1Eff c κ sS sF ω
    OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c' = vs := by
  dsimp only
  set ef := c1Eff c κ sS sF ω
  have hselLen : (OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c').length = mulOTLen κ := by
    cases c' <;> simp [OTMessages.select, ef.uList_length, ef.m1List_length]
  rw [← List.ofFn_getD_eq_of_length false hselLen, ← List.ofFn_getD_eq_of_length false hlen]
  refine congrArg List.ofFn (funext fun ⟨k, hk⟩ => ?_)
  have hbit : (OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c').getD k false =
      (ef.mU m j k ^^ (c' && (ef.r m :: ef.rList κ m j).getD k false)) := by
    cases c'
    · simpa [OTMessages.select] using ef.uList_getD κ m j hk
    · have hku : k < (ef.uList κ m j).length := ef.uList_length κ m j ▸ hk
      have hkr : k < (ef.r m :: ef.rList κ m j).length := by
        simpa [ef.rList_length, mulOTLen] using hk
      simp only [OTMessages.select, ↓reduceIte, Bool.true_and, MulEff.m1List,
        ← ef.uList_getD κ m j hk, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkr, Option.getD_some]
  rw [hbit]
  have hU0 : c1EffU0 c κ sS sF ω m j = (vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω m)) := by
    simp [c1EffU0, hm, hj, hdel]
  cases k with
  | zero =>
    simp only [ef, c1Eff, c1EffMU, hU0, List.getD_cons_zero]
    grind
  | succ t =>
    simp only [List.getD_cons_succ, ef.rList_getD κ m j (Nat.lt_of_succ_lt_succ hk)]
    dsimp only [ef, c1Eff, c1EffMU]
    by_cases ht1 : t < mulCheckReps κ
    · rcases h1 : sS.chal1Data m j with _ | ⟨es, ys, as⟩
      · simp only [hm, hj, ht1, ↓reduceDIte, hdel]
        grind
      · have hcons := hc1 es ys as h1 t ht1
        simp only [hm, hj, ht1, ↓reduceDIte, h1, c1EffMR, Nat.zero_add] at hcons ⊢
        rw [hcons, hU0]
        grind
    · have ht2 : t - mulCheckReps κ < mulCheckReps κ := by
        dsimp only [mulOTLen] at hk
        omega
      rcases h2 : sS.chal2Data m j with _ | ⟨es, ys, as⟩
      · simp only [hm, hj, ht1, ht2, ↓reduceDIte, hdel]
        grind
      · have hcons := hc2 es ys as h2 (t - mulCheckReps κ) ht2
        rw [show mulCheckReps κ + (t - mulCheckReps κ) = t by omega] at hcons
        simp only [hm, hj, ht1, ht2, ↓reduceDIte, h2, c1EffMR]
        rw [hcons, hU0]
        grind

/-! ### Per-session and global invariants -/

/-- Per-session invariant for `0 ∉ C ∧ 1 ∈ C`. -/
structure C1SessInv (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (m : ℕ) : Prop where
  req0Bounds : ∀ sp, (sF.mulSlots m).req 0 = some sp → m < c ∧ sp.inBounds c = true
  reqSim : ∀ sp, sS.hyb.p0.req m = some sp → (sF.mulSlots m).req 0 = some sp
  rBitImp : (sS.hyb.p0.rBit m).isSome = true →
    m < c ∧ (sS.hyb.p0.req m).isSome = true ∧
    ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = true
  otDataImp : ∀ j, (sS.hyb.p0.otData m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p0.rBit m).isSome = true ∧
    (∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = true) ∧
    (∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true)
  chal1Eq : ∀ j, (sS.chal1Data m j).isSome = sS.hyb.p0.chal1Done m j
  chal1Imp : ∀ j es ys as, sS.chal1Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
    ∀ c' vs, c1OTDeliv sS m j = some (c', vs) → c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as
  chal2Eq : ∀ j, sS.hyb.p0.chal2 m j = (sS.chal2Data m j).map Prod.fst
  chal2Imp : ∀ j es ys as, sS.chal2Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
    ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true ∧
    (∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true) ∧
    (∀ c' vs, c1OTDeliv sS m j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as) ∧
    c1Chal2Good c κ m j sS es ys as
  sessOkImp : ∀ j, sS.hyb.p0.sessOk m j = some true →
    (sS.chal2Data m j).isSome = true ∧
    ∃ c' vs, c1OTDeliv sS m j = some (c', vs) ∧
      c' = c1BitC c κ sS.hcom m j ∧ vs.getD 0 false = c1BitV c κ sS.hcom m j 0
  beaverDImp : ∀ d, sS.hyb.p0.beaverD m = some d →
    allNat (fun j => sS.hyb.p0.sessOk m j == some true) (mulCheckReps κ) = true ∧
    (sS.hyb.p0.rBit m).isSome = true ∧
    ∀ sp, sS.hyb.p0.req m = some sp → ((sF.hcomAnd.hcom.bank 0).bits sp.idA).isSome = true
  beaverUNone : sS.hyb.p0.beaverU m = none →
    (sF.mulSlots m).req 1 = none ∧ (sF.mulSlots m).shares = none
  beaverUSome : (sS.hyb.p0.beaverU m).isSome = true →
    ∃ sp d u v, sS.hyb.p0.req m = some sp ∧ sS.hyb.p0.beaverD m = some d ∧
      (sF.mulSlots m).req 1 = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      v = c1ExtractV c κ sS.hcom m d ∧ (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
      (sF.mulSlots m).outCommitted 0 = true
  outImp : (sS.hyb.p0.outShare m).isSome = true → (sS.hyb.p0.beaverU m).isSome = true
  delivEq : (sS.hyb.p0.outShare m).isSome = (sF.mulSlots m).delivered 0
  abortEq : sS.hyb.p0.aborted m = (sF.mulSlots m).aborted 0

/-- Equality of `MulP0State` and `chal1Data`/`chal2Data` at session `m`. -/
structure P0SameAt (sS sS' : HComMulSimState) (m : ℕ) : Prop where
  req : sS'.hyb.p0.req m = sS.hyb.p0.req m := by rfl
  rBit : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m := by rfl
  otData : sS'.hyb.p0.otData m = sS.hyb.p0.otData m := by rfl
  chal1Done : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m := by rfl
  chal2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m := by rfl
  sessOk : sS'.hyb.p0.sessOk m = sS.hyb.p0.sessOk m := by rfl
  beaverD : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m := by rfl
  beaverU : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m := by rfl
  outShare : sS'.hyb.p0.outShare m = sS.hyb.p0.outShare m := by rfl
  aborted : sS'.hyb.p0.aborted m = sS.hyb.p0.aborted m := by rfl
  cd1 : sS'.chal1Data m = sS.chal1Data m := by rfl
  cd2 : sS'.chal2Data m = sS.chal2Data m := by rfl

namespace C1SessInv

variable {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

private theorem init (c κ : ℕ) (C : Finset (Fin 2)) (m : ℕ) :
    C1SessInv c κ (HComMulSimState.init c κ) (HComMulState.init c C) m := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, fun _ => rfl, ?_, ?_, ?_,
    fun _ => ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  all_goals
    intros
    simp [HComMulSimState.init, HComMulState.init] at *

theorem deliv_false_of_beaverU_none (hs : C1SessInv c κ sS sF m)
    (hu : sS.hyb.p0.beaverU m = none) : (sF.mulSlots m).delivered 0 = false :=
  hs.delivEq.symm.trans (Bool.eq_false_iff.mpr fun ht => by simpa [hu] using hs.outImp ht)

theorem deliv_false_of_sessOk_none (hs : C1SessInv c κ sS sF m) {j : ℕ} (hj : j < mulCheckReps κ)
    (hok : sS.hyb.p0.sessOk m j = none) : (sF.mulSlots m).delivered 0 = false :=
  hs.deliv_false_of_beaverU_none <| Option.eq_none_iff_forall_ne_some.mpr fun _ hu =>
    let ⟨_, d, _, _, _, hd, _⟩ := hs.beaverUSome (hu ▸ rfl)
    by simpa [hok] using (allNat_eq_true_iff _ _).mp (hs.beaverDImp d hd).1 j hj

theorem frame (hs : C1SessInv c κ sS sF m)
    (hp0 : P0SameAt sS sS' m)
    (hsl : sF'.mulSlots m = sF.mulSlots m)
    (hdel : ∀ j, c1OTDeliv sS' m j = c1OTDeliv sS m j)
    (hb0S : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1S : OptExt (sS.hcom.hcom.bank 1).bits (sS'.hcom.hcom.bank 1).bits)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits) :
    C1SessInv c κ sS' sF' m where
  req0Bounds sp h := hs.req0Bounds sp (hsl ▸ h)
  reqSim sp h := hsl ▸ hs.reqSim sp (hp0.req ▸ h)
  rBitImp h :=
    let ⟨hm, hr, hbR⟩ := hs.rBitImp (hp0.rBit ▸ h)
    ⟨hm, hp0.req.symm ▸ hr, hb0S.isSome hbR⟩
  otDataImp j h :=
    let ⟨hj, hr, hmR, hmU⟩ := hs.otDataImp j (hp0.otData ▸ h)
    ⟨hj, hp0.rBit.symm ▸ hr, fun t ht => hb0S.isSome (hmR t ht),
      fun t ht => hb0S.isSome (hmU t ht)⟩
  chal1Eq j := by rw [hp0.cd1, hp0.chal1Done, hs.chal1Eq]
  chal1Imp j es ys as h :=
    let ⟨hod, hc⟩ := hs.chal1Imp j es ys as (hp0.cd1 ▸ h)
    ⟨hp0.otData.symm ▸ hod, fun c' vs hd => hc c' vs ((hdel j) ▸ hd)⟩
  chal2Eq j := by rw [hp0.chal2, hp0.cd2, hs.chal2Eq]
  chal2Imp j es ys as h := by
    obtain ⟨hod, hbC, hbV, hc, ⟨t, ht, hne⟩ | ⟨c', vs, hd, hce, hve⟩⟩ :=
      hs.chal2Imp j es ys as (hp0.cd2 ▸ h)
    · refine ⟨hp0.otData.symm ▸ hod, hb1S.isSome hbC, fun t ht => hb1S.isSome (hbV t ht),
        fun c' vs hd => hc c' vs ((hdel j) ▸ hd), Or.inl ⟨t, ht, ?_⟩⟩
      rwa [show c1BitV c κ sS'.hcom m j (mulCheckReps κ + t + 1) = _ from
          hb1S.getD_eq
            (hbV _ (Nat.add_lt_add_right (by omega : mulCheckReps κ + t < 2 * mulCheckReps κ) 1)) _,
        show c1BitV c κ sS'.hcom m j 0 = _ from hb1S.getD_eq (hbV 0 (Nat.zero_lt_succ _)) _,
        show c1BitC c κ sS'.hcom m j = _ from hb1S.getD_eq hbC _]
    · exact ⟨hp0.otData.symm ▸ hod, hb1S.isSome hbC, fun t ht => hb1S.isSome (hbV t ht),
        fun c' vs hd => hc c' vs ((hdel j) ▸ hd), Or.inr ⟨c', vs, (hdel j).trans hd,
          hce.trans (hb1S.getD_eq hbC _).symm,
          hve.trans (hb1S.getD_eq (hbV 0 (Nat.zero_lt_succ _)) _).symm⟩⟩
  sessOkImp j h := by
    obtain ⟨hcd, c', vs, hd, hce, hve⟩ := hs.sessOkImp j (hp0.sessOk ▸ h)
    rcases Option.isSome_iff_exists.mp hcd with ⟨⟨es, ys, as⟩, hcd'⟩
    obtain ⟨_, hbC, hbV, _, _⟩ := hs.chal2Imp j es ys as hcd'
    exact ⟨hp0.cd2.symm ▸ hcd, c', vs, (hdel j).trans hd, hce.trans (hb1S.getD_eq hbC _).symm,
      hve.trans (hb1S.getD_eq (hbV 0 (Nat.zero_lt_succ _)) _).symm⟩
  beaverDImp d h :=
    let ⟨hall, hr, hba⟩ := hs.beaverDImp d (hp0.beaverD ▸ h)
    ⟨hp0.sessOk.symm ▸ hall, hp0.rBit.symm ▸ hr, fun sp hsp => hb0F.isSome (hba sp (hp0.req ▸ hsp))⟩
  beaverUNone h := hsl ▸ hs.beaverUNone (hp0.beaverU ▸ h)
  beaverUSome h := by
    rcases hs.beaverUSome (hp0.beaverU ▸ h) with ⟨sp, d, u, v, hr, hd, hr1, hsh, hv, hu, hoc⟩
    have hc2 j (hj : j < mulCheckReps κ) :
        ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j 0)).isSome = true ∧
        ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true := by
      rcases Option.isSome_iff_exists.mp (hs.sessOkImp j
        (beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp (hs.beaverDImp d hd).1 j hj))).1 with
        ⟨⟨e, y, a⟩, hc2⟩
      exact ⟨(hs.chal2Imp j e y a hc2).2.2.1 0 (Nat.zero_lt_succ _), (hs.chal2Imp j e y a hc2).2.1⟩
    exact ⟨sp, d, u, v, hp0.req.symm ▸ hr, hp0.beaverD.symm ▸ hd, hsl ▸ hr1, hsl ▸ hsh,
      hv.trans (congrArg₂ (fun x y => x ^^ (d && y))
        (xorRange_congr fun j hj => hb1S.getD_eq (hc2 j hj).1 false)
        (xorRange_congr fun j hj => hb1S.getD_eq (hc2 j hj).2 false)).symm,
      hb0F _ _ hu, hsl ▸ hoc⟩
  outImp h := hp0.beaverU ▸ hs.outImp (hp0.outShare ▸ h)
  delivEq := hp0.outShare ▸ hsl ▸ hs.delivEq
  abortEq := hp0.aborted ▸ hsl ▸ hs.abortEq

end C1SessInv

/-- Global OT invariant for `0 ∉ C ∧ 1 ∈ C`. -/
structure C1OTInv (c κ : ℕ) (p0 : MulP0State) (ot : MulOTSID → FixedLenOTState) : Prop where
  msgLen : ∀ sid, (ot sid).msgLen = mulOTLen κ
  sendImp : ∀ sid, (ot sid).ot.senderMsgs.isSome = true →
    sid.mId < c ∧ sid.rep < mulCheckReps κ ∧ p0.req sid.mId = some sid.spec ∧
    (p0.otData sid.mId sid.rep).isSome = true
  delivImp : ∀ sid, (ot sid).ot.delivered = true →
    (ot sid).ot.aborted = false ∧ (ot sid).ot.receiverChoice.isSome = true ∧
    ∃ msgs, (ot sid).ot.senderMsgs = some msgs ∧
      msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ

/-- Support invariant for honest bank-`0` auxiliary slots. -/
@[expose] def C1Bank0Supp (c κ : ℕ) (p0 : MulP0State) (hS : HComAndState) : Prop :=
  ∀ id, c ≤ id → ((hS.hcom.bank 0).bits id).isSome = true →
    ∃ m < c, (id = slotR c κ m ∧ (p0.rBit m).isSome = true) ∨
      ∃ j < mulCheckReps κ, (p0.otData m j).isSome = true ∧
        ((∃ t < 2 * mulCheckReps κ, id = slotMaskR c κ m j t) ∨
         (∃ t < mulOTLen κ, id = slotMaskU c κ m j t))

/-- Global invariant for the `0 ∉ C ∧ 1 ∈ C` simulation proof. -/
structure C1Inv (c κ : ℕ) (C : Finset (Fin 2)) (s : HComMulSimState × HComMulState) : Prop where
  corruptEq : s.2.corrupt = C
  hcom : SplitHComInv c (c + c * mulSlotStride κ) C s.1.hcom s.2.hcomAnd
  ot : C1OTInv c κ s.1.hyb.p0 s.1.ot
  bank0Supp : C1Bank0Supp c κ s.1.hyb.p0 s.1.hcom
  sess : ∀ m, C1SessInv c κ s.1 s.2 m

namespace C1Inv

variable {c κ : ℕ} {C : Finset (Fin 2)} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

theorem init (c κ : ℕ) (C : Finset (Fin 2)) :
    C1Inv c κ C (HComMulSimState.init c κ, HComMulState.init c C) where
  corruptEq := rfl
  hcom := SplitHComInv.init (Nat.le_add_right _ _) C
  ot := ⟨fun _ => rfl, fun _ h => by simp [HComMulSimState.init] at h,
    fun _ h => by simp [HComMulSimState.init] at h⟩
  bank0Supp _ _ h := by simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h
  sess := C1SessInv.init c κ C

theorem toMulOutAgree (h : C1Inv c κ C (sS, sF)) (h1 : (1 : Fin 2) ∈ C) :
    MulOutAgree c C sS sF where
  out0 _ m :=
    ⟨(h.sess m).delivEq,
      fun ho => by
        rcases (h.sess m).beaverUSome ((h.sess m).outImp ho) with ⟨_, _, _, _, _, _, _, hsh, _⟩
        dsimp only at hsh
        simp [hsh],
      fun _ _ => (h.sess m).abortEq⟩
  out1 hn := (hn h1).elim

theorem eff_eq_of_same (h : C1Inv c κ C (sS, sF))
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hcd1 : sS'.chal1Data = sS.chal1Data)
    (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hdel : ∀ m j, c1OTDeliv sS' m j = c1OTDeliv sS m j)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits)
    (ω : C1CoinSpace c κ) :
    c1Eff c κ sS' sF' ω = c1Eff c κ sS sF ω :=
  c1Eff_congr_of_fields
    (fun m => by
      dsimp only [c1EffR]
      by_cases hm : m < c <;> simp only [hm, ↓reduceDIte, hbd, hreq]
      cases hd : sS.hyb.p0.beaverD m <;> cases hr : sS.hyb.p0.req m <;> dsimp only
      rw [hb0F.getD_eq (((h.sess m).beaverDImp _ hd).2.2 _ hr)])
    (fun m _ j _ => hdel m j) (fun m _ j _ => congrFun (congrFun hcd1 m) j)
    (fun m _ j _ => congrFun (congrFun hcd2 m) j)
    (fun _ _ => ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩)

/-- Update `C1Inv` for a transition that modifies session `mId` while framing all other sessions. -/
theorem updateAt (h : C1Inv c κ C (sS, sF)) (mId : ℕ)
    (hcor : sF'.corrupt = C)
    (hcom : SplitHComInv c (c + c * mulSlotStride κ) C sS'.hcom sF'.hcomAnd)
    (hot : C1OTInv c κ sS'.hyb.p0 sS'.ot)
    (hsupp : C1Bank0Supp c κ sS'.hyb.p0 sS'.hcom)
    (hb0S : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1S : OptExt (sS.hcom.hcom.bank 1).bits (sS'.hcom.hcom.bank 1).bits)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits)
    (hothP0 : ∀ m, m ≠ mId → P0SameAt sS sS' m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hothDel : ∀ m, m ≠ mId → ∀ j, c1OTDeliv sS' m j = c1OTDeliv sS m j)
    (hself : C1SessInv c κ sS' sF' mId) :
    C1Inv c κ C (sS', sF') :=
  ⟨hcor, hcom, hot, hsupp, fun m => by
    by_cases hmm : m = mId
    · exact hmm ▸ hself
    · exact (h.sess m).frame (hothP0 m hmm) (hothSl m hmm) (hothDel m hmm) hb0S hb1S hb0F⟩

/-- Update `C1Inv` when only `p0` fields outside `req`/`rBit`/`otData` and `sF.mulSlots mId`
change. -/
theorem updateP0 (h : C1Inv c κ C (sS, sF)) (mId : ℕ)
    (hcor : sF'.corrupt = C) (hhcomS : sS'.hcom = sS.hcom) (hhcomF : sF'.hcomAnd = sF.hcomAnd)
    (hot : sS'.ot = sS.ot) (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hrb : sS'.hyb.p0.rBit = sS.hyb.p0.rBit) (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hothP0 : ∀ m, m ≠ mId → P0SameAt sS sS' m)
    (hothSl : ∀ m, m ≠ mId → sF'.mulSlots m = sF.mulSlots m)
    (hself : C1SessInv c κ sS' sF' mId) :
    C1Inv c κ C (sS', sF') :=
  h.updateAt mId hcor (hhcomS ▸ hhcomF ▸ h.hcom)
    ⟨hot ▸ h.ot.msgLen, fun s hs => hreq ▸ hod ▸ h.ot.sendImp s (hot ▸ hs),
      hot ▸ h.ot.delivImp⟩
    (fun id hge hid => hrb ▸ hod ▸ h.bank0Supp id hge (hhcomS ▸ hid))
    (hhcomS ▸ OptExt.refl _) (hhcomS ▸ OptExt.refl _) (hhcomF ▸ OptExt.refl _)
    hothP0 hothSl (fun _ _ _ => by simp only [c1OTDeliv, hreq, hot]) hself

theorem abort0 (h : C1Inv c κ C (sS, sF)) (mId : ℕ) :
    C1Inv c κ C
      ({ sS with hyb := { sS.hyb with p0 :=
          { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } },
       sF.markAbort mId 0) :=
  let hs := h.sess mId
  h.updateP0 mId h.corruptEq rfl rfl rfl rfl rfl rfl
    (fun _ hm => { aborted := Function.update_of_ne hm _ _ })
    (fun _ hm => by simp [HComMulState.markAbort, HComMulState.setMul, hm])
    { hs with
      req0Bounds := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.req0Bounds
      reqSim := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.reqSim
      beaverUNone := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.beaverUNone
      beaverUSome := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.beaverUSome
      delivEq := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.delivEq
      abortEq := by simp [HComMulState.markAbort, HComMulState.setMul] }

end C1Inv

/-! ### Error budget -/

/-- Remaining `sendChal2` bad-event count across all `m < c, j < K`. -/
@[expose] def c1BudgetCount (c κ : ℕ) (p0 : MulP0State) : ℕ :=
  ∑ m : Fin c, ∑ j : Fin (mulCheckReps κ), if (p0.chal2 m.val j.val).isNone then 1 else 0

/-- Statistical error budget for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] noncomputable def c1Budget (c κ : ℕ) (s : HComMulSimState × HComMulState) : ℝ≥0∞ :=
  (c1BudgetCount c κ s.1.hyb.p0 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ

theorem c1Budget_init_le (c κ : ℕ) (s : HComMulSimState × HComMulState) :
    c1Budget c κ s ≤ (c : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  have hcnt : c1BudgetCount c κ s.1.hyb.p0 ≤ c * (κ + 1) :=
    (Finset.sum_le_card_nsmul Finset.univ _ (mulCheckReps κ) fun _ _ =>
      (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ => by split_ifs <;> omega).trans_eq
        (by simp)).trans_eq (by simp [mulCheckReps])
  rw [c1Budget, mulCheckReps, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) zero_le

theorem c1Budget_chal2_drop {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {s s' : HComMulSimState × HComMulState} (es : List Bool)
    (hold : s.1.hyb.p0.chal2 mId j = none)
    (hnew : s'.1.hyb.p0.chal2 = Function.update s.1.hyb.p0.chal2 mId
      (Function.update (s.1.hyb.p0.chal2 mId) j (some es))) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c1Budget c κ s' = c1Budget c κ s :=
  hComMulBudget_drop_of_sess
    (f' := fun m => ∑ k : Fin (mulCheckReps κ),
      if (s'.1.hyb.p0.chal2 m k.val).isNone then 1 else 0)
    (f := fun m => ∑ k : Fin (mulCheckReps κ),
      if (s.1.hyb.p0.chal2 m k.val).isNone then 1 else 0) hm
    (by simpa only [hnew, Function.update_self] using hComMulChalBudget_update_some hj hold es)
    (fun m _ hne => by simp only [hnew, Function.update_of_ne hne])

/-- Extract the opened `linB2` equations from a passing `verifyB2SimPure` run. -/
theorem verifyB2SimPure_passed_imp {c κ mId j : ℕ} {es ys as : List Bool} {h : HComAndState} :
    ∀ {n : ℕ} {r : List Bool},
      verifyB2SimPure c κ mId j es ys as n h = .passed r →
      ∀ t < n, (h.hcom.bank 1).opened
        (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = some (as.getD t false)
  | 0, _, _, _, ht => by omega
  | n + 1, _, hp, t, ht => by
    dsimp only [verifyB2SimPure] at hp
    cases hprev : verifyB2SimPure c κ mId j es ys as n h <;> rw [hprev] at hp
    case waiting | failed => cases hp
    case passed _ =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact verifyB2SimPure_passed_imp hprev t hlt
      · rcases queryOpen_cases h 0
            (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) with ho | ho | ⟨a, ho⟩ <;>
          simp only [ho] at hp
        all_goals try cases hp
        split_ifs at hp with hb
        exact beq_iff_eq.mp hb ▸ queryOpen_eq_openedLin_imp ho

end Cslib.Crypto.Protocols.UC
