/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete `VOLE-ACT` Scheme, Circuit Equivalences (`Small`/`Fast`), UOV RLC, and Ablations

Concrete instantiation of Anonymous Credit Tokens (`VOLE-ACT`) matching `vole-mole-rs`
([VoleMoleRs2026], commit `653e0e88`, `src/act/{mod,issue,spend}.rs`) over `Keccak-p[800, 12]`
(`KP800`, [NISTFIPS202]) and `OV(256, 119, 45)`:

* **Squeezed commitment + nullifier (`src/act/mod.rs::commit`):** `Com(t:8, r:24) → (c:32, nf:24)`
  with `24`-byte (`192`-bit) opening `r`, `32`-byte commitment `c`, `24`-byte squeezed nullifier
  `nf`, and `44`-byte (`352`-bit) hidden output capacity (so `NfSecret := Unit`).
* **Proof-free salted five-argument tagged issuance (`src/act/issue.rs`, `src/act/spend.rs`):**
  `IssueProof := Unit`, `16`-byte issuer-sampled signing `salt`, `32`-byte credential context
  `ctx_cred`, `Tag(c:32, x:8, salt:16, ctx_cred:32, is_init:1) → 45` B UOV target, and
  `is_init = true → t = 0`.
* **Both `Small` (degree `32`, `556` B witness / `13637` B proof) and `Fast` (degree `9`, `856` B
  witness / `17472` B proof) spend circuits:** three `KP800` MitM evaluations (`Com(old)` checking
  both `c` and `nf`, `Tag`, `Com(new)`), `16`-byte (`128`-bit) full ripple-carry `65`-bit balance
  adder `rippleBalanceConstraints`, `flagByteConstraints`, `initZeroConstraints`, plus the concrete
  degree-`2` `OV(256, 119, 45)` QuickSilver RLC check with exact `2^-128` soundness error.

## Scope

* **Permutation and circuit scope.** The scheme definitions (`voleActConfig`, `voleActScheme`),
  (`voleActScheme_correct`), and all three necessity ablations hold for any fixed permutation
  `π : Equiv.Perm (FixedBytes 100)`.
  The unified spend-circuit equivalence `voleActSpendCircuit_iff` holds for `keccakP800Perm rc`
  (for arbitrary round constants `rc : Fin 12 → Fin 32 → Bool`) in both `Kp800Mode.small` and
  `Kp800Mode.fast`. `voleActSpendCircuit_uovRlc_complete` and
  `voleActSpendCircuit_uovRlc_soundness_error` connect the `45`-byte `Tag` output directly to the
  concrete `GF(2^128)` `OV(256, 119, 45)` QuickSilver RLC check.
* **Correctness hypothesis.** `voleActScheme_correct` assumes perfect `sig.Correct` and
  `spendSys.Complete` (note raw un-retried ideal UOV can have nonzero signing failure).
* **Necessity ablations.** Assuming `sig.Correct` and spend-system completeness, dropping any one
  of `is_init` from `Tag`, `ctx_cred` from `Tag`, or the `is_init → t = 0` spend-circuit guard
  yields an explicit `2`-oracle-query adversary (`actInflationAblationAdv` or
  `actCrossCtxAblationAdv`) winning `ACT.consExperiment` with probability `1`.

## Main definitions

* `kp800ActCom`, `kp800ActDeriveNf`, `toActTagInput`, `kp800ActTag`: concrete `vole-mole-rs`
  `VOLE-ACT` `KP800` primitives.
* `voleActCarriers`, `voleActBlindCom`, `VoleActSpendStmt`, `VoleActSpendWit`, `voleActConfig`,
  `voleActScheme`: concrete `VOLE-ACT` carriers, configuration, and `ACT.Scheme` instantiation.
* `VoleActSpendAux`, `VoleActSpendCircuit`, `voleActUovRlcResidual`: unified `Small`/`Fast`
  spend-circuit witness and constraint relation plus concrete `OV(256, 119, 45)` RLC residual.
* `kp800ActTagNoIsInit`, `kp800ActTagNoCtxCred`, `actInflationAblationAdv`,
  `actCrossCtxAblationAdv`, `VoleActSpendRelNoInitZero`: necessity ablations and explicit `2`-query
  `ACT.consExperiment` adversaries.

## Main results

* `toActTagInput_inj_of_le`: injectivity of `toActTagInput` on `u64`-bounded credit deltas.
* `voleActSpendCircuit_iff`: exact circuit-to-relation equivalence for both `Small` and `Fast`.
* `voleActSpendCircuit_uovRlc_complete`, `voleActSpendCircuit_uovRlc_soundness_error`: exact
  completeness and `2^-128` RLC soundness error for concrete `OV(256, 119, 45)` verification.
* `voleActScheme_correct`: full multi-round `ACT.Scheme.Correct`.
* `actInflationAblationAdv_queryBound`, `actCrossCtxAblationAdv_queryBound`,
  `ablation_noIsInit_cons_eq_one`, `ablation_noCtxCred_cons_eq_one`,
  `ablation_noInitZero_cons_eq_one`: `2`-query oracle bounds and probability-`1` conservation
  breaks for all three proof-free-issuance ablations.

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/act/{mod,issue,spend}.rs`.
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.UOV
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits

/-! ### Concrete `VOLE-ACT` `KP800` primitives (`src/act/mod.rs`) -/

/-- Exact `VOLE-ACT` `32`-byte commitment `Com(t, r).1 = π(actComState(t_le8, r))[..32]`
(`src/act/mod.rs::commit`). -/
@[expose] def kp800ActCom (π : Equiv.Perm (FixedBytes 100))
    (m : ActComMsg Unit (FixedBytes 32)) (r : FixedBytes 24) : FixedBytes 32 :=
  (kp800ActComSplit π m.credit r).1

/-- Exact `VOLE-ACT` `24`-byte squeezed nullifier `Com(t, r).2 = π(actComState(t_le8, r))[32..56]`
(`src/act/mod.rs::commit`). -/
@[expose] def kp800ActDeriveNf (π : Equiv.Perm (FixedBytes 100))
    (m : ActComMsg Unit (FixedBytes 32)) (r : FixedBytes 24) : FixedBytes 24 :=
  (kp800ActComSplit π m.credit r).2

/-- Encode a salted `MintPresent` ACT tag tuple into the finite `705`-bit `ActTagInput`. -/
@[expose] def toActTagInput (c : FixedBytes 32) (salt : FixedBytes 16)
    (attr : ActTagAttr (FixedBytes 32)) : ActTagInput :=
  ⟨c, natToFixedBytesLE 8 attr.delta, salt, attr.ctxIss, attr.isInit⟩

/-- `toActTagInput` is injective on tuples with `delta ≤ 2^64 - 1`. -/
theorem toActTagInput_inj_of_le {c₁ c₂ : FixedBytes 32} {s₁ s₂ : FixedBytes 16}
    {a₁ a₂ : ActTagAttr (FixedBytes 32)}
    (h₁ : a₁.delta ≤ u64Max) (h₂ : a₂.delta ≤ u64Max)
    (heq : toActTagInput c₁ s₁ a₁ = toActTagInput c₂ s₂ a₂) :
    c₁ = c₂ ∧ s₁ = s₂ ∧ a₁ = a₂ := by
  rcases a₁ with ⟨b₁, d₁, ctx₁⟩
  rcases a₂ with ⟨b₂, d₂, ctx₂⟩
  simp only [toActTagInput, ActTagInput.mk.injEq] at heq
  obtain ⟨rfl, hd, rfl, rfl, rfl⟩ := heq
  have hlt : u64Max < 2 ^ (8 * 8) := Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  exact ⟨rfl, rfl, congrArg (ActTagAttr.mk b₁ · ctx₁)
    (natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt h₁ hlt) (Nat.lt_of_le_of_lt h₂ hlt) hd)⟩

/-- Exact salted five-argument `VOLE-ACT` tag `Tag(c, x, salt, ctx_cred, is_init)`
(`src/act/mod.rs::tag`). -/
@[expose] def kp800ActTag (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (salt : FixedBytes 16) (attr : ActTagAttr (FixedBytes 32)) :
    FixedBytes 45 :=
  kp800ActTagOfInput π (toActTagInput c salt attr)

/-! ### Concrete `VOLE-ACT` scheme -/

/-- Concrete `ActCarriers` for `vole-mole-rs` `VOLE-ACT` (`Context = Challenge = FixedBytes 32`,
`NfSecret = Unit`, `Opening = Nullifier = FixedBytes 24`, `Salt = FixedBytes 16`,
`Com = FixedBytes 32`, `Target = FixedBytes 45`, `IssueProof = Unit`). -/
abbrev voleActCarriers (PK SK Sig SpendProof : Type) : ActCarriers where
  PK := PK
  SK := SK
  Context := FixedBytes 32
  Challenge := FixedBytes 32
  NfSecret := Unit
  Nullifier := FixedBytes 24
  Com := FixedBytes 32
  Opening := FixedBytes 24
  Salt := FixedBytes 16
  Target := FixedBytes 45
  Sig := Sig
  IssueProof := Unit
  SpendProof := SpendProof

/-- Concrete `VOLE-ACT` `BlindCom` using uniform `24`-byte (`192`-bit) opening `r` and
`kp800ActCom π`. -/
@[expose] noncomputable def voleActBlindCom (π : Equiv.Perm (FixedBytes 100)) :
    BlindCom (ActComMsg Unit (FixedBytes 32)) (FixedBytes 32) (FixedBytes 24) where
  openSample := ProbComp.uniform (FixedBytes 24)
  eval := kp800ActCom π

/-- Concrete `VOLE-ACT` spend statement type. -/
abbrev VoleActSpendStmt (PK : Type) : Type :=
  ActSpendStmt PK (FixedBytes 32) (FixedBytes 32) (FixedBytes 24) (FixedBytes 32)

/-- Concrete `VOLE-ACT` spend witness type. -/
abbrev VoleActSpendWit (Sig : Type) : Type :=
  ActSpendWit Unit (FixedBytes 24) (FixedBytes 32) (FixedBytes 16) Sig

/-- Concrete `VOLE-ACT` `ActConfig` (`maxCredit = 2^64 - 1`, `proofFreeIssue = true`,
squeezed `(c, nf)` derivation, uniform `16`-byte issuer signing salt). -/
@[expose] noncomputable def voleActConfig {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTag π) sig stmt wit) :
    ActConfig (voleActCarriers PK SK Sig SpendProof) where
  maxCredit := u64Max
  maxCredit_pos := by decide
  nfSecretGen := pure ()
  deriveNf := kp800ActDeriveNf π
  proofFreeIssue := true
  mint :=
    { com := voleActBlindCom π
      saltSample := ProbComp.uniform (FixedBytes 16)
      tag := kp800ActTag π
      sig := sig
      issueProof := proofFreeIssueSystem _ _ }
  spendSys := spendSys
  spendRel_iff := hRel
  issueRel_iff := fun _ _ => Iff.rfl

/-- Concrete `VOLE-ACT` `ACT.Scheme` (`vole-mole-rs/src/act`). -/
@[expose] noncomputable def voleActScheme {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTag π) sig stmt wit) :
    ACT.Scheme (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  commitProveACT (voleActConfig π sig spendSys hRel)

/-! ### Exact spend-circuit equivalence for both `Small` (deg `32`) and `Fast` (deg `9`) -/

/-- Auxiliary circuit witness for `vole-mole-rs` `VOLE-ACT` spend in `mode` (`Small` or `Fast`):
three `KP800` MitM midpoint witnesses (`300` B for `Small`, `600` B for `Fast`), `16` bytes
(`128` bits) of full ripple carries `(k1, k2)`, and `1` flag byte (`556` B / `856` B total spend
witness with `119` B UOV preimage). -/
structure VoleActSpendAux (mode : Kp800Mode) where
  /-- MitM midpoint witness for `Com(t, r) → (c, nf)`. -/
  midComOld : Kp800MitmWitness mode
  /-- MitM midpoint witness for `Tag(c, x, salt, ctx_cred, is_init) → y`. -/
  midTag : Kp800MitmWitness mode
  /-- MitM midpoint witness for `Com(t_next, r_next) → (c_next, _)`. -/
  midComNew : Kp800MitmWitness mode
  /-- `64` ripple carries `k1` for `t + x`. -/
  k1 : Fin 64 → ZMod 2
  /-- `64` ripple carries `k2` for `t_next + debit`. -/
  k2 : Fin 64 → ZMod 2
  /-- Flag byte (bit `0 = is_init`, bits `1..7 = 0`). -/
  flagByte : Fin 8 → ZMod 2

/-- `ZMod 2`-wired `VOLE-ACT` spend-circuit constraint relation for `mode` (`Small` deg `32` or
`Fast` deg `9`), combining:
* three `KP800` MitM evaluations (checking **both** `c` and squeezed `nf` from `Com(t, r)`),
* `rippleBalanceConstraints` (`65`-bit full ripple-carry adder for `t + x = t_next + debit`),
* `flagByteConstraints` and `initZeroConstraints` (`is_init · t_i = 0`), and
* signature verification against the `45`-byte `Tag` output (further bridged to the concrete
  degree-`2` `OV(256, 119, 45)` QuickSilver RLC residual below). -/
structure VoleActSpendCircuit {PK SK Sig : Type} (mode : Kp800Mode)
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig)
    (aux : VoleActSpendAux mode) : Prop where
  /-- Old committed credit `t` fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta `x` fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit `tNext` fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public `debit` fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- `Com(t, r)` MitM meet constraint(s). -/
  comOld_meet :
    kp800MitmMeet rc mode
      (fixedBytes100ToKState (actComState ⟨natToFixedBytesLE 8 wit.t, wit.r⟩)) aux.midComOld
  /-- `Com(t, r)` squeezed `56`-byte output matches `(wit.c, stmt.nf)`. -/
  comOld_out :
    actComOutputPair (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midComOld)) =
      (wit.c, stmt.nf)
  /-- `Tag(c, x, salt, ctx_cred, is_init)` MitM meet constraint(s). -/
  tag_meet :
    kp800MitmMeet rc mode
      (fixedBytes100ToKState
        (actTagState ⟨wit.c, natToFixedBytesLE 8 wit.x, wit.salt, stmt.ctxIss, wit.isInit⟩))
      aux.midTag
  /-- Signature verification on the `45`-byte `Tag` output prefix. -/
  sig_ok :
    sig.verify stmt.pk
      (uovTargetOutputEquiv (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midTag))).1
      wit.s = true
  /-- `Com(t_next, r_next)` MitM meet constraint(s). -/
  comNew_meet :
    kp800MitmMeet rc mode
      (fixedBytes100ToKState (actComState ⟨natToFixedBytesLE 8 wit.tNext, wit.rNext⟩))
      aux.midComNew
  /-- `Com(t_next, r_next)` `32`-byte commitment prefix matches `stmt.cNext`. -/
  comNew_out :
    (actComOutputPair (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midComNew))).1 =
      stmt.cNext
  /-- Full `64`-bit ripple-carry balance constraints (`t + x = t_next + debit`, `16` carry B). -/
  balance_ok :
    rippleBalanceConstraints
      (fixedBytesToBits (natToFixedBytesLE 8 wit.t))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.x))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.tNext))
      (fixedBytesToBits (natToFixedBytesLE 8 stmt.debit))
      aux.k1 aux.k2
  /-- `flags` byte encodes `isInit` in bit `0`. -/
  flag_bit0 : aux.flagByte 0 = BitString.bitVal (ZMod 2) wit.isInit
  /-- `flags` byte satisfies `flagByteConstraints`. -/
  flag_ok : flagByteConstraints aux.flagByte
  /-- Quadratic `is_init · t_i = 0` constraint on all `64` bits of `t`. -/
  init_zero : initZeroConstraints (aux.flagByte 0) (fixedBytesToBits (natToFixedBytesLE 8 wit.t))

private lemma bitsToNat_u64 {n : ℕ} (hn : n ≤ u64Max) :
    bitsToNat 64 (fixedBytesToBits (natToFixedBytesLE 8 n)) = n :=
  bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8)
    (Nat.lt_of_le_of_lt hn (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos))

/-- **Unified spend-circuit equivalence (`Small` and `Fast`):** for any `mode : Kp800Mode` and
round constants `rc`, `∃ aux, VoleActSpendCircuit mode rc sig stmt wit aux` iff `ActSpendRel`
holds for `keccakP800Perm rc`. -/
theorem voleActSpendCircuit_iff {PK SK Sig SpendProof : Type} (mode : Kp800Mode)
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig) :
    (∃ aux : VoleActSpendAux mode, VoleActSpendCircuit mode rc sig stmt wit aux) ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true
        (kp800ActDeriveNf (keccakP800Perm rc))
        (voleActBlindCom (keccakP800Perm rc))
        (kp800ActTag (keccakP800Perm rc)) sig stmt wit := by
  have hPerm (s : FixedBytes 100) :
      keccakP800Perm rc s =
        kStateToFixedBytes100 (kp800MitmOut rc mode (kp800MitmHonest rc mode
          (fixedBytes100ToKState s))) := by
    rw [kp800MitmOut_honest]
    rfl
  constructor
  · rintro ⟨aux, h⟩
    have hOld := (kp800MitmMeet_iff rc mode _ aux.midComOld).mp h.comOld_meet
    have hTag := (kp800MitmMeet_iff rc mode _ aux.midTag).mp h.tag_meet
    have hNew := (kp800MitmMeet_iff rc mode _ aux.midComNew).mp h.comNew_meet
    have hBal := ((rippleBalanceConstraints_iff _ _ _ _ _ _).mp h.balance_ok).1
    rw [bitsToNat_u64 h.t_le, bitsToNat_u64 h.x_le, bitsToNat_u64 h.tNext_le,
      bitsToNat_u64 h.debit_le] at hBal
    have hComOld : kp800ActComSplit (keccakP800Perm rc) wit.t wit.r = (wit.c, stmt.nf) := by
      simpa only [kp800ActComSplit, hPerm, ← hOld] using h.comOld_out
    exact
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        balance_eq := hBal
        init_guard := fun hinit => by
          have hbits := (initZeroConstraints_iff_imp (h.flag_ok.1 0) _).mp h.init_zero
            (by simp only [h.flag_bit0, hinit, BitString.bitVal_true])
          exact (bitsToNat_u64 h.t_le).symm.trans ((bitsToNat_eq_zero_iff 64 _).mpr hbits)
        nf_eq := congrArg Prod.snd hComOld
        com_eq := congrArg Prod.fst hComOld
        sig_valid := by
          simpa only [kp800ActTag, kp800ActTagOfInput, toActTagInput, hPerm, ← hTag] using h.sig_ok
        comNext_eq := by
          simpa only [voleActBlindCom, kp800ActCom, kp800ActComSplit, hPerm, ← hNew] using
            h.comNew_out }
  · intro h
    let tb := fixedBytesToBits (natToFixedBytesLE 8 wit.t)
    let xb := fixedBytesToBits (natToFixedBytesLE 8 wit.x)
    let tnb := fixedBytesToBits (natToFixedBytesLE 8 wit.tNext)
    let db := fixedBytesToBits (natToFixedBytesLE 8 stmt.debit)
    let fb : Fin 8 → ZMod 2 := fun i => if i = 0 then BitString.bitVal (ZMod 2) wit.isInit else 0
    have hfb : flagByteConstraints fb := (flagByteConstraints_iff fb).mpr
      ⟨by cases hi : wit.isInit <;> simp [fb, hi], fun i hi => ite_eq_right hi⟩
    refine ⟨⟨kp800MitmHonest rc mode (fixedBytes100ToKState
          (actComState ⟨natToFixedBytesLE 8 wit.t, wit.r⟩)),
        kp800MitmHonest rc mode (fixedBytes100ToKState
          (actTagState ⟨wit.c, natToFixedBytesLE 8 wit.x, wit.salt, stmt.ctxIss, wit.isInit⟩)),
        kp800MitmHonest rc mode (fixedBytes100ToKState
          (actComState ⟨natToFixedBytesLE 8 wit.tNext, wit.rNext⟩)),
        rippleCarries tb xb, rippleCarries tnb db, fb⟩,
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        comOld_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        comOld_out := by
          have hcom : kp800ActComSplit (keccakP800Perm rc) wit.t wit.r = (wit.c, stmt.nf) :=
            Prod.ext h.com_eq h.nf_eq
          simpa only [kp800ActComSplit, hPerm] using hcom
        tag_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        sig_ok := by
          simpa only [kp800ActTag, kp800ActTagOfInput, toActTagInput, hPerm] using h.sig_valid
        comNew_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        comNew_out := by
          simpa only [voleActBlindCom, kp800ActCom, kp800ActComSplit, hPerm] using h.comNext_eq
        balance_ok := (rippleBalanceConstraints_iff tb xb tnb db _ _).mpr
          ⟨by
            rw [bitsToNat_u64 h.t_le, bitsToNat_u64 h.x_le, bitsToNat_u64 h.tNext_le,
              bitsToNat_u64 h.debit_le]
            exact h.balance_eq, rfl, rfl⟩
        flag_bit0 := rfl
        flag_ok := hfb
        init_zero := (initZeroConstraints_iff_imp (hfb.1 0) tb).mpr fun hb0 => by
          have hinit : wit.isInit = true := by
            cases hi : wit.isInit <;> simp [fb, hi] at hb0 ⊢
          exact (bitsToNat_eq_zero_iff 64 tb).mp
            ((bitsToNat_u64 h.t_le).trans (h.init_guard hinit)) }⟩

/-! ### Concrete `OV(256, 119, 45)` QuickSilver RLC soundness for `VOLE-ACT` spend -/

/-- Exact QuickSilver RLC residual checking `P(s) = Tag(c, x, salt, ctx_cred, is_init)`
inside `VOLE-ACT` spend (`src/act/spend.rs::SpendRelation::constraints`). The quadratic map term
`lp = qsEvalCombinedPublicMap ...` has degree `2`, while the full circuit constraint
`ly + lift(lp) = 0` carries `OUTPUT_DEGREE` (`32` in `Small` mode, `8` in `Fast` mode) from
`tag_out`. -/
@[expose] noncomputable def voleActUovRlcResidual
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256) (l : Fin uovM → GF128)
    (tagOut : FixedBytes uovM) (s : FixedBytes uovN) : GF128 :=
  qsEvalCombinedPublicMap P l (fun i => embedByte (s i)) + combineBytes l tagOut

/-- Completeness of `voleActUovRlcResidual`: any valid UOV preimage `uovVerifyBytes P tagOut s`
vanishes for every RLC challenge `l : Fin 45 → GF128`. -/
theorem voleActSpendCircuit_uovRlc_complete
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular) (l : Fin uovM → GF128)
    (tagOut : FixedBytes uovM) (s : FixedBytes uovN)
    (hver : uovVerifyBytes P tagOut s = true) :
    voleActUovRlcResidual P l tagOut s = 0 := by
  have heq : uovEvalBytes P s = tagOut := of_decide_eq_true hver
  rw [voleActUovRlcResidual, qsEvalCombinedPublicMap_uovEvalBytes P hUT, heq,
    CharTwo.add_self_eq_zero]

/-- **Exact `2^-128` RLC soundness error for `VOLE-ACT` UOV verification:** if
`uovVerifyBytes P tagOut s = false`, a uniform RLC challenge `l : Fin 45 → GF128` accepts
`voleActUovRlcResidual P l tagOut s = 0` with probability **exactly** `2^-128`. -/
theorem voleActSpendCircuit_uovRlc_soundness_error
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular) (tagOut : FixedBytes uovM) (s : FixedBytes uovN)
    (hfail : uovVerifyBytes P tagOut s = false) :
    (PMF.uniformOfFintype (Fin uovM → GF128)).toOuterMeasure
        {l | voleActUovRlcResidual P l tagOut s = 0} =
      1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have hne : bytesToF256Vec (uovEvalBytes P s) ≠ bytesToF256Vec tagOut := fun h => by
    have heq := bytesToF256Vec_injective h
    simp only [uovVerifyBytes, heq, decide_true, Bool.true_eq_false] at hfail
  have hset : {l : Fin uovM → GF128 | voleActUovRlcResidual P l tagOut s = 0} =
      {l : Fin uovM → GF128 |
        combine l (bytesToF256Vec (uovEvalBytes P s)) = combine l (bytesToF256Vec tagOut)} := by
    ext l
    simp only [Set.mem_ofPred_eq, voleActUovRlcResidual,
      qsEvalCombinedPublicMap_uovEvalBytes P hUT, combineBytes_eq_combine, CharTwo.add_eq_zero]
  rw [hset]
  exact toOuterMeasure_uniform_combine_eq hne

/-! ### Multi-round correctness -/

/-- Full multi-round `ACT.Scheme.Correct` for `voleActScheme` over any signature scheme `sig`
satisfying perfect `sig.Correct` and any complete spend proof system `spendSys`. -/
theorem voleActScheme_correct {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTag π) sig stmt wit) :
    (voleActScheme π sig spendSys hRel).Correct :=
  commitProveACT_correct (voleActConfig π sig spendSys hRel) hSig
    (proofFreeIssueSystem_complete _ _) hSpend

/-! ### Three proof-free-issuance necessity ablations (probability-1, 2-oracle-query attacks) -/

/-- Ablation 1 tag: drops `is_init` from `kp800ActTag` (forces `isInit := false`). -/
@[expose] def kp800ActTagNoIsInit (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (salt : FixedBytes 16) (attr : ActTagAttr (FixedBytes 32)) :
    FixedBytes 45 :=
  kp800ActTag π c salt { attr with isInit := false }

/-- Ablation 2 tag: drops `ctx_cred` from `kp800ActTag` (forces `ctxIss := 0`). -/
@[expose] def kp800ActTagNoCtxCred (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (salt : FixedBytes 16) (attr : ActTagAttr (FixedBytes 32)) :
    FixedBytes 45 :=
  kp800ActTag π c salt { attr with ctxIss := 0 }

/-- Two-query inflation adversary for Ablation 1 (no `is_init`) and Ablation 3
(no `is_init → t = 0`): computes `(c, nf) = Com(1, 0)`, issues `c` with `c₀ = 1` receiving
`(1, salt, σ)`, then spends `debit = 2` claiming `isInit = claimInit, t = 1, x = 1, tNext = 0`. -/
@[expose] def actInflationAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (claimInit : Bool) (ctx : FixedBytes 32) (chal : FixedBytes 32) :
    ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  fun pk _vk? => do
    let r : FixedBytes 24 := 0
    let (c, nf) := kp800ActComSplit π 1 r
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof)) ⟨c, ()⟩ 1 ctx)
    match resp? with
    | none => return ()
    | some resp =>
      let cNext := (kp800ActComSplit π 0 r).1
      let stmt : VoleActSpendStmt PK := ⟨pk, ctx, chal, nf, 2, cNext⟩
      let wit : VoleActSpendWit Sig :=
        ⟨(), 1, r, 1, claimInit, c, resp.salt, resp.sig, (), 0, r⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨nf, 2, cNext, pf⟩ ctx chal)
      return ()

/-- `actInflationAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem actInflationAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (claimInit : Bool) (ctx : FixedBytes 32) (chal : FixedBytes 32)
    (pk : PK) (vk? : Option PK) :
    (actInflationAblationAdv (SK := SK) π prove claimInit ctx chal pk vk?).IsQueryBounded 2 := by
  dsimp only [actInflationAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

/-- Two-query cross-context laundering adversary for Ablation 2 (no `ctx_cred` in `Tag`):
commits `(c, nf) = Com(0, 0)`, issues `1` credit under `ctx₁`, then spends `1` credit under
`ctx₂ ≠ ctx₁` (note `Com(t, r)` is context-free in `vole-mole-rs`, making `ctx_cred` in `Tag`
strictly essential!). -/
@[expose] def actCrossCtxAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ : FixedBytes 32) (chal : FixedBytes 32) :
    ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  fun pk _vk? => do
    let r : FixedBytes 24 := 0
    let (c, nf) := kp800ActComSplit π 0 r
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof)) ⟨c, ()⟩ 1 ctx₁)
    match resp? with
    | none => return ()
    | some resp =>
      let stmt : VoleActSpendStmt PK := ⟨pk, ctx₂, chal, nf, 1, c⟩
      let wit : VoleActSpendWit Sig := ⟨(), 0, r, 1, true, c, resp.salt, resp.sig, (), 0, r⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨nf, 1, c, pf⟩ ctx₂ chal)
      return ()

/-- `actCrossCtxAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem actCrossCtxAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ : FixedBytes 32) (chal : FixedBytes 32)
    (pk : PK) (vk? : Option PK) :
    (actCrossCtxAblationAdv (SK := SK) π prove ctx₁ ctx₂ chal pk vk?).IsQueryBounded 2 := by
  dsimp only [actCrossCtxAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

private lemma one_le_u64Max : 1 ≤ u64Max := by decide
private lemma two_le_u64Max : 2 ≤ u64Max := by decide

private lemma twoQueryConsAttack_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (tag : FixedBytes 32 → FixedBytes 16 → ActTagAttr (FixedBytes 32) → FixedBytes 45)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) tag sig stmt wit)
    (mode : ACT.VerifiabilityMode)
    (c cNext : FixedBytes 32) (nf : FixedBytes 24)
    (ctxIss ctxSpend : FixedBytes 32) (chal : FixedBytes 32)
    (debit : ℕ) (hDebit : debit ≤ u64Max)
    (mkWit : FixedBytes 16 → Sig → VoleActSpendWit Sig)
    (adv : ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)))
    (hAdv : ∀ pk vk?, adv pk vk? = do
      let resp? ← ProbOracleComp.query
        (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨c, ()⟩ 1 ctxIss)
      match resp? with
      | none => return ()
      | some resp =>
        let pf ← ProbOracleComp.sample
          (spendSys.prove ⟨pk, ctxSpend, chal, nf, debit, cNext⟩ (mkWit resp.salt resp.sig))
        let _ ← ProbOracleComp.query
          (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
            ⟨nf, debit, cNext, pf⟩ ctxSpend chal)
        return ())
    (hWin : (if ctxIss = ctxSpend then 1 else 0) < debit)
    (hVer : ∀ (pk : PK) (salt : FixedBytes 16) (σ : Sig),
      sig.verify pk (tag c salt ⟨true, 1, ctxIss⟩) σ = true →
      ∀ pf ∈ (spendSys.prove ⟨pk, ctxSpend, chal, nf, debit, cNext⟩
          (mkWit salt σ)).eval.support,
        spendSys.verify ⟨pk, ctxSpend, chal, nf, debit, cNext⟩ pf = true) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := one_le_u64Max,
        nfSecretGen := pure (), deriveNf := kp800ActDeriveNf π,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, ProbComp.uniform (FixedBytes 16), tag, sig,
          proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) mode adv) = 1 := by
  intro cfg
  have heval : (ACT.consExperiment (commitProveACT cfg) mode adv).eval = PMF.pure true := by
    simp only [ACT.consExperiment,
      show (commitProveACT cfg).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> sig.keyGen from rfl,
      pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    rw [hAdv]
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      pmf_norm]
    have hq1 : ((ACT.consOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩
        (.issue ⟨c, ()⟩ 1 ctxIss)).run ⟨[], [], [], [], []⟩).eval =
        (ProbComp.uniform (FixedBytes 16)).eval.bind fun salt =>
          (sig.sign kp.2 (tag c salt ⟨true, 1, ctxIss⟩)).eval.bind fun σ =>
            PMF.pure (some ⟨1, salt, σ⟩, ⟨[(ctxIss, 1)], [], [], [], []⟩) := by
      simp only [StateT.run, ACT.consOracle, commitProveACT, cfg, actValidInitCredit, actIssueAttr,
        proofFreeIssueSystem, Nat.zero_lt_one, one_le_u64Max, and_self, decide_true, Bool.true_or,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    rw [hq1]
    simp only [pmf_norm, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun salt _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun σ hσ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
    have hok := hVer kp.1 salt σ (hSig kp hkp _ σ hσ) pf hpf
    simp only [StateT.run, ACT.consOracle, commitProveACT, cfg, hDebit, decide_true, hok,
      Bool.and_self, ↓reduceIte, List.not_mem_nil, decide_false, Bool.false_eq_true,
      ACT.consAccept, ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded,
      ACT.ConsState.totalSpent, ACT.sumForCtx, List.map_cons, List.map_nil, List.any_cons,
      List.any_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Bool.or_false, pmf_norm]
    by_cases hctx : ctxIss = ctxSpend
    · simp only [hctx, ↓reduceIte] at hWin
      simp only [hctx, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, hWin]
    · simp only [hctx, ↓reduceIte] at hWin
      simp only [hctx, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
        hWin, decide_true]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- **Ablation 1 (`is_init` in `Tag` is necessary):** assuming `sig.Correct` and
`spendSys.Complete`, omitting `is_init` from `Tag` lets `actInflationAblationAdv` win
`ACT.consExperiment` with probability `1` in `2` oracle queries. -/
theorem ablation_noIsInit_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTagNoIsInit π) sig stmt wit)
    (mode : ACT.VerifiabilityMode) (ctx : FixedBytes 32) (chal : FixedBytes 32) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := by decide,
        nfSecretGen := pure (), deriveNf := kp800ActDeriveNf π,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, ProbComp.uniform (FixedBytes 16), kp800ActTagNoIsInit π, sig,
          proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability
      (ACT.consExperiment (commitProveACT cfg) mode
        (actInflationAblationAdv π spendSys.prove false ctx chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTagNoIsInit π) sig hSig spendSys hRel mode
    (kp800ActComSplit π 1 0).1 (kp800ActComSplit π 0 0).1 (kp800ActComSplit π 1 0).2
    ctx ctx chal 2 two_le_u64Max
    (fun salt σ => ⟨(), 1, 0, 1, false, (kp800ActComSplit π 1 0).1, salt, σ, (), 0, 0⟩)
    (actInflationAblationAdv π spendSys.prove false ctx chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [↓reduceIte, Nat.one_lt_ofNat])
    fun _ _ _ hsig pf hpf => hSpend _ _ ((hRel _ _).mpr
      { t_le := one_le_u64Max
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := two_le_u64Max
        balance_eq := rfl
        init_guard := fun h => Bool.noConfusion h
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-- **Ablation 2 (`ctx_cred` in `Tag` is necessary):** assuming `sig.Correct` and
`spendSys.Complete`, omitting `ctx_cred` from `Tag` lets `actCrossCtxAblationAdv` win per-context
`ACT.consExperiment` with probability `1` for any `ctx₁ ≠ ctx₂` in `2` oracle queries. -/
theorem ablation_noCtxCred_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTagNoCtxCred π) sig stmt wit)
    (mode : ACT.VerifiabilityMode) {ctx₁ ctx₂ : FixedBytes 32} (hne : ctx₁ ≠ ctx₂)
    (chal : FixedBytes 32) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := by decide,
        nfSecretGen := pure (), deriveNf := kp800ActDeriveNf π,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, ProbComp.uniform (FixedBytes 16), kp800ActTagNoCtxCred π, sig,
          proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability
      (ACT.consExperiment (commitProveACT cfg) mode
        (actCrossCtxAblationAdv π spendSys.prove ctx₁ ctx₂ chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTagNoCtxCred π) sig hSig spendSys hRel mode
    (kp800ActComSplit π 0 0).1 (kp800ActComSplit π 0 0).1 (kp800ActComSplit π 0 0).2
    ctx₁ ctx₂ chal 1 one_le_u64Max
    (fun salt σ => ⟨(), 0, 0, 1, true, (kp800ActComSplit π 0 0).1, salt, σ, (), 0, 0⟩)
    (actCrossCtxAblationAdv π spendSys.prove ctx₁ ctx₂ chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [hne, ↓reduceIte, Nat.zero_lt_one])
    fun _ _ _ hsig pf hpf => hSpend _ _ ((hRel _ _).mpr
      { t_le := Nat.zero_le _
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := one_le_u64Max
        balance_eq := rfl
        init_guard := fun _ => rfl
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-- Ablated ACT spend relation identical to `ActSpendRel` except the `init_guard`
(`isInit = true → t = 0`) field is dropped. -/
structure VoleActSpendRelNoInitZero {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig) : Prop where
  /-- Old committed credit `t` fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta `x` fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit `tNext` fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public `debit` fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Exact non-wrapping balance conservation `t + x = tNext + debit`. -/
  balance_eq : wit.t + wit.x = wit.tNext + stmt.debit
  /-- Squeezed nullifier matches statement. -/
  nf_eq : kp800ActDeriveNf π ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = stmt.nf
  /-- Old commitment opens to `t` under `r`. -/
  com_eq : kp800ActCom π ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = wit.c
  /-- Issuer signature verifies on the full salted five-argument tag. -/
  sig_valid : sig.verify stmt.pk
    (kp800ActTag π wit.c wit.salt ⟨wit.isInit, wit.x, stmt.ctxIss⟩) wit.s = true
  /-- New commitment `cNext` opens to `tNext` under `rNext`. -/
  comNext_eq : kp800ActCom π ⟨wit.nfSecNext, stmt.ctxIss, wit.tNext⟩ wit.rNext = stmt.cNext

/-- **Ablation 3 (`is_init → t = 0` constraint is necessary):** assuming `sig.Correct` and
`baseSpend.Complete`, keeping the full salted five-argument `kp800ActTag` while dropping
`is_init → t = 0` lets `actInflationAblationAdv` win `ACT.consExperiment` with probability `1` in
`2` oracle queries. -/
theorem ablation_noInitZero_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (baseSpend : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hBase : baseSpend.Complete)
    (hRelaxed : ∀ (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig),
      VoleActSpendRelNoInitZero π sig stmt wit → baseSpend.rel stmt wit)
    (mode : ACT.VerifiabilityMode) (ctx : FixedBytes 32) (chal : FixedBytes 32) :
    let ablatedScheme : ACT.Scheme (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
      voleActScheme π sig
        { rel := ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true
            (kp800ActDeriveNf π) (voleActBlindCom π) (kp800ActTag π) sig
          prove := baseSpend.prove, verify := baseSpend.verify, simProve := baseSpend.simProve }
        (fun _ _ => Iff.rfl)
    Experiment.succProbability
      (ACT.consExperiment ablatedScheme mode
        (actInflationAblationAdv π baseSpend.prove true ctx chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTag π) sig hSig
    { rel := ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true
        (kp800ActDeriveNf π) (voleActBlindCom π) (kp800ActTag π) sig
      prove := baseSpend.prove, verify := baseSpend.verify, simProve := baseSpend.simProve }
    (fun _ _ => Iff.rfl) mode
    (kp800ActComSplit π 1 0).1 (kp800ActComSplit π 0 0).1 (kp800ActComSplit π 1 0).2
    ctx ctx chal 2 two_le_u64Max
    (fun salt σ => ⟨(), 1, 0, 1, true, (kp800ActComSplit π 1 0).1, salt, σ, (), 0, 0⟩)
    (actInflationAblationAdv π baseSpend.prove true ctx chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [↓reduceIte, Nat.one_lt_ofNat])
    fun _ _ _ hsig pf hpf => hBase _ _ (hRelaxed _ _
      { t_le := one_le_u64Max
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := two_le_u64Max
        balance_eq := rfl
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys (mode : Kp800Mode) : PresentationSystem (VoleActSpendStmt Bool)
        (VoleActSpendWit (Bool × FixedBytes 45)) (VoleActSpendWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleActSpendCircuit mode rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
            (VoleActSpendWit (Bool × FixedBytes 45)))
          u64Max true (kp800ActDeriveNf π) (voleActBlindCom π) (kp800ActTag π) sig stmt pf,
        fun _ => pure ⟨(), 0, 0, 0, false, 0, 0, (false, 0), (), 0, 0⟩⟩
    let hRel (mode : Kp800Mode) := fun stmt wit => voleActSpendCircuit_iff
      (SpendProof := VoleActSpendWit (Bool × FixedBytes 45)) mode rc sig stmt wit
    let badStmt : VoleActSpendStmt Bool := ⟨true, 0, 0, 0, 2, 0⟩
    let badWit : VoleActSpendWit (Bool × FixedBytes 45) :=
      ⟨(), 1, 0, 1, true, 0, 0, (true, 0), (), 0, 0⟩
    (voleActScheme π sig (spendSys .small) (hRel .small)).Correct ∧
      (voleActScheme π sig (spendSys .fast) (hRel .fast)).Correct ∧
      (¬ ∃ aux, VoleActSpendCircuit .small rc sig badStmt badWit aux) ∧
      (¬ ∃ aux, VoleActSpendCircuit .fast rc sig badStmt badWit aux) := by
  intro rc π sig spendSys hRel badStmt badWit
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend (mode : Kp800Mode) : (spendSys mode).Complete := fun stmt wit hrel pf hpf => by
    simp only [spendSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkActSpendRel_eq_true_iff (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
      (VoleActSpendWit (Bool × FixedBytes 45))) _ _ _ _ _ _ _ _).mpr ((hRel mode stmt pf).mp hrel)
  exact ⟨voleActScheme_correct π sig hSig (spendSys .small) (hSpend .small) (hRel .small),
    voleActScheme_correct π sig hSig (spendSys .fast) (hSpend .fast) (hRel .fast),
    fun h => Nat.one_ne_zero (((hRel .small badStmt badWit).mp h).init_guard rfl),
    fun h => Nat.one_ne_zero (((hRel .fast badStmt badWit).mp h).init_guard rfl)⟩

end Cslib.Crypto.AnonymousToken.VoleAct
