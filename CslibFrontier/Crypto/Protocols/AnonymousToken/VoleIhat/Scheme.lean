/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon

/-!
# Concrete `VOLE-IHAT` Scheme, Circuit Equivalences (`Small`/`Fast`), UOV RLC, and OMUF

Concrete instantiation of Issuer-Hiding Anonymous Tokens (`VOLE-IHAT`) matching `vole-mole-rs`
([VoleMoleRs2026], commit `653e0e88`, `src/ihat/{mod,issue,redeem}.rs`) over `Keccak-p[800, 12]`
(`KP800`, [NISTFIPS202]) and `OV(256, 119, 45)`:

* **Proof-free salted issuance with opening reuse (`src/ihat/issue.rs`, `src/ihat/mod.rs`):**
  `IssueProof := Unit`; client samples a single `24`-byte (`192`-bit) secret opening `r` that
  doubles as the nullifier key (`NfKey := FixedBytes 24`, `Opening := Unit`) and sends
  `c = Com(r) = π(ihatComState r)[..32]`. The Anchor samples a fresh `16`-byte signing `salt` and
  signs `Tag(c:32, salt:16, ctx_iss:32) → 45` B UOV target (`ctx_iss` is `32` bytes).
* **Multishow nullifier derivation (`src/ihat/mod.rs::derive`):**
  `Derive(r:24, ctx_red:32, show_index:2) → nf:24` with `u16` show limit `maxShows ≤ 65535` and
  `u32` Anchor-Set cardinality limit `anchors.length ≤ 2^32 - 1`.
* **Both `Small` (degree `32`, `494 + ⌈n/8⌉` B witness / `12719` B proof at `n = 64`) and `Fast`
  (degree `9`, `794 + ⌈n/8⌉` B witness / `16554` B proof at `n = 64`) redemption circuits:**
  three `KP800` MitM evaluations (`Com`, `Tag`, `Derive`), degree-`9` `eq_hi` 16-bit strict range
  check (`rangeCheck16Deg9`), one-hot Anchor selector (`oneHotSelectorConstraints`, `⌈n/8⌉` B),
  and concrete selected-Anchor degree-`3` `OV(256, 119, 45)` QuickSilver RLC soundness (`2^-128`).
* **Concrete `IHAT-OMUF` security bound:** directly instantiates
  `MintPresent.commitProveIHAT_omufExperiment_succProbability_le` with zero issuance-extraction
  overhead (`proofFreeIssue = true`) and projects the commitment-binding term via
  `MintPresent.eval_bindingExperiment_ihatOmufNfKeyBinder_eq` onto the context-free `24`-byte
  commitment scheme `kp800IhatNfKeyBlindCom π`, so a commitment-binding break is literally a
  genuine `Com(r₁) = Com(r₂)` (`r₁ ≠ r₂`) collision on `kp800IhatComOfInput`.

## Main definitions

* `kp800IhatCom`, `kp800IhatTag`: concrete `vole-mole-rs` `VOLE-IHAT` `KP800` primitives.
* `voleIhatCarriers`, `voleIhatBlindCom`, `VoleIhatRedeemStmt`, `VoleIhatRedeemWit`,
  `voleIhatConfig`, `voleIhatScheme`: concrete `VOLE-IHAT` carriers, configuration, and
  `IHAT.Scheme` instantiation.
* `VoleIhatRedeemAux`, `VoleIhatRedeemCircuit`, `voleIhatUovRlcResidual`: unified `Small`/`Fast`
  redemption-circuit witness and constraint relation plus selected-Anchor degree-`3` UOV RLC
  residual.

## Main results

* `voleIhatRedeemCircuit_iff`: exact circuit-to-relation equivalence for both `Small` and `Fast`.
* `voleIhatRedeemCircuit_uovRlc_complete`, `voleIhatRedeemCircuit_uovRlc_soundness_error`: exact
  completeness and `2^-128` RLC soundness error for concrete selected-Anchor `OV(256, 119, 45)`
  verification.
* `voleIhatScheme_issueCorrect`, `voleIhatScheme_redeemCorrect_withinCaps`,
  `voleIhatScheme_not_unbounded_redeemCorrect`, `voleIhatScheme_nullifierDeterministic`:
  correctness, `u16` cap-boundary witness, and unconditional nullifier determinism.
* `voleIhatScheme_omuf_le`: concrete `N`-Anchor multishow `IHAT-OMUF` reduction with vanishing
  issuance-extraction term (`= 0`).

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/ihat/{mod,issue,redeem}.rs`.
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleIhat

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.UOV
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits

/-! ### Concrete `VOLE-IHAT` primitives and scheme (`src/ihat/mod.rs`) -/

/-- Concrete `VOLE-IHAT` `32`-byte commitment `Com(r) = π(ihatComState r)[..32]` where the
`24`-byte opening `r` doubles directly as `NfKey` (`Opening := Unit`, `src/ihat/mod.rs::commit`).
-/
@[expose] def kp800IhatCom (π : Equiv.Perm (FixedBytes 100))
    (m : IhatComMsg (FixedBytes 24) (FixedBytes 32)) (_ : Unit) : FixedBytes 32 :=
  kp800IhatComOfInput π ⟨m.nfKey⟩

/-- Concrete `VOLE-IHAT` `45`-byte salted tag `Tag(c, salt, ctx_iss) = π(ihatTagState ...)[..45]`
(`src/ihat/mod.rs::tag`). -/
@[expose] def kp800IhatTag (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (salt : FixedBytes 16) (ctxIss : FixedBytes 32) : FixedBytes 45 :=
  kp800IhatTagOfInput π ⟨c, salt, ctxIss⟩

/-- Concrete `IhatCarriers` for `vole-mole-rs` `VOLE-IHAT` (`Context = Challenge = FixedBytes 32`,
`NfKey = Nullifier = FixedBytes 24`, `Opening = Unit`, `Salt = FixedBytes 16`,
`Com = FixedBytes 32`, `Target = FixedBytes 45`, `IssueProof = Unit`). -/
abbrev voleIhatCarriers (PK SK Sig RedeemProof : Type) : IhatCarriers where
  PK := PK
  SK := SK
  Context := FixedBytes 32
  Challenge := FixedBytes 32
  NfKey := FixedBytes 24
  Nullifier := FixedBytes 24
  Com := FixedBytes 32
  Opening := Unit
  Salt := FixedBytes 16
  Target := FixedBytes 45
  Sig := Sig
  IssueProof := Unit
  RedeemProof := RedeemProof

/-- Context-free `24`-byte `BlindCom` for `vole-mole-rs` `Com(r)` (`src/ihat/mod.rs::commit`),
keyed only by the `24`-byte opening `r` without the ignored `ctx_iss` field. Used as the genuine
collision-binding target in `voleIhatScheme_omuf_le`. -/
@[expose] def kp800IhatNfKeyBlindCom (π : Equiv.Perm (FixedBytes 100)) :
    BlindCom (FixedBytes 24) (FixedBytes 32) Unit where
  openSample := pure ()
  eval r _ := kp800IhatComOfInput π ⟨r⟩

/-- Concrete `VOLE-IHAT` `BlindCom`: `r : FixedBytes 24` is sampled via `nfKeyGen` and doubles as
the commitment opening (`Opening := Unit`, `eval m _ = Com(m.nfKey)`). -/
@[expose] def voleIhatBlindCom (π : Equiv.Perm (FixedBytes 100)) :
    BlindCom (IhatComMsg (FixedBytes 24) (FixedBytes 32)) (FixedBytes 32) Unit where
  openSample := pure ()
  eval := kp800IhatCom π

/-- Public redemption statement `(anchors, ctxIss, ctxRed, chal, maxShows, nf)` for `VOLE-IHAT`. -/
abbrev VoleIhatRedeemStmt (PK : Type) : Type :=
  IhatRedeemStmt PK (FixedBytes 32) (FixedBytes 32) (FixedBytes 24)

/-- Private redemption witness `(anchorIdx, r, (), salt, showIndex, sig)` for `VOLE-IHAT`. -/
abbrev VoleIhatRedeemWit (Sig : Type) : Type :=
  IhatRedeemWit (FixedBytes 24) Unit (FixedBytes 16) Sig

/-- Concrete `VOLE-IHAT` `IhatConfig` (`proofFreeIssue = true`, uniform `24`-byte `r`, uniform
`16`-byte Anchor signing `salt`, `maxShowsCap = some 65535`, `maxAnchorsCap = some (2^32 - 1)`). -/
@[expose] noncomputable def voleIhatConfig {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (kp800IhatTag π) sig stmt wit) :
    IhatConfig (voleIhatCarriers PK SK Sig RedeemProof) where
  nfKeyGen := ProbComp.uniform (FixedBytes 24)
  deriveNf := kp800IhatDerive π
  proofFreeIssue := true
  maxShowsCap := some ihatMaxShows
  maxAnchorsCap := some ihatMaxAnchors
  mint :=
    { com := voleIhatBlindCom π
      saltSample := ProbComp.uniform (FixedBytes 16)
      tag := kp800IhatTag π
      sig := sig
      issueProof := proofFreeIssueSystem _ _ }
  redeemSys := redeemSys
  issueRel_iff := fun _ _ => Iff.rfl
  redeemRel_iff := hRedRel

/-- Concrete proof-free salted `VOLE-IHAT` `IHAT.Scheme` (`vole-mole-rs/src/ihat`). -/
@[expose] noncomputable def voleIhatScheme {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (kp800IhatTag π) sig stmt wit) :
    IHAT.Scheme (ihatTypes (voleIhatCarriers PK SK Sig RedeemProof)) :=
  commitProveIHAT (voleIhatConfig π sig redeemSys hRedRel)

/-! ### Unified `Small` / `Fast` redemption-circuit equivalence -/

/-- Encode a `u16` (`< 2^16`) as a `16`-bit `BitString 16`. -/
@[expose] def u16ToBitString (n : ℕ) : BitString 16 :=
  (BitString.equivFin 16).symm ⟨n % 2 ^ 16, Nat.mod_lt _ (by decide)⟩

private lemma equivFin_u16ToBitString {n : ℕ} (hn : n ≤ ihatMaxShows) :
    (BitString.equivFin 16 (u16ToBitString n) : ℕ) = n := by
  simp only [u16ToBitString, Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by decide))

/-- Auxiliary witness for `vole-mole-rs` `VOLE-IHAT` redemption in `mode` (`Small` or `Fast`):
committed digest `c`, three `KP800` MitM midpoint witnesses (`300` B `Small` / `600` B `Fast`),
padded one-hot Anchor selector bits `sel : Fin (8 * ⌈n/8⌉) → ZMod 2` (`⌈n/8⌉` B), and the `1`-byte
`eq_hi` auxiliary bit for the degree-`9` 16-bit strict range check (`494 + ⌈n/8⌉` B /
`794 + ⌈n/8⌉` B total witness with `119` B UOV preimage). -/
structure VoleIhatRedeemAux (mode : Kp800Mode) (n : ℕ) where
  /-- Committed `32`-byte digest `c = Com(r)`. -/
  c : FixedBytes 32
  /-- MitM midpoint witness for `Com(r) → c`. -/
  midCom : Kp800MitmWitness mode
  /-- MitM midpoint witness for `Tag(c, salt, ctx_iss) → y`. -/
  midTag : Kp800MitmWitness mode
  /-- MitM midpoint witness for `Derive(r, ctx_red, show_index) → nf`. -/
  midDerive : Kp800MitmWitness mode
  /-- Padded one-hot Anchor selector vector `b : Fin (8 * ⌈n/8⌉) → ZMod 2` (`⌈n/8⌉` bytes). -/
  sel : Fin (8 * VoleMoleCircuits.oneHotSelectorBytes n) → ZMod 2
  /-- Auxiliary `eq_hi` flag byte (bit `0 = [hi(showIndex) == hi(maxShows)]`, bits `1..7 = 0`). -/
  eqHiByte : Fin 8 → ZMod 2

/-- `ZMod 2`-wired `VOLE-IHAT` redemption-circuit constraint relation for `mode` (`Small` deg `32`
or `Fast` deg `9`), combining:
* three `KP800` MitM evaluations (`Com(r) = c`, `Tag(c, salt, ctx_iss) = y`,
  `Derive(r, ctx_red, show_index) = nf`),
* degree-`9` `rangeCheck16Deg9` (`eq_hi` + `cmpTree` enforcing `showIndex < maxShows ≤ 65535`),
* `oneHotSelectorConstraints` (`b_i · (b_i - 1) = 0`, `∑ b_i = 1`, `b_i · prefixXor_i = 0`), and
* signature verification under the selected Anchor (bridged to the concrete selected-Anchor
  degree-`3` `OV(256, 119, 45)` QuickSilver RLC residual below). -/
structure VoleIhatRedeemCircuit {PK SK Sig : Type} (mode : Kp800Mode)
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleIhatRedeemStmt PK) (wit : VoleIhatRedeemWit Sig)
    (aux : VoleIhatRedeemAux mode stmt.anchors.length) : Prop where
  /-- Public `u16` show-limit cap (`≤ 65535`). -/
  maxShows_le : stmt.maxShows ≤ ihatMaxShows
  /-- Public `u32` Anchor-Set cardinality cap (`≤ 2^32 - 1`). -/
  anchors_le : stmt.anchors.length ≤ ihatMaxAnchors
  /-- Public non-emptiness of the Anchor Set. -/
  anchors_pos : 0 < stmt.anchors.length
  /-- Public duplicate-freedom of the Anchor Set. -/
  anchors_nodup : stmt.anchors.Nodup
  /-- Witness show index fits in `u16` (`≤ 65535`). -/
  showIdx_u16 : wit.showIndex ≤ ihatMaxShows
  /-- Degree-`9` `eq_hi` range check enforces `showIndex < maxShows` and `eqHiByte` padding. -/
  showIdx_range :
    rangeCheck16Deg9
      (fixedBytesToBits (natToFixedBytesLE 2 wit.showIndex))
      (u16ToBitString stmt.maxShows)
      aux.eqHiByte
  /-- One-hot selector constraints hold on `aux.sel`. -/
  sel_oneHot : oneHotSelectorConstraints stmt.anchors.length anchors_pos aux.sel
  /-- One-hot selector selects index `wit.anchorIdx`. -/
  sel_idx : ∃ hlt : wit.anchorIdx < stmt.anchors.length,
    aux.sel ⟨wit.anchorIdx, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩ = 1
  /-- `Com(r)` MitM meet constraint(s). -/
  com_meet :
    kp800MitmMeet rc mode (fixedBytes100ToKState (ihatComState ⟨wit.nfKey⟩)) aux.midCom
  /-- `Com(r)` `32`-byte output equals `aux.c`. -/
  com_out :
    (kp800Com32OutputEquiv (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midCom))).1 = aux.c
  /-- `Tag(c, salt, ctx_iss)` MitM meet constraint(s). -/
  tag_meet :
    kp800MitmMeet rc mode
      (fixedBytes100ToKState (ihatTagState ⟨aux.c, wit.salt, stmt.ctxIss⟩)) aux.midTag
  /-- `Derive(r, ctx_red, show_index)` MitM meet constraint(s). -/
  derive_meet :
    kp800MitmMeet rc mode
      (fixedBytes100ToKState
        (ihatDeriveState ⟨wit.nfKey, stmt.ctxRed, natToFixedBytesLE 2 wit.showIndex⟩))
      aux.midDerive
  /-- `24`-byte nullifier output matches `stmt.nf`. -/
  derive_out :
    (ihatDeriveOutputEquiv (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midDerive))).1 =
      stmt.nf
  /-- Selected Anchor verifies `wit.sig` on the `45`-byte `Tag` output. -/
  sig_ok : ∀ hlt : wit.anchorIdx < stmt.anchors.length,
    sig.verify (stmt.anchors[wit.anchorIdx]'hlt)
      (uovTargetOutputEquiv (kStateToFixedBytes100 (kp800MitmOut rc mode aux.midTag))).1
      wit.sig = true

private lemma bitsToNat_u16 {n : ℕ} (hn : n ≤ ihatMaxShows) :
    bitsToNat 16 (fixedBytesToBits (natToFixedBytesLE 2 n)) = n :=
  bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 2)
    (Nat.lt_of_le_of_lt hn (by decide))

/-- **Unified redemption-circuit equivalence (`Small` and `Fast`):** for any `mode : Kp800Mode`
and round constants `rc`, `∃ aux, VoleIhatRedeemCircuit mode rc sig stmt wit aux` iff
`IhatRedeemRel` holds for `keccakP800Perm rc` with caps `(some 65535, some (2^32 - 1))`. -/
theorem voleIhatRedeemCircuit_iff {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (mode : Kp800Mode) (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleIhatRedeemStmt PK) (wit : VoleIhatRedeemWit Sig) :
    (∃ aux, VoleIhatRedeemCircuit mode rc sig stmt wit aux) ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive (keccakP800Perm rc))
        (voleIhatBlindCom (keccakP800Perm rc)) (kp800IhatTag (keccakP800Perm rc)) sig stmt wit := by
  have hPerm (s : FixedBytes 100) :
      keccakP800Perm rc s =
        kStateToFixedBytes100 (kp800MitmOut rc mode (kp800MitmHonest rc mode
          (fixedBytes100ToKState s))) := by
    rw [kp800MitmOut_honest]
    rfl
  constructor
  · rintro ⟨aux, h⟩
    have hcom := (kp800MitmMeet_iff rc mode _ aux.midCom).mp h.com_meet
    have htag := (kp800MitmMeet_iff rc mode _ aux.midTag).mp h.tag_meet
    have hder := (kp800MitmMeet_iff rc mode _ aux.midDerive).mp h.derive_meet
    have hne : stmt.anchors.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos h.anchors_pos)
    have hlt : wit.anchorIdx < stmt.anchors.length := h.sel_idx.1
    have hshow : wit.showIndex < stmt.maxShows := by
      have hr := ((rangeCheck16Deg9_iff _ _ _).mp h.showIdx_range).1
      rwa [bitsToNat_u16 h.showIdx_u16, equivFin_u16ToBitString h.maxShows_le] at hr
    have hcEq : kp800IhatCom (keccakP800Perm rc) ⟨wit.nfKey, stmt.ctxIss⟩ () = aux.c := by
      simpa only [kp800IhatCom, kp800IhatComOfInput, hPerm, ← hcom] using h.com_out
    exact
      { validAnchors := by
          simp only [IHAT.validAnchorSet, hne, Bool.not_false, h.anchors_nodup, decide_true,
            Bool.and_self]
        maxShows_cap := decide_eq_true h.maxShows_le
        maxAnchors_cap := decide_eq_true h.anchors_le
        anchorIdx_lt := hlt
        showIndex_lt := hshow
        nf_eq := by
          simpa only [kp800IhatDerive, kp800IhatDeriveBytes, hPerm, ← hder] using h.derive_out
        sig_valid := by
          simpa only [voleIhatBlindCom, hcEq, kp800IhatTag, kp800IhatTagOfInput, hPerm, ← htag]
            using h.sig_ok hlt }
  · intro h
    have hms : stmt.maxShows ≤ ihatMaxShows := of_decide_eq_true h.maxShows_cap
    have hval := Bool.and_eq_true _ _ |>.mp h.validAnchors
    have hshowU16 : wit.showIndex ≤ ihatMaxShows := le_trans h.showIndex_lt.le hms
    let c := kp800IhatCom (keccakP800Perm rc) ⟨wit.nfKey, stmt.ctxIss⟩ ()
    let ab := fixedBytesToBits (natToFixedBytesLE 2 wit.showIndex)
    let mb := u16ToBitString stmt.maxShows
    let eqHiByte := encodeEqHi ab mb
    let sel := encodeOneHot stmt.anchors.length wit.anchorIdx
    have hpos : 0 < stmt.anchors.length := List.length_pos_of_ne_nil fun hnil => by
      simpa only [hnil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true] using hval.1
    refine ⟨⟨c,
        kp800MitmHonest rc mode (fixedBytes100ToKState (ihatComState ⟨wit.nfKey⟩)),
        kp800MitmHonest rc mode (fixedBytes100ToKState (ihatTagState ⟨c, wit.salt, stmt.ctxIss⟩)),
        kp800MitmHonest rc mode (fixedBytes100ToKState
          (ihatDeriveState ⟨wit.nfKey, stmt.ctxRed, natToFixedBytesLE 2 wit.showIndex⟩)),
        sel, eqHiByte⟩,
      { maxShows_le := hms
        anchors_le := of_decide_eq_true h.maxAnchors_cap
        anchors_pos := hpos
        anchors_nodup := of_decide_eq_true hval.2
        showIdx_u16 := hshowU16
        showIdx_range := (rangeCheck16Deg9_iff ab mb eqHiByte).mpr
          ⟨by rw [bitsToNat_u16 hshowU16, equivFin_u16ToBitString hms]; exact h.showIndex_lt, rfl⟩
        sel_oneHot := (oneHotSelectorConstraints_iff stmt.anchors.length hpos sel).mpr
          ⟨⟨wit.anchorIdx, h.anchorIdx_lt⟩, fun u => by
            simp only [sel, encodeOneHot, h.anchorIdx_lt, and_true]⟩
        sel_idx := ⟨h.anchorIdx_lt, by
          simp only [sel, encodeOneHot, h.anchorIdx_lt, and_self, ↓reduceIte]⟩
        com_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        com_out := by simp only [c, kp800IhatCom, kp800IhatComOfInput, hPerm]
        tag_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        derive_meet := (kp800MitmMeet_iff rc mode _ _).mpr rfl
        derive_out := by
          simpa only [kp800IhatDerive, kp800IhatDeriveBytes, hPerm] using h.nf_eq
        sig_ok := fun _ => by
          simpa only [voleIhatBlindCom, c, kp800IhatTag, kp800IhatTagOfInput, hPerm] using
            h.sig_valid }⟩

/-! ### Concrete selected-Anchor `OV(256, 119, 45)` QuickSilver RLC soundness -/

/-- Exact selected-Anchor QuickSilver RLC residual (`src/ihat/mod.rs::add_signature_constraint`):
`∑ u, b_u · qsEvalCombinedPublicMap (anchors u) l (embedByte ∘ s) + combineBytes l tagOut = 0`.
The selected quadratic map term `lq = qsEvalSelectedPublicMap ...` has degree `3`, while the full
circuit constraint `lout + lift(lq) = 0` carries `OUTPUT_DEGREE` (`32` in `Small` mode, `8` in
`Fast` mode) from `tag_out`. -/
@[expose] noncomputable def voleIhatUovRlcResidual {a : ℕ}
    (anchors : Fin a → Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (l : Fin uovM → GF128) (sel : Fin a → GF128)
    (tagOut : FixedBytes uovM) (s : FixedBytes uovN) : GF128 :=
  qsEvalSelectedPublicMap anchors l sel (fun i => embedByte (s i)) + combineBytes l tagOut

/-- Completeness of `voleIhatUovRlcResidual`: for any one-hot selector `sel` at `idx` and any
valid UOV preimage `uovVerifyBytes (anchors idx) tagOut s = true`, the degree-`3` RLC residual
vanishes for every challenge `l : Fin 45 → GF128`. -/
theorem voleIhatRedeemCircuit_uovRlc_complete {a : ℕ}
    (anchors : Fin a → Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ u k, (anchors u k).IsUpperTriangular)
    (l : Fin uovM → GF128) (sel : Fin a → GF128) (idx : Fin a)
    (hSel : ∀ u, sel u = if u = idx then 1 else 0)
    (tagOut : FixedBytes uovM) (s : FixedBytes uovN)
    (hver : uovVerifyBytes (anchors idx) tagOut s = true) :
    voleIhatUovRlcResidual anchors l sel tagOut s = 0 := by
  have heq : uovEvalBytes (anchors idx) s = tagOut := of_decide_eq_true hver
  have hemb : (fun i => embedByte (s i)) = fun i => embedF256 (bytesToF256Vec s i) :=
    funext fun i => (embedF256_f256EquivByte_symm (s i)).symm
  rw [voleIhatUovRlcResidual, hemb, qsEvalSelectedPublicMap_eq_combine anchors hUT l sel idx hSel,
    combineBytes_eq_combine, ← heq, uovEvalBytes, bytesToF256Vec_f256VecToBytes,
    CharTwo.add_self_eq_zero]

/-- **Exact `2^-128` RLC soundness error for selected-Anchor `VOLE-IHAT` UOV verification:**
for any padded selector `selPad` satisfying `oneHotSelectorConstraints a ha selPad` over `GF128`
(selecting the unique index `idx`), if `uovVerifyBytes (anchors idx) tagOut s = false`, a uniform
RLC challenge `l : Fin 45 → GF128` accepts `voleIhatUovRlcResidual` with probability **exactly**
`2^-128`. -/
theorem voleIhatRedeemCircuit_uovRlc_soundness_error {a : ℕ} (ha : 0 < a)
    (anchors : Fin a → Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ u k, (anchors u k).IsUpperTriangular)
    (selPad : Fin (8 * VoleMoleCircuits.oneHotSelectorBytes a) → GF128)
    (hOneHot : oneHotSelectorConstraints a ha selPad)
    (tagOut : FixedBytes uovM) (s : FixedBytes uovN)
    (hfail : ∀ idx : Fin a,
      selPad ⟨idx.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩ = 1 →
        uovVerifyBytes (anchors idx) tagOut s = false) :
    (PMF.uniformOfFintype (Fin uovM → GF128)).toOuterMeasure
        {l | voleIhatUovRlcResidual anchors l
          (fun u : Fin a =>
            selPad ⟨u.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩) tagOut s = 0} =
      1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  obtain ⟨idx, hselEq⟩ := (oneHotSelectorConstraints_iff a ha selPad).mp hOneHot
  have hSelAt : ∀ u : Fin a,
      selPad ⟨u.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩ =
        if u = idx then 1 else 0 := fun u => by
    rw [hselEq ⟨u.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩]
    by_cases h : u = idx
    · subst h; simp only [↓reduceIte]
    · have hv : u.val ≠ idx.val := fun hv => h (Fin.ext hv)
      simp only [h, hv, ↓reduceIte]
  have hidxFail : uovVerifyBytes (anchors idx) tagOut s = false :=
    hfail idx (by simp only [hSelAt idx, ↓reduceIte])
  have hne : bytesToF256Vec (uovEvalBytes (anchors idx) s) ≠ bytesToF256Vec tagOut := fun h => by
    have heq := bytesToF256Vec_injective h
    simp only [uovVerifyBytes, heq, decide_true, Bool.true_eq_false] at hidxFail
  have hemb : (fun i => embedByte (s i)) = fun i => embedF256 (bytesToF256Vec s i) :=
    funext fun i => (embedF256_f256EquivByte_symm (s i)).symm
  have hset : {l : Fin uovM → GF128 | voleIhatUovRlcResidual anchors l
        (fun u : Fin a =>
          selPad ⟨u.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩) tagOut s = 0} =
      {l : Fin uovM → GF128 |
        combine l (bytesToF256Vec (uovEvalBytes (anchors idx) s)) =
          combine l (bytesToF256Vec tagOut)} := by
    ext l
    simp only [Set.mem_ofPred_eq, voleIhatUovRlcResidual, hemb,
      qsEvalSelectedPublicMap_eq_combine anchors hUT l
        (fun u : Fin a =>
          selPad ⟨u.val, by unfold VoleMoleCircuits.oneHotSelectorBytes; omega⟩) idx hSelAt,
      combineBytes_eq_combine, uovEvalBytes, bytesToF256Vec_f256VecToBytes, CharTwo.add_eq_zero]
  rw [hset]
  exact toOuterMeasure_uniform_combine_eq hne

/-! ### Correctness, cap-boundary witness, nullifier determinism, and concrete OMUF -/

/-- Issuance-phase correctness of proof-free salted `voleIhatScheme`. -/
theorem voleIhatScheme_issueCorrect {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel) :
    (voleIhatScheme π sig redeemSys hRedRel).IssueCorrect :=
  commitProveIHAT_issueCorrect (voleIhatConfig π sig redeemSys hRedRel) hSig
    (proofFreeIssueSystem_complete _ _)

/-- Bounded-wire redemption correctness for `maxShows ≤ 65535` and `anchors.length ≤ 2^32 - 1`. -/
theorem voleIhatScheme_redeemCorrect_withinCaps
    {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRed : redeemSys.Complete) (hRedRel)
    {kp : IHAT.KeyPair PK SK} {ctxIss : FixedBytes 32}
    {tok : IhatToken (FixedBytes 24) Unit (FixedBytes 16) Sig}
    {params : IHAT.RedeemParams (ihatTypes (voleIhatCarriers PK SK Sig RedeemProof))}
    {showIndex : ℕ}
    (hiss : (voleIhatScheme π sig redeemSys hRedRel).HonestIssue kp ctxIss tok)
    (hval : params.Valid kp.pk ctxIss showIndex)
    (hShows : params.maxShows ≤ ihatMaxShows)
    (hAnchors : params.anchors.length ≤ ihatMaxAnchors) :
    ∀ rreq? ∈ (ProbComp.eval
        ((voleIhatScheme π sig redeemSys hRedRel).redeemReq tok params showIndex)).support,
      ∃ rreq, rreq? = some rreq ∧
        (voleIhatScheme π sig redeemSys hRedRel).verifyRedeem params rreq =
          some (kp800IhatDerive π tok.nfKey params.ctxRed showIndex) :=
  commitProveIHAT_redeemCorrect_withinCaps
    (voleIhatConfig π sig redeemSys hRedRel) hRed hiss hval (by
      simp only [IhatConfig.withinCaps, voleIhatConfig, withinCap, hShows, hAnchors, decide_true,
        Bool.and_self])

/-- Wire-cap boundary witness: because `maxShows` is encoded as `u16` (`≤ 65535`), `voleIhatScheme`
rejects `params.maxShows = 65536` and therefore does not satisfy unbounded
`IHAT.Scheme.RedeemCorrect`. -/
theorem voleIhatScheme_not_unbounded_redeemCorrect
    {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel) :
    ¬ (voleIhatScheme π sig redeemSys hRedRel).RedeemCorrect := by
  intro hRC
  let S := voleIhatScheme π sig redeemSys hRedRel
  have hIssCorr := voleIhatScheme_issueCorrect π sig hSig redeemSys hRedRel
  obtain ⟨kp, hkp⟩ := PMF.support_nonempty (ProbComp.eval S.keyGen)
  obtain ⟨⟨pend, req⟩, hreq⟩ := PMF.support_nonempty (ProbComp.eval (S.issueReq 0))
  obtain ⟨resp?, hresp?⟩ := PMF.support_nonempty (ProbComp.eval (S.issueResp kp.sk req 0))
  obtain ⟨resp, rfl⟩ := hIssCorr.issueResp_isSome hkp hreq hresp?
  obtain ⟨tok, hfin⟩ := hIssCorr.finalizeIssue_isSome hkp hreq hresp?
  have hiss : S.HonestIssue kp 0 tok := ⟨hkp, hreq, hresp?, hfin⟩
  let params : IHAT.RedeemParams (ihatTypes (voleIhatCarriers PK SK Sig RedeemProof)) :=
    ⟨[kp.pk], 0, 0, 0, ihatMaxShows + 1⟩
  have hval : params.Valid kp.pk 0 0 :=
    { validAnchors := by
        simp only [params, IHAT.validAnchorSet, List.isEmpty_cons, Bool.not_false,
          List.nodup_singleton, decide_true, Bool.and_self]
      issuer_mem := List.mem_singleton_self kp.pk
      ctxIss_eq := rfl
      showIndex_lt := Nat.zero_lt_succ ihatMaxShows }
  have hnone : none ∈ (ProbComp.eval (S.redeemReq tok params 0)).support := by
    change none ∈ (ProbComp.eval ((commitProveIHAT _).redeemReq tok params 0)).support
    simp only [commitProveIHAT, IhatConfig.withinCaps, voleIhatConfig, withinCap, params,
      show ¬ (ihatMaxShows + 1 ≤ ihatMaxShows) by decide, decide_false, Bool.false_and,
      Bool.and_false, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff]
  obtain ⟨_, hcontra⟩ := hRC.redeemReq_isSome hiss hval hnone
  exact nomatch hcontra

/-- Unconditional nullifier determinism for `VOLE-IHAT`. -/
theorem voleIhatScheme_nullifierDeterministic
    {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel) :
    (voleIhatScheme π sig redeemSys hRedRel).NullifierDeterministic :=
  commitProveIHAT_nullifierDeterministic (voleIhatConfig π sig redeemSys hRedRel)

/-- **Concrete `N`-Anchor multishow `IHAT-OMUF` reduction for `vole-mole-rs` `VOLE-IHAT`:**
because issuance is proof-free (`proofFreeIssue = true`), the issuance-extraction failure term
vanishes identically (`= 0`), and by `eval_bindingExperiment_ihatOmufNfKeyBinder_eq` the
commitment-binding term reduces identically to `(kp800IhatNfKeyBlindCom π).toCommitmentScheme`'s
binding experiment (i.e., a genuine `Com(r₁) = Com(r₂)` collision with `r₁ ≠ r₂ : FixedBytes 24`).
-/
theorem voleIhatScheme_omuf_le
    {PK SK Sig RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel) (N : ℕ)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig RedeemProof)) N) :
    let cfg := voleIhatConfig π sig redeemSys hRedRel
    Experiment.succProbability
        (IHAT.omufExperiment (voleIhatScheme π sig redeemSys hRedRel) N A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (sig.eufCmaExperiment (ihatOmufSingleKeyForger cfg N redExtract A)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment cfg (ihatOmufTagCollider cfg N redExtract A)) +
      Experiment.succProbability
        ((kp800IhatNfKeyBlindCom π).toCommitmentScheme.bindingExperiment
          (ihatOmufNfKeyBinder cfg N (fun _ _ => none) redExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment redeemSys redExtract (ihatOmufRedeemExtractAdv cfg N A)) := by
  intro cfg
  have h := commitProveIHAT_omufExperiment_succProbability_le cfg N (fun _ _ => none) redExtract A
  have hbind : Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfg N (fun _ _ => none) redExtract A)) =
      Experiment.succProbability
        ((kp800IhatNfKeyBlindCom π).toCommitmentScheme.bindingExperiment
          (ihatOmufNfKeyBinder cfg N (fun _ _ => none) redExtract A)) := by
    simp only [Experiment.succProbability, Game.succProbability]
    rw [eval_bindingExperiment_ihatOmufNfKeyBinder_eq cfg N rfl (kp800IhatNfKeyBlindCom π)
      (fun _ _ => rfl)]
  rw [hbind] at h
  simpa only [cfg, voleIhatConfig, voleIhatScheme, ↓reduceIte, add_zero] using h

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let redeemSys (mode : Kp800Mode) : PresentationSystem (VoleIhatRedeemStmt Bool)
        (VoleIhatRedeemWit (Bool × FixedBytes 45)) (VoleIhatRedeemWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleIhatRedeemCircuit mode rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkIhatRedeemRel (C := voleIhatCarriers Bool Bool (Bool × FixedBytes 45)
            (VoleIhatRedeemWit (Bool × FixedBytes 45)))
          (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
          (voleIhatBlindCom π) (kp800IhatTag π) sig stmt pf,
        fun _ => pure ⟨0, 0, (), 0, 0, (false, 0)⟩⟩
    let hRel (mode : Kp800Mode) := fun stmt wit => voleIhatRedeemCircuit_iff
      (RedeemProof := VoleIhatRedeemWit (Bool × FixedBytes 45)) mode rc sig stmt wit
    (voleIhatScheme π sig (redeemSys .small) (hRel .small)).IssueCorrect ∧
      (voleIhatScheme π sig (redeemSys .fast) (hRel .fast)).IssueCorrect ∧
      (voleIhatScheme π sig (redeemSys .small) (hRel .small)).NullifierDeterministic ∧
      ¬ (voleIhatScheme π sig (redeemSys .small) (hRel .small)).RedeemCorrect := by
  intro rc π sig redeemSys hRel
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  exact ⟨voleIhatScheme_issueCorrect π sig hSig (redeemSys .small) (hRel .small),
    voleIhatScheme_issueCorrect π sig hSig (redeemSys .fast) (hRel .fast),
    voleIhatScheme_nullifierDeterministic π sig (redeemSys .small) (hRel .small),
    voleIhatScheme_not_unbounded_redeemCorrect π sig hSig (redeemSys .small) (hRel .small)⟩

end Cslib.Crypto.AnonymousToken.VoleIhat
