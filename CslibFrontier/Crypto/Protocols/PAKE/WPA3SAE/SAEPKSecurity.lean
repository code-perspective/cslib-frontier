/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE-PK and SAE-PK+ Evil-Twin Unforgeability and Offline Modifier-Dictionary Separation

Formalizes the SAE-PK and `SAE-PK+` security analysis motivated by Chen-Pan-Sanina (EUROCRYPT 2026
/ IACR ePrint 2026/348, abstract verified) over the IEEE 802.11 SAE-PK framing (`hostap`
`src/common/sae_pk.c`, formalized in `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol`) and
the lazy-ROM / DDH framework of `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security`:

1. **Asymptotic evil-twin unforgeability for SAE-PK and `SAE-PK+` (`saepk_evilTwin_unforgeable`,
   `saepkPlus_evilTwin_unforgeable`, concrete lemmas `succProbability_saePkEvilTwinGame_le`,
   `succProbability_saePkPlusEvilTwinGame_le`):** Over a setup-parameterized fingerprint-hash
   family `SAEPKHashFamily` (with byte-aligned `keyGen` and post-keyGen honest modifier
   provisioning `provision n d kAp` satisfying proof-of-work validity `SAEPKProvisionValid`), an
   adaptive evil-twin adversary knowing `(d, pkAp, modifier, kck, kek)` and adaptively selecting
   `(apMsg, scAP, payload)` after signing-oracle queries succeeds with negligible probability under
   `WordSignatureScheme.EUFCMA` and `CollisionResistantForOn` on the full `8 * sec d + fpBits d`
   prefix `saePkFullFpBitHash` restricted to byte-aligned inputs `saePkValidFpInput`.
2. **Standalone lazy-ROM proof-of-work target bound (`saepk_rom_fp_target_le`):** In the lazy ROM
   with an empty initial cache, finding any first preimage whose digest satisfies
   `saePkCheckFingerprint` (`8 * sec` leading zero bits followed by a target `fpBits`-bit
   fingerprint) in `qMax` RO queries has probability at most `(qMax + 1) / 2 ^ (8 * sec + fpBits)`.
3. **Standard SAE-PK offline modifier-dictionary vulnerability (`saepk_offline_modifier_test_true`,
   `saepk_offline_modifier_recovery_ge`, `saepk_offline_modifier_recovery_negligible_fail`,
   `saepk_offline_modifier_recovery_expectedFp_ge`):** Because standard SAE-PK sends `K_AP` and
   `KeyAuth` in plaintext in `SAEPKConfirmPayload`, a passive observer with zero online queries
   holding a finite dictionary of candidate *modifiers* `modOf : Dict → List Byte` (injective on
   `Dict`) tests candidates offline via `saePkOfflineModifierTest` and recovers the exact secret
   modifier `d` (and hence the SAE-PK fingerprint `saePkExpectedFp`) with probability at least
   `1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (forger d) n]` (so failure probability is negligible under
   `EUFCMA`). Note that this attack requires candidate modifiers rather than raw SAE-PK passwords
   alone.
4. **Hardened `SAE-PK+` offline dictionary resistance in the RO-pad model
   (`saepkPlus_passive_transcript_adv_le`, `saepkPlus_passive_offline_dict_pwInd_le`,
   `saepkPlus_offline_dict_recovery_le`):** In the fixed-length deterministic RO-pad model
   `ct := mkBundle msgA msgB + H_wrap(KEK, inB)`, encrypting the bundle jointly under `KEK` via a
   domain-separated `H_wrap` pad restores offline dictionary-attack resistance with bound
   `1 / |Dict| + |Dict|⁻¹ * ∑ d, ddhAdv(d) + 4 * (q / 2 ^ sampleWidth) + qMax / q +
   qMax / 2 ^ bKck + qMax / 2 ^ bKek` (with fixed-parameter strict-PPT certificate
   `isPPTOn_saePkPlusDdhDistinguisher` using fair-coin `ProbComp.sampleModNat`).

## Model scope

* In the evil-twin games (`saePkEvilTwinGame`, `saePkPlusEvilTwinGame`), `staMsg`, `kck`, and
  `kek` are caller-supplied session inputs known to the evil twin, while `modifier` is provisioned
  after `keyGen` via `provision n d kAp` (satisfying `SAEPKProvisionValid`) and the rogue AP
  adaptively chooses `(apMsg, scAP, payload)`. `saepk_rom_fp_target_le` is a standalone empty-cache
  first-preimage lazy-ROM bound not composed into the standard-model evil-twin theorems.
* Standard SAE-PK offline recovery (`saepk_offline_modifier_recovery_ge`) models an offline
  dictionary of candidate modifiers `modOf : Dict → List Byte`, not a password-only dictionary
  without modifiers.
* The passive `SAE-PK+` ROM theorems (`saepkPlus_passive_transcript_adv_le`,
  `saepkPlus_passive_offline_dict_pwInd_le`, `saepkPlus_offline_dict_recovery_le`) analyze a
  fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`) rather than
  `Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures.
* They also inherit the same scope as `Security.lean`: injective group encoding
  `encG : G ↪ List Bool` in `H_kdf`, unconstrained `ZMod q` commits (`commitFull`), fixed-parameter
  `IsPPTOn` reductions using `ProbComp.sampleModNat sampleWidth q`, and modeled `H_wrap` encryption
  motivated by the ePrint 2026/348 abstract (family-uniform lifting to `PrimeOrderGroupFamily.DDH`
  remains tracked in `#18402`).

## References

* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015).
* J. Malinen, `hostap` reference implementation `src/common/sae_pk.c`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Crypto.Protocols.PAKE.CPace
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: SAE-PK and SAE-PK+ Evil-Twin Unforgeability and Proof-of-Work ROM Bound -/

/-- Adaptive output of a standard SAE-PK evil-twin adversary: chosen rogue AP commit `apMsg`,
send-confirm counter `scAP`, and forged confirm payload. -/
structure SAEPKEvilTwinOutput (q bConfirm : ℕ) (G : Type) where
  /-- Rogue AP commit message chosen adaptively after seeing `(d, pkAp, modifier)`. -/
  apMsg : CommitMsg q G
  /-- Rogue AP send-confirm counter chosen adaptively. -/
  scAP : ℕ
  /-- Forged standard `SAEPKConfirmPayload`. -/
  payload : SAEPKConfirmPayload bConfirm
  deriving DecidableEq

/-- Adaptive output of a hardened `SAE-PK+` evil-twin adversary: chosen rogue AP commit `apMsg`,
send-confirm counter `scAP`, and forged confirm payload. -/
structure SAEPKPlusEvilTwinOutput (q bConfirm : ℕ) (G : Type) where
  /-- Rogue AP commit message chosen adaptively after seeing `(d, pkAp, modifier)`. -/
  apMsg : CommitMsg q G
  /-- Rogue AP send-confirm counter chosen adaptively. -/
  scAP : ℕ
  /-- Forged hardened `SAEPKPlusConfirmPayload`. -/
  payload : SAEPKPlusConfirmPayload bConfirm
  deriving DecidableEq

/-- Setup-parameterized SAE-PK / `SAE-PK+` family: a public parameter `d ← setup n` indexes
`(sec d, fpBits d, fpHash d)`, allowing the proof-of-work level, fingerprint width, and keyed
hash function to vary with `n`, together with a byte-aligned `WordSignatureScheme` and key-wrap
layer. -/
structure SAEPKHashFamily (Param : Type) (bKek : ℕ) where
  /-- Public parameter setup sampler `d ← setup n`. -/
  setup : ℕ → ProbComp Param
  /-- Proof-of-work security parameter `Sec` (`8 * sec d` leading zero bits) at parameter `d`. -/
  sec : Param → ℕ
  /-- Fingerprint bit length `fpBits d` at parameter `d`. -/
  fpBits : Param → ℕ
  /-- Keyed fingerprint hash `Hash_d(SSID || M || K_AP) → bits`. -/
  fpHash : Param → List Byte → List Bool
  /-- Canonical digital signature scheme (`WordSignatureScheme`). -/
  sigScheme : WordSignatureScheme
  /-- Modifier wrapper (`AES-SIV` under `KEK`) for standard SAE-PK. -/
  modWrap : SAEPKWrap bKek (List Byte)
  /-- Full-bundle wrapper (`AES-SIV` under `KEK`) for hardened `SAE-PK+`. -/
  bundleWrap : SAEPKWrap bKek SAEPKBundle
  /-- Every public verification key in `sigScheme.keyGen n` support is byte-aligned. -/
  keyGen_byteAligned : ∀ n, ∀ keys ∈ (ProbComp.eval (sigScheme.keyGen n)).support,
    (bitsToBytesBE? keys.1).isSome = true

/-- Concrete `SAEPKConfig` instantiated from `fam` at public parameter `d`. -/
def SAEPKHashFamily.configAt {Param : Type} {bKek : ℕ} (fam : SAEPKHashFamily Param bKek)
    (d : Param) : SAEPKConfig bKek where
  sec := fam.sec d
  fpBits := fam.fpBits d
  fpHash := fam.fpHash d
  sigScheme := fam.sigScheme
  modWrap := fam.modWrap
  bundleWrap := fam.bundleWrap

section SAEPKEvilTwinEncodings

variable {q bConfirm : ℕ} {G : Type}

/-- Framed tuple encoding of `SAEPKConfirmPayload bConfirm`: `confirmAP`, `kAp`, `keyAuth`, and
`encModifier` (with raw big-endian byte lists `encByteList`). -/
enc_structure encSAEPKConfirmPayload : SAEPKConfirmPayload bConfirm where
  confirmAP : (encBitString bConfirm), kAp : encByteList, keyAuth : encBits,
  encModifier : encByteList

/-- Framed tuple encoding of `SAEPKPlusConfirmPayload bConfirm`: `confirmAP` and `encBundle`. -/
enc_structure encSAEPKPlusConfirmPayload : SAEPKPlusConfirmPayload bConfirm where
  confirmAP : (encBitString bConfirm), encBundle : encByteList

/-- Framed tuple encoding of `SAEPKEvilTwinOutput q bConfirm G`: `apMsg`, binary `scAP`, and
`payload`. -/
enc_structure encSAEPKEvilTwinOutput (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKEvilTwinOutput q bConfirm G where
  apMsg : (encCommitMsg encZ encG), scAP : encNat,
  payload : (encSAEPKConfirmPayload (bConfirm := bConfirm))

/-- Framed tuple encoding of `SAEPKPlusEvilTwinOutput q bConfirm G`: `apMsg`, binary `scAP`, and
`payload`. -/
enc_structure encSAEPKPlusEvilTwinOutput (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKPlusEvilTwinOutput q bConfirm G where
  apMsg : (encCommitMsg encZ encG), scAP : encNat,
  payload : (encSAEPKPlusConfirmPayload (bConfirm := bConfirm))

/-- Framed input encoding `(n, d, kAp)` for post-keyGen modifier provisioning: unary `n`, framed
public parameter `d`, and big-endian AP key bytes `kAp` (`encByteList`). -/
abbrev encSAEPKProvisionInput {Param : Type} (encParam : Param ↪ List Bool) :
    (ℕ × Param × List Byte) ↪ List Bool :=
  encProd encUnary (encProd encParam encByteList)

/-- Framed input encoding `(n, d, pkAp, modifier)` for an adaptive evil-twin adversary: unary `n`,
framed public parameter `d`, framed AP public key `pkAp`, and big-endian `modifier` bytes. -/
abbrev encSAEPKEvilTwinInput {Param : Type} (encParam : Param ↪ List Bool) :
    (ℕ × Param × List Bool × List Byte) ↪ List Bool :=
  encProd encUnary (encProd encParam (encProd encBits encByteList))

end SAEPKEvilTwinEncodings

section SAEPKEvilTwin

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem bitsToBytesBE?_eq_decByteList (w : List Bool) :
    bitsToBytesBE? w = decByteList w := by
  by_cases h : w.length % 8 = 0
  · have hdec : decByteList w = some (Decoder.byteList.decode w) := by simp [decByteList, h]
    have hw : w = bytesToBitsBE (Decoder.byteList.decode w) :=
      (decByteList_eq_some_iff w (Decoder.byteList.decode w)).mp hdec
    rw [hdec]
    conv_lhs => rw [hw]
    exact bitsToBytesBE?_bytesToBitsBE _
  · rw [bitsToBytesBE?_eq_none_of_not_dvd h, (decByteList_eq_none_iff w).mpr h]

private theorem computableInPolyTime_bitsToBytesBE? :
    ComputableInPolyTime bitsToBytesBE? encBits (encSilentOption encByteList) := by
  rw [show bitsToBytesBE? = decByteList from funext bitsToBytesBE?_eq_decByteList]
  exact ComputableInPolyTime.decByteList

/-- Bit-level full SAE-PK fingerprint digest on byte-aligned inputs: returns `[]` on
non-byte-aligned bit strings, and `(fpHash bs).take (8 * sec + fpBits)` on `bytesToBitsBE bs`,
retaining the full `8 * sec` proof-of-work zero prefix together with the `fpBits` fingerprint. -/
def saePkFullFpBitHash (fpHash : List Byte → List Bool) (sec fpBits : ℕ) (x : List Bool) :
    List Bool :=
  match bitsToBytesBE? x with
  | some bs => (fpHash bs).take (8 * sec + fpBits)
  | none => []

@[simp] theorem saePkFullFpBitHash_bytesToBitsBE (fpHash : List Byte → List Bool)
    (sec fpBits : ℕ) (bs : List Byte) :
    saePkFullFpBitHash fpHash sec fpBits (bytesToBitsBE bs) =
      (fpHash bs).take (8 * sec + fpBits) := by
  simp [saePkFullFpBitHash]

/-- Byte-alignment validity predicate for `CollisionResistantForOn` over `saePkFullFpBitHash`:
admits only byte-aligned bit strings (`(bitsToBytesBE? x).isSome`). -/
def saePkValidFpInput {Param : Type} (_ : ℕ) (_ : Param) (x : List Bool) : Bool :=
  (bitsToBytesBE? x).isSome

@[simp] theorem saePkValidFpInput_bytesToBitsBE {Param : Type} (n : ℕ) (d : Param)
    (bs : List Byte) :
    saePkValidFpInput n d (bytesToBitsBE bs) = true := by
  simp [saePkValidFpInput]

/-- Expected `fpBits`-bit SAE-PK password fingerprint derived from `(ssid, modifier, kAp)`:
`((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits`. -/
def saePkExpectedFp (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) : List Bool :=
  ((fpHash (lvCat [ssid, modifier, kAp])).drop (8 * sec)).take fpBits

/-- Honest post-keyGen modifier provisioning invariant: for every supported `(d, keys, modifier)`,
the provisioned modifier passes `saePkCheckFingerprint` (both length `≥ 8 * sec d + fpBits d` and
`8 * sec d` leading zero bits). -/
def SAEPKProvisionValid {Param : Type} (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte)) : Prop :=
  ∀ n, ∀ d ∈ (ProbComp.eval (fam.setup n)).support,
    ∀ keys ∈ (ProbComp.eval (fam.sigScheme.keyGen n)).support,
    ∀ kAp, bitsToBytesBE? keys.1 = some kAp →
    ∀ modifier ∈ (ProbComp.eval (provision n d kAp)).support,
      saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp
        (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true

/-- Adaptive standard SAE-PK evil-twin adversary: receives `(n, d, pkAp, modifier)` with adaptive
access to the honest AP's signing oracle and outputs `(apMsg, scAP, payload)`. -/
abbrev SAEPKEvilTwinForger (Param : Type) (q bConfirm : ℕ) (G : Type) :=
  ℕ → Param → List Bool → List Byte → FunctionOracleComp Unit (SAEPKEvilTwinOutput q bConfirm G)

/-- Adaptive `SAE-PK+` evil-twin adversary: receives `(n, d, pkAp, modifier)` with adaptive access
to the honest AP's signing oracle and outputs `(apMsg, scAP, payload)`. -/
abbrev SAEPKPlusEvilTwinForger (Param : Type) (q bConfirm : ℕ) (G : Type) :=
  ℕ → Param → List Bool → List Byte →
    FunctionOracleComp Unit (SAEPKPlusEvilTwinOutput q bConfirm G)

/-- Deterministic signature-forgery extractor from a standard `SAEPKEvilTwinOutput`. -/
def saePkExtractSig (p : DragonflyParams q G) (modWrap : SAEPKWrap bKek (List Byte))
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (forged : SAEPKEvilTwinOutput q bConfirm G) : List Bool × List Bool :=
  match modWrap.unwrap kek forged.payload.encModifier with
  | some m' =>
    (saePkSigData p forged.apMsg staMsg m' forged.payload.kAp ctxSTA.peerMac ctxSTA.ownMac,
      forged.payload.keyAuth)
  | none => ([], [])

/-- Deterministic signature-forgery extractor from a hardened `SAEPKPlusEvilTwinOutput`. -/
def saePkPlusExtractSig (p : DragonflyParams q G) (bundleWrap : SAEPKWrap bKek SAEPKBundle)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (forged : SAEPKPlusEvilTwinOutput q bConfirm G) : List Bool × List Bool :=
  match bundleWrap.unwrap kek forged.payload.encBundle with
  | some b =>
    (saePkSigData p forged.apMsg staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac, b.keyAuth)
  | none => ([], [])

/-- Standard SAE-PK evil-twin impersonation game (Chen-Pan-Sanina, EUROCRYPT 2026 / ePrint
2026/348): samples public parameter `d ← fam.setup n` and AP keys `(pkAp, skAp) ← keyGen n`,
provisions a `kAp`-dependent modifier `modifier ← provision n d kAp`, gives `(n, d, pkAp,
modifier)` and adaptive signing-oracle access to `E`, and accepts iff `E`'s adaptive output
`(apMsg, scAP, payload)` passes `saePkStaVerify` on an unqueried signature transcript. -/
def saePkEvilTwinGame {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) (n : ℕ) : Experiment := do
  let d ← fam.setup n
  let keys ← fam.sigScheme.keyGen n
  match bitsToBytesBE? keys.1 with
  | none => return false
  | some kAp =>
    let modifier ← provision n d kAp
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run []
    let forged := out.1
    let log := out.2
    match fam.modWrap.unwrap kek forged.payload.encModifier with
    | none => return false
    | some m' =>
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let sigMsg := saePkSigData p forged.apMsg staMsg m' forged.payload.kAp
        ctxSTA.peerMac ctxSTA.ownMac
      return !log.contains sigMsg &&
        saePkStaVerify p ks (fam.configAt d) variant ctxSTA kck kek forged.scAP staMsg
          forged.apMsg expectedFp forged.payload

/-- Hardened `SAE-PK+` evil-twin impersonation game with post-keyGen modifier provisioning and
adaptive rogue-AP output `(apMsg, scAP, payload)`. -/
def saePkPlusEvilTwinGame {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) (n : ℕ) : Experiment := do
  let d ← fam.setup n
  let keys ← fam.sigScheme.keyGen n
  match bitsToBytesBE? keys.1 with
  | none => return false
  | some kAp =>
    let modifier ← provision n d kAp
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run []
    let forged := out.1
    let log := out.2
    match fam.bundleWrap.unwrap kek forged.payload.encBundle with
    | none => return false
    | some b =>
      let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
        ctxSTA.ssid modifier kAp
      let sigMsg := saePkSigData p forged.apMsg staMsg b.modifier b.kAp
        ctxSTA.peerMac ctxSTA.ownMac
      return !log.contains sigMsg &&
        saePkPlusStaVerify p ks (fam.configAt d) variant ctxSTA kck kek forged.scAP staMsg
          forged.apMsg expectedFp forged.payload

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToSigForger {Param : Type} (p : DragonflyParams q G)
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (staMsg : CommitMsg q G) (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) : Forger :=
  fun n pkAp => do
    let d ← ProbOracleComp.sample (fam.setup n)
    match bitsToBytesBE? pkAp with
    | none => return ([], [])
    | some kAp =>
      let modifier ← ProbOracleComp.sample (provision n d kAp)
      let forged ← E n d pkAp modifier
      return saePkExtractSig p fam.modWrap ctxSTA kek staMsg forged

/-- Explicit `WordSignatureScheme.Forger` reduction extracted from an `SAE-PK+` evil-twin
attacker. -/
def saePkPlusEvilTwinToSigForger {Param : Type} (p : DragonflyParams q G)
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (staMsg : CommitMsg q G) (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) : Forger :=
  fun n pkAp => do
    let d ← ProbOracleComp.sample (fam.setup n)
    match bitsToBytesBE? pkAp with
    | none => return ([], [])
    | some kAp =>
      let modifier ← ProbOracleComp.sample (provision n d kAp)
      let forged ← E n d pkAp modifier
      return saePkPlusExtractSig p fam.bundleWrap ctxSTA kek staMsg forged

private theorem isOraclePPT_saePk_sigForger_aux {Param Output : Type}
    {encParam : Param ↪ List Bool} {encOut : Output ↪ List Bool}
    (setup : ℕ → ProbComp Param) (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (extract : Output → List Bool × List Bool)
    (E : ℕ → Param → List Bool → List Byte → FunctionOracleComp Unit Output)
    (hsetup : IsPPTOn encUnary encParam setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) encOut
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime extract encOut (encProd encBits encBits)) :
    IsOraclePPT (encProd encBits encBits) (fun n pkAp => do
      let d ← ProbOracleComp.sample (setup n)
      match bitsToBytesBE? pkAp with
      | none => return ([], [])
      | some kAp =>
        let modifier ← ProbOracleComp.sample (provision n d kAp)
        let forged ← E n d pkAp modifier
        return extract forged) := by
  have hsetup' : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encParam
      (fun x => ProbOracleComp.sample (setup x.1)) :=
    (hsetup.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  have hprov' : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) encParam) encByteList) encByteList
      (fun x => ProbOracleComp.sample (provision x.1.1.1 x.1.2 x.2)) :=
    (hprov.preprocess (show ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × Param) × List Byte => (x.1.1.1, x.1.2, x.2))
      (encProd (encProd (encProd encUnary encBits) encParam) encByteList)
      (encSAEPKProvisionInput encParam) by fun_prop)).isOraclePPTOn
  have hE' : IsOraclePPTOn
      (encProd (encProd (encProd (encProd encUnary encBits) encParam) encByteList) encByteList)
      (encProd encBits encBits)
      (fun x => (extract <$> E x.1.1.1.1 x.1.1.2 x.1.1.1.2 x.2)) :=
    (hE.preprocess (show ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × Param) × List Byte) × List Byte =>
        (x.1.1.1.1, x.1.1.2, x.1.1.1.2, x.2))
      (encProd (encProd (encProd (encProd encUnary encBits) encParam) encByteList) encByteList)
      (encSAEPKEvilTwinInput encParam) by fun_prop)).map hextract
  have hsome : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encParam) encByteList)
      (encProd encBits encBits)
      (fun x => ProbOracleComp.sample (provision x.1.1.1 x.1.2 x.2) >>= fun m =>
        E x.1.1.1 x.1.2 x.1.1.2 m >>= fun forged => pure (extract forged)) :=
    (hprov'.bind_with (second := fun x m => extract <$> E x.1.1.1 x.1.2 x.1.1.2 m) hE').of_eq
      fun _ => by simp only [map_eq_bind_pure_comp, Function.comp_def]
  have hopt : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × Param => bitsToBytesBE? x.1.2)
      (encProd (encProd encUnary encBits) encParam) (encSilentOption encByteList) :=
    computableInPolyTime_bitsToBytesBE?.comp (by fun_prop)
  have hbranch := IsOraclePPTOn.optionElim
    (onSome := fun p kAp => ProbOracleComp.sample (provision p.1.1 p.2 kAp) >>= fun m =>
      E p.1.1 p.2 p.1.2 m >>= fun forged => pure (extract forged))
    hopt (ComputableInPolyTime.const ([], [])).isOraclePPTOn hsome
  exact (hsetup'.bind_with
    (second := fun x d => (bitsToBytesBE? x.2).elim (pure ([], [])) fun kAp =>
      ProbOracleComp.sample (provision x.1 d kAp) >>= fun m =>
        E x.1 d x.2 m >>= fun forged => pure (extract forged))
    hbranch).of_eq (fun x => by
    congr 1; funext d
    cases bitsToBytesBE? x.2 <;> rfl) |>.isOraclePPT

/-- Uniform strict `IsOraclePPT` certificate for `saePkEvilTwinToSigForger`. -/
theorem isOraclePPT_saePkEvilTwinToSigForger {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKEvilTwinForger Param q bConfirm G}
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam)
      (encSAEPKEvilTwinOutput (bConfirm := bConfirm) encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime (saePkExtractSig (bConfirm := bConfirm) p fam.modWrap ctxSTA
      kek staMsg) (encSAEPKEvilTwinOutput (bConfirm := bConfirm) encZ encG)
      (encProd encBits encBits)) :
    IsOraclePPT (encProd encBits encBits)
      (saePkEvilTwinToSigForger p fam ctxSTA kek staMsg provision E) :=
  isOraclePPT_saePk_sigForger_aux fam.setup provision
    (saePkExtractSig p fam.modWrap ctxSTA kek staMsg) E hsetup hprov hE hextract

/-- Uniform strict `IsOraclePPT` certificate for `saePkPlusEvilTwinToSigForger`. -/
theorem isOraclePPT_saePkPlusEvilTwinToSigForger {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKPlusEvilTwinForger Param q bConfirm G}
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam)
      (encSAEPKPlusEvilTwinOutput (bConfirm := bConfirm) encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime (saePkPlusExtractSig (bConfirm := bConfirm) p fam.bundleWrap
      ctxSTA kek staMsg) (encSAEPKPlusEvilTwinOutput (bConfirm := bConfirm) encZ encG)
      (encProd encBits encBits)) :
    IsOraclePPT (encProd encBits encBits)
      (saePkPlusEvilTwinToSigForger p fam ctxSTA kek staMsg provision E) :=
  isOraclePPT_saePk_sigForger_aux fam.setup provision
    (saePkPlusExtractSig p fam.bundleWrap ctxSTA kek staMsg) E hsetup hprov hE hextract

/-- Explicit keyed fingerprint collision finder extracted from an SAE-PK evil-twin attacker. -/
def saePkEvilTwinToFpCollision {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKEvilTwinForger Param q bConfirm G) : CollisionFinderFor Param :=
  fun n d => do
    let keys ← fam.sigScheme.keyGen n
    match bitsToBytesBE? keys.1 with
    | none => return ([], [])
    | some kAp =>
      let modifier ← provision n d kAp
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run []
      match fam.modWrap.unwrap kek out.1.payload.encModifier with
      | some m' =>
        return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
          bytesToBitsBE (lvCat [ctxSTA.ssid, m', out.1.payload.kAp]))
      | none => return ([], [])

/-- Explicit keyed fingerprint collision finder extracted from an `SAE-PK+` evil-twin attacker. -/
def saePkPlusEvilTwinToFpCollision {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) : CollisionFinderFor Param :=
  fun n d => do
    let keys ← fam.sigScheme.keyGen n
    match bitsToBytesBE? keys.1 with
    | none => return ([], [])
    | some kAp =>
      let modifier ← provision n d kAp
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run []
      match fam.bundleWrap.unwrap kek out.1.payload.encBundle with
      | some b =>
        return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
          bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
      | none => return ([], [])

/-- Pointwise dichotomy for SAE-PK / `SAE-PK+` evil-twin forgery: given honest proof-of-work
validity `hhonestFp` and an accepted forged payload on a fresh transcript, the output yields either
an EUF-CMA signature forgery under `pkAp` or a byte-aligned full-prefix (`8 * sec d + fpBits d`)
collision under `saePkFullFpBitHash`. -/
theorem saePk_evilTwin_cases {Param : Type} (fam : SAEPKHashFamily Param bKek)
    (ssid modifier : List Byte) (pkAp sigMsg sig : List Bool) (log : List (List Bool))
    (kAp m' forgedKAp : List Byte) (n : ℕ) (d : Param)
    (hdec : bitsToBytesBE? pkAp = some kAp) (hfresh : (!log.contains sigMsg) = true)
    (hhonestFp : saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ssid modifier kAp
      (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true)
    (hforgedFp : saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d)
      ssid m' forgedKAp
      (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d) ssid modifier kAp) = true)
    (hvf : fam.sigScheme.verify (bytesToBitsBE forgedKAp) sigMsg sig = true) :
    (!log.contains sigMsg && fam.sigScheme.verify pkAp sigMsg sig) = true ∨
      isCollisionFor
        (fun d' => saePkFullFpBitHash (fam.fpHash d') (fam.sec d') (fam.fpBits d'))
        saePkValidFpInput n d
        (bytesToBitsBE (lvCat [ssid, modifier, kAp]))
        (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) = true := by
  by_cases hpk : bytesToBitsBE forgedKAp = pkAp
  · left
    simp only [hfresh, Bool.true_and, ← hpk, hvf]
  · right
    have hneqK : kAp ≠ forgedKAp := fun heq =>
      hpk (by rw [← heq, bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec])
    have hneqMsg : bytesToBitsBE (lvCat [ssid, modifier, kAp]) ≠
        bytesToBitsBE (lvCat [ssid, m', forgedKAp]) := fun heq => by
      have hlist := lvCat_injective (bytesToBitsBE_injective heq)
      simp only [List.cons.injEq, and_true] at hlist
      exact hneqK hlist.2.2
    have h1 := ((saePkCheckFingerprint_eq_true_iff ..).mp hhonestFp).2
    have h2 := ((saePkCheckFingerprint_eq_true_iff ..).mp hforgedFp).2
    have hdig : saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          (bytesToBitsBE (lvCat [ssid, modifier, kAp])) =
        saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          (bytesToBitsBE (lvCat [ssid, m', forgedKAp])) := by
      simp only [saePkFullFpBitHash_bytesToBitsBE]
      exact h1.trans h2.symm
    exact isCollisionFor_eq_true_iff.mpr
      ⟨saePkValidFpInput_bytesToBitsBE .., saePkValidFpInput_bytesToBitsBE .., hneqMsg, hdig⟩

private theorem eval_interpret_map_sumHandler {α β State : Type}
    (h : Unit × List Bool → StateT State ProbComp (List Bool))
    (prog : FunctionOracleComp Unit α) (f : α → β) (s : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      (f <$> prog)).run s) =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      prog).run s)).map fun out => (f out.1, out.2) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, pmf_norm, PMF.map]

private theorem eval_interpret_sample_bind {α β State : Type}
    (h : Unit × List Bool → StateT State ProbComp (List Bool))
    (prog : ProbComp α) (cont : α → FunctionOracleComp Unit β) (s : State) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
      (ProbOracleComp.sample prog >>= cont)).run s) =
    (ProbComp.eval prog).bind fun a =>
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) h)
        (cont a)).run s) := by
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_sample, StateT.run_bind,
    OracleComp.run_interpret_lift, ProbComp.unifFin, OracleComp.interpret_query_eq_self,
    pmf_norm, PMF.map, Function.comp_def]

private theorem computableInPolyTime_saePkFpPost {Param : Type} {encParam : Param ↪ List Bool}
    (ssid : List Byte)
    (hframe : ComputableInPolyTime
      (fun p : List Byte × List Byte => bytesToBitsBE (lvCat [ssid, p.1, p.2]))
      (encProd encByteList encByteList) encBits) :
    let encY := encProd (encProd encUnary encParam) (encProd encBits encBits)
    let encCaller := encProd encY encByteList
    let encRunOut := encProd (encProd encBits encBits) (encList encBits)
    ComputableInPolyTime
      (fun x : (((ℕ × Param) × (List Bool × List Bool)) × List Byte) ×
          ((List Bool × List Bool) × List (List Bool)) =>
        if x.2.1.2 == [true] then
          (bytesToBitsBE (lvCat [ssid, x.1.2, Decoder.byteList.decode x.1.1.2.1]), x.2.1.1)
        else ([], []))
      (encProd encCaller encRunOut) (encProd encBits encBits) := by
  intro encY encCaller encRunOut
  have hfstC := ComputableInPolyTime.fst encCaller encRunOut
  have hsndR := ComputableInPolyTime.snd encCaller encRunOut
  have hpk := (ComputableInPolyTime.fst encBits encBits).comp
    ((ComputableInPolyTime.snd (encProd encUnary encParam) (encProd encBits encBits)).comp
      ((ComputableInPolyTime.fst encY encByteList).comp hfstC))
  have hfr := hframe.comp (((ComputableInPolyTime.snd encY encByteList).comp hfstC).prod
    (Decoder.byteList.computableInPolyTime.comp hpk))
  have hpair := (ComputableInPolyTime.fst (encProd encBits encBits) (encList encBits)).comp hsndR
  have hcond := ComputableInPolyTime.beq
    ((ComputableInPolyTime.snd encBits encBits).comp hpair) (ComputableInPolyTime.const [true])
  exact ComputableInPolyTime.ite' hcond
    (hfr.prod ((ComputableInPolyTime.fst encBits encBits).comp hpair))
    (ComputableInPolyTime.const ([], []))

private theorem isPPTOn_saePk_fpCollision_aux {Param Output : Type}
    {encParam : Param ↪ List Bool} {encOut : Output ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ssid : List Byte)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (unwrap : Output → Option SAEPKBundle)
    (E : ℕ → Param → List Bool → List Byte → FunctionOracleComp Unit Output)
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) encOut
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime
      (fun pl : Output => match unwrap pl with
        | some b => (bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      encOut (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun p : List Byte × List Byte => bytesToBitsBE (lvCat [ssid, p.1, p.2]))
      (encProd encByteList encByteList) encBits) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits) (fun p : ℕ × Param => do
      let keys ← fam.sigScheme.keyGen p.1
      match bitsToBytesBE? keys.1 with
      | none => return ([], [])
      | some kAp =>
        let modifier ← provision p.1 p.2 kAp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2)) (E p.1 p.2 keys.1 modifier)).run []
        match unwrap out.1 with
        | some b =>
          return (bytesToBitsBE (lvCat [ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]))
        | none => return ([], [])) := by
  let extractFp (pl : Output) : List Bool × List Bool := match unwrap pl with
    | some b => (bytesToBitsBE (lvCat [ssid, b.modifier, b.kAp]), [true]) | none => ([], [])
  have _ := fam.sigScheme.sign_ppt
  let encY := encProd (encProd encUnary encParam) (encProd encBits encBits)
  let postFn (c : ((ℕ × Param) × (List Bool × List Bool)) × List Byte)
      (out : (List Bool × List Bool) × List (List Bool)) : List Bool × List Bool :=
    if out.1.2 == [true] then
      (bytesToBitsBE (lvCat [ssid, c.2, Decoder.byteList.decode c.1.2.1]), out.1.1)
    else ([], [])
  have hrun := (hE.map hextract).run_interpret_preprocess_of_cons_le
    (operationEncoding := encFinEnum Unit)
    (input := encProd encY encByteList)
    (handler := fun c : ((ℕ × Param) × (List Bool × List Bool)) × List Byte =>
      fam.sigScheme.signingOracle c.1.2.2)
    (prepare := fun c => (c.1.1.1, c.1.1.2, c.1.2.1, c.2))
    (initial := fun _ => []) (entryBound := fun _ query => query.length)
    (by fun_prop) (by realize_ppt [WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn])
    (by realize_ppt) (by growth_poly) fun _ request _ _ hresult => by
      simp only [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte] at hresult
      supp_cases hresult with ⟨_, _, rfl⟩
      exact Or.inr ⟨request.2, rfl, le_rfl⟩
  have hf1 := ComputableInPolyTime.fst (encProd encUnary encParam) (encProd encBits encBits)
  have hpkY := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd (encProd encUnary encParam) (encProd encBits encBits))
  have hprov1 := hprov.preprocess (((ComputableInPolyTime.fst encUnary encParam).comp hf1).prod
    (((ComputableInPolyTime.snd encUnary encParam).comp hf1).prod
      (Decoder.byteList.computableInPolyTime.comp hpkY)))
  let body (y : (ℕ × Param) × (List Bool × List Bool)) (m : List Byte) :=
    postFn (y, m) <$> (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbComp.unifFin k)) (fam.sigScheme.signingOracle y.2.2))
      (extractFp <$> E y.1.1 y.1.2 y.2.1 m)).run []
  let branchFn (p : ℕ × Param) (keys : List Bool × List Bool) :=
    if (bitsToBytesBE? keys.1).isSome then
      (provision p.1 p.2 (Decoder.byteList.decode keys.1)).bind (body (p, keys))
    else pure ([], [])
  have hbranch : IsPPTOn encY (encProd encBits encBits) (fun y => branchFn y.1 y.2) :=
    IsPPTOn.cond (computableInPolyTime_bitsToBytesBE?.comp hpkY).optionIsSome
      (hprov1.bind_with (second := body)
        (hrun.map_with (f := postFn) (computableInPolyTime_saePkFpPost ssid hframe)))
      (ComputableInPolyTime.const ([], [])).isPPTOn
  exact ((fam.sigScheme.keyGen_ppt.preprocess
      (ComputableInPolyTime.fst encUnary encParam)).bind_with (second := branchFn) hbranch).congr
    fun p => by
      simp only [pmf_norm]
      refine congrArg _ (funext fun keys => ?_)
      dsimp only [branchFn, body, postFn]
      cases hdec : bitsToBytesBE? keys.1 with
      | none => simp
      | some kAp =>
        have hk : Decoder.byteList.decode keys.1 = kAp := by
          rw [← bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec]
          exact Decoder.byteList_decode_enc kAp
        simp only [Option.isSome_some, ↓reduceIte, hk, PFunctor.FreeM.bind_eq_bind, pmf_norm,
          eval_interpret_map_sumHandler, PMF.map, Function.comp_def]
        refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
        cases h2 : unwrap out.1 <;> simp [extractFp, h2, pmf_norm]

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Uniform strict `IsPPTOn` certificate for `saePkEvilTwinToFpCollision`. -/
theorem isPPTOn_saePkEvilTwinToFpCollision {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKEvilTwinForger Param q bConfirm G}
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) (encSAEPKEvilTwinOutput encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime
      (fun pl : SAEPKEvilTwinOutput q bConfirm G =>
        match fam.modWrap.unwrap kek pl.payload.encModifier with
        | some m' => (bytesToBitsBE (lvCat [ctxSTA.ssid, m', pl.payload.kAp]), [true])
        | none => ([], []))
      (encSAEPKEvilTwinOutput encZ encG) (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun p : List Byte × List Byte => bytesToBitsBE (lvCat [ctxSTA.ssid, p.1, p.2]))
      (encProd encByteList encByteList) encBits) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => saePkEvilTwinToFpCollision fam ctxSTA kek provision E p.1 p.2) := by
  let unwrap (pl : SAEPKEvilTwinOutput q bConfirm G) : Option SAEPKBundle :=
    (fam.modWrap.unwrap kek pl.payload.encModifier).map fun m' =>
      ⟨m', pl.payload.kAp, pl.payload.keyAuth⟩
  have hextract' : ComputableInPolyTime
      (fun pl : SAEPKEvilTwinOutput q bConfirm G => match unwrap pl with
        | some b => (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      (encSAEPKEvilTwinOutput encZ encG) (encProd encBits encBits) := by
    convert hextract using 1
    funext pl
    simp only [unwrap]
    cases fam.modWrap.unwrap kek pl.payload.encModifier <;> rfl
  refine (isPPTOn_saePk_fpCollision_aux fam ctxSTA.ssid provision unwrap E hprov hE hextract'
    hframe).congr fun p => ?_
  simp only [saePkEvilTwinToFpCollision, unwrap, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  cases bitsToBytesBE? keys.1 with
  | none => rfl
  | some kAp =>
    dsimp only
    simp only [pmf_norm]
    refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
    cases fam.modWrap.unwrap kek out.1.payload.encModifier <;> rfl

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Uniform strict `IsPPTOn` certificate for `saePkPlusEvilTwinToFpCollision`. -/
theorem isPPTOn_saePkPlusEvilTwinToFpCollision {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx) (kek : BitString bKek)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    {E : SAEPKPlusEvilTwinForger Param q bConfirm G}
    (hprov : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) (encSAEPKPlusEvilTwinOutput encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2))
    (hextract : ComputableInPolyTime
      (fun pl : SAEPKPlusEvilTwinOutput q bConfirm G =>
        match fam.bundleWrap.unwrap kek pl.payload.encBundle with
        | some b => (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      (encSAEPKPlusEvilTwinOutput encZ encG) (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun p : List Byte × List Byte => bytesToBitsBE (lvCat [ctxSTA.ssid, p.1, p.2]))
      (encProd encByteList encByteList) encBits) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => saePkPlusEvilTwinToFpCollision fam ctxSTA kek provision E p.1 p.2) :=
  isPPTOn_saePk_fpCollision_aux fam ctxSTA.ssid provision
    (fun pl : SAEPKPlusEvilTwinOutput q bConfirm G =>
      fam.bundleWrap.unwrap kek pl.payload.encBundle)
    E hprov hE hextract hframe

private theorem eval_saePk_evilTwin_sigForger {Param Output : Type}
    (fam : SAEPKHashFamily Param bKek)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (extractSig : Output → List Bool × List Bool)
    (E : ℕ → Param → List Bool → List Byte → FunctionOracleComp Unit Output) (n : ℕ) :
    let joint : PMF (Param × (List Bool × List Bool) ×
        Option (List Byte × List Byte × (Output × List (List Bool)))) :=
      (ProbComp.eval (fam.setup n)).bind fun d =>
      (ProbComp.eval (fam.sigScheme.keyGen n)).bind fun keys =>
        match bitsToBytesBE? keys.1 with
        | none => PMF.pure (d, keys, none)
        | some kAp =>
          (ProbComp.eval (provision n d kAp)).bind fun modifier =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run [])).map
              fun out => (d, keys, some (kAp, modifier, out))
    ProbComp.eval (fam.sigScheme.eufCmaGame (fun m pkAp => do
        let d ← ProbOracleComp.sample (fam.setup m)
        match bitsToBytesBE? pkAp with
        | none => return ([], [])
        | some kAp =>
          let modifier ← ProbOracleComp.sample (provision m d kAp)
          let forged ← E m d pkAp modifier
          return extractSig forged) n) =
      joint.bind fun ⟨_, keys, opt⟩ => PMF.pure (
        match opt with
        | none => fam.sigScheme.verify keys.1 [] []
        | some (_, _, out) =>
          let (msg, sig) := extractSig out.1
          !out.2.contains msg && fam.sigScheme.verify keys.1 msg sig) := by
  intro joint
  dsimp only [WordSignatureScheme.eufCmaGame, joint]
  simp only [pmf_norm, eval_interpret_sample_bind]
  rw [PMF.bind_comm (ProbComp.eval (fam.sigScheme.keyGen n)) (ProbComp.eval (fam.setup n))]
  refine congrArg _ (funext fun d => congrArg _ (funext fun keys => ?_))
  cases bitsToBytesBE? keys.1 with
  | none => simp [OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
  | some kAp =>
    simp only [eval_interpret_sample_bind, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun modifier => ?_)
    have hmap := eval_interpret_map_sumHandler (fam.sigScheme.signingOracle keys.2)
      (E n d keys.1 modifier) extractSig []
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hmap
    rw [hmap]
    simp [pmf_norm, PMF.map, Function.comp_def]

private theorem saePk_evilTwin_unforgeability_aux {Param Output : Type}
    (p : DragonflyParams q G) (fam : SAEPKHashFamily Param bKek) (ctxSTA : SAESessionCtx)
    (staMsg : CommitMsg q G) (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (getApMsg : Output → CommitMsg q G) (unwrap : Output → Option SAEPKBundle)
    (checkSta : Param → List Bool → Output → Bool)
    (hcheck : ∀ d forged b expectedFp, unwrap forged = some b →
      checkSta d expectedFp forged = true →
      saePkCheckFingerprint (fam.fpHash d) (fam.sec d) (fam.fpBits d) ctxSTA.ssid b.modifier b.kAp
          expectedFp = true ∧
        fam.sigScheme.verify (bytesToBitsBE b.kAp)
          (saePkSigData p (getApMsg forged) staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac)
          b.keyAuth = true)
    (E : ℕ → Param → List Bool → List Byte → FunctionOracleComp Unit Output) (n : ℕ) :
    let extractSig (forged : Output) : List Bool × List Bool :=
      match unwrap forged with
      | some b =>
        (saePkSigData p (getApMsg forged) staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac,
          b.keyAuth)
      | none => ([], [])
    let winGame : Experiment := do
      let d ← fam.setup n
      let keys ← fam.sigScheme.keyGen n
      match bitsToBytesBE? keys.1 with
      | none => return false
      | some kAp =>
        let modifier ← provision n d kAp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2)) (E n d keys.1 modifier)).run []
        match unwrap out.1 with
        | none => return false
        | some b =>
          let expectedFp := saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
            ctxSTA.ssid modifier kAp
          let sigMsg := saePkSigData p (getApMsg out.1) staMsg b.modifier b.kAp
            ctxSTA.peerMac ctxSTA.ownMac
          return !out.2.contains sigMsg && checkSta d expectedFp out.1
    let sigForger : Forger := fun m pkAp => do
      let d ← ProbOracleComp.sample (fam.setup m)
      match bitsToBytesBE? pkAp with
      | none => return ([], [])
      | some kAp =>
        let modifier ← ProbOracleComp.sample (provision m d kAp)
        let forged ← E m d pkAp modifier
        return extractSig forged
    let colFinder : CollisionFinderFor Param := fun m d => do
      let keys ← fam.sigScheme.keyGen m
      match bitsToBytesBE? keys.1 with
      | none => return ([], [])
      | some kAp =>
        let modifier ← provision m d kAp
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (fam.sigScheme.signingOracle keys.2)) (E m d keys.1 modifier)).run []
        match unwrap out.1 with
        | some b =>
          return (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]),
            bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))
        | none => return ([], [])
    Experiment.succProbability winGame ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame sigForger n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput colFinder n) := by
  intro extractSig winGame sigForger colFinder
  let joint := (ProbComp.eval (fam.setup n)).bind fun d =>
    (ProbComp.eval (fam.sigScheme.keyGen n)).bind fun keys => match bitsToBytesBE? keys.1 with
      | none => PMF.pure (d, keys, none)
      | some kAp => (ProbComp.eval (provision n d kAp)).bind fun modifier =>
        (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifFin k)) (fam.sigScheme.signingOracle keys.2))
          (E n d keys.1 modifier)).run [])).map fun out => (d, keys, some (kAp, modifier, out))
  have h1 : ProbComp.eval winGame = joint.bind fun ⟨d, _, opt⟩ => PMF.pure (
      opt.elim false fun (kAp, modifier, out) => (unwrap out.1).elim false fun b =>
        !out.2.contains (saePkSigData p (getApMsg out.1) staMsg b.modifier b.kAp ctxSTA.peerMac
          ctxSTA.ownMac) && checkSta d (saePkExpectedFp (fam.fpHash d) (fam.sec d) (fam.fpBits d)
          ctxSTA.ssid modifier kAp) out.1) := by
    simp only [winGame, joint, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun d => congrArg _ (funext fun keys => ?_))
    cases bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, pmf_norm]
    | some kAp =>
      simp only [Option.elim, pmf_norm]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun out => by
        cases unwrap out.1 <;> simp [pmf_norm]))
  have h3 : collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput colFinder n =
      joint.bind fun ⟨d, _, opt⟩ => PMF.pure (opt.elim false fun (kAp, modifier, out) =>
        (unwrap out.1).elim false fun b => isCollisionFor
          (fun d' => saePkFullFpBitHash (fam.fpHash d') (fam.sec d') (fam.fpBits d'))
          saePkValidFpInput n d (bytesToBitsBE (lvCat [ctxSTA.ssid, modifier, kAp]))
          (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]))) := by
    simp only [collisionGameFor, Game.withSetup, collisionExperiment, colFinder, joint, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun d => congrArg _ (funext fun keys => ?_))
    cases bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, pmf_norm, isCollisionFor_self]
    | some kAp =>
      simp only [Option.elim, pmf_norm]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun out => by
        cases unwrap out.1 <;> simp [pmf_norm, isCollisionFor_self]))
  simp only [Experiment.succProbability]
  rw [h1, eval_saePk_evilTwin_sigForger fam provision extractSig E n, h3]
  refine Game.succProbability_bind_pure_le_add joint fun ⟨d, keys, opt⟩ hsupp hwin => ?_
  rcases opt with _ | ⟨kAp, modifier, out⟩
  · simp [Option.elim] at hwin
  · cases hunw : unwrap out.1 with
    | none => simp [Option.elim, hunw] at hwin
    | some b =>
      simp only [Option.elim, hunw, Bool.and_eq_true] at hwin
      simp only [Option.elim, extractSig, hunw]
      simp only [joint, PMF.mem_support_bind_iff] at hsupp
      obtain ⟨d', hd', keys', hkeys', hrest⟩ := hsupp
      cases hdec : bitsToBytesBE? keys'.1 with
      | none => simp [hdec] at hrest
      | some kAp' =>
        simp only [hdec, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq,
          Option.some.injEq] at hrest
        obtain ⟨mod', hmod', out', _, rfl, rfl, rfl, rfl, rfl⟩ := hrest
        obtain ⟨hforgedFp, hvf⟩ := hcheck d' out'.1 b _ hunw hwin.2
        exact saePk_evilTwin_cases fam ctxSTA.ssid mod' keys'.1
          (saePkSigData p (getApMsg out'.1) staMsg b.modifier b.kAp ctxSTA.peerMac ctxSTA.ownMac)
          b.keyAuth out'.2 kAp' b.modifier b.kAp n d' hdec hwin.1
          (hprov n d' hd' keys' hkeys' kAp' hdec mod' hmod') hforgedFp hvf

/-- Concrete pointwise reduction lemma for `saePkEvilTwinGame`: under honest post-keyGen
proof-of-work provisioning `hprov`, the evil-twin success probability is bounded by the EUF-CMA
forgery probability of `saePkEvilTwinToSigForger` plus the full-prefix byte-aligned collision
probability of `saePkEvilTwinToFpCollision`. See `saepk_evilTwin_unforgeable` for the asymptotic
headline theorem. -/
theorem succProbability_saePkEvilTwinGame_le {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (E : SAEPKEvilTwinForger Param q bConfirm G) (n : ℕ) :
    Experiment.succProbability (saePkEvilTwinGame p ks fam variant ctxSTA kck kek staMsg
        provision E n) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger p fam ctxSTA kek staMsg provision E) n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam ctxSTA kek provision E) n) := by
  let unwrap (forged : SAEPKEvilTwinOutput q bConfirm G) : Option SAEPKBundle :=
    (fam.modWrap.unwrap kek forged.payload.encModifier).map fun m' =>
      ⟨m', forged.payload.kAp, forged.payload.keyAuth⟩
  have haux := saePk_evilTwin_unforgeability_aux p fam ctxSTA staMsg provision hprov
    SAEPKEvilTwinOutput.apMsg unwrap
    (fun d fp forged => saePkStaVerify p ks (fam.configAt d) variant ctxSTA kck kek forged.scAP
      staMsg forged.apMsg fp forged.payload)
    (fun d forged b fp hunw hsta => by
      simp only [unwrap, Option.map_eq_some_iff] at hunw
      obtain ⟨m', hm', rfl⟩ := hunw
      dsimp only [saePkStaVerify, SAEPKHashFamily.configAt] at hsta
      split_ifs at hsta with h1
      rw [hm'] at hsta; dsimp only at hsta
      split_ifs at hsta with h2
      exact ⟨by simpa using h2, hsta⟩)
    E n
  convert haux using 2
  · simp only [saePkEvilTwinGame, unwrap]
    refine congrArg _ (funext fun d => congrArg _ (funext fun keys => ?_))
    cases bitsToBytesBE? keys.1 with
    | none => rfl
    | some kAp =>
      dsimp only
      refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
      cases fam.modWrap.unwrap kek out.1.payload.encModifier <;> rfl
  · refine congrArg Experiment.succProbability
      (congrArg (fun F => fam.sigScheme.eufCmaGame F n) (funext fun m => funext fun pkAp => ?_))
    simp only [saePkEvilTwinToSigForger, saePkExtractSig, unwrap]
    refine congrArg _ (funext fun d => ?_)
    cases bitsToBytesBE? pkAp with
    | none => rfl
    | some kAp =>
      dsimp only
      refine congrArg _ (funext fun modifier => congrArg _ (funext fun forged => ?_))
      cases fam.modWrap.unwrap kek forged.payload.encModifier <;> rfl
  · refine congrArg Game.succProbability
      (congrArg (fun F => collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput F n) (funext fun m => funext fun d => ?_))
    simp only [saePkEvilTwinToFpCollision, unwrap]
    refine congrArg _ (funext fun keys => ?_)
    cases bitsToBytesBE? keys.1 with
    | none => rfl
    | some kAp =>
      dsimp only
      refine congrArg _ (funext fun modifier => congrArg _ (funext fun out => ?_))
      cases fam.modWrap.unwrap kek out.1.payload.encModifier <;> rfl

/-- Concrete pointwise reduction lemma for `saePkPlusEvilTwinGame`: under honest post-keyGen
proof-of-work provisioning `hprov`, the evil-twin success probability is bounded by the EUF-CMA
forgery probability of `saePkPlusEvilTwinToSigForger` plus the full-prefix byte-aligned collision
probability of `saePkPlusEvilTwinToFpCollision`. See `saepkPlus_evilTwin_unforgeable` for the
asymptotic headline theorem. -/
theorem succProbability_saePkPlusEvilTwinGame_le {Param : Type} (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (fam : SAEPKHashFamily Param bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hprov : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G) (n : ℕ) :
    Experiment.succProbability (saePkPlusEvilTwinGame p ks fam variant ctxSTA kck kek staMsg
        provision E n) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger p fam ctxSTA kek staMsg provision E) n) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkPlusEvilTwinToFpCollision fam ctxSTA kek provision E) n) :=
  saePk_evilTwin_unforgeability_aux p fam ctxSTA staMsg provision hprov
    SAEPKPlusEvilTwinOutput.apMsg
    (fun forged : SAEPKPlusEvilTwinOutput q bConfirm G =>
      fam.bundleWrap.unwrap kek forged.payload.encBundle)
    (fun d fp forged => saePkPlusStaVerify p ks (fam.configAt d) variant ctxSTA kck kek forged.scAP
      staMsg forged.apMsg fp forged.payload)
    (fun d forged b fp hunw hsta => by
      dsimp only [saePkPlusStaVerify, SAEPKHashFamily.configAt] at hsta
      split_ifs at hsta with h1
      rw [hunw] at hsta; dsimp only at hsta
      split_ifs at hsta with h2
      exact ⟨by simpa using h2, hsta⟩)
    E n

/-- **Asymptotic Evil-Twin Unforgeability of Standard WPA3 SAE-PK (EUF-CMA + Full-Prefix
Collision Resistance):** over a keyed setup-parameterized `SAEPKHashFamily` with PPT setup, PPT
honest proof-of-work modifier provisioning (`SAEPKProvisionValid`), `WordSignatureScheme.EUFCMA`,
and `CollisionResistantForOn` on byte-aligned full `8 * sec d + fpBits d` fingerprints
(`saePkFullFpBitHash` / `saePkValidFpInput`), every oracle-PPT adaptive evil-twin adversary `E`
succeeds in `saePkEvilTwinGame` with negligible probability. -/
theorem saepk_evilTwin_unforgeable {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hextractSig : ComputableInPolyTime (saePkExtractSig (bConfirm := bConfirm) p fam.modWrap
      ctxSTA kek staMsg) (encSAEPKEvilTwinOutput (bConfirm := bConfirm) encZ encG)
      (encProd encBits encBits))
    (hextractFp : ComputableInPolyTime
      (fun pl : SAEPKEvilTwinOutput q bConfirm G =>
        match fam.modWrap.unwrap kek pl.payload.encModifier with
        | some m' => (bytesToBitsBE (lvCat [ctxSTA.ssid, m', pl.payload.kAp]), [true])
        | none => ([], []))
      (encSAEPKEvilTwinOutput encZ encG) (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun x : List Byte × List Byte => bytesToBitsBE (lvCat [ctxSTA.ssid, x.1, x.2]))
      (encProd encByteList encByteList) encBits)
    (E : SAEPKEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) (encSAEPKEvilTwinOutput encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    Negligible (fun n => Experiment.succProbability
      (saePkEvilTwinGame p ks fam variant ctxSTA kck kek staMsg provision E n)) := by
  have h1 := hEuf.negligible _
    (isOraclePPT_saePkEvilTwinToSigForger p fam ctxSTA kek staMsg provision hsetup hprovPPT hE
      hextractSig)
  have h2 := hCR.negligible _
    (isPPTOn_saePkEvilTwinToFpCollision fam ctxSTA kek provision hprovPPT hE hextractFp hframe)
  exact negligible_of_le (h1.add h2) fun n =>
    succProbability_saePkEvilTwinGame_le p ks fam variant ctxSTA kck kek staMsg provision
      hprovValid E n

/-- **Asymptotic Evil-Twin Unforgeability of Hardened `SAE-PK+` (EUF-CMA + Full-Prefix Collision
Resistance):** under the same setup-parameterized `EUFCMA` and full-prefix byte-aligned
`CollisionResistantForOn` assumptions, every oracle-PPT adaptive evil-twin adversary `E` succeeds
in `saePkPlusEvilTwinGame` with negligible probability. -/
theorem saepkPlus_evilTwin_unforgeable {Param : Type} {encParam : Param ↪ List Bool}
    {encZ : ZMod q ↪ List Bool} {encG : G ↪ List Bool}
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (fam : SAEPKHashFamily Param bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (staMsg : CommitMsg q G)
    (provision : ℕ → Param → List Byte → ProbComp (List Byte))
    (hEuf : fam.sigScheme.EUFCMA)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (fam.setup n))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d)) saePkValidFpInput)
    (hprovValid : SAEPKProvisionValid fam ctxSTA.ssid provision)
    (hsetup : IsPPTOn encUnary encParam fam.setup)
    (hprovPPT : IsPPTOn (encSAEPKProvisionInput encParam) encByteList
      (fun x => provision x.1 x.2.1 x.2.2))
    (hextractSig : ComputableInPolyTime (saePkPlusExtractSig (bConfirm := bConfirm) p
      fam.bundleWrap ctxSTA kek staMsg)
      (encSAEPKPlusEvilTwinOutput (bConfirm := bConfirm) encZ encG) (encProd encBits encBits))
    (hextractFp : ComputableInPolyTime
      (fun pl : SAEPKPlusEvilTwinOutput q bConfirm G =>
        match fam.bundleWrap.unwrap kek pl.payload.encBundle with
        | some b => (bytesToBitsBE (lvCat [ctxSTA.ssid, b.modifier, b.kAp]), [true])
        | none => ([], []))
      (encSAEPKPlusEvilTwinOutput encZ encG) (encProd encBits encBits))
    (hframe : ComputableInPolyTime
      (fun x : List Byte × List Byte => bytesToBitsBE (lvCat [ctxSTA.ssid, x.1, x.2]))
      (encProd encByteList encByteList) encBits)
    (E : SAEPKPlusEvilTwinForger Param q bConfirm G)
    (hE : IsOraclePPTOn (encSAEPKEvilTwinInput encParam) (encSAEPKPlusEvilTwinOutput encZ encG)
      (fun x => E x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    Negligible (fun n => Experiment.succProbability
      (saePkPlusEvilTwinGame p ks fam variant ctxSTA kck kek staMsg provision E n)) := by
  have h1 := hEuf.negligible _
    (isOraclePPT_saePkPlusEvilTwinToSigForger p fam ctxSTA kek staMsg provision hsetup hprovPPT hE
      hextractSig)
  have h2 := hCR.negligible _
    (isPPTOn_saePkPlusEvilTwinToFpCollision fam ctxSTA kek provision hprovPPT hE hextractFp hframe)
  exact negligible_of_le (h1.add h2) fun n =>
    succProbability_saePkPlusEvilTwinGame_le p ks fam variant ctxSTA kck kek staMsg provision
      hprovValid E n

/-- Lazy-ROM SAE-PK fingerprint target game: given `sec` leading zero bytes and a target
`fpBits`-bit fingerprint `expectedFp`, an attacker `F` makes at most `qMax` queries to a `w`-bit
random oracle and outputs a candidate preimage `x* : List Bool`; the game checks whether the RO
digest of `x*` passes `saePkCheckFingerprint`. -/
noncomputable def saePkRomFpTargetGame (w sec fpBits : ℕ) (expectedFp : BitString fpBits)
    (F : FunctionOracleComp Unit (List Bool)) : Game :=
  (ProbOracleComp.runWith (roDistHandler w) F []).bind fun (xStar, cache) =>
    ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
      saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] [] (List.ofFn expectedFp)

private theorem ofList_eq_append_of_saePkCheckFingerprint {sec fpBits : ℕ}
    (expectedFp : BitString fpBits) (raw : List Bool)
    (hcheck : saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] []
      (List.ofFn expectedFp) = true) :
    BitString.ofList (8 * sec + fpBits) raw =
      Fin.append (fun _ : Fin (8 * sec) => false) expectedFp := by
  obtain ⟨hlen, hfp⟩ := (saePkCheckFingerprint_eq_true_iff ..).mp hcheck
  simp only [saePkFingerprint] at hfp
  funext i
  have hiRaw : i.val < raw.length := lt_of_lt_of_le i.isLt hlen
  have hget := congrArg (fun l => l[i.val]?) hfp
  rw [List.getElem?_take_of_lt i.isLt, List.getElem?_eq_getElem hiRaw] at hget
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiRaw,
    Option.getD_some]
  by_cases hi : i.val < 8 * sec
  · have hidx : Fin.castAdd fpBits (⟨i.val, hi⟩ : Fin (8 * sec)) = i := Fin.ext rfl
    have hrhs : Fin.append (fun _ : Fin (8 * sec) => false) expectedFp i = false := by
      simpa only [hidx] using
        (Fin.append_left (fun _ : Fin (8 * sec) => false) expectedFp ⟨i.val, hi⟩)
    rw [hrhs]
    have hlt : i.val < (List.replicate (8 * sec) false).length := by simp [hi]
    simpa only [List.getElem?_append_left hlt, List.getElem?_replicate, hi, ↓reduceIte,
      Option.some.injEq] using hget
  · have hi' : i.val - 8 * sec < fpBits := by omega
    have hidx : Fin.natAdd (8 * sec) (⟨i.val - 8 * sec, hi'⟩ : Fin fpBits) = i :=
      Fin.ext (by dsimp [Fin.natAdd]; omega)
    have hrhs : Fin.append (fun _ : Fin (8 * sec) => false) expectedFp i =
        expectedFp ⟨i.val - 8 * sec, hi'⟩ := by
      simpa only [hidx] using
        (Fin.append_right (fun _ : Fin (8 * sec) => false) expectedFp ⟨i.val - 8 * sec, hi'⟩)
    rw [hrhs]
    have hge : (List.replicate (8 * sec) false).length ≤ i.val := by
      rw [List.length_replicate]; omega
    rw [List.getElem?_append_right hge, List.length_replicate, List.getElem?_ofFn] at hget
    simpa only [hi', ↓reduceDIte, Option.some.injEq] using hget

/-- **Standalone Lazy-ROM SAE-PK Proof-of-Work First-Preimage Target Bound:** starting from an
empty RO cache (not composed with `saePkEvilTwinGame`), finding any input whose `w`-bit RO digest
has `8 * sec` leading zero bits followed by `expectedFp` in at most `qMax` RO queries succeeds with
probability at most `(qMax + 1) / 2 ^ (8 * sec + fpBits)`. Holds unconditionally for all `w` (when
`w < 8 * sec + fpBits`, every `w`-bit RO digest fails `saePkCheckFingerprint`, giving probability
`0`). -/
theorem saepk_rom_fp_target_le {w sec fpBits : ℕ}
    (expectedFp : BitString fpBits) (F : FunctionOracleComp Unit (List Bool))
    {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (saePkRomFpTargetGame w sec fpBits expectedFp F) ≤
      ((qMax + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * sec + fpBits) : ℝ≥0) := by
  by_cases hw : 8 * sec + fpBits ≤ w
  · let target : BitString (8 * sec + fpBits) :=
      Fin.append (fun _ : Fin (8 * sec) => false) expectedFp
    refine ENNReal.coe_le_coe.mp ?_
    rw [Game.coe_succProbability_ennreal, coe_nat_div_pow_eq_mul_inv]
    have hmono : saePkRomFpTargetGame w sec fpBits expectedFp F true ≤
        ((ProbOracleComp.runWith (roDistHandler w) F []).bind fun (xStar, cache) =>
          ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
            decide (BitString.ofList (8 * sec + fpBits) raw = target)) true := by
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨xStar, cache⟩ _ => ?_
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun ⟨raw, _⟩ => ?_
      by_cases h1 : saePkCheckFingerprint (fun _ => raw) sec fpBits [] [] []
          (List.ofFn expectedFp) = true
      · have h2 := ofList_eq_append_of_saePkCheckFingerprint expectedFp raw h1
        simp [h1, target, h2]
      · simp [h1]
    exact hmono.trans (ro_prefix_target_search_le w (8 * sec + fpBits) hw target hQ [] (by simp))
  · have hstep : ∀ (q : Unit × List Bool) (c : List (List Bool × List Bool)),
        (∀ e ∈ c, e.2.length = w) → ∀ a c', (a, c') ∈ (roDistHandler w q c).support →
        a.length = w ∧ ∀ e ∈ c', e.2.length = w := by
      intro ⟨⟨⟩, x⟩ c hc a c' hmem
      dsimp only [roDistHandler, StateT.run] at hmem
      cases hlk : c.lookup x with
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ v hlk] at hmem
        supp_cases hmem with ⟨rfl, rfl⟩
        exact ⟨hc (x, a) (List.mem_of_lookup_eq_some hlk), hc⟩
      | none =>
        rw [Cslib.memoize_of_none _ _ _ hlk] at hmem
        supp_cases hmem with ⟨v, hv, rfl, rfl⟩
        simp only [BitString.uniformList, PMF.mem_support_map_iff] at hv
        rcases hv with ⟨bs, _, rfl⟩
        exact ⟨List.length_ofFn, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ List.length_ofFn) (hc e)⟩
    have hzero : saePkRomFpTargetGame w sec fpBits expectedFp F true = 0 := by
      by_contra hne
      have hmem : true ∈ (saePkRomFpTargetGame w sec fpBits expectedFp F).support :=
        (PMF.mem_support_iff _ _).mpr hne
      dsimp only [saePkRomFpTargetGame] at hmem
      supp_cases hmem with ⟨⟨xStar, cache⟩, hrun, ⟨raw, c'⟩, hq, hcheck⟩
      have hinv := ProbOracleComp.runWith_invariant (roDistHandler w)
        (fun c => ∀ e ∈ c, e.2.length = w) (fun q c hc a c' hm => (hstep q c hc a c' hm).2)
        F [] (by simp) xStar cache hrun
      have hraw := (hstep ((), xStar) cache hinv raw c' hq).1
      have hge := ((saePkCheckFingerprint_eq_true_iff ..).mp hcheck).1
      dsimp only at hge
      omega
    have hsucc : Game.succProbability (saePkRomFpTargetGame w sec fpBits expectedFp F) = 0 :=
      ENNReal.coe_injective (by rw [Game.coe_succProbability_ennreal, hzero]; rfl)
    rw [hsucc]
    exact zero_le

end SAEPKEvilTwin

/-! ### Section 2: Standard SAE-PK Plaintext-`KeyAuth` Offline Modifier-Dictionary Vulnerability -/

section SAEPKOfflineAttack

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- **0-Online-Query Offline Modifier Test Against Standard SAE-PK:** using ONLY the public
plaintext fields `(staMsg, apMsg, payload.kAp, payload.keyAuth)` captured from a single passive
SAE-PK handshake (zero knowledge of `KCK`, `KEK`, `PMK`, or `skAp`), tests whether `candModifier`
is the AP's secret modifier by verifying `payload.keyAuth`. -/
def saePkOfflineModifierTest (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (payload : SAEPKConfirmPayload bConfirm) (candModifier : List Byte) : Bool :=
  cfg.sigScheme.verify (bytesToBitsBE payload.kAp)
    (saePkSigData p apMsg staMsg candModifier payload.kAp ctxSTA.peerMac ctxSTA.ownMac)
    payload.keyAuth

/-- **Completeness of the SAE-PK Offline Modifier Oracle:** on every valid AP key pair and every
confirm payload emitted by honest `saePkApConfirm`, `saePkOfflineModifierTest` returns `true` on
the true `modifier` with probability `1` (giving an offline modifier-testing oracle from plaintext
`KeyAuth`, distinct from password-only PAKE dictionary attacks where `modifier` is unknown). -/
theorem saepk_offline_modifier_test_true (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (n : ℕ) (modifier kAp : List Byte) (skAp : List Bool)
    (hkey : (bytesToBitsBE kAp, skAp) ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support)
    (payload : SAEPKConfirmPayload bConfirm)
    (hmem : payload ∈ (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
      apMsg staMsg modifier kAp skAp)).support) :
    saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload modifier = true := by
  dsimp only [saePkApConfirm] at hmem
  supp_cases hmem with ⟨sig, hsig, rfl⟩
  exact cfg.sigScheme.verify_sign n (bytesToBitsBE kAp) skAp hkey
    (saePkSigData p apMsg staMsg modifier kAp ctxSTA.peerMac ctxSTA.ownMac) sig hsig

/-- Passive offline modifier-dictionary attacker against standard SAE-PK: scans a finite candidate
*modifier* dictionary `dict : List Dict` (mapped via `modOf : Dict → List Byte`) offline using
`saePkOfflineModifierTest` with zero online interaction. -/
def saePkOfflineDictSearch {Dict : Type} (p : DragonflyParams q G) (cfg : SAEPKConfig bKek)
    (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict)
    (payload : SAEPKConfirmPayload bConfirm) : Option Dict :=
  dict.find? fun d => saePkOfflineModifierTest p cfg ctxSTA staMsg apMsg payload (modOf d)

/-- Passive offline modifier-dictionary recovery game against standard SAE-PK: draws a uniform
entry `d ← U(Dict)` and fresh AP keys `(pkAp, skAp) ← cfg.sigScheme.keyGen n`, runs honest
`saePkApConfirm` with `d`-indexed `(pwOf d, kckOf d, kekOf d)` and `modOf d`, hands the plaintext
payload to `saePkOfflineDictSearch`, and accepts iff it outputs `some d`. -/
noncomputable def saePkOfflineModifierRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pwOf : Dict → List Byte) (kckOf : Dict → BitString bKck) (kekOf : Dict → BitString bKek)
    (scAP : ℕ) (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype Dict).bind fun d =>
    (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
      match bitsToBytesBE? keys.1 with
      | none => PMF.pure false
      | some kAp =>
        (ProbComp.eval (saePkApConfirm p ks cfg variant
          { ctxSTA with password := pwOf d }.peerCtx (kckOf d) (kekOf d) scAP
          apMsg staMsg (modOf d) kAp keys.2)).map fun payload =>
            decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d)

/-- Scans `dict` for the first entry whose `saePkSigData` message verifies under `(pkAp, sig)`,
returning `(msg', sig)` on a match or `([], [])` if no entry verifies. -/
def saePkOfflineFindSig {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (kAp : List Byte) (pkAp sig : List Bool) :
    List Dict → List Bool × List Bool
  | [] => ([], [])
  | d' :: tl =>
    let msg' := saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac
    if cfg.sigScheme.verify pkAp msg' sig then (msg', sig)
    else saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig tl

private theorem saePkOfflineFindSig_eq_find? {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (kAp : List Byte) (pkAp sig : List Bool) :
    ∀ dict : List Dict,
      saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig dict =
        match dict.find? fun d' =>
          cfg.sigScheme.verify pkAp
            (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac) sig with
        | some d' =>
          (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac, sig)
        | none => ([], [])
  | [] => rfl
  | d' :: tl => by
    dsimp only [saePkOfflineFindSig, List.find?]
    cases cfg.sigScheme.verify pkAp
      (saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac) sig
    · exact saePkOfflineFindSig_eq_find? p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig tl
    · rfl

/-- Explicit 1-query `WordSignatureScheme.Forger` turning a false-positive match `d' ≠ d` in
`saePkOfflineDictSearch` into an EUF-CMA forgery (making 1 signing query truncated to
`sigBound n sigMsg.length` bits and at most `dict.length` `verify` calls). -/
def saePkOfflineFalseMatchForger {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict) : Forger :=
  fun n pkAp =>
    match bitsToBytesBE? pkAp with
    | none => pure ([], [])
    | some kAp => do
      let sigMsg := saePkSigData p apMsg staMsg (modOf d) kAp ctxSTA.peerMac ctxSTA.ownMac
      let sig ← List.take (sigBound n sigMsg.length) <$> ProbOracleComp.query ((), sigMsg)
      return saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp pkAp sig dict

/-- `saePkOfflineFalseMatchForger` makes at most `1` signing-oracle query on every input. -/
theorem isQueryBounded_saePkOfflineFalseMatchForger {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict) (n : ℕ)
    (pkAp : List Bool) :
    (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d n
      pkAp).IsQueryBounded 1 := by
  dsimp only [saePkOfflineFalseMatchForger]
  cases bitsToBytesBE? pkAp with
  | none => exact .pure _ 1
  | some kAp =>
    dsimp only
    rw [bind_map_left]
    exact (ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind fun _ => .pure _ 0

private theorem computableInPolyTime_saePkOfflineFindSig {Dict : Type}
    (p : DragonflyParams q G) (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx)
    (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte)
    (hSigData : ∀ d' : Dict, ComputableInPolyTime
      (fun kAp => saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac)
      encByteList encBits) :
    ∀ dict : List Dict,
      ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf x.1.2 x.1.1 x.2 dict)
        (encProd (encProd encBits encByteList) encBits) (encProd encBits encBits)
  | [] => ComputableInPolyTime.const ([], [])
  | d' :: tl => by
    have hmsg : ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          saePkSigData p apMsg staMsg (modOf d') x.1.2 ctxSTA.peerMac ctxSTA.ownMac)
        (encProd (encProd encBits encByteList) encBits) encBits :=
      (hSigData d').comp (by fun_prop)
    have hcond : ComputableInPolyTime
        (fun x : (List Bool × List Byte) × List Bool =>
          cfg.sigScheme.verify x.1.1
            (saePkSigData p apMsg staMsg (modOf d') x.1.2 ctxSTA.peerMac ctxSTA.ownMac) x.2)
        (encProd (encProd encBits encByteList) encBits) encBool :=
      cfg.sigScheme.computableInPolyTime_verify_comp (by fun_prop) hmsg (by fun_prop)
    exact ComputableInPolyTime.ite' hcond (hmsg.prod (by fun_prop))
      (computableInPolyTime_saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf hSigData tl)

/-- Uniform strict `IsOraclePPT` certificate for `saePkOfflineFalseMatchForger` (assuming
polynomial-time `saePkSigData` framing for each dictionary entry and a polynomial-time signature
length bound `sigBound`). -/
theorem isOraclePPT_saePkOfflineFalseMatchForger {Dict : Type} (p : DragonflyParams q G)
    (cfg : SAEPKConfig bKek) (ctxSTA : SAESessionCtx) (staMsg apMsg : CommitMsg q G)
    (modOf : Dict → List Byte) (dict : List Dict) (sigBound : ℕ → ℕ → ℕ) (d : Dict)
    (hsigBound : ComputableInPolyTime (fun x : ℕ × ℕ => sigBound x.1 x.2)
      (encProd encUnary encUnary) encUnary)
    (hSigData : ∀ d' : Dict, ComputableInPolyTime
      (fun kAp => saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac)
      encByteList encBits) :
    IsOraclePPT (encProd encBits encBits)
      (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) := by
  let encIn : ((ℕ × List Bool) × List Byte) ↪ List Bool :=
    encProd (encProd encUnary encBits) encByteList
  have hopt : ComputableInPolyTime (fun x : ℕ × List Bool => bitsToBytesBE? x.2)
      (encProd encUnary encBits) (encSilentOption encByteList) :=
    computableInPolyTime_bitsToBytesBE?.comp (by fun_prop)
  have hreq : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Byte =>
        saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac)
      encIn encBits :=
    (hSigData d).comp
      (show ComputableInPolyTime (fun x : (ℕ × List Bool) × List Byte => x.2) encIn encByteList by
        fun_prop)
  have hlim : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Byte => sigBound x.1.1
        (saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac).length)
      encIn encUnary :=
    hsigBound.comp
      ((show ComputableInPolyTime (fun x : (ℕ × List Bool) × List Byte => x.1.1)
        encIn encUnary by fun_prop).prod
        ((ComputableInPolyTime.length encBool).comp hreq))
  have hq : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun x : (ℕ × List Bool) × List Byte => List.take (sigBound x.1.1
          (saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac).length) <$>
        ProbOracleComp.query ((),
          saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac)) :=
    IsOraclePPTOn.query_take () hreq hlim
  have hfind : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Byte) × List Bool =>
        saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf pair.1.2 pair.1.1.2 pair.2 dict)
      (encProd encIn encBits) (encProd encBits encBits) :=
    (computableInPolyTime_saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf hSigData dict).comp
      (show ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Byte) × List Bool => ((x.1.1.2, x.1.2), x.2))
        (encProd encIn encBits) (encProd (encProd encBits encByteList) encBits) by fun_prop)
  have hsome : IsOraclePPTOn encIn (encProd encBits encBits)
      (fun x : (ℕ × List Bool) × List Byte =>
        (List.take (sigBound x.1.1
            (saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac).length) <$>
          ProbOracleComp.query ((),
            saePkSigData p apMsg staMsg (modOf d) x.2 ctxSTA.peerMac ctxSTA.ownMac)) >>= fun sig =>
          pure (saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf x.2 x.1.2 sig dict)) :=
    (hq.map_with (f := fun x sig =>
      saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf x.2 x.1.2 sig dict) hfind).of_eq
        fun _ => by simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact (IsOraclePPTOn.optionElim
    (onSome := fun y kAp =>
      (List.take (sigBound y.1
          (saePkSigData p apMsg staMsg (modOf d) kAp ctxSTA.peerMac ctxSTA.ownMac).length) <$>
        ProbOracleComp.query ((),
          saePkSigData p apMsg staMsg (modOf d) kAp ctxSTA.peerMac ctxSTA.ownMac)) >>= fun sig =>
        pure (saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp y.2 sig dict))
    hopt (ComputableInPolyTime.const ([], [])).isOraclePPTOn hsome).of_eq (fun x => by
      dsimp only [saePkOfflineFalseMatchForger]
      cases bitsToBytesBE? x.2 <;> rfl) |>.isOraclePPT

/-- **Fixed-Modifier Offline Recovery Reduction (EUF-CMA):** for a fixed secret entry `d ∈ dict`
with injective `modOf`, byte-aligned `keyGen`, and signature-length bound `sigBound`, either
`saePkOfflineDictSearch` recovers `d` or the 1-query forger `saePkOfflineFalseMatchForger` wins
`cfg.sigScheme.eufCmaGame` (`1 ≤ Pr[recover d] + Pr[eufCmaGame]`). -/
theorem saepk_offline_modifier_recovery_single_ge {Dict : Type} [NeZero q]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pw : List Byte) (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (sigBound : ℕ → ℕ → ℕ) (d : Dict) (n : ℕ)
    (hcover : ∀ x : Dict, x ∈ dict) (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) ≤ Game.succProbability
        ((ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
          match bitsToBytesBE? keys.1 with
          | none => PMF.pure false
          | some kAp =>
            (ProbComp.eval (saePkApConfirm p ks cfg variant
              { ctxSTA with password := pw }.peerCtx kck kek scAP apMsg staMsg
              (modOf d) kAp keys.2)).map fun payload =>
                decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload =
                  some d)) +
      Experiment.succProbability (cfg.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n) := by
  let sm (d' : Dict) (kAp : List Byte) :=
    saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac
  let joint := (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
    (bitsToBytesBE? keys.1).elim (PMF.pure (keys, none)) fun kAp =>
      (ProbComp.eval (cfg.sigScheme.sign keys.2 (sm d kAp))).map fun sig => (keys, some (kAp, sig))
  let winRec : (List Bool × List Bool) × Option (List Byte × List Bool) → Bool
    | (keys, some (kAp, sig)) => decide ((dict.find? fun d' =>
        cfg.sigScheme.verify keys.1 (sm d' kAp) sig) = some d)
    | (_, none) => false
  let winEuf : (List Bool × List Bool) × Option (List Byte × List Bool) → Bool
    | (keys, some (kAp, sig)) =>
      let (msg, s) := saePkOfflineFindSig p cfg ctxSTA staMsg apMsg modOf kAp keys.1
        (List.take (sigBound n (sm d kAp).length) sig) dict
      !(msg == sm d kAp) && cfg.sigScheme.verify keys.1 msg s
    | (keys, none) => cfg.sigScheme.verify keys.1 [] []
  have hrec : ((ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
      match bitsToBytesBE? keys.1 with
      | none => PMF.pure false
      | some kAp => (ProbComp.eval (saePkApConfirm p ks cfg variant
          { ctxSTA with password := pw }.peerCtx kck kek scAP apMsg staMsg (modOf d) kAp
          keys.2)).map fun payload =>
            decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d)) =
      joint.bind fun x => PMF.pure (winRec x) := by
    simp only [joint, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => ?_)
    cases hdec : bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, winRec, pmf_norm]
    | some kAp => simp only [Option.elim, saePkApConfirm, saePkOfflineDictSearch,
        saePkOfflineModifierTest, SAESessionCtx.peerCtx,
        bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec, winRec, sm, pmf_norm]
  have heuf : ProbComp.eval (cfg.sigScheme.eufCmaGame
      (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n) =
      joint.bind fun x => PMF.pure (winEuf x) := by
    simp only [WordSignatureScheme.eufCmaGame, saePkOfflineFalseMatchForger, joint, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun keys => ?_)
    cases bitsToBytesBE? keys.1 with
    | none => simp [Option.elim, OracleComp.interpret_pure, StateT.run_pure, winEuf, pmf_norm]
    | some kAp =>
      simp only [Option.elim, bind_map_left, OracleComp.interpret_bind,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
        StateT.run_pure, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf]
      simp only [StateT.run, SignatureScheme.signingOracleOn, ↓reduceIte, winEuf, sm,
        List.contains_cons, List.contains_nil, Bool.or_false, pmf_norm]
  simp only [Experiment.succProbability]
  rw [show (1 : ℝ≥0) = Game.succProbability (joint.bind fun _ => PMF.pure true) by
      simp [PMF.bind_const, Game.succProbability], hrec, heuf]
  refine Game.succProbability_bind_pure_le_add joint fun ⟨keys, opt⟩ hsupp _ => ?_
  simp only [joint, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨keys', hkeys', hrest⟩ := hsupp
  cases hdec : bitsToBytesBE? keys'.1 with
  | none => exact absurd (hbyteAligned keys' hkeys') (by simp [hdec])
  | some kAp' =>
    simp only [hdec, Option.elim, PMF.mem_support_map_iff, Prod.mk.injEq] at hrest
    obtain ⟨sig, hsig, rfl, rfl⟩ := hrest
    have htake := List.take_of_length_le (hsigBound keys' hkeys' (sm d kAp') sig hsig)
    have hok := cfg.sigScheme.verify_sign n keys'.1 keys'.2 hkeys' (sm d kAp') sig hsig
    cases hfind : dict.find? (fun d' => cfg.sigScheme.verify keys'.1 (sm d' kAp') sig) with
    | none => exact absurd hok (by simpa using List.find?_eq_none.mp hfind d (hcover d))
    | some d' =>
      by_cases hdd : d' = d
      · left; simp [winRec, hfind, hdd]
      · right
        have hvf' := List.find?_some (p := fun x =>
          cfg.sigScheme.verify keys'.1 (sm x kAp') sig) hfind
        have hneMsg : sm d' kAp' ≠ sm d kAp' := fun h =>
          hdd (hinj (saePkSigData_injective p h).2.2.1)
        simp [winEuf, sm, htake, saePkOfflineFindSig_eq_find?, hfind, hvf', hneMsg]

/-- **Offline Modifier-Dictionary Recovery Bound Against Standard SAE-PK (EUF-CMA Reduction):**
against any finite modifier dictionary `dict` covering `Dict` with injective `modOf : Dict → List
Byte`, byte-aligned `keyGen`, and a signature-length bound `sigBound`, the 0-online-query passive
attacker `saePkOfflineDictSearch` recovers the exact secret modifier entry `d` with probability at
least `1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (saePkOfflineFalseMatchForger ... sigBound d) n]`. Note
that this attack requires candidate modifiers `modOf d` rather than raw SAE-PK passwords alone. -/
theorem saepk_offline_modifier_recovery_ge {Dict : Type} [NeZero q] [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pwOf : Dict → List Byte) (kckOf : Dict → BitString bKck) (kekOf : Dict → BitString bKek)
    (scAP : ℕ) (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hcover : ∀ d : Dict, d ∈ dict) (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) - (Fintype.card Dict : ℝ≥0)⁻¹ *
        ∑ d : Dict, Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n) ≤
      Game.succProbability (saePkOfflineModifierRecoveryGame p ks cfg variant ctxSTA
        pwOf kckOf kekOf scAP staMsg apMsg modOf dict n) := by
  refine tsub_le_iff_right.mpr ?_
  have hcardNe : (Fintype.card Dict : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [saePkOfflineModifierRecoveryGame, Game.succProbability_uniform, div_eq_inv_mul,
    ← mul_add, ← Finset.sum_add_distrib]
  have hsum : (Fintype.card Dict : ℝ≥0) ≤ ∑ d : Dict,
      (Game.succProbability
        ((ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
          match bitsToBytesBE? keys.1 with
          | none => PMF.pure false
          | some kAp =>
            (ProbComp.eval (saePkApConfirm p ks cfg variant
              { ctxSTA with password := pwOf d }.peerCtx (kckOf d) (kekOf d) scAP
              apMsg staMsg (modOf d) kAp keys.2)).map fun payload =>
                decide (saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload =
                  some d)) +
        Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n)) := by
    calc (Fintype.card Dict : ℝ≥0) = ∑ _d : Dict, (1 : ℝ≥0) := by simp
      _ ≤ _ := Finset.sum_le_sum fun d _ =>
          saepk_offline_modifier_recovery_single_ge p ks cfg variant ctxSTA (pwOf d) (kckOf d)
            (kekOf d) scAP staMsg apMsg modOf dict sigBound d n hcover hinj hbyteAligned hsigBound
  calc (1 : ℝ≥0) = (Fintype.card Dict : ℝ≥0)⁻¹ * (Fintype.card Dict : ℝ≥0) :=
        (inv_mul_cancel₀ hcardNe).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum zero_le

/-- **Asymptotic Offline Modifier-Dictionary Recovery Against Standard SAE-PK:** under
`cfg.sigScheme.EUFCMA` (with byte-aligned `keyGen`, injective `modOf`, and polytime `saePkSigData`
framing), the failure probability `1 - Pr[saePkOfflineModifierRecoveryGame]` is negligible in `n`.
-/
theorem saepk_offline_modifier_recovery_negligible_fail {Dict : Type} [NeZero q] [Fintype Dict]
    [Nonempty Dict] [DecidableEq Dict] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pwOf : Dict → List Byte) (kckOf : Dict → BitString bKck) (kekOf : Dict → BitString bKek)
    (scAP : ℕ) (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (hEuf : cfg.sigScheme.EUFCMA) (hcover : ∀ d : Dict, d ∈ dict)
    (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ n, ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hSigData : ∀ d' : Dict, ComputableInPolyTime
      (fun kAp => saePkSigData p apMsg staMsg (modOf d') kAp ctxSTA.peerMac ctxSTA.ownMac)
      encByteList encBits) :
    Negligible (fun n => (1 : ℝ≥0) - Game.succProbability (saePkOfflineModifierRecoveryGame p ks cfg
      variant ctxSTA pwOf kckOf kekOf scAP staMsg apMsg modOf dict n)) := by
  obtain ⟨sigBound, hsigBoundPoly, hsigBound⟩ :=
    cfg.sigScheme.toSignatureScheme.exists_sign_length_bound
  have hsumNeg : Negligible (fun n => ∑ d : Dict, Experiment.succProbability
      (cfg.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n)) := by
    have hfin : ∀ s : Finset Dict, Negligible (fun n => ∑ d ∈ s, Experiment.succProbability
        (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact negligible_zero
      | insert a s ha ih =>
        have haNeg := hEuf.negligible _
          (isOraclePPT_saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound a
            hsigBoundPoly hSigData)
        simpa only [Finset.sum_insert ha] using haNeg.add_fun ih
    exact hfin Finset.univ
  have havgNeg : Negligible (fun n => (Fintype.card Dict : ℝ≥0)⁻¹ *
      ∑ d : Dict, Experiment.succProbability (cfg.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n)) :=
    hsumNeg.const_mul (Fintype.card Dict : ℝ≥0)⁻¹
  exact negligible_of_le havgNeg fun n =>
    tsub_le_iff_left.mpr (by
      have hge := saepk_offline_modifier_recovery_ge p ks cfg variant ctxSTA pwOf kckOf kekOf scAP
        staMsg apMsg modOf dict sigBound n hcover hinj (hbyteAligned n) (hsigBound n)
      exact tsub_le_iff_right.mp hge)

/-- **Fingerprint Recovery Corollary:** mapping the offline modifier search result through
`saePkExpectedFp` recovers the AP's `fpBits`-bit fingerprint with probability at least
`1 - |Dict|⁻¹ * ∑ d, Pr[eufCmaGame (forger d) n]`. -/
theorem saepk_offline_modifier_recovery_expectedFp_ge {Dict : Type} [NeZero q] [Fintype Dict]
    [Nonempty Dict] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (pwOf : Dict → List Byte) (kckOf : Dict → BitString bKck) (kekOf : Dict → BitString bKek)
    (scAP : ℕ) (staMsg apMsg : CommitMsg q G) (modOf : Dict → List Byte) (dict : List Dict)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (hcover : ∀ d : Dict, d ∈ dict)
    (hinj : Function.Injective modOf)
    (hbyteAligned : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sigScheme.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (1 : ℝ≥0) - (Fintype.card Dict : ℝ≥0)⁻¹ *
        ∑ d : Dict, Experiment.succProbability (cfg.sigScheme.eufCmaGame
          (saePkOfflineFalseMatchForger p cfg ctxSTA staMsg apMsg modOf dict sigBound d) n) ≤
      Game.succProbability
        ((PMF.uniformOfFintype Dict).bind fun d =>
          (ProbComp.eval (cfg.sigScheme.keyGen n)).bind fun keys =>
            match bitsToBytesBE? keys.1 with
            | none => PMF.pure false
            | some kAp =>
              (ProbComp.eval (saePkApConfirm p ks cfg variant
                { ctxSTA with password := pwOf d }.peerCtx (kckOf d) (kekOf d) scAP
                apMsg staMsg (modOf d) kAp keys.2)).map fun payload =>
                  decide (((saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict
                    payload).map fun d' =>
                      saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid (modOf d') kAp) =
                    some (saePkExpectedFp cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid (modOf d)
                      kAp))) := by
  classical
  refine (saepk_offline_modifier_recovery_ge p ks cfg variant ctxSTA pwOf kckOf kekOf scAP
    staMsg apMsg modOf dict sigBound n hcover hinj hbyteAligned hsigBound).trans ?_
  apply Game.succProbability_mono
  refine PMF.bind_apply_mono_on_support _ true fun d _ =>
    PMF.bind_apply_mono_on_support _ true fun keys _ => ?_
  cases bitsToBytesBE? keys.1 with
  | none => exact le_rfl
  | some kAp =>
    simp only [PMF.map]
    refine PMF.bind_apply_mono_on_support _ true fun payload _ => ?_
    by_cases h : saePkOfflineDictSearch p cfg ctxSTA staMsg apMsg modOf dict payload = some d
    · simp [h]
    · simp [h]

end SAEPKOfflineAttack

/-! ### Section 3: Hardened `SAE-PK+` Offline Dictionary-Attack Resistance (DDH + Lazy ROM) -/

/-- Passive eavesdropper transcript view for hardened `SAE-PK+`: canonical
`PAKEView (WPA3SAETranscript q bConfirm G) (BitString bBundle)` pairing the Dragonfly commit and
confirm transcript with the `KEK`-wrapped `(M, K_AP, KeyAuth)` bundle ciphertext. -/
abbrev SAEPKPlusPassiveView (q bConfirm bBundle : ℕ) (G : Type) :=
  PAKEView (WPA3SAETranscript q bConfirm G) (BitString bBundle)

section SAEPKPlusEncodings

variable {q bConfirm bBundle : ℕ} {G : Type}

/-- Framed tuple encoding of `SAEPKPlusPassiveView q bConfirm bBundle G`. -/
abbrev encSAEPKPlusPassiveView (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPKPlusPassiveView q bConfirm bBundle G ↪ List Bool :=
  encPAKEView (encWPA3SAETranscript encZ encG) (encBitString bBundle)

end SAEPKPlusEncodings

section SAEPKPlusOfflineResistance

variable {q bKck bKek bConfirm bBundle w : ℕ} [NeZero q]
  {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Domain-separation tag for `SAE-PK+` `KEK`-keyed bundle-wrapping RO queries `H_wrap(KEK, ctx)`.
Prefix-free and unconditionally disjoint from `tagSaeKdf = [false, false]` and
`tagSaeConfirm = [false, true]` for all bit widths. -/
def tagSaePkWrap : List Bool := [true, false]

/-- Encoded lazy-ROM query key for `H_wrap(KEK, wrapCtx)`. -/
def saePkWrapQueryKey (kek : BitString bKek) (wrapCtx : List Bool) : List Bool :=
  tagSaePkWrap ++ encSAEConfirmQuery ⟨kek, wrapCtx⟩

/-- `saePkWrapQueryKey` is injective in `(kek, wrapCtx)`. -/
theorem saePkWrapQueryKey_inj {kek₁ kek₂ : BitString bKek} {c₁ c₂ : List Bool}
    (h : saePkWrapQueryKey kek₁ c₁ = saePkWrapQueryKey kek₂ c₂) :
    kek₁ = kek₂ ∧ c₁ = c₂ := by
  have heq := (encSAEConfirmQuery (bKck := bKek)).injective (List.append_cancel_left h)
  exact ⟨congrArg SAEConfirmQuery.kck heq, congrArg SAEConfirmQuery.confirmInput heq⟩

variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
  (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Approximate-PPT DDH distinguisher embedded into the real `SAE-PK+` passive transcript game:
draws `scaA, scaB` via fair-coin `ProbComp.sampleModNat sampleWidth q`, embeds the DDH triple
`(u, v, z)` into `H_kdf(encG z, kdfCtx)` and `H_wrap(KEK, inB)`, and runs `A`. -/
noncomputable def saePkPlusDdhDistinguisher (sampleWidth : ℕ) (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaANat ← ProbComp.sampleModNat sampleWidth q
  let scaBNat ← ProbComp.sampleModNat sampleWidth q
  let scaA : ZMod q := (scaANat : ZMod q)
  let scaB : ZMod q := (scaBNat : ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

private noncomputable def saePkPlusDdhDistinguisherExact (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive `SAE-PK+` transcript experiment in the lazy ROM: runs unconstrained `commitFull`,
derives `(KCK, KEK)` from `H_kdf(encG K, kdfCtx)` (`"SAE-PK keys"`), computes confirm tags under
`KCK`, and masks the bundle `mkBundle msgA msgB` with the `KEK`-derived pad `H_wrap(KEK, inB)`. -/
noncomputable def saePkPlusPassiveRealGame (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let rawWrap ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run initCache
  return out.1

/-- Ideal passive `SAE-PK+` transcript experiment: uniform commits, fresh confirm tags, and an
independent uniform ciphertext `ct ← sampleBits bBundle` with an empty RO cache — completely
independent of `pwe`, `modifier`, `kAp`, and `keyAuth`. -/
noncomputable def saePkPlusPassiveIdealGame [Fintype G]
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let ct ← sampleBits bBundle
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let out ← ((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run []
  return out.1

private def mkPkPlusView (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool)
    (ct : BitString bBundle) : SAEPKPlusPassiveView q bConfirm bBundle G :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩

private noncomputable def saePkPlusDdhInner
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (z : G) : Game :=
  (BitString.sampleList w).eval.bind fun rawKdf =>
  (BitString.sampleList w).eval.bind fun rawCA =>
  (BitString.sampleList w).eval.bind fun rawCB =>
  (BitString.sampleList w).eval.bind fun rawWrap =>
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let ct := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  (((A ⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩).runState (roHandler w)).run
    ((saeKdfQueryKey encG z kdfCtx, rawKdf) ::
      (saePkWrapQueryKey (BitString.ofList bKek (rawKdf.drop bKck)) inB, rawWrap) ::
      saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).eval.bind
    fun out => PMF.pure out.1

private theorem eval_ddhReal_saePkPlusDdhDistinguisherExact (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
        (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pwe mkBundle A)) =
      ProbComp.eval (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
        variant ctxSTA scA scB pwe mkBundle A) := by
  simp only [ddhRealExperiment, saePkPlusDdhDistinguisherExact, saePkPlusPassiveRealGame,
    deriveSharedGroup_commitFull, ProbComp.eval_uniform, pmf_norm]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    saePkPlusDdhInner (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB mkBundle
      A msgA msgB ((rA * rB) • pwe)).symm

private theorem advantage_saePkPlusDdhDistinguisher_exact_le (sampleWidth : ℕ) (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) (u v z : G) :
    Game.advantage
        (ProbComp.eval (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG
          variant ctxSTA scA scB sampleWidth pwe mkBundle A u v z))
        (ProbComp.eval (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p
          encG variant ctxSTA scA scB pwe mkBundle A u v z)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [saePkPlusDdhDistinguisher, saePkPlusDdhDistinguisherExact, ProbComp.eval_uniform,
    pmf_norm]
  exact Game.advantage_sampleModNat_pair_zmod_le sampleWidth fun scaA scaB =>
    saePkPlusDdhInner (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB mkBundle
      A ⟨scaA, u - scaA • pwe⟩ ⟨scaB, v - scaB • pwe⟩ z

private noncomputable def saePkPlusRun
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (rawCA rawCB rawWrap : List Bool)
    (cache : List (List Bool × List Bool)) : Game :=
  let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
  (ProbOracleComp.runWith (roDistHandler w)
    (A (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)) cache).map Prod.fst

private def saePkPlusWrapConfirmCache (msgA msgB : CommitMsg q G)
    (kck : BitString bKck) (kek : BitString bKek) (rawCA rawCB rawWrap : List Bool) :
    List (List Bool × List Bool) :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB

private noncomputable def saePkPlusMid1Game (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (BitString.uniformList w).bind fun rawWrap =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
  (PMF.uniformOfFintype (BitString bKek)).bind fun kek =>
    saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB rawCA rawCB rawWrap
      (saePkPlusWrapConfirmCache p variant ctxSTA scA scB msgA msgB kck kek rawCA rawCB rawWrap)

private noncomputable def saePkPlusMid2Game (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (BitString.uniformList w).bind fun rawWrap =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB rawCA rawCB rawWrap
      (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
        (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB)

private theorem bind_splitBits_uniformList {a b w : ℕ} (hab : a + b ≤ w) {α : Type*}
    (f : BitString a → BitString b → PMF α) :
    ((PMF.uniformOfFintype (BitString a)).bind fun x =>
      (PMF.uniformOfFintype (BitString b)).bind fun y => f x y) =
      (BitString.uniformList w).bind fun raw =>
        f (BitString.ofList a raw) (BitString.ofList b (raw.drop a)) := by
  have h := congrArg (fun d => d.bind fun p : BitString a × BitString b => f p.1 p.2)
    (map_splitBits_uniformList (a := a) (b := b) (w := w) hab)
  simpa only [pmf_norm, PMF.map, Function.comp_def] using h.symm

private theorem saePkPlus_hop_drop_kdf [Fact q.Prime]
    {pwe : G} (hpwe : pwe ≠ 0) (hbKdf : bKck + bKek ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe
        (saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pwe mkBundle A)))
        (saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB
          pwe mkBundle A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  let auxDist : PMF (List Bool × List Bool × List Bool) :=
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    (BitString.uniformList w).map fun rawWrap => (rawCA, rawCB, rawWrap)
  let mkProg (msgA msgB : CommitMsg q G) (_ : List Bool)
      (aux : List Bool × List Bool × List Bool) : FunctionOracleComp Unit Bool :=
    A (mkPkPlusView p variant ctxSTA scA scB msgA msgB aux.1 aux.2.1
      (mkBundle msgA msgB + BitString.ofList bBundle aux.2.2))
  let mkTail (msgA msgB : CommitMsg q G) (rawKdf : List Bool)
      (aux : List Bool × List Bool × List Bool) : List (List Bool × List Bool) :=
    saePkPlusWrapConfirmCache p variant ctxSTA scA scB msgA msgB (BitString.ofList bKck rawKdf)
      (BitString.ofList bKek (rawKdf.drop bKck)) aux.1 aux.2.1 aux.2.2
  convert saeDdhRandom_drop_kdf_with_tail (w := w) p encG variant ctxSTA hpwe auxDist mkProg mkTail
    (fun _ _ _ _ => hQ _) using 2
  · simp only [ddhRandomExperiment, saePkPlusDdhDistinguisherExact, auxDist, mkProg, mkTail,
      saePkPlusWrapConfirmCache, mkPkPlusView, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
  · simp only [saePkPlusMid1Game, withPubShares, auxDist, saePkPlusRun, mkProg, mkTail, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    simp only [bind_splitBits_uniformList hbKdf]
    pmf_swap

private theorem saePkPlus_hop_drop_wrap (pwe : G)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB
          pwe mkBundle A)
        (saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A) ≤
      (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  rw [← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [saePkPlusMid1Game, saePkPlusMid2Game, withPubShares, saePkPlusRun,
    saePkPlusWrapConfirmCache]
  peel_binds rA rB scaA scaB rawCA rawCB rawWrap kck
  have hinj : Function.Injective (fun kek : BitString bKek =>
      saePkWrapQueryKey kek (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB
        ⟨scaB, rB • pwe - scaB • pwe⟩ ⟨scaA, rA • pwe - scaA • pwe⟩))) := fun _ _ h =>
    (saePkWrapQueryKey_inj h).1
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_drop_cache_entry w _ hinj rawWrap _ _ (hQ _)

private theorem saePkPlus_hop_drop_confirm [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbBundle : bBundle ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A)
        (ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A)) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  have hideal : ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A) =
      withPubShares pwe fun msgA msgB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (BitString.uniformList w).bind fun rawWrap =>
        saePkPlusRun (w := w) p variant ctxSTA scA scB mkBundle A msgA msgB
          rawCA rawCB rawWrap [] := by
    simp only [saePkPlusPassiveIdealGame, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, eval_sampleBits, pmf_norm]
    rw [withPubShares_eq_uniform_commits hcard hpwe]
    refine congrArg (withPubShares pwe) (funext fun msgA => funext fun msgB =>
      congrArg _ (funext fun rawCA => congrArg _ (funext fun rawCB => ?_)))
    let runCt (ct : BitString bBundle) : Game :=
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)) []).map Prod.fst
    change (PMF.uniformOfFintype (BitString bBundle)).bind runCt = _
    trans ((PMF.uniformOfFintype (BitString bBundle)).bind fun pad =>
      runCt (mkBundle msgA msgB + pad))
    · relabel_uniform ← (Equiv.addLeft (mkBundle msgA msgB)) with pad
    · rw [← map_ofList_uniformList hbBundle]
      simp only [runCt, saePkPlusRun, mkPkPlusView, pmf_norm, PMF.map, Function.comp_def]
  rw [hideal, ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [saePkPlusMid2Game, withPubShares, saePkPlusRun]
  peel_binds rA rB scaA scaB rawCA rawCB rawWrap
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, List.append_nil] using
    closeTo_drop_cache_entries (α := BitString bKck) w
      (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
      (saeConfirmCache_subsingleton _ _ rawCA rawCB) [] _ (hQ _)

/-- **Passive `SAE-PK+` Transcript Simulation Bound (DDH + Lazy ROM, RO-Pad Model):** in the
fixed-length deterministic RO-pad model (`ct := mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than
`Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures),
encrypting the bundle under `KEK` makes the entire unconstrained passive transcript computationally
indistinguishable from the password-, modifier-, and AP-key-independent ideal transcript
`saePkPlusPassiveIdealGame`, with advantage at most
`ddhAdvantage + 4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_passive_transcript_adv_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe : G} (hpwe : pwe ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe mkBundle A)
        (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A) ≤
      ddhAdvantage q pwe
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe mkBundle A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  let D := saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
    scA scB sampleWidth pwe mkBundle A
  let D₀ := saePkPlusDdhDistinguisherExact (bKck := bKck) (bKek := bKek) (w := w) p encG variant
    ctxSTA scA scB pwe mkBundle A
  have hddh : Game.advantage
      (ProbComp.eval (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
        variant ctxSTA scA scB pwe mkBundle A))
      (ProbComp.eval (ddhRandomExperiment q pwe D₀)) ≤
      ddhAdvantage q pwe D + 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) :=
    (advantage_ddhReal_ddhRandomExact_le pwe _ D D₀ _
      (eval_ddhReal_saePkPlusDdhDistinguisherExact p encG variant ctxSTA scA scB pwe mkBundle A)
      (advantage_saePkPlusDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe
        mkBundle A)).trans_eq (by ring)
  have h1 := saePkPlus_hop_drop_kdf (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
    scA scB hpwe hbKdf mkBundle A hQ
  have h2 := saePkPlus_hop_drop_wrap (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA
    scA scB pwe mkBundle A hQ
  have h3 := saePkPlus_hop_drop_confirm (bKck := bKck) (w := w) p variant ctxSTA scA scB
    hcard hpwe hbBundle mkBundle A hQ
  simp only [Experiment.advantage]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀),
    saePkPlusMid1Game (bKck := bKck) (bKek := bKek) (w := w) p variant ctxSTA scA scB pwe
      mkBundle A,
    saePkPlusMid2Game (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe mkBundle A]
    using [hddh, h1, h2, h3]

/-- **Passive Password / Modifier / AP-Key Indistinguishability of `SAE-PK+` (RO-Pad Model):**
in the fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather
than `Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic
signatures), distinguishing any two `(pwe₁, mkBundle₁)` and `(pwe₂, mkBundle₂)` from unconstrained
passive `SAE-PK+` transcripts reduces to approximate-PPT DDH plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek)`. -/
theorem saepkPlus_passive_offline_dict_pwInd_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle₁ mkBundle₂ : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe₁ mkBundle₁ A)
        (saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
          scA scB pwe₂ mkBundle₂ A) ≤
      ddhAdvantage q pwe₁
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe₁ mkBundle₁ A) +
        ddhAdvantage q pwe₂
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
            scA scB sampleWidth pwe₂ mkBundle₂ A) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)) := by
  have hb₁ := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    variant ctxSTA scA scB hcard sampleWidth h₁ hbKdf hbBundle mkBundle₁ A hQ
  have hb₂ := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    variant ctxSTA scA scB hcard sampleWidth h₂ hbKdf hbBundle mkBundle₂ A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A)]
    using [hb₁, hb₂]

/-- Passive offline dictionary recovery game against hardened `SAE-PK+`: draws a uniform secret
`d ← U(Dict)`, runs an honest unconstrained passive `SAE-PK+` session with
`(pweOf d, mkBundleOf d)`, and accepts iff `F` outputs `d`. -/
noncomputable def saePkPlusOfflineDictRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (pweOf : Dict → G)
    (mkBundleOf : Dict → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (F : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Dict) :
    Experiment := do
  let d ← ProbComp.uniform Dict
  saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA scA scB
    (pweOf d) (mkBundleOf d) fun view => do
      let guess ← F view
      return decide (guess = d)

/-- **Offline Dictionary-Attack Resistance of Hardened `SAE-PK+` (RO-Pad Model):** in the
fixed-length deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than
`Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic signatures),
unlike standard SAE-PK (which suffers offline modifier-dictionary recovery via
`saepk_offline_modifier_recovery_ge`), any `qMax`-query passive ROM attacker recovers a uniform
`(pw, modifier)` entry from `Dict` with probability at most `1 / |Dict|` plus the
dictionary-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek`. -/
theorem saepkPlus_offline_dict_recovery_le [Fact q.Prime] [Fintype G]
    {Dict : Type} [Fintype Dict] [Nonempty Dict] [DecidableEq Dict]
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (pweOf : Dict → G) (hpwe : ∀ d, pweOf d ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundleOf : Dict → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (F : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Dict)
    {qMax : ℕ} (hQ : ∀ v, (F v).IsQueryBounded qMax) :
    Experiment.succProbability
        (saePkPlusOfflineDictRecoveryGame (bKck := bKck) (bKek := bKek) (w := w) p encG variant
          ctxSTA scA scB pweOf mkBundleOf F) ≤
      (Fintype.card Dict : ℝ≥0)⁻¹ +
        (Fintype.card Dict : ℝ≥0)⁻¹ *
          ∑ d : Dict, ddhAdvantage q (pweOf d)
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
              scA scB sampleWidth (pweOf d) (mkBundleOf d) fun v => do
                let g ← F v; return decide (g = d)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) := by
  let test (d : Dict) (v : SAEPKPlusPassiveView q bConfirm bBundle G) :
      FunctionOracleComp Unit Bool := do
    let g ← F v
    return decide (g = d)
  have hQt : ∀ d v, (test d v).IsQueryBounded qMax := fun d v => by
    simpa only [test, Nat.add_zero] using (hQ v).bind fun g => .pure (decide (g = d)) 0
  let ddhAdv (d : Dict) : ℝ≥0 :=
    ddhAdvantage q (pweOf d)
      (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant ctxSTA
        scA scB sampleWidth (pweOf d) (mkBundleOf d) (test d))
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) + (qMax : ℝ≥0) / (q : ℝ≥0) +
    (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)
  let idealDict : Game :=
    (PMF.uniformOfFintype Dict).bind fun d =>
      ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB (test d))
  have hclose : CloseTo
      (ProbComp.eval (saePkPlusOfflineDictRecoveryGame (bKck := bKck) (bKek := bKek) (w := w) p
        encG variant ctxSTA scA scB pweOf mkBundleOf F))
      idealDict
      (((Fintype.card Dict : ℝ≥0)⁻¹ * ∑ d : Dict, ddhAdv d + c : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.tsum_uniformOfFintype_add ddhAdv c]
    simp only [saePkPlusOfflineDictRecoveryGame, idealDict, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Dict) fun d _ => ?_
    rw [Game.closeTo_iff_advantage_le]
    have hadv := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
      variant ctxSTA scA scB hcard sampleWidth (hpwe d) hbKdf hbBundle (mkBundleOf d)
      (test d) (hQt d)
    simpa only [ddhAdv, c, add_assoc] using hadv
  have hideal : Game.succProbability idealDict = (Fintype.card Dict : ℝ≥0)⁻¹ := by
    let guessDist : PMF Dict :=
      (ProbComp.eval (do
        let msgA ← ProbComp.uniform (CommitMsg q G)
        let msgB ← ProbComp.uniform (CommitMsg q G)
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let ct ← sampleBits bBundle
        let out ← ((F (mkPkPlusView p variant ctxSTA scA scB msgA msgB rawCA rawCB ct)).runState
          (roHandler w)).run []
        return out.1))
    have heq : idealDict =
        guessDist.bind fun guess =>
          (PMF.uniformOfFintype Dict).bind fun d =>
            (PMF.pure guess).map fun s' => decide (s' = d) := by
      simp only [idealDict, guessDist, saePkPlusPassiveIdealGame, mkPkPlusView, test,
        eval_sampleBits, ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
        ProbComp.eval_uniform, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
      pmf_swap with d msgA msgB rawCA rawCB ct
      rfl
    rw [heq]
    exact Game.succProbability_bind_uniformOfFintype_decide_eq guessDist PMF.pure
  have hstep :=
    Game.succProbability_le_add_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
  rw [hideal] at hstep
  exact hstep.trans_eq (by dsimp only [ddhAdv, c]; ring)

attribute [local fun_prop] isPPTOn_sampleModNat

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saePkPlusDdhDistinguisher` on encoded
DDH triples `(u, v, z) : G × G × G` using fair-coin `ProbComp.sampleModNat sampleWidth q`
(assuming only polytime group subtraction, framing, and bundle construction). -/
theorem isPPTOn_saePkPlusDdhDistinguisher (encZ : ZMod q ↪ List Bool) (sampleWidth : ℕ) (pwe : G)
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (mkBundle : CommitMsg q G → CommitMsg q G → BitString bBundle)
    (hmkBundle : ComputableInPolyTime (fun m : CommitMsg q G × CommitMsg q G => mkBundle m.1 m.2)
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) (encBitString bBundle))
    {A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encSAEPKPlusPassiveView encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG variant
        ctxSTA scA scB sampleWidth pwe mkBundle A t.1 t.2.1 t.2.2) := by
  have hrun : IsPPTOn
      (encProd (encSAEPKPlusPassiveView encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encProd encG (encProd encG encG))
      (encProd (encSAEPKPlusPassiveView encZ encG) (encMemoCache encBits encBits))
      (fun t => do
        let scaANat ← ProbComp.sampleModNat sampleWidth q
        let scaBNat ← ProbComp.sampleModNat sampleWidth q
        let scaA : ZMod q := (scaANat : ZMod q)
        let scaB : ZMod q := (scaBNat : ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let rawWrap ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, t.1 - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, t.2.1 - scaB • pwe⟩
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let kek : BitString bKek := BitString.ofList bKek (rawKdf.drop bKck)
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let ct : BitString bBundle := mkBundle msgA msgB + BitString.ofList bBundle rawWrap
        return (⟨⟨msgA, msgB, tags.1, tags.2⟩, ct⟩,
          (saeKdfQueryKey encG t.2.2 kdfCtx, rawKdf) ::
            (saePkWrapQueryKey kek inB, rawWrap) :: saeConfirmCache kck inA inB rawCA rawCB)) := by
    realize_ppt [saeKdfQueryKey, tagSaeKdf, saePkWrapQueryKey, tagSaePkWrap]
  exact (hprep.bind hrun).congr fun t => by
    simp only [saePkPlusDdhDistinguisher, pmf_norm, PMF.map, Function.comp_def]

end SAEPKPlusOfflineResistance

/-! ### Section 4: Concrete Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`, `qMax = 1`) -/

section Witnesses

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def decZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem decZ7_encZ7 (x : ZMod 7) : decZ7 (encZ7 x) = some x := by
  simp [encZ7, decZ7, x.val_lt]

private def pkParamsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := encZ7
  encodeShared := encZ7
  decode := decZ7
  decode_encode := decZ7_encZ7
  hashPWE _ _ := 1
  hashToPT _ _ _ := 1
  deriveMacScalar _ := 1

private def pkEncZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (encZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← decZ7_encZ7 x, ← decZ7_encZ7 y, h1])

private def pkKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def pkCtxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [],
    [0x01, 0x02, 0x03, 0x04, 0x05, 0x06], [0x10, 0x20, 0x30, 0x40, 0x50, 0x60], .sta⟩

private def pkSecA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def pkSecB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

private def pkTrivialWordSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def pkAlwaysTrueSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private def pkNonConstFpHash (ssid bs : List Byte) : List Bool :=
  match parsePrependLen bs with
  | some (s, r1) =>
    match parsePrependLen r1 with
    | some (m, r2) =>
      match parsePrependLen r2 with
      | some (k, []) =>
        if s == ssid && m == k then
          List.replicate 8 false ++ (bytesToBitsBE k).take 8 ++ List.replicate 8 false
        else List.replicate 16 true
      | _ => List.replicate 16 true
    | none => List.replicate 16 true
  | none => List.replicate 16 true

private theorem pkNonConstFpHash_self (ssid k : List Byte) :
    pkNonConstFpHash ssid (lvCat [ssid, k, k]) =
      List.replicate 8 false ++ (bytesToBitsBE k).take 8 ++ List.replicate 8 false := by
  have hlast : parsePrependLen (prependLen k) = some (k, []) := by
    simpa only [List.append_nil] using parsePrependLen_append k []
  simp only [pkNonConstFpHash, lvCat_cons, lvCat_nil, List.append_nil, parsePrependLen_append,
    hlast, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem pkTestBundleWrap_unwrap_wrap (b : SAEPKBundle) :
    (do
      let (m, r1) ← parsePrependLen
        (lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0])
      let (k, r2) ← parsePrependLen r1
      let (sigB, _) ← parsePrependLen r2
      some (⟨m, k, sigB.map fun x => x != 0⟩ : SAEPKBundle)) = some b := by
  have hdec : (b.keyAuth.map fun x => if x then (1 : Byte) else 0).map (fun x => x != 0) =
      b.keyAuth := by
    rw [List.map_map]
    have hfn : ((fun x : Byte => x != 0) ∘ fun x : Bool => if x then (1 : Byte) else 0) = id := by
      funext x
      cases x <;> decide
    simp [hfn]
  have hlast : parsePrependLen (prependLen (b.keyAuth.map fun x => if x then 1 else 0)) =
      some (b.keyAuth.map (fun x => if x then 1 else 0), []) := by
    simpa only [List.append_nil] using
      parsePrependLen_append (b.keyAuth.map fun x => if x then 1 else 0) []
  simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
    parsePrependLen_append, Option.bind_some, hlast, hdec]

private def pkTestBundleWrap : SAEPKWrap 4 SAEPKBundle where
  wrap _ b := lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0]
  unwrap _ c := do
    let (m, r1) ← parsePrependLen c
    let (k, r2) ← parsePrependLen r1
    let (sigB, _) ← parsePrependLen r2
    some ⟨m, k, sigB.map fun x => x != 0⟩
  unwrap_wrap _ := pkTestBundleWrap_unwrap_wrap

private def pkTestConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash := pkNonConstFpHash pkCtxSta.ssid
  sigScheme := pkTrivialWordSig
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkTestBundleWrap

private def pkAlwaysTrueConfig : SAEPKConfig 4 :=
  { pkTestConfig with sigScheme := pkAlwaysTrueSig }

private def pkTestFamily (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) : SAEPKHashFamily Unit 4 where
  setup _ := pure ()
  sec _ := 1
  fpBits _ := 8
  fpHash _ := pkNonConstFpHash pkCtxSta.ssid
  sigScheme := S
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap := pkTestBundleWrap
  keyGen_byteAligned := hba

private def pkProvSelf : ℕ → Unit → List Byte → ProbComp (List Byte) :=
  fun _ _ kAp => pure kAp

private theorem pkProvSelf_valid (S : WordSignatureScheme)
    (hba : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      (bitsToBytesBE? keys.1).isSome = true) :
    SAEPKProvisionValid (pkTestFamily S hba) pkCtxSta.ssid pkProvSelf := by
  intro n d _ keys _ kAp _ m hm
  simp only [pkProvSelf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  refine (saePkCheckFingerprint_eq_true_iff ..).mpr ⟨?_, ?_⟩
  · dsimp only [pkTestFamily]
    rw [pkNonConstFpHash_self]
    simp only [List.length_append, List.length_replicate, List.length_take]
    omega
  · dsimp only [pkTestFamily, saePkFingerprint, saePkExpectedFp]
    rw [pkNonConstFpHash_self]
    simp

/-- Positive evil-twin reduction witness with non-constant `pkNonConstFpHash` and `kAp`-dependent
provisioning `pkProvSelf`: concrete reduction RHS is strictly `< 1` (`0 < 1`) even when the
adversary proposes a distinct key `[0xbb] ≠ [0xaa]`, and `saepk_rom_fp_target_le` is `< 1`. -/
private example :
    let fam := pkTestFamily pkTrivialWordSig fun _ _ hk => by
      simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk; simp
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let E : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ _ _ _ => pure ⟨msgB, 1, ⟨fun _ => false, [0xbb], [], [0x42]⟩⟩
    let EP : SAEPKPlusEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ _ _ _ => pure ⟨msgB, 1, ⟨fun _ => false,
        pkTestBundleWrap.wrap kek ⟨[0x42], [0xbb], []⟩⟩⟩
    let F1 : FunctionOracleComp Unit (List Bool) :=
      ProbOracleComp.query ((), []) >>= fun _ => pure []
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
        kck kek msgA pkProvSelf E 1) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta kek msgA pkProvSelf E) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta kek pkProvSelf E) 1) ∧
    Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta kek msgA pkProvSelf E) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta kek pkProvSelf E) 1) < 1 ∧
    Experiment.succProbability (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta
        kck kek msgA pkProvSelf EP 1) ≤
      Experiment.succProbability (fam.sigScheme.eufCmaGame
        (saePkPlusEvilTwinToSigForger pkParamsZ7 fam pkCtxSta kek msgA pkProvSelf EP) 1) +
      Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkPlusEvilTwinToFpCollision fam pkCtxSta kek pkProvSelf EP) 1) ∧
    Game.succProbability (saePkRomFpTargetGame 12 1 4 (fun _ => false) F1) ≤
      ((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) ∧
    (((1 + 1 : ℕ) : ℝ≥0) / (2 ^ (8 * 1 + 4) : ℝ≥0) < 1) := by
  intro fam msgA msgB kck kek E EP F1
  have hQ1 : F1.IsQueryBounded 1 :=
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure [] 0
  have heuf0 : Experiment.succProbability (fam.sigScheme.eufCmaGame
      (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta kek msgA pkProvSelf E) 1) = 0 := by
    have h0 : ProbComp.eval (fam.sigScheme.eufCmaGame
        (saePkEvilTwinToSigForger pkParamsZ7 fam pkCtxSta kek msgA pkProvSelf E) 1) =
        PMF.pure false := by
      simp only [WordSignatureScheme.eufCmaGame, saePkEvilTwinToSigForger, saePkExtractSig, fam,
        pkTestFamily, pkTrivialWordSig, pkProvSelf, E, OracleComp.interpret_pure, StateT.run_pure,
        pmf_norm, bitsToBytesBE?_bytesToBitsBE, ProbOracleComp.sample_pure, pure_bind]
      congr 1; decide
    simp [Experiment.succProbability, h0, Game.succProbability]
  have hcol0 : Game.succProbability (collisionGameFor (fun m => ProbComp.eval (fam.setup m))
      (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
      saePkValidFpInput
      (saePkEvilTwinToFpCollision fam pkCtxSta kek pkProvSelf E) 1) = 0 := by
    have h0 : collisionGameFor (fun m => ProbComp.eval (fam.setup m))
        (fun d => saePkFullFpBitHash (fam.fpHash d) (fam.sec d) (fam.fpBits d))
        saePkValidFpInput
        (saePkEvilTwinToFpCollision fam pkCtxSta kek pkProvSelf E) 1 = PMF.pure false := by
      simp only [collisionGameFor, Game.withSetup, collisionExperiment, saePkEvilTwinToFpCollision,
        fam, pkTestFamily, pkTrivialWordSig, pkProvSelf, E, OracleComp.interpret_pure,
        StateT.run_pure, pmf_norm, bitsToBytesBE?_bytesToBitsBE, isCollisionFor,
        saePkFullFpBitHash_bytesToBitsBE, saePkValidFpInput_bytesToBitsBE, pkNonConstFpHash_self]
      congr 1
    simp [h0, Game.succProbability]
  exact ⟨
    succProbability_saePkEvilTwinGame_le pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta kck kek msgA
      pkProvSelf (pkProvSelf_valid _ _) E 1,
    by rw [heuf0, hcol0, add_zero]; norm_num,
    succProbability_saePkPlusEvilTwinGame_le pkParamsZ7 pkKeySchedule fam .saev3 pkCtxSta kck kek
      msgA pkProvSelf (pkProvSelf_valid _ _) EP 1,
    saepk_rom_fp_target_le (w := 12) (sec := 1) (fpBits := 4) (fun _ => false) F1 hQ1,
    by norm_num⟩

/-- Negative evil-twin witnesses: under `pkAlwaysTrueSig` (`verify := true`) with `kAp`-dependent
modifier provisioning `pkProvSelf`, 0-query evil twins win BOTH `saePkEvilTwinGame` and
`saePkPlusEvilTwinGame` with exact probability `1`; under `pkTrivialWordSig`, a 1-query replay
forger is rejected with exact probability `0`. -/
private example :
    let famTrue := pkTestFamily pkAlwaysTrueSig fun _ _ hk => by
      simp only [pkAlwaysTrueSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk; simp
    let famTriv := pkTestFamily pkTrivialWordSig fun _ _ hk => by
      simp only [pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk; simp
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let cAP := saeMakeConfirm pkParamsZ7 pkKeySchedule .saev3 pkCtxSta.peerCtx kck 1 msgB msgA
    let EWin : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ _ _ m => pure ⟨msgB, 1, ⟨cAP, [0xaa], [], m⟩⟩
    let EPWin : SAEPKPlusEvilTwinForger Unit 7 4 (ZMod 7) :=
      fun _ _ _ m => pure ⟨msgB, 1, ⟨cAP, pkTestBundleWrap.wrap kek ⟨m, [0xaa], []⟩⟩⟩
    let EReplay : SAEPKEvilTwinForger Unit 7 4 (ZMod 7) := fun _ _ _ m => do
      let sigMsg := saePkSigData pkParamsZ7 msgB msgA m [0xaa] pkCtxSta.peerMac pkCtxSta.ownMac
      let sig ← ProbOracleComp.query ((), sigMsg)
      return ⟨msgB, 1, ⟨cAP, [0xaa], sig, m⟩⟩
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
        kck kek msgA pkProvSelf EWin 1) = 1 ∧
    Experiment.succProbability (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3
        pkCtxSta kck kek msgA pkProvSelf EPWin 1) = 1 ∧
    Experiment.succProbability (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTriv .saev3 pkCtxSta
        kck kek msgA pkProvSelf EReplay 1) = 0 := by
  intro famTrue famTriv msgA msgB kck kek cAP EWin EPWin EReplay
  have h1 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
      kck kek msgA pkProvSelf EWin 1) = PMF.pure true := by
    simp [saePkEvilTwinGame, famTrue, pkTestFamily, pkAlwaysTrueSig, pkProvSelf, EWin,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, saePkStaVerify, saeVerifyConfirm,
      SAEPKHashFamily.configAt, cAP]
    congr 1
  have h2 : ProbComp.eval (saePkPlusEvilTwinGame pkParamsZ7 pkKeySchedule famTrue .saev3 pkCtxSta
      kck kek msgA pkProvSelf EPWin 1) = PMF.pure true := by
    simp [saePkPlusEvilTwinGame, famTrue, pkTestFamily, pkAlwaysTrueSig, pkProvSelf, EPWin,
      OracleComp.interpret_pure, StateT.run_pure, pmf_norm, saePkPlusStaVerify, saeVerifyConfirm,
      SAEPKHashFamily.configAt, pkTestBundleWrap.unwrap_wrap, cAP]
    congr 1
  have h3 : ProbComp.eval (saePkEvilTwinGame pkParamsZ7 pkKeySchedule famTriv .saev3 pkCtxSta
      kck kek msgA pkProvSelf EReplay 1) = PMF.pure false := by
    simp only [saePkEvilTwinGame, famTriv, pkTestFamily, pkTrivialWordSig, pkProvSelf, EReplay,
      OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, pmf_norm, bitsToBytesBE?_bytesToBitsBE]
    simp [StateT.run, SignatureScheme.signingOracleOn, pmf_norm]
  exact ⟨by simp [Experiment.succProbability, h1, Game.succProbability],
    by simp [Experiment.succProbability, h2, Game.succProbability],
    by simp [Experiment.succProbability, h3, Game.succProbability]⟩

/-- Positive and negative offline modifier-dictionary recovery witnesses on `ZMod 7`:
`pkTrivialWordSig` achieves probability `1` recovery via `saepk_offline_modifier_recovery_ge` on
`Fin 4`, while the colliding verifier `pkAlwaysTrueSig` drops recovery probability to `1 / 2 < 1`
on `Fin 2`. -/
private example :
    let msgA := commit (1 : ZMod 7) pkSecA
    let msgB := commit (1 : ZMod 7) pkSecB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let modOf4 : Fin 4 → List Byte := fun i => [⟨i.val, by omega⟩]
    let dict4 : List (Fin 4) := [0, 1, 2, 3]
    let modOf2 : Fin 2 → List Byte := fun i => [⟨i.val + 1, by omega⟩]
    let dict2 : List (Fin 2) := [0, 1]
    Game.succProbability (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule pkTestConfig
        .saev3 pkCtxSta (fun _ => pkCtxSta.password) (fun _ => kck) (fun _ => kek) 1 msgA msgB
        modOf4 dict4 1) = 1 ∧
    Game.succProbability (saePkOfflineModifierRecoveryGame pkParamsZ7 pkKeySchedule
        pkAlwaysTrueConfig .saev3 pkCtxSta (fun _ => pkCtxSta.password) (fun _ => kck)
        (fun _ => kek) 1 msgA msgB modOf2 dict2 1) = (2 : ℝ≥0)⁻¹ := by
  intro msgA msgB kck kek modOf4 dict4 modOf2 dict2
  have hcover4 : ∀ d : Fin 4, d ∈ dict4 := by intro d; fin_cases d <;> decide
  have hinj4 : Function.Injective modOf4 := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp [modOf4] at h)
  have hba : ∀ keys ∈ (ProbComp.eval (pkTestConfig.sigScheme.keyGen 1)).support,
      (bitsToBytesBE? keys.1).isSome = true := by
    intro keys hk
    simp only [pkTestConfig, pkTrivialWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst hk; simp
  have heuf0 (d : Fin 4) : Experiment.succProbability (pkTestConfig.sigScheme.eufCmaGame
      (saePkOfflineFalseMatchForger pkParamsZ7 pkTestConfig pkCtxSta msgA msgB modOf4 dict4
        (fun _ L => L) d) 1) = 0 := by
    have h0 : ProbComp.eval (pkTestConfig.sigScheme.eufCmaGame
        (saePkOfflineFalseMatchForger pkParamsZ7 pkTestConfig pkCtxSta msgA msgB modOf4 dict4
          (fun _ L => L) d) 1) = PMF.pure false := by
      fin_cases d <;>
        (simp only [WordSignatureScheme.eufCmaGame, saePkOfflineFalseMatchForger, pkTestConfig,
          pkTrivialWordSig, bind_map_left, OracleComp.interpret_bind,
          ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
          StateT.run_pure, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          pmf_norm, bitsToBytesBE?_bytesToBitsBE];
         simp only [StateT.run, SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, dict4,
          modOf4, saePkOfflineFindSig, List.take_length, List.contains_eq_mem, List.mem_singleton,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue];
         congr 1; decide)
    simp [Experiment.succProbability, h0, Game.succProbability]
  have hge := saepk_offline_modifier_recovery_ge pkParamsZ7 pkKeySchedule pkTestConfig .saev3
    pkCtxSta (fun _ => pkCtxSta.password) (fun _ => kck) (fun _ => kek) 1 msgA msgB modOf4 dict4
    (fun _ L => L) 1 hcover4 hinj4 hba (fun _ _ msg sig hsig => by
      simp only [pkTestConfig, pkTrivialWordSig, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hsig
      subst hsig; exact le_rfl)
  simp only [heuf0, Finset.sum_const_zero, mul_zero, tsub_zero] at hge
  refine ⟨le_antisymm (Game.succProbability_le_one _) hge, ENNReal.coe_injective ?_⟩
  simp only [Game.coe_succProbability_ennreal, saePkOfflineModifierRecoveryGame,
    pkAlwaysTrueConfig, pkTestConfig, pkAlwaysTrueSig, saePkApConfirm, saePkOfflineDictSearch,
    saePkOfflineModifierTest, dict2, List.find?, pmf_norm, PMF.bind_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, Fin.sum_univ_two, Fin.isValue,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  simp

/-- Positive `SAE-PK+` passive offline dictionary recovery witness on `ZMod 7`, `Fin 4`: the bound
from `saepkPlus_offline_dict_recovery_le` is strictly `< 1`. -/
private example :
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    let mkBundleOf : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let F1 : SAEPKPlusPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure 0
    Experiment.succProbability
        (saePkPlusOfflineDictRecoveryGame (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
          .saev3 pkCtxSta 1 1 pweOf mkBundleOf F1) ≤
      (4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    ((4 : ℝ≥0)⁻¹ + 4 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + (1 : ℝ≥0) / (7 : ℝ≥0) +
        (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 4 : ℝ≥0) < 1) := by
  intro pweOf mkBundleOf F1
  have hpwe : ∀ d : Fin 4, pweOf d ≠ 0 := by intro d; fin_cases d <;> decide
  have hQ1 : ∀ v, (F1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure 0 0
  have hddh (d : Fin 4) : ddhAdvantage 7 (pweOf d)
      (saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits .saev3
        pkCtxSta 1 1 8 (pweOf d) (mkBundleOf d) fun v => do
          let g ← F1 v; return decide (g = d)) = 0 := by
    have hfd : (fun v : SAEPKPlusPassiveView 7 4 4 (ZMod 7) =>
        F1 v >>= fun g => pure (decide (g = d))) =
        fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure (decide ((0 : Fin 4) = d)) := by
      funext _; simp [F1]
    rw [hfd]
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saePkPlusDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hsec := saepkPlus_offline_dict_recovery_le (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7
    pkEncZ7Bits .saev3 pkCtxSta 1 1 (ZMod.card 7) 8 pweOf hpwe (by decide) (by decide)
    mkBundleOf F1 hQ1
  simp only [hddh, Finset.sum_const_zero, mul_zero, add_zero, Fintype.card_fin] at hsec
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_ofNat] using hsec, by norm_num⟩

/-- Checked concrete `IsPPTOn` witness on odd prime `ZMod 7` (`sampleWidth = 8`), proving
non-vacuity of `isPPTOn_saePkPlusDdhDistinguisher`. -/
private example :
    let mkB : CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ => fun _ => false
    let A0 : SAEPKPlusPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    IsPPTOn (encProd pkEncZ7Bits (encProd pkEncZ7Bits pkEncZ7Bits)) encBool
      (fun t => saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
        .saev3 pkCtxSta 1 1 8 (1 : ZMod 7) mkB A0 t.1 t.2.1 t.2.2) := by
  intro mkB A0
  exact isPPTOn_saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) pkParamsZ7 pkEncZ7Bits
    .saev3 pkCtxSta 1 1 pkEncZ7Bits 8 (1 : ZMod 7)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    mkB (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.const false).isOraclePPTOn

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
