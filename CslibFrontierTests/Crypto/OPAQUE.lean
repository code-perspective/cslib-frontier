/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE
import Mathlib.Tactic.NormNum.Prime

/-!
# RFC 9807 OPAQUE aPAKE, Defensive Security, and UC `fapake` Bridge Tests

Concrete positive and negative/boundary witnesses over the prime-order group `ZMod 7` (`g = 1`)
with a compressing fixed-length tag (`Tag7 = ZMod 7`, `|Tag7| = |Key| = 7 < 7^5 =
|Key × Nonce × CleartextCredentials|`) and transcript-dependent KDF/MACs covering every layer of
`CslibFrontier.Crypto.Protocols.PAKE.OPAQUE`:

1. **Salted authenticated envelope (`Envelope.lean`):** exact round-trip recovery, fixed-tag
   tampering rejection (`recoverEnvelope_eq_none_iff`) on a compressing MAC, and a
   negative MAC-collision witness where fixed-tag recovery succeeds on tampered credentials and on
   a wrong `randomizedPwd`.
2. **RFC 9497 OPRF + OPAQUE-3DH registration and login (`Protocol.lean`):** concrete honest
   registration, end-to-end session-key and export-key agreement, forged-`clientMac` rejection in
   `serverFinish`, positive wrong-password abort (`generateKE3_wrong_password_aborts_of_noCollision`
   including a run reaching `authClientFinalize`), negative witnesses refuting global `hSMac` on a
   transcript-dependent `|Key| = |Tag|` MAC and showing a colliding `serverMac` lets `generateKE3`
   succeed on a wrong password, and positive/negative `offlineVerifyRecord` witnesses.
3. **Pre-compromise and idealized offline-oracle security (`Security.lean`):** concrete `KE1`
   password hiding, multi-user `cross_user_compromise_isolation` on `ZMod 7`, positive
   idealized offline-oracle bounds (`≤ 1 / 4` and `≤ 2 / 4`) on a compressing tag under
   `Set.InjOn`, and a negative witness where two colliding passwords in `D` let a 1-query adversary
   achieve hit probability `1 > 1 / 2`.
4. **UC `fapake` bridge (`UCBridge.lean`):** concrete `oprfH1 pw = 0` registration rejection,
   real-key honest registered agreement paired with `fapake`'s matching-key output shape,
   wrong-password abort (`opaqueUC_mismatch_aborts_matches_fapake_of_noCollision`) on a
   transcript-dependent `|Key| = |Tag|` MAC, tampered-`KE2` abort, positive/negative `stealRecord`
   witnesses after `compromiseFile` (returning `some ⟨record, oprfKey⟩` for the compromised user
   and `none` for an uncompromised user), cross-user compromise isolation, and write-once
   single-online-attempt terminalization.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OPAQUE

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.PAKE.OPAQUE
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Probability
open scoped ENNReal

private local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private abbrev Mask7 := Fin 3 → ZMod 7
private abbrev Tag7 := ZMod 7

private def unitOfZMod7 (x : ZMod 7) : (ZMod 7)ˣ :=
  if hx : x = 0 then 1 else Units.mk0 x hx

private def unit3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
private def unit5 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
private def unit2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
private def unit4 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

/-- Compressing `EnvelopeParams` over `ZMod 7` (`|Tag7| = 7 < 7^5 =
|Key × Nonce × CleartextCredentials|`) with nonce-dependent `deriveClientSk`. -/
private def ep7 : EnvelopeParams 7 (ZMod 7) (ZMod 7) (ZMod 7) Tag7 (ZMod 7) where
  generator := 1
  encodePk := id
  deriveAuthKey rpwd n := rpwd + n
  deriveExportKey rpwd n := 2 * rpwd + n
  deriveMaskingKey rpwd := 3 * rpwd
  deriveClientSk rpwd n := unitOfZMod7 (rpwd + n)
  mac ak n c :=
    ak + 2 * n + 3 * c.serverPublicKey + 4 * c.serverIdentity + 5 * c.clientIdentity

private def encodeMasked7 (pk : ZMod 7) (env : Envelope (ZMod 7) Tag7) : Mask7 :=
  ![pk, env.envelopeNonce, env.authTag]

private def decodeMasked7 (m : Mask7) : Option (ZMod 7 × Envelope (ZMod 7) Tag7) :=
  some (m 0, { envelopeNonce := m 1, authTag := m 2 })

private theorem decodeMasked7_encodeMasked7 (pk : ZMod 7) (env : Envelope (ZMod 7) Tag7) :
    decodeMasked7 (encodeMasked7 pk env) = some (pk, env) := by
  rcases env with ⟨n, t⟩
  rfl

/-- Standalone RFC 9807 `OPAQUEParams` over `G = ZMod 7` with compressing, transcript-dependent
`deriveKeys`, `serverMacFn`, and `clientMacFn` (`|Key| = |Tag7| = 7`). -/
private def params7 :
    OPAQUEParams 7 (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  envelope := ep7
  oprfH1 := id
  oprfH2 _ u := u
  stretch := id
  extractRandomizedPwd x _ := x
  deriveOprfKey seed cid := if seed + cid = 0 then 1 else seed + cid
  deriveMaskingPad mk mn := ![mk + mn, mk + 2 * mn, 2 * mk + mn]
  encodeMasked := encodeMasked7
  decodeMasked := decodeMasked7
  decodeMasked_encodeMasked := decodeMasked7_encodeMasked7
  context := 0
  deriveKeys dh1 dh2 dh3 t :=
    { km2 := dh1 + 2 * dh2 + 3 * dh3 + t.serverNonce
      km3 := dh1 + dh2 + 2 * dh3 + t.ke1.authRequest.clientNonce
      sessionKey := dh1 + dh2 + dh3 + t.serverNonce }
  serverMacFn k t := k + t.serverNonce + 2 * t.ke1.authRequest.clientNonce
  clientMacFn k t sMac := k + t.serverNonce + 2 * sMac

private def setup7 : ServerSetup 7 (ZMod 7) where
  serverPrivateKey := unit3
  oprfSeed := 2

/-! ### 1. Salted authenticated envelope round-trip, tampering, and MAC-collision witnesses -/

/-- Exact round-trip recovery of `createEnvelope` on compressing `ep7`. -/
private example :
    let out := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) (5 : ZMod 7)
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 2) =
      some {
        clientPrivateKey := unit2
        cleartextCredentials := createCleartextCredentials id 3 2 (some 1) (some 2)
        exportKey := (6 : ZMod 7)
      } := by
  simp only [recoverEnvelope_createEnvelope]
  have hsk : ep7.deriveClientSk (4 : ZMod 7) (5 : ZMod 7) = unit2 := by
    apply Units.ext
    decide
  simp only [Option.some.injEq, EnvelopeRecovery.mk.injEq, hsk, true_and]
  refine ⟨?_, by decide⟩
  have hpk : unit2 • ep7.generator = (2 : ZMod 7) := by decide
  rw [hpk]
  rfl

/-- Positive witness on compressing `ep7`: tampering with `serverPk`, `authTag`, `envelopeNonce`,
`serverIdentity`, `clientIdentity`, or `randomizedPwd` aborts via `recoverEnvelope_eq_none_iff`
whenever the recomputed tag differs. -/
private example :
    let out := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) (5 : ZMod 7)
    recoverEnvelope ep7 (4 : ZMod 7) (5 : ZMod 7) out.envelope (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7)
      { out.envelope with authTag := (1 : ZMod 7) } (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7)
      { out.envelope with envelopeNonce := (6 : ZMod 7) } (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 6) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 6) = none ∧
    recoverEnvelope ep7 (5 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (recoverEnvelope_eq_none_iff ..).mpr (by decide)

/-- Negative witness for `Envelope.lean`: on compressing `ep7`, a concrete `ep7.mac` collision
allows fixed-tag `recoverEnvelope` to succeed (`isSome`) both on tampered credentials
(`serverPk' = 5, serverId' = some 3`) and on a wrong `randomizedPwd' = 2 ≠ 4` (with `clientId? =
none`, keeping `serverPk`, `serverId?`, and the entire envelope fixed). -/
private example :
    let out₁ := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) (5 : ZMod 7)
    let out₂ := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) none (5 : ZMod 7)
    (recoverEnvelope ep7 (4 : ZMod 7) (5 : ZMod 7) out₁.envelope (some 3) (some 2)).isSome ∧
    (recoverEnvelope ep7 (2 : ZMod 7) (3 : ZMod 7) out₂.envelope (some 1) none).isSome := by
  intro out₁ out₂
  constructor <;>
    exact Option.isSome_iff_ne_none.mpr ((recoverEnvelope_eq_none_iff ..).not.mpr (by decide))

/-! ### 2. RFC 9497 OPRF + OPAQUE-3DH registration, key agreement, and wrong-password witnesses -/

/-- Honest registration consumes RFC 9497 `OPRF` and matches `idealRegistrationOutput`. -/
private example :
    (do
      let req ← createRegistrationRequest params7 (2 : ZMod 7) unit5
      let resp ← createRegistrationResponse params7 req (setup7.serverPublicKey 1)
        (1 : ZMod 7) setup7.oprfSeed
      finalizeRegistrationRequest params7 (2 : ZMod 7) unit5 resp (some 1) (some 2) (4 : ZMod 7)) =
      some (idealRegistrationOutput params7 (3 : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
        (some 1) (some 2) (4 : ZMod 7)) := by
  exact finalizeRegistration_eq_some params7 2 unit5 (setup7.serverPublicKey 1) 1 setup7.oprfSeed
    (some 1) (some 2) 4 (by decide) (by decide) (by decide)

/-- End-to-end honest OPAQUE-3DH run yields matching `sessionKey` and `exportKey`, and
`serverFinish` rejects a forged `clientMac`. -/
private example :
    ∃ (regOut : RegistrationOutput (ZMod 7) (ZMod 7) (ZMod 7) Tag7)
      (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7)
      (clientOut : ClientFinishOutput (ZMod 7) Tag7),
      generateKE1 params7 2 unit5 1 unit2 = some ke1Res ∧
      generateKE2 params7 (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res ∧
      generateKE3 params7 ke1Res.state (some 2) (some 1) ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some clientOut.sessionKey ∧
      serverFinish ke2Res.state ⟨clientOut.ke3.clientMac + 1⟩ = none ∧
      clientOut.exportKey = regOut.exportKey := by
  obtain ⟨regOut, ke1Res, ke2Res, clientOut, _, hke1, hke2, hke3, hfin, hexp⟩ :=
    opaque_honest_key_agreement params7 setup7 2 1 (some 1) (some 2)
      unit5 unit5 unit2 unit4 4 2 1 3 (by decide) (by decide) (by decide)
  refine ⟨regOut, ke1Res, ke2Res, clientOut, hke1, hke2, hke3, hfin, ?_, hexp⟩
  have hcm := (serverFinish_eq_some_iff ke2Res.state clientOut.ke3 clientOut.sessionKey).mp hfin
  rw [serverFinish_eq_none_iff, ← hcm.1]
  intro heq
  have h10 : (1 : ZMod 7) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
  exact absurd h10 (by decide)

/-- Positive witness on transcript-dependent `|Key| = |Tag7| = 7` `params7`: wrong-password login
(`pw' = 3 ≠ 2`) aborts inside `generateKE3` via
`generateKE3_wrong_password_aborts_of_noCollision`. -/
private example :
    let regOut := idealRegistrationOutput params7 (params7.deriveOprfKey setup7.oprfSeed 1) 2
      (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 params7 3 unit5 1 unit2 = some ke1Res →
      generateKE2 params7 (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      generateKE3 params7 ke1Res.state (some 2) (some 1) ke2Res.ke2 = none :=
  generateKE3_wrong_password_aborts_of_noCollision params7 setup7 2 3 1 (some 1) (some 2)
    4 2 1 3 unit5 unit2 unit4 (by
      intro serverPk' env' rec hdec _ hrec
      simp only [params7, ep7, decodeMasked7, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      rw [recoverEnvelope_eq_some_iff] at hrec
      exact absurd hrec.1 (by decide))

/-- Positive witness exercising the full 3DH `authClientFinalize` branch of
`generateKE3_wrong_password_aborts_of_noCollision` on a transcript-dependent `|Key| = |Tag7| = 7`
MAC: even when `recoverEnvelope` succeeds on the unmasked wrong-password envelope, distinct
`deriveClientSk`, `km2`, and `serverMac` still force `generateKE3 = none`. -/
private example :
    let pOpen : OPAQUEParams 7 (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) :=
      { params7 with
        envelope := { ep7 with mac := fun _ _ _ => 0 }
        deriveMaskingPad := fun mk mn => ![mk + mn, mk + 2 * mn, mn] }
    let regOut := idealRegistrationOutput pOpen (pOpen.deriveOprfKey setup7.oprfSeed 1) 2
      (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 pOpen 3 unit5 1 unit2 = some ke1Res →
      generateKE2 pOpen (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      generateKE3 pOpen ke1Res.state (some 2) (some 1) ke2Res.ke2 = none := by
  intro pOpen
  refine generateKE3_wrong_password_aborts_of_noCollision pOpen setup7 2 3 1 (some 1) (some 2)
    4 2 1 3 unit5 unit2 unit4 ?_
  intro serverPk' env' rec hdec _ hrec
  simp only [pOpen, params7, decodeMasked7, Option.some.injEq, Prod.mk.injEq] at hdec
  rcases hdec with ⟨rfl, rfl⟩
  have hrecEq := ((recoverEnvelope_eq_some_iff ..).mp hrec).2
  subst hrecEq
  refine ⟨by
      intro h
      have hv := congrArg Units.val h
      exact absurd hv (by decide),
    fun _ => by decide,
    fun _ => by decide⟩

/-- Negative witnesses for `generateKE3_wrong_password_aborts_of_noCollision`:
(1) the old global `hSMac` hypothesis is strictly `False` on transcript-dependent `|Key| = |Tag7|`
`params7`; (2) when both the envelope MAC and `serverMacFn` collide on the wrong-password
execution, `generateKE3` returns `some _` (showing `WrongPasswordNoCollision` is sharp). -/
private example :
    (¬ ∀ k₁ k₂ t₁ t₂, k₁ ≠ k₂ → params7.serverMacFn k₁ t₁ ≠ params7.serverMacFn k₂ t₂) ∧
    let pColl : OPAQUEParams 7 (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) :=
      { params7 with
        envelope := { ep7 with mac := fun _ _ _ => 0 }
        deriveMaskingPad := fun mk mn => ![mk + mn, mk + 2 * mn, mn]
        serverMacFn := fun _ t => t.serverNonce }
    let regOut := idealRegistrationOutput pColl (pColl.deriveOprfKey setup7.oprfSeed 1) 2
      (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∃ (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7)
      (clientOut : ClientFinishOutput (ZMod 7) Tag7),
      generateKE1 pColl 3 unit5 1 unit2 = some ke1Res ∧
      generateKE2 pColl (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res ∧
      generateKE3 pColl ke1Res.state (some 2) (some 1) ke2Res.ke2 = some clientOut := by
  constructor
  · intro hSMac
    let t₀ : AKETranscript (ZMod 7) (ZMod 7) Mask7 (ZMod 7) :=
      ⟨0, 0, ⟨⟨0⟩, ⟨0, 0⟩⟩, 0, ⟨0, 0, 0⟩, 1, 0⟩
    let t₁ : AKETranscript (ZMod 7) (ZMod 7) Mask7 (ZMod 7) := { t₀ with serverNonce := 0 }
    exact hSMac 0 1 t₀ t₁ (by decide) (by decide)
  · intro pColl regOut
    have h1 : (generateKE1 pColl 3 unit5 1 unit2).isSome := by
      rw [Option.isSome_iff_ne_none, ne_eq, generateKE1_eq_none_iff]
      decide
    obtain ⟨ke1Res, hke1⟩ := Option.isSome_iff_exists.mp h1
    have h2 : (generateKE2 pColl (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4).isSome := by
      rw [Option.isSome_iff_ne_none, ne_eq, generateKE2_eq_none_iff]
      have hke1' := hke1
      simp only [generateKE1, RFC9497.blind, show pColl.oprfH1 3 ≠ 0 by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq] at hke1'
      subst hke1'
      decide
    obtain ⟨ke2Res, hke2⟩ := Option.isSome_iff_exists.mp h2
    have h3 : (generateKE3 pColl ke1Res.state (some 2) (some 1) ke2Res.ke2).isSome := by
      have hke1' := hke1
      simp only [generateKE1, RFC9497.blind, show pColl.oprfH1 3 ≠ 0 by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq] at hke1'
      subst hke1'
      have hke2' := hke2
      simp only [generateKE2, RFC9497.blindEvaluate] at hke2'
      split_ifs at hke2' <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hke2'
      subst hke2'
      decide
    obtain ⟨clientOut, hke3⟩ := Option.isSome_iff_exists.mp h3
    exact ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3⟩

/-- `offlineVerifyRecord` on compressing `params7`: accepts registered `pw = 2`, rejects
non-colliding wrong password `3` via `offlineVerifyRecord_eq_false_of_expectedTag_ne`, and accepts
colliding wrong password `3 ≠ 6` when `clientId? = none, envNonce = 5`. -/
private example :
    let regOut := idealRegistrationOutput params7 (3 : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
      (some 1) (some 2) (4 : ZMod 7)
    let regColl := idealRegistrationOutput params7 (3 : ZMod 7) (6 : ZMod 7) (3 : ZMod 7)
      (some 1) none (5 : ZMod 7)
    offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2) 2 = true ∧
    offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2) 3 = false ∧
    offlineVerifyRecord params7 3 3 regColl.record (some 1) none 3 = true := by
  refine ⟨offlineVerifyRecord_honest_eq_true params7 3 2 3 (some 1) (some 2) 4 (by decide), ?_, ?_⟩
  · exact offlineVerifyRecord_eq_false_of_expectedTag_ne params7 3 2 3 3 (some 1) (some 2) 4
      (by decide)
  · exact (offlineVerifyRecord_honest_eq_true_iff params7 3 6 3 3 (some 1) none 5).mpr
      ⟨by decide, by decide⟩

/-! ### 3. Pre-compromise password hiding, cross-user isolation, and offline dictionary witnesses -/

/-- `KE1` distributions for distinct passwords `2` and `3` are identically distributed. -/
private example :
    ke1Law params7 (2 : ZMod 7) = ke1Law params7 (3 : ZMod 7) :=
  ke1Law_distrib_eq_of_ne_zero params7 (fun y => ⟨y, by simp [params7, ep7]⟩)
    (by decide) (by decide)

/-- Multi-user cross-user compromise isolation on `ZMod 7`: compromising `{0, 2}` leaves user
`1 ∉ {0, 2}`'s `(oprfKey, envNonce)` and derived `RegistrationRecord` independent and fresh. -/
private example :
    let S : Finset (ZMod 7) := {0, 2}
    let viewFn : ({u : ZMod 7 // u ∈ S} → UserSecrets 7 (ZMod 7)) →
        List (ZMod 7 × UserSecrets 7 (ZMod 7)) := fun g =>
      [(0, g ⟨0, by simp [S]⟩), (2, g ⟨2, by simp [S]⟩)]
    (PMF.uniformOfFintype (ZMod 7 → UserSecrets 7 (ZMod 7))).map (fun f =>
        let s₂ := f 1
        let reg₂ := idealRegistrationOutput params7 (s₂.oprfKey : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
          (some 1) (some 2) s₂.envNonce
        (viewFn (fun u => f u.val), s₂, reg₂.record)) =
      ((PMF.uniformOfFintype ({u : ZMod 7 // u ∈ S} → UserSecrets 7 (ZMod 7))).map
          viewFn).bind fun view =>
        (PMF.uniformOfFintype (UserSecrets 7 (ZMod 7))).map fun s₂ =>
          let reg₂ := idealRegistrationOutput params7 (s₂.oprfKey : ZMod 7) (2 : ZMod 7)
            (3 : ZMod 7) (some 1) (some 2) s₂.envNonce
          (view, s₂, reg₂.record) := by
  intro S viewFn
  have hnotmem : (1 : ZMod 7) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  exact cross_user_compromise_isolation params7 (3 : ZMod 7) (some 1) (fun _ => some 2) (fun _ => 2)
    S hnotmem viewFn

/-- Positive witness on compressing `Tag7 = ZMod 7` (`|Tag7| = 7 < 7^5 =
|Key × Nonce × CleartextCredentials|`): for a 4-password collision-free dictionary `D`, any 1-query
adaptive offline adversary hits with probability `≤ 1 / 4 < 1`. -/
private example (A : ProbOracleComp (offlineSpec (ZMod 7)) PUnit) (hQ : A.IsQueryBounded 1) :
    let D : Finset (ZMod 7) := {1, 2, 3, 4}
    have hD : D.Nonempty := ⟨1, by simp [D]⟩
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput params7 (3 : ZMod 7) pw (3 : ZMod 7)
        (some 1) (some 2) (4 : ZMod 7)
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2)))
        A false).map Prod.snd) true ≤ (1 : ℝ≥0∞) / 4 := by
  intro D hD
  have hcard : (D.card : ℝ≥0∞) = 4 := by
    have hc : D.card = 4 := by decide
    simp [hc]
  have hle := opaque_idealOfflineOracle_dictionary_bound params7 (3 : ZMod 7) (3 : ZMod 7)
    (some 1) (some 2) (4 : ZMod 7) D hD
    (fun pw₁ _ pw₂ _ heq => by
      simp only [expectedEnvelopeTag, params7, ep7, OPAQUEParams.deriveRandomizedPwd,
        createCleartextCredentials_serverPublicKey, createCleartextCredentials_serverIdentity,
        createCleartextCredentials_clientIdentity, Option.getD_some, id_eq, smul_eq_mul] at heq
      have h3 : (3 : ZMod 7) * pw₁ = 3 * pw₂ := by
        linear_combination heq
      exact mul_left_cancel₀ (show (3 : ZMod 7) ≠ 0 by decide) h3)
    A hQ
  simpa [hcard] using hle

/-- Positive witness on compressing `Tag7 = ZMod 7` for `opaque_idealOfflineOracle_recovery_bound`
on a 4-password dictionary `D` (including `0` where `oprfH1 0 = 0`): any 1-query adaptive adversary
recovers `pw` with probability `≤ 2 / 4 < 1`. -/
private example (A : ProbOracleComp (offlineSpec (ZMod 7)) (ZMod 7)) (hQ : A.IsQueryBounded 1) :
    let D : Finset (ZMod 7) := {0, 1, 2, 3}
    have hD : D.Nonempty := ⟨0, by simp [D]⟩
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput params7 (3 : ZMod 7) pw (3 : ZMod 7)
        (some 1) (some 2) (4 : ZMod 7)
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2)))
        A false).map fun r => r.2 || decide (r.1 = pw)) true ≤ (2 : ℝ≥0∞) / 4 := by
  intro D hD
  have hcard : (D.card : ℝ≥0∞) = 4 := by
    have hc : D.card = 4 := by decide
    simp [hc]
  have hle := opaque_idealOfflineOracle_recovery_bound params7 (3 : ZMod 7) (3 : ZMod 7)
    (some 1) (some 2) (4 : ZMod 7) D hD
    (fun pw₁ _ pw₂ _ heq => by
      simp only [expectedEnvelopeTag, params7, ep7, OPAQUEParams.deriveRandomizedPwd,
        createCleartextCredentials_serverPublicKey, createCleartextCredentials_serverIdentity,
        createCleartextCredentials_clientIdentity, Option.getD_some, id_eq, smul_eq_mul] at heq
      have h3 : (3 : ZMod 7) * pw₁ = 3 * pw₂ := by
        linear_combination heq
      exact mul_left_cancel₀ (show (3 : ZMod 7) ≠ 0 by decide) h3)
    A hQ
  simpa [hcard] using hle

/-- Negative witness for `opaque_idealOfflineOracle_dictionary_bound`: when two passwords in
`D = {3, 6}` share the same `expectedEnvelopeTag` (with `clientId? = none, envNonce = 5` on
compressing `params7`), a 1-query adversary achieves hit probability `1 > 1 / 2 = 1 / |D|`. -/
private example :
    let D : Finset (ZMod 7) := {3, 6}
    have hD : D.Nonempty := ⟨3, by simp [D]⟩
    let A : ProbOracleComp (offlineSpec (ZMod 7)) Bool := ProbOracleComp.query (3 : ZMod 7)
    A.IsQueryBounded 1 ∧
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput params7 (3 : ZMod 7) pw (3 : ZMod 7)
        (some 1) none (5 : ZMod 7)
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord params7 3 3 regOut.record (some 1) none))
        A false).map Prod.snd) true = 1 ∧
    (1 : ℝ≥0∞) / (D.card : ℝ≥0∞) < 1 := by
  intro D hD A
  have hQ : A.IsQueryBounded 1 :=
    OracleComp.IsCostBounded.liftBind (Sum.inr (3 : ZMod 7)) Pure.pure 0 (fun b => .pure b 0)
  have hhit (pw : ZMod 7) (hpw : pw ∈ D) :
      offlineVerifyRecord params7 3 3
        (idealRegistrationOutput params7 3 pw 3 (some 1) none 5).record (some 1) none 3 = true := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpw
    rcases hpw with rfl | rfl <;>
      exact (offlineVerifyRecord_honest_eq_true_iff ..).mpr ⟨by decide, by decide⟩
  have hprob : ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput params7 (3 : ZMod 7) pw (3 : ZMod 7)
        (some 1) none (5 : ZMod 7)
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord params7 3 3 regOut.record (some 1) none))
        A false).map Prod.snd) true = 1 := by
    rw [PMF.bind_apply]
    have hcongr : ∀ pw, PMF.uniformOfFinset D hD pw *
        ((ProbOracleComp.runWith
          (offlineOracle (offlineVerifyRecord params7 3 3
            (idealRegistrationOutput params7 3 pw 3 (some 1) none 5).record (some 1) none))
          A false).map Prod.snd) true = PMF.uniformOfFinset D hD pw := fun pw => by
      by_cases hmem : pw ∈ D
      · simp [A, ProbOracleComp.runWith_query, offlineOracle, hhit pw hmem]
      · simp [PMF.uniformOfFinset_apply, hmem]
    simp_rw [hcongr]
    exact PMF.tsum_coe _
  have hcard : D.card = 2 := by decide
  refine ⟨hQ, hprob, ?_⟩
  rw [hcard]
  norm_num

/-! ### 4. Pull-based UC `opaqueUCProtocol` and `fapake` bridge witnesses -/

private def pwCode7 : List Bool → ZMod 7
  | [] => 0
  | [false, false] => 1
  | [false, true] => 2
  | [true, false] => 3
  | [true, true] => 4
  | _ => 5

private def paramsUC7 :
    OPAQUEParams 7 (ZMod 7) (List Bool) APAKEUserId (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  envelope := ep7
  oprfH1 := pwCode7
  oprfH2 _ u := u
  stretch := id
  extractRandomizedPwd x _ := x
  deriveOprfKey seed uid :=
    let c := seed + pwCode7 uid.raw
    if c = 0 then 1 else c
  deriveMaskingPad mk mn := ![mk + mn, mk + 2 * mn, 2 * mk + mn]
  encodeMasked := encodeMasked7
  decodeMasked := decodeMasked7
  decodeMasked_encodeMasked := decodeMasked7_encodeMasked7
  context := 0
  deriveKeys dh1 dh2 dh3 t :=
    { km2 := dh1 + 2 * dh2 + 3 * dh3 + t.serverNonce
      km3 := dh1 + dh2 + 2 * dh3 + t.ke1.authRequest.clientNonce
      sessionKey := dh1 + dh2 + dh3 + t.serverNonce }
  serverMacFn k t := k + t.serverNonce + 2 * t.ke1.authRequest.clientNonce
  clientMacFn k t sMac := k + t.serverNonce + 2 * sMac

private def cfgUC7 : OPAQUEUCConfig 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  params := paramsUC7
  setup := setup7
  serverId? := some 1
  clientIdOf _ := some 2
  regBlind _ := unit5
  regEnvNonce _ := 4
  loginBlind _ := unit5
  clientNonce _ := 1
  clientEphSk _ := unit2
  maskingNonce _ := 2
  serverNonce _ := 3
  serverEphSk _ := unit4

private def uidAlice : APAKEUserId := ⟨[false, false]⟩
private def uidBob : APAKEUserId := ⟨[false, true]⟩
private def sid0 : PAKESessionId := ⟨[false]⟩
private def pwGood : List Bool := [false, true]
private def pwBad : List Bool := [true, false]
private def ghostPwOf : APAKEUserId → List Bool := fun _ => pwGood

/-- Invalid registration (`oprfH1 [] = 0`) is rejected cleanly without storing a broken record. -/
private example :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice []) s₀ = (none, s₀) :=
  opaqueUCOnInput_storePwdFile_reject_of_oprfH1_zero cfgUC7 0 uidAlice [] _ rfl

/-- Honest `opaqueUCProtocol` registration and 3-message OPAQUE-3DH exchange delivers the actual
cryptographically derived 3DH session key on both server and client, paired with `fapake`'s
matching-key output shape for arbitrary `sampleKey`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7)) :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₂ := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    let s₃ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₂).2
    let s₄ := (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 none) s₃).2
    let s₅ := (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 none) s₄).2
    let s₆ := (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 none) s₅).2
    ∃ (clientOut : ClientFinishOutput (ZMod 7) Tag7),
      (opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1 = some (.key clientOut.sessionKey) ∧
      (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1 = some (.key clientOut.sessionKey) ∧
      (do
        let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid0 0 none) (s₃.toAPAKEState ghostPwOf)
        let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid0 1 none) f₁
        return ((fapakeOnInput 0 (.poll sid0) f₂).1,
          (fapakeOnInput 1 (.poll sid0) f₂).1)).eval =
        (do
          let k ← sampleKey 1
          return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  obtain ⟨_, _, _, clientOut, _, _, _, _, _, _, hp0, hp1, hf⟩ :=
    opaqueUC_honest_key_agreement cfgUC7 1 uidAlice sid0 pwGood ghostPwOf rfl sampleKey none none
      (by decide) (by decide) (by decide)
  exact ⟨clientOut, hp0, hp1, hf⟩

/-- Wrong-password login (`pwBad ≠ pwGood`) on transcript-dependent `|Key| = |Tag7| = 7` `cfgUC7`
deterministically delivers `(some .abort, some .abort)`, matching `fapake_honest_mismatch_aborts`
for arbitrary `sampleKey`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7)) :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₂ := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    let s₃ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwBad) s₂).2
    let s₄ := (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 none) s₃).2
    let s₅ := (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 none) s₄).2
    let s₆ := (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 none) s₅).2
    ((opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1, (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1) =
      (some .abort, some .abort) ∧
    PMF.pure
      ((opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1, (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1) =
    (do
      let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid0 0 none) (s₃.toAPAKEState ghostPwOf)
      let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid0 1 none) f₁
      return ((fapakeOnInput 0 (.poll sid0) f₂).1,
        (fapakeOnInput 1 (.poll sid0) f₂).1)).eval :=
  opaqueUC_mismatch_aborts_matches_fapake_of_noCollision cfgUC7 1 uidAlice sid0 pwGood pwBad
    ghostPwOf rfl sampleKey none none (by decide) (by decide) (by decide) (by
      intro serverPk' env' rec hdec _ hrec
      simp only [cfgUC7, paramsUC7, ep7, decodeMasked7, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      rw [recoverEnvelope_eq_some_iff] at hrec
      exact absurd hrec.1 (by decide))

/-- Delivering a `KE2` with a corrupted `serverMac` to an honest client in `opaqueUCProtocol` causes
`poll sid0` to return `some APAKEOutput.abort`. -/
private example :
    let regOut := idealRegistrationOutput paramsUC7
      (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
      pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (List Bool) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 paramsUC7 pwGood unit5 1 unit2 = some ke1Res →
      generateKE2 paramsUC7 (some 1) setup7.serverPrivateKey regOut.record uidAlice setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      let tamperedKE2 : KE2 (ZMod 7) (ZMod 7) Mask7 Tag7 :=
        { ke2Res.ke2 with
          authResponse := { ke2Res.ke2.authResponse with
            serverMac := ke2Res.ke2.authResponse.serverMac + 1 } }
      let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
        { secParam := 1, serverCorrupt := false, clientCorrupt := false }
      let s₁ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₀).2
      (opaqueUCOnInput cfgUC7 1 (.poll sid0)
        (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 (some tamperedKE2)) s₁).2).1 =
      some APAKEOutput.abort := by
  intro regOut ke1Res ke2Res h1 h2 tamperedKE2 s₀ s₁
  have hfail : generateKE3 paramsUC7 ke1Res.state (some 2) (some 1) tamperedKE2 = none := by
    have h1' := h1
    simp only [generateKE1, RFC9497.blind, show paramsUC7.oprfH1 pwGood ≠ 0 by decide, ↓reduceIte,
      Option.map_some, Option.some.injEq] at h1'
    have h2' := h2
    rw [← h1'] at h2'
    simp only [generateKE2, RFC9497.blindEvaluate] at h2'
    split_ifs at h2' <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h2'
    rw [← h1']
    dsimp only [tamperedKE2]
    rw [← h2']
    decide
  have hs₀S1 : s₀.getSession 1 sid0 = none := rfl
  exact opaqueUC_tampered_ke2_aborts cfgUC7 s₁ sid0
    { uid := uidAlice, password := some pwGood,
      clientState := some ke1Res.state, ke1 := some ke1Res.ke1 }
    ke1Res.state tamperedKE2
    (by simp [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀])
    (by
      simp only [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀, cfgUC7, h1,
        Option.map_some, OPAQUEUCState.getSession_setSession, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Bool.false_eq_true, and_self])
    rfl rfl hfail

/-- Positive and negative `stealRecord` witnesses on an honest server (`serverCorrupt = false`):
after environment-authorized `compromiseFile uidAlice`, `stealRecord uidAlice` returns
`some ⟨record, oprfKey⟩` usable directly with `offlineVerifyRecord` (`true` on `pwGood`, `false`
on `pwBad`), while `stealRecord uidBob` returns `none`. -/
private example :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₂ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidBob pwBad) s₁).2
    let s₃ := (opaqueUCOnInput cfgUC7 0 (.compromiseFile uidAlice) s₂).2
    (∃ stolen : OPAQUEUCStolenRecord 7 (ZMod 7) (ZMod 7) (ZMod 7) Tag7,
      opaqueUCOnNet cfgUC7 (.stealRecord uidAlice) s₃ = (.stolenRecord (some stolen), s₃) ∧
      offlineVerifyRecord cfgUC7.params stolen.oprfKey (cfgUC7.setup.serverPublicKey 1)
        stolen.record cfgUC7.serverId? (cfgUC7.clientIdOf uidAlice) pwGood = true ∧
      offlineVerifyRecord cfgUC7.params stolen.oprfKey (cfgUC7.setup.serverPublicKey 1)
        stolen.record cfgUC7.serverId? (cfgUC7.clientIdOf uidAlice) pwBad = false) ∧
    opaqueUCOnNet cfgUC7 (.stealRecord uidBob) s₃ = (.stolenRecord none, s₃) := by
  intro s₀ s₁ s₂ s₃
  have hregA : runRegistration cfgUC7 uidAlice pwGood =
      some (idealRegistrationOutput paramsUC7 (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
        pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4) :=
    finalizeRegistration_eq_some paramsUC7 pwGood unit5 (setup7.serverPublicKey 1) uidAlice
      setup7.oprfSeed (some 1) (some 2) 4 (by decide) (by decide) (by decide)
  have hregB : runRegistration cfgUC7 uidBob pwBad =
      some (idealRegistrationOutput paramsUC7 (paramsUC7.deriveOprfKey setup7.oprfSeed uidBob)
        pwBad (setup7.serverPublicKey 1) (some 1) (some 2) 4) :=
    finalizeRegistration_eq_some paramsUC7 pwBad unit5 (setup7.serverPublicKey 1) uidBob
      setup7.oprfSeed (some 1) (some 2) 4 (by decide) (by decide) (by decide)
  have hne : uidAlice ≠ uidBob := fun h => by
    have hr := congrArg APAKEUserId.raw h
    simp [uidAlice, uidBob] at hr
  have hs₀A : s₀.getFile uidAlice = none := rfl
  have hs₀B : s₀.getFile uidBob = none := rfl
  have hs₃Cor : s₃.serverCorrupt = false := by
    simp [s₃, s₂, s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀A, hs₀B, s₀,
      hregA, hregB, hne, hne.symm]
  let recA := (idealRegistrationOutput paramsUC7
    (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice) pwGood
    (setup7.serverPublicKey 1) (some 1) (some 2) 4).record
  let kA := cfgUC7.params.deriveOprfKey cfgUC7.setup.oprfSeed uidAlice
  have hs₃A : s₃.getFile uidAlice =
      some { record := recA, oprfKey := kA, compromised := true } := by
    simp [s₃, s₂, s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀A, hs₀B, s₀,
      hregA, hregB, hne, hne.symm, recA, kA]
  have hs₃B : s₃.getFile uidBob = some {
      record := (idealRegistrationOutput paramsUC7
        (paramsUC7.deriveOprfKey setup7.oprfSeed uidBob) pwBad
        (setup7.serverPublicKey 1) (some 1) (some 2) 4).record
      oprfKey := cfgUC7.params.deriveOprfKey cfgUC7.setup.oprfSeed uidBob
      compromised := false } := by
    simp [s₃, s₂, s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀A, hs₀B, s₀,
      hregA, hregB, hne, hne.symm]
  refine ⟨⟨⟨recA, kA⟩, ?_, ?_, ?_⟩, ?_⟩
  · simp [opaqueUCOnNet, hs₃A, hs₃Cor]
  · exact offlineVerifyRecord_honest_eq_true paramsUC7 _ pwGood _ (some 1) (some 2) 4 (by decide)
  · exact offlineVerifyRecord_eq_false_of_expectedTag_ne paramsUC7 _ pwGood pwBad _
      (some 1) (some 2) 4 (by decide)
  · simp [opaqueUCOnNet, hs₃B, hs₃Cor]

/-- Cross-user compromise isolation (`uidAlice ≠ uidBob`) bridged to `fapake` on `cfgUC7`,
retaining the non-trivial `stealRecord uidBob = (.stolenRecord none, s₂)` conjunct. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (opaqueNoCompromiseInput uidBob))
      prog)
    (fprog : APAKEProg (ZMod 7) PUnit)
    (hfprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uidBob)) fprog)
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7}
    {f₂ : APAKEState (ZMod 7)} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnInput cfgUC7 0 (.compromiseFile uidAlice) s₀).2)).support →
    ((), f₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fapake sampleKey).toProtocol 1 ∅)).runFrom fprog
        ((opaqueUCOnInput cfgUC7 0 (.compromiseFile uidAlice) s₀).2.toAPAKEState
          ghostPwOf))).support →
    opaqueUCOnNet cfgUC7 (.stealRecord uidBob) s₂ = (.stolenRecord none, s₂) ∧
    opaqueUCOnNet cfgUC7 (.offlineCheck uidBob pwGood) s₂ = (.checkResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uidBob pwGood) f₂ =
      pure (.testResult false, f₂) := by
  intro s₀ hx hfx
  have hne : uidAlice ≠ uidBob := fun h => by
    have hr := congrArg APAKEUserId.raw h
    simp [uidAlice, uidBob] at hr
  have hu : (s₀.toAPAKEState ghostPwOf).IsUncompromised uidBob := fun _ hf => by
    simp [s₀, OPAQUEUCState.toAPAKEState, APAKEState.getFile] at hf
  obtain ⟨_, _, hsteal, hoff, hfoff, _⟩ := opaqueUC_compromise_isolation_matches_fapake cfgUC7
    ghostPwOf sampleKey 1 ∅ hne prog hprog rfl hu hx fprog hfprog hfx pwGood sid0
  exact ⟨hsteal, hoff, hfoff⟩

/-- Write-once single-attempt processing for server `deliverKE1`: once a server session processes
its first `deliverKE1` with a supplied `KE1`, every later `deliverKE1` across arbitrary routed runs
returns the exact same reply and leaves the state unchanged. -/
private example
    (prog : OPAQUEUCProg 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (ke1₁ : KE1 (ZMod 7) (ZMod 7)) (ke1?₂ : Option (KE1 (ZMod 7) (ZMod 7)))
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₁' := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 (some ke1₁)) s₁').2)).support →
    opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 ke1?₂) s₂ =
      ((opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 (some ke1₁)) s₁').1, s₂) := by
  intro s₀ s₁ s₁' hx
  have hreg : runRegistration cfgUC7 uidAlice pwGood =
      some (idealRegistrationOutput paramsUC7 (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
        pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4) :=
    finalizeRegistration_eq_some paramsUC7 pwGood unit5 (setup7.serverPublicKey 1) uidAlice
      setup7.oprfSeed (some 1) (some 2) 4 (by decide) (by decide) (by decide)
  have hs₀F : s₀.getFile uidAlice = none := rfl
  have hs₀S0 : s₀.getSession 0 sid0 = none := rfl
  have hrec : s₁'.getSession 0 sid0 = some { uid := uidAlice, password := none } := by
    simp [s₁', s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀F, hs₀S0, s₀, hreg]
  have hfile : (s₁'.getFile uidAlice).isSome := by
    simp [s₁', s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀F, hs₀S0, s₀, hreg]
  obtain ⟨_, _, _, hreplay⟩ := opaqueUC_deliverKE1_writeOnce cfgUC7 1 ∅ prog sid0 hrec
    (some ke1₁) ke1?₂ rfl hfile hx
  exact hreplay

/-- Write-once single-online-attempt terminalization on client `deliverKE2`: once a client session
processes its first `deliverKE2`, every later `deliverKE2` across arbitrary routed runs is a
state-preserving no-op and `fapake` rejects further `testPwd`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (ke2?₁ ke2?₂ : Option (KE2 (ZMod 7) (ZMod 7) Mask7 Tag7))
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₀).2
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 ke2?₁) s₁).2)).support →
    (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 ke2?₂) s₂).2 = s₂ ∧
    fapakeOnBackdoor sampleKey (.testPwd sid0 1 pwBad) (s₂.toAPAKEState ghostPwOf) =
      pure (.testResult false, s₂.toAPAKEState ghostPwOf) := by
  intro s₀ s₁ hx
  have hs₀S1 : s₀.getSession 1 sid0 = none := rfl
  have hrec : s₁.getSession 1 sid0 = some {
      uid := uidAlice, password := some pwGood,
      clientState := (generateKE1 paramsUC7 pwGood unit5 1 unit2).map KE1Result.state,
      ke1 := (generateKE1 paramsUC7 pwGood unit5 1 unit2).map KE1Result.ke1 } := by
    simp [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀, cfgUC7]
  obtain ⟨_, _, _, _, hnoop, htest, _⟩ := opaqueUC_deliverKE2_writeOnce cfgUC7 ghostPwOf sampleKey
    1 ∅ prog sid0 hrec ke2?₁ ke2?₂ hx pwBad none
  exact ⟨hnoop, htest⟩

/-- Write-once single-online-attempt terminalization on server `deliverKE3`: once a server session
processes its first `deliverKE3`, every later `deliverKE1` and `deliverKE3` across arbitrary routed
runs is a state-preserving no-op and `fapake` rejects further `testPwd`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (ke3?₁ ke3?₂ : Option (KE3 Tag7)) (ke1? : Option (KE1 (ZMod 7) (ZMod 7)))
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₁' := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 ke3?₁) s₁').2)).support →
    (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 ke3?₂) s₂).2 = s₂ ∧
    (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 ke1?) s₂).2 = s₂ ∧
    fapakeOnBackdoor sampleKey (.testPwd sid0 0 pwBad) (s₂.toAPAKEState ghostPwOf) =
      pure (.testResult false, s₂.toAPAKEState ghostPwOf) := by
  intro s₀ s₁ s₁' hx
  have hreg : runRegistration cfgUC7 uidAlice pwGood =
      some (idealRegistrationOutput paramsUC7 (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
        pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4) :=
    finalizeRegistration_eq_some paramsUC7 pwGood unit5 (setup7.serverPublicKey 1) uidAlice
      setup7.oprfSeed (some 1) (some 2) 4 (by decide) (by decide) (by decide)
  have hs₀F : s₀.getFile uidAlice = none := rfl
  have hs₀S0 : s₀.getSession 0 sid0 = none := rfl
  have hrec : s₁'.getSession 0 sid0 = some { uid := uidAlice, password := none } := by
    simp [s₁', s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀F, hs₀S0, s₀, hreg]
  obtain ⟨_, _, _, _, hnoop3, hnoop1, htest, _⟩ := opaqueUC_deliverKE3_writeOnce cfgUC7 ghostPwOf
    sampleKey 1 ∅ prog sid0 hrec ke3?₁ ke3?₂ ke1? hx pwBad none
  exact ⟨hnoop3, hnoop1, htest⟩

end CslibFrontierTests.Crypto.OPAQUE
