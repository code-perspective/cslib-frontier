/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop

/-!
# RFC 9528 EDHOC SIGMA-I Security Games and Concrete Reductions

This module defines canonical active AKE security games and proves concrete fixed-parameter
reductions in `ℝ≥0` for RFC 9528 EDHOC SIGMA-I (`EDHOCSigmaScheme`), parameterized by an explicit
exponent sampler `sampleExp : ProbComp (ZMod q)` with `CloseTo` transfer (enabling strict-PPT
certificates in `CslibFrontier.Crypto.Protocols.IoT.Efficiency`):

1. **Shared reusable IoT exporter-tail game-hop lemma:**
   * `edhocExporterTail_adv_le`: reusable two-hop reduction replacing
     `(OSCORE Master Secret, OSCORE Master Salt)` (starting from an independent hidden uniform
     `PRK_out`, without exposing `PRK_out` or `PRK_exporter`) with two independent uniform keys
     via `KeyDerivation.advantage` with `info := fun _ => ()` on `PRK_exporter` and `PRF.advantage`
     on `exportKey` (reused by both `EDHOCSigmaScheme` and `AuthKEMEDHOCScheme`).
2. **Active Transcript Consistency & Mutual Authentication (`edhocSigmaConsistencyExperiment`,
   `edhocSigma_transcriptConsistency_adv_le`):**
   * Against an active MITM modifying `message_1`, `message_2`, and `message_3`, the probability
     that both honest Initiator and Responder accept while disagreeing on `message_1`, `G_Y`,
     `C_R`, `ID_CRED_R`, `EAD_2`, `ID_CRED_I`, or `EAD_3` is bounded by one-time EUF-CMA of
     `sigScheme` (responder and initiator) plus collision resistance of `context_2` and `context_3`,
     directly contrasting with `brokenEDHOC_noIdCred_uks_attack` and
     `brokenEDHOC_noEAD_desync_attack`.
3. **Active Forward-Secret Session-Key (`PRK_out`) Indistinguishability
   (`edhocSigmaKeyIndExperiment`, `edhocSigma_keyInd_adv_le`):**
   * Against an active MITM that observes `message_1` through `message_3`, tampers arbitrarily,
     and learns BOTH long-term signing secret keys `(sk_I, sk_R)` after handshake completion, the
     real session key `PRK_out` alone is indistinguishable from an independent uniform key `uOut`
     up to responder 1-time EUF-CMA, `context_2` CRHF, ephemeral DDH (`ddhAdvantage`), `PRK_2e`
     KDF (`KeyDerivation.advantage`), and `PRK_2e` Expand PRF (`PRF.advantage`).
4. **Active Forward-Secret OSCORE Exporter Indistinguishability
   (`edhocSigmaExporterIndExperiment`, `edhocSigma_exporterInd_adv_le`):**
   * Without exposing `PRK_out` or `PRK_exporter`, the exported pair
     `(OSCORE Master Secret, OSCORE Master Salt)` is indistinguishable from two independent
     uniform keys `(uMS, uSalt)`, composing `edhocSigma_keyInd_adv_le` with
     `edhocExporterTail_adv_le` (where the `PRK_exporter` KDF step hides `PRK_out` via
     `info := fun _ => ()`).

## Scope

Fixed-parameter single-session active security reductions in `ℝ≥0` (not asymptotic `Negligible`
headlines registered in `CslibFrontierResults/`); fixed-parameter realizability helpers and
uniform `encUnary` family certificates live in
`CslibFrontier.Crypto.Protocols.IoT.EDHOCEfficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.crhfCollisionProb`: collision-finding probability for a map `f`.
* `Cslib.Crypto.Protocols.IoT.edhocExporterKDFDist`,
  `Cslib.Crypto.Protocols.IoT.edhocExporterToPRF`: shared `prkOut`-free exporter-tail KDF and PRF
  reductions.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaMitm`, `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFSAdversary`,
  `Cslib.Crypto.Protocols.IoT.EDHOCMsg2Binding`, `Cslib.Crypto.Protocols.IoT.EDHOCMsg3Binding`:
  active MITM adversary interfaces and transcript-binding records.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaConsistencyExperiment`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaKeyIndExperiment`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaExporterIndExperiment`: canonical active
  transcript-consistency, forward-secret `PRK_out` indistinguishability, and `prkOut`-free
  forward-secret OSCORE exporter indistinguishability experiments.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToRespSigForger`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToInitSigForger`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToMsg2CRHF`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToMsg3CRHF`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToDDH`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToPRK2eKDF`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToPRK2ePRF`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToDDHIdeal`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToPRK2eKDFIdeal`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaToPRK2ePRFIdeal`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaExporterToKeyInd`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaExporterPostCont`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigmaHandshakeView`: explicit reductions and
  view samplers.

## Main results

* `Cslib.Crypto.Protocols.IoT.edhocExporterTail_adv_le`: reusable `prkOut`-free exporter-tail
  concrete bound.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigma_transcriptConsistency_adv_le`: active
  EDHOC SIGMA-I mutual authentication and transcript-consistency reduction.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigma_keyInd_adv_le`: active forward-secret
  EDHOC SIGMA-I `PRK_out` session-key indistinguishability reduction.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigma_exporterInd_adv_le`: active
  forward-secret EDHOC SIGMA-I `(OSCORE Master Secret, OSCORE Master Salt)` exporter
  indistinguishability reduction (hiding `PRK_out` and `PRK_exporter`).

## References

* G. Selander, J. Preuß Mattsson, and F. Palombini, *Ephemeral Diffie-Hellman Over COSE (EDHOC)*,
  IETF RFC 9528, March 2024 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 8.10.1, 10.5, and 13.1.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ## 1. Shared Game-Hop, Collision, and Exporter-Tail Helpers -/

/-- Collision-finding probability of an explicit finder `A : ProbComp (α × α)` on map `f : α → β`:
`Pr[(x₁, x₂) ← A : x₁ ≠ x₂ ∧ f x₁ = f x₂]`. -/
@[expose] noncomputable def crhfCollisionProb {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (A : ProbComp (α × α)) : ℝ≥0 :=
  Experiment.succProbability do
    let (x₁, x₂) ← A
    return decide (x₁ ≠ x₂ ∧ f x₁ = f x₂)

/-- Shared exporter-tail PRF reduction: samples `v ← sampleV`, queries the `Bool → K` exporter
oracle on `false` (OSCORE Master Secret) and `true` (OSCORE Master Salt), and runs `cont` without
exposing `PRK_out` or `PRK_exporter`. -/
@[expose] def edhocExporterToPRF {V K : Type}
    (sampleV : ProbComp V) (cont : V → K → K → ProbComp Bool) :
    ProbOracleComp (fun _ : Bool => K) Bool := do
  let v ← ProbOracleComp.sample sampleV
  let ms ← ProbOracleComp.query false
  let salt ← ProbOracleComp.query true
  ProbOracleComp.sample (cont v ms salt)

/-- Shared `prkOut`-free exporter-tail KDF distinguisher for `PRK_out ↦ PRK_exporter`, receiving no
side information (`Unit`) and candidate `prkExp`. -/
@[expose] def edhocExporterKDFDist {V K : Type} (exportKey : K → Bool → K)
    (sampleV : ProbComp V) (cont : V → K → K → ProbComp Bool)
    (_ : Unit) (prkExp : K) : ProbComp Bool := do
  let v ← sampleV
  cont v (exportKey prkExp false) (exportKey prkExp true)

/-- **Shared EDHOC Exporter Tail Bound:** starting from a hidden independent uniform
`PRK_out ← $ᵗ K`, replacing `(OSCORE Master Secret, OSCORE Master Salt)` with two independent
uniform keys `(uMS, uSalt)` (without revealing `PRK_out` or `PRK_exporter`) is bounded by
`KeyDerivation.advantage` on `PRK_exporter` with empty side information (`info := fun _ => ()`)
plus `PRF.advantage` on `exportKey`. -/
theorem edhocExporterTail_adv_le {V K D : Type} [Fintype K] [Nonempty K]
    (expand : K → EDHOCLabel → D → K) (emptyDigest : D) (exportKey : K → Bool → K)
    (sampleV : ProbComp V) (cont : V → K → K → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval sampleV).bind fun v =>
        (PMF.uniformOfFintype K).bind fun prkOut =>
          let prkExp := expand prkOut .prkExporter emptyDigest
          ProbComp.eval (cont v (exportKey prkExp false) (exportKey prkExp true)))
      ((ProbComp.eval sampleV).bind fun v =>
        (PMF.uniformOfFintype K).bind fun uMS =>
          (PMF.uniformOfFintype K).bind fun uSalt =>
            ProbComp.eval (cont v uMS uSalt)) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => expand prkOut .prkExporter emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist exportKey sampleV cont u prkExp)) +
      PRF.advantage exportKey (edhocExporterToPRF sampleV cont) := by
  let mid : Game :=
    (ProbComp.eval sampleV).bind fun v =>
      (PMF.uniformOfFintype K).bind fun uExp =>
        ProbComp.eval (cont v (exportKey uExp false) (exportKey uExp true))
  have h1 :
      Game.advantage
        ((ProbComp.eval sampleV).bind fun v =>
          (PMF.uniformOfFintype K).bind fun prkOut =>
            let prkExp := expand prkOut .prkExporter emptyDigest
            ProbComp.eval (cont v (exportKey prkExp false) (exportKey prkExp true)))
        mid =
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => expand prkOut .prkExporter emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist exportKey sampleV cont u prkExp)) := by
    simp only [KeyDerivation.advantage, KeyDerivation.realOutput, KeyDerivation.idealOutput,
      edhocExporterKDFDist, ProbComp.eval_bind, PMF.bind_const, mid]
    congr 1 <;> exact PMF.bind_comm _ _ _
  have h2 :
      Game.advantage mid
        ((ProbComp.eval sampleV).bind fun v =>
          (PMF.uniformOfFintype K).bind fun uMS =>
            (PMF.uniformOfFintype K).bind fun uSalt =>
              ProbComp.eval (cont v uMS uSalt)) =
      PRF.advantage exportKey (edhocExporterToPRF sampleV cont) := by
    simp only [PRF.advantage, PRF.realExperiment, PRF.idealExperiment, edhocExporterToPRF, mid,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, pmf_norm]
    congr 1
    · exact PMF.bind_comm _ _ _
    · peel_binds v
      exact (PRF.eval_ideal_two false true (by decide) (cont v)).symm
  calc
    Game.advantage _ _ ≤ Game.advantage _ mid + Game.advantage mid _ :=
      Game.advantage_triangle _ mid _
    _ = _ := by rw [h1, h2]

/-! ## 2. EDHOC SIGMA-I Active MITM Adversaries and Binding Records -/

/-- Active MITM adversary interacting with honest Initiator `I` and Responder `R` across the
three-message RFC 9528 EDHOC SIGMA-I handshake. -/
structure EDHOCSigmaMitm (G CID Cred EAD PK Sig CT3 St₁ St₂ St₃ : Type) where
  /-- Phase 1: given `(pkI, pkR, msg1_honest)`, deliver `msg1_R` to Responder. -/
  phase1 : PK → PK → EDHOCMsg1 G CID EAD → ProbComp (EDHOCMsg1 G CID EAD × St₁)
  /-- Phase 2: given `(st₁, msg2_honest)`, deliver `msg2_I` to Initiator. -/
  phase2 : St₁ → EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) →
    ProbComp (EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) × St₂)
  /-- Phase 3: given `(st₂, optMsg3_honest)`, deliver `optMsg3_R` to Responder. -/
  phase3 : St₂ → Option (EDHOCMsg3 CT3) → ProbComp (Option (EDHOCMsg3 CT3) × St₃)

/-- Active Forward-Secrecy distinguisher for EDHOC SIGMA-I parameterized by the challenge key
type `CK` (`K` for `PRK_out` session-key indistinguishability, or `K × K` for `prkOut`-free
OSCORE exporter indistinguishability): runs an active MITM across `message_1` through `message_3`,
then receives BOTH long-term signing secret keys `(skI, skR)` and `optChallengeKey` (when
Initiator accepts). -/
structure EDHOCSigmaFSAdversary (G CID Cred EAD PK SK Sig CT3 CK St₁ St₂ St₃ : Type)
    extends EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃ where
  /-- Final distinguisher receiving `(st₃, skI, skR, optChallengeKey)`. -/
  guess : St₃ → SK → SK → Option CK → ProbComp Bool

/-- Authenticated fields bound into `context_2` via `hashCtx2` and `hashTH2`. -/
structure EDHOCMsg2Binding (G CID Cred EAD : Type) where
  /-- Responder ephemeral DH share `G_Y`. -/
  gY : G
  /-- Initiator `message_1`. -/
  msg1 : EDHOCMsg1 G CID EAD
  /-- Responder connection identifier `C_R`. -/
  cR : CID
  /-- Responder credential identifier `ID_CRED_R`. -/
  idCredR : Cred
  /-- Responder `EAD_2`. -/
  ead2 : EAD
  deriving DecidableEq

/-- Authenticated fields bound into `context_3` via `hashCtx3`. -/
structure EDHOCMsg3Binding (D Cred EAD : Type) where
  /-- Initiator credential identifier `ID_CRED_I`. -/
  idCredI : Cred
  /-- Transcript hash `TH_3`. -/
  th3 : D
  /-- Initiator `EAD_3`. -/
  ead3 : EAD
  deriving DecidableEq

namespace EDHOCSigmaScheme

section SecurityDefs

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig]
  (S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)

/-- Hash evaluation underlying `EDHOCMsg2Binding` (`hashCtx2` over `hashTH2`). -/
@[expose] def msg2BindingHash (b : EDHOCMsg2Binding G CID Cred EAD) : D :=
  S.hashCtx2 b.cR b.idCredR (S.hashTH2 b.gY b.msg1) b.ead2

/-- Hash evaluation underlying `EDHOCMsg3Binding` (`hashCtx3`). -/
@[expose] def msg3BindingHash (b : EDHOCMsg3Binding D Cred EAD) : D :=
  S.hashCtx3 b.idCredI b.th3 b.ead3

/-- **Active EDHOC SIGMA-I Transcript-Consistency Experiment:** honest Initiator and Responder run
with active MITM `M`. Attacker wins iff BOTH parties accept AND disagree on ANY authenticated
field (`message_1`, `G_Y`, `C_R`, `ID_CRED_R`, `EAD_2`, `ID_CRED_I`, or `EAD_3`). -/
@[expose] noncomputable def edhocSigmaConsistencyExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← M.phase1 pkI pkR msg1I
  let (msg2R, stR) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← M.phase2 st₁ msg2R
  let th2I := S.hashTH2 msg2I.gY msg1I
  let prk2eI := S.extractDH th2I (x • msg2I.gY)
  let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (optMsg3R, _) ← M.phase3 st₂ (optInit.map Prod.fst)
  match optInit, optMsg3R with
  | some (_, sessI), some msg3R =>
    match S.resp2 pkI stR msg3R with
    | some sessR =>
      let b2I : EDHOCMsg2Binding G CID Cred EAD :=
        ⟨msg2I.gY, msg1I, pt2I.cR, pt2I.idCredR, pt2I.ead2⟩
      let b2R : EDHOCMsg2Binding G CID Cred EAD :=
        ⟨y • S.g, msg1R, p.cR, p.idCredR, p.ead2⟩
      return decide (b2I ≠ b2R ∨ sessR.peerIdCred ≠ p.idCredI ∨
        sessR.ead3 ≠ p.ead3 ∨ sessI.ead2 ≠ sessR.ead2)
    | none => return false
  | _, _ => return false

/-- **Active EDHOC SIGMA-I Forward-Secret `PRK_out` Session-Key Indistinguishability Experiment:**
honest Initiator and Responder run with active MITM `A`; `A.guess` learns BOTH long-term secret
keys `(skI, skR)` and receives either the real `PRK_out` (`bit = false`) or an independent uniform
key `uOut` (`bit = true`) when Initiator accepts. -/
@[expose] noncomputable def edhocSigmaKeyIndExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (bit : Bool) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← A.phase1 pkI pkR msg1I
  let (msg2R, _) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← A.phase2 st₁ msg2R
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← A.phase3 st₂ (optInit.map Prod.fst)
  match optInit with
  | none => A.guess st₃ skI skR none
  | some (_, sessI) =>
    if bit then
      let uOut ← $ᵗ K
      A.guess st₃ skI skR (some uOut)
    else
      A.guess st₃ skI skR (some sessI.prkOut)

/-- **Active EDHOC SIGMA-I Forward-Secret OSCORE Exporter Indistinguishability Experiment:**
honest Initiator and Responder run with active MITM `A`; `A.guess` learns BOTH long-term secret
keys `(skI, skR)` and receives either the real `(OSCORE Master Secret, OSCORE Master Salt)`
(`bit = false`) or two independent uniform keys `(uMS, uSalt)` (`bit = true`) when Initiator
accepts, without exposing `PRK_out` or `PRK_exporter`. -/
@[expose] noncomputable def edhocSigmaExporterIndExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (bit : Bool) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← A.phase1 pkI pkR msg1I
  let (msg2R, _) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← A.phase2 st₁ msg2R
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← A.phase3 st₂ (optInit.map Prod.fst)
  match optInit with
  | none => A.guess st₃ skI skR none
  | some (_, sessI) =>
    if bit then
      let uMS ← $ᵗ K
      let uSalt ← $ᵗ K
      A.guess st₃ skI skR (some (uMS, uSalt))
    else
      A.guess st₃ skI skR (some (sessI.oscoreMasterSecret, sessI.oscoreMasterSalt))

/-- Lift an OSCORE exporter distinguisher (`Option (K × K)`) into a `PRK_out` session-key
distinguisher (`Option K`) by locally running `PRK_out ↦ PRK_exporter ↦ (ms, salt)`. -/
@[expose] def edhocSigmaExporterToKeyInd
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃) :
    EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃ where
  toEDHOCSigmaMitm := A.toEDHOCSigmaMitm
  guess st₃ skI skR optPrkOut :=
    match optPrkOut with
    | none => A.guess st₃ skI skR none
    | some prkOut =>
      let prkExp := S.expand prkOut .prkExporter S.emptyDigest
      A.guess st₃ skI skR (some (S.exportKey prkExp false, S.exportKey prkExp true))

/-- Post-handshake continuation consuming `(st₃, skI, skR, accepted)` and exported `(ms, salt)`
for `edhocExporterTail_adv_le`. -/
@[expose] def edhocSigmaExporterPostCont
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (view : St₃ × SK × SK × Bool) (ms salt : K) : ProbComp Bool :=
  let (st₃, skI, skR, acc) := view
  if acc then A.guess st₃ skI skR (some (ms, salt)) else A.guess st₃ skI skR none

/-- Computable active-handshake view sampler returning `(st₃, skI, skR, accepted)` for
`edhocSigma_exporterInd_adv_le`. -/
@[expose] def edhocSigmaHandshakeView (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    ProbComp (St₃ × SK × SK × Bool) := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← Madv.phase1 pkI pkR msg1I
  let (msg2R, _) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← Madv.phase2 st₁ msg2R
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← Madv.phase3 st₂ (optInit.map Prod.fst)
  return (st₃, skI, skR, optInit.isSome)

/-! ### Explicit Reductions for EDHOC SIGMA-I -/

/-- **Responder 1-time EUF-CMA Forger (`edhocSigmaToRespSigForger`)**. -/
@[expose] def edhocSigmaToRespSigForger
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    PK → ProbOracleComp (fun _ : EDHOCSignMsg D K => Sig) (EDHOCSignMsg D K × Sig) :=
  fun pkR => do
    let (pkI, _) ← ProbOracleComp.sample S.sigScheme.keyGen
    let x ← ProbOracleComp.sample sampleExp
    let y ← ProbOracleComp.sample sampleExp
    let msg1I := S.init1 p.method p.suite x p.cI p.ead1
    let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
    let gY := y • S.g
    let th2R := S.hashTH2 gY msg1R
    let prk2eR := S.extractDH th2R (y • msg1R.gX)
    let ctx2R := S.hashCtx2 p.cR p.idCredR th2R p.ead2
    let mac2R := S.expand prk2eR .mac2 ctx2R
    let sig2 ← ProbOracleComp.query ⟨.responder, ctx2R, mac2R⟩
    let (msg2R, _) := S.resp1WithSig y p.cR p.idCredR p.ead2 msg1R sig2
    let (msg2I, _) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
    let th2I := S.hashTH2 msg2I.gY msg1I
    let prk2eI := S.extractDH th2I (x • msg2I.gY)
    let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
    let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
    let mac2I := S.expand prk2eI .mac2 ctx2I
    return (⟨.responder, ctx2I, mac2I⟩, pt2I.sig2)

/-- **Initiator 1-time EUF-CMA Forger (`edhocSigmaToInitSigForger`)**. -/
@[expose] def edhocSigmaToInitSigForger [Inhabited Sig]
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    PK → ProbOracleComp (fun _ : EDHOCSignMsg D K => Sig) (EDHOCSignMsg D K × Sig) :=
  fun pkI => do
    let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
    let x ← ProbOracleComp.sample sampleExp
    let y ← ProbOracleComp.sample sampleExp
    let msg1I := S.init1 p.method p.suite x p.cI p.ead1
    let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
    let (msg2R, stR) ← ProbOracleComp.sample (S.resp1 skR y p.cR p.idCredR p.ead2 msg1R)
    let (msg2I, st₂) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
    let th2I := S.hashTH2 msg2I.gY msg1I
    let prk2eI := S.extractDH th2I (x • msg2I.gY)
    let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
    let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
    let mac2I := S.expand prk2eI .mac2 ctx2I
    let optMsg3I ←
      if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then do
        let th3I := S.hashTH3 th2I pt2I
        let ctx3I := S.hashCtx3 p.idCredI th3I p.ead3
        let mac3I := S.expand prk2eI .mac3 ctx3I
        let sig3 ← ProbOracleComp.query ⟨.initiator, ctx3I, mac3I⟩
        pure ((S.init2WithSig pkR x p.idCredI p.ead3 msg1I msg2I sig3).map Prod.fst)
      else
        pure none
    let (optMsg3R, _) ← ProbOracleComp.sample (M.phase3 st₂ optMsg3I)
    match optMsg3R with
    | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
    | some msg3R =>
      match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
      | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
      | some pt3R =>
        let ctx3R := S.hashCtx3 pt3R.idCredI stR.th3 pt3R.ead3
        let mac3R := S.expand stR.prk3e2m .mac3 ctx3R
        return (⟨.initiator, ctx3R, mac3R⟩, pt3R.sig3)

/-- **`context_2` CRHF Collision Finder (`edhocSigmaToMsg2CRHF`)**. -/
@[expose] def edhocSigmaToMsg2CRHF
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    ProbComp (EDHOCMsg2Binding G CID Cred EAD × EDHOCMsg2Binding G CID Cred EAD) := do
  let (pkI, _) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← M.phase1 pkI pkR msg1I
  let (msg2R, _) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, _) ← M.phase2 st₁ msg2R
  let th2I := S.hashTH2 msg2I.gY msg1I
  let prk2eI := S.extractDH th2I (x • msg2I.gY)
  let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
  return (⟨msg2I.gY, msg1I, pt2I.cR, pt2I.idCredR, pt2I.ead2⟩,
    ⟨y • S.g, msg1R, p.cR, p.idCredR, p.ead2⟩)

/-- **`context_3` CRHF Collision Finder (`edhocSigmaToMsg3CRHF`)**. -/
@[expose] def edhocSigmaToMsg3CRHF
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    ProbComp (EDHOCMsg3Binding D Cred EAD × EDHOCMsg3Binding D Cred EAD) := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← M.phase1 pkI pkR msg1I
  let (msg2R, stR) ← S.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← M.phase2 st₁ msg2R
  let th2I := S.hashTH2 msg2I.gY msg1I
  let prk2eI := S.extractDH th2I (x • msg2I.gY)
  let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
  let th3I := S.hashTH3 th2I pt2I
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (optMsg3R, _) ← M.phase3 st₂ (optInit.map Prod.fst)
  match optMsg3R with
  | none => return (⟨p.idCredI, th3I, p.ead3⟩, ⟨p.idCredI, th3I, p.ead3⟩)
  | some msg3R =>
    match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
    | none => return (⟨p.idCredI, th3I, p.ead3⟩, ⟨p.idCredI, th3I, p.ead3⟩)
    | some pt3R => return (⟨pt3R.idCredI, stR.th3, pt3R.ead3⟩, ⟨p.idCredI, th3I, p.ead3⟩)

/-- Shared matched-transcript runner for EDHOC SIGMA-I `PRK_out` key-indistinguishability hops. -/
@[expose] def edhocSigmaMatchedRunner
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (pkI : PK) (skI : SK) (pkR : PK) (skR : SK) (X Y : G)
    (f : EDHOCLabel × D → K) (optOverride : Option K) : Experiment := do
  let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
  let (msg1R, st₁) ← A.phase1 pkI pkR msg1I
  if msg1R ≠ msg1I then
    return false
  else
    let th2 := S.hashTH2 Y msg1I
    let ks2 := f (.keystream2, th2)
    let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
    let mac2R := f (.mac2, ctx2R)
    let sig2 ← S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
    let pt2R : EDHOCPlaintext2 CID Cred Sig EAD := ⟨p.cR, p.idCredR, sig2, p.ead2⟩
    let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) := ⟨Y, S.mask2 ks2 pt2R⟩
    let (msg2I, st₂) ← A.phase2 st₁ msg2R
    if msg2I.gY ≠ Y then
      return false
    else
      let pt2I := S.mask2 ks2 msg2I.ciphertext2
      let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
      let mac2I := f (.mac2, ctx2I)
      if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
        let th3 := S.hashTH3 th2 pt2I
        let k3 := f (.k3, th3)
        let iv3 := f (.iv3, th3)
        let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
        let mac3 := f (.mac3, ctx3)
        let sig3 ← S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩
        let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        let (_, st₃) ← A.phase3 st₂ (some ⟨ct3⟩)
        match optOverride with
        | some uOut => A.guess st₃ skI skR (some uOut)
        | none =>
          let th4 := S.hashTH4 th3 pt3
          let prkOut := f (.prkOut, th4)
          A.guess st₃ skI skR (some prkOut)
      else
        let (_, st₃) ← A.phase3 st₂ none
        A.guess st₃ skI skR none

/-- **DDH Reduction (`edhocSigmaToDDH`)** (real-key branch). -/
@[expose] def edhocSigmaToDDH (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (X Y Z : G) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
  let th2 := S.hashTH2 Y msg1I
  let prk2e := S.extractDH th2 Z
  S.edhocSigmaMatchedRunner p A pkI skI pkR skR X Y (fun (lbl, d) => S.expand prk2e lbl d) none

/-- **Ideal-branch DDH Reduction (`edhocSigmaToDDHIdeal`)**. -/
@[expose] noncomputable def edhocSigmaToDDHIdeal (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (X Y Z : G) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
  let th2 := S.hashTH2 Y msg1I
  let prk2e := S.extractDH th2 Z
  let uOut ← $ᵗ K
  S.edhocSigmaMatchedRunner p A pkI skI pkR skR X Y
    (fun (lbl, d) => S.expand prk2e lbl d) (some uOut)

/-- **HKDF-Extract `PRK_2e` KDF Reduction (`edhocSigmaToPRK2eKDF`)** (real-key branch). -/
@[expose] def edhocSigmaToPRK2eKDF (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (xy : G × G) (prk2e : K) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  S.edhocSigmaMatchedRunner p A pkI skI pkR skR xy.1 xy.2
    (fun (lbl, d) => S.expand prk2e lbl d) none

/-- **Ideal-branch `PRK_2e` KDF Reduction (`edhocSigmaToPRK2eKDFIdeal`)**. -/
@[expose] noncomputable def edhocSigmaToPRK2eKDFIdeal (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (xy : G × G) (prk2e : K) : Experiment := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let uOut ← $ᵗ K
  S.edhocSigmaMatchedRunner p A pkI skI pkR skR xy.1 xy.2
    (fun (lbl, d) => S.expand prk2e lbl d) (some uOut)

/-- Parameterized `PRK_2e` Expand PRF reduction (`ideal = false` yields the real `PRK_out` branch,
`ideal = true` yields the ideal `uOut` branch). -/
@[expose] noncomputable def edhocSigmaToPRK2ePRFAux (ideal : Bool)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool := do
  let (pkI, skI) ← ProbOracleComp.sample S.sigScheme.keyGen
  let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let X := x • S.g
  let Y := y • S.g
  let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
  let (msg1R, st₁) ← ProbOracleComp.sample (A.phase1 pkI pkR msg1I)
  if msg1R ≠ msg1I then
    return false
  else
    let th2 := S.hashTH2 Y msg1I
    let ks2 ← ProbOracleComp.query (.keystream2, th2)
    let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
    let mac2R ← ProbOracleComp.query (.mac2, ctx2R)
    let sig2 ← ProbOracleComp.sample (S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩)
    let pt2R : EDHOCPlaintext2 CID Cred Sig EAD := ⟨p.cR, p.idCredR, sig2, p.ead2⟩
    let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) := ⟨Y, S.mask2 ks2 pt2R⟩
    let (msg2I, st₂) ← ProbOracleComp.sample (A.phase2 st₁ msg2R)
    if msg2I.gY ≠ Y then
      return false
    else
      let pt2I := S.mask2 ks2 msg2I.ciphertext2
      let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
      let mac2I ← ProbOracleComp.query (.mac2, ctx2I)
      if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
        let th3 := S.hashTH3 th2 pt2I
        let k3 ← ProbOracleComp.query (.k3, th3)
        let iv3 ← ProbOracleComp.query (.iv3, th3)
        let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
        let mac3 ← ProbOracleComp.query (.mac3, ctx3)
        let sig3 ← ProbOracleComp.sample (S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩)
        let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ (some ⟨ct3⟩))
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (A.guess st₃ skI skR (some uOut))
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut ← ProbOracleComp.query (.prkOut, th4)
          ProbOracleComp.sample (A.guess st₃ skI skR (some prkOut))
      else
        let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ none)
        ProbOracleComp.sample (A.guess st₃ skI skR none)

/-- **HKDF-Expand `PRK_2e` PRF Reduction (`edhocSigmaToPRK2ePRF`)** (real `PRK_out` branch). -/
@[expose] noncomputable def edhocSigmaToPRK2ePRF
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool :=
  S.edhocSigmaToPRK2ePRFAux false sampleExp p A

/-- **Ideal-branch `PRK_2e` PRF Reduction (`edhocSigmaToPRK2ePRFIdeal`)**. -/
@[expose] noncomputable def edhocSigmaToPRK2ePRFIdeal
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool :=
  S.edhocSigmaToPRK2ePRFAux true sampleExp p A

end SecurityDefs

/-! ## 3. Concrete Reduction Proofs for EDHOC SIGMA-I -/

section SecurityProofs

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig]
  [Inhabited Sig]
  (S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)

private structure FullTrace (G K D CID Cred EAD PK SK Sig CT3 St₃ : Type) where
  pkI : PK
  skI : SK
  pkR : PK
  skR : SK
  msg1I : EDHOCMsg1 G CID EAD
  msg1R : EDHOCMsg1 G CID EAD
  gYR : G
  gYI : G
  pt2I : EDHOCPlaintext2 CID Cred Sig EAD
  ctx2R : D
  mac2R : K
  ctx2I : D
  mac2I : K
  th3I : D
  ctx3I : D
  mac3I : K
  stR : RespState (q := q) G K D CID Cred EAD
  optInit : Option (EDHOCMsg3 CT3 × EDHOCSession Cred EAD K D)
  optMsg3R : Option (EDHOCMsg3 CT3)
  st₃ : St₃

private def runFullTrace (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    ProbComp (FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) := do
  let (pkI, skI) ← S.sigScheme.keyGen
  let (pkR, skR) ← S.sigScheme.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let msg1I := S.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← M.phase1 pkI pkR msg1I
  let gYR := y • S.g
  let th2R := S.hashTH2 gYR msg1R
  let prk2eR := S.extractDH th2R (y • msg1R.gX)
  let ctx2R := S.hashCtx2 p.cR p.idCredR th2R p.ead2
  let mac2R := S.expand prk2eR .mac2 ctx2R
  let sig2 ← S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
  let (msg2R, stR) := S.resp1WithSig y p.cR p.idCredR p.ead2 msg1R sig2
  let (msg2I, st₂) ← M.phase2 st₁ msg2R
  let th2I := S.hashTH2 msg2I.gY msg1I
  let prk2eI := S.extractDH th2I (x • msg2I.gY)
  let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
  let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
  let mac2I := S.expand prk2eI .mac2 ctx2I
  let th3I := S.hashTH3 th2I pt2I
  let ctx3I := S.hashCtx3 p.idCredI th3I p.ead3
  let mac3I := S.expand prk2eI .mac3 ctx3I
  let optInit ← S.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (optMsg3R, st₃) ← M.phase3 st₂ (optInit.map Prod.fst)
  return ⟨pkI, skI, pkR, skR, msg1I, msg1R, gYR, msg2I.gY, pt2I, ctx2R, mac2R, ctx2I, mac2I,
    th3I, ctx3I, mac3I, stR, optInit, optMsg3R, st₃⟩

omit [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] [Inhabited Sig] in
private theorem closeTo_runFullTrace (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    CloseTo (ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p M))
      (ProbComp.eval (S.runFullTrace sampleExp p M)) ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [runFullTrace, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds keysI keysR
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

private def traceRespForged
    (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
  S.sigScheme.verify tr.pkR ⟨.responder, tr.ctx2I, tr.mac2I⟩ tr.pt2I.sig2 &&
    decide (⟨.responder, tr.ctx2I, tr.mac2I⟩ ≠
      (⟨.responder, tr.ctx2R, tr.mac2R⟩ : EDHOCSignMsg D K))

private def traceMsg2Coll (p : EDHOCSessionParams CID Cred EAD)
    (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
  let b2I : EDHOCMsg2Binding G CID Cred EAD :=
    ⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩
  let b2R : EDHOCMsg2Binding G CID Cred EAD :=
    ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩
  decide (b2I ≠ b2R ∧ S.msg2BindingHash b2I = S.msg2BindingHash b2R)

private def traceInitForged
    (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
  match tr.optMsg3R with
  | none => false
  | some msg3R =>
    match S.aead3.decrypt tr.stR.k3 msg3R.ciphertext3 tr.stR.th3 tr.stR.iv3 with
    | none => false
    | some pt3R =>
      let ctx3R := S.hashCtx3 pt3R.idCredI tr.stR.th3 pt3R.ead3
      let mac3R := S.expand tr.stR.prk3e2m .mac3 ctx3R
      S.sigScheme.verify tr.pkI ⟨.initiator, ctx3R, mac3R⟩ pt3R.sig3 &&
        (if tr.optInit.isSome then
          decide (⟨.initiator, ctx3R, mac3R⟩ ≠
            (⟨.initiator, tr.ctx3I, tr.mac3I⟩ : EDHOCSignMsg D K))
        else true)

private def traceMsg3Coll (p : EDHOCSessionParams CID Cred EAD)
    (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
  match tr.optMsg3R with
  | none => false
  | some msg3R =>
    match S.aead3.decrypt tr.stR.k3 msg3R.ciphertext3 tr.stR.th3 tr.stR.iv3 with
    | none => false
    | some pt3R =>
      let b3R : EDHOCMsg3Binding D Cred EAD := ⟨pt3R.idCredI, tr.stR.th3, pt3R.ead3⟩
      let b3I : EDHOCMsg3Binding D Cred EAD := ⟨p.idCredI, tr.th3I, p.ead3⟩
      decide (b3R ≠ b3I ∧ S.msg3BindingHash b3R = S.msg3BindingHash b3I)

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] [Inhabited Sig] in
private theorem trace_support_invariants (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃}
    (htr : tr ∈ (ProbComp.eval (S.runFullTrace sampleExp p M)).support) :
    tr.ctx2I = S.msg2BindingHash ⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩ ∧
    tr.ctx2R = S.msg2BindingHash ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩ ∧
    tr.ctx3I = S.hashCtx3 p.idCredI tr.th3I p.ead3 ∧
    tr.stR.ead2 = p.ead2 ∧
    (∀ pairI, tr.optInit = some pairI →
      S.sigScheme.verify tr.pkR ⟨.responder, tr.ctx2I, tr.mac2I⟩ tr.pt2I.sig2 = true ∧
      pairI.2.ead2 = tr.pt2I.ead2) := by
  simp only [runFullTrace, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at htr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hopt, _, _, rfl⟩ := htr
  refine ⟨rfl, rfl, rfl, rfl, fun pairI hEq => ?_⟩
  simp only [init2] at hopt
  split_ifs at hopt with hv
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hopt
    obtain ⟨_, _, hRes⟩ := hopt
    rw [hRes] at hEq
    simp only [init2WithSig, hv, ↓reduceIte, Option.some.injEq] at hEq
    cases hEq
    exact ⟨hv, rfl⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hopt
    rw [hopt] at hEq
    cases hEq

private lemma pmf_bind_pure_const {α β : Type} (p : PMF α) (f : α → PMF β)
    (g : α → β → Bool) (c : Bool) (h : ∀ a b, g a b = c) :
    (p.bind fun a => (f a).bind fun b => PMF.pure (g a b)) = PMF.pure c := by
  have h1 : ∀ a, ((f a).bind fun b => PMF.pure (g a b)) = PMF.pure c := fun a => by
    have hg : (fun b => PMF.pure (g a b)) = fun _ => PMF.pure c :=
      funext fun b => congrArg PMF.pure (h a b)
    rw [hg, PMF.bind_const]
  simp_rw [h1, PMF.bind_const]

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq CID]
  [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] in
private theorem eval_oneTimeEufCma_respForger (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    (S.sigScheme.oneTimeEufCmaExperiment
      (S.edhocSigmaToRespSigForger sampleExp p M)).succProbability =
      Game.succProbability ((ProbComp.eval (S.runFullTrace sampleExp p M)).bind fun tr =>
        PMF.pure (S.traceRespForged tr)) := by
  simp only [Signature.Scheme.oneTimeEufCmaExperiment, forgeExperiment,
    edhocSigmaToRespSigForger, runFullTrace, traceRespForged, Experiment.succProbability,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbOracleComp.logOracle,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    Signer.oneTime_nil, Signer.ofSign_apply, freshMessage, List.nil_append, List.map_cons,
    List.map_nil, List.mem_singleton, pmf_norm]
  congr 1
  rw [PMF.bind_comm]
  peel_binds keysI keysR x y p1 sig2 p2
  symm
  apply pmf_bind_pure_const
  intro _ _
  simp only [ne_eq, decide_not]

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq K] [DecidableEq Sig]
  [Inhabited Sig] in
private theorem eval_msg2CRHF (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    crhfCollisionProb S.msg2BindingHash (S.edhocSigmaToMsg2CRHF sampleExp p M) =
      Game.succProbability ((ProbComp.eval (S.runFullTrace sampleExp p M)).bind fun tr =>
        PMF.pure (S.traceMsg2Coll p tr)) := by
  simp only [crhfCollisionProb, edhocSigmaToMsg2CRHF, runFullTrace, resp1, traceMsg2Coll,
    Experiment.succProbability, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  congr 1
  peel_binds keysI keysR x y p1 sig2 p2
  symm
  apply pmf_bind_pure_const
  intro _ _
  rfl

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq K]
  [DecidableEq CID] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_msg3CRHF (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    crhfCollisionProb S.msg3BindingHash (S.edhocSigmaToMsg3CRHF sampleExp p M) =
      Game.succProbability ((ProbComp.eval (S.runFullTrace sampleExp p M)).bind fun tr =>
        PMF.pure (S.traceMsg3Coll p tr)) := by
  simp only [crhfCollisionProb, edhocSigmaToMsg3CRHF, runFullTrace, resp1, traceMsg3Coll,
    Experiment.succProbability, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  congr 1
  peel_binds keysI keysR x y p1 sig2 p2 optInit p3
  cases p3.1 with
  | none =>
    simp only [ProbComp.eval_pure, pmf_norm, ne_eq, not_true_eq_false, false_and, decide_false]
  | some m3 =>
    cases hDec : S.aead3.decrypt (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2.k3
        m3.ciphertext3 (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2.th3
        (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2.iv3 with
    | none =>
      simp only [hDec, ProbComp.eval_pure, pmf_norm, ne_eq, not_true_eq_false, false_and,
        decide_false]
    | some pt3R =>
      simp only [hDec, ProbComp.eval_pure, pmf_norm]

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq CID]
  [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] in
private theorem succProb_traceInitForged_le (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    Game.succProbability ((ProbComp.eval (S.runFullTrace sampleExp p M)).bind fun tr =>
      PMF.pure (S.traceInitForged tr)) ≤
    (S.sigScheme.oneTimeEufCmaExperiment
      (S.edhocSigmaToInitSigForger sampleExp p M)).succProbability := by
  have hStep (pkI : PK) (stR : RespState (q := q) G K D CID Cred EAD)
      (optM3 : Option (EDHOCMsg3 CT3)) (log : List (EDHOCSignMsg D K × Sig))
      (o : EDHOCSignMsg D K → List (EDHOCSignMsg D K × Sig) →
        PMF (Sig × List (EDHOCSignMsg D K × Sig)))
      (predL : EDHOCSignMsg D K → Bool)
      (hPred : ∀ m, predL m = decide (m ∉ log.map Prod.fst)) :
      Game.succProbability (PMF.pure (match optM3 with
        | none => false
        | some msg3R => match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
          | none => false
          | some pt3R =>
            let ctx3R := S.hashCtx3 pt3R.idCredI stR.th3 pt3R.ead3
            let mac3R := S.expand stR.prk3e2m .mac3 ctx3R
            S.sigScheme.verify pkI ⟨.initiator, ctx3R, mac3R⟩ pt3R.sig3 &&
              predL ⟨.initiator, ctx3R, mac3R⟩)) ≤
      Game.succProbability ((ProbOracleComp.runWith o (match optM3 with
        | none => pure (⟨.initiator, stR.th3, stR.k3⟩, default)
        | some msg3R => match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
          | none => pure (⟨.initiator, stR.th3, stR.k3⟩, default)
          | some pt3R =>
            let ctx3R := S.hashCtx3 pt3R.idCredI stR.th3 pt3R.ead3
            pure (⟨.initiator, ctx3R, S.expand stR.prk3e2m .mac3 ctx3R⟩, pt3R.sig3)) log).bind
        fun x => PMF.pure (S.sigScheme.verify pkI x.1.1 x.1.2 &&
          decide (x.1.1 ∉ x.2.map Prod.fst))) := by
    cases optM3 with
    | none => simp [Game.succProbability]
    | some msg3R =>
      dsimp only
      cases S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
      | none => simp [Game.succProbability]
      | some pt3R =>
        simp only [ProbOracleComp.runWith_pure, pmf_norm, hPred]
        exact le_rfl
  simp only [Signature.Scheme.oneTimeEufCmaExperiment, forgeExperiment,
    edhocSigmaToInitSigForger, runFullTrace, resp1, init2, traceInitForged,
    Experiment.succProbability, ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
    ProbOracleComp.logOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, freshMessage, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun keysI _ =>
    Game.succProbability_bind_mono_on_support _ fun keysR _ =>
    Game.succProbability_bind_mono_on_support _ fun x _ =>
    Game.succProbability_bind_mono_on_support _ fun y _ =>
    Game.succProbability_bind_mono_on_support _ fun p1 _ =>
    Game.succProbability_bind_mono_on_support _ fun sig2 _ =>
    Game.succProbability_bind_mono_on_support _ fun p2 _ => ?_
  split_ifs with hv
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Signer.oneTime_nil, Signer.ofSign_apply, List.nil_append, init2WithSig, hv, ↓reduceIte,
      Option.isSome_some, pmf_norm]
    refine Game.succProbability_bind_mono_on_support _ fun sig3 _ =>
      Game.succProbability_bind_mono_on_support _ fun p3 _ =>
        hStep keysI.1 (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2 p3.1 _ _
          (fun m => decide (m ≠ _)) fun m => by
            simp only [List.map_cons, List.map_nil, List.mem_singleton, ne_eq]
  · simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, Option.map_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, pmf_norm]
    refine Game.succProbability_bind_mono_on_support _ fun p3 _ =>
      hStep keysI.1 (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2 p3.1 _ _
        (fun _ => true) fun _ => by
          simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, decide_true]

omit [NeZero q] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq Sig] [Inhabited Sig] in
private theorem consistency_pointwise (sampleExp : ProbComp (ZMod q))
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃}
    (htr : tr ∈ (ProbComp.eval (S.runFullTrace sampleExp p M)).support)
    {pairI : EDHOCMsg3 CT3 × EDHOCSession Cred EAD K D} {msg3R : EDHOCMsg3 CT3}
    {sessR : EDHOCSession Cred EAD K D}
    (hInit : tr.optInit = some pairI) (hM3 : tr.optMsg3R = some msg3R)
    (hResp : S.resp2 tr.pkI tr.stR msg3R = some sessR)
    (hDisagree :
      (⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩ :
        EDHOCMsg2Binding G CID Cred EAD) ≠ ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩ ∨
      sessR.peerIdCred ≠ p.idCredI ∨ sessR.ead3 ≠ p.ead3 ∨ pairI.2.ead2 ≠ sessR.ead2) :
    (S.traceRespForged tr || S.traceMsg2Coll p tr) = true ∨
    (S.traceInitForged tr || S.traceMsg3Coll p tr) = true := by
  obtain ⟨hCtx2I, hCtx2R, hCtx3I, hEad2R, hInv⟩ := S.trace_support_invariants sampleExp p M htr
  obtain ⟨hVer2, hEad2I⟩ := hInv pairI hInit
  let b2I : EDHOCMsg2Binding G CID Cred EAD :=
    ⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩
  let b2R : EDHOCMsg2Binding G CID Cred EAD := ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩
  simp only [resp2] at hResp
  cases hDec : S.aead3.decrypt tr.stR.k3 msg3R.ciphertext3 tr.stR.th3 tr.stR.iv3 with
  | none => simp [hDec] at hResp
  | some pt3R =>
    simp only [hDec] at hResp
    split_ifs at hResp with hv3
    simp only [Option.some.injEq] at hResp
    subst hResp
    by_cases hb2 : b2I = b2R
    · have hEad2 : pairI.2.ead2 = tr.stR.ead2 := by
        rw [hEad2I, hEad2R]
        exact congrArg EDHOCMsg2Binding.ead2 hb2
      have hb3Ne : (⟨pt3R.idCredI, tr.stR.th3, pt3R.ead3⟩ : EDHOCMsg3Binding D Cred EAD) ≠
          ⟨p.idCredI, tr.th3I, p.ead3⟩ := fun hEq => by
        rcases hDisagree with h | h | h | h
        · exact h hb2
        · exact h (congrArg EDHOCMsg3Binding.idCredI hEq)
        · exact h (congrArg EDHOCMsg3Binding.ead3 hEq)
        · exact h hEad2
      right
      by_cases hc3 : S.msg3BindingHash ⟨pt3R.idCredI, tr.stR.th3, pt3R.ead3⟩ =
          S.msg3BindingHash ⟨p.idCredI, tr.th3I, p.ead3⟩
      · simp only [traceMsg3Coll, hM3, hDec, hb3Ne, hc3, ne_eq, not_false_eq_true, and_self,
          decide_true, Bool.or_true]
      · have hMsgNe : (⟨.initiator, S.hashCtx3 pt3R.idCredI tr.stR.th3 pt3R.ead3,
            S.expand tr.stR.prk3e2m .mac3 (S.hashCtx3 pt3R.idCredI tr.stR.th3 pt3R.ead3)⟩ :
            EDHOCSignMsg D K) ≠ ⟨.initiator, tr.ctx3I, tr.mac3I⟩ := fun hEq =>
          hc3 (by simpa only [msg3BindingHash, hCtx3I] using
            congrArg EDHOCSignMsg.contextDigest hEq)
        simp only [traceInitForged, hM3, hDec, hInit, Option.isSome_some, ↓reduceIte,
          hv3, decide_eq_true hMsgNe, Bool.true_and, Bool.true_or]
    · left
      by_cases hc2 : S.msg2BindingHash b2I = S.msg2BindingHash b2R
      · simp only [traceMsg2Coll, b2I, b2R] at hc2 hb2 ⊢
        simp only [hb2, hc2, ne_eq, not_false_eq_true, and_self, decide_true, Bool.or_true]
      · have hMsgNe : (⟨.responder, tr.ctx2I, tr.mac2I⟩ : EDHOCSignMsg D K) ≠
            ⟨.responder, tr.ctx2R, tr.mac2R⟩ := fun hEq =>
          hc2 (by
            rw [← hCtx2I, ← hCtx2R]
            exact congrArg EDHOCSignMsg.contextDigest hEq)
        simp only [traceRespForged, hVer2, decide_eq_true hMsgNe, Bool.true_and, Bool.true_or]

omit [Fintype K] [Nonempty K] [Fintype D] [DecidableEq Sig] in
/-- **Active EDHOC SIGMA-I Mutual Authentication & Transcript Consistency Reduction:**
for any active MITM `M` and exponent sampler `sampleExp` within `CloseTo δ` of uniform `ZMod q`,
the probability that honest Initiator and Responder both accept while disagreeing on `message_1`,
`G_Y`, `C_R`, `ID_CRED_R`, `EAD_2`, `ID_CRED_I`, or `EAD_3` is bounded by responder and initiator
1-time EUF-CMA plus `context_2` and `context_3` collision resistance (plus `2 * δ`). -/
theorem edhocSigma_transcriptConsistency_adv_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    (S.edhocSigmaConsistencyExperiment p M).succProbability ≤
      (S.sigScheme.oneTimeEufCmaExperiment
        (S.edhocSigmaToRespSigForger sampleExp p M)).succProbability +
      crhfCollisionProb S.msg2BindingHash (S.edhocSigmaToMsg2CRHF sampleExp p M) +
      (S.sigScheme.oneTimeEufCmaExperiment
        (S.edhocSigmaToInitSigForger sampleExp p M)).succProbability +
      crhfCollisionProb S.msg3BindingHash (S.edhocSigmaToMsg3CRHF sampleExp p M) +
      2 * δ := by
  let winPred (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
    match tr.optInit, tr.optMsg3R with
    | some (_, sessI), some msg3R =>
      match S.resp2 tr.pkI tr.stR msg3R with
      | some sessR =>
        let b2I : EDHOCMsg2Binding G CID Cred EAD :=
          ⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩
        let b2R : EDHOCMsg2Binding G CID Cred EAD :=
          ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩
        decide (b2I ≠ b2R ∨ sessR.peerIdCred ≠ p.idCredI ∨
          sessR.ead3 ≠ p.ead3 ∨ sessI.ead2 ≠ sessR.ead2)
      | none => false
    | _, _ => false
  have hExpEq :
      (S.edhocSigmaConsistencyExperiment p M).succProbability =
        Game.succProbability ((ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p M)).bind fun tr =>
          PMF.pure (winPred tr)) := by
    simp only [edhocSigmaConsistencyExperiment, runFullTrace, resp1, Experiment.succProbability,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, winPred]
    congr 1
    peel_binds keysI keysR x y p1 sig2 p2 optInit p3
    rcases optInit with _ | ⟨_, _⟩
    · simp only [ProbComp.eval_pure]
    · cases p3.1 with
      | none => simp only [ProbComp.eval_pure]
      | some m3 =>
        cases hResp : S.resp2 keysI.1 (S.resp1WithSig y p.cR p.idCredR p.ead2 p1.1 sig2).2 m3 <;>
          simp only [hResp, ProbComp.eval_pure]
  have hShift :
      Game.succProbability ((ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p M)).bind fun tr =>
          PMF.pure (winPred tr)) ≤
        Game.succProbability ((ProbComp.eval (S.runFullTrace sampleExp p M)).bind fun tr =>
          PMF.pure (winPred tr)) + 2 * δ :=
    Game.succProbability_le_add_of_advantage_le <|
      Game.advantage_bind_le_of_closeTo (S.closeTo_runFullTrace sampleExp hExp p M)
        (fun tr => PMF.pure (winPred tr))
  have hPoint : ∀ tr ∈ (ProbComp.eval (S.runFullTrace sampleExp p M)).support,
      winPred tr = true →
        (S.traceRespForged tr || S.traceMsg2Coll p tr) = true ∨
        (S.traceInitForged tr || S.traceMsg3Coll p tr) = true := by
    intro tr htr hwin
    rcases hInit : tr.optInit with _ | pairI <;> rcases hM3 : tr.optMsg3R with _ | msg3R
    · simp [winPred, hInit] at hwin
    · simp [winPred, hInit] at hwin
    · simp [winPred, hInit, hM3] at hwin
    · cases hResp : S.resp2 tr.pkI tr.stR msg3R with
      | none => simp [winPred, hInit, hM3, hResp] at hwin
      | some sessR =>
        simp only [winPred, hInit, hM3, hResp, decide_eq_true_eq] at hwin
        exact S.consistency_pointwise sampleExp p M htr hInit hM3 hResp hwin
  have hSplit1 := Game.succProbability_bind_pure_le_add _ hPoint
  have hSplit2 := Game.succProbability_bind_pure_le_add
    (ProbComp.eval (S.runFullTrace sampleExp p M))
    (f := fun tr => S.traceRespForged tr || S.traceMsg2Coll p tr)
    (g₁ := S.traceRespForged) (g₂ := S.traceMsg2Coll p) fun _ _ h => Bool.or_eq_true_iff.mp h
  have hSplit3 := Game.succProbability_bind_pure_le_add
    (ProbComp.eval (S.runFullTrace sampleExp p M))
    (f := fun tr => S.traceInitForged tr || S.traceMsg3Coll p tr)
    (g₁ := S.traceInitForged) (g₂ := S.traceMsg3Coll p) fun _ _ h => Bool.or_eq_true_iff.mp h
  rw [hExpEq]
  refine hShift.trans ?_
  rw [S.eval_oneTimeEufCma_respForger sampleExp p M, S.eval_msg2CRHF sampleExp p M,
    S.eval_msg3CRHF sampleExp p M]
  have hInitLe := S.succProb_traceInitForged_le sampleExp p M
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ _ + _ := hSplit1
    _ ≤ (_ + _) + (_ + _) := add_le_add hSplit2 hSplit3
    _ ≤ (_ + _) + (_ + _) := add_le_add le_rfl (add_le_add hInitLe le_rfl)
    _ = _ := by ring

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype D] [DecidableEq G] [DecidableEq K]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] [Inhabited Sig] in
private lemma eval_edhocSigmaToPRK2ePRFAux_tail (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (keysI keysR : PK × SK) (th2 : D) (pt2I : EDHOCPlaintext2 CID Cred Sig EAD) (st₂ : St₂)
    (cache : List ((EDHOCLabel × D) × K))
    (hCache : ∀ entry ∈ cache, entry.1.1 = .keystream2 ∨ entry.1.1 = .mac2)
    (mac2I : K) :
    (ProbOracleComp.runWith (memoize fun _ : EDHOCLabel × D => PMF.uniformOfFintype K)
      (if S.sigScheme.verify keysR.1
          ⟨.responder, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2, mac2I⟩ pt2I.sig2 then do
        let th3 := S.hashTH3 th2 pt2I
        let k3 ← ProbOracleComp.query (.k3, th3)
        let iv3 ← ProbOracleComp.query (.iv3, th3)
        let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
        let mac3 ← ProbOracleComp.query (.mac3, ctx3)
        let sig3 ← ProbOracleComp.sample (S.sigScheme.sign keysI.2 ⟨.initiator, ctx3, mac3⟩)
        let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ (some ⟨ct3⟩))
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (A.guess st₃ keysI.2 keysR.2 (some uOut))
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut ← ProbOracleComp.query (.prkOut, th4)
          ProbOracleComp.sample (A.guess st₃ keysI.2 keysR.2 (some prkOut))
      else do
        let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ none)
        ProbOracleComp.sample (A.guess st₃ keysI.2 keysR.2 none))
      cache).map Prod.fst =
    (if S.sigScheme.verify keysR.1
        ⟨.responder, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2, mac2I⟩ pt2I.sig2 then
      let th3 := S.hashTH3 th2 pt2I
      (PMF.uniformOfFintype K).bind fun k3 =>
        (PMF.uniformOfFintype K).bind fun iv3 =>
          let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
          (PMF.uniformOfFintype K).bind fun mac3 =>
            (ProbComp.eval (S.sigScheme.sign keysI.2 ⟨.initiator, ctx3, mac3⟩)).bind fun sig3 =>
              let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
              let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
              (ProbComp.eval (A.phase3 st₂ (some ⟨ct3⟩))).bind fun p3 =>
                (PMF.uniformOfFintype K).bind fun uOut =>
                  ProbComp.eval (A.guess p3.2 keysI.2 keysR.2 (some uOut))
    else
      (ProbComp.eval (A.phase3 st₂ none)).bind fun p3 =>
        ProbComp.eval (A.guess p3.2 keysI.2 keysR.2 none)) := by
  have hMiss (lbl : EDHOCLabel) (d : D) (hNe1 : lbl ≠ .keystream2) (hNe2 : lbl ≠ .mac2) :
      cache.lookup (lbl, d) = none := by
    induction cache with
    | nil => rfl
    | cons hd tl ih =>
      have hhd := hCache hd List.mem_cons_self
      have hne : ((lbl, d) == hd.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        rcases hhd with h | h
        · exact hNe1 ((congrArg Prod.fst hEq).trans h)
        · exact hNe2 ((congrArg Prod.fst hEq).trans h)
      simp only [List.lookup, hne]
      exact ih fun e he => hCache e (List.mem_cons_of_mem _ he)
  by_cases hv : S.sigScheme.verify keysR.1
      ⟨.responder, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2, mac2I⟩ pt2I.sig2 = true
  · cases ideal
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, memoize, List.lookup,
        hMiss .k3 _ (by decide) (by decide), hMiss .iv3 _ (by decide) (by decide),
        hMiss .mac3 _ (by decide) (by decide), hMiss .prkOut _ (by decide) (by decide),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.iv3 ≠ EDHOCLabel.k3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac3 ≠ EDHOCLabel.iv3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac3 ≠ EDHOCLabel.k3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.prkOut ≠ EDHOCLabel.mac3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.prkOut ≠ EDHOCLabel.iv3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.prkOut ≠ EDHOCLabel.k3),
        PMF.map_bind, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]
    · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, memoize, List.lookup,
        hMiss .k3 _ (by decide) (by decide), hMiss .iv3 _ (by decide) (by decide),
        hMiss .mac3 _ (by decide) (by decide),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.iv3 ≠ EDHOCLabel.k3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac3 ≠ EDHOCLabel.iv3),
        edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac3 ≠ EDHOCLabel.k3),
        ProbComp.eval_uniform, PMF.map_bind, pmf_norm,
        show (fun x : Bool => x) = id from rfl, PMF.map_id]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.map_bind, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]

omit [NeZero q] [DecidableEq K] [DecidableEq Cred] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_edhocSigmaToPRK2ePRFAux_ideal
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    ProbComp.eval (PRF.idealExperiment (S.edhocSigmaToPRK2ePRF sampleExp p A)) =
      ProbComp.eval (PRF.idealExperiment (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A)) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [edhocSigmaToPRK2ePRF, edhocSigmaToPRK2ePRFIdeal, edhocSigmaToPRK2ePRFAux,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, pmf_norm]
  peel_binds keysI keysR x y p1
  by_cases h1 : p1.1 = ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, memoize, List.lookup,
      edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac2 ≠ EDHOCLabel.keystream2),
      PMF.map_bind, pmf_norm]
    peel_binds ks2 mac2R sig2 p2
    by_cases h2 : p2.1.gY = y • S.g
    · simp only [h2, not_true_eq_false, ↓reduceIte]
      set th2 := S.hashTH2 (y • S.g) ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩
      set pt2I := S.mask2 ks2 p2.1.ciphertext2
      by_cases hCtx : S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2 =
            S.hashCtx2 p.cR p.idCredR th2 p.ead2
      · have hBeqPair :
            ((EDHOCLabel.mac2, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2) ==
             (EDHOCLabel.mac2, S.hashCtx2 p.cR p.idCredR th2 p.ead2)) = true := by
          rw [hCtx, beq_self_eq_true]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, memoize,
          List.lookup, hBeqPair, pmf_norm]
        have hTbl : ∀ e ∈ [((EDHOCLabel.mac2, S.hashCtx2 p.cR p.idCredR th2 p.ead2), mac2R),
            ((EDHOCLabel.keystream2, th2), ks2)], e.1.1 = .keystream2 ∨ e.1.1 = .mac2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl) <;> [exact Or.inr rfl; exact Or.inl rfl]
        have hF := S.eval_edhocSigmaToPRK2ePRFAux_tail false p A keysI keysR th2 pt2I p2.2
          _ hTbl mac2R
        have hT := S.eval_edhocSigmaToPRK2ePRFAux_tail true p A keysI keysR th2 pt2I p2.2
          _ hTbl mac2R
        simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
        exact hF.trans hT.symm
      · have hNePair :
            (EDHOCLabel.mac2, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2) ≠
            (EDHOCLabel.mac2, S.hashCtx2 p.cR p.idCredR th2 p.ead2) :=
          fun hEq => hCtx (congrArg Prod.snd hEq)
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, memoize,
          List.lookup, beq_eq_false_iff_ne.mpr hNePair,
          edhocLabel_pair_beq_false (by decide : EDHOCLabel.mac2 ≠ EDHOCLabel.keystream2),
          PMF.map_bind, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun mac2I _ => ?_
        have hTbl : ∀ e ∈
            [((EDHOCLabel.mac2, S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2), mac2I),
            ((EDHOCLabel.mac2, S.hashCtx2 p.cR p.idCredR th2 p.ead2), mac2R),
            ((EDHOCLabel.keystream2, th2), ks2)], e.1.1 = .keystream2 ∨ e.1.1 = .mac2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl | rfl) <;> [exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl]
        have hF := S.eval_edhocSigmaToPRK2ePRFAux_tail false p A keysI keysR th2 pt2I p2.2
          _ hTbl mac2I
        have hT := S.eval_edhocSigmaToPRK2ePRFAux_tail true p A keysI keysR th2 pt2I p2.2
          _ hTbl mac2I
        simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
        exact hF.trans hT.symm
    · simp only [h2, not_false_eq_true, ↓reduceIte]
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype D] [DecidableEq K]
  [DecidableEq D] [DecidableEq Cred] [DecidableEq Sig] [Inhabited Sig] in
private theorem eval_edhocSigmaMatchedRunner_leaf (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (pkI : PK) (skI : SK) (pkR : PK) (skR : SK) (X Y : G) (f : EDHOCLabel × D → K) :
    (if ideal then
      (PMF.uniformOfFintype K).bind fun uOut =>
        ProbComp.eval (S.edhocSigmaMatchedRunner p A pkI skI pkR skR X Y f (some uOut))
    else
      ProbComp.eval (S.edhocSigmaMatchedRunner p A pkI skI pkR skR X Y f none)) =
    (ProbComp.eval (A.phase1 pkI pkR ⟨p.method, p.suite, X, p.cI, p.ead1⟩)).bind fun p1 =>
      if p1.1 ≠ ⟨p.method, p.suite, X, p.cI, p.ead1⟩ then PMF.pure false
      else
        let th2 := S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩
        let ks2 := f (.keystream2, th2)
        let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
        let mac2R := f (.mac2, ctx2R)
        (ProbComp.eval (S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩)).bind fun sig2 =>
          let pt2R : EDHOCPlaintext2 CID Cred Sig EAD := ⟨p.cR, p.idCredR, sig2, p.ead2⟩
          let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) := ⟨Y, S.mask2 ks2 pt2R⟩
          (ProbComp.eval (A.phase2 p1.2 msg2R)).bind fun p2 =>
            if p2.1.gY ≠ Y then PMF.pure false
            else
              let pt2I := S.mask2 ks2 p2.1.ciphertext2
              let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
              let mac2I := f (.mac2, ctx2I)
              if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
                let th3 := S.hashTH3 th2 pt2I
                let k3 := f (.k3, th3)
                let iv3 := f (.iv3, th3)
                let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
                let mac3 := f (.mac3, ctx3)
                (ProbComp.eval (S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩)).bind fun sig3 =>
                  let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
                  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
                  (ProbComp.eval (A.phase3 p2.2 (some ⟨ct3⟩))).bind fun p3 =>
                    if ideal then
                      (PMF.uniformOfFintype K).bind fun uOut =>
                        ProbComp.eval (A.guess p3.2 skI skR (some uOut))
                    else
                      let th4 := S.hashTH4 th3 pt3
                      let prkOut := f (.prkOut, th4)
                      ProbComp.eval (A.guess p3.2 skI skR (some prkOut))
              else
                (ProbComp.eval (A.phase3 p2.2 none)).bind fun p3 =>
                  ProbComp.eval (A.guess p3.2 skI skR none) := by
  cases ideal
  · simp only [Bool.false_eq_true, ↓reduceIte, edhocSigmaMatchedRunner, ProbComp.eval_bind]
    peel_binds p1
    split_ifs
    · simp only [ProbComp.eval_pure]
    · simp only [ProbComp.eval_bind]
      peel_binds sig2 p2
      split_ifs
      · simp only [ProbComp.eval_pure]
      · simp only [ProbComp.eval_bind]
      · simp only [ProbComp.eval_bind]
  · symm
    simp only [↓reduceIte, edhocSigmaMatchedRunner, ProbComp.eval_bind]
    peel_binds p1
    split_ifs
    · simp only [ProbComp.eval_pure, PMF.bind_const]
    · peel_binds sig2 p2
      split_ifs
      · simp only [ProbComp.eval_pure, PMF.bind_const]
      · peel_binds sig3 p3
        rfl
      · peel_binds p3
        simp only [PMF.bind_const]

omit [Fintype D] [DecidableEq K] [DecidableEq D] [DecidableEq Cred] [DecidableEq Sig]
  [Inhabited Sig] in
private theorem eval_matched_eq_ddhReal (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    ((ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).bind fun tr =>
      if decide (tr.msg1R = tr.msg1I ∧ tr.gYI = tr.gYR) then
        match tr.optInit with
        | none => ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR none)
        | some (_, sessI) =>
          if ideal then
            (PMF.uniformOfFintype K).bind fun uOut =>
              ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR (some uOut))
          else
            ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR (some sessI.prkOut))
      else PMF.pure false) =
    ProbComp.eval (ddhRealExperiment q S.g
      (if ideal then S.edhocSigmaToDDHIdeal p A else S.edhocSigmaToDDH p A)) := by
  have hRhs : ∀ x y : ZMod q,
      ProbComp.eval ((if ideal then S.edhocSigmaToDDHIdeal p A else S.edhocSigmaToDDH p A)
        (x • S.g) (y • S.g) ((x * y) • S.g)) =
      (ProbComp.eval S.sigScheme.keyGen).bind fun keysI =>
        (ProbComp.eval S.sigScheme.keyGen).bind fun keysR =>
          let f := fun (lbl, d) =>
            S.expand (S.extractDH (S.hashTH2 (y • S.g) ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩)
              ((x * y) • S.g)) lbl d
          if ideal then
            (PMF.uniformOfFintype K).bind fun uOut =>
              ProbComp.eval (S.edhocSigmaMatchedRunner p A keysI.1 keysI.2 keysR.1 keysR.2
                (x • S.g) (y • S.g) f (some uOut))
          else
            ProbComp.eval (S.edhocSigmaMatchedRunner p A keysI.1 keysI.2 keysR.1 keysR.2
              (x • S.g) (y • S.g) f none) := fun x y => by
    cases ideal <;>
      simp only [Bool.false_eq_true, ↓reduceIte, edhocSigmaToDDH, edhocSigmaToDDHIdeal,
        ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [runFullTrace, ddhRealExperiment, init1, resp1WithSig, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, hRhs]
  peel_binds keysI keysR x y
  rw [S.eval_edhocSigmaMatchedRunner_leaf ideal p A keysI.1 keysI.2 keysR.1 keysR.2
    (x • S.g) (y • S.g)]
  peel_binds p1
  by_cases h1 : p1.1 = ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩
  · have hdhR : y • (x • S.g) = (x * y) • S.g := by rw [smul_smul, mul_comm]
    simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, hdhR, pmf_norm]
    peel_binds sig2 p2
    by_cases h2 : p2.1.gY = y • S.g
    · have hdhI : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
      simp only [h2, not_true_eq_false, ↓reduceIte, hdhI, and_self, decide_true, init2]
      cases ideal
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hv
        · simp only [init2WithSig, h2, hdhI, hv, ↓reduceIte, Option.map_some,
            ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
        · simp only [ProbComp.eval_pure, pmf_norm, Option.map_none]
      · simp only [↓reduceIte]
        split_ifs with hv
        · simp only [init2WithSig, h2, hdhI, hv, ↓reduceIte, Option.map_some, ProbComp.eval_bind,
            ProbComp.eval_pure, pmf_norm]
        · simp only [ProbComp.eval_pure, pmf_norm, Option.map_none]
    · simp only [h2, not_false_eq_true, ↓reduceIte, and_false, decide_false, Bool.false_eq_true]
      simp_rw [PMF.bind_const]
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, false_and, decide_false,
      Bool.false_eq_true]
    simp_rw [PMF.bind_const]

omit [Fintype D] [DecidableEq K] [DecidableEq D] [DecidableEq Cred] [DecidableEq Sig]
  [Inhabited Sig] in
private theorem edhocSigma_kdfIdeal_to_prfReal_adv_le (ideal : Bool)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g)
    Game.advantage
      (KeyDerivation.idealOutput src (fun (gX, gY, _) => (gX, gY)) (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval
          (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A xy k
           else S.edhocSigmaToPRK2eKDF p A xy k)))
      (ProbComp.eval (PRF.realExperiment
        (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A))) ≤ 2 * δ := by
  intro src
  have hEq1 :
      KeyDerivation.idealOutput src (fun (gX, gY, _) => (gX, gY)) (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval
          (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A xy k
           else S.edhocSigmaToPRK2eKDF p A xy k)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype K).bind fun k =>
            ProbComp.eval (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A (x • S.g, y • S.g) k
              else S.edhocSigmaToPRK2eKDF p A (x • S.g, y • S.g) k) := by
    simp only [KeyDerivation.idealOutput, src, pmf_norm, PMF.bind_const]
  have hEq2 :
      ProbComp.eval (PRF.realExperiment
        (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A)) =
      (ProbComp.eval sampleExp).bind fun x =>
        (ProbComp.eval sampleExp).bind fun y =>
          (PMF.uniformOfFintype K).bind fun k =>
            ProbComp.eval (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A (x • S.g, y • S.g) k
              else S.edhocSigmaToPRK2eKDF p A (x • S.g, y • S.g) k) := by
    have hKdf : ∀ (x y : ZMod q) (k : K),
        ProbComp.eval (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A (x • S.g, y • S.g) k
          else S.edhocSigmaToPRK2eKDF p A (x • S.g, y • S.g) k) =
        (ProbComp.eval S.sigScheme.keyGen).bind fun keysI =>
          (ProbComp.eval S.sigScheme.keyGen).bind fun keysR =>
            if ideal then
              (PMF.uniformOfFintype K).bind fun uOut =>
                ProbComp.eval (S.edhocSigmaMatchedRunner p A keysI.1 keysI.2 keysR.1 keysR.2
                  (x • S.g) (y • S.g) (fun (lbl, d) => S.expand k lbl d) (some uOut))
            else
              ProbComp.eval (S.edhocSigmaMatchedRunner p A keysI.1 keysI.2 keysR.1 keysR.2
                (x • S.g) (y • S.g) (fun (lbl, d) => S.expand k lbl d) none) := fun x y k => by
      cases ideal <;>
        simp only [Bool.false_eq_true, ↓reduceIte, edhocSigmaToPRK2eKDF, edhocSigmaToPRK2eKDFIdeal,
          ProbComp.eval_bind, ProbComp.eval_uniform]
    simp only [PRF.realExperiment, edhocSigmaToPRK2ePRFAux, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm, hKdf]
    peel_binds k keysI keysR x y
    rw [S.eval_edhocSigmaMatchedRunner_leaf ideal p A keysI.1 keysI.2 keysR.1 keysR.2
      (x • S.g) (y • S.g)]
    peel_binds p1
    by_cases h1 : p1.1 = ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩
    · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_sample, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm]
      peel_binds sig2 p2
      by_cases h2 : p2.1.gY = y • S.g
      · simp only [h2, not_true_eq_false, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
        split_ifs <;>
          simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
            ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      · simp only [h2, not_false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
    · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
  rw [hEq1, hEq2]
  have hc : CloseTo
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun y => (x, y))
      ((ProbComp.eval sampleExp).bind fun x =>
        (ProbComp.eval sampleExp).map fun y => (x, y))
      ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.map _
  simpa only [pmf_norm] using
    Game.advantage_bind_le_of_closeTo hc
      (fun xy => (PMF.uniformOfFintype K).bind fun k =>
        ProbComp.eval (if ideal then S.edhocSigmaToPRK2eKDFIdeal p A (xy.1 • S.g, xy.2 • S.g) k
          else S.edhocSigmaToPRK2eKDF p A (xy.1 • S.g, xy.2 • S.g) k))

omit [DecidableEq K] [DecidableEq Cred] [DecidableEq Sig] [Inhabited Sig] in
private theorem edhocSigma_matched_adv_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g)
    let info : G × G × G → G × G := fun (gX, gY, _) => (gX, gY)
    let drv : G × G × G → K := fun (gX, gY, gZ) =>
      S.extractDH (S.hashTH2 gY ⟨p.method, p.suite, gX, p.cI, p.ead1⟩) gZ
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (S.edhocSigmaToDDH p A)))
      (ProbComp.eval (ddhRealExperiment q S.g (S.edhocSigmaToDDHIdeal p A))) ≤
      ddhAdvantage q S.g (S.edhocSigmaToDDH p A) +
      KeyDerivation.advantage src info drv (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p A xy k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRF sampleExp p A) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A) +
      KeyDerivation.advantage src info drv (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p A xy k)) +
      ddhAdvantage q S.g (S.edhocSigmaToDDHIdeal p A) +
      4 * δ := by
  intro src info drv
  have hR_DDH_KDF :
      ProbComp.eval (ddhRandomExperiment q S.g (S.edhocSigmaToDDH p A)) =
        KeyDerivation.realOutput src info drv
          (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p A xy k)) := by
    simp only [ddhRandomExperiment, edhocSigmaToDDH, edhocSigmaToPRK2eKDF,
      KeyDerivation.realOutput, src, info, drv, ProbComp.eval_bind, ProbComp.eval_uniform,
      pmf_norm]
  have hI_DDH_KDF :
      ProbComp.eval (ddhRandomExperiment q S.g (S.edhocSigmaToDDHIdeal p A)) =
        KeyDerivation.realOutput src info drv
          (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p A xy k)) := by
    simp only [ddhRandomExperiment, edhocSigmaToDDHIdeal, edhocSigmaToPRK2eKDFIdeal,
      KeyDerivation.realOutput, src, info, drv, ProbComp.eval_bind, ProbComp.eval_uniform,
      pmf_norm]
  have hR_KDF_PRF := S.edhocSigma_kdfIdeal_to_prfReal_adv_le false sampleExp hExp p A
  have hI_KDF_PRF := S.edhocSigma_kdfIdeal_to_prfReal_adv_le true sampleExp hExp p A
  simp only [Bool.false_eq_true, ↓reduceIte] at hR_KDF_PRF
  simp only [↓reduceIte] at hI_KDF_PRF
  have hIdealEq := S.eval_edhocSigmaToPRK2ePRFAux_ideal sampleExp p A
  change Game.advantage (KeyDerivation.idealOutput src info (PMF.uniformOfFintype K)
      (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p A xy k)))
      (ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRF sampleExp p A))) ≤ 2 * δ at hR_KDF_PRF
  change Game.advantage (KeyDerivation.idealOutput src info (PMF.uniformOfFintype K)
      (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p A xy k)))
      (ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A))) ≤ 2 * δ at hI_KDF_PRF
  game_trans [
    ProbComp.eval (ddhRandomExperiment q S.g (S.edhocSigmaToDDH p A)),
    KeyDerivation.idealOutput src info (PMF.uniformOfFintype K)
      (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p A xy k)),
    ProbComp.eval (PRF.realExperiment
      (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.edhocSigmaToPRK2ePRF sampleExp p A)),
    ProbComp.eval (PRF.idealExperiment (S.edhocSigmaToPRK2ePRF sampleExp p A)),
    ProbComp.eval (PRF.realExperiment
      (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A)),
    KeyDerivation.idealOutput src info (PMF.uniformOfFintype K)
      (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p A xy k)),
    ProbComp.eval (ddhRandomExperiment q S.g (S.edhocSigmaToDDHIdeal p A))]
    using [
      le_rfl,
      by rw [hR_DDH_KDF],
      hR_KDF_PRF,
      le_rfl,
      by rw [hIdealEq, Game.advantage_comm],
      hI_KDF_PRF,
      by rw [hI_DDH_KDF, Game.advantage_comm],
      (Game.advantage_comm _ _).le]
  exact le_of_eq (by
    simp only [ddhAdvantage, KeyDerivation.advantage, PRF.advantage, Experiment.advantage]
    ring)

omit [DecidableEq Sig] in
/-- **Active Forward-Secret `PRK_out` Session-Key Indistinguishability for RFC 9528 EDHOC SIGMA-I:**
against any active MITM `A` who tampers with `message_1` through `message_3` and learns BOTH
long-term signing secret keys `(sk_I, sk_R)` after the handshake, distinguishing the real `PRK_out`
alone from an independent uniform key `uOut` is bounded by responder 1-time EUF-CMA, `context_2`
CRHF, DDH, `PRK_2e` KDF, `PRK_2e` Expand PRF, and exponent-sampling closeness `6 * δ`. -/
theorem edhocSigma_keyInd_adv_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃) :
    Experiment.advantage
      (S.edhocSigmaKeyIndExperiment p A false)
      (S.edhocSigmaKeyIndExperiment p A true) ≤
      (S.sigScheme.oneTimeEufCmaExperiment
        (S.edhocSigmaToRespSigForger sampleExp p A.toEDHOCSigmaMitm)).succProbability +
      crhfCollisionProb S.msg2BindingHash
        (S.edhocSigmaToMsg2CRHF sampleExp p A.toEDHOCSigmaMitm) +
      ddhAdvantage q S.g (S.edhocSigmaToDDH p A) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => S.extractDH (S.hashTH2 gY ⟨p.method, p.suite, gX, p.cI, p.ead1⟩) gZ)
        (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p A xy k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRF sampleExp p A) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => S.extractDH (S.hashTH2 gY ⟨p.method, p.suite, gX, p.cI, p.ead1⟩) gZ)
        (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p A xy k)) +
      ddhAdvantage q S.g (S.edhocSigmaToDDHIdeal p A) +
      6 * δ := by
  let cont (ideal : Bool) (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Game :=
    match tr.optInit with
    | none => ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR none)
    | some (_, sessI) =>
      if ideal then
        (PMF.uniformOfFintype K).bind fun uOut =>
          ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR (some uOut))
      else ProbComp.eval (A.guess tr.st₃ tr.skI tr.skR (some sessI.prkOut))
  let good (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
    decide (tr.msg1R = tr.msg1I ∧ tr.gYI = tr.gYR)
  let bad (tr : FullTrace (q := q) G K D CID Cred EAD PK SK Sig CT3 St₃) : Bool :=
    S.traceRespForged tr || S.traceMsg2Coll p tr
  have hExpEq (ideal : Bool) :
      ProbComp.eval (S.edhocSigmaKeyIndExperiment p A ideal) =
        (ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).bind (cont ideal) := by
    simp only [edhocSigmaKeyIndExperiment, runFullTrace, resp1, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm, cont]
    peel_binds keysI keysR x y p1 sig2 p2 optInit p3
    cases optInit with
    | none => rfl
    | some _ => cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_uniform]
  have hNone : ∀ tr ∈ (ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).support,
      bad tr = false → good tr = false → tr.optInit = none := by
    intro tr htr hbad hgood
    cases hInit : tr.optInit with
    | none => rfl
    | some pairI =>
      exfalso
      obtain ⟨hCtx2I, hCtx2R, _, _, hInv⟩ := S.trace_support_invariants ($ᵗ ZMod q) p _ htr
      obtain ⟨hVer2, _⟩ := hInv pairI hInit
      have ⟨hRespF, hCollF⟩ := Bool.or_eq_false_iff.mp hbad
      have hGoodF : ¬ (tr.msg1R = tr.msg1I ∧ tr.gYI = tr.gYR) := by
        simpa only [good, decide_eq_false_iff_not] using hgood
      have hb2Ne : (⟨tr.gYI, tr.msg1I, tr.pt2I.cR, tr.pt2I.idCredR, tr.pt2I.ead2⟩ :
          EDHOCMsg2Binding G CID Cred EAD) ≠ ⟨tr.gYR, tr.msg1R, p.cR, p.idCredR, p.ead2⟩ :=
        fun hEq => hGoodF
          ⟨(congrArg EDHOCMsg2Binding.msg1 hEq).symm, congrArg EDHOCMsg2Binding.gY hEq⟩
      simp only [traceMsg2Coll, decide_eq_false_iff_not] at hCollF
      have hMsgNe : (⟨.responder, tr.ctx2I, tr.mac2I⟩ : EDHOCSignMsg D K) ≠
          ⟨.responder, tr.ctx2R, tr.mac2R⟩ := fun hEq =>
        hCollF ⟨hb2Ne, by
          rw [← hCtx2I, ← hCtx2R]
          exact congrArg EDHOCSignMsg.contextDigest hEq⟩
      simp only [traceRespForged, hVer2, decide_eq_true hMsgNe, Bool.true_and] at hRespF
      cases hRespF
  have hBadLe : Game.succProbability
      ((ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).bind fun tr =>
        PMF.pure (bad tr)) ≤
      (S.sigScheme.oneTimeEufCmaExperiment
        (S.edhocSigmaToRespSigForger sampleExp p A.toEDHOCSigmaMitm)).succProbability +
      crhfCollisionProb S.msg2BindingHash
        (S.edhocSigmaToMsg2CRHF sampleExp p A.toEDHOCSigmaMitm) + 2 * δ := by
    have hShift := Game.succProbability_le_add_of_advantage_le <|
      Game.advantage_bind_le_of_closeTo (S.closeTo_runFullTrace sampleExp hExp p A.toEDHOCSigmaMitm)
        (fun tr => PMF.pure (bad tr))
    have hUnion := Game.succProbability_bind_pure_le_add
      (ProbComp.eval (S.runFullTrace sampleExp p A.toEDHOCSigmaMitm))
      (f := bad) (g₁ := S.traceRespForged) (g₂ := S.traceMsg2Coll p)
      fun _ _ h => Bool.or_eq_true_iff.mp h
    rw [S.eval_oneTimeEufCma_respForger sampleExp p _, S.eval_msg2CRHF sampleExp p _]
    exact hShift.trans (add_le_add hUnion le_rfl)
  have hSplit := Game.advantage_bind_split_bad_on_support
    (ProbComp.eval (S.runFullTrace ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)) bad good
    (cont false) (cont true) fun tr htr hbad hgood => by simp only [cont, hNone tr htr hbad hgood]
  have hReal := S.eval_matched_eq_ddhReal false p A
  have hIdeal := S.eval_matched_eq_ddhReal true p A
  simp only [Bool.false_eq_true, ↓reduceIte] at hReal
  simp only [↓reduceIte] at hIdeal
  rw [Experiment.advantage, hExpEq false, hExpEq true]
  refine hSplit.trans ?_
  dsimp only [cont, good]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hReal, hIdeal]
  exact (add_le_add hBadLe (S.edhocSigma_matched_adv_le sampleExp hExp p A)).trans
    (le_of_eq (by ring))

omit [Fintype K] [Nonempty K] [Fintype D] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [DecidableEq CID] [DecidableEq Cred] [DecidableEq EAD] [DecidableEq Sig] [Inhabited Sig] in
private theorem closeTo_edhocSigmaHandshakeView (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    CloseTo (ProbComp.eval (S.edhocSigmaHandshakeView ($ᵗ ZMod q) p Madv))
      (ProbComp.eval (S.edhocSigmaHandshakeView sampleExp p Madv)) ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [edhocSigmaHandshakeView, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds keysI keysR
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

omit [DecidableEq G] [DecidableEq K] [DecidableEq D] [DecidableEq CID] [DecidableEq Cred]
  [DecidableEq EAD] [DecidableEq Sig] [Fintype D] [Inhabited Sig] in
private theorem eval_edhocSigmaExporterInd_false_eq (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃) :
    ProbComp.eval (S.edhocSigmaExporterIndExperiment p A false) =
      ProbComp.eval (S.edhocSigmaKeyIndExperiment p (S.edhocSigmaExporterToKeyInd A) false) := by
  simp only [edhocSigmaExporterIndExperiment, edhocSigmaKeyIndExperiment,
    edhocSigmaExporterToKeyInd, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, init2]
  peel_binds keysI keysR x y p1 r1 p2
  split_ifs with hv
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, init2WithSig, hv, ↓reduceIte,
      Option.map_some, pmf_norm]
  · simp only [ProbComp.eval_pure, Option.map_none, pmf_norm]

omit [DecidableEq Sig] in
/-- **Active Forward-Secret OSCORE Exporter Indistinguishability for RFC 9528 EDHOC SIGMA-I:**
against any active MITM `A` who learns BOTH `(sk_I, sk_R)` after the handshake, distinguishing the
exported `(OSCORE Master Secret, OSCORE Master Salt)` from two independent uniform keys (without
exposing `PRK_out` or `PRK_exporter`) composes `edhocSigma_keyInd_adv_le` on
`edhocSigmaExporterToKeyInd A` with `edhocExporterTail_adv_le` (using `info := fun _ => ()` on
`PRK_exporter` KDF, plus `4 * δ` for exponent-sampler transfer). -/
theorem edhocSigma_exporterInd_adv_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃) :
    let B := S.edhocSigmaExporterToKeyInd A
    let V := S.edhocSigmaHandshakeView sampleExp p A.toEDHOCSigmaMitm
    Experiment.advantage
      (S.edhocSigmaExporterIndExperiment p A false)
      (S.edhocSigmaExporterIndExperiment p A true) ≤
      ((S.sigScheme.oneTimeEufCmaExperiment
        (S.edhocSigmaToRespSigForger sampleExp p B.toEDHOCSigmaMitm)).succProbability +
      crhfCollisionProb S.msg2BindingHash
        (S.edhocSigmaToMsg2CRHF sampleExp p B.toEDHOCSigmaMitm) +
      ddhAdvantage q S.g (S.edhocSigmaToDDH p B) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => S.extractDH (S.hashTH2 gY ⟨p.method, p.suite, gX, p.cI, p.ead1⟩) gZ)
        (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDF p B xy k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRF sampleExp p B) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p B) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).map fun z => (x • S.g, y • S.g, z • S.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => S.extractDH (S.hashTH2 gY ⟨p.method, p.suite, gX, p.cI, p.ead1⟩) gZ)
        (PMF.uniformOfFintype K)
        (fun xy k => ProbComp.eval (S.edhocSigmaToPRK2eKDFIdeal p B xy k)) +
      ddhAdvantage q S.g (S.edhocSigmaToDDHIdeal p B) +
      6 * δ) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey V
          (edhocSigmaExporterPostCont A) u prkExp)) +
      PRF.advantage S.exportKey (edhocExporterToPRF V (edhocSigmaExporterPostCont A)) +
      4 * δ := by
  intro B V
  have hMidEq :
      ProbComp.eval (S.edhocSigmaKeyIndExperiment p B true) =
      (ProbComp.eval (S.edhocSigmaHandshakeView ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun prkOut =>
          let prkExp := S.expand prkOut .prkExporter S.emptyDigest
          ProbComp.eval (edhocSigmaExporterPostCont A v
            (S.exportKey prkExp false) (S.exportKey prkExp true)) := by
    simp only [edhocSigmaKeyIndExperiment, B, edhocSigmaExporterToKeyInd, edhocSigmaHandshakeView,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit with
    | none => simp only [edhocSigmaExporterPostCont, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, PMF.bind_const]
    | some _ => simp only [edhocSigmaExporterPostCont, Option.isSome_some, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform]
  have hIdealEq :
      ProbComp.eval (S.edhocSigmaExporterIndExperiment p A true) =
      (ProbComp.eval (S.edhocSigmaHandshakeView ($ᵗ ZMod q) p A.toEDHOCSigmaMitm)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun uMS =>
          (PMF.uniformOfFintype K).bind fun uSalt =>
            ProbComp.eval (edhocSigmaExporterPostCont A v uMS uSalt) := by
    simp only [edhocSigmaExporterIndExperiment, edhocSigmaHandshakeView, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit with
    | none =>
      simp only [edhocSigmaExporterPostCont, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        PMF.bind_const]
    | some _ => simp only [edhocSigmaExporterPostCont, Option.isSome_some, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform]
  have hClose := S.closeTo_edhocSigmaHandshakeView sampleExp hExp p A.toEDHOCSigmaMitm
  have hShift1 : Game.advantage (ProbComp.eval (S.edhocSigmaKeyIndExperiment p B true))
      ((ProbComp.eval V).bind fun v => (PMF.uniformOfFintype K).bind fun prkOut =>
        let prkExp := S.expand prkOut .prkExporter S.emptyDigest
        ProbComp.eval (edhocSigmaExporterPostCont A v
          (S.exportKey prkExp false) (S.exportKey prkExp true))) ≤ 2 * δ :=
    hMidEq ▸ Game.advantage_bind_le_of_closeTo hClose _
  have hShift2 : Game.advantage
      ((ProbComp.eval V).bind fun v => (PMF.uniformOfFintype K).bind fun uMS =>
        (PMF.uniformOfFintype K).bind fun uSalt =>
          ProbComp.eval (edhocSigmaExporterPostCont A v uMS uSalt))
      (ProbComp.eval (S.edhocSigmaExporterIndExperiment p A true)) ≤ 2 * δ := by
    rw [hIdealEq, Game.advantage_comm]
    exact Game.advantage_bind_le_of_closeTo hClose _
  rw [Experiment.advantage, S.eval_edhocSigmaExporterInd_false_eq p A]
  game_trans [
    ProbComp.eval (S.edhocSigmaKeyIndExperiment p B true),
    (ProbComp.eval V).bind fun v => (PMF.uniformOfFintype K).bind fun prkOut =>
      let prkExp := S.expand prkOut .prkExporter S.emptyDigest
      ProbComp.eval (edhocSigmaExporterPostCont A v
        (S.exportKey prkExp false) (S.exportKey prkExp true)),
    (ProbComp.eval V).bind fun v => (PMF.uniformOfFintype K).bind fun uMS =>
      (PMF.uniformOfFintype K).bind fun uSalt =>
        ProbComp.eval (edhocSigmaExporterPostCont A v uMS uSalt)]
    using [S.edhocSigma_keyInd_adv_le sampleExp hExp p B, hShift1,
      edhocExporterTail_adv_le S.expand S.emptyDigest S.exportKey V (edhocSigmaExporterPostCont A),
      hShift2]

end SecurityProofs

end EDHOCSigmaScheme

/-- Computable handshake prefix sampler for stateful EDHOC SIGMA-I composition: executes the active
EDHOC SIGMA-I handshake with exponent sampler `sampleExp` and MITM `Madv`, returning
`some (st₃, skI, skR)` when Initiator accepts and `none` when Initiator rejects. -/
@[expose] def edhocSigmaHandshakeSample
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    ProbComp (Option (St₃ × SK × SK)) := do
  let (pkI, skI) ← SE.sigScheme.keyGen
  let (pkR, skR) ← SE.sigScheme.keyGen
  let x ← sampleExp
  let y ← sampleExp
  let msg1I := SE.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← Madv.phase1 pkI pkR msg1I
  let (msg2R, _) ← SE.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← Madv.phase2 st₁ msg2R
  let optInit ← SE.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← Madv.phase3 st₂ (optInit.map Prod.fst)
  match optInit with
  | none => return none
  | some _ => return some (st₃, skI, skR)

/-- Exponent-sampler `CloseTo` transfer for `edhocSigmaHandshakeSample`. -/
theorem closeTo_edhocSigmaHandshakeSample
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type} {q : ℕ}
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) :
    CloseTo (ProbComp.eval (edhocSigmaHandshakeSample SE ($ᵗ ZMod q) p Madv))
      (ProbComp.eval (edhocSigmaHandshakeSample SE sampleExp p Madv))
      ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [edhocSigmaHandshakeSample, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds keysI keysR
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

end Cslib.Crypto.Protocols.IoT
