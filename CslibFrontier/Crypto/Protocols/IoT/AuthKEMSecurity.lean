/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Tactic.GameHop

/-!
# AuthKEM-EDHOC Security Games and Concrete Reductions

This module formalizes concrete fixed-parameter security games and explicit reductions in `ℝ≥0` for
`AuthKEM-EDHOC` (`AuthKEMEDHOCScheme`), the post-quantum KEM-authenticated variant of RFC 9528 EDHOC
replacing signatures with three KEM encapsulations (`kemE`, `kemR`, `kemI`) chained into `PRK_2e`,
`PRK_3e2m`, and `PRK_4e3m`:

1. **Reusable `PRK_3e2m → PRK_4e3m → PRK_out` Tail Reduction (`authKEMFromPRK3e2m_adv_le`):**
   * Starting from an independent uniform `PRK_3e2m ← $ᵗ K`, bounds distinguishing the real
     `PRK_out` alone from an independent uniform key `uOut` by `PRK_3e2m` Expand PRF (3 distinct
     labels `.k3`, `.iv3`, `.salt4e3m`), `PRK_4e3m` Extract KDF, and `PRK_4e3m` Expand PRF (2
     distinct labels `.mac3`, `.prkOut`).
2. **Forward-Secret Session-Key (`PRK_out`) & `prkOut`-Free Exporter Indistinguishability
   (`authKEMKeyIndExperiment`, `authKEM_keyInd_adv_le`, `authKEMExporterIndExperiment`,
   `authKEM_exporterInd_adv_le`):**
   * Leaks BOTH long-term static KEM secret keys `(sk_I, sk_R)` plus the full transcript
     `(message_1, message_2, message_3)`; `authKEM_keyInd_adv_le` proves `PRK_out` alone is
     indistinguishable from uniform, and `authKEM_exporterInd_adv_le` proves the exported pair
     `(OSCORE Master Secret, OSCORE Master Salt)` (without exposing `PRK_out` or `PRK_exporter`) is
     indistinguishable from two independent uniform keys via `edhocExporterTail_adv_le`
     (`info := fun _ => ()`).
3. **Responder Implicit Authentication (`authKEMRespAuthExperiment`,
   `authKEM_respImplicitAuth_adv_le`, `authKEMRespAuthExporterExperiment`,
   `authKEM_respImplicitAuth_exporter_adv_le`):**
   * Leaks BOTH ephemeral `sk_E` AND initiator static `sk_I` plus `(message_1, message_2,
     message_3)` (only responder static `sk_R` remains secret); separates `PRK_out`-only
     indistinguishability from `prkOut`-free `(OSCORE Master Secret, OSCORE Master Salt)` exporter
     indistinguishability.
4. **Active Initiator Explicit Authentication / KCI Resistance (`authKEMInitAuthExperiment`,
   `authKEM_initExplicitAuth_adv_le`):**
   * Active Key-Compromise Impersonation (KCI) adversary receives the compromised responder static
     secret `sk_R`, chooses an arbitrary `message_1` (including its own ephemeral `pk_E`), observes
     `message_2` and `enc_E`, and attempts to forge a `message_3` accepted by `resp2`; reduces to
     initiator static `kemI` IND-CPA, `PRK_4e3m` KDF, `PRK_4e3m` Expand PRF, and exact guessing
     probability `(Fintype.card K : ℝ≥0)⁻¹`.

## Scope

Fixed-parameter concrete reductions in `ℝ≥0`; fixed-parameter realizability helpers for every
explicit reduction live in `CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.AuthKEMInitAuthAdversary`: active KCI initiator-forgery adversary
  interface.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMKeyIndExperiment`,
  `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMExporterIndExperiment`,
  `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMRespAuthExperiment`,
  `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMRespAuthExporterExperiment`,
  `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMInitAuthExperiment`: canonical AuthKEM-EDHOC
  security experiments.
* Explicit reductions and view samplers `authKEMRunFromPRK3e2m`, `authKEMPRK3e2mToPRF`,
  `authKEMPRK4e3mToKDF`, `authKEMPRK4e3mToPRF`, `authKEMFSToKemE`, `authKEMFSToPRK2eKDF`,
  `authKEMFSToPRK2ePRF`, `authKEMFSViewSample`, `authKEMExporterToKeyInd`, `authKEMRespAuthToKemR`,
  `authKEMRespAuthViewSample`, `authKEMRespAuthExporterToKeyInd`, `authKEMInitAuthToKemI`,
  `authKEMInitAuthExtract`, `authKEMInitAuthToPRK4e3mKDF`, `authKEMInitAuthToPRK4e3mPRF`.

## Main results

* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMFromPRK3e2m_adv_le`: shared post-`PRK_3e2m`
  `PRK_out` session-key tail reduction.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEM_keyInd_adv_le`: forward-secret `PRK_out`
  session-key indistinguishability reduction from `kemE`.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEM_exporterInd_adv_le`: `prkOut`-free
  forward-secret OSCORE exporter indistinguishability reduction from `kemE`.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEM_respImplicitAuth_adv_le`: responder
  implicit authentication `PRK_out` reduction from `kemR`.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEM_respImplicitAuth_exporter_adv_le`:
  `prkOut`-free responder implicit authentication OSCORE exporter reduction from `kemR`.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEM_initExplicitAuth_adv_le`: active
  KCI-resistant initiator explicit authentication reduction from `kemI` and `MAC_3`.

## References

* G. Selander, J. Preuß Mattsson, and F. Palombini, *Ephemeral Diffie-Hellman Over COSE (EDHOC)*,
  IETF RFC 9528, March 2024 (locator not verified).
* G. Selander, J. Preuß Mattsson, and R. Höglund, *AuthKEM-EDHOC*, IETF LAKE working group draft
  (locator not verified).
* [R. Cramer and V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- Active KCI adversary attacking explicit initiator authentication in `AuthKEM-EDHOC`: learns
`(pkI, pkR, skR)`, chooses any `message_1` (including its own ephemeral `pkE`), observes `message_2`
and `encE`, and outputs a candidate forged `message_3`. -/
structure AuthKEMInitAuthAdversary
    (PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St : Type) where
  /-- Phase 1: given `(pkI, pkR, skR)`, produce `message_1` and state `st`. -/
  phase1 : PKI → PKR → SKR → ProbComp (AuthKEMMsg1 PKE CID EAD × St)
  /-- Phase 2: given `(st, msg2, encE)`, produce a forged `message_3`. -/
  phase2 : St → AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) → (CTE × SS) →
    ProbComp (AuthKEMMsg3 CTR CT3)

namespace AuthKEMEDHOCScheme

section SecurityDefs

variable {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 V : Type}
  [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq D]
  (S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)

/-! ## 1. Shared Post-`PRK_3e2m` Tail Definitions & Reductions -/

/-- Run the `AuthKEM-EDHOC` schedule from a given `prk3e2m` and prefix tuple
`(view, th3, ssI, idCredI, ead3)` to derive `message_3`'s ciphertext and either the real `PRK_out`
(`ideal = false`) or an independent uniform key `uOut` (`ideal = true`). -/
@[expose] noncomputable def authKEMRunFromPRK3e2m (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (pref : V × D × SS × Cred × EAD) (prk3e2m : K) : Experiment := do
  let (view, th3, ssI, idCredI, ead3) := pref
  let k3 := S.expand prk3e2m .k3 th3
  let iv3 := S.expand prk3e2m .iv3 th3
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m ssI
  let ctx3 := S.hashCtx3 idCredI th3 ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  if ideal then
    let uOut ← $ᵗ K
    cont view ct3 uOut
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk4e3m .prkOut th4
    cont view ct3 prkOut

/-- **`PRK_3e2m` Expand PRF reduction (`authKEMPRK3e2mToPRF`):** queries `(.k3, th3)`,
`(.iv3, th3)`, and `(.salt4e3m, th3)` from the oracle and completes the `AuthKEM-EDHOC` schedule. -/
@[expose] noncomputable def authKEMPRK3e2mToPRF (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool := do
  let (view, th3, ssI, idCredI, ead3) ← ProbOracleComp.sample samplePref
  let k3 ← ProbOracleComp.query (.k3, th3)
  let iv3 ← ProbOracleComp.query (.iv3, th3)
  let salt4e3m ← ProbOracleComp.query (.salt4e3m, th3)
  let prk4e3m := S.extractNext salt4e3m ssI
  let ctx3 := S.hashCtx3 idCredI th3 ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  if ideal then
    let uOut ← ProbOracleComp.sample ($ᵗ K)
    ProbOracleComp.sample (cont view ct3 uOut)
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk4e3m .prkOut th4
    ProbOracleComp.sample (cont view ct3 prkOut)

/-- **`PRK_4e3m` Extract KDF distinguisher (`authKEMPRK4e3mToKDF`):** given `(pref, prk4e3m)`,
draws independent uniform `(k3, iv3)` and completes `message_3` and the `PRK_out` challenge. -/
@[expose] noncomputable def authKEMPRK4e3mToKDF (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (pref : V × D × SS × Cred × EAD) (prk4e3m : K) : Experiment := do
  let (view, th3, _, idCredI, ead3) := pref
  let k3 ← $ᵗ K
  let iv3 ← $ᵗ K
  let ctx3 := S.hashCtx3 idCredI th3 ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  if ideal then
    let uOut ← $ᵗ K
    cont view ct3 uOut
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk4e3m .prkOut th4
    cont view ct3 prkOut

/-- **`PRK_4e3m` Expand PRF reduction (`authKEMPRK4e3mToPRF`):** queries `(.mac3, ctx3)` and
(when `ideal = false`) `(.prkOut, th4)`. -/
@[expose] noncomputable def authKEMPRK4e3mToPRF (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool := do
  let (view, th3, _, idCredI, ead3) ← ProbOracleComp.sample samplePref
  let k3 ← ProbOracleComp.sample ($ᵗ K)
  let iv3 ← ProbOracleComp.sample ($ᵗ K)
  let ctx3 := S.hashCtx3 idCredI th3 ead3
  let mac3 ← ProbOracleComp.query (.mac3, ctx3)
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  if ideal then
    let uOut ← ProbOracleComp.sample ($ᵗ K)
    ProbOracleComp.sample (cont view ct3 uOut)
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut ← ProbOracleComp.query (.prkOut, th4)
    ProbOracleComp.sample (cont view ct3 prkOut)

/-! ## 2. Forward-Secrecy Session-Key & Exporter Indistinguishability (`kemE`) -/

/-- Forward-secrecy adversary input record: BOTH static secret keys `(skI, skR)` plus the entire
3-message `AuthKEM-EDHOC` transcript `(msg1, msg2, msg3)`. -/
structure AuthKEMFSView (PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 : Type) where
  /-- Initiator static public key `pkI`. -/
  pkI : PKI
  /-- Compromised initiator static secret key `skI`. -/
  skI : SKI
  /-- Responder static public key `pkR`. -/
  pkR : PKR
  /-- Compromised responder static secret key `skR`. -/
  skR : SKR
  /-- Handshake `message_1`. -/
  msg1 : AuthKEMMsg1 PKE CID EAD
  /-- Handshake `message_2`. -/
  msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD)
  /-- Handshake `message_3`. -/
  msg3 : AuthKEMMsg3 CTR CT3

/-- Prefix tuple type shared by `authKEM_keyInd_adv_le` after `PRK_2e` PRF replacement. -/
abbrev AuthKEMFSPref (PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD : Type) :=
  PKI × SKI × PKR × SKR × AuthKEMMsg1 PKE CID EAD ×
    AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) × CTR

/-- Continuation adapter for `authKEMKeyIndExperiment` into `authKEMRunFromPRK3e2m`. -/
@[expose] def authKEMFSCont
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    AuthKEMFSPref PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD → CT3 → K → ProbComp Bool :=
  fun (pkI, skI, pkR, skR, msg1, msg2, ctR) ct3 kOut =>
    A ⟨pkI, skI, pkR, skR, msg1, msg2, ⟨ctR, ct3⟩⟩ kOut

/-- **Forward-Secret `PRK_out` Session-Key Indistinguishability Experiment for `AuthKEM-EDHOC`:**
honest initiator and responder execute the 3-message handshake, BOTH static secret keys `(skI, skR)`
and the full transcript are revealed to `A`, and `A` distinguishes the real `PRK_out` alone
(`bit = false`) from an independent uniform key `uOut` (`bit = true`). -/
@[expose] noncomputable def authKEMKeyIndExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let (pkE, _) ← S.kemE.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  S.authKEMRunFromPRK3e2m bit (authKEMFSCont A)
    ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m

/-- Computable forward-secrecy handshake view sampler for `AuthKEM-EDHOC`, generating
`(pkI, skI, pkR, skR, msg1, msg2, msg3)` without releasing `PRK_out` or `PRK_exporter`. -/
@[expose] def authKEMFSViewSample (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp (AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3) := do
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let (pkE, _) ← S.kemE.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  let k3 := S.expand prk3e2m .k3 th3
  let iv3 := S.expand prk3e2m .iv3 th3
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m encI.2
  let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨p.idCredI, mac3, p.ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  return ⟨pkI, skI, pkR, skR, msg1, msg2, ⟨encR.1, ct3⟩⟩

/-- **Forward-Secret `prkOut`-Free OSCORE Exporter Indistinguishability Experiment for
`AuthKEM-EDHOC`:** reveals `(skI, skR)` and the full 3-message transcript and challenges `A` on
`(OSCORE Master Secret, OSCORE Master Salt)` (`bit = false`) versus two independent uniform keys
(`bit = true`), without exposing `PRK_out` or `PRK_exporter`. -/
@[expose] noncomputable def authKEMExporterIndExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let (pkE, _) ← S.kemE.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  let k3 := S.expand prk3e2m .k3 th3
  let iv3 := S.expand prk3e2m .iv3 th3
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m encI.2
  let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨p.idCredI, mac3, p.ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  let view : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 :=
    ⟨pkI, skI, pkR, skR, msg1, msg2, ⟨encR.1, ct3⟩⟩
  if bit then
    let uMS ← $ᵗ K
    let uSalt ← $ᵗ K
    A view (uMS, uSalt)
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk4e3m .prkOut th4
    let prkExp := S.expand prkOut .prkExporter S.emptyDigest
    A view (S.exportKey prkExp false, S.exportKey prkExp true)

/-- Reduction lifting a `prkOut`-free `AuthKEM-EDHOC` exporter adversary to a `PRK_out`
indistinguishability adversary by locally deriving `(oscoreMasterSecret, oscoreMasterSalt)`. -/
@[expose] def authKEMExporterToKeyInd
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (view : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3)
    (prkOut : K) : ProbComp Bool :=
  let prkExp := S.expand prkOut .prkExporter S.emptyDigest
  A view (S.exportKey prkExp false, S.exportKey prkExp true)

/-- Ephemeral `kemE` IND-CPA distinguisher (`authKEMFSToKemE`). -/
@[expose] noncomputable def authKEMFSToKemE (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool)
    (ch : KEM.Challenge PKE CTE SS) : Experiment := do
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, ch.pk, p.cI, p.ead1⟩
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 (ch.ct, ch.key) encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A)
    ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m

/-- `PRK_2e` KDF distinguisher (`authKEMFSToPRK2eKDF`). -/
@[expose] noncomputable def authKEMFSToPRK2eKDF (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool)
    (pkct : PKE × CTE) (prk2e : K) : Experiment := do
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkct.1, p.cI, p.ead1⟩
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let th2 := S.hashTH2 pkct.2 msg1
  let ks2 := S.expand prk2e .keystream2 th2
  let salt3e2m := S.expand prk2e .salt3e2m th2
  let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨p.cR, p.idCredR, encI.1, p.ead2⟩
  let msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) := ⟨pkct.2, S.mask2 ks2 pt2⟩
  let prk3e2m := S.extractNext salt3e2m encR.2
  let th3 := S.hashTH3 th2 pt2 encR.1
  S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A)
    ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m

/-- `PRK_2e` Expand PRF reduction (`authKEMFSToPRK2ePRF`): queries `(.keystream2, th2)` and
`(.salt3e2m, th2)`. -/
@[expose] noncomputable def authKEMFSToPRK2ePRF (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool := do
  let (pkE, _) ← ProbOracleComp.sample S.kemE.keyGen
  let (ctE, _) ← ProbOracleComp.sample (S.kemE.encaps pkE)
  let (pkI, skI) ← ProbOracleComp.sample S.kemI.keyGen
  let (pkR, skR) ← ProbOracleComp.sample S.kemR.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encI ← ProbOracleComp.sample (S.kemI.encaps pkI)
  let encR ← ProbOracleComp.sample (S.kemR.encaps pkR)
  let th2 := S.hashTH2 ctE msg1
  let ks2 ← ProbOracleComp.query (.keystream2, th2)
  let salt3e2m ← ProbOracleComp.query (.salt3e2m, th2)
  let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨p.cR, p.idCredR, encI.1, p.ead2⟩
  let msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) := ⟨ctE, S.mask2 ks2 pt2⟩
  let prk3e2m := S.extractNext salt3e2m encR.2
  let th3 := S.hashTH3 th2 pt2 encR.1
  ProbOracleComp.sample (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A)
    ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m)

/-- Post-`PRK_2e` prefix sampler for `authKEM_keyInd_adv_le` (uniform `ks2`, independent of
`salt3e2m`). -/
@[expose] noncomputable def authKEMFSPrefixWithSSR (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp ((AuthKEMFSPref PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD ×
      D × SS × Cred × EAD) × SS) := do
  let (pkE, _) ← S.kemE.keyGen
  let (ctE, _) ← S.kemE.encaps pkE
  let (pkI, skI) ← S.kemI.keyGen
  let (pkR, skR) ← S.kemR.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encI ← S.kemI.encaps pkI
  let encR ← S.kemR.encaps pkR
  let th2 := S.hashTH2 ctE msg1
  let ks2 ← $ᵗ K
  let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨p.cR, p.idCredR, encI.1, p.ead2⟩
  let msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) := ⟨ctE, S.mask2 ks2 pt2⟩
  let th3 := S.hashTH3 th2 pt2 encR.1
  return (((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3), encR.2)

/-- Post-`PRK_2e` prefix sampler dropping `ssR` for `authKEMFromPRK3e2m_adv_le`. -/
@[expose] noncomputable def authKEMFSPrefix (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp (AuthKEMFSPref PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD ×
      D × SS × Cred × EAD) :=
  Prod.fst <$> S.authKEMFSPrefixWithSSR p

/-! ## 3. Responder Implicit Authentication (`kemR`) -/

/-- Responder implicit-authentication adversary view: reveals BOTH ephemeral `skE` AND initiator
static `skI` plus the full transcript `(msg1, msg2, msg3)` (only responder static `skR` is
secret). -/
structure AuthKEMRespAuthView (PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 : Type) where
  /-- Ephemeral public key `pkE`. -/
  pkE : PKE
  /-- Compromised ephemeral secret key `skE`. -/
  skE : SKE
  /-- Initiator static public key `pkI`. -/
  pkI : PKI
  /-- Compromised initiator static secret key `skI`. -/
  skI : SKI
  /-- Honest responder static public key `pkR`. -/
  pkR : PKR
  /-- Handshake `message_1`. -/
  msg1 : AuthKEMMsg1 PKE CID EAD
  /-- Handshake `message_2`. -/
  msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD)
  /-- Handshake `message_3`. -/
  msg3 : AuthKEMMsg3 CTR CT3

/-- Prefix tuple type for `authKEM_respImplicitAuth_adv_le`. -/
abbrev AuthKEMRespAuthPref (PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD : Type) :=
  PKE × SKE × PKI × SKI × PKR × AuthKEMMsg1 PKE CID EAD ×
    AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) × CTR

/-- Continuation adapter for `authKEMRespAuthExperiment` into `authKEMRunFromPRK3e2m`. -/
@[expose] def authKEMRespAuthCont
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    AuthKEMRespAuthPref PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD → CT3 → K → ProbComp Bool :=
  fun (pkE, skE, pkI, skI, pkR, msg1, msg2, ctR) ct3 kOut =>
    A ⟨pkE, skE, pkI, skI, pkR, msg1, msg2, ⟨ctR, ct3⟩⟩ kOut

/-- **Responder Implicit Authentication (`PRK_out`) Experiment for `AuthKEM-EDHOC`:** adversary
learns BOTH `skE` and `skI` plus the full transcript (only responder static `skR` stays secret) and
distinguishes the real `PRK_out` alone (`bit = false`) from an independent uniform key
(`bit = true`). -/
@[expose] noncomputable def authKEMRespAuthExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let (pkR, _) ← S.kemR.keyGen
  let encR ← S.kemR.encaps pkR
  let (pkE, skE) ← S.kemE.keyGen
  let (pkI, skI) ← S.kemI.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  S.authKEMRunFromPRK3e2m bit (authKEMRespAuthCont A)
    ((pkE, skE, pkI, skI, pkR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m

/-- Computable responder-authentication handshake view sampler for `AuthKEM-EDHOC`, generating
`(pkE, skE, pkI, skI, pkR, msg1, msg2, msg3)` without releasing `PRK_out` or `PRK_exporter`. -/
@[expose] def authKEMRespAuthViewSample (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp (AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3) := do
  let (pkR, _) ← S.kemR.keyGen
  let encR ← S.kemR.encaps pkR
  let (pkE, skE) ← S.kemE.keyGen
  let (pkI, skI) ← S.kemI.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  let k3 := S.expand prk3e2m .k3 th3
  let iv3 := S.expand prk3e2m .iv3 th3
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m encI.2
  let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨p.idCredI, mac3, p.ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  return ⟨pkE, skE, pkI, skI, pkR, msg1, msg2, ⟨encR.1, ct3⟩⟩

/-- **Responder Implicit Authentication (`prkOut`-Free OSCORE Exporter) Experiment for
`AuthKEM-EDHOC`:** reveals `(skE, skI)` and the full transcript and challenges `A` on
`(OSCORE Master Secret, OSCORE Master Salt)` (`bit = false`) versus two independent uniform keys
(`bit = true`), without exposing `PRK_out` or `PRK_exporter`. -/
@[expose] noncomputable def authKEMRespAuthExporterExperiment
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let (pkR, _) ← S.kemR.keyGen
  let encR ← S.kemR.encaps pkR
  let (pkE, skE) ← S.kemE.keyGen
  let (pkI, skI) ← S.kemI.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m encR.2
  let th3 := S.hashTH3 stR.th2 stR.pt2 encR.1
  let k3 := S.expand prk3e2m .k3 th3
  let iv3 := S.expand prk3e2m .iv3 th3
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m encI.2
  let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
  let mac3 := S.expand prk4e3m .mac3 ctx3
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨p.idCredI, mac3, p.ead3⟩
  let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
  let view : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 :=
    ⟨pkE, skE, pkI, skI, pkR, msg1, msg2, ⟨encR.1, ct3⟩⟩
  if bit then
    let uMS ← $ᵗ K
    let uSalt ← $ᵗ K
    A view (uMS, uSalt)
  else
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk4e3m .prkOut th4
    let prkExp := S.expand prkOut .prkExporter S.emptyDigest
    A view (S.exportKey prkExp false, S.exportKey prkExp true)

/-- Reduction lifting a `prkOut`-free responder-auth exporter adversary to a `PRK_out`
responder-auth adversary. -/
@[expose] def authKEMRespAuthExporterToKeyInd
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (view : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3)
    (prkOut : K) : ProbComp Bool :=
  let prkExp := S.expand prkOut .prkExporter S.emptyDigest
  A view (S.exportKey prkExp false, S.exportKey prkExp true)

/-- Responder static `kemR` IND-CPA distinguisher (`authKEMRespAuthToKemR`). -/
@[expose] noncomputable def authKEMRespAuthToKemR (ideal : Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool)
    (ch : KEM.Challenge PKR CTR SS) : Experiment := do
  let (pkE, skE) ← S.kemE.keyGen
  let (pkI, skI) ← S.kemI.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let prk3e2m := S.extractNext stR.salt3e2m ch.key
  let th3 := S.hashTH3 stR.th2 stR.pt2 ch.ct
  S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A)
    ((pkE, skE, pkI, skI, ch.pk, msg1, msg2, ch.ct), th3, encI.2, p.idCredI, p.ead3) prk3e2m

/-- Responder-auth prefix sampler producing `(pref, salt3e2m)` for `extractNext` KDF hop. -/
@[expose] noncomputable def authKEMRespAuthPrefixWithSalt
    (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp ((AuthKEMRespAuthPref PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD ×
      D × SS × Cred × EAD) × K) := do
  let (pkR, _) ← S.kemR.keyGen
  let (ctR, _) ← S.kemR.encaps pkR
  let (pkE, skE) ← S.kemE.keyGen
  let (pkI, skI) ← S.kemI.keyGen
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
  let encE ← S.kemE.encaps pkE
  let encI ← S.kemI.encaps pkI
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let th3 := S.hashTH3 stR.th2 stR.pt2 ctR
  return (((pkE, skE, pkI, skI, pkR, msg1, msg2, ctR), th3, encI.2, p.idCredI, p.ead3),
    stR.salt3e2m)

/-- Responder-auth prefix sampler dropping `salt3e2m` for `authKEMFromPRK3e2m_adv_le`. -/
@[expose] noncomputable def authKEMRespAuthPrefix (p : EDHOCSessionParams CID Cred EAD) :
    ProbComp (AuthKEMRespAuthPref PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD ×
      D × SS × Cred × EAD) :=
  Prod.fst <$> S.authKEMRespAuthPrefixWithSalt p

/-! ## 4. Active Initiator Explicit Authentication / KCI Resistance (`kemI` + `MAC_3`) -/

/-- **Active KCI Initiator Explicit-Authentication Experiment:** responder's static secret `skR` is
given to active adversary `A`; `A` picks `message_1` (including its own `pkE`), receives `message_2`
and `encE` from honest responder `resp1Det` (encapsulating `ssI` to honest initiator's `pkI`), and
wins iff `S.resp2 skR stR msg3` accepts `A`'s forged `message_3`. -/
@[expose] def authKEMInitAuthExperiment {St : Type}
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St) :
    Experiment := do
  let (pkI, _) ← S.kemI.keyGen
  let encI ← S.kemI.encaps pkI
  let (pkR, skR) ← S.kemR.keyGen
  let (msg1, stA) ← A.phase1 pkI pkR skR
  let encE ← S.kemE.encaps msg1.pkE
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI
  let msg3 ← A.phase2 stA msg2 encE
  return (S.resp2 skR stR msg3).isSome

/-- Initiator static `kemI` IND-CPA distinguisher (`authKEMInitAuthToKemI`). -/
@[expose] def authKEMInitAuthToKemI {St : Type}
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (ch : KEM.Challenge PKI CTI SS) : Experiment := do
  let (pkR, skR) ← S.kemR.keyGen
  let (msg1, stA) ← A.phase1 ch.pk pkR skR
  let encE ← S.kemE.encaps msg1.pkE
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE (ch.ct, ch.key)
  let msg3 ← A.phase2 stA msg2 encE
  return (S.resp2 skR stR msg3).isSome

/-- Pre-`PRK_4e3m` decryption helper for `authKEMInitAuth`: runs `A`, decapsulates `ctR`, decrypts
`ciphertext3`, and extracts `(salt4e3m, ctx3, candidateMac3)` when both succeed (`none` otherwise).
-/
@[expose] def authKEMInitAuthExtract {St : Type}
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St) :
    ProbComp (Option (K × D × K)) := do
  let (pkI, _) ← S.kemI.keyGen
  let (ctI, ssDummy) ← S.kemI.encaps pkI
  let (pkR, skR) ← S.kemR.keyGen
  let (msg1, stA) ← A.phase1 pkI pkR skR
  let encE ← S.kemE.encaps msg1.pkE
  let (msg2, stR) := S.resp1Det p.cR p.idCredR p.ead2 msg1 encE (ctI, ssDummy)
  let msg3 ← A.phase2 stA msg2 encE
  match S.kemR.decaps skR msg3.ctR with
  | none => return none
  | some ssR =>
    let prk3e2m := S.extractNext stR.salt3e2m ssR
    let th3 := S.hashTH3 stR.th2 stR.pt2 msg3.ctR
    let k3 := S.expand prk3e2m .k3 th3
    let iv3 := S.expand prk3e2m .iv3 th3
    match S.aead3.decrypt k3 msg3.ciphertext3 th3 iv3 with
    | none => return none
    | some pt3 =>
      let salt4e3m := S.expand prk3e2m .salt4e3m th3
      let ctx3 := S.hashCtx3 pt3.idCredI th3 pt3.ead3
      return some (salt4e3m, ctx3, pt3.mac3)

/-- `PRK_4e3m` Extract KDF distinguisher for `authKEMInitAuth` (`authKEMInitAuthToPRK4e3mKDF`). -/
@[expose] def authKEMInitAuthToPRK4e3mKDF
    (info : Option (K × D × K)) (prk4e3m : K) : Experiment :=
  match info with
  | none => pure false
  | some (_, ctx3, mac3) => pure (decide (mac3 = S.expand prk4e3m .mac3 ctx3))

/-- `PRK_4e3m` Expand PRF reduction for `authKEMInitAuth` (`authKEMInitAuthToPRK4e3mPRF`): makes at
most 1 query `(.mac3, ctx3)`. -/
@[expose] def authKEMInitAuthToPRK4e3mPRF {St : Type}
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St) :
    ProbOracleComp (fun _ : EDHOCLabel × D => K) Bool := do
  match ← ProbOracleComp.sample (S.authKEMInitAuthExtract p A) with
  | none => return false
  | some (_, ctx3, mac3) =>
    let expectedMac3 ← ProbOracleComp.query (.mac3, ctx3)
    return decide (mac3 = expectedMac3)

end SecurityDefs

/-! ## 5. Concrete Reduction Proofs -/

section SecurityProofs

variable {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 V : Type}
  [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
  (S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)

omit [Fintype D] [DecidableEq D] in
private theorem eval_authKEMPRK3e2mToPRF_real (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.authKEMPRK3e2mToPRF ideal samplePref cont)) =
      (ProbComp.eval samplePref).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m ideal cont pref prk3e2m) := by
  simp only [PRF.realExperiment, authKEMPRK3e2mToPRF, authKEMRunFromPRK3e2m, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pmf_norm]
  peel_binds prk3e2m pref
  cases ideal
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_sample]
  · simp only [↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]

private theorem eval_authKEMPRK3e2mToPRF_ideal (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    let src := (ProbComp.eval samplePref).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    ProbComp.eval (PRF.idealExperiment (S.authKEMPRK3e2mToPRF ideal samplePref cont)) =
      KeyDerivation.realOutput src Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (fun pref prk4 => ProbComp.eval (S.authKEMPRK4e3mToKDF ideal cont pref prk4)) := by
  intro src
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [authKEMPRK3e2mToPRF, authKEMPRK4e3mToKDF, KeyDerivation.realOutput, src,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
    memoize, List.lookup,
    edhocLabel_pair_beq_false (by decide : EDHOCLabel.iv3 ≠ EDHOCLabel.k3),
    edhocLabel_pair_beq_false (by decide : EDHOCLabel.salt4e3m ≠ EDHOCLabel.iv3),
    edhocLabel_pair_beq_false (by decide : EDHOCLabel.salt4e3m ≠ EDHOCLabel.k3),
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind, pmf_norm]
  peel_binds pref
  cases ideal
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_sample, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]
    conv_rhs =>
      rw [PMF.bind_comm]
      arg 2
      intro k3
      rw [PMF.bind_comm]
  · simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]
    conv_rhs =>
      rw [PMF.bind_comm]
      arg 2
      intro k3
      rw [PMF.bind_comm]

omit [Fintype D] [DecidableEq D] in
private theorem eval_authKEMPRK4e3mToPRF_real (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    let src := (ProbComp.eval samplePref).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    KeyDerivation.idealOutput src Prod.fst (PMF.uniformOfFintype K)
      (fun pref prk4 => ProbComp.eval (S.authKEMPRK4e3mToKDF ideal cont pref prk4)) =
    ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.authKEMPRK4e3mToPRF ideal samplePref cont)) := by
  intro src
  simp only [KeyDerivation.idealOutput, src, PRF.realExperiment, authKEMPRK4e3mToKDF,
    authKEMPRK4e3mToPRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
    PMF.bind_const, pmf_norm]
  peel_binds pref prk4
  cases ideal
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  · simp only [↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]

private theorem eval_authKEMPRK4e3mToPRF_ideal_eq
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    ProbComp.eval (PRF.idealExperiment (S.authKEMPRK4e3mToPRF false samplePref cont)) =
      ProbComp.eval (PRF.idealExperiment (S.authKEMPRK4e3mToPRF true samplePref cont)) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [authKEMPRK4e3mToPRF, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
    memoize, List.lookup,
    edhocLabel_pair_beq_false (by decide : EDHOCLabel.prkOut ≠ EDHOCLabel.mac3),
    ProbComp.eval_uniform, PMF.map_bind, pmf_norm,
    show (fun x : Bool => x) = id from rfl, PMF.map_id]

/-- **Shared `AuthKEM-EDHOC` Post-`PRK_3e2m` Tail Reduction (`PRK_out` alone):** starting from an
independent uniform `PRK_3e2m ← $ᵗ K`, replacing the real `PRK_out` with an independent uniform key
is bounded by `PRK_3e2m` PRF, `PRK_4e3m` KDF, and `PRK_4e3m` PRF (on both challenge branches). -/
theorem authKEMFromPRK3e2m_adv_le
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (cont : V → CT3 → K → ProbComp Bool) :
    let src4 := (ProbComp.eval samplePref).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    Game.advantage
      ((ProbComp.eval samplePref).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m false cont pref prk3e2m))
      ((ProbComp.eval samplePref).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m true cont pref prk3e2m)) ≤
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false samplePref cont) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval (S.authKEMPRK4e3mToKDF false cont pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false samplePref cont) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true samplePref cont) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval (S.authKEMPRK4e3mToKDF true cont pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true samplePref cont) := by
  intro src4
  rw [← S.eval_authKEMPRK3e2mToPRF_real false samplePref cont,
      ← S.eval_authKEMPRK3e2mToPRF_real true samplePref cont]
  game_trans [
    ProbComp.eval (PRF.idealExperiment (S.authKEMPRK3e2mToPRF false samplePref cont)),
    ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.authKEMPRK4e3mToPRF false samplePref cont)),
    ProbComp.eval (PRF.idealExperiment (S.authKEMPRK4e3mToPRF false samplePref cont)),
    ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.authKEMPRK4e3mToPRF true samplePref cont)),
    ProbComp.eval (PRF.idealExperiment (S.authKEMPRK3e2mToPRF true samplePref cont))]
    using [
      le_rfl,
      by rw [S.eval_authKEMPRK3e2mToPRF_ideal false samplePref cont,
          ← S.eval_authKEMPRK4e3mToPRF_real false samplePref cont],
      le_rfl,
      by rw [S.eval_authKEMPRK4e3mToPRF_ideal_eq samplePref cont, Game.advantage_comm],
      by rw [S.eval_authKEMPRK3e2mToPRF_ideal true samplePref cont,
          ← S.eval_authKEMPRK4e3mToPRF_real true samplePref cont, Game.advantage_comm],
      (Game.advantage_comm _ _).le]
  exact le_rfl

private theorem authKEMFS_prefix_adv_le (ideal : Bool) (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    let src2e := (ProbComp.eval S.kemE.keyGen).bind fun keysE =>
      (ProbComp.eval (S.kemE.encaps keysE.1)).bind fun encE =>
        (ProbComp.eval sampleSS).map fun ssE' => (keysE.1, encE.1, ssE')
    let src3 := (ProbComp.eval (S.authKEMFSPrefixWithSSR p)).bind fun ps =>
      (PMF.uniformOfFintype K).map fun salt3 => (ps, salt3)
    Game.advantage
      (ProbComp.eval (S.authKEMKeyIndExperiment p A ideal))
      ((ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A) pref prk3e2m)) ≤
      Experiment.advantage
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE ideal p A) false)
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE ideal p A) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF ideal p A pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF ideal p A) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A) pref k)) := by
  intro src2e src3
  have hExpEq : ProbComp.eval (S.authKEMKeyIndExperiment p A ideal) =
      ProbComp.eval (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE ideal p A) false) := by
    simp only [authKEMKeyIndExperiment, KEM.cpaExperiment, authKEMFSToKemE,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI keysR keysE encE encI encR
    rfl
  have hKemToKdf :
      ProbComp.eval (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE ideal p A) true) =
      KeyDerivation.realOutput src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF ideal p A pkct k)) := by
    simp only [KEM.cpaExperiment, authKEMFSToKemE, authKEMFSToPRK2eKDF, KeyDerivation.realOutput,
      resp1Det, src2e, ↓reduceIte, ProbComp.eval_bind, pmf_norm]
  have hKdfToPrf :
      KeyDerivation.idealOutput src2e (fun (pkE, ctE, _) => (pkE, ctE)) (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF ideal p A pkct k)) =
      ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF ideal p A)) := by
    simp only [KeyDerivation.idealOutput, src2e, PRF.realExperiment, authKEMFSToPRK2eKDF,
      authKEMFSToPRK2ePRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      PMF.bind_const, pmf_norm]
    peel_binds keysE encE prk2e keysI keysR encI encR
    rfl
  have hPrfToKdf3 :
      ProbComp.eval (PRF.idealExperiment (S.authKEMFSToPRK2ePRF ideal p A)) =
      KeyDerivation.realOutput src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A) pref k)) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [authKEMFSToPRK2ePRF, KeyDerivation.realOutput, src3, authKEMFSPrefixWithSSR,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
      memoize, List.lookup,
      edhocLabel_pair_beq_false (by decide : EDHOCLabel.salt3e2m ≠ EDHOCLabel.keystream2),
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]
  have hKdf3Ideal :
      KeyDerivation.idealOutput src3 (fun ((pref, _), _) => pref) (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A) pref k)) =
      (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m ideal (authKEMFSCont A) pref prk3e2m) := by
    simp only [KeyDerivation.idealOutput, src3, authKEMFSPrefix, ProbComp.eval_map,
      pmf_norm, PMF.bind_const]
  rw [hExpEq, ← hKdf3Ideal]
  game_trans [
    ProbComp.eval (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE ideal p A) true),
    ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
      (S.authKEMFSToPRK2ePRF ideal p A)),
    ProbComp.eval (PRF.idealExperiment (S.authKEMFSToPRK2ePRF ideal p A))]
    using [
      le_rfl,
      by rw [hKemToKdf, ← hKdfToPrf],
      le_rfl,
      by rw [hPrfToKdf3]]
  exact le_rfl

/-- **Forward-Secret `PRK_out` Session-Key Indistinguishability for `AuthKEM-EDHOC`:**
even when BOTH long-term static KEM secret keys `(sk_I, sk_R)` are compromised and revealed with
the full 3-message transcript, distinguishing `PRK_out` alone from an independent uniform key
reduces to ephemeral `kemE` IND-CPA, `PRK_2e` KDF/PRF, `PRK_3e2m` KDF/PRF, and `PRK_4e3m`
KDF/PRF. -/
theorem authKEM_keyInd_adv_le (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    let src2e := (ProbComp.eval S.kemE.keyGen).bind fun keysE =>
      (ProbComp.eval (S.kemE.encaps keysE.1)).bind fun encE =>
        (ProbComp.eval sampleSS).map fun ssE' => (keysE.1, encE.1, ssE')
    let src3 := (ProbComp.eval (S.authKEMFSPrefixWithSSR p)).bind fun ps =>
      (PMF.uniformOfFintype K).map fun salt3 => (ps, salt3)
    let src4 := (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMKeyIndExperiment p A false)
      (S.authKEMKeyIndExperiment p A true) ≤
      (Experiment.advantage
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE false p A) false)
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE false p A) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF false p A pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF false p A) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (authKEMFSCont A) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMFSPrefix p) (authKEMFSCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (authKEMFSCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMFSPrefix p) (authKEMFSCont A)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMFSPrefix p) (authKEMFSCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (authKEMFSCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMFSPrefix p) (authKEMFSCont A))) +
      (Experiment.advantage
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE true p A) false)
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE true p A) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF true p A pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF true p A) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (authKEMFSCont A) pref k))) := by
  intro src2e src3 src4
  game_trans [
    (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).bind fun prk3e2m =>
        ProbComp.eval (S.authKEMRunFromPRK3e2m false (authKEMFSCont A) pref prk3e2m),
    (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).bind fun prk3e2m =>
        ProbComp.eval (S.authKEMRunFromPRK3e2m true (authKEMFSCont A) pref prk3e2m)]
    using [
      S.authKEMFS_prefix_adv_le false sampleSS p A,
      S.authKEMFromPRK3e2m_adv_le (S.authKEMFSPrefix p) (authKEMFSCont A),
      S.authKEMFS_prefix_adv_le true sampleSS p A]

/-- **Forward-Secret `prkOut`-Free OSCORE Exporter Indistinguishability for `AuthKEM-EDHOC`:**
without exposing `PRK_out` or `PRK_exporter`, distinguishing `(OSCORE Master Secret, OSCORE Master
Salt)` from two independent uniform keys composes `authKEM_keyInd_adv_le` on
`authKEMExporterToKeyInd A` with `edhocExporterTail_adv_le` (using `info := fun _ => ()`). -/
theorem authKEM_exporterInd_adv_le (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool) :
    let B := S.authKEMExporterToKeyInd A
    let src2e := (ProbComp.eval S.kemE.keyGen).bind fun keysE =>
      (ProbComp.eval (S.kemE.encaps keysE.1)).bind fun encE =>
        (ProbComp.eval sampleSS).map fun ssE' => (keysE.1, encE.1, ssE')
    let src3 := (ProbComp.eval (S.authKEMFSPrefixWithSSR p)).bind fun ps =>
      (PMF.uniformOfFintype K).map fun salt3 => (ps, salt3)
    let src4 := (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMExporterIndExperiment p A false)
      (S.authKEMExporterIndExperiment p A true) ≤
      ((Experiment.advantage
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE false p B) false)
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE false p B) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF false p B pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF false p B) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (authKEMFSCont B) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMFSPrefix p) (authKEMFSCont B)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (authKEMFSCont B) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMFSPrefix p) (authKEMFSCont B)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMFSPrefix p) (authKEMFSCont B)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (authKEMFSCont B) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMFSPrefix p) (authKEMFSCont B))) +
      (Experiment.advantage
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE true p B) false)
        (S.kemE.cpaExperiment sampleSS (S.authKEMFSToKemE true p B) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype K)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF true p B pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF true p B) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (authKEMFSCont B) pref k)))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey (S.authKEMFSViewSample p)
          (fun v ms salt => A v (ms, salt)) u prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMFSViewSample p) (fun v ms salt => A v (ms, salt)))) := by
  intro B src2e src3 src4
  have hFalse : ProbComp.eval (S.authKEMExporterIndExperiment p A false) =
      ProbComp.eval (S.authKEMKeyIndExperiment p B false) := by
    simp only [authKEMExporterIndExperiment, authKEMKeyIndExperiment, authKEMRunFromPRK3e2m,
      authKEMFSCont, B, authKEMExporterToKeyInd, Bool.false_eq_true, ↓reduceIte]
  have hMid : ProbComp.eval (S.authKEMKeyIndExperiment p B true) =
      (ProbComp.eval (S.authKEMFSViewSample p)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun prkOut =>
          let prkExp := S.expand prkOut .prkExporter S.emptyDigest
          ProbComp.eval (A v (S.exportKey prkExp false, S.exportKey prkExp true)) := by
    simp only [authKEMKeyIndExperiment, authKEMRunFromPRK3e2m, authKEMFSCont, B,
      authKEMExporterToKeyInd, authKEMFSViewSample, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hTrue : ProbComp.eval (S.authKEMExporterIndExperiment p A true) =
      (ProbComp.eval (S.authKEMFSViewSample p)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun uMS =>
          (PMF.uniformOfFintype K).bind fun uSalt =>
            ProbComp.eval (A v (uMS, uSalt)) := by
    simp only [authKEMExporterIndExperiment, authKEMFSViewSample, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hTail : Game.advantage (ProbComp.eval (S.authKEMKeyIndExperiment p B true))
      (ProbComp.eval (S.authKEMExporterIndExperiment p A true)) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey (S.authKEMFSViewSample p)
          (fun v ms salt => A v (ms, salt)) u prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMFSViewSample p) (fun v ms salt => A v (ms, salt))) := by
    rw [hMid, hTrue]
    exact edhocExporterTail_adv_le S.expand S.emptyDigest S.exportKey
      (S.authKEMFSViewSample p) (fun v ms salt => A v (ms, salt))
  rw [Experiment.advantage, hFalse]
  game_trans [ProbComp.eval (S.authKEMKeyIndExperiment p B true)]
    using [S.authKEM_keyInd_adv_le sampleSS p B, hTail]

omit [Fintype D] [DecidableEq D] in
private theorem authKEMRespAuth_prefix_adv_le (ideal : Bool) (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    let src3 := (ProbComp.eval (S.authKEMRespAuthPrefixWithSalt p)).bind fun ps =>
      (ProbComp.eval sampleSS).map fun ssR' => (ps, ssR')
    Game.advantage
      (ProbComp.eval (S.authKEMRespAuthExperiment p A ideal))
      ((ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A) pref prk3e2m)) ≤
      Experiment.advantage
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR ideal p A) false)
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR ideal p A) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A) pref k)) := by
  intro src3
  have hExpEq : ProbComp.eval (S.authKEMRespAuthExperiment p A ideal) =
      ProbComp.eval (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR ideal p A) false) := by
    simp only [authKEMRespAuthExperiment, KEM.cpaExperiment, authKEMRespAuthToKemR,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  have hKemToKdf :
      ProbComp.eval (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR ideal p A) true) =
      KeyDerivation.realOutput src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A) pref k)) := by
    simp only [KEM.cpaExperiment, authKEMRespAuthToKemR, KeyDerivation.realOutput, src3,
      authKEMRespAuthPrefixWithSalt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    peel_binds keysR encR ssR' keysE keysI encE encI
    rfl
  have hKdfIdeal :
      KeyDerivation.idealOutput src3 (fun ((pref, _), _) => pref) (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A) pref k)) =
      (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
        (PMF.uniformOfFintype K).bind fun prk3e2m =>
          ProbComp.eval (S.authKEMRunFromPRK3e2m ideal (authKEMRespAuthCont A) pref prk3e2m) := by
    simp only [KeyDerivation.idealOutput, src3, authKEMRespAuthPrefix, ProbComp.eval_map,
      pmf_norm, PMF.bind_const]
  rw [hExpEq, ← hKdfIdeal]
  game_trans [
    ProbComp.eval (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR ideal p A) true)]
    using [
      le_rfl,
      by rw [hKemToKdf]]
  exact le_rfl

/-- **Responder Implicit Authentication (`PRK_out` alone) for `AuthKEM-EDHOC`:** even when BOTH
ephemeral `sk_E` and initiator static `sk_I` are revealed alongside the full transcript (only
responder static `sk_R` remains secret), distinguishing `PRK_out` alone from an independent uniform
key reduces to responder static `kemR` IND-CPA, `PRK_3e2m` KDF/PRF, and `PRK_4e3m` KDF/PRF. -/
theorem authKEM_respImplicitAuth_adv_le (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 → K → ProbComp Bool) :
    let src3 := (ProbComp.eval (S.authKEMRespAuthPrefixWithSalt p)).bind fun ps =>
      (ProbComp.eval sampleSS).map fun ssR' => (ps, ssR')
    let src4 := (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMRespAuthExperiment p A false)
      (S.authKEMRespAuthExperiment p A true) ≤
      (Experiment.advantage
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR false p A) false)
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR false p A) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (authKEMRespAuthCont A) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (authKEMRespAuthCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont A)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (authKEMRespAuthCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont A))) +
      (Experiment.advantage
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR true p A) false)
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR true p A) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (authKEMRespAuthCont A) pref k))) := by
  intro src3 src4
  game_trans [
    (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).bind fun prk3e2m =>
        ProbComp.eval (S.authKEMRunFromPRK3e2m false (authKEMRespAuthCont A) pref prk3e2m),
    (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).bind fun prk3e2m =>
        ProbComp.eval (S.authKEMRunFromPRK3e2m true (authKEMRespAuthCont A) pref prk3e2m)]
    using [
      S.authKEMRespAuth_prefix_adv_le false sampleSS p A,
      S.authKEMFromPRK3e2m_adv_le (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont A),
      S.authKEMRespAuth_prefix_adv_le true sampleSS p A]

/-- **Responder Implicit Authentication (`prkOut`-Free OSCORE Exporter) for `AuthKEM-EDHOC`:**
without exposing `PRK_out` or `PRK_exporter`, distinguishing `(OSCORE Master Secret, OSCORE Master
Salt)` from two independent uniform keys composes `authKEM_respImplicitAuth_adv_le` on
`authKEMRespAuthExporterToKeyInd A` with `edhocExporterTail_adv_le` (`info := fun _ => ()`). -/
theorem authKEM_respImplicitAuth_exporter_adv_le (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool) :
    let B := S.authKEMRespAuthExporterToKeyInd A
    let src3 := (ProbComp.eval (S.authKEMRespAuthPrefixWithSalt p)).bind fun ps =>
      (ProbComp.eval sampleSS).map fun ssR' => (ps, ssR')
    let src4 := (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype K).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMRespAuthExporterExperiment p A false)
      (S.authKEMRespAuthExporterExperiment p A true) ≤
      ((Experiment.advantage
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR false p B) false)
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR false p B) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (authKEMRespAuthCont B) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont B)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (authKEMRespAuthCont B) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont B)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont B)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype K)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (authKEMRespAuthCont B) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMRespAuthPrefix p) (authKEMRespAuthCont B))) +
      (Experiment.advantage
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR true p B) false)
        (S.kemR.cpaExperiment sampleSS (S.authKEMRespAuthToKemR true p B) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype K)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (authKEMRespAuthCont B) pref k)))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey
          (S.authKEMRespAuthViewSample p) (fun v ms salt => A v (ms, salt)) u prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMRespAuthViewSample p)
          (fun v ms salt => A v (ms, salt)))) := by
  intro B src3 src4
  have hFalse : ProbComp.eval (S.authKEMRespAuthExporterExperiment p A false) =
      ProbComp.eval (S.authKEMRespAuthExperiment p B false) := by
    simp only [authKEMRespAuthExporterExperiment, authKEMRespAuthExperiment, authKEMRunFromPRK3e2m,
      authKEMRespAuthCont, B, authKEMRespAuthExporterToKeyInd, Bool.false_eq_true, ↓reduceIte]
  have hMid : ProbComp.eval (S.authKEMRespAuthExperiment p B true) =
      (ProbComp.eval (S.authKEMRespAuthViewSample p)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun prkOut =>
          let prkExp := S.expand prkOut .prkExporter S.emptyDigest
          ProbComp.eval (A v (S.exportKey prkExp false, S.exportKey prkExp true)) := by
    simp only [authKEMRespAuthExperiment, authKEMRunFromPRK3e2m, authKEMRespAuthCont, B,
      authKEMRespAuthExporterToKeyInd, authKEMRespAuthViewSample, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hTrue : ProbComp.eval (S.authKEMRespAuthExporterExperiment p A true) =
      (ProbComp.eval (S.authKEMRespAuthViewSample p)).bind fun v =>
        (PMF.uniformOfFintype K).bind fun uMS =>
          (PMF.uniformOfFintype K).bind fun uSalt =>
            ProbComp.eval (A v (uMS, uSalt)) := by
    simp only [authKEMRespAuthExporterExperiment, authKEMRespAuthViewSample, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  have hTail : Game.advantage (ProbComp.eval (S.authKEMRespAuthExperiment p B true))
      (ProbComp.eval (S.authKEMRespAuthExporterExperiment p A true)) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype K)
        (fun u prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey
          (S.authKEMRespAuthViewSample p) (fun v ms salt => A v (ms, salt)) u prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMRespAuthViewSample p)
          (fun v ms salt => A v (ms, salt))) := by
    rw [hMid, hTrue]
    exact edhocExporterTail_adv_le S.expand S.emptyDigest S.exportKey
      (S.authKEMRespAuthViewSample p) (fun v ms salt => A v (ms, salt))
  rw [Experiment.advantage, hFalse]
  game_trans [ProbComp.eval (S.authKEMRespAuthExperiment p B true)]
    using [S.authKEM_respImplicitAuth_adv_le sampleSS p B, hTail]

/-- **Active KCI-Resistant Initiator Explicit Authentication for `AuthKEM-EDHOC`:** even when the
responder's long-term static secret `sk_R` is compromised and given to an active adversary `A` who
picks `message_1` (including its own `pk_E`) and sees `message_2` and `enc_E`, the probability that
`S.resp2` accepts `A`'s forged `message_3` is bounded by initiator static `kemI` IND-CPA, `PRK_4e3m`
KDF, `PRK_4e3m` Expand PRF (1 query), and `(Fintype.card K : ℝ≥0)⁻¹`. -/
theorem authKEM_initExplicitAuth_adv_le [DecidableEq K] {St : Type} (sampleSS : ProbComp SS)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St) :
    let src4 := (ProbComp.eval (S.authKEMInitAuthExtract p A)).bind fun info =>
      (ProbComp.eval sampleSS).map fun ssI' => (info, ssI')
    let drv4 : Option (K × D × K) × SS → K := fun t =>
      match t.1 with
      | none => S.extractNext (Classical.arbitrary K) t.2
      | some (salt4, _, _) => S.extractNext salt4 t.2
    (S.authKEMInitAuthExperiment p A).succProbability ≤
      Experiment.advantage
        (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) false)
        (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) true) +
      KeyDerivation.advantage src4 Prod.fst drv4 (PMF.uniformOfFintype K)
        (fun info prk4 => ProbComp.eval (S.authKEMInitAuthToPRK4e3mKDF info prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMInitAuthToPRK4e3mPRF p A) +
      (Fintype.card K : ℝ≥0)⁻¹ := by
  intro src4 drv4
  have hExpEq : ProbComp.eval (S.authKEMInitAuthExperiment p A) =
      ProbComp.eval (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) false) := by
    simp only [authKEMInitAuthExperiment, KEM.cpaExperiment, authKEMInitAuthToKemI,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  have hKemToKdf :
      ProbComp.eval (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) true) =
      KeyDerivation.realOutput src4 Prod.fst drv4
        (fun info prk4 => ProbComp.eval (S.authKEMInitAuthToPRK4e3mKDF info prk4)) := by
    simp only [KEM.cpaExperiment, authKEMInitAuthToKemI, KeyDerivation.realOutput, src4,
      authKEMInitAuthExtract, authKEMInitAuthToPRK4e3mKDF, resp2, resp1Det, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI encI ssI' keysR p1 encE msg3
    cases hR : S.kemR.decaps keysR.2 msg3.ctR with
    | none => simp only [ProbComp.eval_pure, pmf_norm, Option.isSome_none]
    | some ssR =>
      let th2 := S.hashTH2 encE.1 p1.1
      let prk2e := S.extract2e th2 encE.2
      let prk3e2m := S.extractNext (S.expand prk2e .salt3e2m th2) ssR
      let th3 := S.hashTH3 th2 ⟨p.cR, p.idCredR, encI.1, p.ead2⟩ msg3.ctR
      cases hDec : S.aead3.decrypt (S.expand prk3e2m .k3 th3) msg3.ciphertext3 th3
          (S.expand prk3e2m .iv3 th3) with
      | none =>
        dsimp only [th2, prk2e, prk3e2m, th3] at hDec
        simp only [hDec, ProbComp.eval_pure, pmf_norm, Option.isSome_none]
      | some pt3 =>
        dsimp only [th2, prk2e, prk3e2m, th3] at hDec
        simp only [hDec, drv4, ProbComp.eval_pure, pmf_norm]
        split_ifs with hm
        · simp only [hm, ↓reduceIte, decide_true, Option.isSome_some]
        · simp only [hm, ↓reduceIte, decide_false, Option.isSome_none]
  have hKdfToPrf :
      KeyDerivation.idealOutput src4 Prod.fst (PMF.uniformOfFintype K)
        (fun info prk4 => ProbComp.eval (S.authKEMInitAuthToPRK4e3mKDF info prk4)) =
      ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMInitAuthToPRK4e3mPRF p A)) := by
    simp only [KeyDerivation.idealOutput, src4, PRF.realExperiment, authKEMInitAuthToPRK4e3mKDF,
      authKEMInitAuthToPRK4e3mPRF, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, PMF.bind_const, pmf_norm]
    peel_binds info prk4
    cases info with
    | none => simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
    | some _ => simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  have hIdealLe :
      Game.succProbability (ProbComp.eval (PRF.idealExperiment
        (S.authKEMInitAuthToPRK4e3mPRF p A))) ≤ (Fintype.card K : ℝ≥0)⁻¹ := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [authKEMInitAuthToPRK4e3mPRF, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.map_bind, pmf_norm]
    have hBound :
        Game.succProbability
          ((ProbComp.eval (S.authKEMInitAuthExtract p A)).bind fun info =>
            (PMF.uniformOfFintype K).bind fun u =>
              (PMF.pure (match info with | none => Classical.arbitrary K | some (_, _, m) => m)).map
                fun m => decide (m = u)) = (Fintype.card K : ℝ≥0)⁻¹ :=
      Game.succProbability_bind_uniformOfFintype_decide_eq _ _
    rw [← hBound]
    refine Game.succProbability_bind_mono_on_support _ fun info _ => ?_
    cases info with
    | none =>
      simp only [ProbOracleComp.runWith_pure, pmf_norm, Game.succProbability, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
      exact zero_le
    | some t =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, memoize, List.lookup, PMF.map_bind, pmf_norm, le_refl]
  have hAdv :
      Game.advantage (ProbComp.eval (S.authKEMInitAuthExperiment p A))
        (ProbComp.eval (PRF.idealExperiment (S.authKEMInitAuthToPRK4e3mPRF p A))) ≤
      Experiment.advantage
        (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) false)
        (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) true) +
      KeyDerivation.advantage src4 Prod.fst drv4 (PMF.uniformOfFintype K)
        (fun info prk4 => ProbComp.eval (S.authKEMInitAuthToPRK4e3mKDF info prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMInitAuthToPRK4e3mPRF p A) := by
    rw [hExpEq]
    game_trans [
      ProbComp.eval (S.kemI.cpaExperiment sampleSS (S.authKEMInitAuthToKemI p A) true),
      ProbComp.eval (PRF.realExperiment (fun k (q : EDHOCLabel × D) => S.expand k q.1 q.2)
        (S.authKEMInitAuthToPRK4e3mPRF p A))]
      using [
        le_rfl,
        by rw [hKemToKdf, ← hKdfToPrf],
        le_rfl]
    exact le_rfl
  exact (Game.succProbability_le_add_of_advantage_le hAdv).trans
    ((add_comm _ _).le.trans (add_le_add le_rfl hIdealLe))

end SecurityProofs

end AuthKEMEDHOCScheme

end Cslib.Crypto.Protocols.IoT
