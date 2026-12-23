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
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.IntCtxt
public import CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESpec
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop

/-!
# RFC 10021 Group OSCORE Security Games, Reductions, and EDHOC Exporter Composition

This module proves concrete fixed-parameter security reductions in `ℝ≥0` for RFC 10021 Group OSCORE
(`GroupOSCOREScheme`) and composes them end-to-end with RFC 9528 EDHOC SIGMA-I and `AuthKEM-EDHOC`
exporter security:

1. **Multi-Sender Group OSCORE AEAD Confidentiality & Integrity
   (`groupOSCOREExtendedCipher`, `groupOSCORE_multiSender_cpa_adv_le`,
   `groupOSCORE_multiSender_intCtxt_adv_le`):**
   * Reuses `Cslib.Crypto.Protocols.AEAD.extendNonceCipher`, `cpaAdvantage_extendNonceCipher_le`,
     and `intCtxtAdvantage_extendNonceCipher_le` directly over per-sender `Sender Key` derivation
     `mk ↦ sid ↦ S.deriveSenderKey mk gid sid`, for any adaptive `q₁`-sender `PrefixBudgeted`
     adversary.
2. **Group Mode Insider Source Authentication (`groupOSCOREGroupAuthExperiment`,
   `groupOSCORE_groupMode_sourceAuth_adv_le`):**
   * Even against a malicious insider group member who holds the group `Master Key` `mk` (and can
     derive `Common IV` and every `Sender Key`), forging an accepted Group Mode packet attributed
     to an honest sender reduces directly to `S.counterSig.eufCmaExperiment`.
3. **Cross-Mode Key Independence & Insider-Secure Pairwise Mode
   (`groupOSCORE_crossMode_keyIndep_adv_le`, `groupOSCORE_pairwiseMode_insider_cpa_adv_le`,
   `groupOSCORE_pairwiseMode_insider_intCtxt_adv_le`):**
   * Positive counterpart to `brokenGroupOSCORE_crossMode_cpa_advantage_eq_one`: distinct HKDF
     info strings (`oscoreKeyTypeKey ≠ oscoreKeyTypePairwise`) separate Group Mode and Pairwise
     Mode keys up to `PRF.advantage`.
   * Insider-secure Pairwise Mode: even when `mk` and the sender's Group Mode `Sender Key` are
     known to an insider group member, Pairwise Mode between honest static DH peers reduces to
     static-static `ddhAdvantage`, `KeyDerivation.advantage` on `derivePairwiseKey`, and
     single-user `S.aead.cpaAdvantage` / `S.aead.intCtxtAdvantage`.
4. **End-to-End EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition
   (`edhocSigmaToGroupOSCORE_cpa_adv_le`, `edhocSigmaToGroupOSCORE_intCtxt_adv_le`,
   `authKEMToGroupOSCORE_cpa_adv_le`):**
   * Replaces the EDHOC-exported `oscoreMasterSecret` with an independent uniform Group OSCORE
     master key via `edhocSigma_exporterInd_adv_le` / `authKEM_exporterInd_adv_le`, then applies
     multi-sender Group OSCORE IND-CPA / INT-CTXT security.

## Scope

Fixed-parameter concrete reductions in `ℝ≥0`; strict-PPT / oracle-PPT efficiency certificates for
every newly defined explicit reduction live in `CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREExtendedCipher`: multi-sender
  `NonceCipher` over `SID × N` instantiating `extendNonceCipher`.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREGroupAuthExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREToCounterSigForger`: insider Group Mode
  source-authentication experiment and EUF-CMA reduction.
* `Cslib.Crypto.Protocols.IoT.groupOSCORECrossModeExperiment`,
  `Cslib.Crypto.Protocols.IoT.groupOSCORECrossModeToPRF`: cross-mode key-independence experiment
  and PRF distinguisher.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREPairwiseInsiderCPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREPairwiseInsiderIntCtxtExperiment`,
  and reductions `groupOSCOREPairwiseCPAToDDH`, `groupOSCOREPairwiseCPAToKDF`,
  `groupOSCOREPairwiseCPAToAEAD`, `groupOSCOREPairwiseIntCtxtToDDH`,
  `groupOSCOREPairwiseIntCtxtToKDF`, `groupOSCOREPairwiseIntCtxtToAEAD`.
* `Cslib.Crypto.Protocols.IoT.edhocSigmaGroupOSCORECPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaGroupOSCOREIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.IoT.authKEMGroupOSCORECPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToFSCPA`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToMultiSenderCPA`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToFSIntCtxt`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToMultiSenderIntCtxt`,
  `Cslib.Crypto.Protocols.IoT.authKEMOSCOREToFSCPA`,
  `Cslib.Crypto.Protocols.IoT.authKEMOSCOREToMultiSenderCPA`: stateful exporter-composition
  experiments and reduction adapters.

## Main results

* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_multiSender_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_multiSender_intCtxt_adv_le`:
  multi-sender Group OSCORE IND-CPA and INT-CTXT reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_groupMode_sourceAuth_adv_le`:
  Group Mode insider source-authentication reduction to countersignature EUF-CMA.
* `Cslib.Crypto.Protocols.IoT.groupOSCORE_crossMode_keyIndep_adv_le`: cross-mode key-independence
  reduction to PRF security.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_pairwiseMode_insider_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_pairwiseMode_insider_intCtxt_adv_le`:
  insider-secure Pairwise Mode IND-CPA and INT-CTXT reductions.
* `Cslib.Crypto.Protocols.IoT.edhocSigmaToGroupOSCORE_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaToGroupOSCORE_intCtxt_adv_le`,
  `Cslib.Crypto.Protocols.IoT.authKEMToGroupOSCORE_cpa_adv_le`: end-to-end EDHOC / AuthKEM-EDHOC
  to Group OSCORE exporter-composition theorems.

## References

* M. Tiloca, G. Selander, F. Palombini, J. Preuß Mattsson, and R. Höglund, *Group Object Security
  for Constrained RESTful Environments (Group OSCORE)*, IETF RFC 10021 (locator not verified).
* G. Selander, J. Preuß Mattsson, F. Palombini, and L. Seitz, *Object Security for Constrained
  RESTful Environments (OSCORE)*, IETF RFC 8613, July 2019 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 5.5, 9.5, 10.5, and 13.1.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability
open scoped NNReal ENNReal

/-! ## 1. Cross-Mode Key Independence -/

/-- Byte-level HKDF info separation between RFC 10021 Group Mode (`"Key"`) and Pairwise Mode
(`"Pairwise Key"`): identical `(senderID, gid, algAead, keyLen)` parameters always produce distinct
HKDF info byte strings across the two modes. -/
theorem groupOSCORE_modeInfo_ne (senderID : List Byte) (gid : Option (List Byte))
    (algAead keyLen : ℕ) (out : List Byte)
    (hGroup : oscoreInfo senderID gid algAead oscoreKeyTypeKey keyLen = some out) :
    oscoreInfo senderID gid algAead oscoreKeyTypePairwise keyLen ≠ some out := fun hPair =>
  oscoreKeyTypeKey_ne_pairwise (oscoreInfo_injective hGroup hPair).2.2.2.1

/-- **Cross-Mode Key-Independence Experiment:** distinguishes the real pair
`(Group Mode Sender Key, Pairwise Mode Base Key)` derived via `deriveModeKey mk` (`bit = false`)
from two independent uniform keys (`bit = true`), providing the positive counterpart to
`brokenGroupOSCORE_crossMode_cpa_advantage_eq_one`. -/
@[expose] noncomputable def groupOSCORECrossModeExperiment {MK K : Type}
    [Fintype MK] [Nonempty MK] [Fintype K] [Nonempty K]
    (deriveModeKey : MK → GroupOSCOREMode → K) (A : K × K → ProbComp Bool)
    (bit : Bool) : Experiment := do
  if bit then
    let kGroup ← $ᵗ K
    let kPair ← $ᵗ K
    A (kGroup, kPair)
  else
    let mk ← $ᵗ MK
    A (deriveModeKey mk .groupMode, deriveModeKey mk .pairwiseMode)

/-- Explicit 2-query PRF distinguisher for `groupOSCORE_crossMode_keyIndep_adv_le`. -/
@[expose] def groupOSCORECrossModeToPRF {K : Type} (A : K × K → ProbComp Bool) :
    ProbOracleComp (fun _ : GroupOSCOREMode => K) Bool := do
  let kGroup ← ProbOracleComp.query GroupOSCOREMode.groupMode
  let kPair ← ProbOracleComp.query GroupOSCOREMode.pairwiseMode
  ProbOracleComp.sample (A (kGroup, kPair))

/-- **Cross-Mode Key Independence Reduction:** when Group Mode and Pairwise Mode keys are derived
from the same master key under distinct mode labels (`.groupMode ≠ .pairwiseMode`), they are
indistinguishable from two independent uniform keys up to `PRF.advantage`. -/
theorem groupOSCORE_crossMode_keyIndep_adv_le {MK K : Type}
    [Fintype MK] [Nonempty MK] [Fintype K] [Nonempty K]
    (deriveModeKey : MK → GroupOSCOREMode → K) (A : K × K → ProbComp Bool) :
    Experiment.advantage
      (groupOSCORECrossModeExperiment deriveModeKey A false)
      (groupOSCORECrossModeExperiment deriveModeKey A true) ≤
      PRF.advantage deriveModeKey (groupOSCORECrossModeToPRF A) := by
  have hReal : ProbComp.eval (groupOSCORECrossModeExperiment deriveModeKey A false) =
      ProbComp.eval (PRF.realExperiment deriveModeKey (groupOSCORECrossModeToPRF A)) := by
    simp only [groupOSCORECrossModeExperiment, PRF.realExperiment, groupOSCORECrossModeToPRF,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
      ProbComp.eval_pure, pmf_norm]
  have hIdeal : ProbComp.eval (groupOSCORECrossModeExperiment deriveModeKey A true) =
      ProbComp.eval (PRF.idealExperiment (groupOSCORECrossModeToPRF A)) := by
    simp only [groupOSCORECrossModeExperiment, PRF.idealExperiment, groupOSCORECrossModeToPRF,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_sample, ProbComp.eval_pure, pmf_norm]
    exact (PRF.eval_ideal_two GroupOSCOREMode.groupMode GroupOSCOREMode.pairwiseMode
      (by decide) (fun kG kP => A (kG, kP))).symm
  rw [Experiment.advantage, hReal, hIdeal]

namespace GroupOSCOREScheme

/-! ## 2. Multi-Sender Group OSCORE AEAD Confidentiality & Integrity -/

section MultiSenderAEAD

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- Multi-sender Group OSCORE AEAD cipher over split nonces `SID × N` instantiating
`Cslib.Crypto.Protocols.AEAD.extendNonceCipher` with per-sender key derivation
`mk ↦ sid ↦ S.deriveSenderKey mk gid sid`. -/
@[expose] def groupOSCOREExtendedCipher (gid : GID) : NonceCipher MK M D CT (SID × N) :=
  extendNonceCipher (fun mk sid => S.deriveSenderKey mk gid sid) S.aead

/-- `groupOSCOREExtendedCipher` inherits AEAD decryption correctness unconditionally. -/
theorem correct_groupOSCOREExtendedCipher (gid : GID) (haead : S.aead.Correct) :
    (S.groupOSCOREExtendedCipher gid).Correct :=
  correct_extendNonceCipher haead

/-- **Multi-Sender Group OSCORE IND-CPA Reduction:** for any adaptive adversary touching at most
`q₁` distinct senders (`PrefixBudgeted`), multi-sender IND-CPA reduces to PRF security of
`deriveSenderKey · gid` (`kdfCPAReduction`) plus `q₁` copies of single-user `S.aead.cpaAdvantage`
(`hybridCPAReduction`). -/
theorem groupOSCORE_multiSender_cpa_adv_le
    [Fintype MK] [Nonempty MK] [Fintype SID] [DecidableEq SID]
    [Fintype K] [Nonempty K] [DecidableEq N]
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ} {A : ProbOracleComp (fun _ : MessagePair M × D × (SID × N) => Option CT) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    (S.groupOSCOREExtendedCipher gid).cpaAdvantage (ProbComp.uniform MK) valid
        (validNoncePair validSID validN) A ≤
      PRF.advantage (fun mk sid => S.deriveSenderKey mk gid sid)
        (kdfCPAReduction S.aead valid validSID validN false A) +
      PRF.advantage (fun mk sid => S.deriveSenderKey mk gid sid)
        (kdfCPAReduction S.aead valid validSID validN true A) +
      ∑ j ∈ Finset.range q₁,
        S.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction S.aead valid validSID validN sampleKey' j A) :=
  cpaAdvantage_extendNonceCipher_le (fun mk sid => S.deriveSenderKey mk gid sid) S.aead
    valid validSID validN hSample hA

/-- **Multi-Sender Group OSCORE INT-CTXT Reduction:** for any adaptive adversary touching at most
`q₁` distinct senders across encryption queries and candidate forgery (`PrefixBudgeted`),
multi-sender INT-CTXT reduces to PRF security of `deriveSenderKey · gid` (`kdfIntCtxtReduction`)
plus `q₁` copies of single-user `S.aead.intCtxtAdvantage` (`slotIntCtxtReduction`). -/
theorem groupOSCORE_multiSender_intCtxt_adv_le
    [Fintype MK] [Nonempty MK] [Fintype SID] [DecidableEq SID]
    [Fintype K] [Nonempty K] [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (SID × N) => Option CT)
      (Option (NonceCipher.Forgery CT D (SID × N)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    (S.groupOSCOREExtendedCipher gid).intCtxtAdvantage (ProbComp.uniform MK) validMsg
        (validNoncePair validSID validN) A ≤
      PRF.advantage (fun mk sid => S.deriveSenderKey mk gid sid)
        (kdfIntCtxtReduction S.aead validMsg validSID validN A) +
      ∑ j ∈ Finset.range q₁,
        S.aead.intCtxtAdvantage sampleKey' validMsg validN
          (slotIntCtxtReduction S.aead validMsg validSID validN sampleKey' j A) :=
  intCtxtAdvantage_extendNonceCipher_le (fun mk sid => S.deriveSenderKey mk gid sid) S.aead
    validMsg validSID validN hSample hA

end MultiSenderAEAD

/-! ## 3. Group Mode Insider Source Authentication -/

section GroupModeSourceAuth

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  [DecidableEq CT] [DecidableEq D] [DecidableEq N]
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- Oracle simulation handler mapping Group Mode protection queries `(msg, ad, piv)` to external
countersignature signing queries `(ct, ad, nonce)` using the insider-known group `mk`. -/
@[expose] def groupOSCOREProtectHandler (mk : MK) (gid : GID) (sid : SID)
    (query : M × D × ℕ) :
    ProbOracleComp (fun _ : CT × D × N => Sig) (GroupOSCOREGroupPacket CT Sig) := do
  let (msg, ad, piv) := query
  let key := S.deriveSenderKey mk gid sid
  let nonce := S.mkNonce (S.deriveCommonIV mk gid) sid piv
  let ct := S.aead.encrypt key msg ad nonce
  let sig ← ProbOracleComp.query (ct, ad, nonce)
  return ⟨ct, sig⟩

/-- **Group Mode Insider Source-Authentication Experiment:** insider adversary `A` knows `mk`,
`gid`, `sid`, and honest sender public key `pkS`, has adaptive access to `S.groupProtect`, and wins
iff it outputs `(piv*, ad*, pkt*)` accepted by `S.groupDecrypt` whose signed triple
`(ct*, ad*, nonce*)` was never produced by the oracle. -/
@[expose] def groupOSCOREGroupAuthExperiment (mk : MK) (gid : GID) (sid : SID)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => GroupOSCOREGroupPacket CT Sig)
      (ℕ × D × GroupOSCOREGroupPacket CT Sig)) : Experiment := do
  let (pkS, skS) ← S.counterSig.keyGen
  let ((piv, ad, pkt), log) ← (A pkS).runLog
    (fun (msg, ad, piv) => S.groupProtect mk gid sid skS piv msg ad)
  let commonIV := S.deriveCommonIV mk gid
  let signedMsgs := log.map fun ((_, ad, piv), pkt) =>
    (pkt.ciphertext, ad, S.mkNonce commonIV sid piv)
  let msgStar := (pkt.ciphertext, ad, S.mkNonce commonIV sid piv)
  return (S.groupDecrypt mk gid sid pkS piv ad pkt).isSome && decide (msgStar ∉ signedMsgs)

/-- Explicit EUF-CMA countersignature forger `groupOSCOREToCounterSigForger` simulating Group Mode
with the insider-known `mk`. -/
@[expose] def groupOSCOREToCounterSigForger (mk : MK) (gid : GID) (sid : SID)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => GroupOSCOREGroupPacket CT Sig)
      (ℕ × D × GroupOSCOREGroupPacket CT Sig)) :
    PK → ProbOracleComp (fun _ : CT × D × N => Sig) ((CT × D × N) × Sig) := fun pkS => do
  let (piv, ad, pkt) ← ProbOracleComp.simulate (S.groupOSCOREProtectHandler mk gid sid) (A pkS)
  return ((pkt.ciphertext, ad, S.mkNonce (S.deriveCommonIV mk gid) sid piv), pkt.counterSig)

omit [DecidableEq CT] [DecidableEq D] [DecidableEq N] in
private theorem runWith_groupProtect_eq_runWith_simulate {α : Type} [Inhabited Sig]
    (mk : MK) (gid : GID) (sid : SID) (skS : SK)
    (prog : ProbOracleComp (fun _ : M × D × ℕ => GroupOSCOREGroupPacket CT Sig) α)
    (log₁ : List ((M × D × ℕ) × GroupOSCOREGroupPacket CT Sig))
    (log₂ : List ((CT × D × N) × Sig))
    (hLog : log₁.map (fun ((_, ad, piv), pkt) => (pkt.ciphertext, ad,
        S.mkNonce (S.deriveCommonIV mk gid) sid piv)) = log₂.map Prod.fst) :
    (ProbOracleComp.runWith
      (fun (q : M × D × ℕ) log =>
        let (msg, ad, piv) := q
        (S.groupProtect mk gid sid skS piv msg ad).eval.map fun r => (r, log ++ [(q, r)]))
      prog log₁).map (fun (a, l) => (a, l.map fun ((_, ad, piv), pkt) =>
        (pkt.ciphertext, ad, S.mkNonce (S.deriveCommonIV mk gid) sid piv))) =
    (ProbOracleComp.runWith
      (fun (q : CT × D × N) log =>
        ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.counterSig.sign skS) q log))
      (ProbOracleComp.simulate (S.groupOSCOREProtectHandler mk gid sid) prog) log₂).map
        (fun (a, l) => (a, l.map Prod.fst)) := by
  induction prog using ProbOracleComp.induction generalizing log₁ log₂ with
  | pure a =>
    simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, hLog]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ih r log₁ log₂ hLog
  | query_bind q cont ih =>
    rcases q with ⟨msg, ad, piv⟩
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      groupOSCOREProtectHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map_bind, pmf_norm]
    let nonce := S.mkNonce (S.deriveCommonIV mk gid) sid piv
    let ct := S.aead.encrypt (S.deriveSenderKey mk gid sid) msg ad nonce
    have hL : (S.groupProtect mk gid sid skS piv msg ad).eval =
        (S.counterSig.sign skS (ct, ad, nonce)).eval.map fun sig => ⟨ct, sig⟩ := by
      simp only [groupProtect, ct, nonce, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    have hR :
        ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.counterSig.sign skS)
          (ct, ad, nonce) log₂) =
        (S.counterSig.sign skS (ct, ad, nonce)).eval.map
          (fun sig => (sig, log₂ ++ [((ct, ad, nonce), sig)])) := by
      simp only [ProbOracleComp.logOracle, Signer.ofSign_apply, ProbComp.eval_map]
    rw [hL, hR, PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun sig _ => ?_
    refine ih ⟨ct, sig⟩ _ _ ?_
    simp only [List.map_append, List.map_cons, List.map_nil, hLog, ct, nonce]

/-- **Group Mode Insider Source Authentication Reduction:** against any adaptive insider group
member holding the group `Master Key` `mk`, forging a fresh accepted Group Mode packet reduces
directly to EUF-CMA of `S.counterSig`. -/
theorem groupOSCORE_groupMode_sourceAuth_adv_le [Inhabited Sig] (mk : MK) (gid : GID) (sid : SID)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => GroupOSCOREGroupPacket CT Sig)
      (ℕ × D × GroupOSCOREGroupPacket CT Sig)) :
    (S.groupOSCOREGroupAuthExperiment mk gid sid A).succProbability ≤
      (S.counterSig.eufCmaExperiment (S.groupOSCOREToCounterSigForger mk gid sid A)).succProbability
    := by
  simp only [groupOSCOREGroupAuthExperiment, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    groupOSCOREToCounterSigForger, freshMessage, Experiment.succProbability,
    ProbOracleComp.runLog, ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun keys _ => ?_
  have hSim := S.runWith_groupProtect_eq_runWith_simulate mk gid sid keys.2 (A keys.1) [] [] rfl
  have hLHS :
      (ProbOracleComp.runWith
        (fun (q : M × D × ℕ) log =>
          let (msg, ad, piv) := q
          (S.groupProtect mk gid sid keys.2 piv msg ad).eval.map fun r => (r, log ++ [(q, r)]))
        (A keys.1) []).bind
        (fun ((piv, ad, pkt), log) =>
          PMF.pure ((S.groupDecrypt mk gid sid keys.1 piv ad pkt).isSome &&
            decide ((pkt.ciphertext, ad, S.mkNonce (S.deriveCommonIV mk gid) sid piv) ∉
              log.map fun ((_, ad', piv'), pkt') => (pkt'.ciphertext, ad',
                S.mkNonce (S.deriveCommonIV mk gid) sid piv')))) =
      ((ProbOracleComp.runWith
        (fun (q : M × D × ℕ) log =>
          let (msg, ad, piv) := q
          (S.groupProtect mk gid sid keys.2 piv msg ad).eval.map fun r => (r, log ++ [(q, r)]))
        (A keys.1) []).map
        (fun (a, l) => (a, l.map fun (((_, ad', piv'), pkt') :
            (M × D × ℕ) × GroupOSCOREGroupPacket CT Sig) =>
          (pkt'.ciphertext, ad', S.mkNonce (S.deriveCommonIV mk gid) sid piv')))).bind
        (fun y => PMF.pure ((S.groupDecrypt mk gid sid keys.1 y.1.1 y.1.2.1 y.1.2.2).isSome &&
          decide ((y.1.2.2.ciphertext, y.1.2.1,
            S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1) ∉ y.2))) := by
    rw [PMF.bind_map]
    congr 1
  have hRHS :
      (ProbOracleComp.runWith
        (fun (q : CT × D × N) log =>
          ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.counterSig.sign keys.2) q log))
        (ProbOracleComp.simulate (S.groupOSCOREProtectHandler mk gid sid) (A keys.1)) []).bind
        (fun x => PMF.pure (S.counterSig.verify keys.1 (x.1.2.2.ciphertext, x.1.2.1,
            S.mkNonce (S.deriveCommonIV mk gid) sid x.1.1) x.1.2.2.counterSig &&
          decide ((x.1.2.2.ciphertext, x.1.2.1,
            S.mkNonce (S.deriveCommonIV mk gid) sid x.1.1) ∉ x.2.map Prod.fst))) =
      ((ProbOracleComp.runWith
        (fun (q : CT × D × N) log =>
          ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.counterSig.sign keys.2) q log))
        (ProbOracleComp.simulate (S.groupOSCOREProtectHandler mk gid sid) (A keys.1)) []).map
        (fun (a, l) => (a, l.map Prod.fst))).bind
        (fun y => PMF.pure (S.counterSig.verify keys.1 (y.1.2.2.ciphertext, y.1.2.1,
            S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1) y.1.2.2.counterSig &&
          decide ((y.1.2.2.ciphertext, y.1.2.1,
            S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1) ∉ y.2))) := by
    simp only [PMF.bind_map, Function.comp_def]
  rw [hLHS, hRHS, hSim]
  refine Game.succProbability_bind_mono_on_support _ fun y _ => ?_
  simp only [groupDecrypt]
  by_cases hv : S.counterSig.verify keys.1 (y.1.2.2.ciphertext, y.1.2.1,
      S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1) y.1.2.2.counterSig = true
  · simp only [hv, ↓reduceIte, Bool.true_and]
    cases S.aead.decrypt _ y.1.2.2.ciphertext _ _
    · simp only [Option.isSome_none, Bool.false_and, Game.succProbability, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
      exact zero_le
    · simp only [Option.isSome_some, Bool.true_and, le_refl]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_and, le_refl]

end GroupModeSourceAuth

/-! ## 4. Insider-Secure Pairwise Mode Confidentiality & Integrity -/

section PairwiseModeInsider

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [DecidableEq N]
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- **Pairwise Mode Insider IND-CPA Experiment:** insider group member knows the group `Master Key`
`mk`, `gid`, `sid`, `credS`, `credR` (hence knows `Sender Key` and `Common IV`), receives the
honest static DH public keys `(a • g, b • g)`, and interacts with a left-or-right AEAD oracle keyed
by the Pairwise Mode key `S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR ((a * b) •
g) gid sid`. -/
@[expose] noncomputable def groupOSCOREPairwiseInsiderCPAExperiment
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool)
    (bit : Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR ((a * b) • S.g) gid sid
  S.aead.cpaExperiment (pure pwKey) valid validN (A (a • S.g) (b • S.g)) bit

/-- Pairwise Mode IND-CPA static-static DDH distinguisher (`groupOSCOREPairwiseCPAToDDH`). -/
@[expose] noncomputable def groupOSCOREPairwiseCPAToDDH
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool)
    (bit : Bool) (pkS pkR dhShared : G) : Experiment :=
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR dhShared gid sid
  S.aead.cpaExperiment (pure pwKey) valid validN (A pkS pkR) bit

/-- Pairwise Mode IND-CPA KDF distinguisher (`groupOSCOREPairwiseCPAToKDF`). -/
@[expose] noncomputable def groupOSCOREPairwiseCPAToKDF
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool)
    (bit : Bool) (pks : G × G) (pwKey : K) : Experiment :=
  S.aead.cpaExperiment (pure pwKey) valid validN (A pks.1 pks.2) bit

/-- Pairwise Mode IND-CPA single-user AEAD adversary (`groupOSCOREPairwiseCPAToAEAD`). -/
@[expose] def groupOSCOREPairwiseCPAToAEAD (sampleExp : ProbComp (ZMod q))
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  A (a • S.g) (b • S.g)

omit [DecidableEq N] in
/-- Shared 3-hop reduction for Pairwise Mode insider security: static-static DDH, pairwise KDF
replacement, and `CloseTo` exponent-sampler transfer to a single-user AEAD experiment. -/
private theorem pairwise_ddh_kdf_closeTo_hop
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (step : G → G → K → Experiment) (singleUserExp : Experiment)
    (hAEAD : ProbComp.eval singleUserExp =
      (ProbComp.eval sampleExp).bind fun a =>
        (ProbComp.eval sampleExp).bind fun b =>
          (PMF.uniformOfFintype K).bind fun k => ProbComp.eval (step (a • S.g) (b • S.g) k)) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    Game.advantage
      (ProbComp.eval do
        let a ← $ᵗ ZMod q
        let b ← $ᵗ ZMod q
        step (a • S.g) (b • S.g)
          (S.derivePairwiseKey baseKey credS credR ((a * b) • S.g) gid sid))
      (ProbComp.eval singleUserExp) ≤
      ddhAdvantage q S.g
        (fun pkS pkR dh => step pkS pkR (S.derivePairwiseKey baseKey credS credR dh gid sid)) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (step pks.1 pks.2 k)) +
      2 * δ := by
  intro src baseKey
  have hDDHReal :
      ProbComp.eval (do
        let a ← $ᵗ ZMod q
        let b ← $ᵗ ZMod q
        step (a • S.g) (b • S.g)
          (S.derivePairwiseKey baseKey credS credR ((a * b) • S.g) gid sid)) =
      ProbComp.eval (ddhRealExperiment q S.g
        (fun pkS pkR dh => step pkS pkR (S.derivePairwiseKey baseKey credS credR dh gid sid))) := by
    simp only [ddhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hDDHRand :
      ProbComp.eval (ddhRandomExperiment q S.g
        (fun pkS pkR dh => step pkS pkR (S.derivePairwiseKey baseKey credS credR dh gid sid))) =
      KeyDerivation.realOutput src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (fun pks k => ProbComp.eval (step pks.1 pks.2 k)) := by
    simp only [ddhRandomExperiment, KeyDerivation.realOutput, src, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]
  have hKdfIdeal :
      KeyDerivation.idealOutput src (fun (pkS, pkR, _) => (pkS, pkR)) (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (step pks.1 pks.2 k)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype K).bind fun k => ProbComp.eval (step (a • S.g) (b • S.g) k) := by
    simp only [KeyDerivation.idealOutput, src, pmf_norm, PMF.bind_const]
  have hShift :
      Game.advantage
        (KeyDerivation.idealOutput src (fun (pkS, pkR, _) => (pkS, pkR)) (PMF.uniformOfFintype K)
          (fun pks k => ProbComp.eval (step pks.1 pks.2 k)))
        (ProbComp.eval singleUserExp) ≤ 2 * δ := by
    rw [hKdfIdeal, hAEAD]
    have hc : CloseTo
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).map fun b => (a, b))
        ((ProbComp.eval sampleExp).bind fun a =>
          (ProbComp.eval sampleExp).map fun b => (a, b))
        ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
      simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.map _
    simpa only [pmf_norm] using
      Game.advantage_bind_le_of_closeTo hc
        (fun ab => (PMF.uniformOfFintype K).bind fun k =>
          ProbComp.eval (step (ab.1 • S.g) (ab.2 • S.g) k))
  rw [hDDHReal]
  game_trans [
    ProbComp.eval (ddhRandomExperiment q S.g
      (fun pkS pkR dh => step pkS pkR (S.derivePairwiseKey baseKey credS credR dh gid sid))),
    KeyDerivation.idealOutput src (fun t => (t.1, t.2.1)) (PMF.uniformOfFintype K)
      (fun pks k => ProbComp.eval (step pks.1 pks.2 k))]
    using [le_rfl, by rw [hDDHRand], hShift]
  exact le_rfl

private theorem pairwiseCPA_to_singleUser_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool)
    (bit : Bool) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    Game.advantage
      (ProbComp.eval (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR
        valid validN A bit))
      (ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp A) bit)) ≤
      ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A bit) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF valid validN A bit pks k)) +
      2 * δ :=
  S.pairwise_ddh_kdf_closeTo_hop sampleExp hExp mk gid sid credS credR
    (fun pkS pkR pwKey => S.aead.cpaExperiment (pure pwKey) valid validN (A pkS pkR) bit)
    (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp A) bit) (by
      simp only [NonceCipher.eval_cpaExperiment, groupOSCOREPairwiseCPAToAEAD,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      peel_binds a b k
      rfl)

/-- **Insider-Secure Pairwise Mode IND-CPA Reduction:** even when an insider group member knows
`mk`, `Common IV`, and the sender's Group Mode `Sender Key`, Pairwise Mode confidentiality between
honest static DH peers reduces to static-static `ddhAdvantage`, `KeyDerivation.advantage` on
`derivePairwiseKey`, and single-user `S.aead.cpaAdvantage` (plus `4 * δ`). -/
theorem groupOSCORE_pairwiseMode_insider_cpa_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    Experiment.advantage
      (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR valid validN A false)
      (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR valid validN A true) ≤
      (ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A false) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF valid validN A false pks k)) +
      2 * δ) +
      S.aead.cpaAdvantage (ProbComp.uniform K) valid validN
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp A) +
      (ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A true) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF valid validN A true pks k)) +
      2 * δ) := by
  intro src baseKey
  game_trans [
    ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp A) false),
    ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp A) true)]
    using [
      S.pairwiseCPA_to_singleUser_adv_le sampleExp hExp mk gid sid credS credR valid validN A false,
      le_rfl,
      S.pairwiseCPA_to_singleUser_adv_le sampleExp hExp mk gid sid credS credR valid validN A true]
  exact le_rfl

/-- **Pairwise Mode Insider INT-CTXT Experiment:** insider knows `(mk, gid, sid, credS, credR)` and
receives `(a • g, b • g)`, trying to forge a fresh Pairwise Mode ciphertext. -/
@[expose] noncomputable def groupOSCOREPairwiseInsiderIntCtxtExperiment
    [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N))) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR ((a * b) • S.g) gid sid
  S.aead.intCtxtExperiment (pure pwKey) validMsg validN (A (a • S.g) (b • S.g))

/-- Pairwise Mode INT-CTXT DDH distinguisher (`groupOSCOREPairwiseIntCtxtToDDH`). -/
@[expose] noncomputable def groupOSCOREPairwiseIntCtxtToDDH [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N)))
    (pkS pkR dhShared : G) : Experiment :=
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR dhShared gid sid
  S.aead.intCtxtExperiment (pure pwKey) validMsg validN (A pkS pkR)

/-- Pairwise Mode INT-CTXT KDF distinguisher (`groupOSCOREPairwiseIntCtxtToKDF`). -/
@[expose] noncomputable def groupOSCOREPairwiseIntCtxtToKDF [DecidableEq CT] [DecidableEq D]
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N)))
    (pks : G × G) (pwKey : K) : Experiment :=
  S.aead.intCtxtExperiment (pure pwKey) validMsg validN (A pks.1 pks.2)

/-- Pairwise Mode INT-CTXT single-user AEAD adversary (`groupOSCOREPairwiseIntCtxtToAEAD`). -/
@[expose] def groupOSCOREPairwiseIntCtxtToAEAD (sampleExp : ProbComp (ZMod q))
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N)) := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  A (a • S.g) (b • S.g)

/-- **Insider-Secure Pairwise Mode INT-CTXT Reduction:** even against an insider holding `mk` and
all Group Mode keys, forging a Pairwise Mode ciphertext reduces to static-static `ddhAdvantage`,
`KeyDerivation.advantage`, and single-user `S.aead.intCtxtAdvantage` (plus `2 * δ`). -/
theorem groupOSCORE_pairwiseMode_insider_intCtxt_adv_le [DecidableEq CT] [DecidableEq D]
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N))) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    (S.groupOSCOREPairwiseInsiderIntCtxtExperiment mk gid sid credS credR validMsg validN
      A).succProbability ≤
      ddhAdvantage q S.g
        (S.groupOSCOREPairwiseIntCtxtToDDH mk gid sid credS credR validMsg validN A) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseIntCtxtToKDF validMsg validN A pks k)) +
      2 * δ +
      S.aead.intCtxtAdvantage (ProbComp.uniform K) validMsg validN
        (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp A) := by
  intro src baseKey
  have hAdv := S.pairwise_ddh_kdf_closeTo_hop sampleExp hExp mk gid sid credS credR
    (fun pkS pkR pwKey => S.aead.intCtxtExperiment (pure pwKey) validMsg validN (A pkS pkR))
    (S.aead.intCtxtExperiment (ProbComp.uniform K) validMsg validN
      (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp A)) (by
      simp only [NonceCipher.eval_intCtxtExperiment, groupOSCOREPairwiseIntCtxtToAEAD,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      peel_binds a b k
      rfl)
  rw [NonceCipher.intCtxtAdvantage, Experiment.succProbability]
  exact (Game.succProbability_le_add_of_advantage_le hAdv).trans (add_comm _ _).le

end PairwiseModeInsider

end GroupOSCOREScheme

/-! ## 5. End-to-End EDHOC / AuthKEM-EDHOC → Group OSCORE Exporter Composition -/

section ExporterComposition

/-- **Composed EDHOC SIGMA-I → Group OSCORE Multi-Sender IND-CPA Experiment:** runs an active
EDHOC SIGMA-I handshake with MITM `Madv`, exports `sessI.oscoreMasterSecret` into
`SO.groupOSCOREExtendedCipher gid`, and runs the stateful multi-sender Group OSCORE CPA adversary
`A st₃ skI skR` (outputting `false` when Initiator rejects). -/
@[expose] noncomputable def edhocSigmaGroupOSCORECPAExperiment
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [DecidableEq SID] [DecidableEq N]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK → ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool)
    (bit : Bool) : Experiment := do
  let (pkI, skI) ← SE.sigScheme.keyGen
  let (pkR, skR) ← SE.sigScheme.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let msg1I := SE.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← Madv.phase1 pkI pkR msg1I
  let (msg2R, _) ← SE.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← Madv.phase2 st₁ msg2R
  let optInit ← SE.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← Madv.phase3 st₂ (optInit.map Prod.fst)
  match optInit with
  | none => return false
  | some (_, sessI) =>
    (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure sessI.oscoreMasterSecret)
      valid (validNoncePair validSID validN) (A st₃ skI skR) bit

/-- Explicit EDHOC SIGMA-I forward-secrecy distinguisher adapter embedding the stateful Group
OSCORE multi-sender IND-CPA game on the exported `oscoreMasterSecret`. -/
@[expose] noncomputable def edhocSigmaOSCOREToFSCPA
    {G K CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q' : ℕ} [DecidableEq SID] [DecidableEq N]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK → ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool)
    (bit : Bool) : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃ where
  toEDHOCSigmaMitm := Madv
  guess st₃ skI skR optKeys :=
    match optKeys with
    | none => pure false
    | some (ms, _) =>
      (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure ms)
        valid (validNoncePair validSID validN) (A st₃ skI skR) bit

/-- Explicit stateful multi-sender Group OSCORE CPA adversary wrapping the EDHOC SIGMA-I handshake
prefix sampler (`edhocSigmaHandshakeSample`) before invoking `A st₃ skI skR`. -/
@[expose] def edhocSigmaOSCOREToMultiSenderCPA
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ M D' CT N SID : Type}
    {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool := do
  match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExp p Madv) with
  | none => return false
  | some (st₃, skI, skR) => A st₃ skI skR

/-- **End-to-End EDHOC SIGMA-I → Group OSCORE Multi-Sender IND-CPA Composition:**
replaces the EDHOC-exported `oscoreMasterSecret` with an independent uniform Group OSCORE master
key via `edhocSigma_exporterInd_adv_le` on `edhocSigmaOSCOREToFSCPA`, then bounds the stateful
multi-sender Group OSCORE CPA game (`edhocSigmaOSCOREToMultiSenderCPA`) via
`groupOSCORE_multiSender_cpa_adv_le` (plus `4 * δ` for exponent-sampler transfer). -/
theorem edhocSigmaToGroupOSCORE_cpa_adv_le
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype K] [Nonempty K] [Fintype SID]
    [DecidableEq SID] [DecidableEq N]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : St₃ → SK → SK → ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool}
    (hA : ∀ st₃ skI skR, PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ (A st₃ skI skR)) :
    let B := edhocSigmaOSCOREToMultiSenderCPA SE sampleExp p Madv A
    Experiment.advantage
      (edhocSigmaGroupOSCORECPAExperiment SE SO p gid valid validSID validN Madv A false)
      (edhocSigmaGroupOSCORECPAExperiment SE SO p gid valid validSID validN Madv A true) ≤
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A false) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A false) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN false B) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j B)) +
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A true) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A true) true) +
      4 * δ := by
  intro B
  have hBudget : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ B :=
    PrefixBudgeted.sample_bind _ fun
      | none => PrefixBudgeted.pureSeen (fun _ h => by cases h)
      | some (st₃, skI, skR) => hA st₃ skI skR
  have hEqReal (b : Bool) :
      ProbComp.eval (edhocSigmaGroupOSCORECPAExperiment SE SO p gid valid validSID validN
        Madv A b) =
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A b) false) := by
    simp only [edhocSigmaGroupOSCORECPAExperiment, EDHOCSigmaScheme.edhocSigmaExporterIndExperiment,
      edhocSigmaOSCOREToFSCPA, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit <;> rfl
  let postCPA (b : Bool) (opt : Option (St₃ × SK × SK)) : Game :=
    match opt with
    | none => PMF.pure false
    | some (st₃, skI, skR) =>
      ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
        valid (validNoncePair validSID validN) (A st₃ skI skR) b)
  have hIdealEq (b : Bool) :
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A b) true) =
      (ProbComp.eval (edhocSigmaHandshakeSample SE ($ᵗ ZMod q) p Madv)).bind (postCPA b) := by
    simp only [EDHOCSigmaScheme.edhocSigmaExporterIndExperiment, edhocSigmaOSCOREToFSCPA,
      edhocSigmaHandshakeSample, EDHOCSigmaScheme.edhocSigmaHandshakeView, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, postCPA, ProbComp.eval_pure]
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, postCPA, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.bind_const, NonceCipher.eval_cpaExperiment, ProbComp.eval_pure, PMF.pure_bind]
  have hMultiEq (b : Bool) :
      ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
        valid (validNoncePair validSID validN) B b) =
      (ProbComp.eval (edhocSigmaHandshakeSample SE sampleExp p Madv)).bind (postCPA b) := by
    simp only [NonceCipher.eval_cpaExperiment, B, edhocSigmaOSCOREToMultiSenderCPA,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
      PMF.map_bind, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun opt _ => ?_
    cases opt with
    | none =>
      simp only [postCPA, ProbOracleComp.runWith_pure, PMF.pure_map, Bool.and_false, PMF.bind_const]
    | some v => simp only [postCPA, NonceCipher.eval_cpaExperiment, ProbComp.eval_uniform]
  have hClose (b : Bool) :
      Game.advantage
        (ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A b) true))
        (ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
          valid (validNoncePair validSID validN) B b)) ≤ 2 * δ := by
    rw [hIdealEq b, hMultiEq b]
    exact Game.advantage_bind_le_of_closeTo
      (closeTo_edhocSigmaHandshakeSample SE sampleExp hExp p Madv) (postCPA b)
  have hMulti :
      Game.advantage
        (ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
          valid (validNoncePair validSID validN) B false))
        (ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
          valid (validNoncePair validSID validN) B true)) ≤
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN false B) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j B) :=
    SO.groupOSCORE_multiSender_cpa_adv_le gid valid validSID validN hSample hBudget
  rw [Experiment.advantage, hEqReal false, hEqReal true]
  game_trans [
    ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
      (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A false) true),
    ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
      valid (validNoncePair validSID validN) B false),
    ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
      valid (validNoncePair validSID validN) B true),
    ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
      (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv A true) true)]
    using [
      le_rfl,
      hClose false,
      hMulti,
      (Game.advantage_comm _ _).le.trans (hClose true),
      (Game.advantage_comm _ _).le]

/-- **Composed EDHOC SIGMA-I → Group OSCORE Multi-Sender INT-CTXT Experiment:** runs active EDHOC
SIGMA-I with MITM `Madv`, installs `sessI.oscoreMasterSecret` in `SO.groupOSCOREExtendedCipher gid`,
and runs the stateful multi-sender Group OSCORE INT-CTXT forger `A st₃ skI skR`. -/
@[expose] noncomputable def edhocSigmaGroupOSCOREIntCtxtExperiment
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : NonceCipher.EncQuery M D' (SID × N) => Option CT)
        (Option (NonceCipher.Forgery CT D' (SID × N)))) : Experiment := do
  let (pkI, skI) ← SE.sigScheme.keyGen
  let (pkR, skR) ← SE.sigScheme.keyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let msg1I := SE.init1 p.method p.suite x p.cI p.ead1
  let (msg1R, st₁) ← Madv.phase1 pkI pkR msg1I
  let (msg2R, _) ← SE.resp1 skR y p.cR p.idCredR p.ead2 msg1R
  let (msg2I, st₂) ← Madv.phase2 st₁ msg2R
  let optInit ← SE.init2 pkR skI x p.idCredI p.ead3 msg1I msg2I
  let (_, st₃) ← Madv.phase3 st₂ (optInit.map Prod.fst)
  match optInit with
  | none => return false
  | some (_, sessI) =>
    (SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (pure sessI.oscoreMasterSecret)
      validMsg (validNoncePair validSID validN) (A st₃ skI skR)

/-- Explicit EDHOC SIGMA-I FS distinguisher adapter for Group OSCORE INT-CTXT composition. -/
@[expose] noncomputable def edhocSigmaOSCOREToFSIntCtxt
    {G K CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q' : ℕ} [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : NonceCipher.EncQuery M D' (SID × N) => Option CT)
        (Option (NonceCipher.Forgery CT D' (SID × N)))) :
    EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃ where
  toEDHOCSigmaMitm := Madv
  guess st₃ skI skR optKeys :=
    match optKeys with
    | none => pure false
    | some (ms, _) =>
      (SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (pure ms)
        validMsg (validNoncePair validSID validN) (A st₃ skI skR)

/-- Explicit stateful multi-sender Group OSCORE INT-CTXT forger wrapping the EDHOC SIGMA-I handshake
prefix sampler (`edhocSigmaHandshakeSample`) before invoking `A st₃ skI skR`. -/
@[expose] def edhocSigmaOSCOREToMultiSenderIntCtxt
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ M D' CT N SID : Type}
    {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : NonceCipher.EncQuery M D' (SID × N) => Option CT)
        (Option (NonceCipher.Forgery CT D' (SID × N)))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D' (SID × N) => Option CT)
      (Option (NonceCipher.Forgery CT D' (SID × N))) := do
  match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExp p Madv) with
  | none => return none
  | some (st₃, skI, skR) => A st₃ skI skR

/-- **End-to-End EDHOC SIGMA-I → Group OSCORE Multi-Sender INT-CTXT Composition:**
bounds forging a Group OSCORE ciphertext under an EDHOC-exported master secret by EDHOC exporter
indistinguishability (`edhocSigmaOSCOREToFSIntCtxt`) plus stateful multi-sender Group OSCORE
INT-CTXT (`edhocSigmaOSCOREToMultiSenderIntCtxt`) plus `2 * δ` for exponent-sampler transfer. -/
theorem edhocSigmaToGroupOSCORE_intCtxt_adv_le
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype K] [Nonempty K] [Fintype SID]
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : St₃ → SK → SK →
      ProbOracleComp (fun _ : NonceCipher.EncQuery M D' (SID × N) => Option CT)
        (Option (NonceCipher.Forgery CT D' (SID × N)))}
    (hA : ∀ st₃ skI skR, PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ (A st₃ skI skR)) :
    let B := edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExp p Madv A
    (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid validMsg validSID validN Madv
      A).succProbability ≤
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfIntCtxtReduction SO.aead validMsg validSID validN B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.intCtxtAdvantage sampleKey' validMsg validN
          (slotIntCtxtReduction SO.aead validMsg validSID validN sampleKey' j B)) +
      2 * δ := by
  intro B
  have hBudget : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ B :=
    PrefixBudgeted.sample_bind _ fun
      | none => PrefixBudgeted.pureSeen (fun _ h => by cases h)
      | some (st₃, skI, skR) => hA st₃ skI skR
  have hEqReal :
      ProbComp.eval (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid validMsg validSID validN
        Madv A) =
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) false) := by
    simp only [edhocSigmaGroupOSCOREIntCtxtExperiment,
      EDHOCSigmaScheme.edhocSigmaExporterIndExperiment, edhocSigmaOSCOREToFSIntCtxt,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit <;> rfl
  let postIC (opt : Option (St₃ × SK × SK)) : Game :=
    match opt with
    | none => PMF.pure false
    | some (st₃, skI, skR) =>
      ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (ProbComp.uniform K)
        validMsg (validNoncePair validSID validN) (A st₃ skI skR))
  have hIdealEq :
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) true) =
      (ProbComp.eval (edhocSigmaHandshakeSample SE ($ᵗ ZMod q) p Madv)).bind postIC := by
    simp only [EDHOCSigmaScheme.edhocSigmaExporterIndExperiment, edhocSigmaOSCOREToFSIntCtxt,
      edhocSigmaHandshakeSample, EDHOCSigmaScheme.edhocSigmaHandshakeView, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, postIC, ProbComp.eval_pure]
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, postIC, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.bind_const, NonceCipher.eval_intCtxtExperiment, ProbComp.eval_pure, PMF.pure_bind]
  have hMultiEq :
      ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (ProbComp.uniform K)
        validMsg (validNoncePair validSID validN) B) =
      (ProbComp.eval (edhocSigmaHandshakeSample SE sampleExp p Madv)).bind postIC := by
    simp only [NonceCipher.eval_intCtxtExperiment, B, edhocSigmaOSCOREToMultiSenderIntCtxt,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
      PMF.map_bind, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun opt _ => ?_
    cases opt with
    | none =>
      simp only [postIC, ProbOracleComp.runWith_pure, PMF.pure_map, NonceCipher.intCtxtWins_none,
        PMF.bind_const]
    | some v => simp only [postIC, NonceCipher.eval_intCtxtExperiment, ProbComp.eval_uniform]
  have hClose :
      Game.advantage
        (ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) true))
        (ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (ProbComp.uniform K)
          validMsg (validNoncePair validSID validN) B)) ≤ 2 * δ := by
    rw [hIdealEq, hMultiEq]
    exact Game.advantage_bind_le_of_closeTo
      (closeTo_edhocSigmaHandshakeSample SE sampleExp hExp p Madv) postIC
  have hRealToMulti :
      Game.advantage
        (ProbComp.eval (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid validMsg validSID validN
          Madv A))
        (ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (ProbComp.uniform K)
          validMsg (validNoncePair validSID validN) B)) ≤
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) true) + 2 * δ := by
    rw [hEqReal]
    game_trans [
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv A) true)]
      using [le_rfl, hClose]
  have hSucc := Game.succProbability_le_add_of_advantage_le hRealToMulti
  have hBound := SO.groupOSCORE_multiSender_intCtxt_adv_le gid validMsg validSID validN hSample
    hBudget
  rw [NonceCipher.intCtxtAdvantage] at hBound
  rw [Experiment.succProbability]
  exact hSucc.trans ((add_le_add hBound le_rfl).trans (le_of_eq (by ring)))

/-- **Composed `AuthKEM-EDHOC` → Group OSCORE Multi-Sender IND-CPA Experiment:** runs an honest
`AuthKEM-EDHOC` session, exports `oscoreMasterSecret`, and runs the stateful multi-sender Group
OSCORE IND-CPA adversary `A view` receiving `(pkI, skI, pkR, skR, msg1, msg2, msg3)`. -/
@[expose] noncomputable def authKEMGroupOSCORECPAExperiment
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq SID] [DecidableEq N]
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool)
    (bit : Bool) : Experiment :=
  SA.authKEMExporterIndExperiment p
    (fun view (ms, _) => (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure ms)
      valid (validNoncePair validSID validN) (A view) bit)
    false

/-- Explicit `AuthKEM-EDHOC` FS distinguisher adapter for stateful Group OSCORE IND-CPA
composition. -/
@[expose] noncomputable def authKEMOSCOREToFSCPA
    {PKE CTE PKR SKR CTR PKI SKI CTI K CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [DecidableEq SID] [DecidableEq N]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool)
    (bit : Bool) :
    AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → Experiment :=
  fun view (ms, _) =>
    (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure ms)
      valid (validNoncePair validSID validN) (A view) bit

/-- Explicit stateful multi-sender Group OSCORE CPA adversary wrapping `SA.authKEMFSViewSample p`
before invoking `A view`. -/
@[expose] def authKEMOSCOREToMultiSenderCPA
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 M D' CT N SID : Type}
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool := do
  let view ← ProbOracleComp.sample (SA.authKEMFSViewSample p)
  A view

/-- **End-to-End `AuthKEM-EDHOC` → Group OSCORE Multi-Sender IND-CPA Composition:**
replaces the post-quantum `AuthKEM-EDHOC`-exported `oscoreMasterSecret` with an independent uniform
Group OSCORE master key, then applies `groupOSCORE_multiSender_cpa_adv_le` to the stateful
multi-sender adversary `authKEMOSCOREToMultiSenderCPA`. -/
theorem authKEMToGroupOSCORE_cpa_adv_le
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [Fintype K] [Nonempty K] [Fintype SID]
    [DecidableEq SID] [DecidableEq N]
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × N) => Option CT) Bool}
    (hA : ∀ view, PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ (A view)) :
    let B := authKEMOSCOREToMultiSenderCPA SA p A
    Experiment.advantage
      (authKEMGroupOSCORECPAExperiment SA SO p gid valid validSID validN A false)
      (authKEMGroupOSCORECPAExperiment SA SO p gid valid validSID validN A true) ≤
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A false) false)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A false) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN false B) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j B)) +
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A true) false)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A true) true) := by
  intro B
  have hBudget : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ B :=
    PrefixBudgeted.sample_bind _ hA
  have hIdealEq (b : Bool) :
      ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToFSCPA SO gid valid validSID validN A b) true) =
      ProbComp.eval ((SO.groupOSCOREExtendedCipher gid).cpaExperiment (ProbComp.uniform K)
        valid (validNoncePair validSID validN) B b) := by
    simp only [AuthKEMEDHOCScheme.authKEMExporterIndExperiment, authKEMOSCOREToFSCPA, B,
      authKEMOSCOREToMultiSenderCPA, AuthKEMEDHOCScheme.authKEMFSViewSample, ↓reduceIte,
      NonceCipher.eval_cpaExperiment, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, pmf_norm,
      PMF.bind_const]
    peel_binds keysI keysR keysE encE encI encR uMS
    rfl
  have hMid :
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A false) true)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToFSCPA SO gid valid validSID validN A true) true) ≤
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN false B) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk gid sid)
        (kdfCPAReduction SO.aead valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j B) := by
    rw [Experiment.advantage, hIdealEq false, hIdealEq true]
    exact SO.groupOSCORE_multiSender_cpa_adv_le gid valid validSID validN hSample hBudget
  change Game.advantage
      (ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToFSCPA SO gid valid validSID validN A false) false))
      (ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToFSCPA SO gid valid validSID validN A true) false)) ≤ _
  game_trans [
    ProbComp.eval (SA.authKEMExporterIndExperiment p
      (authKEMOSCOREToFSCPA SO gid valid validSID validN A false) true),
    ProbComp.eval (SA.authKEMExporterIndExperiment p
      (authKEMOSCOREToFSCPA SO gid valid validSID validN A true) true)]
    using [le_rfl, hMid, (Game.advantage_comm _ _).le]

end ExporterComposition

end Cslib.Crypto.Protocols.IoT
