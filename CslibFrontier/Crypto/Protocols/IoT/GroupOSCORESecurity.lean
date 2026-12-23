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
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop

/-!
# RFC 10021 Group OSCORE Security Games, Reductions, and EDHOC Exporter Composition

This module proves concrete fixed-parameter security reductions in `ℝ≥0` directly over the RFC
10021 Group OSCORE packet operations (`groupProtect`, `groupDecrypt`, `pairwiseEncrypt`,
`pairwiseDecrypt`, `deriveCommonIV`, `deriveSenderKey`, `derivePairwiseKey`, and `mkNonce`) of
`GroupOSCOREScheme`, and composes them modularly with `prkOut`-free RFC 9528 EDHOC SIGMA-I and
`AuthKEM-EDHOC` exporter indistinguishability:

1. **Cross-Mode Key Independence (`groupOSCORE_modeInfo_ne`,
   `GroupOSCOREScheme.groupOSCORECrossModeExperiment`,
   `GroupOSCOREScheme.groupOSCORE_crossMode_keyIndep_adv_le`):**
   * Positive counterpart to `brokenGroupOSCORE_crossMode_cpa_advantage_eq_one` directly on
     `GroupOSCOREScheme`'s modeled `(deriveSenderKey, derivePairwiseKey)` schedule (with `credS`,
     `credR` fixed independently of `(a • g, b • g)`; see `GroupOSCORESpec.lean` for the
     CBOR-framed-IKM deviation from RFC 10021's distinct `info` CBOR array): given honest static DH
     public keys `(a • g, b • g)`, the joint pair `(S.deriveSenderKey mk gid sid,
     S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR ((a * b) • g) gid sid)` is
     indistinguishable from two independent uniform keys up to 1-query PRF on
     `deriveSenderKey · gid`, static-static `ddhAdvantage`, and `KeyDerivation.advantage` on
     `derivePairwiseKey` (exposing `(pkS, pkR, senderKey)` while hiding the DH shared secret).
2. **Packet-Level Multi-Sender Group Mode Confidentiality & Integrity
   (`groupOSCOREMultiSenderCPAExperiment`, `groupOSCORE_multiSender_cpa_adv_le`,
   `groupOSCOREMultiSenderIntCtxtExperiment`, `groupOSCORE_multiSender_intCtxt_adv_le`):**
   * Defined directly over `S.groupProtect`, `S.groupDecrypt`, `S.deriveCommonIV`, and `S.mkNonce`
     taking partial IVs `piv : ℕ`.
   * Under a joint PRF `F : MK → Option SID → K` covering both `deriveCommonIV` (`none`) and
     `deriveSenderKey` (`some sid`) (justified at the byte level by
     `groupOSCORE_keyOrIVInfo_injective`) and nonce injectivity of `S.mkNonce`, lifts distinct
     `(sid, piv)` queries to distinct AEAD nonces and applies `cpaAdvantage_extendNonceCipher_le` /
     `intCtxtAdvantage_extendNonceCipher_le` for any adaptive `q₁`-sender `PrefixBudgeted`
     adversary.
3. **Group Mode Insider Source Authentication (`groupOSCOREGroupAuthExperiment`,
   `groupOSCORE_groupMode_sourceAuth_adv_le`):**
   * Single-`(gid, sid)` source authentication against an insider group member holding the group
     `Master Key` `mk` (and therefore able to compute `Common IV` and every `Sender Key`).
   * Freshness is checked on `(piv, ad, pkt.ciphertext)`; under `mkNonce` injectivity for
     `(deriveCommonIV mk gid, sid)`, forging an accepted fresh Group Mode packet reduces directly to
     `S.counterSig.eufCmaExperiment`.
4. **Packet-Level Insider-Secure Pairwise Mode Confidentiality & Integrity
   (`groupOSCOREPairwiseInsiderCPAExperiment`, `groupOSCORE_pairwiseMode_insider_cpa_adv_le`,
   `groupOSCOREPairwiseInsiderIntCtxtExperiment`,
   `groupOSCORE_pairwiseMode_insider_intCtxt_adv_le`):**
   * Defined directly over `S.pairwiseEncrypt` and `S.pairwiseDecrypt` taking `piv : ℕ`.
   * Even when `mk`, `Common IV`, and the sender's Group Mode `Sender Key` are known to an insider
     group member, Pairwise Mode between honest static DH peers reduces (under `mkNonce`
     injectivity) to static-static `ddhAdvantage`, `KeyDerivation.advantage` on `derivePairwiseKey`,
     and single-user `S.aead.cpaAdvantage` / `S.aead.intCtxtAdvantage`.
5. **Modular EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition
   (`edhocSigmaToGroupOSCORE_cpa_adv_le`, `edhocSigmaToGroupOSCORE_intCtxt_adv_le`,
   `authKEMToGroupOSCORE_cpa_adv_le`):**
   * Modular composition step replacing the exported `oscoreMasterSecret` with an independent
     uniform Group OSCORE master key via the `prkOut`-free exporter experiments
     `edhocSigmaExporterIndExperiment` / `authKEMExporterIndExperiment` (which chain directly into
     `edhocSigma_exporterInd_adv_le` / `authKEM_exporterInd_adv_le` without `info = id`), then
     applying packet-level multi-sender Group OSCORE IND-CPA / INT-CTXT security.

## Scope

Fixed-parameter concrete reductions in `ℝ≥0` (asymptotic uniformization over growing key/group
parameters remains open under `#18413` and `#5293`); fixed-parameter and `Caller`-indexed
realizability helpers for every explicit reduction live in
`CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORECrossModeExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORECrossModeToPRF`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORECrossModeToDDH`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORECrossModeToKDF`: cross-mode
  key-independence experiment and reductions directly on `GroupOSCOREScheme`.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderCPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderCPAToPRF`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderCPAAdapt`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtToPRF`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtAdapt`:
  packet-level multi-sender Group Mode CPA and INT-CTXT experiments and reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREGroupAuthExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREToCounterSigForger`: single-`(gid, sid)`
  insider Group Mode source-authentication experiment and EUF-CMA reduction.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREPairwiseInsiderCPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCOREPairwiseInsiderIntCtxtExperiment`,
  and reductions `groupOSCOREPairwiseCPAAdapt`, `groupOSCOREPairwiseCPAToDDH`,
  `groupOSCOREPairwiseCPAToKDF`, `groupOSCOREPairwiseCPAToAEAD`,
  `groupOSCOREPairwiseIntCtxtAdapt`, `groupOSCOREPairwiseIntCtxtToDDH`,
  `groupOSCOREPairwiseIntCtxtToKDF`, `groupOSCOREPairwiseIntCtxtToAEAD`.
* `Cslib.Crypto.Protocols.IoT.edhocSigmaGroupOSCORECPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaGroupOSCOREIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.IoT.authKEMGroupOSCORECPAExperiment`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToExporterCPA`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToMultiSenderCPA`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToExporterIntCtxt`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaOSCOREToMultiSenderIntCtxt`,
  `Cslib.Crypto.Protocols.IoT.authKEMOSCOREToExporterCPA`,
  `Cslib.Crypto.Protocols.IoT.authKEMOSCOREToMultiSenderCPA`: modular `prkOut`-free
  exporter-composition experiments and reduction adapters.

## Main results

* `Cslib.Crypto.Protocols.IoT.groupOSCORE_modeInfo_ne`: byte-level HKDF info separation between
  Group Mode and Pairwise Mode key labels.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_crossMode_keyIndep_adv_le`: cross-mode
  key-independence reduction on `GroupOSCOREScheme`'s modeled `(deriveSenderKey, derivePairwiseKey)`
  schedule.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_multiSender_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_multiSender_intCtxt_adv_le`:
  packet-level multi-sender Group Mode IND-CPA and INT-CTXT reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_groupMode_sourceAuth_adv_le`:
  single-`(gid, sid)` Group Mode insider source-authentication reduction to countersignature
  EUF-CMA under `mkNonce` injectivity.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_pairwiseMode_insider_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_pairwiseMode_insider_intCtxt_adv_le`:
  packet-level insider-secure Pairwise Mode IND-CPA and INT-CTXT reductions.
* `Cslib.Crypto.Protocols.IoT.edhocSigmaToGroupOSCORE_cpa_adv_le`,
  `Cslib.Crypto.Protocols.IoT.edhocSigmaToGroupOSCORE_intCtxt_adv_le`,
  `Cslib.Crypto.Protocols.IoT.authKEMToGroupOSCORE_cpa_adv_le`: modular EDHOC / `AuthKEM-EDHOC`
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

private theorem bind_uniformOfFintype_option {SID K α : Type}
    [Fintype SID] [DecidableEq SID] [Fintype K] [Nonempty K] (h : K → (SID → K) → PMF α) :
    (PMF.uniformOfFintype (Option SID → K)).bind (fun f => h (f none) (fun s => f (some s))) =
      (PMF.uniformOfFintype K).bind fun u =>
        (PMF.uniformOfFintype (SID → K)).bind fun g => h u g := by
  have hbij : Function.Bijective (fun f : Option SID → K => (f none, fun s => f (some s))) :=
    (Equiv.piOptionEquivProd (β := fun _ : Option SID => K)).bijective
  rw [PMF.uniformOfFintype_bind_bijective hbij (k := fun p => h p.1 p.2) fun _ => rfl,
    ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

private theorem runWith_const_eq_interpret {Query α : Type} {spec : Query → Type}
    (f : (q : Query) → spec q) (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (f q, ())) prog ()).map Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
        prog := by
  have h := ProbOracleComp.runWith_readOnly (oracle := fun q (_ : Unit) => PMF.pure (f q)) prog ()
  simp only [PMF.pure_map, OracleComp.evalWith_eq_interpret] at h
  rw [h, PMF.map_comp]
  simp only [Function.comp_def, show (fun x : α => x) = id from rfl, PMF.map_id]

private theorem prf_advantage_eval_eq_zero {SID K : Type}
    [Fintype SID] [DecidableEq SID] [Fintype K] [Nonempty K]
    (D : PRF.Adversary SID K) :
    PRF.advantage (fun (g : SID → K) sid => g sid) D = 0 := by
  have heq :
      ProbComp.eval (PRF.realExperiment (fun (g : SID → K) sid => g sid) D) =
      ProbComp.eval (PRF.idealExperiment D) := by
    simp only [PRF.eval_realExperiment, PRF.eval_idealExperiment]
  rw [PRF.advantage, heq, Game.advantage_self]

private theorem closeTo_pair_uniform {α : Type} [Fintype α] [Nonempty α]
    (sample : ProbComp α) {δ : ℝ≥0}
    (h : CloseTo (PMF.uniformOfFintype α) (ProbComp.eval sample) δ) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype α).map fun b => (a, b))
      ((ProbComp.eval sample).bind fun a => (ProbComp.eval sample).map fun b => (a, b))
      ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simpa only [two_mul, ENNReal.coe_add] using h.bind fun _ _ => h.map _

private theorem succProb_pure_mono {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) :
    Game.succProbability (PMF.pure b₁) ≤ Game.succProbability (PMF.pure b₂) := by
  cases b₁ with
  | false => rw [Game.succProbability_pure_false]; exact zero_le
  | true => rw [h rfl]

private theorem mem_filterMap_iff_of_inj {α β : Type} {f : α → Option β}
    (hInj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂)
    (l : List α) {a : α} {b : β} (hb : f a = some b) :
    b ∈ l.filterMap f ↔ a ∈ l :=
  ⟨fun h => by
    rcases List.mem_filterMap.mp h with ⟨a', ha', hfa'⟩
    exact hInj a' a b hfa' hb ▸ ha',
   fun h => List.mem_filterMap.mpr ⟨a, h, hb⟩⟩

private theorem eval_optionPRF_ideal_eq_bind {SID K : Type}
    [Fintype SID] [DecidableEq SID] [Fintype K] [Nonempty K]
    (prog : K → ProbOracleComp (fun _ : Option SID => K) Bool) :
    ProbComp.eval (PRF.idealExperiment (A :=
        ((do let ivKey ← ProbOracleComp.query (spec := fun _ : Option SID => K) none; prog ivKey) :
          ProbOracleComp (fun _ : Option SID => K) Bool))) =
      (PMF.uniformOfFintype (SID → K)).bind fun g =>
        (PMF.uniformOfFintype K).bind fun ivKey =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun q =>
              PMF.pure (match q with | none => ivKey | some s => g s))
            (prog ivKey) := by
  rw [PRF.eval_idealExperiment]
  simp only [OracleComp.interpret_bind, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler, pmf_norm]
  have hEq :
      (PMF.uniformOfFintype (Option SID → K)).bind (fun f =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
          (prog (f none))) =
      (PMF.uniformOfFintype (Option SID → K)).bind fun f =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun q =>
            PMF.pure (match q with | none => f none | some s => f (some s)))
          (prog (f none)) :=
    PMF.bind_congr_on_support _ _ _ fun f _ => by
      have hfeq : (fun q => PMF.pure (f q)) =
          (fun q => PMF.pure (match q with | none => f none | some s => f (some s))) :=
        funext fun | none => rfl | some _ => rfl
      rw [← hfeq]
  rw [hEq, bind_uniformOfFintype_option (h := fun ivKey g =>
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun q =>
        PMF.pure (match q with | none => ivKey | some s => g s))
      (prog ivKey)), PMF.bind_comm]

namespace GroupOSCOREScheme

section CrossMode

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype MK] [Nonempty MK] [Fintype K] [Nonempty K]
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- **Cross-Mode Key-Independence Experiment on `GroupOSCOREScheme`:** given honest static DH
public keys `(a • g, b • g)` and caller-fixed credentials `(credS, credR)` (fixed independently of
`(a • g, b • g)`), distinguishes `GroupOSCOREScheme`'s modeled joint key pair
`(S.deriveSenderKey mk gid sid, S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
((a * b) • g) gid sid)` (`bit = false`) from two independent uniform keys `(uGroup, uPair)`
(`bit = true`). Note that in `GroupOSCORESpec.lean`, `groupOSCOREDerivePairwiseKey` concatenates
CBOR-framed credentials into HKDF IKM rather than RFC 10021's distinct `info` CBOR array. -/
@[expose] noncomputable def groupOSCORECrossModeExperiment
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool) (bit : Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  if bit then
    let uGroup ← $ᵗ K
    let uPair ← $ᵗ K
    A (a • S.g) (b • S.g) (uGroup, uPair)
  else
    let mk ← $ᵗ MK
    let kGroup := S.deriveSenderKey mk gid sid
    let kPair := S.derivePairwiseKey kGroup credS credR ((a * b) • S.g) gid sid
    A (a • S.g) (b • S.g) (kGroup, kPair)

/-- 1-query PRF distinguisher on `deriveSenderKey · gid` for
`groupOSCORE_crossMode_keyIndep_adv_le`. -/
@[expose] def groupOSCORECrossModeToPRF (sampleExp : ProbComp (ZMod q))
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool) :
    ProbOracleComp (fun _ : SID => K) Bool := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  let kGroup ← ProbOracleComp.query sid
  let kPair := S.derivePairwiseKey kGroup credS credR ((a * b) • S.g) gid sid
  ProbOracleComp.sample (A (a • S.g) (b • S.g) (kGroup, kPair))

/-- Static-static DDH distinguisher for `groupOSCORE_crossMode_keyIndep_adv_le`: samples an
independent uniform Group Mode key `uGroup` and derives `kPair` from the DDH challenge `dhShared`.
-/
-- negative-witness: exempt (reduction distinguisher, not a security game)
@[expose] noncomputable def groupOSCORECrossModeToDDH
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool) (pkS pkR dhShared : G) : Experiment := do
  let uGroup ← $ᵗ K
  let kPair := S.derivePairwiseKey uGroup credS credR dhShared gid sid
  A pkS pkR (uGroup, kPair)

/-- KDF distinguisher for `groupOSCORE_crossMode_keyIndep_adv_le`: receives public DH keys and
the Group Mode key `(pkS, pkR, uGroup)` as side information while testing `kPair` against uniform.
-/
-- negative-witness: exempt (reduction distinguisher, not a security game)
@[expose] def groupOSCORECrossModeToKDF (A : G → G → K × K → ProbComp Bool)
    (info : G × G × K) (kPair : K) : Experiment :=
  let (pkS, pkR, uGroup) := info
  A pkS pkR (uGroup, kPair)

private theorem crossMode_real_shift_adv_le [Fintype SID] [DecidableEq SID]
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (S.groupOSCORECrossModeExperiment gid sid credS credR A false))
      (ProbComp.eval (PRF.realExperiment (fun mk sid' => S.deriveSenderKey mk gid sid')
        (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A))) ≤ 2 * δ ∧
    Game.advantage
      (ProbComp.eval (PRF.idealExperiment
        (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A)))
      (ProbComp.eval (ddhRealExperiment q S.g
        (S.groupOSCORECrossModeToDDH gid sid credS credR A))) ≤ 2 * δ := by
  have hc := closeTo_pair_uniform sampleExp hExp
  refine ⟨?_, ?_⟩
  · let body (ab : ZMod q × ZMod q) : PMF Bool :=
      (PMF.uniformOfFintype MK).bind fun mk =>
        let kG := S.deriveSenderKey mk gid sid
        ProbComp.eval (A (ab.1 • S.g) (ab.2 • S.g)
          (kG, S.derivePairwiseKey kG credS credR ((ab.1 * ab.2) • S.g) gid sid))
    have hR : ProbComp.eval (PRF.realExperiment (fun mk sid' => S.deriveSenderKey mk gid sid')
        (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A)) =
        ((ProbComp.eval sampleExp).bind fun a =>
          (ProbComp.eval sampleExp).map fun b => (a, b)).bind body := by
      simp only [PRF.realExperiment, groupOSCORECrossModeToPRF, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm, body]
      peel_binds mk a b; rfl
    rw [hR]
    simpa only [groupOSCORECrossModeExperiment, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, body] using
      Game.advantage_bind_le_of_closeTo hc body
  · let body (ab : ZMod q × ZMod q) : PMF Bool :=
      (PMF.uniformOfFintype K).bind fun uG =>
        ProbComp.eval (A (ab.1 • S.g) (ab.2 • S.g)
          (uG, S.derivePairwiseKey uG credS credR ((ab.1 * ab.2) • S.g) gid sid))
    rw [PRF.eval_idealExperiment_eq_runWith_memoize, Game.advantage_comm]
    simpa only [groupOSCORECrossModeToPRF, ddhRealExperiment, groupOSCORECrossModeToDDH,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
      memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id, body] using
      Game.advantage_bind_le_of_closeTo hc body

/-- **Cross-Mode Key Independence Reduction on `GroupOSCOREScheme`:** for uniform group master key
`mk` and static DH secrets `a, b ← $ᵗ ZMod q`, the Group Mode Sender Key and Pairwise Mode key are
jointly indistinguishable from two independent uniform keys (even given `(a • g, b • g)`), up to
1-query PRF on `deriveSenderKey · gid`, static-static `ddhAdvantage`, `KeyDerivation.advantage` on
`derivePairwiseKey` (hiding the DH secret), and `4 * δ` for exponent-sampler transfer. -/
theorem groupOSCORE_crossMode_keyIndep_adv_le [Fintype SID] [DecidableEq SID]
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          (PMF.uniformOfFintype K).map fun uGroup => (a • S.g, b • S.g, uGroup, c • S.g)
    Experiment.advantage
      (S.groupOSCORECrossModeExperiment gid sid credS credR A false)
      (S.groupOSCORECrossModeExperiment gid sid credS credR A true) ≤
      PRF.advantage (fun mk sid' => S.deriveSenderKey mk gid sid')
        (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A) +
      ddhAdvantage q S.g (S.groupOSCORECrossModeToDDH gid sid credS credR A) +
      KeyDerivation.advantage src (fun (pkS, pkR, uGroup, _) => (pkS, pkR, uGroup))
        (fun (_, _, uGroup, dh) => S.derivePairwiseKey uGroup credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun info kPair => ProbComp.eval (groupOSCORECrossModeToKDF A info kPair)) +
      4 * δ := by
  intro src
  obtain ⟨hShift1, hShift2⟩ := S.crossMode_real_shift_adv_le sampleExp hExp gid sid credS credR A
  have hKDF : Game.advantage
      (ProbComp.eval (ddhRandomExperiment q S.g
        (S.groupOSCORECrossModeToDDH gid sid credS credR A)))
      (ProbComp.eval (S.groupOSCORECrossModeExperiment gid sid credS credR A true)) ≤
      KeyDerivation.advantage src (fun (pkS, pkR, uGroup, _) => (pkS, pkR, uGroup))
        (fun (_, _, uGroup, dh) => S.derivePairwiseKey uGroup credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun info kPair => ProbComp.eval (groupOSCORECrossModeToKDF A info kPair)) := by
    simp only [KeyDerivation.advantage, KeyDerivation.realOutput, KeyDerivation.idealOutput,
      ddhRandomExperiment, groupOSCORECrossModeToDDH, groupOSCORECrossModeExperiment,
      groupOSCORECrossModeToKDF, src, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      pmf_norm, PMF.bind_const, le_refl]
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (PRF.realExperiment (fun mk sid' => S.deriveSenderKey mk gid sid')
      (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A)),
    ProbComp.eval (PRF.idealExperiment
      (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A)),
    ProbComp.eval (ddhRealExperiment q S.g (S.groupOSCORECrossModeToDDH gid sid credS credR A)),
    ProbComp.eval (ddhRandomExperiment q S.g (S.groupOSCORECrossModeToDDH gid sid credS credR A))]
    using [hShift1, le_rfl, hShift2, le_rfl, hKDF]
  exact le_of_eq (by
    simp only [ddhAdvantage, KeyDerivation.advantage, PRF.advantage, Experiment.advantage]
    ring)

end CrossMode

/-! ## 2. Packet-Level Multi-Sender Group Mode Confidentiality & Integrity -/

section MultiSenderAEAD

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-! ### 2a. Multi-Sender Group Mode IND-CPA over `groupProtect` -/

/-- Stateful packet-level Group Mode CPA oracle invoking `S.groupProtect`, `S.deriveCommonIV`,
`S.deriveSenderKey`, and `S.mkNonce` on `(pair, ad, (sid, piv))`. Admits a query iff `ok`,
`valid pair.msg₀ pair.msg₁`, `validSID sid`, `S.mkNonce commonIV sid piv = some nonce` with
`validN nonce`, and `(sid, piv) ∉ seen`; otherwise latches `ok := false` and returns `none`. -/
@[expose] def groupOSCOREMultiSenderCPAOracle [DecidableEq SID]
    (gid : GID) (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (mk : MK) (b : Bool) (query : MessagePair M × D × (SID × ℕ)) :
    StateT (Bool × List (SID × ℕ)) ProbComp (Option (GroupOSCOREGroupPacket CT Sig))
  | (ok, seen) =>
    let (pair, ad, (sid, piv)) := query
    match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ seen) then do
        let optPkt ← S.groupProtect mk gid sid (sk sid) piv (pair.select b) ad
        pure (optPkt, (true, (sid, piv) :: seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- **Packet-Level Multi-Sender Group Mode IND-CPA Experiment:** samples `mk ← sampleMK` and runs
`A` against `S.groupOSCOREMultiSenderCPAOracle` (calling `S.groupProtect`, `S.deriveCommonIV`, and
`S.mkNonce`), returning `ok && guess`. -/
@[expose] def groupOSCOREMultiSenderCPAExperiment [DecidableEq SID]
    (sampleMK : ProbComp MK) (gid : GID) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool)
    (b : Bool) : Experiment := do
  let mk ← sampleMK
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.groupOSCOREMultiSenderCPAOracle gid sk valid validSID validN mk b))
      A).run (true, [])
  return (ok && guess)

private theorem eval_groupOSCOREMultiSenderCPAExperiment [DecidableEq SID]
    (sampleMK : ProbComp MK) (gid : GID) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool)
    (b : Bool) :
    ProbComp.eval
      (S.groupOSCOREMultiSenderCPAExperiment sampleMK gid sk valid validSID validN A b) =
      (ProbComp.eval sampleMK).bind fun mk =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (S.groupOSCOREMultiSenderCPAOracle gid sk valid validSID validN mk b q st))
          A (true, [])).map fun (guess, ok, _) => ok && guess := by
  simp only [groupOSCOREMultiSenderCPAExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]

/-- Stateful handler for `groupOSCOREMultiSenderCPAToPRF` given `commonIV`. -/
@[expose] def groupOSCOREMultiSenderCPAToPRFHandler [DecidableEq SID]
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (b : Bool) (commonIV : N) (query : MessagePair M × D × (SID × ℕ)) :
    StateT (Bool × List (SID × ℕ)) (ProbOracleComp (fun _ : Option SID => K))
      (Option (GroupOSCOREGroupPacket CT Sig))
  | (ok, seen) =>
    let (pair, ad, (sid, piv)) := query
    match S.mkNonce commonIV sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ seen) then do
        let key ← ProbOracleComp.query (spec := fun _ : Option SID => K) (some sid)
        let ct := S.aead.encrypt key (pair.select b) ad nonce
        let sig ← ProbOracleComp.sample (S.counterSig.sign (sk sid) (ct, ad, nonce))
        pure (some ⟨ct, sig⟩, (true, (sid, piv) :: seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- Joint PRF distinguisher on `F : MK → Option SID → K` (`none` = Common IV key, `some sid` =
Sender Key) for `groupOSCORE_multiSender_cpa_adv_le`. -/
@[expose] def groupOSCOREMultiSenderCPAToPRF [DecidableEq SID]
    (toIV : K → N) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool) :
    ProbOracleComp (fun _ : Option SID => K) Bool := do
  let ivKey ← ProbOracleComp.query (spec := fun _ : Option SID => K) none
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b (toIV ivKey)))
      A).run (true, [])
  return (ok && guess)

/-- Stateful packet-to-AEAD handler for `groupOSCOREMultiSenderCPAAdapt`, mapping admissible
`(sid, piv)` queries to `(sid, nonce)` queries against `extendNonceCipher` and attaching the
countersignature. -/
@[expose] def groupOSCOREMultiSenderCPAAdaptHandler [DecidableEq SID]
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (commonIV : N) (query : MessagePair M × D × (SID × ℕ)) :
    StateT (Bool × List (SID × ℕ))
      (ProbOracleComp (fun _ : MessagePair M × D × (SID × N) => Option CT))
      (Option (GroupOSCOREGroupPacket CT Sig))
  | (ok, seen) =>
    let (pair, ad, (sid, piv)) := query
    match S.mkNonce commonIV sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ seen) then do
        match ← ProbOracleComp.query (spec := fun _ : MessagePair M × D × (SID × N) => Option CT)
            (pair, ad, (sid, nonce)) with
        | some ct =>
          let sig ← ProbOracleComp.sample (S.counterSig.sign (sk sid) (ct, ad, nonce))
          pure (some ⟨ct, sig⟩, (true, (sid, piv) :: seen))
        | none =>
          pure (none, (false, seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- Packet-to-AEAD multi-sender CPA adapter for `groupOSCORE_multiSender_cpa_adv_le`: samples an
independent Common IV key from `sampleIVKey`, translates admissible `(sid, piv)` queries to
`(sid, nonce)` queries via `S.mkNonce`, and signs returned ciphertexts with `S.counterSig`. -/
@[expose] def groupOSCOREMultiSenderCPAAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × (SID × N) => Option CT) Bool := do
  let ivKey ← ProbOracleComp.sample sampleIVKey
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN (toIV ivKey)))
      A).run (true, [])
  return (ok && guess)

private theorem prefixBudgeted_groupProtectAdapt
    {QIn QOut Out₁ Out₂ : Type}
    {inPfx : QIn → SID} {outPfx : QOut → SID}
    {finPfx₁ : Out₁ → Option SID} {finPfx₂ : Out₂ → Option SID}
    (sk : SID → SK) (commonIV : N)
    (getSID : QIn → SID) (getPiv : QIn → ℕ) (getAD : QIn → D)
    (guard : QIn → N → Bool × List (SID × ℕ) → Bool) (mapQ : QIn → N → QOut)
    (hPfx : ∀ q n, outPfx (mapQ q n) = inPfx q)
    (handler : QIn → StateT (Bool × List (SID × ℕ))
      (ProbOracleComp (fun _ : QOut => Option CT)) (Option (GroupOSCOREGroupPacket CT Sig)))
    (hHandler : ∀ q ok seen,
      handler q (ok, seen) =
        match S.mkNonce commonIV (getSID q) (getPiv q) with
        | some nonce =>
          if guard q nonce (ok, seen) then do
            match ← ProbOracleComp.query (mapQ q nonce) with
            | some ct =>
              let sig ← ProbOracleComp.sample
                (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce))
              pure (some ⟨ct, sig⟩, (true, (getSID q, getPiv q) :: seen))
            | none => pure (none, (false, seen))
          else pure (none, (false, seen))
        | none => pure (none, (false, seen)))
    (post : Out₁ × Bool × List (SID × ℕ) → ProbOracleComp (fun _ : QOut => Option CT) Out₂)
    (hPost : ∀ o st, ∃ r, post (o, st) = pure r ∧ ∀ p, finPfx₂ r = some p → finPfx₁ o = some p)
    {seen : List SID} {budget : ℕ}
    {A : ProbOracleComp (fun _ : QIn => Option (GroupOSCOREGroupPacket CT Sig)) Out₁}
    (hA : PrefixBudgeted inPfx finPfx₁ seen budget A) (st : Bool × List (SID × ℕ)) :
    PrefixBudgeted outPfx finPfx₂ seen budget
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          handler) A).run st >>= post) := by
  induction hA generalizing st with
  | pureSeen ha =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    obtain ⟨r, hr, hp⟩ := hPost _ _
    rw [hr]
    exact .pureSeen fun p h => ha p (hp p h)
  | pureFresh =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    obtain ⟨r, hr, _⟩ := hPost _ _
    rw [hr]
    exact .pureFresh
  | sample _ ih =>
    simpa only [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind,
      OracleComp.interpret_sumHandler_liftLeft, OracleComp.interpret_query,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] using
      PrefixBudgeted.sample fun r => ih r st
  | @querySeen q cont seen' budget' hmem _ ih =>
    rcases st with ⟨ok, seenPiv⟩
    simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.sumHandler, StateT.run_bind, bind_assoc]
    dsimp only [StateT.run]
    rw [hHandler]
    cases S.mkNonce commonIV (getSID q) (getPiv q) with
    | none =>
      simp only [pure_bind]
      exact ih none (false, seenPiv)
    | some nonce =>
      dsimp only
      split_ifs
      · simp only [bind_assoc]
        refine .querySeen (q := mapQ q nonce) (hPfx q nonce ▸ hmem) fun
          | none => by
              simp only [pure_bind]
              exact ih none (false, seenPiv)
          | some ct => by
              simp only [bind_assoc, pure_bind]
              exact PrefixBudgeted.sample_bind
                (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce)) fun sig =>
                  ih (some ⟨ct, sig⟩) (true, (getSID q, getPiv q) :: seenPiv)
      · simp only [pure_bind]
        exact ih none (false, seenPiv)
  | @queryFresh q cont seen' budget' _ ih =>
    rcases st with ⟨ok, seenPiv⟩
    simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.sumHandler, StateT.run_bind, bind_assoc]
    dsimp only [StateT.run]
    rw [hHandler]
    cases S.mkNonce commonIV (getSID q) (getPiv q) with
    | none =>
      simp only [pure_bind]
      exact (ih none (false, seenPiv)).unsee fun _ h => List.mem_cons.mp h
    | some nonce =>
      dsimp only
      split_ifs
      · simp only [bind_assoc]
        refine .queryFresh (q := mapQ q nonce) fun
          | none => by
              simp only [pure_bind, hPfx]
              exact ih none (false, seenPiv)
          | some ct => by
              simp only [bind_assoc, pure_bind, hPfx]
              exact PrefixBudgeted.sample_bind
                (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce)) fun sig =>
                  ih (some ⟨ct, sig⟩) (true, (getSID q, getPiv q) :: seenPiv)
      · simp only [pure_bind]
        exact (ih none (false, seenPiv)).unsee fun _ h => List.mem_cons.mp h

private theorem prefixBudgeted_multiSenderCPAAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁
      (S.groupOSCOREMultiSenderCPAAdapt toIV sampleIVKey sk valid validSID validN A) :=
  PrefixBudgeted.sample_bind sampleIVKey fun ivKey =>
    S.prefixBudgeted_groupProtectAdapt sk (toIV ivKey)
      (fun q => q.2.2.1) (fun q => q.2.2.2) (fun q => q.2.1)
      (fun q n st => st.1 && valid q.1.msg₀ q.1.msg₁ && validSID q.2.2.1 && validN n &&
        decide (q.2.2 ∉ st.2))
      (fun q n => (q.1, q.2.1, (q.2.2.1, n))) (fun _ _ => rfl)
      (S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN (toIV ivKey))
      (fun _ _ _ => rfl) (fun (guess, ok, _) => pure (ok && guess))
      (fun g ⟨ok, _⟩ => ⟨ok && g, rfl, fun _ h => by cases h⟩) hA (true, [])

private noncomputable def multiSenderCPASimpleOracle [DecidableEq SID]
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (civ : N) (g : SID → K) :
    (MessagePair M × D × (SID × ℕ)) →
      StateT (Bool × List (SID × ℕ)) PMF (Option (GroupOSCOREGroupPacket CT Sig))
  | (pair, ad, (sid, piv)), (ok, seen) =>
    match S.mkNonce civ sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ seen) then
        let ct := S.aead.encrypt (g sid) (pair.select b) ad nonce
        (S.counterSig.sign (sk sid) (ct, ad, nonce)).eval.map fun sig =>
          (some ⟨ct, sig⟩, (true, (sid, piv) :: seen))
      else PMF.pure (none, (false, seen))
    | none => PMF.pure (none, (false, seen))

private theorem runWith_multiSenderCPAToPRF_eq_simple [DecidableEq SID]
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (civ : N) (f : Option SID → K)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b civ))
        A).run (true, [])) =
      ProbOracleComp.runWith
        (S.multiSenderCPASimpleOracle sk valid validSID validN b civ fun s => f (some s))
        A (true, []) := by
  have hrun := ProbOracleComp.runWith_run_interpret_map
    (S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b civ)
    (fun (q : Option SID) (_ : Unit) => PMF.pure (f q, ()))
    (S.multiSenderCPASimpleOracle sk valid validSID validN b civ fun s => f (some s))
    id (fun _ => ()) (fun ⟨pair, ad, sid, piv⟩ ⟨ok, seen⟩ => by
      dsimp only [StateT.run, id_eq, multiSenderCPASimpleOracle,
        groupOSCOREMultiSenderCPAToPRFHandler]
      cases hN : S.mkNonce civ sid piv with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some nonce =>
        dsimp only; split_ifs
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]) A (true, [])
  dsimp only [id_eq] at hrun
  rw [← runWith_const_eq_interpret f _, hrun, PMF.map_comp]
  simp only [Function.comp_def, show (fun x : _ => x) = id from rfl, PMF.map_id]

private theorem eval_multiSenderToPRF_real_eq [Fintype MK] [Nonempty MK] [DecidableEq SID]
    {Q St Out : Type}
    (gid : GID) (F : MK → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, S.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, S.deriveSenderKey mk gid sid = F mk (some sid))
    (sk : SID → SK) (validSID : SID → Bool) (validN : N → Bool)
    (simpleO : N → (SID → K) → Q → StateT St PMF (Option (GroupOSCOREGroupPacket CT Sig)))
    (realO : MK → Q → StateT St ProbComp (Option (GroupOSCOREGroupPacket CT Sig)))
    (getSID : Q → SID) (getPiv : Q → ℕ) (getM : Q → M) (getAD : Q → D)
    (validQ : Q → Bool) (okOf : St → Bool) (seenOf : St → List (SID × ℕ))
    (okSt : Q → St → CT → St) (failSt : St → St)
    (hSimple : ∀ civ g q st, simpleO civ g q st =
      match S.mkNonce civ (getSID q) (getPiv q) with
      | some nonce =>
        if okOf st && validQ q && validSID (getSID q) && validN nonce &&
            decide ((getSID q, getPiv q) ∉ seenOf st) then
          let ct := S.aead.encrypt (g (getSID q)) (getM q) (getAD q) nonce
          (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce)).eval.map fun sig =>
            (some ⟨ct, sig⟩, okSt q st ct)
        else PMF.pure (none, failSt st)
      | none => PMF.pure (none, failSt st))
    (hReal : ∀ mk q st, realO mk q st =
      match S.mkNonce (S.deriveCommonIV mk gid) (getSID q) (getPiv q) with
      | some nonce =>
        if okOf st && validQ q && validSID (getSID q) && validN nonce &&
            decide ((getSID q, getPiv q) ∉ seenOf st) then do
          match ← S.groupProtect mk gid (getSID q) (sk (getSID q)) (getPiv q) (getM q) (getAD q)
          with
          | some pkt => pure (some pkt, okSt q st pkt.ciphertext)
          | none => pure (none, failSt st)
        else pure (none, failSt st)
      | none => pure (none, failSt st))
    (handler : N → Q → StateT St (ProbOracleComp fun _ : Option SID => K)
      (Option (GroupOSCOREGroupPacket CT Sig)))
    (A : ProbOracleComp (fun _ : Q => Option (GroupOSCOREGroupPacket CT Sig)) Out) (st₀ : St)
    (hRun : ∀ mk, OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q =>
        PMF.pure (F mk q))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (handler (toIV (F mk none)))) A).run st₀) =
      ProbOracleComp.runWith (simpleO (toIV (F mk none)) fun s => F mk (some s)) A st₀)
    (postPRF : K → Out × St → ProbOracleComp (fun _ : Option SID => K) Bool)
    (postReal : MK → Out × St → Bool)
    (hPost : ∀ mk x, OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q =>
        PMF.pure (F mk q)) (postPRF (F mk none) x) = PMF.pure (postReal mk x)) :
    ProbComp.eval (PRF.realExperiment F (A := (do
      let ivKey ← ProbOracleComp.query (spec := fun _ : Option SID => K) none
      let x ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (handler (toIV ivKey))) A).run st₀
      postPRF ivKey x : ProbOracleComp (fun _ : Option SID => K) Bool))) =
      (PMF.uniformOfFintype MK).bind fun mk =>
        (ProbOracleComp.runWith (fun q st => ProbComp.eval (realO mk q st)) A st₀).map
          (postReal mk) := by
  rw [PRF.eval_realExperiment]
  simp only [OracleComp.interpret_bind, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun mk _ => ?_
  have hO : simpleO (toIV (F mk none)) (fun s => F mk (some s)) =
      fun q st => ProbComp.eval (realO mk q st) := by
    funext q st
    rw [hSimple, hReal, hIV mk]
    cases hN : S.mkNonce (toIV (F mk none)) (getSID q) (getPiv q) with
    | none => simp only [ProbComp.eval_pure]
    | some nonce =>
      dsimp only
      split_ifs <;> simp only [groupProtect, hIV mk, hSK mk (getSID q), hN, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm, PMF.map]
  rw [hRun mk, hO, PMF.map]
  exact PMF.bind_congr_on_support _ _ _ fun x _ => hPost mk x

private theorem eval_multiSenderCPAToPRF_real [Fintype MK] [Nonempty MK] [DecidableEq SID]
    (gid : GID) (F : MK → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, S.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, S.deriveSenderKey mk gid sid = F mk (some sid))
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool) :
    ProbComp.eval (PRF.realExperiment F
      (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN b A)) =
      ProbComp.eval (S.groupOSCOREMultiSenderCPAExperiment ($ᵗ MK) gid sk
        valid validSID validN A b) := by
  rw [S.eval_groupOSCOREMultiSenderCPAExperiment, ProbComp.eval_uniform]
  exact S.eval_multiSenderToPRF_real_eq gid F toIV hIV hSK sk validSID validN
    (S.multiSenderCPASimpleOracle sk valid validSID validN b)
    (fun mk => S.groupOSCOREMultiSenderCPAOracle gid sk valid validSID validN mk b)
    (·.2.2.1) (·.2.2.2) (·.1.select b) (·.2.1) (fun q => valid q.1.msg₀ q.1.msg₁) (·.1) (·.2)
    (fun q st _ => (true, (q.2.2.1, q.2.2.2) :: st.2)) (fun st => (false, st.2))
    (fun _ _ ⟨_, _, _, _⟩ ⟨_, _⟩ => rfl)
    (fun mk ⟨_, _, _, _⟩ ⟨_, _⟩ => by
      dsimp only [groupOSCOREMultiSenderCPAOracle]
      cases hN : S.mkNonce (S.deriveCommonIV mk gid) _ _ <;> simp [groupProtect, hN])
    (S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b) A (true, [])
    (fun mk => S.runWith_multiSenderCPAToPRF_eq_simple sk valid validSID validN b
      (toIV (F mk none)) (F mk) A)
    (fun _ x => pure (x.2.1 && x.1)) (fun _ x => x.2.1 && x.1)
    (fun _ _ => OracleComp.interpret_pure _ _)

private theorem runWith_multiSenderAdapt_eq_simple [DecidableEq SID]
    {Q Q' St₁ St₂ Out : Type}
    (sk : SID → SK) (civ : N) (g : SID → K)
    (hNonceInj : ∀ sid piv₁ piv₂ n,
      S.mkNonce civ sid piv₁ = some n → S.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (validQ : Q → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (getSID : Q → SID) (getPiv : Q → ℕ) (getM : Q → M) (getAD : Q → D) (mapQ : Q → N → Q')
    (okSt₁ : Q → St₁ → CT → St₁) (failSt₁ : St₁ → St₁)
    (repA : St₁ → Bool × List (SID × ℕ)) (repE : St₁ → St₂)
    (adaptH : Q → StateT (Bool × List (SID × ℕ))
      (ProbOracleComp fun _ : Q' => Option CT) (Option (GroupOSCOREGroupPacket CT Sig)))
    (innerO : Q' → StateT St₂ ProbComp (Option CT))
    (simpleO : Q → StateT St₁ PMF (Option (GroupOSCOREGroupPacket CT Sig)))
    (hAdapt : ∀ q st, adaptH q (repA st) =
      match S.mkNonce civ (getSID q) (getPiv q) with
      | some nonce =>
        if (repA st).1 && validQ q && validSID (getSID q) && validN nonce &&
            decide ((getSID q, getPiv q) ∉ (repA st).2) then do
          match ← ProbOracleComp.query (mapQ q nonce) with
          | some ct =>
            let sig ← ProbOracleComp.sample
              (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce))
            pure (some ⟨ct, sig⟩, (true, (getSID q, getPiv q) :: (repA st).2))
          | none => pure (none, (false, (repA st).2))
        else pure (none, (false, (repA st).2))
      | none => pure (none, (false, (repA st).2)))
    (hSimple : ∀ q st, simpleO q st =
      match S.mkNonce civ (getSID q) (getPiv q) with
      | some nonce =>
        if (repA st).1 && validQ q && validSID (getSID q) && validN nonce &&
            decide ((getSID q, getPiv q) ∉ (repA st).2) then
          let ct := S.aead.encrypt (g (getSID q)) (getM q) (getAD q) nonce
          (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce)).eval.map fun sig =>
            (some ⟨ct, sig⟩, okSt₁ q st ct)
        else PMF.pure (none, failSt₁ st)
      | none => PMF.pure (none, failSt₁ st))
    (hInner : ∀ q st nonce, S.mkNonce civ (getSID q) (getPiv q) = some nonce →
      validQ q = true → validSID (getSID q) = true → validN nonce = true →
      (getSID q, nonce) ∉
        (repA st).2.filterMap (fun sp => (S.mkNonce civ sp.1 sp.2).map (sp.1, ·)) →
      innerO (mapQ q nonce) (repE st) =
        pure (some (S.aead.encrypt (g (getSID q)) (getM q) (getAD q) nonce),
          repE (okSt₁ q st (S.aead.encrypt (g (getSID q)) (getM q) (getAD q) nonce))))
    (hRepAOk : ∀ q st ct, repA (okSt₁ q st ct) = (true, (getSID q, getPiv q) :: (repA st).2))
    (hRepAFail : ∀ st, repA (failSt₁ st) = (false, (repA st).2))
    (hRepEFail : ∀ st, repE (failSt₁ st) = repE st)
    (A : ProbOracleComp (fun _ : Q => Option (GroupOSCOREGroupPacket CT Sig)) Out)
    (st₀ : St₁) :
    ProbOracleComp.runWith (fun q st => ProbComp.eval (innerO q st))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          adaptH)
        A).run (repA st₀)) (repE st₀) =
    (ProbOracleComp.runWith simpleO A st₀).map fun (a, st) => ((a, repA st), repE st) := by
  refine ProbOracleComp.runWith_run_interpret_map adaptH (fun q st => ProbComp.eval (innerO q st))
    simpleO repA repE (fun q st => ?_) A st₀
  dsimp only [StateT.run]
  rw [hAdapt, hSimple]
  cases hN : S.mkNonce civ (getSID q) (getPiv q) with
  | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hRepAFail, hRepEFail]
  | some nonce =>
    dsimp only
    split_ifs with hG
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
      have hNM := (mem_filterMap_iff_of_inj
        (f := fun sp : SID × ℕ => (S.mkNonce civ sp.1 sp.2).map (sp.1, ·))
        (fun ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ ⟨s, n⟩ h₁ h₂ => by
          rcases Option.map_eq_some_iff.mp h₁ with ⟨n₁, hn₁, he₁⟩
          rcases Option.map_eq_some_iff.mp h₂ with ⟨n₂, hn₂, he₂⟩
          rcases Prod.mk.inj he₁ with ⟨rfl, rfl⟩
          rcases Prod.mk.inj he₂ with ⟨rfl, rfl⟩
          exact congrArg (s₂, ·) (hNonceInj s₂ p₁ p₂ n₂ hn₁ hn₂))
        (repA st).2 (a := (getSID q, getPiv q)) (b := (getSID q, nonce))
        (by simp only [hN, Option.map_some])).not.mpr hG.2
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        hInner q st nonce hN hG.1.1.1.2 hG.1.1.2 hG.1.2 hNM, ProbComp.eval_pure,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hRepAOk, pmf_norm, PMF.map]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hRepAFail, hRepEFail]

private theorem eval_multiSenderCPAToPRF_ideal [Fintype SID] [DecidableEq SID]
    [Fintype K] [Nonempty K] [DecidableEq N]
    (toIV : K → N) {sampleIVKey : ProbComp K}
    (hSampleIV : ProbComp.eval sampleIVKey = PMF.uniformOfFintype K)
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      S.mkNonce civ sid piv₁ = some n → S.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool) :
    ProbComp.eval (PRF.idealExperiment
      (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN b A)) =
      ProbComp.eval ((extendNonceCipher (fun (g : SID → K) sid => g sid) S.aead).cpaExperiment
        (ProbComp.uniform (SID → K)) valid (validNoncePair validSID validN)
        (S.groupOSCOREMultiSenderCPAAdapt toIV sampleIVKey sk valid validSID validN A) b) := by
  rw [groupOSCOREMultiSenderCPAToPRF, eval_optionPRF_ideal_eq_bind, NonceCipher.eval_cpaExperiment]
  simp only [groupOSCOREMultiSenderCPAAdapt, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbComp.eval_uniform, hSampleIV, PMF.map_bind, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun g _ =>
    PMF.bind_congr_on_support _ _ _ fun ivKey _ => ?_
  let civ := toIV ivKey
  let repE : Bool × List (SID × ℕ) → Bool × List (SID × N) :=
    fun (_, seen) => (true, seen.filterMap fun sp => (S.mkNonce civ sp.1 sp.2).map (sp.1, ·))
  have hL := S.runWith_multiSenderCPAToPRF_eq_simple sk valid validSID validN b civ
    (fun | none => ivKey | some s => g s) A
  have hR := S.runWith_multiSenderAdapt_eq_simple sk civ g (hNonceInj civ)
    (fun q => valid q.1.msg₀ q.1.msg₁) validSID validN (·.2.2.1) (·.2.2.2) (·.1.select b) (·.2.1)
    (fun q n => (q.1, q.2.1, (q.2.2.1, n))) (fun q st _ => (true, q.2.2 :: st.2))
    (fun st => (false, st.2)) id repE
    (S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN civ)
    ((extendNonceCipher (fun (f : SID → K) s => f s) S.aead).cpaOracle valid
      (validNoncePair validSID validN) g b)
    (S.multiSenderCPASimpleOracle sk valid validSID validN b civ g)
    (fun ⟨_, _, _, _⟩ ⟨_, _⟩ => rfl) (fun ⟨_, _, _, _⟩ ⟨_, _⟩ => rfl)
    (fun _ _ _ hN hV hS hVN hNM => by
      dsimp only [id_eq] at hNM
      simp only [NonceCipher.cpaOracle, validNoncePair, repE, hV, hS, hVN, decide_eq_true hNM,
        Bool.true_and, ↓reduceIte, List.filterMap_cons, hN, Option.map_some,
        extendNonceCipher_encrypt])
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) A (true, [])
  dsimp only [id_eq, repE, List.filterMap_nil, civ] at hL hR
  rw [hL, hR, PMF.bind_map]; simp only [Function.comp_def, Bool.true_and]

/-- **Packet-Level Multi-Sender Group Mode IND-CPA Reduction:** for any adaptive `q₁`-sender
`PrefixBudgeted` adversary interacting directly with `S.groupProtect`, `S.deriveCommonIV`, and
`S.mkNonce`, IND-CPA reduces to a joint PRF `F : MK → Option SID → K` (covering both
`deriveCommonIV` at `none` and `deriveSenderKey` at `some sid` via `toIV : K → N`) plus `q₁` copies
of single-user `S.aead.cpaAdvantage`, provided `S.mkNonce` is injective in `piv` for each
`(civ, sid)`. Note: the shared codomain `K` with `toIV : K → N` restricts surjective `Common IV`
instantiations to `|N| ≤ |K|` (for `groupOSCOREByteScheme`, `ivLen ≤ keyLen`, such as `13 ≤ 16`,
via HKDF prefix consistency `take_hkdfExpandSHA256`). -/
theorem groupOSCORE_multiSender_cpa_adv_le
    [Fintype MK] [Nonempty MK] [Fintype SID] [DecidableEq SID]
    [Fintype K] [Nonempty K] [DecidableEq N]
    (gid : GID) (F : MK → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, S.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, S.deriveSenderKey mk gid sid = F mk (some sid))
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      S.mkNonce civ sid piv₁ = some n → S.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig)) Bool}
    (hA : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ A) :
    let B := S.groupOSCOREMultiSenderCPAAdapt toIV sampleKey' sk valid validSID validN A
    Experiment.advantage
      (S.groupOSCOREMultiSenderCPAExperiment ($ᵗ MK) gid sk valid validSID validN A false)
      (S.groupOSCOREMultiSenderCPAExperiment ($ᵗ MK) gid sk valid validSID validN A true) ≤
      PRF.advantage F
        (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false A) +
      PRF.advantage F
        (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true A) +
      ∑ j ∈ Finset.range q₁,
        S.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction S.aead valid validSID validN sampleKey' j B) := by
  intro B
  have hExt := cpaAdvantage_extendNonceCipher_le (fun (g : SID → K) sid => g sid) S.aead
    valid validSID validN hSample
    (S.prefixBudgeted_multiSenderCPAAdapt toIV sampleKey' sk valid validSID validN hA)
  simp only [prf_advantage_eval_eq_zero, zero_add] at hExt
  have hMid : Game.advantage
      (ProbComp.eval (PRF.idealExperiment
        (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false A)))
      (ProbComp.eval (PRF.idealExperiment
        (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true A))) ≤
      ∑ j ∈ Finset.range q₁,
        S.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction S.aead valid validSID validN sampleKey' j B) := by
    rw [S.eval_multiSenderCPAToPRF_ideal toIV hSample hNonceInj sk valid validSID validN false A,
        S.eval_multiSenderCPAToPRF_ideal toIV hSample hNonceInj sk valid validSID validN true A]
    exact hExt
  rw [Experiment.advantage,
    ← S.eval_multiSenderCPAToPRF_real gid F toIV hIV hSK sk valid validSID validN false A,
    ← S.eval_multiSenderCPAToPRF_real gid F toIV hIV hSK sk valid validSID validN true A]
  game_trans [
    ProbComp.eval (PRF.idealExperiment
      (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false A)),
    ProbComp.eval (PRF.idealExperiment
      (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true A))]
    using [le_rfl, hMid, (Game.advantage_comm _ _).le]

/-! ### 2b. Multi-Sender Group Mode INT-CTXT over `groupProtect` and `groupDecrypt` -/

/-- Stateful packet-level Group Mode INT-CTXT encryption oracle invoking `S.groupProtect`.
Records admitted `(ct, ad, (sid, piv))` triples in `st.log` for ciphertext freshness. -/
@[expose] def groupOSCOREMultiSenderIntCtxtOracle [DecidableEq SID]
    (gid : GID) (sk : SID → SK) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (mk : MK) (q : NonceCipher.EncQuery M D (SID × ℕ)) :
    StateT (NonceCipher.IntCtxtState CT D (SID × ℕ)) ProbComp
      (Option (GroupOSCOREGroupPacket CT Sig))
  | st =>
    let (sid, piv) := q.nonce
    match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | some nonce =>
      if st.ok && validMsg q.msg && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ st.seen) then do
        match ← S.groupProtect mk gid sid (sk sid) piv q.msg q.ad with
        | some pkt =>
          pure (some pkt,
            ⟨true, (sid, piv) :: st.seen, ⟨pkt.ciphertext, q.ad, (sid, piv)⟩ :: st.log⟩)
        | none =>
          pure (none, ⟨false, st.seen, st.log⟩)
      else
        pure (none, ⟨false, st.seen, st.log⟩)
    | none =>
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Winning predicate for packet-level multi-sender Group Mode INT-CTXT: accepts iff `st.ok`,
`validSID`, `S.mkNonce commonIV sid piv = some nonce` with `validN nonce`, the AEAD triple
`⟨f.ct.ciphertext, f.ad, f.nonce⟩` is fresh outside `st.log`, and `S.groupDecrypt` succeeds. -/
@[expose] def groupOSCOREMultiSenderIntCtxtWins [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (gid : GID) (pk : SID → PK) (validSID : SID → Bool) (validN : N → Bool) (mk : MK)
    (opt : Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))
    (st : NonceCipher.IntCtxtState CT D (SID × ℕ)) : Bool :=
  match opt with
  | none => false
  | some f =>
    let (sid, piv) := f.nonce
    match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | some nonce =>
      st.ok && validSID sid && validN nonce &&
        decide (⟨f.ct.ciphertext, f.ad, f.nonce⟩ ∉ st.log) &&
        (S.groupDecrypt mk gid sid (pk sid) piv f.ad f.ct).isSome
    | none => false

/-- **Packet-Level Multi-Sender Group Mode INT-CTXT Experiment:** runs `A` with adaptive access
to `S.groupProtect` and tests candidate forgery acceptance via `S.groupDecrypt`. Freshness is
checked on the AEAD triple `(ciphertext, ad, (sid, piv))` (excluding `counterSig` malleability),
and `sk`/`pk` are fixed caller-supplied maps rather than drawn from `S.counterSig.keyGen`. -/
@[expose] def groupOSCOREMultiSenderIntCtxtExperiment
    [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (sampleMK : ProbComp MK) (gid : GID) (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    Experiment := do
  let mk ← sampleMK
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg validSID validN mk))
      A).run ⟨true, [], []⟩
  return S.groupOSCOREMultiSenderIntCtxtWins gid pk validSID validN mk out st

private theorem eval_groupOSCOREMultiSenderIntCtxtExperiment
    [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (sampleMK : ProbComp MK) (gid : GID) (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    ProbComp.eval (S.groupOSCOREMultiSenderIntCtxtExperiment sampleMK gid sk pk
      validMsg validSID validN A) =
      (ProbComp.eval sampleMK).bind fun mk =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval
            (S.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg validSID validN mk q st))
          A ⟨true, [], []⟩).map fun (out, st) =>
            S.groupOSCOREMultiSenderIntCtxtWins gid pk validSID validN mk out st := by
  simp only [groupOSCOREMultiSenderIntCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]

/-- Stateful handler for `groupOSCOREMultiSenderIntCtxtToPRF`. -/
@[expose] def groupOSCOREMultiSenderIntCtxtToPRFHandler [DecidableEq SID]
    (sk : SID → SK) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (commonIV : N) (q : NonceCipher.EncQuery M D (SID × ℕ)) :
    StateT (NonceCipher.IntCtxtState CT D (SID × ℕ))
      (ProbOracleComp (fun _ : Option SID => K))
      (Option (GroupOSCOREGroupPacket CT Sig))
  | st =>
    let (sid, piv) := q.nonce
    match S.mkNonce commonIV sid piv with
    | some nonce =>
      if st.ok && validMsg q.msg && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ st.seen) then do
        let key ← ProbOracleComp.query (spec := fun _ : Option SID => K) (some sid)
        let ct := S.aead.encrypt key q.msg q.ad nonce
        let sig ← ProbOracleComp.sample (S.counterSig.sign (sk sid) (ct, q.ad, nonce))
        pure (some ⟨ct, sig⟩, ⟨true, (sid, piv) :: st.seen, ⟨ct, q.ad, (sid, piv)⟩ :: st.log⟩)
      else
        pure (none, ⟨false, st.seen, st.log⟩)
    | none =>
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Joint PRF distinguisher on `F : MK → Option SID → K` for
`groupOSCORE_multiSender_intCtxt_adv_le`. -/
@[expose] def groupOSCOREMultiSenderIntCtxtToPRF [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (toIV : K → N) (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    ProbOracleComp (fun _ : Option SID => K) Bool := do
  let ivKey ← ProbOracleComp.query (spec := fun _ : Option SID => K) none
  let commonIV := toIV ivKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN commonIV))
      A).run ⟨true, [], []⟩
  match out with
  | none => return false
  | some f =>
    let (sid, piv) := f.nonce
    match S.mkNonce commonIV sid piv with
    | none => return false
    | some nonce =>
      if st.ok && validSID sid && validN nonce &&
          decide (⟨f.ct.ciphertext, f.ad, f.nonce⟩ ∉ st.log) &&
          S.counterSig.verify (pk sid) (f.ct.ciphertext, f.ad, nonce) f.ct.counterSig then do
        let key ← ProbOracleComp.query (spec := fun _ : Option SID => K) (some sid)
        return (S.aead.decrypt key f.ct.ciphertext f.ad nonce).isSome
      else
        return false

/-- Stateful packet-to-AEAD handler for `groupOSCOREMultiSenderIntCtxtAdapt`. -/
@[expose] def groupOSCOREMultiSenderIntCtxtAdaptHandler [DecidableEq SID]
    (sk : SID → SK) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (commonIV : N) (q : NonceCipher.EncQuery M D (SID × ℕ)) :
    StateT (Bool × List (SID × ℕ))
      (ProbOracleComp (fun _ : NonceCipher.EncQuery M D (SID × N) => Option CT))
      (Option (GroupOSCOREGroupPacket CT Sig))
  | (ok, seen) =>
    let (sid, piv) := q.nonce
    match S.mkNonce commonIV sid piv with
    | some nonce =>
      if ok && validMsg q.msg && validSID sid && validN nonce &&
          decide ((sid, piv) ∉ seen) then do
        match ← ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D (SID × N) =>
            Option CT) ⟨q.msg, q.ad, (sid, nonce)⟩ with
        | some ct =>
          let sig ← ProbOracleComp.sample (S.counterSig.sign (sk sid) (ct, q.ad, nonce))
          pure (some ⟨ct, sig⟩, (true, (sid, piv) :: seen))
        | none =>
          pure (none, (false, seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- Packet-to-AEAD multi-sender INT-CTXT adapter for `groupOSCORE_multiSender_intCtxt_adv_le`:
samples an independent Common IV key from `sampleIVKey`, maps `(sid, piv)` queries and candidate
forgery to `(sid, nonce)` via `S.mkNonce`, and signs returned ciphertexts. -/
@[expose] def groupOSCOREMultiSenderIntCtxtAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D (SID × N) => Option CT)
      (Option (NonceCipher.Forgery CT D (SID × N))) := do
  let ivKey ← ProbOracleComp.sample sampleIVKey
  let commonIV := toIV ivKey
  let (out, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN commonIV))
      A).run (true, [])
  if ok then
    match out with
    | none => return none
    | some f =>
      match S.mkNonce commonIV f.nonce.1 f.nonce.2 with
      | none => return none
      | some nonce => return some ⟨f.ct.ciphertext, f.ad, (f.nonce.1, nonce)⟩
  else
    return none

private theorem prefixBudgeted_multiSenderIntCtxtAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool) {q₁ : ℕ}
    {A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁
      (S.groupOSCOREMultiSenderIntCtxtAdapt toIV sampleIVKey sk validMsg validSID validN A) :=
  PrefixBudgeted.sample_bind sampleIVKey fun ivKey =>
    S.prefixBudgeted_groupProtectAdapt (outPfx := encQueryPrefix) (finPfx₂ := forgeryPrefix) sk
      (toIV ivKey) (·.nonce.1) (·.nonce.2) (·.ad)
      (fun q n st => st.1 && validMsg q.msg && validSID q.nonce.1 && validN n &&
        decide (q.nonce ∉ st.2))
      (fun q n => (⟨q.msg, q.ad, (q.nonce.1, n)⟩ : NonceCipher.EncQuery M D (SID × N)))
      (fun _ _ => rfl) (S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN
        (toIV ivKey)) (fun _ _ _ => rfl) _ (fun o ⟨ok, _⟩ => by
        cases ok with | false => exact ⟨none, rfl, fun _ h => by cases h⟩ | true =>
        cases o with | none => exact ⟨none, rfl, fun _ h => by cases h⟩ | some f =>
        cases hN : S.mkNonce (toIV ivKey) f.nonce.1 f.nonce.2 with
        | none => exact ⟨none, by simp [hN], fun _ h => by cases h⟩
        | some n => exact ⟨some ⟨f.ct.ciphertext, f.ad, (f.nonce.1, n)⟩, by simp [hN],
            fun _ => id⟩) hA (true, [])

private noncomputable def multiSenderIntCtxtSimpleOracle [DecidableEq SID]
    (sk : SID → SK) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (civ : N) (g : SID → K) :
    NonceCipher.EncQuery M D (SID × ℕ) →
      StateT (NonceCipher.IntCtxtState CT D (SID × ℕ)) PMF (Option (GroupOSCOREGroupPacket CT Sig))
  | q, st =>
    match S.mkNonce civ q.nonce.1 q.nonce.2 with
    | some nonce =>
      if st.ok && validMsg q.msg && validSID q.nonce.1 && validN nonce &&
          decide (q.nonce ∉ st.seen) then
        let ct := S.aead.encrypt (g q.nonce.1) q.msg q.ad nonce
        (S.counterSig.sign (sk q.nonce.1) (ct, q.ad, nonce)).eval.map fun sig =>
          (some ⟨ct, sig⟩, ⟨true, q.nonce :: st.seen, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else PMF.pure (none, ⟨false, st.seen, st.log⟩)
    | none => PMF.pure (none, ⟨false, st.seen, st.log⟩)

private theorem runWith_multiSenderIntCtxtToPRF_eq_simple [DecidableEq SID]
    (sk : SID → SK) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (civ : N) (f : Option SID → K)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN civ))
        A).run ⟨true, [], []⟩) =
      ProbOracleComp.runWith
        (S.multiSenderIntCtxtSimpleOracle sk validMsg validSID validN civ fun s => f (some s))
        A ⟨true, [], []⟩ := by
  have hrun := ProbOracleComp.runWith_run_interpret_map
    (S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN civ)
    (fun (q : Option SID) (_ : Unit) => PMF.pure (f q, ()))
    (S.multiSenderIntCtxtSimpleOracle sk validMsg validSID validN civ fun s => f (some s))
    id (fun _ => ()) (fun ⟨msg, ad, sid, piv⟩ st => by
      dsimp only [StateT.run, id_eq, multiSenderIntCtxtSimpleOracle,
        groupOSCOREMultiSenderIntCtxtToPRFHandler]
      cases hN : S.mkNonce civ sid piv with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some nonce =>
        dsimp only; split_ifs
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]) A ⟨true, [], []⟩
  dsimp only [id_eq] at hrun
  rw [← runWith_const_eq_interpret f _, hrun, PMF.map_comp]
  simp only [Function.comp_def, show (fun x : _ => x) = id from rfl, PMF.map_id]

private theorem eval_multiSenderIntCtxtToPRF_post [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (pk : SID → PK) (validSID : SID → Bool) (validN : N → Bool) (civ : N) (f : Option SID → K)
    (out : Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))
    (st : NonceCipher.IntCtxtState CT D (SID × ℕ)) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      (match out with
      | none => pure false
      | some f' =>
        match S.mkNonce civ f'.nonce.1 f'.nonce.2 with
        | none => pure false
        | some nonce =>
          if st.ok && validSID f'.nonce.1 && validN nonce &&
              decide (⟨f'.ct.ciphertext, f'.ad, f'.nonce⟩ ∉ st.log) &&
              S.counterSig.verify (pk f'.nonce.1) (f'.ct.ciphertext, f'.ad, nonce)
                f'.ct.counterSig then do
            let key ← OracleComp.query (Sum.inr (some f'.nonce.1))
            pure (S.aead.decrypt key f'.ct.ciphertext f'.ad nonce).isSome
          else pure false) =
      PMF.pure (match out with
        | none => false
        | some f' =>
          match S.mkNonce civ f'.nonce.1 f'.nonce.2 with
          | none => false
          | some nonce =>
            st.ok && validSID f'.nonce.1 && validN nonce &&
              decide (⟨f'.ct.ciphertext, f'.ad, f'.nonce⟩ ∉ st.log) &&
              (if S.counterSig.verify (pk f'.nonce.1) (f'.ct.ciphertext, f'.ad, nonce)
                  f'.ct.counterSig then
                S.aead.decrypt (f (some f'.nonce.1)) f'.ct.ciphertext f'.ad nonce
              else none).isSome) := by
  cases out with
  | none => exact OracleComp.interpret_pure _ _
  | some f' =>
    rcases f' with ⟨ct, ad, sid, piv⟩
    dsimp only
    cases hN : S.mkNonce civ sid piv with
    | none => exact OracleComp.interpret_pure _ _
    | some nonce =>
      by_cases hC : (st.ok && validSID sid && validN nonce &&
          decide (⟨ct.ciphertext, ad, (sid, piv)⟩ ∉ st.log) &&
          S.counterSig.verify (pk sid) (ct.ciphertext, ad, nonce) ct.counterSig) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        simp only [hC.1.1.1.1, hC.1.1.1.2, hC.1.1.2, decide_eq_true hC.1.2, hC.2, Bool.true_and,
          ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          OracleComp.interpret_pure, pmf_norm]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
        congr 1
        cases hv : S.counterSig.verify (pk sid) (ct.ciphertext, ad, nonce) ct.counterSig <;>
          simp_all

private theorem eval_multiSenderIntCtxtToPRF_real [Fintype MK] [Nonempty MK]
    [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (gid : GID) (F : MK → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, S.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, S.deriveSenderKey mk gid sid = F mk (some sid))
    (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    ProbComp.eval (PRF.realExperiment F
      (S.groupOSCOREMultiSenderIntCtxtToPRF toIV sk pk validMsg validSID validN A)) =
      ProbComp.eval (S.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ MK) gid sk pk
        validMsg validSID validN A) := by
  rw [S.eval_groupOSCOREMultiSenderIntCtxtExperiment, ProbComp.eval_uniform]
  dsimp only [groupOSCOREMultiSenderIntCtxtToPRF]
  refine S.eval_multiSenderToPRF_real_eq gid F toIV hIV hSK sk validSID validN
    (S.multiSenderIntCtxtSimpleOracle sk validMsg validSID validN)
    (S.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg validSID validN) (·.nonce.1) (·.nonce.2)
    (·.msg) (·.ad) (validMsg ·.msg) (·.ok) (·.seen) (fun q s c =>
      ⟨true, q.nonce :: s.seen, ⟨c, q.ad, q.nonce⟩ :: s.log⟩) (fun s => ⟨false, s.seen, s.log⟩)
    (fun _ _ ⟨_, _, _, _⟩ _ => rfl) (fun _ ⟨_, _, _, _⟩ _ => rfl) _ A ⟨true, [], []⟩ (fun mk =>
      S.runWith_multiSenderIntCtxtToPRF_eq_simple sk validMsg validSID validN _ (F mk) A) _ _ ?_
  rintro mk ⟨out, st⟩
  refine (S.eval_multiSenderIntCtxtToPRF_post pk validSID validN _ _ out st).trans (congrArg _ ?_)
  cases out with | none => rfl | some f =>
    simp only [groupOSCOREMultiSenderIntCtxtWins, groupDecrypt, hIV mk, hSK mk]
    cases S.mkNonce (toIV (F mk none)) f.nonce.1 f.nonce.2 <;> rfl

private theorem succProb_multiSenderIntCtxtToPRF_ideal_le_adapt
    [Fintype SID] [DecidableEq SID] [Fintype K] [Nonempty K]
    [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (toIV : K → N) {sampleIVKey : ProbComp K}
    (hSampleIV : ProbComp.eval sampleIVKey = PMF.uniformOfFintype K)
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      S.mkNonce civ sid piv₁ = some n → S.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))) :
    Game.succProbability (ProbComp.eval (PRF.idealExperiment
      (S.groupOSCOREMultiSenderIntCtxtToPRF toIV sk pk validMsg validSID validN A))) ≤
      Game.succProbability (ProbComp.eval
        ((extendNonceCipher (fun (g : SID → K) sid => g sid) S.aead).intCtxtExperiment
          (ProbComp.uniform (SID → K)) validMsg (validNoncePair validSID validN)
          (S.groupOSCOREMultiSenderIntCtxtAdapt toIV sampleIVKey sk validMsg validSID validN A)))
    := by
  rw [groupOSCOREMultiSenderIntCtxtToPRF, eval_optionPRF_ideal_eq_bind,
    NonceCipher.eval_intCtxtExperiment]
  simp only [groupOSCOREMultiSenderIntCtxtAdapt, OracleComp.interpret_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
    hSampleIV, PMF.map_bind, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun g _ =>
    Game.succProbability_bind_mono_on_support _ fun ivKey _ => ?_
  let repE (st : NonceCipher.IntCtxtState CT D (SID × ℕ)) :=
    NonceCipher.IntCtxtState.mk true
      (st.seen.filterMap fun sp => (S.mkNonce (toIV ivKey) sp.1 sp.2).map (sp.1, ·))
      (st.log.filterMap fun f =>
        (S.mkNonce (toIV ivKey) f.nonce.1 f.nonce.2).map fun n => ⟨f.ct, f.ad, (f.nonce.1, n)⟩)
  have hR := S.runWith_multiSenderAdapt_eq_simple sk (toIV ivKey) g (hNonceInj (toIV ivKey))
    (fun q => validMsg q.msg) validSID validN (·.nonce.1) (·.nonce.2) (·.msg) (·.ad)
    (fun q n => ⟨q.msg, q.ad, (q.nonce.1, n)⟩)
    (fun q st ct => ⟨true, q.nonce :: st.seen, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
    (fun st => ⟨false, st.seen, st.log⟩) (fun st => (st.ok, st.seen)) repE
    (S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN (toIV ivKey))
    ((extendNonceCipher (fun (f : SID → K) s => f s) S.aead).intCtxtOracle validMsg
      (validNoncePair validSID validN) g)
    (S.multiSenderIntCtxtSimpleOracle sk validMsg validSID validN (toIV ivKey) g)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ hN hV hS hVN hNM => by
      simp [NonceCipher.intCtxtOracle, validNoncePair, repE, hV, hS, hVN, hNM, hN])
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) A ⟨true, [], []⟩
  dsimp only [repE, List.filterMap_nil] at hR
  rw [S.runWith_multiSenderIntCtxtToPRF_eq_simple, hR, PMF.bind_map]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨out, st⟩ _ => ?_
  simp only [ProbOracleComp.query]
  refine (le_of_eq (congrArg Game.succProbability (S.eval_multiSenderIntCtxtToPRF_post pk validSID
    validN (toIV ivKey) (fun | none => ivKey | some s => g s) out st))).trans ?_
  rcases out with _ | ⟨ct, ad, sid, piv⟩
  · simp [ProbOracleComp.runWith_pure, pmf_norm]
  · cases hN : S.mkNonce (toIV ivKey) sid piv with
    | none => simp [hN, ProbOracleComp.runWith_pure, pmf_norm]
    | some nonce =>
      cases hok : st.ok with
      | false =>
        simp only [hN, Bool.false_and, Game.succProbability_pure_false, zero_le]
      | true =>
        simp only [Function.comp_def, hN, hok, ↓reduceIte, Bool.true_and,
          ProbOracleComp.runWith_pure, pmf_norm, NonceCipher.intCtxtWins_some, validNoncePair,
          extendNonceCipher_decrypt]
        refine succProb_pure_mono fun hWin => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hWin ⊢
        split_ifs at hWin
        · refine ⟨⟨⟨hWin.1.1.1, hWin.1.1.2⟩, fun hMem => hWin.1.2 ?_⟩, hWin.2⟩
          rcases List.mem_filterMap.mp hMem with ⟨⟨c', a', s', p'⟩, hpMem, hMap⟩
          rcases Option.map_eq_some_iff.mp hMap with ⟨n', hn', heq⟩
          simp only [NonceCipher.Forgery.mk.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          rwa [hNonceInj (toIV ivKey) s' p' piv n' hn' hN] at hpMem
        · cases hWin.2

/-- **Packet-Level Multi-Sender Group Mode INT-CTXT Reduction:** for any adaptive `q₁`-sender
`PrefixBudgeted` adversary interacting directly with `S.groupProtect` and `S.groupDecrypt`,
ciphertext integrity reduces to the joint PRF `F : MK → Option SID → K` (`deriveCommonIV` at
`none` via `toIV : K → N`, `deriveSenderKey` at `some sid`) plus `q₁` copies of single-user
`S.aead.intCtxtAdvantage`, provided `S.mkNonce` is injective in `piv`. Freshness is checked on
`(ciphertext, ad, (sid, piv))` (excluding `counterSig` malleability), `sk`/`pk` are fixed
caller-supplied maps rather than drawn from `S.counterSig.keyGen`, and the shared codomain `K`
with `toIV : K → N` restricts surjective `Common IV` instantiations to `|N| ≤ |K|` (`ivLen ≤ keyLen`
in `groupOSCOREByteScheme`). -/
theorem groupOSCORE_multiSender_intCtxt_adv_le
    [Fintype MK] [Nonempty MK] [Fintype SID] [DecidableEq SID]
    [Fintype K] [Nonempty K] [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (gid : GID) (F : MK → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, S.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, S.deriveSenderKey mk gid sid = F mk (some sid))
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      S.mkNonce civ sid piv₁ = some n → S.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ)))}
    (hA : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ A) :
    let B := S.groupOSCOREMultiSenderIntCtxtAdapt toIV sampleKey' sk validMsg validSID validN A
    (S.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ MK) gid sk pk
      validMsg validSID validN A).succProbability ≤
      PRF.advantage F
        (S.groupOSCOREMultiSenderIntCtxtToPRF toIV sk pk validMsg validSID validN A) +
      ∑ j ∈ Finset.range q₁,
        S.aead.intCtxtAdvantage sampleKey' validMsg validN
          (slotIntCtxtReduction S.aead validMsg validSID validN sampleKey' j B) := by
  intro B
  have hExt := intCtxtAdvantage_extendNonceCipher_le (fun (g : SID → K) sid => g sid) S.aead
    validMsg validSID validN hSample
    (S.prefixBudgeted_multiSenderIntCtxtAdapt toIV sampleKey' sk validMsg validSID validN hA)
  simp only [prf_advantage_eval_eq_zero, zero_add, NonceCipher.intCtxtAdvantage] at hExt
  rw [Experiment.succProbability,
    ← S.eval_multiSenderIntCtxtToPRF_real gid F toIV hIV hSK sk pk validMsg validSID validN A]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans <|
    (add_comm _ _).le.trans <| add_le_add le_rfl <|
      (S.succProb_multiSenderIntCtxtToPRF_ideal_le_adapt toIV hSample hNonceInj
        sk pk validMsg validSID validN A).trans hExt

end MultiSenderAEAD

/-! ## 3. Group Mode Insider Source Authentication -/

section GroupModeSourceAuth

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  [DecidableEq CT] [DecidableEq D] [DecidableEq N]
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- Oracle simulation handler mapping Group Mode protection queries `(msg, ad, piv)` to external
countersignature signing queries `(ct, ad, nonce)` using the insider-known group `mk`, returning
`none` whenever `S.mkNonce` rejects `piv`. -/
@[expose] def groupOSCOREProtectHandler (mk : MK) (gid : GID) (sid : SID)
    (query : M × D × ℕ) :
    ProbOracleComp (fun _ : CT × D × N => Sig) (Option (GroupOSCOREGroupPacket CT Sig)) := do
  let (msg, ad, piv) := query
  match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
  | none => return none
  | some nonce =>
    let key := S.deriveSenderKey mk gid sid
    let ct := S.aead.encrypt key msg ad nonce
    let sig ← ProbOracleComp.query (ct, ad, nonce)
    return some ⟨ct, sig⟩

/-- **Single-`(gid, sid)` Group Mode Insider Source-Authentication Experiment:** insider adversary
`A` knows `mk`, fixed `(gid, sid)`, and honest sender public key `pkS`, has adaptive access to
`S.groupProtect`, and wins iff it outputs `(piv*, ad*, pkt*)` accepted by `S.groupDecrypt` whose
`(piv*, ad*, pkt*.ciphertext)` triple was never produced by the oracle. (Single-`(gid, sid)` scope:
`groupProtect` signs `(ct, ad, nonce)` without embedding `(gid, sid)` directly.) -/
@[expose] def groupOSCOREGroupAuthExperiment (mk : MK) (gid : GID) (sid : SID)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => Option (GroupOSCOREGroupPacket CT Sig))
      (ℕ × D × GroupOSCOREGroupPacket CT Sig)) : Experiment := do
  let (pkS, skS) ← S.counterSig.keyGen
  let ((piv, ad, pkt), log) ← (A pkS).runLog
    (fun (msg, ad, piv) => S.groupProtect mk gid sid skS piv msg ad)
  let issued := log.filterMap fun ((_, ad', piv'), optPkt) =>
    optPkt.map fun pkt' => (piv', ad', pkt'.ciphertext)
  return (S.groupDecrypt mk gid sid pkS piv ad pkt).isSome &&
    decide ((piv, ad, pkt.ciphertext) ∉ issued)

/-- Explicit EUF-CMA countersignature forger `groupOSCOREToCounterSigForger` simulating Group Mode
with the insider-known `mk`. -/
@[expose] def groupOSCOREToCounterSigForger (mk : MK) (gid : GID) (sid : SID)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => Option (GroupOSCOREGroupPacket CT Sig))
      (ℕ × D × GroupOSCOREGroupPacket CT Sig)) :
    PK → ProbOracleComp (fun _ : CT × D × N => Sig) ((CT × D × N) × Sig) := fun pkS => do
  let (piv, ad, pkt) ← ProbOracleComp.simulate (S.groupOSCOREProtectHandler mk gid sid) (A pkS)
  let commonIV := S.deriveCommonIV mk gid
  let nonce := (S.mkNonce commonIV sid piv).getD commonIV
  return ((pkt.ciphertext, ad, nonce), pkt.counterSig)

omit [DecidableEq CT] [DecidableEq D] [DecidableEq N] in
private theorem runWith_groupProtect_eq_runWith_simulate {α : Type} [Inhabited Sig]
    (mk : MK) (gid : GID) (sid : SID) (skS : SK)
    (prog : ProbOracleComp (fun _ : M × D × ℕ => Option (GroupOSCOREGroupPacket CT Sig)) α)
    (log₁ : List ((M × D × ℕ) × Option (GroupOSCOREGroupPacket CT Sig)))
    (log₂ : List ((CT × D × N) × Sig))
    (hLog : (log₁.filterMap fun ((_, ad', piv'), optPkt) =>
        (S.mkNonce (S.deriveCommonIV mk gid) sid piv').bind fun nonce =>
          optPkt.map fun pkt' => (pkt'.ciphertext, ad', nonce)) = log₂.map Prod.fst) :
    (ProbOracleComp.runWith
      (fun (q : M × D × ℕ) log =>
        let (msg, ad, piv) := q
        (S.groupProtect mk gid sid skS piv msg ad).eval.map fun r => (r, log ++ [(q, r)]))
      prog log₁).map (fun (a, l) =>
        (a, l.filterMap fun ((_, ad', piv'), optPkt) =>
          (S.mkNonce (S.deriveCommonIV mk gid) sid piv').bind fun nonce =>
            optPkt.map fun pkt' => (pkt'.ciphertext, ad', nonce))) =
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
    exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r log₁ log₂ hLog
  | query_bind q cont ih =>
    rcases q with ⟨msg, ad, piv⟩
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      groupOSCOREProtectHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.map_bind, pmf_norm]
    cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | none =>
      have hG : S.groupProtect mk gid sid skS piv msg ad = pure none := by simp [groupProtect, hN]
      rw [hG]
      simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_bind]
      exact ih none _ _ (by simp only [List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, hN, Option.bind_none, List.append_nil, hLog])
    | some nonce =>
      let ct := S.aead.encrypt (S.deriveSenderKey mk gid sid) msg ad nonce
      have hG : S.groupProtect mk gid sid skS piv msg ad =
          (S.counterSig.sign skS (ct, ad, nonce) >>= fun sig => pure (some ⟨ct, sig⟩)) := by
        simp [groupProtect, hN, ct]
      have hL : ProbOracleComp.logOracle (Signer.ofSign S.counterSig.sign skS) (ct, ad, nonce)
          log₂ = (fun sig => (sig, log₂ ++ [((ct, ad, nonce), sig)])) <$>
            S.counterSig.sign skS (ct, ad, nonce) := rfl
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rw [hG, hL]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
        ProbOracleComp.runWith_pure, PMF.bind_map, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun sig _ => ih (some ⟨ct, sig⟩) _ _ ?_
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.map_append,
        List.map_cons, List.map_nil, hN, Option.bind_some, Option.map_some, hLog]

/-- **Single-`(gid, sid)` Group Mode Insider Source Authentication Reduction:** against any
adaptive insider group member holding the group `Master Key` `mk`, forging a fresh accepted Group
Mode packet `(piv*, ad*, pkt*)` reduces directly to EUF-CMA of `S.counterSig`, provided `S.mkNonce`
is injective in `piv` at `(S.deriveCommonIV mk gid, sid)`. -/
theorem groupOSCORE_groupMode_sourceAuth_adv_le [Inhabited Sig]
    (mk : MK) (gid : GID) (sid : SID)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (A : PK → ProbOracleComp (fun _ : M × D × ℕ => Option (GroupOSCOREGroupPacket CT Sig))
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
  let proj : List ((M × D × ℕ) × Option (GroupOSCOREGroupPacket CT Sig)) → List (CT × D × N) :=
    fun l => l.filterMap fun ((_, ad', piv'), optPkt) =>
      (S.mkNonce (S.deriveCommonIV mk gid) sid piv').bind fun nonce =>
        optPkt.map fun pkt' => (pkt'.ciphertext, ad', nonce)
  have hStep : Game.succProbability ((ProbOracleComp.runWith (fun (q : M × D × ℕ) log =>
        (S.groupProtect mk gid sid keys.2 q.2.2 q.1 q.2.1).eval.map fun r => (r, log ++ [(q, r)]))
        (A keys.1) []).bind fun ((piv, ad, pkt), log) =>
      PMF.pure ((S.groupDecrypt mk gid sid keys.1 piv ad pkt).isSome &&
        decide ((piv, ad, pkt.ciphertext) ∉ log.filterMap fun ((_, ad', piv'), optPkt) =>
          optPkt.map fun pkt' => (piv', ad', pkt'.ciphertext)))) ≤
      Game.succProbability (((ProbOracleComp.runWith (fun (q : M × D × ℕ) log =>
        (S.groupProtect mk gid sid keys.2 q.2.2 q.1 q.2.1).eval.map fun r => (r, log ++ [(q, r)]))
        (A keys.1) []).map fun (a, l) => (a, proj l)).bind fun y =>
        PMF.pure (S.counterSig.verify keys.1 (y.1.2.2.ciphertext, y.1.2.1,
            (S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1).getD (S.deriveCommonIV mk gid))
            y.1.2.2.counterSig &&
          decide ((y.1.2.2.ciphertext, y.1.2.1,
            (S.mkNonce (S.deriveCommonIV mk gid) sid y.1.1).getD (S.deriveCommonIV mk gid)) ∉
              y.2))) := by
    rw [PMF.bind_map]
    refine Game.succProbability_bind_mono_on_support _ fun ⟨⟨piv, ad, pkt⟩, log⟩ _ => ?_
    simp only [groupDecrypt, Function.comp_def]
    cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Game.succProbability_pure_false]
      exact zero_le
    | some nonce =>
      by_cases hv : S.counterSig.verify keys.1 (pkt.ciphertext, ad, nonce) pkt.counterSig = true
      · by_cases hF : (piv, ad, pkt.ciphertext) ∉ log.filterMap fun ((_, ad', piv'), optPkt) =>
            optPkt.map fun pkt' => (piv', ad', pkt'.ciphertext)
        · have hF' : (pkt.ciphertext, ad, nonce) ∉ proj log := fun hmem => by
            rcases List.mem_filterMap.mp hmem with ⟨⟨⟨_, ad', piv'⟩, optPkt⟩, hlog, hbind⟩
            rcases Option.bind_eq_some_iff.mp hbind with ⟨nonce', hN', hmap⟩
            rcases Option.map_eq_some_iff.mp hmap with ⟨pkt', hopt, heq⟩
            rcases Prod.mk.inj heq with ⟨hct, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨had, hnonce⟩
            cases had
            cases hnonce
            have hp : piv' = piv := hNonceInj piv' piv nonce hN' hN
            exact hF (List.mem_filterMap.mpr
              ⟨((_, ad, piv'), optPkt), hlog, by simp only [hopt, Option.map_some, hct, hp]⟩)
          simp only [hv, ↓reduceIte, decide_eq_true hF, Option.getD_some, decide_eq_true hF',
            Bool.and_true]
          exact succProb_pure_mono fun _ => rfl
        · simp only [decide_eq_false hF, Bool.and_false, Game.succProbability_pure_false]
          exact zero_le
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_and,
          Option.getD_some, le_refl]
  refine hStep.trans (le_of_eq ?_)
  dsimp only [proj]
  rw [hSim, PMF.bind_map]
  rfl

end GroupModeSourceAuth

/-! ## 4. Packet-Level Insider-Secure Pairwise Mode Confidentiality & Integrity -/

section PairwiseModeInsider

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [DecidableEq N]
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- Stateful packet-level Pairwise Mode CPA oracle invoking `S.pairwiseEncrypt` on `(pair, ad,
piv)`. -/
@[expose] def groupOSCOREPairwiseCPAOracle
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (skS : ZMod q) (pkR : G)
    (valid : M → M → Bool) (validN : N → Bool) (b : Bool)
    (query : MessagePair M × D × ℕ) : StateT (Bool × List ℕ) ProbComp (Option CT)
  | (ok, seen) =>
    let (pair, ad, piv) := query
    match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validN nonce && decide (piv ∉ seen) then
        pure (S.pairwiseEncrypt mk gid sid credS credR skS pkR piv (pair.select b) ad,
          (true, piv :: seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- **Packet-Level Pairwise Mode Insider IND-CPA Experiment:** insider group member knows
`(mk, gid, sid, credS, credR)` (hence knows `Sender Key` and `Common IV`), receives the honest
static DH public keys `(a • g, b • g)`, and interacts with a left-or-right oracle calling
`S.pairwiseEncrypt` on `piv : ℕ`. -/
@[expose] noncomputable def groupOSCOREPairwiseInsiderCPAExperiment
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool)
    (bit : Bool) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.groupOSCOREPairwiseCPAOracle mk gid sid credS credR a (b • S.g) valid validN bit))
      (A (a • S.g) (b • S.g))).run (true, [])
  return (ok && guess)

/-- Stateful handler mapping Pairwise Mode `piv` CPA queries to single-user AEAD `nonce` CPA
queries. -/
@[expose] def groupOSCOREPairwiseCPAAdaptHandler
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (query : MessagePair M × D × ℕ) :
    StateT (Bool × List ℕ)
      (ProbOracleComp (fun _ : MessagePair M × D × N => Option CT)) (Option CT)
  | (ok, seen) =>
    let (pair, ad, piv) := query
    match S.mkNonce commonIV sid piv with
    | some nonce =>
      if ok && valid pair.msg₀ pair.msg₁ && validN nonce && decide (piv ∉ seen) then do
        let optCt ← ProbOracleComp.query (spec := fun _ : MessagePair M × D × N => Option CT)
          (pair, ad, nonce)
        pure (optCt, (true, piv :: seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- Pairwise Mode `piv`-to-`nonce` CPA adversary adapter (`groupOSCOREPairwiseCPAAdapt`). -/
@[expose] def groupOSCOREPairwiseCPAAdapt
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool)
    (pkS pkR : G) :
    ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool := do
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN))
      (A pkS pkR)).run (true, [])
  return (ok && guess)

/-- Pairwise Mode IND-CPA static-static DDH distinguisher (`groupOSCOREPairwiseCPAToDDH`). -/
@[expose] noncomputable def groupOSCOREPairwiseCPAToDDH
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool)
    (bit : Bool) (pkS pkR dhShared : G) : Experiment :=
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR dhShared gid sid
  S.aead.cpaExperiment (pure pwKey) valid validN
    (S.groupOSCOREPairwiseCPAAdapt (S.deriveCommonIV mk gid) sid valid validN A pkS pkR) bit

/-- Pairwise Mode IND-CPA KDF distinguisher (`groupOSCOREPairwiseCPAToKDF`). -/
@[expose] noncomputable def groupOSCOREPairwiseCPAToKDF
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool)
    (bit : Bool) (pks : G × G) (pwKey : K) : Experiment :=
  S.aead.cpaExperiment (pure pwKey) valid validN
    (S.groupOSCOREPairwiseCPAAdapt commonIV sid valid validN A pks.1 pks.2) bit

/-- Pairwise Mode IND-CPA single-user AEAD adversary (`groupOSCOREPairwiseCPAToAEAD`). -/
@[expose] def groupOSCOREPairwiseCPAToAEAD (sampleExp : ProbComp (ZMod q))
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × N => Option CT) Bool := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  S.groupOSCOREPairwiseCPAAdapt commonIV sid valid validN A (a • S.g) (b • S.g)

omit [NeZero q] [Fintype K] [Nonempty K] [DecidableEq N] in
private theorem runWith_pairwiseAdapt_eq_aead {Q Q' St₁ St₂ Out : Type}
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (a b : ZMod q)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (validQ : Q → Bool) (validN : N → Bool)
    (getPiv : Q → ℕ) (getM : Q → M) (getAD : Q → D) (mapQ : Q → N → Q')
    (okSt₁ : Q → St₁ → CT → St₁) (failSt₁ : St₁ → St₁)
    (repA : St₁ → Bool × List ℕ) (repE : St₁ → St₂)
    (adaptH : Q → StateT (Bool × List ℕ) (ProbOracleComp fun _ : Q' => Option CT) (Option CT))
    (innerO : Q' → StateT St₂ ProbComp (Option CT))
    (outerO : Q → StateT St₁ ProbComp (Option CT))
    (hAdapt : ∀ q st, adaptH q (repA st) =
      match S.mkNonce (S.deriveCommonIV mk gid) sid (getPiv q) with
      | some nonce =>
        if (repA st).1 && validQ q && validN nonce && decide (getPiv q ∉ (repA st).2) then do
          let optCt ← ProbOracleComp.query (mapQ q nonce)
          pure (optCt, (true, getPiv q :: (repA st).2))
        else pure (none, (false, (repA st).2))
      | none => pure (none, (false, (repA st).2)))
    (hOuter : ∀ q st, outerO q st =
      match S.mkNonce (S.deriveCommonIV mk gid) sid (getPiv q) with
      | some nonce =>
        if (repA st).1 && validQ q && validN nonce && decide (getPiv q ∉ (repA st).2) then
          let c := S.aead.encrypt (S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
            ((a * b) • S.g) gid sid) (getM q) (getAD q) nonce
          pure (some c, okSt₁ q st c)
        else pure (none, failSt₁ st)
      | none => pure (none, failSt₁ st))
    (hInner : ∀ q st nonce, S.mkNonce (S.deriveCommonIV mk gid) sid (getPiv q) = some nonce →
      validQ q = true → validN nonce = true →
      nonce ∉ (repA st).2.filterMap (S.mkNonce (S.deriveCommonIV mk gid) sid) →
      let pwKey := S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
        ((a * b) • S.g) gid sid
      let c := S.aead.encrypt pwKey (getM q) (getAD q) nonce
      innerO (mapQ q nonce) (repE st) = pure (some c, repE (okSt₁ q st c)))
    (hRepAOk : ∀ q st c, repA (okSt₁ q st c) = (true, getPiv q :: (repA st).2))
    (hRepAFail : ∀ st, repA (failSt₁ st) = (false, (repA st).2))
    (hRepEFail : ∀ st, repE (failSt₁ st) = repE st)
    (A : ProbOracleComp (fun _ : Q => Option CT) Out) (st₀ : St₁) :
    ProbOracleComp.runWith (fun q st => ProbComp.eval (innerO q st))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          adaptH)
        A).run (repA st₀)) (repE st₀) =
    (ProbOracleComp.runWith (fun q st => ProbComp.eval (outerO q st)) A st₀).map
      fun (a, st) => ((a, repA st), repE st) := by
  refine ProbOracleComp.runWith_run_interpret_map adaptH (fun q st => ProbComp.eval (innerO q st))
    (fun q st => ProbComp.eval (outerO q st)) repA repE (fun q st => ?_) A st₀
  dsimp only [StateT.run]
  rw [hAdapt, hOuter]
  cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid (getPiv q) with
  | none => simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_map, hRepAFail,
      hRepEFail]
  | some nonce =>
    dsimp only
    split_ifs with hG
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
      have hNM := (mem_filterMap_iff_of_inj hNonceInj (repA st).2 hN).not.mpr hG.2
      simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        hInner q st nonce hN hG.1.1.2 hG.1.2 hNM, ProbOracleComp.runWith_pure, pmf_norm,
        PMF.pure_map, hRepAOk]
    · simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_map, hRepAFail,
        hRepEFail]

omit [NeZero q] [Fintype K] [Nonempty K] in
private theorem eval_pairwiseCPAOracle_eq_aead
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (a b : ZMod q)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool) :
    (ProbOracleComp.runWith
      (fun q st => ProbComp.eval
        (S.groupOSCOREPairwiseCPAOracle mk gid sid credS credR a (b • S.g) valid validN bit q st))
      (A (a • S.g) (b • S.g)) (true, [])).map (fun (guess, ok, _) => ok && guess) =
    ProbComp.eval (S.aead.cpaExperiment
      (pure (S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
        ((a * b) • S.g) gid sid))
      valid validN
      (S.groupOSCOREPairwiseCPAAdapt (S.deriveCommonIV mk gid) sid valid validN A
        (a • S.g) (b • S.g)) bit) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp only [groupOSCOREPairwiseCPAAdapt, ProbComp.eval_pure, PMF.pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, pmf_norm]
  let repE : Bool × List ℕ → Bool × List N :=
    fun (_, seen) => (true, seen.filterMap (S.mkNonce (S.deriveCommonIV mk gid) sid))
  have hrun := S.runWith_pairwiseAdapt_eq_aead mk gid sid credS credR a b hNonceInj
    (fun q => valid q.1.msg₀ q.1.msg₁) validN (·.2.2) (·.1.select bit) (·.2.1)
    (fun q n => (q.1, q.2.1, n)) (fun q st _ => (true, q.2.2 :: st.2)) (fun st => (false, st.2))
    id repE (S.groupOSCOREPairwiseCPAAdaptHandler (S.deriveCommonIV mk gid) sid valid validN)
    (S.aead.cpaOracle valid validN (S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
      ((a * b) • S.g) gid sid) bit)
    (S.groupOSCOREPairwiseCPAOracle mk gid sid credS credR a (b • S.g) valid validN bit)
    (fun ⟨_, _, _⟩ ⟨_, _⟩ => rfl)
    (fun ⟨_, _, _⟩ ⟨_, _⟩ => by
      dsimp only [groupOSCOREPairwiseCPAOracle, id_eq]
      cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid _ <;>
        simp [pairwiseEncrypt, hN, smul_smul])
    (fun _ _ _ hN hV hVN hNM => by
      dsimp only [id_eq] at hNM
      simp only [NonceCipher.cpaOracle, repE, hV, hVN, decide_eq_true hNM, Bool.true_and,
        ↓reduceIte, List.filterMap_cons, hN])
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (A (a • S.g) (b • S.g)) (true, [])
  dsimp only [id_eq, repE, List.filterMap_nil] at hrun
  rw [hrun, PMF.bind_map, PMF.map]
  simp only [Function.comp_def, Bool.true_and]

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
    simpa only [pmf_norm] using
      Game.advantage_bind_le_of_closeTo (closeTo_pair_uniform sampleExp hExp)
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
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool)
    (bit : Bool) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    Game.advantage
      (ProbComp.eval (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR
        valid validN A bit))
      (ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp (S.deriveCommonIV mk gid) sid valid validN A)
        bit)) ≤
      ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A bit) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF
          (S.deriveCommonIV mk gid) sid valid validN A bit pks k)) +
      2 * δ := by
  have hExpEq : ProbComp.eval (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR
      valid validN A bit) =
      ProbComp.eval (do
        let a ← $ᵗ ZMod q
        let b ← $ᵗ ZMod q
        S.aead.cpaExperiment
          (pure (S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
            ((a * b) • S.g) gid sid))
          valid validN
          (S.groupOSCOREPairwiseCPAAdapt (S.deriveCommonIV mk gid) sid valid validN A
            (a • S.g) (b • S.g)) bit) := by
    simp only [groupOSCOREPairwiseInsiderCPAExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith]
    peel_binds a b
    simpa only [PMF.map, Function.comp_def] using
      S.eval_pairwiseCPAOracle_eq_aead mk gid sid credS credR a b hNonceInj
        valid validN bit A
  rw [hExpEq]
  exact S.pairwise_ddh_kdf_closeTo_hop sampleExp hExp mk gid sid credS credR
    (fun pkS pkR pwKey => S.aead.cpaExperiment (pure pwKey) valid validN
      (S.groupOSCOREPairwiseCPAAdapt (S.deriveCommonIV mk gid) sid valid validN A pkS pkR) bit)
    (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp (S.deriveCommonIV mk gid) sid valid validN A) bit)
    (by
      simp only [NonceCipher.eval_cpaExperiment, groupOSCOREPairwiseCPAToAEAD,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      peel_binds a b k
      rfl)

/-- **Packet-Level Insider-Secure Pairwise Mode IND-CPA Reduction:** even when an insider group
member knows `mk`, `Common IV`, and the sender's Group Mode `Sender Key`, Pairwise Mode
confidentiality (over `S.pairwiseEncrypt`) reduces under `mkNonce` injectivity to static-static
`ddhAdvantage`, `KeyDerivation.advantage` on `derivePairwiseKey`, and single-user
`S.aead.cpaAdvantage` (plus `4 * δ`). -/
theorem groupOSCORE_pairwiseMode_insider_cpa_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (valid : M → M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : MessagePair M × D × ℕ => Option CT) Bool) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    let civ := S.deriveCommonIV mk gid
    Experiment.advantage
      (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR valid validN A false)
      (S.groupOSCOREPairwiseInsiderCPAExperiment mk gid sid credS credR valid validN A true) ≤
      (ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A false) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF civ sid valid validN A false
          pks k)) +
      2 * δ) +
      S.aead.cpaAdvantage (ProbComp.uniform K) valid validN
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp civ sid valid validN A) +
      (ddhAdvantage q S.g
        (S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN A true) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseCPAToKDF civ sid valid validN A true
          pks k)) +
      2 * δ) := by
  intro src baseKey civ
  game_trans [
    ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp civ sid valid validN A) false),
    ProbComp.eval (S.aead.cpaExperiment (ProbComp.uniform K) valid validN
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp civ sid valid validN A) true)]
    using [
      S.pairwiseCPA_to_singleUser_adv_le sampleExp hExp mk gid sid credS credR hNonceInj
        valid validN A false,
      le_rfl,
      S.pairwiseCPA_to_singleUser_adv_le sampleExp hExp mk gid sid credS credR hNonceInj
        valid validN A true]
  exact le_rfl

/-- Stateful packet-level Pairwise Mode INT-CTXT oracle invoking `S.pairwiseEncrypt` on `piv`. -/
@[expose] def groupOSCOREPairwiseIntCtxtOracle
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (skS : ZMod q) (pkR : G)
    (validMsg : M → Bool) (validN : N → Bool)
    (q : NonceCipher.EncQuery M D ℕ) :
    StateT (NonceCipher.IntCtxtState CT D ℕ) ProbComp (Option CT)
  | st =>
    match S.mkNonce (S.deriveCommonIV mk gid) sid q.nonce with
    | some nonce =>
      if st.ok && validMsg q.msg && validN nonce && decide (q.nonce ∉ st.seen) then
        match S.pairwiseEncrypt mk gid sid credS credR skS pkR q.nonce q.msg q.ad with
        | some c => pure (some c, ⟨true, q.nonce :: st.seen, ⟨c, q.ad, q.nonce⟩ :: st.log⟩)
        | none => pure (none, ⟨false, st.seen, st.log⟩)
      else
        pure (none, ⟨false, st.seen, st.log⟩)
    | none =>
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Winning predicate for packet-level Pairwise Mode INT-CTXT invoking `S.pairwiseDecrypt`. -/
@[expose] def groupOSCOREPairwiseIntCtxtWins [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (pkS : G) (skR : ZMod q)
    (validN : N → Bool) (opt : Option (NonceCipher.Forgery CT D ℕ))
    (st : NonceCipher.IntCtxtState CT D ℕ) : Bool :=
  match opt with
  | none => false
  | some f =>
    match S.mkNonce (S.deriveCommonIV mk gid) sid f.nonce with
    | some nonce =>
      st.ok && validN nonce && decide (f ∉ st.log) &&
        (S.pairwiseDecrypt mk gid sid credS credR pkS skR f.nonce f.ct f.ad).isSome
    | none => false

/-- **Packet-Level Pairwise Mode Insider INT-CTXT Experiment:** insider knows
`(mk, gid, sid, credS, credR)` and receives `(a • g, b • g)`, interacting with `S.pairwiseEncrypt`
and trying to forge a fresh ciphertext accepted by `S.pairwiseDecrypt`. -/
@[expose] noncomputable def groupOSCOREPairwiseInsiderIntCtxtExperiment
    [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ))) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.groupOSCOREPairwiseIntCtxtOracle mk gid sid credS credR a (b • S.g)
          validMsg validN))
      (A (a • S.g) (b • S.g))).run ⟨true, [], []⟩
  return S.groupOSCOREPairwiseIntCtxtWins mk gid sid credS credR (a • S.g) b validN out st

/-- Stateful handler mapping Pairwise Mode `piv` INT-CTXT queries to single-user AEAD `nonce`
queries. -/
@[expose] def groupOSCOREPairwiseIntCtxtAdaptHandler
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (q : NonceCipher.EncQuery M D ℕ) :
    StateT (Bool × List ℕ)
      (ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)) (Option CT)
  | (ok, seen) =>
    match S.mkNonce commonIV sid q.nonce with
    | some nonce =>
      if ok && validMsg q.msg && validN nonce && decide (q.nonce ∉ seen) then do
        let optCt ← ProbOracleComp.query (spec := fun _ : NonceCipher.EncQuery M D N => Option CT)
          ⟨q.msg, q.ad, nonce⟩
        pure (optCt, (true, q.nonce :: seen))
      else
        pure (none, (false, seen))
    | none =>
      pure (none, (false, seen))

/-- Pairwise Mode `piv`-to-`nonce` INT-CTXT adversary adapter (`groupOSCOREPairwiseIntCtxtAdapt`).
-/
@[expose] def groupOSCOREPairwiseIntCtxtAdapt
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ)))
    (pkS pkR : G) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N)) := do
  let (out, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN))
      (A pkS pkR)).run (true, [])
  if ok then
    match out with
    | none => return none
    | some f =>
      match S.mkNonce commonIV sid f.nonce with
      | none => return none
      | some nonce => return some ⟨f.ct, f.ad, nonce⟩
  else
    return none

/-- Pairwise Mode INT-CTXT DDH distinguisher (`groupOSCOREPairwiseIntCtxtToDDH`). -/
@[expose] noncomputable def groupOSCOREPairwiseIntCtxtToDDH [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ)))
    (pkS pkR dhShared : G) : Experiment :=
  let baseKey := S.deriveSenderKey mk gid sid
  let pwKey := S.derivePairwiseKey baseKey credS credR dhShared gid sid
  S.aead.intCtxtExperiment (pure pwKey) validMsg validN
    (S.groupOSCOREPairwiseIntCtxtAdapt (S.deriveCommonIV mk gid) sid validMsg validN A pkS pkR)

/-- Pairwise Mode INT-CTXT KDF distinguisher (`groupOSCOREPairwiseIntCtxtToKDF`). -/
@[expose] noncomputable def groupOSCOREPairwiseIntCtxtToKDF [DecidableEq CT] [DecidableEq D]
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ)))
    (pks : G × G) (pwKey : K) : Experiment :=
  S.aead.intCtxtExperiment (pure pwKey) validMsg validN
    (S.groupOSCOREPairwiseIntCtxtAdapt commonIV sid validMsg validN A pks.1 pks.2)

/-- Pairwise Mode INT-CTXT single-user AEAD adversary (`groupOSCOREPairwiseIntCtxtToAEAD`). -/
@[expose] def groupOSCOREPairwiseIntCtxtToAEAD (sampleExp : ProbComp (ZMod q))
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option CT)
      (Option (NonceCipher.Forgery CT D N)) := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  S.groupOSCOREPairwiseIntCtxtAdapt commonIV sid validMsg validN A (a • S.g) (b • S.g)

omit [NeZero q] [Fintype K] [Nonempty K] in
private theorem eval_pairwiseIntCtxtOracle_eq_aead [DecidableEq CT] [DecidableEq D]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred) (a b : ZMod q)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ))) :
    (ProbOracleComp.runWith
      (fun q st => ProbComp.eval
        (S.groupOSCOREPairwiseIntCtxtOracle mk gid sid credS credR a (b • S.g)
          validMsg validN q st))
      (A (a • S.g) (b • S.g)) ⟨true, [], []⟩).map (fun (out, st) =>
        S.groupOSCOREPairwiseIntCtxtWins mk gid sid credS credR (a • S.g) b validN out st) =
    ProbComp.eval (S.aead.intCtxtExperiment
      (pure (S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR
        ((a * b) • S.g) gid sid))
      validMsg validN
      (S.groupOSCOREPairwiseIntCtxtAdapt (S.deriveCommonIV mk gid) sid validMsg validN A
        (a • S.g) (b • S.g))) := by
  rw [NonceCipher.eval_intCtxtExperiment]
  simp only [groupOSCOREPairwiseIntCtxtAdapt, ProbComp.eval_pure, PMF.pure_bind,
    ProbOracleComp.runWith_bind, PMF.map_bind, pmf_norm]
  let repE (st : NonceCipher.IntCtxtState CT D ℕ) : NonceCipher.IntCtxtState CT D N :=
    ⟨true, st.seen.filterMap (S.mkNonce (S.deriveCommonIV mk gid) sid),
      st.log.filterMap fun f =>
        (S.mkNonce (S.deriveCommonIV mk gid) sid f.nonce).map fun n => ⟨f.ct, f.ad, n⟩⟩
  have hrun := S.runWith_pairwiseAdapt_eq_aead mk gid sid credS credR a b hNonceInj
    (fun q => validMsg q.msg) validN (·.nonce) (·.msg) (·.ad) (fun q n => ⟨q.msg, q.ad, n⟩)
    (fun q st c => ⟨true, q.nonce :: st.seen, ⟨c, q.ad, q.nonce⟩ :: st.log⟩)
    (fun st => ⟨false, st.seen, st.log⟩) (fun st => (st.ok, st.seen)) repE
    (S.groupOSCOREPairwiseIntCtxtAdaptHandler (S.deriveCommonIV mk gid) sid validMsg validN)
    (S.aead.intCtxtOracle validMsg validN (S.derivePairwiseKey (S.deriveSenderKey mk gid sid)
      credS credR ((a * b) • S.g) gid sid))
    (S.groupOSCOREPairwiseIntCtxtOracle mk gid sid credS credR a (b • S.g) validMsg validN)
    (fun _ _ => rfl)
    (fun _ _ => by
      dsimp only [groupOSCOREPairwiseIntCtxtOracle]
      cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid _ <;>
        simp [pairwiseEncrypt, hN, smul_smul])
    (fun _ _ _ hN hV hVN hNM => by
      simp only [NonceCipher.intCtxtOracle, repE, hV, hVN, decide_eq_true hNM, Bool.true_and,
        ↓reduceIte, List.filterMap_cons, hN, Option.map_some])
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (A (a • S.g) (b • S.g)) ⟨true, [], []⟩
  dsimp only [repE, List.filterMap_nil] at hrun
  rw [hrun, PMF.bind_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_
  rcases out with _ | ⟨ct, ad, piv⟩
  · simp [groupOSCOREPairwiseIntCtxtWins, ProbOracleComp.runWith_pure, pmf_norm]
  · cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid piv with
    | none => simp [groupOSCOREPairwiseIntCtxtWins, hN, ProbOracleComp.runWith_pure, pmf_norm]
    | some nonce =>
      have hFresh := mem_filterMap_iff_of_inj
        (f := fun f : NonceCipher.Forgery CT D ℕ =>
          (S.mkNonce (S.deriveCommonIV mk gid) sid f.nonce).map fun n =>
            (⟨f.ct, f.ad, n⟩ : NonceCipher.Forgery CT D N))
        (fun ⟨c₁, a₁, p₁⟩ ⟨c₂, a₂, p₂⟩ ⟨c, a, n⟩ h₁ h₂ => by
          rcases Option.map_eq_some_iff.mp h₁ with ⟨n₁, hn₁, he₁⟩
          rcases Option.map_eq_some_iff.mp h₂ with ⟨n₂, hn₂, he₂⟩
          simp only [NonceCipher.Forgery.mk.injEq] at he₁ he₂
          rcases he₁ with ⟨rfl, rfl, rfl⟩
          rcases he₂ with ⟨rfl, rfl, rfl⟩
          rw [hNonceInj p₁ p₂ n₂ hn₁ hn₂])
        st.log (a := ⟨ct, ad, piv⟩) (b := ⟨ct, ad, nonce⟩) (by simp only [hN, Option.map_some])
      cases hok : st.ok <;> simp only [groupOSCOREPairwiseIntCtxtWins, pairwiseDecrypt, hN, hok,
        smul_smul, mul_comm b a, Function.comp_def, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        Bool.false_and, ProbOracleComp.runWith_pure, PMF.pure_map, NonceCipher.intCtxtWins_some,
        NonceCipher.intCtxtWins_none, hFresh, Option.bind_some]

/-- **Packet-Level Insider-Secure Pairwise Mode INT-CTXT Reduction:** even against an insider
holding `mk` and all Group Mode keys, forging a Pairwise Mode ciphertext accepted by
`S.pairwiseDecrypt` reduces under `mkNonce` injectivity to static-static `ddhAdvantage`,
`KeyDerivation.advantage`, and single-user `S.aead.intCtxtAdvantage` (plus `2 * δ`). -/
theorem groupOSCORE_pairwiseMode_insider_intCtxt_adv_le [DecidableEq CT] [DecidableEq D]
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (hNonceInj : ∀ piv₁ piv₂ n,
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₁ = some n →
      S.mkNonce (S.deriveCommonIV mk gid) sid piv₂ = some n → piv₁ = piv₂)
    (validMsg : M → Bool) (validN : N → Bool)
    (A : G → G → ProbOracleComp (fun _ : NonceCipher.EncQuery M D ℕ => Option CT)
      (Option (NonceCipher.Forgery CT D ℕ))) :
    let src := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (a • S.g, b • S.g, c • S.g)
    let baseKey := S.deriveSenderKey mk gid sid
    let civ := S.deriveCommonIV mk gid
    (S.groupOSCOREPairwiseInsiderIntCtxtExperiment mk gid sid credS credR validMsg validN
      A).succProbability ≤
      ddhAdvantage q S.g
        (S.groupOSCOREPairwiseIntCtxtToDDH mk gid sid credS credR validMsg validN A) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => S.derivePairwiseKey baseKey credS credR dh gid sid)
        (PMF.uniformOfFintype K)
        (fun pks k => ProbComp.eval (S.groupOSCOREPairwiseIntCtxtToKDF civ sid validMsg validN A
          pks k)) +
      2 * δ +
      S.aead.intCtxtAdvantage (ProbComp.uniform K) validMsg validN
        (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp civ sid validMsg validN A) := by
  intro src baseKey civ
  have hAdv := S.pairwise_ddh_kdf_closeTo_hop sampleExp hExp mk gid sid credS credR
    (fun pkS pkR pwKey => S.aead.intCtxtExperiment (pure pwKey) validMsg validN
      (S.groupOSCOREPairwiseIntCtxtAdapt civ sid validMsg validN A pkS pkR))
    (S.aead.intCtxtExperiment (ProbComp.uniform K) validMsg validN
      (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp civ sid validMsg validN A)) (by
      simp only [NonceCipher.eval_intCtxtExperiment, groupOSCOREPairwiseIntCtxtToAEAD,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      peel_binds a b k
      rfl)
  have hExpEq : ProbComp.eval (S.groupOSCOREPairwiseInsiderIntCtxtExperiment mk gid sid credS credR
      validMsg validN A) = ProbComp.eval ($ᵗ ZMod q >>= fun a => $ᵗ ZMod q >>= fun b =>
        S.aead.intCtxtExperiment
          (pure (S.derivePairwiseKey baseKey credS credR ((a * b) • S.g) gid sid)) validMsg validN
          (S.groupOSCOREPairwiseIntCtxtAdapt civ sid validMsg validN A (a • S.g) (b • S.g))) := by
    simp only [groupOSCOREPairwiseInsiderIntCtxtExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith]
    peel_binds a b
    simpa only [PMF.map, Function.comp_def] using
      S.eval_pairwiseIntCtxtOracle_eq_aead mk gid sid credS credR a b hNonceInj validMsg validN A
  rw [NonceCipher.intCtxtAdvantage, Experiment.succProbability, hExpEq]
  exact (Game.succProbability_le_add_of_advantage_le hAdv).trans (add_comm _ _).le

end PairwiseModeInsider

end GroupOSCOREScheme

/-! ## 5. Modular EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition -/

section ExporterComposition

private theorem eval_edhocSigmaExporter_cont_eq
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type} {q : ℕ}
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (cont : St₃ → SK → SK → K → Experiment) :
    let adv : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃ :=
      ⟨Madv, fun st₃ skI skR o =>
        match o with | none => pure false | some (ms, _) => cont st₃ skI skR ms⟩
    ProbComp.eval (do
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
      | some (_, sessI) => cont st₃ skI skR sessI.oscoreMasterSecret) =
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p adv false) ∧
    ProbComp.eval (SE.edhocSigmaExporterIndExperiment p adv true) =
      (ProbComp.eval (SE.edhocSigmaHandshakeView ($ᵗ ZMod q) p Madv)).bind
        fun (st₃, skI, skR, acc) =>
          if acc then
            (PMF.uniformOfFintype K).bind fun ms => ProbComp.eval (cont st₃ skI skR ms)
          else PMF.pure false := by
  refine ⟨?_, ?_⟩
  · simp only [EDHOCSigmaScheme.edhocSigmaExporterIndExperiment, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit <;> rfl
  · simp only [EDHOCSigmaScheme.edhocSigmaExporterIndExperiment,
      EDHOCSigmaScheme.edhocSigmaHandshakeView, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]
    peel_binds keysI keysR x y p1 r1 p2 optInit p3
    cases optInit with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.bind_const]

/-- **Composed EDHOC SIGMA-I → Group OSCORE Multi-Sender IND-CPA Experiment:** runs an active
EDHOC SIGMA-I handshake with MITM `Madv`, exports `sessI.oscoreMasterSecret` into packet-level
`SO.groupOSCOREMultiSenderCPAExperiment` (over `SO.groupProtect`, `SO.deriveCommonIV`, and
`SO.mkNonce`), and runs the stateful multi-sender adversary `A st₃ skI skR` (outputting `false`
when Initiator rejects). Note: the exported `oscoreMasterSalt` is discarded and `SO` is restricted
to `MK = K` (leaving `masterSalt` fixed outside `MK` in `groupOSCOREByteScheme`). -/
@[expose] noncomputable def edhocSigmaGroupOSCORECPAExperiment
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [DecidableEq SID]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID) (sk : SID → SK')
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool)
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
    SO.groupOSCOREMultiSenderCPAExperiment (pure sessI.oscoreMasterSecret) gid sk
      valid validSID validN (A st₃ skI skR) bit

/-- Explicit `prkOut`-free EDHOC SIGMA-I exporter distinguisher adapter for packet-level Group
OSCORE IND-CPA composition (`EDHOCSigmaFSAdversary ... (K × K)`). -/
@[expose] def edhocSigmaOSCOREToExporterCPA
    {G K CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q' : ℕ} [DecidableEq SID]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (sk : SID → SK') (valid : M → M → Bool)
    (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool)
    (bit : Bool) :
    EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃ where
  toEDHOCSigmaMitm := Madv
  guess st₃ skI skR optKeys :=
    match optKeys with
    | none => pure false
    | some (ms, _) =>
      SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN
        (A st₃ skI skR) bit

/-- Explicit stateful multi-sender Group OSCORE CPA adversary wrapping
`EDHOCSigmaScheme.edhocSigmaHandshakeView` before invoking `A st₃ skI skR`. -/
@[expose] def edhocSigmaOSCOREToMultiSenderCPA
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ M D' CT SID Sig' : Type}
    {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig')) Bool := do
  let (st₃, skI, skR, acc) ← ProbOracleComp.sample (SE.edhocSigmaHandshakeView sampleExp p Madv)
  if acc then A st₃ skI skR else return false

/-- **Modular EDHOC SIGMA-I → Group OSCORE Multi-Sender IND-CPA Composition:** bounds the composed
packet-level IND-CPA game by the `prkOut`-free EDHOC exporter indistinguishability game
`SE.edhocSigmaExporterIndExperiment` (chainable directly with `SE.edhocSigma_exporterInd_adv_le`),
the packet-level multi-sender Group OSCORE IND-CPA terms (`SO.groupOSCORE_multiSender_cpa_adv_le`)
(covering both `deriveCommonIV` and `deriveSenderKey` under `hNonceInj`), and `4 * δ` for
exponent-sampler transfer. -/
theorem edhocSigmaToGroupOSCORE_cpa_adv_le
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype K] [Nonempty K] [Fintype SID] [DecidableEq SID] [DecidableEq N]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (F : K → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, SO.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, SO.deriveSenderKey mk gid sid = F mk (some sid))
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      SO.mkNonce civ sid piv₁ = some n → SO.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK') (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : St₃ → SK → SK →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool}
    (hA : ∀ st₃ skI skR, PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ (A st₃ skI skR)) :
    let B := edhocSigmaOSCOREToMultiSenderCPA SE sampleExp p Madv A
    let Badapt := SO.groupOSCOREMultiSenderCPAAdapt toIV sampleKey' sk valid validSID validN B
    Experiment.advantage
      (edhocSigmaGroupOSCORECPAExperiment SE SO p gid sk valid validSID validN Madv A false)
      (edhocSigmaGroupOSCORECPAExperiment SE SO p gid sk valid validSID validN Madv A true) ≤
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A false) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A false) true) +
      (PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false B) +
      PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j Badapt)) +
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A true) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A true) true) +
      4 * δ := by
  intro B Badapt
  have hBudget : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ B :=
    PrefixBudgeted.sample_bind _ fun (st₃, skI, skR, acc) => by
      cases acc
      · exact PrefixBudgeted.pureSeen (fun _ h => by cases h)
      · exact hA st₃ skI skR
  have hEqReal (b : Bool) :
      ProbComp.eval (edhocSigmaGroupOSCORECPAExperiment SE SO p gid sk valid validSID validN
        Madv A b) =
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A b) false) :=
    (eval_edhocSigmaExporter_cont_eq SE p Madv fun st₃ skI skR ms =>
      SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN
        (A st₃ skI skR) b).1
  let postCPA (b : Bool) (v : St₃ × SK × SK × Bool) : Game :=
    if v.2.2.2 then
      ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
        valid validSID validN (A v.1 v.2.1 v.2.2.1) b)
    else PMF.pure false
  have hIdealEq (b : Bool) :
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
        (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A b) true) =
      (ProbComp.eval (SE.edhocSigmaHandshakeView ($ᵗ ZMod q) p Madv)).bind (postCPA b) := by
    refine ((eval_edhocSigmaExporter_cont_eq SE p Madv fun st₃ skI skR ms =>
      SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN
        (A st₃ skI skR) b).2).trans ?_
    refine congrArg (PMF.bind _) (funext fun ⟨_, _, _, acc⟩ => ?_)
    cases acc with
    | false => rfl
    | true => simp only [postCPA, ↓reduceIte,
        GroupOSCOREScheme.eval_groupOSCOREMultiSenderCPAExperiment, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.pure_bind]
  have hMultiEq (b : Bool) :
      ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
        valid validSID validN B b) =
      (ProbComp.eval (SE.edhocSigmaHandshakeView sampleExp p Madv)).bind (postCPA b) := by
    simp only [GroupOSCOREScheme.eval_groupOSCOREMultiSenderCPAExperiment, B,
      edhocSigmaOSCOREToMultiSenderCPA, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.map_bind, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _, _, acc⟩ _ => ?_
    cases acc with
    | false =>
      simp only [postCPA, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        Bool.and_false, PMF.bind_const]
    | true =>
      simp only [postCPA, ↓reduceIte, GroupOSCOREScheme.eval_groupOSCOREMultiSenderCPAExperiment,
        ProbComp.eval_uniform]
  have hClose (b : Bool) :
      Game.advantage
        (ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A b) true))
        (ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
          valid validSID validN B b)) ≤ 2 * δ := by
    rw [hIdealEq b, hMultiEq b]
    exact Game.advantage_bind_le_of_closeTo
      (SE.closeTo_edhocSigmaHandshakeView sampleExp hExp p Madv) (postCPA b)
  rw [Experiment.advantage, hEqReal false, hEqReal true]
  game_trans [
    ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
      (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A false) true),
    ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
      valid validSID validN B false),
    ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
      valid validSID validN B true),
    ProbComp.eval (SE.edhocSigmaExporterIndExperiment p
      (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv A true) true)]
    using [le_rfl, hClose false,
      SO.groupOSCORE_multiSender_cpa_adv_le gid F toIV hIV hSK hNonceInj sk valid validSID validN
        hSample hBudget,
      (Game.advantage_comm _ _).le.trans (hClose true), (Game.advantage_comm _ _).le]

/-- **Composed EDHOC SIGMA-I → Group OSCORE Multi-Sender INT-CTXT Experiment:** runs active EDHOC
SIGMA-I with MITM `Madv`, installs `sessI.oscoreMasterSecret` in packet-level
`SO.groupOSCOREMultiSenderIntCtxtExperiment` (over `SO.groupProtect` and `SO.groupDecrypt`), and
runs the stateful multi-sender INT-CTXT forger `A st₃ skI skR`. Note: the exported
`oscoreMasterSalt` is discarded and `SO` is restricted to `MK = K` (leaving `masterSalt` fixed
outside `MK` in `groupOSCOREByteScheme`). -/
@[expose] noncomputable def edhocSigmaGroupOSCOREIntCtxtExperiment
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q q' : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID) (sk : SID → SK') (pk : SID → PK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp
        (fun _ : NonceCipher.EncQuery M D' (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig'))
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ)))) :
    Experiment := do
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
    SO.groupOSCOREMultiSenderIntCtxtExperiment (pure sessI.oscoreMasterSecret) gid sk pk
      validMsg validSID validN (A st₃ skI skR)

/-- Explicit `prkOut`-free EDHOC SIGMA-I exporter distinguisher adapter for packet-level Group
OSCORE INT-CTXT composition (`EDHOCSigmaFSAdversary ... (K × K)`). -/
@[expose] def edhocSigmaOSCOREToExporterIntCtxt
    {G K CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ G' M D' CT N SID GID Cred' PK' SK' Sig' : Type}
    {q' : ℕ} [DecidableEq CT] [DecidableEq D'] [DecidableEq SID]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (sk : SID → SK') (pk : SID → PK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp
        (fun _ : NonceCipher.EncQuery M D' (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig'))
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ)))) :
    EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃ where
  toEDHOCSigmaMitm := Madv
  guess st₃ skI skR optKeys :=
    match optKeys with
    | none => pure false
    | some (ms, _) =>
      SO.groupOSCOREMultiSenderIntCtxtExperiment (pure ms) gid sk pk
        validMsg validSID validN (A st₃ skI skR)

/-- Explicit stateful multi-sender Group OSCORE INT-CTXT forger wrapping
`EDHOCSigmaScheme.edhocSigmaHandshakeView` before invoking `A st₃ skI skR`. -/
@[expose] def edhocSigmaOSCOREToMultiSenderIntCtxt
    {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ M D' CT SID Sig' : Type}
    {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (A : St₃ → SK → SK →
      ProbOracleComp
        (fun _ : NonceCipher.EncQuery M D' (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig'))
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ)))) :
    ProbOracleComp
      (fun _ : NonceCipher.EncQuery M D' (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig'))
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ))) := do
  let (st₃, skI, skR, acc) ← ProbOracleComp.sample (SE.edhocSigmaHandshakeView sampleExp p Madv)
  if acc then A st₃ skI skR else return none

/-- **Modular EDHOC SIGMA-I → Group OSCORE Multi-Sender INT-CTXT Composition:** bounds forging a
Group OSCORE packet under an EDHOC-exported master secret by the `prkOut`-free EDHOC exporter
indistinguishability game `SE.edhocSigmaExporterIndExperiment` (chainable directly with
`SE.edhocSigma_exporterInd_adv_le`), packet-level multi-sender Group OSCORE INT-CTXT, and `2 * δ`
for exponent-sampler transfer. -/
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
    (F : K → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, SO.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, SO.deriveSenderKey mk gid sid = F mk (some sid))
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      SO.mkNonce civ sid piv₁ = some n → SO.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK') (pk : SID → PK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : St₃ → SK → SK →
      ProbOracleComp
        (fun _ : NonceCipher.EncQuery M D' (SID × ℕ) => Option (GroupOSCOREGroupPacket CT Sig'))
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ)))}
    (hA : ∀ st₃ skI skR, PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ (A st₃ skI skR)) :
    let B := edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExp p Madv A
    let Badapt :=
      SO.groupOSCOREMultiSenderIntCtxtAdapt toIV sampleKey' sk validMsg validSID validN B
    (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid sk pk validMsg validSID validN Madv
      A).succProbability ≤
      Experiment.advantage
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterIntCtxt SO gid sk pk validMsg validSID validN Madv A) false)
        (SE.edhocSigmaExporterIndExperiment p
          (edhocSigmaOSCOREToExporterIntCtxt SO gid sk pk validMsg validSID validN Madv A) true) +
      (PRF.advantage F
        (SO.groupOSCOREMultiSenderIntCtxtToPRF toIV sk pk validMsg validSID validN B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.intCtxtAdvantage sampleKey' validMsg validN
          (slotIntCtxtReduction SO.aead validMsg validSID validN sampleKey' j Badapt)) +
      2 * δ := by
  intro B Badapt
  have hBudget : PrefixBudgeted encQueryPrefix forgeryPrefix [] q₁ B :=
    PrefixBudgeted.sample_bind _ fun (st₃, skI, skR, acc) => by
      cases acc
      · exact PrefixBudgeted.pureSeen (fun _ h => by cases h)
      · exact hA st₃ skI skR
  let expAdv := edhocSigmaOSCOREToExporterIntCtxt SO gid sk pk validMsg validSID validN Madv A
  have hEqReal :
      ProbComp.eval (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid sk pk validMsg validSID
        validN Madv A) =
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p expAdv false) :=
    (eval_edhocSigmaExporter_cont_eq SE p Madv fun st₃ skI skR ms =>
      SO.groupOSCOREMultiSenderIntCtxtExperiment (pure ms) gid sk pk validMsg validSID validN
        (A st₃ skI skR)).1
  let postIC (v : St₃ × SK × SK × Bool) : Game :=
    if v.2.2.2 then
      ProbComp.eval (SO.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ K) gid sk pk
        validMsg validSID validN (A v.1 v.2.1 v.2.2.1))
    else PMF.pure false
  have hIdealEq :
      ProbComp.eval (SE.edhocSigmaExporterIndExperiment p expAdv true) =
      (ProbComp.eval (SE.edhocSigmaHandshakeView ($ᵗ ZMod q) p Madv)).bind postIC := by
    refine ((eval_edhocSigmaExporter_cont_eq SE p Madv fun st₃ skI skR ms =>
      SO.groupOSCOREMultiSenderIntCtxtExperiment (pure ms) gid sk pk validMsg validSID validN
        (A st₃ skI skR)).2).trans (congrArg (PMF.bind _) (funext fun ⟨_, _, _, acc⟩ => ?_))
    cases acc with
    | false => rfl
    | true => simp only [postIC, ↓reduceIte,
        GroupOSCOREScheme.eval_groupOSCOREMultiSenderIntCtxtExperiment, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.pure_bind]
  have hMultiEq :
      ProbComp.eval (SO.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ K) gid sk pk
        validMsg validSID validN B) =
      (ProbComp.eval (SE.edhocSigmaHandshakeView sampleExp p Madv)).bind postIC := by
    simp only [GroupOSCOREScheme.eval_groupOSCOREMultiSenderIntCtxtExperiment, B,
      edhocSigmaOSCOREToMultiSenderIntCtxt, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.map_bind, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _, _, acc⟩ _ => ?_
    cases acc with
    | false =>
      simp only [postIC, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtWins, PMF.bind_const]
    | true =>
      simp only [postIC, ↓reduceIte, GroupOSCOREScheme.eval_groupOSCOREMultiSenderIntCtxtExperiment,
        ProbComp.eval_uniform]
  have hClose : Game.advantage (ProbComp.eval (SE.edhocSigmaExporterIndExperiment p expAdv true))
      (ProbComp.eval (SO.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ K) gid sk pk
        validMsg validSID validN B)) ≤ 2 * δ := by
    rw [hIdealEq, hMultiEq]
    exact Game.advantage_bind_le_of_closeTo
      (SE.closeTo_edhocSigmaHandshakeView sampleExp hExp p Madv) postIC
  have hRealToMulti : Game.advantage
      (ProbComp.eval (edhocSigmaGroupOSCOREIntCtxtExperiment SE SO p gid sk pk
        validMsg validSID validN Madv A))
      (ProbComp.eval (SO.groupOSCOREMultiSenderIntCtxtExperiment ($ᵗ K) gid sk pk
        validMsg validSID validN B)) ≤
      Experiment.advantage (SE.edhocSigmaExporterIndExperiment p expAdv false)
        (SE.edhocSigmaExporterIndExperiment p expAdv true) + 2 * δ := by
    rw [hEqReal]
    game_trans [ProbComp.eval (SE.edhocSigmaExporterIndExperiment p expAdv true)]
      using [le_rfl, hClose]
  have hBound := SO.groupOSCORE_multiSender_intCtxt_adv_le gid F toIV hIV hSK hNonceInj sk pk
    validMsg validSID validN hSample hBudget
  rw [Experiment.succProbability] at hBound ⊢
  exact (Game.succProbability_le_add_of_advantage_le hRealToMulti).trans
    ((add_le_add hBound le_rfl).trans (le_of_eq (by ring)))

/-- **Composed `AuthKEM-EDHOC` → Group OSCORE Multi-Sender IND-CPA Experiment:** runs an honest
`AuthKEM-EDHOC` session, exports `oscoreMasterSecret` (without revealing `prkOut`), and runs the
packet-level multi-sender Group OSCORE IND-CPA adversary `A view`. Note: the exported
`oscoreMasterSalt` is discarded and `SO` is restricted to `MK = K` (leaving `masterSalt` fixed
outside `MK` in `groupOSCOREByteScheme`). -/
@[expose] noncomputable def authKEMGroupOSCORECPAExperiment
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq SID]
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID) (sk : SID → SK')
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool)
    (bit : Bool) : Experiment :=
  SA.authKEMExporterIndExperiment p
    (fun view (ms, _) =>
      SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN (A view) bit)
    false

/-- Explicit `prkOut`-free `AuthKEM-EDHOC` exporter distinguisher adapter for packet-level Group
OSCORE IND-CPA composition. -/
-- negative-witness: exempt (reduction distinguisher, not a security game)
@[expose] def authKEMOSCOREToExporterCPA
    {PKE CTE PKR SKR CTR PKI SKI CTI K CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [DecidableEq SID]
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (gid : GID) (sk : SID → SK') (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool)
    (bit : Bool) :
    AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → Experiment :=
  fun view (ms, _) =>
    SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN (A view) bit

/-- Explicit stateful multi-sender Group OSCORE CPA adversary wrapping `SA.authKEMFSViewSample p`
before invoking `A view`. -/
@[expose] def authKEMOSCOREToMultiSenderCPA
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 M D' CT SID Sig' : Type}
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
      Option (GroupOSCOREGroupPacket CT Sig')) Bool := do
  let view ← ProbOracleComp.sample (SA.authKEMFSViewSample p)
  A view

/-- **Modular `AuthKEM-EDHOC` → Group OSCORE Multi-Sender IND-CPA Composition:** bounds the
composed packet-level IND-CPA game by the `prkOut`-free `AuthKEM-EDHOC` exporter
indistinguishability game `SA.authKEMExporterIndExperiment` (chainable directly with
`SA.authKEM_exporterInd_adv_le`) plus packet-level multi-sender Group OSCORE IND-CPA security. -/
theorem authKEMToGroupOSCORE_cpa_adv_le
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3
      G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q' : ℕ}
    [Fintype K] [Nonempty K] [Fintype SID] [DecidableEq SID] [DecidableEq N]
    (SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)
    (SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig')
    (p : EDHOCSessionParams CID Cred EAD) (gid : GID)
    (F : K → Option SID → K) (toIV : K → N)
    (hIV : ∀ mk, SO.deriveCommonIV mk gid = toIV (F mk none))
    (hSK : ∀ mk sid, SO.deriveSenderKey mk gid sid = F mk (some sid))
    (hNonceInj : ∀ civ sid piv₁ piv₂ n,
      SO.mkNonce civ sid piv₁ = some n → SO.mkNonce civ sid piv₂ = some n → piv₁ = piv₂)
    (sk : SID → SK') (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    {sampleKey' : ProbComp K} (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype K)
    {q₁ : ℕ}
    {A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      ProbOracleComp (fun _ : MessagePair M × D' × (SID × ℕ) =>
        Option (GroupOSCOREGroupPacket CT Sig')) Bool}
    (hA : ∀ view, PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ (A view)) :
    let B := authKEMOSCOREToMultiSenderCPA SA p A
    let Badapt := SO.groupOSCOREMultiSenderCPAAdapt toIV sampleKey' sk valid validSID validN B
    Experiment.advantage
      (authKEMGroupOSCORECPAExperiment SA SO p gid sk valid validSID validN A false)
      (authKEMGroupOSCORECPAExperiment SA SO p gid sk valid validSID validN A true) ≤
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A false) false)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A false) true) +
      (PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false B) +
      PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j Badapt)) +
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A true) false)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A true) true) := by
  intro B Badapt
  have hBudget : PrefixBudgeted cpaQueryPrefix (fun _ => none) [] q₁ B :=
    PrefixBudgeted.sample_bind _ hA
  have hIdealEq (b : Bool) :
      ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A b) true) =
      ProbComp.eval (SO.groupOSCOREMultiSenderCPAExperiment ($ᵗ K) gid sk
        valid validSID validN B b) := by
    simp only [AuthKEMEDHOCScheme.authKEMExporterIndExperiment, authKEMOSCOREToExporterCPA, B,
      authKEMOSCOREToMultiSenderCPA, AuthKEMEDHOCScheme.authKEMFSViewSample, ↓reduceIte,
      GroupOSCOREScheme.eval_groupOSCOREMultiSenderCPAExperiment, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, pmf_norm, PMF.bind_const]
    peel_binds keysI keysR keysE encE encI encR uMS
    rfl
  have hMid :
      Experiment.advantage
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A false) true)
        (SA.authKEMExporterIndExperiment p
          (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A true) true) ≤
      PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN false B) +
      PRF.advantage F
        (SO.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN true B) +
      ∑ j ∈ Finset.range q₁,
        SO.aead.cpaAdvantage sampleKey' valid validN
          (hybridCPAReduction SO.aead valid validSID validN sampleKey' j Badapt) := by
    rw [Experiment.advantage, hIdealEq false, hIdealEq true]
    exact SO.groupOSCORE_multiSender_cpa_adv_le gid F toIV hIV hSK hNonceInj sk valid validSID
      validN hSample hBudget
  change Game.advantage
      (ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A false) false))
      (ProbComp.eval (SA.authKEMExporterIndExperiment p
        (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A true) false)) ≤ _
  game_trans [
    ProbComp.eval (SA.authKEMExporterIndExperiment p
      (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A false) true),
    ProbComp.eval (SA.authKEMExporterIndExperiment p
      (authKEMOSCOREToExporterCPA SO gid sk valid validSID validN A true) true)]
    using [le_rfl, hMid, (Game.advantage_comm _ _).le]

end ExporterComposition

end Cslib.Crypto.Protocols.IoT
