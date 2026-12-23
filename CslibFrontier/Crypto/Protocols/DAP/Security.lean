/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.Spec
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.Prio3
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# DAP Report Confidentiality and End-to-End Single-Corrupt-Aggregator Privacy

This module composes the merged `HPKE` (`CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`) and
`VDAF` (`CslibFrontier.Crypto.Protocols.VDAF.{Basic,Prio3}`) libraries read-only to prove the two
protocol-level security reductions for the Distributed Aggregation Protocol
(`draft-ietf-ppm-dap`, locator not verified):

1. **DAP report confidentiality from Base-mode HPKE `IND-CCA2` + AAD binding:**
   `dapToHpkeBaseAdv` translates every `DAPReportConfAdv` query into an `HPKEBaseCCAAdv` query
   bound to `(dapWordInfo labelBits targetRole, dapWordAAD taskId metaBits publicShare)`. Because
   `dapWordAAD_injective` makes the AAD framing injective, challenge rejection matches identically
   (`eval_dapReportConfExperiment_eq_hpkeBase`), yielding the fixed-instance concrete bound
   `dap_reportConf_adv_le` via `HPKE.hpkeBase_indCca2_adv_le` together with strict oracle-PPT
   certificates for `dapToHpkeBaseAdv`, `dapKemRed`, `dapKdfRed`, and `dapAeadRed`.
2. **Multi-report HPKE share-encryption hybrid with a certified 0-query reduction:**
   `dapMultiReportHpkeRed` replaces every honest-aggregator encrypted input share across `N`
   reports with an HPKE encryption of a fixed dummy share (`dap_multiReport_hpke_hybrid_le`),
   with strict oracle-PPT certificates (`isOraclePPTOn_dapMultiReportHpkeRed_choose`,
   `isOraclePPTOn_dapMultiReportHpkeRed_guess`) and zero Phase-1 oracle queries (`q₁ = 0`).
3. **End-to-end single-upload DAP single-corrupt-aggregator privacy & anti-replay batch isolation:**
   Clients in a shared upload pool `uploads` shard each measurement **once**
   (`dapSingleUploadMultiBatchTranscript`), and each batch in `batchPlan` prepares the
   already-uploaded shares selected by its `reportId` list. Whenever `batchPlan` satisfies
   `BatchCollectionValid minBatchSize` (preventing within-batch Sybil replay and cross-batch
   overlap, `dap_batchCollectionValid_no_cross_batch_overlap`), `List.nodup_flatten` implies every
   selected report is consumed at most once, so `eval_dapSingleUploadMultiBatchTranscript_eq_real`
   equates the single-upload distribution with independent per-batch sharding
   (`dapRealMultiBatchTranscript`). For any 2-aggregator VDAF `v` satisfying
   `v.IsTPrivate 1 valid aggFn` and any static corrupt coalition `I : Finset (Fin 2)` with an honest
   aggregator `j₀ ∉ I`, `dap_endToEnd_privacy_le` produces a single ideal simulator `sim`
   (independent of HPKE primitives, encodings, upload pool `uploads`, batch plan `batchPlan`, and
   passive static-batch distinguisher `D`) satisfying a fixed-instance concrete privacy bound for
   all valid single-upload inputs and distinguishers (concrete bound lemma matching
   `HPKE.BaseSecurity`; not an asymptotic `Negligible` theorem). `dap_prio3_endToEnd_privacy_le`
   instantiates this concrete bound lemma for `VDAF.prio3SingleChallengeCore` + `HPKE.BaseSecurity`
   with `sim`
   likewise quantified before the HPKE primitives, upload pool, batch plan, and distinguisher.

## Main definitions and theorems

* `dapToHpkeBaseAdv`, `eval_dapReportConfExperiment_eq_hpkeBase`, `dap_reportConf_adv_le`:
  fixed-instance concrete DAP report confidentiality from HPKE `IND-CCA2` + AAD binding.
* `isOraclePPTOn_dapToHpkeBaseAdv_choose`, `isOraclePPTOn_dapToHpkeBaseAdv_guess`,
  `isOraclePPTOn_dapKemRed`, `isOraclePPTOn_dapKdfRed`, `isPPTOn_dapAeadRed_choose`,
  `isOraclePPTOn_dapAeadRed_guess`: strict oracle-PPT / PPT reduction certificates.
* `DAPEncryptedPayload`, `dapEncryptPayloads`, `dapMultiReportView`, `dapMultiReportDummyView`,
  `dapMultiReportHpkeRed`, `isOraclePPTOn_dapMultiReportHpkeRed_choose`,
  `isOraclePPTOn_dapMultiReportHpkeRed_guess`, `dap_multiReport_hpke_hybrid_le`: certified
  multi-report HPKE share-encryption hybrid.
* `DAPBatchReport`, `dapResolveBatch`, `dap_batchCollectionValid_no_cross_batch_overlap`,
  `dapSingleUploadMultiBatchTranscript`, `dapRealMultiBatchTranscript`,
  `dapIdealMultiBatchTranscript`, `eval_dapSingleUploadMultiBatchTranscript_eq_real`,
  `dap_endToEnd_privacy_le`, `dap_prio3_endToEnd_privacy_le`: fixed-instance concrete end-to-end
  single-upload DAP privacy and anti-replay batch isolation.
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Probability
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.VDAF
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. DAP Report Confidentiality from Base-Mode HPKE `IND-CCA2` + AAD Binding -/

private def dapQueryToHpkeHandler (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decDAPReportQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$> ProbOracleComp.query ((), encHPKEBaseQuery
    ⟨q.enc, dapWordInfo labelBits targetRole,
      dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩)

/-- Explicit reduction adversary lifting any two-stage DAP report-confidentiality adversary `A` to
an `HPKEBaseCCAAdv` against `hpkeBaseIndCca2Experiment`, capping each HPKE decryption-oracle reply
at `q.ct.length + pad + 1` bits (sufficient for any AEAD satisfying `hPtLen`). -/
def dapToHpkeBaseAdv (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (A : DAPReportConfAdv) : HPKEBaseCCAAdv where
  choose pk := do
    let c ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.choose pk)
    pure ⟨c.share₀, c.share₁, dapWordInfo labelBits targetRole,
      dapWordAAD c.taskId c.metaBits c.publicShare, c.state⟩
  guess st encStar ctStar :=
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.guess st encStar ctStar)

/-- Composed KEM-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapKemRed (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv) :
    KEM.Challenge (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit Bool :=
  hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed KDF-PRF reduction for DAP report confidentiality. -/
noncomputable abbrev dapKdfRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv) :
    FunctionOracleComp Unit Bool :=
  hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed AEAD-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapAeadRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv) :
    AEADCCAAdv :=
  hpkeBaseAeadRed E ks sampleKN aead pad (dapToHpkeBaseAdv labelBits targetRole pad A)

private theorem dapQuery_beq_eq_hpkeBaseQuery_beq (labelBits : List Bool) (targetRole : Role)
    (q : DAPReportQuery) (encStar taskId metaBits publicShare ctStar : List Bool) :
    ((⟨q.enc, dapWordInfo labelBits targetRole,
        dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩ : HPKEBaseQuery) ==
      ⟨encStar, dapWordInfo labelBits targetRole,
        dapWordAAD taskId metaBits publicShare, ctStar⟩) =
      (q == ⟨encStar, taskId, metaBits, publicShare, ctStar⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have henc : q.enc = encStar := congrArg HPKEBaseQuery.enc h
    have haad : dapWordAAD q.taskId q.metaBits q.publicShare =
        dapWordAAD taskId metaBits publicShare := congrArg HPKEBaseQuery.aad h
    have hct : q.ct = ctStar := congrArg HPKEBaseQuery.ct h
    obtain ⟨ht, hm, hp⟩ := dapWordAAD_injective haad
    cases q
    simp_all
  · intro h
    subst h
    rfl

private theorem take_encSilentOption_dapReportOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (sk : List Bool) (q : DAPReportQuery) :
    (encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q)).take
        (q.ct.length + pad + 1) =
      encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q) := by
  apply List.take_of_length_le
  cases hopen : dapReportOpenFn E ks aead labelBits targetRole sk q with
  | none => simp [encSilentOption]
  | some m =>
    simp only [dapReportOpenFn, Option.bind_eq_some_iff] at hopen
    rcases hopen with ⟨ss, _, hdec⟩
    have hm := hPtLen _ q.ct _ _ m hdec
    simp only [encSilentOption, encOption, Function.Embedding.coeFn_mk, Option.elim_some,
      encBits_apply, List.length_cons]
    omega

/-- **Exact experiment equivalence:** running `dapReportConfExperiment` with `A` has the exact
same distribution as running `hpkeBaseIndCca2Experiment` with `dapToHpkeBaseAdv`. Injectivity of
`dapWordAAD` guarantees identical Phase-2 challenge-ciphertext rejection, and `hPtLen` guarantees
that the reply cap `q.ct.length + pad + 1` is lossless. -/
theorem eval_dapReportConfExperiment_eq_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : DAPReportConfAdv) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid A bit) =
      ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead valid
        (dapToHpkeBaseAdv labelBits targetRole pad A) bit) := by
  let toHpkeQ (q : DAPReportQuery) : HPKEBaseQuery :=
    ⟨q.enc, dapWordInfo labelBits targetRole, dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩
  simp only [dapReportConfExperiment, hpkeBaseIndCca2Experiment, dapToHpkeBaseAdv,
    dapQueryToHpkeHandler, runWith_norm, pmf_norm]
  congr 1; funext keys
  have h1 :
      OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure (encSilentOption encBits
              (dapReportOpenFn E ks aead labelBits targetRole keys.2
                (decDAPReportQuery.decode req.2))))
          (A.choose keys.1) =
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure ((hpkeBasePhase1Oracle E ks aead keys.2
              ((), encHPKEBaseQuery (toHpkeQ (decDAPReportQuery.decode req.2)))).take
                ((decDAPReportQuery.decode req.2).ct.length + pad + 1)))
          (A.choose keys.1) := by
    congr 2; funext req
    simp only [hpkeBasePhase1Oracle, decHPKEBaseQuery.decode_enc]
    exact congrArg PMF.pure
      (take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2 _).symm
  rw [h1]
  congr 1; funext choice
  cases valid choice.share₀ choice.share₁
  · rfl
  · simp only [↓reduceIte, ProbComp.eval_bind, dapQueryToHpkeHandler, runWith_norm, pmf_norm]
    congr 1; funext encOut
    congr 2; funext req
    simp only [hpkeBasePhase2Oracle, decHPKEBaseQuery.decode_enc,
      dapQuery_beq_eq_hpkeBaseQuery_beq]
    cases hq : (decDAPReportQuery.decode req.2 ==
      ⟨encOut.1, choice.taskId, choice.metaBits, choice.publicShare,
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if bit then choice.share₁ else choice.share₀)
          (dapWordAAD choice.taskId choice.metaBits choice.publicShare)
          (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
      exact congrArg PMF.pure
        (take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2 _).symm
    · simp only [↓reduceIte, ProbComp.eval_pure, List.take_nil]

/-- `dapToHpkeBaseAdv` preserves the exact Phase-1 decryption-oracle query bound `q₁`. -/
theorem isQueryBounded_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv) {q₁ : ℕ} (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁) :
    ∀ pk, ((dapToHpkeBaseAdv labelBits targetRole pad A).choose pk).IsQueryBounded q₁ := by
  intro pk
  have hInterp :
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)).IsQueryBounded q₁ :=
    (hQ₁ pk).interpret fun q => by
      cases q with
      | inl n => exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin n)
      | inr req =>
        simpa only [dapQueryToHpkeHandler, map_eq_bind_pure_comp, Function.comp_def,
          Sum.elim_inr, Nat.add_zero] using
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  simpa only [dapToHpkeBaseAdv, Nat.add_zero] using hInterp.bind fun _ => .pure _ 0

/-- **Fixed-Instance Concrete DAP Report Confidentiality Theorem (composing `HPKE.BaseSecurity`):**
for any fixed correct KEM `E`, KDF key schedule `ks`, nonce-based AEAD `aead`, target aggregator
role `targetRole` (Leader or Helper), and two-stage adaptive adversary `A` making at most `q₁`
Phase-1 decryption queries, the DAP report-confidentiality distinguishing advantage is bounded by
twice the KEM-CCA advantage of `dapKemRed`, plus `2 * q₁ * γ`, plus twice the KDF-PRF advantage of
`dapKdfRed`, plus the AEAD-CCA advantage of `dapAeadRed` (a fixed-instance concrete bound matching
`HPKE.hpkeBase_indCca2_adv_le`, not an asymptotic `Negligible` statement). -/
theorem dap_reportConf_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (A : DAPReportConfAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (dapReportConfExperiment E ks aead labelBits targetRole valid A false)
        (dapReportConfExperiment E ks aead labelBits targetRole valid A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) false)
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) true) := by
  simp only [Experiment.advantage,
    eval_dapReportConfExperiment_eq_hpkeBase E ks aead labelBits targetRole valid hPtLen A]
  exact hpkeBase_indCca2_adv_le E hCorr sampleSS sampleKN ks aead valid
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    (isQueryBounded_dapToHpkeBaseAdv_choose labelBits targetRole pad A hQ₁)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen

/-! ### 2. Strict Oracle-PPT Certificates for DAP Report-Confidentiality Reductions -/

private theorem isOraclePPTOn_dapQueryToHpkeHandler
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) :
    IsOraclePPTOn (encProd encUnit encBits) encBits
      (dapQueryToHpkeHandler labelBits targetRole pad) := by
  unfold dapQueryToHpkeHandler
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapToHpkeBaseAdv ...).choose`**. -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice
      (dapToHpkeBaseAdv labelBits targetRole pad A).choose := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  have hInterp : IsOraclePPTOn encBits encDAPReportChoice
      (fun pk => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
      (by realize_ppt)
      (hHandler.preprocess (prepare := Prod.snd)
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold dapToHpkeBaseAdv
  dsimp only
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapToHpkeBaseAdv ...).guess`**. -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_guess (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapToHpkeBaseAdv labelBits targetRole pad A).guess p.1 p.2.1 p.2.2) := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  exact hGuess.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
    (by realize_ppt)
    (hHandler.preprocess (prepare := Prod.snd)
      (by dsimp only [encStatelessHandlerCall]; realize_ppt))

/-- **Strict oracle-PPT certificate for `dapKemRed`**. -/
theorem isOraclePPTOn_dapKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed ks aead labelBits targetRole valid ssLen pad A) :=
  isOraclePPTOn_hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- **Strict oracle-PPT certificate for `dapKdfRed`**. -/
theorem isOraclePPTOn_dapKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => dapKdfRed E ks aead labelBits targetRole valid knCap pad A) :=
  isOraclePPTOn_hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- **Strict-PPT certificate for `(dapAeadRed ...).choose`**. -/
@[program_certificate]
theorem isPPTOn_dapAeadRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).choose) :=
  isPPTOn_hpkeBaseAeadRed_choose E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)

/-- **Strict oracle-PPT certificate for `(dapAeadRed ...).guess`**. -/
theorem isOraclePPTOn_dapAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {knCap : ℕ} (pad : ℕ) (A : DAPReportConfAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).guess p.1 p.2) :=
  isOraclePPTOn_hpkeBaseAeadRed_guess E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hDecaps hKs hSampleKN hKnSupp hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-! ### 3. Multi-Report HPKE Honest-Share Hybrid with Certified 0-Query Reduction -/

/-- Word-level payload describing one report's honest-aggregator share to be HPKE-encrypted under
the honest aggregator's public key. -/
@[ext]
structure DAPEncryptedPayload where
  /-- Task identifier bound into `InputShareAad`. -/
  taskId : List Bool
  /-- Serialized `ReportMetadata` bound into `InputShareAad`. -/
  metaBits : List Bool
  /-- Serialized VDAF public share bound into `InputShareAad`. -/
  pubShareBits : List Bool
  /-- Serialized honest-aggregator VDAF input share. -/
  honestShareBits : List Bool
  deriving DecidableEq

private def defaultDAPEncryptedPayload : DAPEncryptedPayload :=
  ⟨[], [], [], []⟩

/-- Framed bit-string encoding and total decoder of `DAPEncryptedPayload`. -/
dec_structure encDAPEncryptedPayload decDAPEncryptedPayload : DAPEncryptedPayload where
  taskId : Decoder.bits, metaBits : Decoder.bits,
  pubShareBits : Decoder.bits, honestShareBits : Decoder.bits

@[ext]
private structure DAPMultiReportState where
  pkHon : List Bool
  viewBits : List Bool
  prefCts : List (List Bool × List Bool)
  suffCts : List (List Bool × List Bool)
  deriving DecidableEq

private abbrev decCtList : Decoder (encList (encProd encBits encBits)) :=
  Decoder.list (Decoder.pair Decoder.bits Decoder.bits)

private dec_structure encDAPMultiReportState decDAPMultiReportState : DAPMultiReportState where
  pkHon : Decoder.bits, viewBits : Decoder.bits,
  prefCts : decCtList, suffCts : decCtList

/-- Canonical word encoding of the complete DAP multi-report adversary view
`(pkHon, viewBits, encryptedHonestShares)`. -/
abbrev encDAPMultiReportView :
    (List Bool × List Bool × List (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits (encList (encProd encBits encBits)))

/-- Encrypt one report's honest-aggregator share (or `dummyShare` when `useDummy = true`) under
`pkHon` with `(dapWordInfo labelBits targetRole, dapWordAAD p.taskId p.metaBits p.pubShareBits)`. -/
@[expose] def dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (pkHon : List Bool) (p : DAPEncryptedPayload) : ProbComp (List Bool × List Bool) := do
  let encOut ← E.encaps pkHon
  let kn := ks encOut.2 (dapWordInfo labelBits targetRole)
  let aad := dapWordAAD p.taskId p.metaBits p.pubShareBits
  let pt := if useDummy then dummyShare else p.honestShareBits
  pure (encOut.1, aead.encrypt kn.1 pt aad kn.2)

/-- Encrypt a list of `DAPEncryptedPayload`s with real honest-aggregator shares. -/
@[expose] def dapEncryptPayloads
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole [] false pkHon)

/-- Encrypt a list of `DAPEncryptedPayload`s replacing every honest share with `dummyShare`. -/
@[expose] def dapEncryptPayloadsDummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true pkHon)

private def dapEncryptPayloadsHybrid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (idx : ℕ) (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) := do
  let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
    (payloads.take idx)
  let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (payloads.drop idx)
  pure (prefCts ++ suffCts)

/-- Real multi-report DAP wire view: sample honest aggregator's HPKE keypair, sample the VDAF
transcript & honest payloads via `sampleTranscript`, and encrypt every honest share under `pkHon`.
-/
@[expose] def dapMultiReportView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloads E ks aead labelBits targetRole keys.1 tr.2
  pure (keys.1, tr.1, cts)

/-- Dummy-ciphertext multi-report DAP view: identical to `dapMultiReportView`, except every
honest-aggregator HPKE ciphertext encrypts `dummyShare` instead of `p.honestShareBits`. -/
@[expose] def dapMultiReportDummyView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare keys.1 tr.2
  pure (keys.1, tr.1, cts)

private def dapMultiReportHybridView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsHybrid E ks aead labelBits targetRole dummyShare keys.1 idx tr.2
  pure (keys.1, tr.1, cts)

/-- **Explicit 0-query HPKE report-confidentiality reduction for multi-report DAP:** at hop index
`idx`, encrypts reports `< idx` as `dummyShare`, embeds the `dapReportConfExperiment` challenge
ciphertext at report `idx`, and encrypts reports `> idx` with their real honest shares. -/
def dapMultiReportHpkeRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    DAPReportConfAdv where
  choose pkHon := ProbOracleComp.sample do
    let tr ← sampleTranscript
    let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
      (tr.2.take idx)
    let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (tr.2.drop (idx + 1))
    let cur := tr.2.getD idx defaultDAPEncryptedPayload
    let st := encDAPMultiReportState ⟨pkHon, tr.1, prefCts, suffCts⟩
    pure ⟨cur.honestShareBits, dummyShare, cur.taskId, cur.metaBits, cur.pubShareBits, st⟩
  guess state encStar ctStar := ProbOracleComp.sample do
    let st := decDAPMultiReportState.decode state
    D (st.pkHon, st.viewBits, st.prefCts ++ (encStar, ctStar) :: st.suffCts)

/-- `dapMultiReportHpkeRed` makes `0` Phase-1 decryption-oracle queries (`q₁ = 0`). -/
theorem isQueryBounded_dapMultiReportHpkeRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    ∀ pk, ((dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx
      D).choose pk).IsQueryBounded 0 :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem isPPTOn_dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits) :
    IsPPTOn (encProd encBits encDAPEncryptedPayload) (encProd encBits encBits)
      (fun p =>
        dapEncryptOnePayload E ks aead labelBits targetRole dummyShare useDummy p.1 p.2) := by
  unfold dapEncryptOnePayload
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Strict oracle-PPT certificate for `(dapMultiReportHpkeRed ...).choose`**. -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSample : IsPPTOn encUnit (encProd encBits (encList encDAPEncryptedPayload))
      (fun _ => sampleTranscript)) :
    IsOraclePPTOn encBits encDAPReportChoice
      (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx
        D).choose := by
  have hOneD := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true
    hEncaps hKs hEnc
  have hOneR := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole [] false
    hEncaps hKs hEnc
  have hPref : IsPPTOn (encProd encBits (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare p.1
        (p.2.take idx)) :=
    IsPPTOn.mapMWith
      (input := encProd encBits (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.take idx)
      (hOneD.preprocess
        (input := encProd (encProd encBits (encList encDAPEncryptedPayload)) encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  have hSuff : IsPPTOn (encProd encBits (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloads E ks aead labelBits targetRole p.1
        (p.2.drop (idx + 1))) :=
    IsPPTOn.mapMWith
      (input := encProd encBits (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.drop (idx + 1))
      (hOneR.preprocess
        (input := encProd (encProd encBits (encList encDAPEncryptedPayload)) encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt [defaultDAPEncryptedPayload]

/-- **Strict oracle-PPT certificate for `(dapMultiReportHpkeRed ...).guess`**. -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hD : IsPPTOn encDAPMultiReportView encBool D) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
        idx D).guess p.1 p.2.1 p.2.2) := by
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt

private theorem eval_mapM_append {α β : Type} (f : α → ProbComp β) :
    ∀ (xs ys : List α),
      ProbComp.eval ((xs ++ ys).mapM f) =
        ProbComp.eval (do let a ← xs.mapM f; let b ← ys.mapM f; pure (a ++ b))
  | [], ys => by simp [pmf_norm]
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapM_cons, pmf_norm, eval_mapM_append f xs ys, PMF.bind_bind]

private theorem eval_dapMultiReportHpkeRed_step
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    {N : ℕ} (idx : ℕ) (hidx : idx < N)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid
        (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx D)
        bit) =
      ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
        sampleTranscript (if bit then idx + 1 else idx) >>= D) := by
  simp only [dapReportConfExperiment, dapMultiReportHpkeRed, dapMultiReportHybridView,
    dapEncryptPayloadsHybrid, runWith_norm, pmf_norm, decDAPMultiReportState.decode_enc]
  congr 1; funext keys
  refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
  have hlt : idx < tr.2.length := (hLen tr htr).symm ▸ hidx
  have hcurMem : tr.2.getD idx defaultDAPEncryptedPayload ∈ tr.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hval : valid (tr.2.getD idx defaultDAPEncryptedPayload).honestShareBits dummyShare = true :=
    hValid tr htr _ hcurMem
  have htakeSucc : tr.2.take (idx + 1) =
      tr.2.take idx ++ [tr.2.getD idx defaultDAPEncryptedPayload] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hdropEq : tr.2.drop idx =
      tr.2.getD idx defaultDAPEncryptedPayload :: tr.2.drop (idx + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.drop_eq_getElem_cons hlt
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy,
      hdropEq, List.mapM_cons, dapEncryptOnePayload, runWith_norm, pmf_norm]
    congr 1; funext prefCts
    pmf_swap
  · simp only [↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy, htakeSucc,
      eval_mapM_append, List.mapM_cons, List.mapM_nil, dapEncryptOnePayload, runWith_norm,
      pmf_norm]
    congr 1; funext prefCts
    pmf_swap with encOut suffCts
    simp only [List.append_assoc, List.singleton_append]

/-- **Certified Multi-Report HPKE Honest-Share Hybrid Theorem:** replacing every honest-aggregator
HPKE ciphertext across `N` reports with an encryption of `dummyShare` shifts any distinguisher
`D`'s acceptance probability by at most the sum over `idx : Fin N` of the single-report DAP
confidentiality advantages of the 0-query certified reduction `dapMultiReportHpkeRed`. -/
theorem dap_multiReport_hpke_hybrid_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (N : ℕ)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) :
    Game.advantage
        (ProbComp.eval (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D))
        (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
          sampleTranscript >>= D)) ≤
      ∑ idx : Fin N,
        Experiment.advantage
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) false)
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) true) := by
  let H : ℕ → Game := fun k =>
    ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
      sampleTranscript k >>= D)
  have h0 : H 0 = ProbComp.eval
      (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportView, dapEncryptPayloadsHybrid,
      dapEncryptPayloadsDummy, List.take_zero, List.drop_zero, List.mapM_nil, pmf_norm,
      List.nil_append]
  have hN : H N = ProbComp.eval
      (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportDummyView, dapEncryptPayloadsHybrid,
      dapEncryptPayloads, pmf_norm]
    congr 1; funext keys
    refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
    have hlt : tr.2.length ≤ N := (hLen tr htr).le
    simp only [List.take_of_length_le hlt, List.drop_of_length_le hlt, List.mapM_nil, pmf_norm,
      List.append_nil]
  rw [← h0, ← hN]
  refine (Game.advantage_hybrid_le_sum H N).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun idx _ => ?_
  simp only [Experiment.advantage,
    eval_dapMultiReportHpkeRed_step E ks aead labelBits targetRole dummyShare valid
      sampleTranscript D idx.val idx.isLt hLen hValid,
    Bool.false_eq_true, ↓reduceIte]
  exact le_rfl

/-! ### 4. Anti-Replay Batch Isolation & End-to-End DAP Single-Corrupt-Aggregator Privacy -/

/-- A client report inside a DAP batch combining its public anti-replay `reportId`, timestamp,
serialized `ReportMetadata`, private VDAF measurement, and VDAF nonce. -/
structure DAPBatchReport (Measurement Nonce : Type) where
  /-- Unique per-report anti-replay identifier (`ReportMetadata.report_id`). -/
  reportId : List Byte
  /-- Client upload timestamp (`ReportMetadata.time`). -/
  time : ℕ
  /-- Serialized `ReportMetadata` bytes (encoded as bits) bound into HPKE AAD. -/
  metaBits : List Bool
  /-- Client's private VDAF measurement. -/
  measurement : Measurement
  /-- Public VDAF per-report nonce. -/
  nonce : Nonce

private def toVdafReport {Measurement Nonce : Type}
    (r : DAPBatchReport Measurement Nonce) : VDAF.Report Measurement Nonce :=
  ⟨r.measurement, r.nonce⟩

/-- Resolve a batch's selected `reportId` list against the shared client upload pool `uploads`. -/
@[expose] def dapResolveBatch {Measurement Nonce : Type}
    (uploads : List (DAPBatchReport Measurement Nonce)) (ids : List (List Byte)) :
    List (DAPBatchReport Measurement Nonce) :=
  ids.filterMap fun rid => uploads.find? fun r => r.reportId == rid

/-- **Anti-Replay Batch-Isolation Property:** when a collection of DAP batches satisfies
`BatchCollectionValid minBatchSize` (as enforced by `acceptBatch_implies_valid` and
`acceptBatch_preserves_valid` in `DAP.Spec`), (1) every batch has at least `minBatchSize`
reports, (2) no report ID is replayed within a batch (blocking Sybil replay), and (3) distinct
batches share zero report IDs (blocking cross-batch overlap subtraction). -/
theorem dap_batchCollectionValid_no_cross_batch_overlap {Measurement Nonce : Type}
    (minBatchSize : ℕ) (batches : List (List (DAPBatchReport Measurement Nonce)))
    (hvalid : BatchCollectionValid minBatchSize
      (batches.map (List.map DAPBatchReport.reportId))) :
    (∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup) ∧
    (∀ (i j : ℕ) (hi : i < batches.length) (hj : j < batches.length), i ≠ j →
      ∀ r₁ ∈ batches[i], ∀ r₂ ∈ batches[j], r₁.reportId ≠ r₂.reportId) := by
  have h1 : ∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup := by
    intro b hb
    have hmem : b.map DAPBatchReport.reportId ∈
        batches.map (List.map DAPBatchReport.reportId) := List.mem_map_of_mem hb
    obtain ⟨hsz, hnd⟩ := hvalid.1 _ hmem
    simpa only [List.length_map] using And.intro hsz hnd
  refine ⟨h1, ?_⟩
  intro i j hi hj hne r₁ hr₁ r₂ hr₂ heq
  have hpw := List.pairwise_iff_getElem.mp hvalid.2
  have hi' : i < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hi
  have hj' : j < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hj
  have hm₁ : r₁.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[i]'hi' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₁
  have hm₂ : r₂.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[j]'hj' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw i j hi' hj' hlt hm₁ (heq ▸ hm₂)
  · exact hpw j i hj' hi' hgt hm₂ (heq.symm ▸ hm₁)

section EndToEndPrivacy

variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Shard and prepare a single batch of `DAPBatchReport`s under a 2-aggregator VDAF `v`,
simultaneously recording the coalition `I`'s `VDAF.BatchPrepTrace` and each report's
`DAPEncryptedPayload` carrying honest aggregator `j₀`'s serialized input share. -/
@[expose] def dapVdafBatchPrepWithHonest
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (DAPBatchReport Measurement Nonce) →
      ProbComp (VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload)
  | [] => pure (⟨[], fun _ => [], true⟩, [])
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let (tailTrace, tailPayloads) ←
        dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam rest
      let rv : VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin 2 → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tailTrace.outShares j
        | none => tailTrace.outShares j
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      pure (⟨rv :: tailTrace.reportViews, outs, tr.allAccepted && tailTrace.allReportsAccepted⟩,
        pay :: tailPayloads)

/-- Build dummy `DAPEncryptedPayload`s solely from a batch's public `ReportCoalitionView`s and
public report metadata (independent of any honest-aggregator input share). -/
@[expose] def dapDummyPayloadsOfBatchView {I : Finset (Fin 2)}
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (batch : List (DAPBatchReport Measurement Nonce))
    (rv : List (VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I)) :
    List DAPEncryptedPayload :=
  (batch.zip rv).map fun p =>
    ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, dummyShare⟩

private def dapPrepShardedBatch
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2) →
      VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload
  | [] => (⟨[], fun _ => [], true⟩, [])
  | (rep, sh) :: rest =>
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let (tailTrace, tailPayloads) :=
        dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam rest
      let rv : VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin 2 → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tailTrace.outShares j
        | none => tailTrace.outShares j
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      (⟨rv :: tailTrace.reportViews, outs, tr.allAccepted && tailTrace.allReportsAccepted⟩,
        pay :: tailPayloads)

/-- Real **single-upload** multi-batch 2-aggregator DAP transcript sampler: every client in the
shared upload pool `uploads` shards its measurement **once** into `tbl`, and each batch `(aggParam,
batchIds)` in `batchPlan` prepares the already-uploaded shares selected by `batchIds`. -/
def dapSingleUploadMultiBatchTranscript
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (uploads : List (DAPBatchReport Measurement Nonce))
    (batchPlan : List (AggParam × List (List Byte))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let tbl ← uploads.mapM fun r => do
    let sh ← v.shard r.measurement r.nonce
    pure (r.reportId, (r, sh))
  let res ← batchPlan.mapM fun bp => do
    let vk ← v.sampleVerifyKey
    let sharded := bp.2.filterMap fun rid => tbl.lookup rid
    let (trace, payloads) :=
      dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk bp.1 sharded
    let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I :=
      ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
    pure (bv, payloads)
  pure (encodeBatchViews (res.map Prod.fst), (res.map Prod.snd).flatten)

/-- Real multi-batch 2-aggregator VDAF transcript sampler producing the encoded list of per-batch
`BatchCoalitionView`s together with the flattened list of honest-aggregator `DAPEncryptedPayload`s
across all batches in `batchPlan` (with fresh independent sharding per entry). -/
@[expose] def dapRealMultiBatchTranscript
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) ←
      dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
    let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I :=
      ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
    pure (bv, payloads)
  pure (encodeBatchViews (res.map Prod.fst), (res.map Prod.snd).flatten)

/-- Ideal multi-batch simulator transcript sampler using ONLY per-batch ideal aggregates
`aggFn bp.1 (bp.2.map measurement)`, per-report nonces, and public metadata — never any individual
client measurement. -/
@[expose] def dapIdealMultiBatchTranscript
    (I : Finset (Fin 2))
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
      (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
    pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)
  pure (encodeBatchViews (res.map Prod.fst), (res.map Prod.snd).flatten)

private lemma lookup_append_cons_of_not_mem {κ α : Type} [BEq κ] [LawfulBEq κ] {k : κ} {v : α} :
    ∀ (l₁ l₂ : List (κ × α)), k ∉ l₁.map Prod.fst → (l₁ ++ (k, v) :: l₂).lookup k = some v
  | [], _, _ => by simp
  | (k', v') :: l₁, l₂, h => by
    have hne : (k == k') = false := beq_false_of_ne fun heq => h (heq ▸ List.mem_cons_self)
    simp only [List.cons_append, List.lookup, hne]
    exact lookup_append_cons_of_not_mem l₁ l₂ fun hm => h (List.mem_cons_of_mem _ hm)

private lemma lookup_append_cons_of_ne {κ α : Type} [BEq κ] [LawfulBEq κ] {k k' : κ} {v : α}
    (hne : k' ≠ k) :
    ∀ (l₁ l₂ : List (κ × α)), (l₁ ++ (k, v) :: l₂).lookup k' = (l₁ ++ l₂).lookup k'
  | [], _ => by simp only [List.nil_append, List.lookup, beq_false_of_ne hne]
  | (a, b) :: l₁, l₂ => by
    simp only [List.cons_append, List.lookup]
    cases (k' == a)
    · exact lookup_append_cons_of_ne hne l₁ l₂
    · rfl

private lemma find?_append_cons_of_not_mem {κ α : Type} [BEq κ] [LawfulBEq κ] (key : α → κ)
    {k : κ} {x : α} (hx : key x = k) :
    ∀ (l₁ l₂ : List α), k ∉ l₁.map key → (l₁ ++ x :: l₂).find? (fun z => key z == k) = some x
  | [], _, _ => by simp [hx]
  | a :: l₁, l₂, h => by
    have hne : (key a == k) = false := beq_false_of_ne fun heq => h (heq ▸ List.mem_cons_self)
    simp only [List.cons_append, List.find?, hne]
    exact find?_append_cons_of_not_mem key hx l₁ l₂ fun hm => h (List.mem_cons_of_mem _ hm)

private lemma find?_append_cons_of_ne {κ α : Type} [BEq κ] [LawfulBEq κ] (key : α → κ)
    {k k' : κ} {x : α} (hx : key x = k) (hne : k' ≠ k) :
    ∀ (l₁ l₂ : List α),
      (l₁ ++ x :: l₂).find? (fun z => key z == k') = (l₁ ++ l₂).find? (fun z => key z == k')
  | [], _ => by simp [hx, beq_false_of_ne hne.symm]
  | a :: l₁, l₂ => by
    simp only [List.cons_append, List.find?]
    cases (key a == k')
    · exact find?_append_cons_of_ne key hx hne l₁ l₂
    · rfl

private lemma map_fst_of_mem_support_mapM_key {κ α β : Type} (key : α → κ) (f : α → ProbComp β) :
    ∀ (xs : List α) (tbl : List (κ × (α × β))),
      tbl ∈ (ProbComp.eval (xs.mapM fun x => do let y ← f x; pure (key x, (x, y)))).support →
      tbl.map Prod.fst = xs.map key
  | [], tbl, h => by
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | x :: xs, tbl, h => by
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, ⟨y, _, rfl⟩, tl, htl, rfl⟩
    simp only [List.map_cons, map_fst_of_mem_support_mapM_key key f xs tl htl]

private theorem eval_mapM_lookup_eq_mapM {κ α β : Type} [BEq κ] [LawfulBEq κ]
    (key : α → κ) (f : α → ProbComp β) :
    ∀ (ks : List κ) (xs : List α), (xs.map key).Nodup → ks.Nodup → (∀ k ∈ ks, k ∈ xs.map key) →
      (ProbComp.eval (xs.mapM fun x => do let y ← f x; pure (key x, (x, y)))).map
          (fun tbl => ks.filterMap fun k => tbl.lookup k) =
        ProbComp.eval ((ks.filterMap fun k => xs.find? fun x => key x == k).mapM fun x => do
          let y ← f x; pure (x, y))
  | [], xs, _, _, _ => by
      simp only [List.filterMap_nil, List.mapM_nil, ProbComp.eval_pure]
      exact PMF.map_const _ _
  | k :: ks', xs, hxs, hks, hsub => by
    obtain ⟨hkNot, hks'⟩ := List.nodup_cons.mp hks
    obtain ⟨x, hxMem, hkx⟩ := List.mem_map.mp (hsub k List.mem_cons_self)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hxMem
    have hxs' := hxs
    rw [List.map_append, List.map_cons, List.nodup_append] at hxs'
    have hpreNot : k ∉ pre.map key := fun hm =>
      hxs'.2.2 k hm k (hkx ▸ List.mem_cons_self) rfl
    have hrestNodup : ((pre ++ post).map key).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hxs'.1, (List.nodup_cons.mp hxs'.2.1).2, fun a ha b hb =>
        hxs'.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hsub' : ∀ k' ∈ ks', k' ∈ (pre ++ post).map key := fun k' hk' => by
      have hne : k' ≠ k := fun h => hkNot (h ▸ hk')
      have hm := hsub k' (List.mem_cons_of_mem _ hk')
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hkx hne
      · exact Or.inr h2
    have hfindK : (pre ++ x :: post).find? (fun z => key z == k) = some x :=
      find?_append_cons_of_not_mem key hkx pre post hpreNot
    have hfindRest : ks'.filterMap (fun k' => (pre ++ x :: post).find? (fun z => key z == k')) =
        ks'.filterMap (fun k' => (pre ++ post).find? (fun z => key z == k')) :=
      List.filterMap_congr rfl fun k' hk' =>
        find?_append_cons_of_ne key hkx (fun h => hkNot (h ▸ hk')) pre post
    have hcongr :
        (ProbComp.eval (pre.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
            (fun tblPre => (ProbComp.eval (f x)).bind fun y =>
              (ProbComp.eval (post.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
                fun tblPost => PMF.pure ((k :: ks').filterMap fun k' =>
                  (tblPre ++ (key x, (x, y)) :: tblPost).lookup k')) =
          (ProbComp.eval (pre.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
            (fun tblPre => (ProbComp.eval (f x)).bind fun y =>
              (ProbComp.eval (post.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
                fun tblPost => PMF.pure ((x, y) :: ks'.filterMap fun k' =>
                  (tblPre ++ tblPost).lookup k')) := by
      refine PMF.bind_congr_on_support _ _ _ fun tblPre hpre => ?_
      have hkPre : k ∉ tblPre.map Prod.fst :=
        (map_fst_of_mem_support_mapM_key key f pre tblPre hpre).symm ▸ hpreNot
      congr 1
      funext y
      congr 1
      funext tblPost
      have hlk : (tblPre ++ (key x, (x, y)) :: tblPost).lookup k = some (x, y) := by
        rw [hkx]
        exact lookup_append_cons_of_not_mem tblPre tblPost hkPre
      have hlrest : ks'.filterMap (fun k' => (tblPre ++ (key x, (x, y)) :: tblPost).lookup k') =
          ks'.filterMap (fun k' => (tblPre ++ tblPost).lookup k') :=
        List.filterMap_congr rfl fun k' hk' => by
          have hne : k' ≠ k := fun h => hkNot (h ▸ hk')
          rw [hkx]
          exact lookup_append_cons_of_ne hne tblPre tblPost
      simp only [List.filterMap_cons, hlk, hlrest]
    rw [PMF.map, eval_mapM_append, List.mapM_cons]
    simp only [pmf_norm, Function.comp_def]
    rw [hcongr]
    simp only [List.filterMap_cons, hfindK, hfindRest, List.mapM_cons, pmf_norm]
    have hih := eval_mapM_lookup_eq_mapM key f ks' (pre ++ post) hrestNodup hks' hsub'
    rw [eval_mapM_append] at hih
    simp only [pmf_norm, PMF.map] at hih
    conv_rhs => rw [← hih]
    pmf_swap

private def splitByLengths {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitByLengths ns (xs.drop n)

private lemma splitByLengths_flatten {α : Type} :
    ∀ (ls : List (List α)), splitByLengths (ls.map List.length) ls.flatten = ls
  | [] => rfl
  | l :: ls => by simp [splitByLengths, splitByLengths_flatten ls]

private lemma length_filterMap_lookup {κ α : Type} [BEq κ] [LawfulBEq κ] (tbl : List (κ × α)) :
    ∀ (ks : List κ), (∀ k ∈ ks, k ∈ tbl.map Prod.fst) →
      (ks.filterMap fun k => tbl.lookup k).length = ks.length
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨⟨k', v⟩, hmem, rfl⟩ := List.mem_map.mp (h k List.mem_cons_self)
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.mp
      (List.lookup_isSome_iff.mpr ⟨(k', v), hmem, beq_self_eq_true _⟩)
    simp only [List.filterMap_cons, hv, List.length_cons,
      length_filterMap_lookup tbl ks fun k'' hk'' => h k'' (List.mem_cons_of_mem _ hk'')]

private lemma length_of_mem_support_mapM {α β : Type} (g : α → ProbComp β) :
    ∀ (l : List α) (ys : List β), ys ∈ (ProbComp.eval (l.mapM g)).support → ys.length = l.length
  | [], ys, h => by
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | x :: l, ys, h => by
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, _, tl, htl, rfl⟩
    simp [length_of_mem_support_mapM g l tl htl]

private lemma eval_mapM_splitByLengths {α β : Type} (g : α → ProbComp β) :
    ∀ (ls : List (List α)),
      (ProbComp.eval (ls.flatten.mapM g)).map (splitByLengths (ls.map List.length)) =
        ProbComp.eval (ls.mapM (List.mapM g))
  | [] => by simp [splitByLengths, pmf_norm]
  | l :: ls => by
    simp only [List.flatten_cons, List.map_cons, List.mapM_cons, eval_mapM_append, pmf_norm,
      PMF.map]
    rw [← eval_mapM_splitByLengths g ls]
    simp only [PMF.map, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ys hys => ?_
    congr 1; funext zs
    have hlen : ys.length = l.length := length_of_mem_support_mapM g l ys hys
    simp [splitByLengths, hlen]

private lemma length_dapResolveBatch (uploads : List (DAPBatchReport Measurement Nonce)) :
    ∀ (ids : List (List Byte)),
      (∀ rid ∈ ids, rid ∈ uploads.map DAPBatchReport.reportId) →
      (dapResolveBatch uploads ids).length = ids.length
  | [], _ => rfl
  | rid :: rids, h => by
    obtain ⟨r, hrMem, hrid⟩ := List.mem_map.mp (h rid List.mem_cons_self)
    have hsome : (uploads.find? fun r => r.reportId == rid).isSome = true :=
      List.find?_isSome.mpr ⟨r, hrMem, beq_iff_eq.mpr hrid⟩
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hsome
    simp only [dapResolveBatch, List.filterMap_cons, hr', List.length_cons]
    exact congrArg Nat.succ (length_dapResolveBatch uploads rids fun x hx =>
      h x (List.mem_cons_of_mem _ hx))

private lemma eval_dapVdafBatchPrepWithHonest_eq_sharded
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce)),
      ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam
        batch) =
      (ProbComp.eval (batch.mapM fun rep => do
        let sh ← v.shard rep.measurement rep.nonce; pure (rep, sh))).map
          (dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam)
  | [] => by simp [dapVdafBatchPrepWithHonest, dapPrepShardedBatch, pmf_norm]
  | rep :: rest => by
    simp only [dapVdafBatchPrepWithHonest, List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map]
    congr 1; funext sh
    rw [eval_dapVdafBatchPrepWithHonest_eq_sharded v I j₀ taskId encodePub encodeShare vk aggParam
      rest]
    simp only [PMF.bind_map, Function.comp_def, dapPrepShardedBatch]

private lemma eval_zip_sampleVK_mapM
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) :
    ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce))),
      (ProbComp.eval (plan.mapM fun bp => bp.2.mapM fun rep => do
        let sh ← v.shard rep.measurement rep.nonce; pure (rep, sh))).bind (fun shardedBatches =>
          ProbComp.eval ((plan.zip shardedBatches).mapM fun p => do
            let vk ← v.sampleVerifyKey
            let (trace, payloads) :=
              dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk p.1.1 p.2
            let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
                PrepShare PrepMessage AggShare 2 I :=
              ⟨vk, trace.reportViews, fun j => v.aggregate p.1.1 (trace.outShares j)⟩
            pure (bv, payloads))) =
      ProbComp.eval (plan.mapM fun bp => do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) ←
          dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
        let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I :=
          ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
        pure (bv, payloads))
  | [] => by simp [pmf_norm]
  | bp :: rest => by
    simp only [List.mapM_cons, pmf_norm]
    conv_rhs =>
      enter [2, vk]
      rw [eval_dapVdafBatchPrepWithHonest_eq_sharded]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    rw [← eval_zip_sampleVK_mapM v I j₀ taskId encodePub encodeShare rest]
    simp only [List.zip_cons_cons, List.mapM_cons, pmf_norm]
    pmf_swap

/-- **Single-Upload Disjoint-Batch Reduction:** when every client in `uploads` (distinct
`reportId`s) uploads and shards once, and the collected `batchPlan` satisfies
`BatchCollectionValid minBatchSize` (both within-batch anti-replay `Nodup` and cross-batch
`Pairwise List.Disjoint`), every selected report is consumed at most once (`List.nodup_flatten`),
so `dapSingleUploadMultiBatchTranscript` has the exact same distribution as independent per-batch
sharding (`dapRealMultiBatchTranscript`) over the resolved batches. -/
theorem eval_dapSingleUploadMultiBatchTranscript_eq_real
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (minBatchSize : ℕ)
    (uploads : List (DAPBatchReport Measurement Nonce))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
    (batchPlan : List (AggParam × List (List Byte)))
    (hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
    (hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)) :
    ProbComp.eval (dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeBatchViews uploads batchPlan) =
      ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeBatchViews (batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2))) := by
  let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
  let mkBatch : (AggParam × List (DAPBatchReport Measurement Nonce)) ×
      List (DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2) →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload) := fun p => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) :=
      dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk p.1.1 p.2
    pure (⟨vk, trace.reportViews, fun j => v.aggregate p.1.1 (trace.outShares j)⟩, payloads)
  have hFlatNodup : (batchPlan.map Prod.snd).flatten.Nodup :=
    List.nodup_flatten.mpr ⟨fun b hb => (hDisjoint.1 b hb).2, hDisjoint.2⟩
  have hFlatInPool : ∀ rid ∈ (batchPlan.map Prod.snd).flatten,
      rid ∈ uploads.map DAPBatchReport.reportId := by
    intro rid hrid
    obtain ⟨b, hb, hridb⟩ := List.mem_flatten.mp hrid
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hb
    exact hInPool bp hbp rid hridb
  have hLookup := eval_mapM_lookup_eq_mapM DAPBatchReport.reportId
    (fun r => v.shard r.measurement r.nonce) (batchPlan.map Prod.snd).flatten uploads
    hPoolNodup hFlatNodup hFlatInPool
  have hLens :
      (resolvedPlan.map fun bp => bp.2.length) = (batchPlan.map fun bp => bp.2.length) := by
    simp only [resolvedPlan, List.map_map, Function.comp_def]
    exact List.map_congr_left fun bp hbp => length_dapResolveBatch uploads bp.2 (hInPool bp hbp)
  have hBatches :
      (ProbComp.eval (uploads.mapM fun r => do
        let sh ← v.shard r.measurement r.nonce; pure (r.reportId, (r, sh)))).map
          (fun tbl => batchPlan.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid) =
        ProbComp.eval (resolvedPlan.mapM fun bp => bp.2.mapM fun r => do
          let sh ← v.shard r.measurement r.nonce; pure (r, sh)) := by
    have hL : (ProbComp.eval (uploads.mapM fun r => do
        let sh ← v.shard r.measurement r.nonce; pure (r.reportId, (r, sh)))).map
          (fun tbl => batchPlan.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid) =
        ((ProbComp.eval (uploads.mapM fun r => do
          let sh ← v.shard r.measurement r.nonce; pure (r.reportId, (r, sh)))).map
            (fun tbl => (batchPlan.map Prod.snd).flatten.filterMap fun rid => tbl.lookup rid)).map
            (splitByLengths ((batchPlan.map Prod.snd).map List.length)) := by
      rw [PMF.map_comp]
      refine PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
      have hkeys := map_fst_of_mem_support_mapM_key DAPBatchReport.reportId
        (fun r => v.shard r.measurement r.nonce) uploads tbl htbl
      have hlenEq : (batchPlan.map Prod.snd).map List.length =
          (batchPlan.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid).map List.length := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left fun bp hbp => (length_filterMap_lookup tbl bp.2 fun rid hrid =>
          hkeys.symm ▸ hInPool bp hbp rid hrid).symm
      dsimp only [Function.comp_def]
      rw [hlenEq, List.filterMap_flatten]
      simpa only [List.map_map, Function.comp_def] using congrArg PMF.pure
        (splitByLengths_flatten
          (batchPlan.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid)).symm
    rw [hL, hLookup, show ((batchPlan.map Prod.snd).map List.length) =
        ((resolvedPlan.map Prod.snd).map List.length) by
          simpa only [List.map_map, Function.comp_def] using hLens.symm,
      show ((batchPlan.map Prod.snd).flatten.filterMap fun rid =>
          uploads.find? fun r => r.reportId == rid) =
        (resolvedPlan.map Prod.snd).flatten by
          simp [resolvedPlan, dapResolveBatch, List.filterMap_flatten, List.map_map,
            Function.comp_def],
      eval_mapM_splitByLengths]
    simp only [List.mapM_map, Function.comp_def]
  have hzipEq : ∀ (tbl : List (List Byte × (DAPBatchReport Measurement Nonce ×
      VDAF.ShardOutput PublicShare InputShare 2))),
      (batchPlan.mapM fun bp => do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) := dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk bp.1
          (bp.2.filterMap fun rid => tbl.lookup rid)
        pure (⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩, payloads)) =
      (resolvedPlan.zip (batchPlan.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid)).mapM
        mkBatch := by
    intro tbl
    have haux : ∀ (ps : List (AggParam × List (List Byte))),
        (ps.mapM fun bp => do
          let vk ← v.sampleVerifyKey
          let (trace, payloads) := dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk bp.1
            (bp.2.filterMap fun rid => tbl.lookup rid)
          pure (⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩, payloads)) =
        ((ps.map fun bp => (bp.1, dapResolveBatch uploads bp.2)).zip
          (ps.map fun bp => bp.2.filterMap fun rid => tbl.lookup rid)).mapM mkBatch := fun ps => by
      induction ps with
      | nil => rfl
      | cons bp ps ih => simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih, mkBatch]
    exact haux batchPlan
  simp only [dapSingleUploadMultiBatchTranscript, dapRealMultiBatchTranscript, pmf_norm]
  simp_rw [hzipEq]
  rw [← eval_zip_sampleVK_mapM v I j₀ taskId encodePub encodeShare resolvedPlan, ← hBatches]
  simp only [pmf_norm, Function.comp_def, mkBatch]

private theorem dapVdafBatchPrepWithHonest_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce))
      (res : VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload),
      res ∈ (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).support →
      res.2.length = batch.length ∧
      res.2.map (fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩) =
        dapDummyPayloadsOfBatchView taskId encodePub dummyShare batch res.1.reportViews ∧
      ∀ p ∈ res.2, ∃ sh, p.honestShareBits = encodeShare sh
  | [], res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | rep :: rest, res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨sh, _, tail, htail, rfl⟩
    obtain ⟨hlen, hmap, hsh⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
      encodeShare dummyShare vk aggParam rest tail htail
    refine ⟨by simp [hlen], by simp [dapDummyPayloadsOfBatchView, hmap], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨sh.inputShares j₀, rfl⟩
    · exact hsh p hp'

private theorem dapVdafBatchPrepWithHonest_map_fst
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce)),
      (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).map Prod.fst =
      ProbComp.eval (v.runBatchPrep I vk aggParam (batch.map toVdafReport))
  | [] => by simp [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, pmf_norm]
  | rep :: rest => by
    simp only [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, List.map_cons, toVdafReport,
      pmf_norm, PMF.map_bind]
    congr 1; funext sh
    rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk aggParam rest]
    simp only [PMF.bind_map, Function.comp_def]
    rfl

private theorem dapEncryptPayloadsDummy_map_dummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool) :
    ∀ (payloads : List DAPEncryptedPayload),
      dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon payloads =
        dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
          (payloads.map fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩)
  | [] => rfl
  | p :: ps => by
    have ih := dapEncryptPayloadsDummy_map_dummy E ks aead labelBits targetRole dummyShare pkHon ps
    simp only [dapEncryptPayloadsDummy, List.map_cons, List.mapM_cons] at ih ⊢
    rw [ih]
    rfl

/-- **VDAF simulation hop for dummy-encrypted multi-batch DAP transcripts:** once all honest
aggregator shares are replaced by `dummyShare` under HPKE encryption, any `1`-private VDAF
simulator `sim` induces the exact same `dapMultiReportDummyView` distribution on valid batches
as the real multi-batch transcript `dapRealMultiBatchTranscript`. -/
theorem eval_dapMultiReportDummyView_real_eq_ideal
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (hSim : ∀ (aggParam : AggParam) (reports : List (VDAF.Report Measurement Nonce)),
      (∀ r ∈ reports, valid aggParam r.measurement) →
      ProbComp.eval (v.realBatchView I aggParam reports) =
        ProbComp.eval (sim aggParam (reports.map VDAF.Report.nonce)
          (aggFn aggParam (reports.map VDAF.Report.measurement))))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (hValid : ∀ bp ∈ batchPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement) :
    ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare encodeBatchViews
          batchPlan)) =
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare encodeBatchViews
          batchPlan)) := by
  let strip := fun p : DAPEncryptedPayload =>
    (⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩ : DAPEncryptedPayload)
  let realOne : (AggParam × List (DAPBatchReport Measurement Nonce)) →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload) := fun bp => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) ←
      dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
    pure (⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩, payloads)
  let idealOne : (AggParam × List (DAPBatchReport Measurement Nonce)) →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload) := fun bp => do
    let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
      (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
    pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)
  have hOne (bp : AggParam × List (DAPBatchReport Measurement Nonce))
      (hbp : ∀ r ∈ bp.2, valid bp.1 r.measurement) :
      (ProbComp.eval (realOne bp)).map (fun x => (x.1, x.2.map strip)) =
        ProbComp.eval (idealOne bp) := by
    have h1 : (ProbComp.eval (realOne bp)).map (fun x => (x.1, x.2.map strip)) =
        (ProbComp.eval (v.realBatchView I bp.1 (bp.2.map toVdafReport))).map fun bv =>
          (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews) := by
      simp only [realOne, VDAF.realBatchView, pmf_norm, PMF.map_bind, PMF.pure_map]
      congr 1; funext vk
      rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk bp.1 bp.2]
      simp only [PMF.map, pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
      simp only [(dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub encodeShare
        dummyShare vk bp.1 bp.2 res hres).2.1, strip]
    rw [h1, hSim bp.1 (bp.2.map toVdafReport) (fun r hr =>
      let ⟨rep, hrep, heq⟩ := List.mem_map.mp hr; heq ▸ hbp rep hrep)]
    simp only [idealOne, List.map_map, Function.comp_def, toVdafReport, pmf_norm, PMF.map]
  have hmapM : ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce))),
      (∀ bp ∈ plan, ∀ r ∈ bp.2, valid bp.1 r.measurement) →
      (ProbComp.eval (plan.mapM realOne)).map (List.map fun x => (x.1, x.2.map strip)) =
        ProbComp.eval (plan.mapM idealOne) := fun plan => by
    induction plan with
    | nil => intro _; simp [pmf_norm]
    | cons bp rest ih =>
      intro hvp
      simp only [List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map, List.map_cons]
      rw [← hOne bp (hvp bp List.mem_cons_self),
        ← ih fun bp' hbp' => hvp bp' (List.mem_cons_of_mem bp hbp')]
      simp only [PMF.bind_map, Function.comp_def]
  simp only [dapMultiReportDummyView, dapRealMultiBatchTranscript, dapIdealMultiBatchTranscript,
    pmf_norm]
  congr 1; funext keys
  change (ProbComp.eval (batchPlan.mapM realOne)).bind _ =
    (ProbComp.eval (batchPlan.mapM idealOne)).bind _
  rw [← hmapM batchPlan hValid, PMF.bind_map]
  congr 1; funext rs
  simp only [Function.comp_def, List.map_map]
  rw [dapEncryptPayloadsDummy_map_dummy, List.map_flatten, List.map_map]
  rfl

private theorem dapRealMultiBatchTranscript_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (tr : List Bool × List DAPEncryptedPayload)
    (htr : tr ∈ (ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
      encodeBatchViews batchPlan)).support) :
    tr.2.length = (batchPlan.map fun bp => bp.2.length).sum ∧
    ∀ p ∈ tr.2, ∃ sh, p.honestShareBits = encodeShare sh := by
  have haux : ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
      (rs : List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I × List DAPEncryptedPayload)),
      rs ∈ (ProbComp.eval (plan.mapM fun bp => do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) ←
          dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
        let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I :=
          ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
        pure (bv, payloads))).support →
      (rs.map Prod.snd).flatten.length = (plan.map fun bp => bp.2.length).sum ∧
      ∀ p ∈ (rs.map Prod.snd).flatten, ∃ sh, p.honestShareBits = encodeShare sh := fun plan => by
    induction plan with
    | nil =>
      intro rs hrs
      simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrs
      subst hrs; exact ⟨rfl, fun _ h => nomatch h⟩
    | cons bp rest ih =>
      intro rs hrs
      simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hrs
      rcases hrs with ⟨hd, ⟨vk, _, res, hres, rfl⟩, tl, htl, rfl⟩
      obtain ⟨hlenHd, _, hshHd⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
        encodeShare [] vk bp.1 bp.2 res hres
      obtain ⟨hlenTl, hshTl⟩ := ih tl htl
      exact ⟨by simp [hlenHd, hlenTl], fun p hp =>
        (List.mem_append.mp (by simpa using hp)).elim (hshHd p) (hshTl p)⟩
  simp only [dapRealMultiBatchTranscript, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at htr
  rcases htr with ⟨rs, hrs, rfl⟩
  exact haux batchPlan rs hrs

/-- **Fixed-instance concrete end-to-end single-upload DAP privacy and anti-replay batch isolation
bound (lemma):** given any 2-aggregator `1`-private VDAF `v` (`hPriv`) and static corrupt coalition
`I` with honest aggregator `j₀ ∉ I`, there exists a single ideal simulator `sim` (receiving only
per-batch aggregation parameters, nonces, and ideal aggregates, and independent of the HPKE
primitives, encodings, upload pool `uploads`, batch plan `batchPlan`, and distinguisher `D`) such
that for every choice of HPKE components, encodings, distinct-`reportId` upload pool `uploads`,
static disjoint `batchPlan` satisfying `BatchCollectionValid minBatchSize` (`hDisjoint`), and
passive static-batch distinguisher `D`, the distinguishing advantage between the real single-upload
DAP multi-batch view and the ideal multi-batch view is bounded by the sum over all `N` selected
reports of the single-report DAP confidentiality advantages of the 0-query reduction
`dapMultiReportHpkeRed`. (Fixed-instance concrete bound lemma, not an asymptotic `Negligible`
security theorem.) -/
theorem dap_endToEnd_privacy_le
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (hPriv : v.IsTPrivate 1 valid aggFn)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hj₀ : j₀ ∉ I) :
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare 2 I),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits : List Bool) (dummyShare : List Bool)
        (validShare : List Bool → List Bool → Bool)
        (taskId : List Bool) (encodePub : PublicShare → List Bool)
        (encodeShare : InputShare → List Bool)
        (_hValidShare : ∀ sh : InputShare, validShare (encodeShare sh) dummyShare = true)
        (encodeBatchViews :
          List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I) → List Bool)
        (minBatchSize : ℕ)
        (uploads : List (DAPBatchReport Measurement Nonce))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (AggParam × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 →
          valid bp.1 r.measurement)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeBatchViews uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let idealTr := dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare
        encodeBatchViews resolvedPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin (batchPlan.map fun bp => bp.2.length).sum,
          Experiment.advantage
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) false)
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) true) := by
  have hI : I.card ≤ 1 := by
    have hsub : I ⊆ Finset.univ.erase j₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hx), Finset.mem_univ x⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j₀)] using Finset.card_le_card hsub
  obtain ⟨sim, hSim⟩ := hPriv I hI
  refine ⟨sim, fun E ks aead labelBits dummyShare validShare taskId encodePub encodeShare
    hValidShare encodeBatchViews minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas D => ?_⟩
  dsimp only
  set singleTr := dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
    encodeBatchViews uploads batchPlan
  set resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
  have hSingleEq := eval_dapSingleUploadMultiBatchTranscript_eq_real v I j₀ taskId encodePub
    encodeShare encodeBatchViews minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
  have hSumEq : (resolvedPlan.map fun bp => bp.2.length).sum =
      (batchPlan.map fun bp => bp.2.length).sum :=
    congrArg List.sum (by
      simp only [resolvedPlan, List.map_map, Function.comp_def]
      exact List.map_congr_left fun bp hbp => length_dapResolveBatch uploads bp.2 (hInPool bp hbp))
  have hSupp := fun tr htr => dapRealMultiBatchTranscript_support v I j₀ taskId encodePub
    encodeShare encodeBatchViews resolvedPlan tr (hSingleEq ▸ htr)
  have hHop1 := dap_multiReport_hpke_hybrid_le E ks aead labelBits (Role.ofAggIndex j₀)
    dummyShare validShare singleTr D _ (fun tr htr => (hSupp tr htr).1.trans hSumEq)
    (fun tr htr p hp => let ⟨sh, hsh⟩ := (hSupp tr htr).2 p hp; hsh ▸ hValidShare sh)
  have hValidRes : ∀ bp ∈ resolvedPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement := by
    intro bp hbp r hr
    obtain ⟨bp₀, hbp₀, rfl⟩ := List.mem_map.mp hbp
    obtain ⟨rid, hrid, hfind⟩ := List.mem_filterMap.mp hr
    have hbeq := List.find?_some hfind
    exact hValidMeas bp₀ hbp₀ r (List.mem_of_find?_eq_some hfind) (beq_iff_eq.mp hbeq ▸ hrid)
  have hHop2Eq :
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare singleTr >>= D) =
        ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare (dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare
            encodeBatchViews resolvedPlan) >>= D) := by
    have hD1 : ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
        dummyShare singleTr) =
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
        dummyShare (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
          encodeBatchViews resolvedPlan)) := by
      simp only [dapMultiReportDummyView, ProbComp.eval_bind, singleTr, resolvedPlan, hSingleEq]
    simpa only [ProbComp.eval_bind, hD1] using
      congrArg (·.bind fun x => ProbComp.eval (D x))
        (eval_dapMultiReportDummyView_real_eq_ideal E ks aead labelBits (Role.ofAggIndex j₀)
          dummyShare v I j₀ valid aggFn sim hSim taskId encodePub encodeShare encodeBatchViews
          resolvedPlan hValidRes)
  simpa only [hHop2Eq] using hHop1

/-- **Fixed-instance concrete end-to-end single-challenge `Prio3` IT core + `HPKE` single-upload
DAP privacy bound (lemma):** composes `VDAF.prio3SingleChallengeCore_semiHonest_privacy`
(`VDAF.Prio3`, intermediate single-challenge IT core under `#18077`, not full computational CFRG
`Prio3`) and `dap_reportConf_adv_le` (`HPKE.BaseSecurity`) via
`dap_endToEnd_privacy_le` on the single-upload pool model (`dapSingleUploadMultiBatchTranscript`),
genuinely consuming `hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)`.
The simulator `sim` is quantified immediately after `(flp, truncate, I, j₀, hj₀)` and is independent
of the HPKE primitives, encodings, upload pool `uploads`, batch plan `batchPlan`, and distinguisher
`D`. Because `dapMultiReportHpkeRed` makes `0` Phase-1 decryption queries (`q₁ = 0`), the Phase-1
ciphertext-guessing term vanishes (`2 * 0 * γ = 0`), bounding the fixed-instance advantage for every
passive static-batch distinguisher `D` by the sum over all `N` selected reports of
`2 * Adv_KEM + 2 * Adv_KDF + Adv_AEAD`. (Fixed-instance concrete bound lemma, not an asymptotic
`Negligible` security theorem.) -/
theorem dap_prio3_endToEnd_privacy_le
    {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
    {inputLen numMul : ℕ}
    (flp : FLP F inputLen numMul) (truncate : (Fin inputLen → F) →+ Agg)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hj₀ : j₀ ∉ I) :
    ∃ sim : Unit → List Unit → Agg →
        ProbComp (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
          (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (_hCorr : E.Correct)
        (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits : List Bool) (dummyShare : List Bool)
        (validShare : List Bool → List Bool → Bool)
        {ssLen knCap pad : ℕ}
        (_hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
        (_hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
        (_hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
          (encProd encBits encBits kn).length ≤ knCap)
        (_hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
        (taskId : List Bool)
        (encodeShare : Prio3InputShare F inputLen numMul → List Bool)
        (_hValidShare : ∀ sh, validShare (encodeShare sh) dummyShare = true)
        (encodeBatchViews :
          List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
            (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I) → List Bool)
        (minBatchSize : ℕ)
        (uploads : List (DAPBatchReport (Fin inputLen → F) Unit))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (Unit × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 →
          flp.circuit.Valid r.measurement)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp truncate 2)
        I j₀ taskId
        (fun _ => []) encodeShare encodeBatchViews uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let idealTr := dapIdealMultiBatchTranscript I (fun _ ms => (ms.map truncate).sum) sim taskId
        (fun _ => []) dummyShare encodeBatchViews resolvedPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin (batchPlan.map fun bp => bp.2.length).sum,
          let A := dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
            realTr idx.val D
          (2 * Experiment.advantage
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) false)
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) true) +
            2 * Experiment.advantage
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) false)
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) true) +
            Experiment.advantage
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) false)
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) true)) := by
  obtain ⟨sim, hE2E⟩ := dap_endToEnd_privacy_le
    (prio3SingleChallengeCore flp truncate 2) (fun _ x => flp.circuit.Valid x)
    (fun _ ms => (ms.map truncate).sum)
    (prio3SingleChallengeCore_semiHonest_privacy flp truncate 2) I j₀ hj₀
  refine ⟨sim, fun E hCorr sampleSS sampleKN ks aead labelBits dummyShare validShare
    {ssLen knCap pad} hSSLen hKnCap hKnSupp hPtLen taskId encodeShare hValidShare
    encodeBatchViews minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas D => ?_⟩
  refine (hE2E E ks aead labelBits dummyShare validShare taskId (fun _ => []) encodeShare
    hValidShare encodeBatchViews minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas D).trans (Finset.sum_le_sum fun idx _ => ?_)
  have hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ ((1 : ℝ≥0) : ℝ) :=
    fun _ _ _ => Game.succProbability_le_one _
  have hRep := dap_reportConf_adv_le E hCorr sampleSS sampleKN ks aead labelBits
    (Role.ofAggIndex j₀) validShare
    (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
      (dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp truncate 2) I j₀ taskId
        (fun _ => [])
        encodeShare encodeBatchViews uploads batchPlan) idx.val D)
    (isQueryBounded_dapMultiReportHpkeRed_choose E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare _ idx.val D)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using hRep

end EndToEndPrivacy

-- Non-vacuity check 1: `dap_reportConf_adv_le` + all 6 PPT/oracle-PPT certificates on a concrete
-- bit-level KEM/KDF/AEAD and non-trivial 1-query `DAPReportConfAdv`.
private example :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => pure ([true], [false, true])
        decaps := fun _ _ => some [false, true] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let A : DAPReportConfAdv :=
      { choose := fun pk => do
          let r ← List.take 2 <$>
            ProbOracleComp.query ((), encDAPReportQuery ⟨pk, [], [], [], [false, false]⟩)
          pure ⟨[false, false], [true, true], [true], [false], [true], r⟩
        guess := fun _ _ ct => pure (ct.headD false) }
    IsOraclePPTOn encBits encHPKEBaseChoice (dapToHpkeBaseAdv [true] .helper 2 A).choose ∧
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapToHpkeBaseAdv [true] .helper 2 A).guess p.1 p.2.1 p.2.2) ∧
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed ks aead [true] .helper (fun a b => a.length == b.length) 2 2 A) ∧
    IsOraclePPTOn encUnit encBool
      (fun _ => dapKdfRed E ks aead [true] .helper (fun a b => a.length == b.length) 16 2 A) ∧
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed E ks (pure ([false, true], [false])) aead [true] .helper 2 A).choose) ∧
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed E ks (pure ([false, true], [false])) aead [true] .helper 2 A).guess
        p.1 p.2) := by
  intro E ks aead A
  have hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt [ks]
  have hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits encBits := by realize_ppt [aead]
  have hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits (encSilentOption encBits) := by
    realize_ppt [aead]
  have hVal : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == p.2.length)
      (encProd encBits encBits) encBool := by realize_ppt
  have hKG : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen) := by realize_ppt [E]
  have hEn : IsPPTOn encBits (encProd encBits encBits) E.encaps := by realize_ppt [E]
  have hDe : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by realize_ppt [E]
  have hCh : IsOraclePPTOn encBits encDAPReportChoice A.choose := by realize_ppt [A]
  have hGu : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2) := by
    realize_ppt [A]
  exact ⟨isOraclePPTOn_dapToHpkeBaseAdv_choose [true] .helper 2 A hCh,
    isOraclePPTOn_dapToHpkeBaseAdv_guess [true] .helper 2 A hGu,
    isOraclePPTOn_dapKemRed ks aead [true] .helper _ 2 2 A hKs hEnc hDec hVal hCh hGu,
    isOraclePPTOn_dapKdfRed E ks aead [true] .helper _ 16 2 A hKG hEn hDe hKs hEnc hDec hVal hCh
      hGu,
    isPPTOn_dapAeadRed_choose E ks (pure ([false, true], [false])) aead [true] .helper 2 A hKG hEn
      hDe hKs hDec hCh,
    isOraclePPTOn_dapAeadRed_guess E ks (pure ([false, true], [false])) aead [true] .helper
      (knCap := 16) 2 A hDe hKs (by realize_ppt) (by simp) hDec hGu⟩

-- Non-vacuity check 2: `isOraclePPTOn_dapMultiReportHpkeRed_{choose,guess}` on a non-constant
-- 2-report probabilistic transcript sampler and a ciphertext-reading distinguisher `D` (note:
-- `prio3SingleChallengeCore` over odd-prime `ZMod 17` is not fair-coin realizable via `IsPPTOn`,
-- so the PPT multi-report reduction certificates apply to fair-coin transcripts).
private example :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => do let r ← BitString.sampleList 2; pure (r, r)
        decaps := fun _ c => some c }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let sampleTr : ProbComp (List Bool × List DAPEncryptedPayload) := do
      let s₀ ← BitString.sampleList 2
      let s₁ ← BitString.sampleList 2
      pure (s₀ ++ s₁, [⟨[true], [false], [true], s₀⟩, ⟨[true], [true], [false], s₁⟩])
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun v => pure (xor (v.2.1.headD false) (((v.2.2.headD ([], [])).2).headD false))
    IsOraclePPTOn encBits encDAPReportChoice
      (dapMultiReportHpkeRed E ks aead [true] .helper [false, false] sampleTr 0 D).choose ∧
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed E ks aead [true] .helper [false, false] sampleTr 0 D).guess
        p.1 p.2.1 p.2.2) := by
  intro E ks aead sampleTr D
  refine ⟨isOraclePPTOn_dapMultiReportHpkeRed_choose E ks aead [true] .helper [false, false]
      sampleTr 0 D (by realize_ppt [E]) (by realize_ppt [ks]) (by realize_ppt [aead])
      (by realize_ppt [sampleTr]),
    isOraclePPTOn_dapMultiReportHpkeRed_guess E ks aead [true] .helper [false, false]
      sampleTr 0 D (by realize_ppt [D])⟩

private theorem dapIdealMultiBatchTranscript_eq_of_public_eq
    {Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepShare PrepMessage AggShare Aggregate : Type}
    (I : Finset (Fin 2)) (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (encodeBatchViews :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) → List Bool)
    {plan₀ plan₁ : List (AggParam × List (DAPBatchReport Measurement Nonce))}
    (h : List.Forall₂ (fun b₀ b₁ =>
      b₀.1 = b₁.1 ∧
      b₀.2.map DAPBatchReport.nonce = b₁.2.map DAPBatchReport.nonce ∧
      b₀.2.map DAPBatchReport.metaBits = b₁.2.map DAPBatchReport.metaBits ∧
      aggFn b₀.1 (b₀.2.map DAPBatchReport.measurement) =
        aggFn b₁.1 (b₁.2.map DAPBatchReport.measurement)) plan₀ plan₁) :
    dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare encodeBatchViews plan₀ =
      dapIdealMultiBatchTranscript I aggFn sim taskId encodePub dummyShare encodeBatchViews
        plan₁ := by
  have hDummy :
      ∀ (l₀ l₁ : List (DAPBatchReport Measurement Nonce))
        (rv : List (VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I)),
        l₀.map DAPBatchReport.metaBits = l₁.map DAPBatchReport.metaBits →
        dapDummyPayloadsOfBatchView taskId encodePub dummyShare l₀ rv =
          dapDummyPayloadsOfBatchView taskId encodePub dummyShare l₁ rv := by
    intro l₀
    induction l₀ with
    | nil =>
      intro l₁ rv hm
      cases l₁ with
      | nil => rfl
      | cons _ _ => simp at hm
    | cons a as ih =>
      intro l₁ rv hm
      cases l₁ with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hm
        cases rv with
        | nil => rfl
        | cons r rs =>
          simp only [dapDummyPayloadsOfBatchView, List.zip_cons_cons, List.map_cons, hm.1]
          exact congrArg (List.cons _) (ih bs rs hm.2)
  have hMapM :
      plan₀.mapM (fun bp => do
        let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
          (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
        pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)) =
      plan₁.mapM (fun bp => do
        let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
          (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
        pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2
          bv.reportViews)) := by
    induction h with
    | nil => rfl
    | @cons b₀ b₁ t₀ t₁ hhead _ ih =>
      obtain ⟨hap, hnonce, hmeta, hagg⟩ := hhead
      have hStep :
          (do
            let bv ← sim b₀.1 (b₀.2.map DAPBatchReport.nonce)
              (aggFn b₀.1 (b₀.2.map DAPBatchReport.measurement))
            pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare b₀.2
              bv.reportViews)) =
          (do
            let bv ← sim b₁.1 (b₁.2.map DAPBatchReport.nonce)
              (aggFn b₁.1 (b₁.2.map DAPBatchReport.measurement))
            pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare b₁.2
              bv.reportViews)) := by
        rw [hagg, hap, hnonce]
        congr 1
        funext bv
        rw [hDummy b₀.2 b₁.2 bv.reportViews hmeta]
      simp only [List.mapM_cons, hStep, ih]
  simp only [dapIdealMultiBatchTranscript, hMapM]

-- Positive two-pool witness for hoisted `dap_prio3_endToEnd_privacy_le` over `ZMod 17`
-- (`prio3CountCircuit`): two distinct 4-report pools `uploads₀ ≠ uploads₁` with identical
-- per-batch aggregates, nonces, and metadata are bounded directly against each other via one
-- shared `sim` and `Game.advantage_triangle`.
private example [Fact (Nat.Prime 17)] (flp : FLP (ZMod 17) 1 1)
    (hcirc : flp.circuit = prio3CountCircuit (ZMod 17)) :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => pure ([true], [false, true])
        decaps := fun _ _ => some [false, true] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss.take 2, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let trunc : (Fin 1 → ZMod 17) →+ ZMod 17 :=
      { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let encSh : Prio3InputShare (ZMod 17) 1 1 → List Bool :=
      fun sh => [decide (sh.measurementShare 0 = 0), decide (sh.measurementShare 0 = 1)]
    let encViews :
        List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare (ZMod 17) 1 1)
          (FLPVerifierMsg (ZMod 17)) (FLPVerifierMsg (ZMod 17)) (ZMod 17) 2 {0}) → List Bool :=
      fun bvs => bvs.map fun bv => decide (bv.aggShares ⟨0, by simp⟩ = 0)
    let uploads₀ : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) :=
      [⟨[0], 1, [false], fun _ => 0, ()⟩, ⟨[1], 2, [true], fun _ => 1, ()⟩,
       ⟨[2], 3, [false, true], fun _ => 1, ()⟩, ⟨[3], 4, [true, false], fun _ => 0, ()⟩]
    let uploads₁ : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) :=
      [⟨[0], 1, [false], fun _ => 1, ()⟩, ⟨[1], 2, [true], fun _ => 0, ()⟩,
       ⟨[2], 3, [false, true], fun _ => 0, ()⟩, ⟨[3], 4, [true, false], fun _ => 1, ()⟩]
    let plan : List (Unit × List (List Byte)) := [((), [[0], [1]]), ((), [[2], [3]])]
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun v => pure (xor (v.2.1.headD false) (((v.2.2.headD ([], [])).2).headD false))
    let realTr (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) :=
      dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp trunc 2) {0} 1 [true]
        (fun _ => []) encSh encViews u plan
    let bound (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) : ℝ≥0 :=
      ∑ idx : Fin (plan.map fun bp => bp.2.length).sum,
        let A := dapMultiReportHpkeRed E ks aead [true] (Role.ofAggIndex 1) [false, false]
          (realTr u) idx.val D
        (2 * Experiment.advantage
            (kemIndCcaExperiment E (pure [false, true])
              (dapKemRed ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                2 2 A) false)
            (kemIndCcaExperiment E (pure [false, true])
              (dapKemRed ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                2 2 A) true) +
          2 * Experiment.advantage
            (kdfPrfExperiment ks (pure [false, true]) (pure ([false, true], [false]))
              (dapKdfRed E ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                16 2 A) false)
            (kdfPrfExperiment ks (pure [false, true]) (pure ([false, true], [false]))
              (dapKdfRed E ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                16 2 A) true) +
          Experiment.advantage
            (aeadIndCcaExperiment aead (pure ([false, true], [false]))
              (fun a b => a.length == b.length)
              (dapAeadRed E ks (pure ([false, true], [false])) aead [true] (Role.ofAggIndex 1)
                2 A) false)
            (aeadIndCcaExperiment aead (pure ([false, true], [false]))
              (fun a b => a.length == b.length)
              (dapAeadRed E ks (pure ([false, true], [false])) aead [true] (Role.ofAggIndex 1)
                2 A) true))
    uploads₀ ≠ uploads₁ ∧
      Game.advantage
        (ProbComp.eval (dapMultiReportView E ks aead [true] (Role.ofAggIndex 1)
          (realTr uploads₀) >>= D))
        (ProbComp.eval (dapMultiReportView E ks aead [true] (Role.ofAggIndex 1)
          (realTr uploads₁) >>= D)) ≤
        bound uploads₀ + bound uploads₁ := by
  intro E ks aead trunc encSh encViews uploads₀ uploads₁ plan D realTr bound
  have hval (x : ZMod 17) (hx : x = 0 ∨ x = 1) : flp.circuit.Valid (fun _ : Fin 1 => x) := by
    rw [hcirc]
    rcases hx with rfl | rfl <;>
      simp [prio3CountCircuit, ValidityCircuit.Valid, ValidityCircuit.leftWire,
        ValidityCircuit.rightWire, ValidityCircuit.targetWire, ValidityCircuit.leftLin,
        ValidityCircuit.rightLin, ValidityCircuit.targetLin]
  obtain ⟨sim, hSim⟩ := dap_prio3_endToEnd_privacy_le flp trunc {0} 1 (by decide)
  have hInst := fun (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) hnd hin hvm =>
    hSim E (fun _ _ _ he => congrArg some (congrArg Prod.snd (by simpa [E] using he)).symm)
      (pure [false, true]) (pure ([false, true], [false])) ks aead [true] [false, false]
      (fun a b => a.length == b.length) (ssLen := 2) (knCap := 16) (pad := 2)
      (fun _ _ _ h => (Option.some.inj h) ▸ by decide)
      (fun ss _ => by
        simp [ks, encProd, encBits]
        omega)
      (fun _ hkn => (by simpa using hkn : _ = ([false, true], [false])) ▸ by decide)
      (fun _ _ _ _ _ h => (Option.some.inj h) ▸ by simp)
      [true] encSh (fun _ => rfl) encViews 2 u hnd plan hin
      ⟨by simp [plan], by simp [plan, List.Disjoint]⟩ hvm D
  have h0 := hInst uploads₀ (by simp [uploads₀]) (by simp [plan, uploads₀])
    (fun _ _ r hr _ => by
      simp only [uploads₀, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        first | exact hval 0 (Or.inl rfl) | exact hval 1 (Or.inr rfl))
  have h1 := hInst uploads₁ (by simp [uploads₁]) (by simp [plan, uploads₁])
    (fun _ _ r hr _ => by
      simp only [uploads₁, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        first | exact hval 0 (Or.inl rfl) | exact hval 1 (Or.inr rfl))
  have hIdealEq := dapIdealMultiBatchTranscript_eq_of_public_eq
    {0} (fun _ ms => (ms.map trunc).sum) sim [true] (fun _ => []) [false, false] encViews
    (plan₀ := plan.map fun bp => (bp.1, dapResolveBatch uploads₀ bp.2))
    (plan₁ := plan.map fun bp => (bp.1, dapResolveBatch uploads₁ bp.2))
    (by simp [plan, uploads₀, uploads₁, dapResolveBatch, trunc, add_comm])
  dsimp only at h0 h1
  refine ⟨?_, ?_⟩
  · intro heq
    have hhead := congrArg (fun l : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) =>
      (l.headD ⟨[], 0, [], fun _ => 0, ()⟩).measurement 0) heq
    simp [uploads₀, uploads₁] at hhead
  · rw [hIdealEq] at h0
    exact (Game.advantage_triangle _ _ _).trans (add_le_add h0 (Game.advantage_comm _ _ ▸ h1))

-- Negative witness for hoisted `dap_endToEnd_privacy_le`: a non-private 2-aggregator VDAF
-- `v_leak` placing the plaintext measurement `m : Bool` in `publicShare` cannot satisfy the
-- hoisted single-batch conclusion for any simulator `sim`.
private example :
    let v_leak : VDAF 2 Bool Unit Unit Unit Bool Unit Unit Unit Unit Unit Unit Unit :=
      { prepRounds := 0
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨m, fun _ => ()⟩
        prepInit := fun _ _ _ _ _ _ => some ⟨(), ()⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .finish ()
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    ¬ ∃ sim : Unit → List Unit → Unit →
        ProbComp (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits dummyShare : List Bool) (validShare : List Bool → List Bool → Bool)
        (taskId : List Bool) (encodePub : Bool → List Bool) (encodeShare : Unit → List Bool)
        (_hValidShare : ∀ sh : Unit, validShare (encodeShare sh) dummyShare = true)
        (encodeBatchViews :
          List (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}) → List Bool)
        (minBatchSize : ℕ) (uploads : List (DAPBatchReport Bool Unit))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (Unit × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 → True)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript v_leak {0} 1 taskId encodePub encodeShare
        encodeBatchViews uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let idealTr := dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim taskId encodePub
        dummyShare encodeBatchViews resolvedPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex 1) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex 1)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin (batchPlan.map fun bp => bp.2.length).sum,
          Experiment.advantage
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex 1) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex 1) dummyShare realTr
                idx.val D) false)
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex 1) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex 1) dummyShare realTr
                idx.val D) true) := by
  intro v_leak ⟨sim, hSim⟩
  let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
    { keyGen := pure ([], []), encaps := fun _ => pure ([], []), decaps := fun _ _ => some [] }
  let ks : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([], [])
  let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    { encrypt := fun _ _ _ _ => [], decrypt := fun _ _ _ _ => some [] }
  let encViews : List (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}) → List Bool :=
    fun bvs => match bvs with | bv :: _ => (bv.reportViews.map (·.publicShare)) | [] => []
  let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
    fun v => pure (v.2.1.headD false)
  let mkUp (m : Bool) : List (DAPBatchReport Bool Unit) := [⟨[0], 0, [], m, ()⟩]
  have hInst (m : Bool) := hSim E ks aead [] [] (fun _ _ => true) [] (fun b => [b]) (fun _ => [])
    (fun _ => rfl) encViews 1 (mkUp m) (by simp [mkUp]) [((), [[0]])] (by simp [mkUp])
    ⟨by simp, by simp⟩ (fun _ _ _ _ _ => trivial) D
  have hRHS (m : Bool) :
      (∑ idx : Fin ([((), [([0] : List Byte)])].map fun bp => bp.2.length).sum,
        Experiment.advantage
          (dapReportConfExperiment E ks aead [] (Role.ofAggIndex 1) (fun _ _ => true)
            (dapMultiReportHpkeRed E ks aead [] (Role.ofAggIndex 1) []
              (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
                encViews (mkUp m) [((), [[0]])]) idx.val D) false)
          (dapReportConfExperiment E ks aead [] (Role.ofAggIndex 1) (fun _ _ => true)
            (dapMultiReportHpkeRed E ks aead [] (Role.ofAggIndex 1) []
              (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
                encViews (mkUp m) [((), [[0]])]) idx.val D) true)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Game.advantage_self _
  have hReal (m : Bool) :
      ProbComp.eval (dapMultiReportView E ks aead [] (Role.ofAggIndex 1)
        (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
          encViews (mkUp m) [((), [[0]])]) >>= D) = PMF.pure m := by
    simp [dapMultiReportView, dapSingleUploadMultiBatchTranscript, dapEncryptPayloads,
      dapEncryptOnePayload, dapPrepShardedBatch, List.mapM_cons, List.mapM_nil,
      v_leak, E, ks, aead, encViews, D, mkUp, pmf_norm]
  have hIdealEq :
      dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim [] (fun b => [b]) [] encViews
        ([((), [[0]])].map fun bp => (bp.1, dapResolveBatch (mkUp false) bp.2)) =
      dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim [] (fun b => [b]) [] encViews
        ([((), [[0]])].map fun bp => (bp.1, dapResolveBatch (mkUp true) bp.2)) :=
    dapIdealMultiBatchTranscript_eq_of_public_eq {0} (fun _ _ => ()) sim [] (fun b => [b]) []
      encViews (by simp [dapResolveBatch, mkUp])
  have h0 := hInst false
  have h1 := hInst true
  dsimp only at h0 h1
  rw [hReal false, hRHS false, hIdealEq] at h0
  rw [hReal true, hRHS true] at h1
  have hle : Game.advantage (PMF.pure false) (PMF.pure true) ≤ 0 + 0 :=
    (Game.advantage_triangle _ _ _).trans (add_le_add h0 (Game.advantage_comm _ _ ▸ h1))
  have hone : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hle
  norm_num at hle

end Cslib.Crypto.Protocols.DAP
