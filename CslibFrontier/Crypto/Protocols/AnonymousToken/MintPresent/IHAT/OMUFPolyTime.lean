/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.MultiKeyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time `IHAT-OMUF` reduction witnesses for Commit-and-Prove IHAT

This module provides uniform strict-PPT and strict-oracle-PPT word-level realizations, exact law
and dyadic-scaled probability equalities, and an asymptotic `Negligible` headline theorem certifying
all five multishow one-more unforgeability (`IHAT-OMUF`) reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/OMUF.lean`:

1. `ihatOmufSingleKeyForger` → `ihatOmufSingleKeyForgerWord` (reusing
   `Signature.singleKeyOfMultiKeyForgerWord` and `isOraclePPT_singleKeyOfMultiKeyForgerWord` from
   `CslibFrontier/Crypto/Computational/Signature/MultiKeyPolyTime.lean`),
2. `ihatOmufTagCollider` → `ihatOmufTagColliderWord`,
3. `ihatOmufComBinder` → `ihatOmufComBinderWord`,
4. `ihatOmufIssueExtractAdv` → `ihatOmufIssueExtractAdvWord` (syntactically
   extractor-independent),
5. `ihatOmufRedeemExtractAdv` → `ihatOmufRedeemExtractAdvWord` (syntactically
   extractor-independent).

All five word-level reductions operate uniformly for any `cfg : WordIhatConfig`, any unary
polynomial-time anchor-count schedule `numKeys : ℕ → ℕ` (including `numKeys n = 0`), both
proof-bearing (`proofFreeIssue = false`) and proof-free tagged (`proofFreeIssue = true`) issuance
modes, and arbitrary optional wire caps (`maxShowsCap`, `maxAnchorsCap`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatTagCollisionWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatIssueMultiExtractWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatRedeemMultiExtractWordGame`: word-level OMUF,
  tag-collision, and straight-line multi-proof extraction games averaged over
  `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufWordOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runIhatOmufTranscriptWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSignHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufMultiKeyForgerWord`: shared word-level OMUF
  transcript runner and multi-key EUF-CMA reduction.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSingleKeyForgerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufIssueExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufRedeemExtractAdvWord`: the five certified
  word-level OMUF reduction programs.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatOmufSingleKeyForgerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufIssueExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufRedeemExtractAdvWord`: uniform strict
  PPT / oracle-PPT efficiency certificates for all five reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_eufCmaGame_ihatOmufForgerWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatTagCollision_ihatOmufColliderWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_bindingGame_ihatOmufComBinderWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatIssueExtract_ihatOmufAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatRedeemExtract_ihatOmufAdvWord_eq`:
  exact dyadic-scaled / `PMF` law equalities linking each certified word program to its typed
  `CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/OMUF.lean` reduction averaged
  over `cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_ihatOmufWordGame_le`: concrete
  word-level OMUF bound with dyadic factor `dyadicSize (numKeys n)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_ihatOmufWordGame_of_assumptions`: asymptotic
  word-level `IHAT-OMUF` security from `WordSignatureScheme.EUFCMA`, `CommitmentScheme.Binding`,
  and tag-collision and multi-proof extraction negligibility (plus helper bridges
  `ihatTagCollisionIndist_of_com_inj` and `ihatTagCollisionIndist_of_collisionResistantFor`).

## References

* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], Security / Multishow One-More
  Unforgeability (`IHAT-OMUF`).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], Proof-bearing and proof-free tagged IHAT
  issuance modes.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.1
  (Definitions 8.1–8.2), Section 8.12 (Definition 8.8), and Section 13.1 (Definition 13.2).
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Signature (WordMultiKeySignQuery encWordMultiKeySignQuery
  wordMultiKeySignQueryDecoder WordMultiKeyForgery encWordMultiKeyForgery WordMultiKeyForger
  singleKeyOfMultiKeyForger singleKeyOfMultiKeyForgerWord)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Word-level OMUF games and transcript runner -/

/-- Word-level multishow `IHAT-OMUF` game at security parameter `n`: sample `ck ← cfg.com.keyGen n`
and run `IHAT.omufExperiment` for `commitProveIHAT (cfg.toTyped n ck)` across `numKeys n` honest
Anchors against `A.toTyped n ck (numKeys n)`. -/
@[expose] def ihatOmufWordGame (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  IHAT.omufExperiment (commitProveIHAT (cfg.toTyped n ck)) (numKeys n)
    (A.toTyped n ck (numKeys n))

/-- Word-level tag-collision game averaged over `ck ← cfg.com.keyGen n`. -/
@[expose] def ihatTagCollisionWordGame (cfg : WordIhatConfig)
    (B : ℕ → List Bool →
      ProbComp (Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
        IhatTagTuple (List Bool) (List Bool) (List Bool))))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  ihatTagCollisionExperiment (cfg.toTyped n ck) (B n ck)

/-- Word-level multi-proof issuance extraction-failure game averaged over `ck ← cfg.com.keyGen n`.
-/
@[expose] noncomputable def ihatIssueMultiExtractWordGame (cfg : WordIhatConfig)
    (issExtract : ℕ → List Bool → IhatIssueStmt (List Bool) (List Bool) → List Bool →
      Option (IhatIssueWit (List Bool) (List Bool)))
    (B : ℕ → List Bool → ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  multiExtractFailExperiment (cfg.toTyped n ck).mint.issueProof (issExtract n ck) (B n ck)

/-- Word-level multi-proof redemption extraction-failure game averaged over `ck ← cfg.com.keyGen n`.
-/
@[expose] noncomputable def ihatRedeemMultiExtractWordGame (cfg : WordIhatConfig)
    (redExtract : ℕ → List Bool →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
      Option (IhatRedeemWit (List Bool) (List Bool) (List Bool) (List Bool)))
    (B : ℕ → List Bool →
      ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  multiExtractFailExperiment (cfg.toTyped n ck).redeemSys (redExtract n ck) (B n ck)

/-- Stateful local word-level `IHAT-OMUF` issuance oracle over
`keys : List (List Bool × List Bool)`. Out-of-range anchor queries (`q.anchor ≥ keys.length`)
return `encSilentOption encIhatIssueResponse none` without signing or logging. -/
@[expose] def ihatOmufWordOracle (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool)
    (keys : List (List Bool × List Bool)) (req : Unit × List Bool) :
    StateT (List WordIhatIssueRecord) ProbComp (List Bool) := fun log =>
  let q := wordIhatOmufQueryDecoder.decode req.2
  if q.anchor < keys.length then
    if !cfg.issueSys.verify n ck (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩) q.req.proof then
      pure (encSilentOption encIhatIssueResponse none, log)
    else do
      let salt ← cfg.saltSample n
      let σ ← cfg.sig.sign (keys.getD q.anchor ([], [])).2
        (cfg.tag n ck q.req.c salt q.ctxIss)
      return (encSilentOption encIhatIssueResponse (some ⟨salt, σ⟩),
        ⟨q.anchor, q.ctxIss, q.req.c, salt, q.req.proof⟩ :: log)
  else
    pure (encSilentOption encIhatIssueResponse none, log)

/-- Local word-level `IHAT-OMUF` transcript sampler: generates `numKeys n` Anchor key pairs, runs
`A` against `ihatOmufWordOracle`, and returns `(pks, out, log)`. -/
@[expose] def runIhatOmufTranscriptWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) := do
  let keys ← OracleComp.replicate (numKeys n) (cfg.sig.keyGen n)
  let pks := keys.map Prod.fst
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (ihatOmufWordOracle cfg n ck keys))
    (A n (encProd encBits (encList encBits) (ck, pks)))).run []
  return (pks, res.1, res.2)

/-! ### 2. Certified word-level OMUF reduction programs -/

/-- Open stateful `IHAT-OMUF` handler forwarding accepted issuance queries to the external
`WordMultiKeySignQuery` oracle (sampling fresh salt and truncating signature replies to
`sigBound n tgt.length` bits) while logging `List WordIhatIssueRecord`. -/
@[expose] def ihatOmufSignHandlerWord (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (numAnchors : ℕ) (req : Unit × List Bool)
    (log : List WordIhatIssueRecord) :
    FunctionOracleComp Unit (List Bool × List WordIhatIssueRecord) :=
  let q := wordIhatOmufQueryDecoder.decode req.2
  if q.anchor < numAnchors then
    if !cfg.issueSys.verify n ck (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩) q.req.proof then
      pure (encSilentOption encIhatIssueResponse none, log)
    else do
      let salt ← ProbOracleComp.sample (cfg.saltSample n)
      let tgt := cfg.tag n ck q.req.c salt q.ctxIss
      let mq : WordMultiKeySignQuery := ⟨q.anchor, tgt⟩
      let σ ← List.take (sigBound n tgt.length) <$>
        ProbOracleComp.query ((), encWordMultiKeySignQuery mq)
      return (encSilentOption encIhatIssueResponse (some ⟨salt, σ⟩),
        ⟨q.anchor, q.ctxIss, q.req.c, salt, q.req.proof⟩ :: log)
  else
    pure (encSilentOption encIhatIssueResponse none, log)

/-- Word-level `WordMultiKeyForger` realizing `ihatOmufMultiKeyForger` averaged over
`ck ← cfg.com.keyGen n`: samples `ck`, runs `A` via `ihatOmufSignHandlerWord`, extracts a valid
redemption witness whose target was never signed under any matching Anchor key, and outputs the
corresponding `WordMultiKeyForgery`. -/
@[expose] def ihatOmufMultiKeyForgerWord (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) : WordMultiKeyForger :=
  fun n pksWord => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
    let pks := (Decoder.list Decoder.bits).decode pksWord
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatOmufSignHandlerWord cfg sigBound n ck pks.length))
      (A n (encProd encBits (encList encBits) (ck, pks)))).run []
    let out := res.1
    let log := res.2
    let found? := out.redemptions.findSome? fun r =>
      let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
      (ext.redExtract n ck stmt r.req.proof).elim none fun w =>
        if !checkIhatRedeemRel (C := wordIhatCarriers) (cfg.maxShowsCap n) (cfg.maxAnchorsCap n)
              (cfg.deriveNf n) (ihatBlindComOfWord cfg.com n ck)
              (cfg.tag n ck) (cfg.sig.toScheme n) stmt w then none
        else out.anchors[w.anchorIdx]?.elim none fun pkJ =>
          let tgt := cfg.tag n ck
            (cfg.com.eval n ck (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r) w.salt out.ctxIss
          let alreadySigned := log.any fun e =>
            decide (pks.getD e.anchor [] = pkJ ∧ cfg.tag n ck e.c e.salt e.ctxIss = tgt)
          if alreadySigned then none
          else ((List.range pks.length).find? fun k => decide (pks.getD k [] = pkJ)).map
            fun k => (⟨k, tgt, w.sig⟩ : WordMultiKeyForgery)
    return found?.getD ⟨0, [], []⟩

/-- Word-level strict oracle-PPT single-key EUF-CMA forger realizing `ihatOmufSingleKeyForger` via
`Signature.singleKeyOfMultiKeyForgerWord` (handling both `numKeys n = 0` and `numKeys n = m + 1`).
-/
@[expose] noncomputable def ihatOmufSingleKeyForgerWord (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) : Cslib.Crypto.Forger :=
  singleKeyOfMultiKeyForgerWord cfg.sig numKeys sigBound
    (ihatOmufMultiKeyForgerWord cfg sigBound ext A)

/-- Word-level strict-PPT tag-collision reduction realizing `ihatOmufTagCollider` (independent of
`ext.issExtract`). -/
@[expose] def ihatOmufTagColliderWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
      IhatTagTuple (List Bool) (List Bool) (List Bool))) :=
  ihatOmufTagCollider (cfg.toTyped n ck) (numKeys n) (ext.redExtract n ck)
    (A.toTyped n ck (numKeys n))

/-- Word-level strict-PPT commitment-binding reduction realizing `ihatOmufComBinder` against
`cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`. Extracts `ck := dropDelimited ckWord`,
invokes `ihatOmufComBinder`, and encodes the resulting collision messages with `encIhatComMsg`. -/
@[expose] def ihatOmufComBinderWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) :=
  let ck := dropDelimited ckWord
  (fun col => (col.commitment, (encIhatComMsg col.msg₀, col.opening₀),
      (encIhatComMsg col.msg₁, col.opening₁))) <$>
    ihatOmufComBinder (cfg.toTyped n ck) (numKeys n)
      (ext.issExtract n ck) (ext.redExtract n ck) (A.toTyped n ck (numKeys n)) ()

/-- Word-level strict-PPT `NfKey`-only commitment-binding reduction realizing
`ihatOmufNfKeyBinder` against a context-free `nfKeyCom.toCommitmentScheme.bindingGame` when
`cfg.proofFreeIssue = true` (as in `vole-mole-rs` `VOLE-IHAT`, where `Com(r)` ignores `ctx_iss`).
-/
@[expose] def ihatOmufNfKeyBinderWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) :=
  let ck := dropDelimited ckWord
  (fun col => (col.commitment, (col.msg₀, col.opening₀), (col.msg₁, col.opening₁))) <$>
    ihatOmufNfKeyBinder (cfg.toTyped n ck) (numKeys n)
      (ext.issExtract n ck) (ext.redExtract n ck) (A.toTyped n ck (numKeys n)) ()

/-- Extractor-independent word-level strict-PPT issuance extraction-failure adversary realizing
`ihatOmufIssueExtractAdv`. -/
@[expose] def ihatOmufIssueExtractAdvWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)) :=
  ihatOmufIssueExtractAdv (cfg.toTyped n ck) (numKeys n) (A.toTyped n ck (numKeys n))

/-- Extractor-independent word-level strict-PPT redemption extraction-failure adversary realizing
`ihatOmufRedeemExtractAdv`. -/
@[expose] def ihatOmufRedeemExtractAdvWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) :=
  ihatOmufRedeemExtractAdv (cfg.toTyped n ck) (numKeys n) (A.toTyped n ck (numKeys n))

/-! ### 3. Uniform strict-PPT and strict-oracle-PPT certificates -/

private def toWordIssueRecord {N : ℕ} (e : IhatIssueRecord wordIhatCarriers N) :
    WordIhatIssueRecord :=
  ⟨e.anchor.val, e.ctxIss, e.c, e.salt, e.proof⟩

/-- Exact `PMF` law equality equating `runIhatOmufTranscriptWord` with the word projection of
typed `runIhatOmufTranscript` at `cfg.toTyped n ck` and `A.toTyped n ck (numKeys n)`. -/
private theorem eval_runIhatOmufTranscriptWord_eq (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (runIhatOmufTranscriptWord cfg numKeys A n ck) =
      (ProbComp.eval (runIhatOmufTranscript (cfg.toTyped n ck) (numKeys n)
        (A.toTyped n ck (numKeys n)))).map fun ⟨pks, out, log⟩ =>
          (List.ofFn pks, out, log.map toWordIssueRecord) := by
  simp only [runIhatOmufTranscriptWord, runIhatOmufTranscript, WordIhatConfig.toTyped_mint_sig,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    ← OracleComp.map_ofFn_replicateFin,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, WordIhatOmufAdversary.toTyped, ProbOracleComp.runWith_simulate,
    pmf_norm]
  refine congrArg (ProbComp.eval (OracleComp.replicateFin (numKeys n) (cfg.sig.keyGen n))).bind
    (funext fun keys => ?_)
  let pks : Fin (numKeys n) → List Bool := fun k => (keys k).1
  rw [show (List.ofFn keys).map Prod.fst = List.ofFn pks by rw [List.map_ofFn]; rfl]
  have hsim := ProbOracleComp.runWith_map_state (List.map toWordIssueRecord)
    (oracle := fun (req : Unit × List Bool)
        (log : List (IhatIssueRecord wordIhatCarriers (numKeys n))) =>
      ProbOracleComp.runWith
        (fun (q : IHAT.OmufQuery wordIhatTypes (numKeys n)) l =>
          ProbComp.eval (((ihatOmufSignHandler (cfg.toTyped n ck) (numKeys n) q).run l).run
            fun sq => cfg.sig.sign (keys sq.slot).2 sq.msg))
        (let q := wordIhatOmufQueryDecoder.decode req.2
         if h : q.anchor < numKeys n then
           encSilentOption encIhatIssueResponse <$>
             ProbOracleComp.query ⟨⟨q.anchor, h⟩, q.req, q.ctxIss⟩
         else pure (encSilentOption encIhatIssueResponse none)) log)
    (oracle' := fun req log =>
      ProbComp.eval (ihatOmufWordOracle cfg n ck (List.ofFn keys) req log))
    (fun req log => by
      dsimp only [ihatOmufWordOracle]
      set q := wordIhatOmufQueryDecoder.decode req.2
      by_cases hlt : q.anchor < numKeys n
      · simp only [hlt, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ihatOmufSignHandler, WordIhatConfig.toTyped_mint_tag,
          WordIhatConfig.toTyped_mint_saltSample, StateT.run]
        rw [WordIhatConfig.toTyped_mint_issueProof_verify]
        cases cfg.issueSys.verify n ck (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩) q.req.proof with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.pure_map,
            Prod.map_apply, id_eq]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
            ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
            List.getD_ofFn_of_lt keys hlt, pmf_norm, PMF.map_bind, PMF.pure_map, Prod.map_apply,
            id_eq, List.map_cons, toWordIssueRecord]
      · simp only [hlt, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure,
          pmf_norm, PMF.pure_map])
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks))) []
  rw [show ([] : List WordIhatIssueRecord) =
      ([] : List (IhatIssueRecord wordIhatCarriers (numKeys n))).map toWordIssueRecord from rfl,
    ← hsim, PMF.bind_map]
  rfl

private theorem computableInPolyTime_ihatTagDistinct {γ : Type} {encIn : γ ↪ List Bool}
    (proofFreeIssue : Bool)
    {p₁ p₂ : γ → IhatTagTuple (List Bool) (List Bool) (List Bool)}
    (hp₁ : ComputableInPolyTime p₁ encIn encIhatTagTuple)
    (hp₂ : ComputableInPolyTime p₂ encIn encIhatTagTuple) :
    ComputableInPolyTime
      (fun x => ihatTagDistinct (C := wordIhatCarriers) proofFreeIssue (p₁ x) (p₂ x))
      encIn encBool := by
  cases proofFreeIssue <;> realize_ppt [ihatTagDistinct]

attribute [local fun_prop] computableInPolyTime_ihatTagDistinct

private theorem exists_issueRecord_growth_bound :
    ∃ c d : ℕ, ∀ (w salt : List Bool),
      let q := wordIhatOmufQueryDecoder.decode w
      2 * (encWordIhatIssueRecord ⟨q.anchor, q.ctxIss, q.req.c, salt, q.req.proof⟩).length + 1 ≤
        16 * (c * (w.length + 1) ^ d) + 8 * salt.length + 64 := by
  obtain ⟨c, d, hdec⟩ := wordIhatOmufQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨c, d, fun w salt => ?_⟩
  have hlen := hdec w
  simp only [encBits_apply] at hlen
  set q := wordIhatOmufQueryDecoder.decode w
  enc_len [encWordIhatOmufQuery_apply, encWordIhatIssueRecord_apply,
    encIhatIssueRequest_apply] at hlen ⊢

/-- `runIhatOmufTranscriptWord` is uniformly strict PPT in `(n, ck)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
private theorem isPPTOn_runIhatOmufTranscriptWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
      (fun p => runIhatOmufTranscriptWord cfg numKeys A p.1 p.2) := by
  obtain ⟨c, d, hgrow⟩ := exists_issueRecord_growth_bound
  obtain ⟨cs, ds, hsalt⟩ := cfg.saltSample_ppt.length_le
  let callerEnc : (ℕ × List Bool) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encList (encProd encBits encBits))
  have hrun : IsPPTOn callerEnc (encProd encIhatOmufOutput (encList encWordIhatIssueRecord))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ihatOmufWordOracle cfg a.1.1 a.1.2 a.2))
        (A a.1.1 (encProd encBits (encList encBits) (a.1.2, a.2.map Prod.fst)))).run []) :=
    hA.run_interpret_preprocess_of_bounded_growth (input := callerEnc)
      (operationEncoding := encUnit) (stateEncoding := encList encWordIhatIssueRecord)
      (handler := fun a req log => ihatOmufWordOracle cfg a.1.1 a.1.2 a.2 req log)
      (prepare := fun a => (a.1.1, encProd encBits (encList encBits) (a.1.2, a.2.map Prod.fst)))
      (initial := fun _ => [])
      (growth := fun a w =>
        16 * (c * (w.length + 1) ^ d) + 8 * (cs * ((callerEnc a).length + 1) ^ ds) + 64)
      (by dsimp only [callerEnc]; realize_ppt)
      (by
        dsimp only [callerEnc, encHandlerCall, ihatOmufWordOracle]
        realize_ppt)
      (by dsimp only [callerEnc]; realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by growth_poly)
      (fun a req log _ res hres => by
        refine ⟨trivial, ?_⟩
        dsimp only [ihatOmufWordOracle] at hres
        split_ifs at hres
        · supp_cases hres with ⟨rfl⟩
          exact Nat.le_add_right _ _
        · supp_cases hres with ⟨salt, hsMem, σ, _, rfl⟩
          have hg := hgrow req.2 salt
          have hs := hsalt a.1.1 salt hsMem
          simp only [encBits_apply, encUnary_apply, List.length_replicate] at hs
          have hna : a.1.1 ≤ (callerEnc a).length := by
            dsimp only [callerEnc]
            enc_len
          have hspow : cs * (a.1.1 + 1) ^ ds ≤ cs * ((callerEnc a).length + 1) ^ ds :=
            Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hna 1) ds)
          enc_len
        · supp_cases hres with ⟨rfl⟩
          exact Nat.le_add_right _ _)
  have _ := cfg.sig.keyGen_ppt
  realize_ppt [runIhatOmufTranscriptWord]

/-- `ihatOmufMultiKeyForgerWord` is uniformly strict oracle PPT whenever `sigBound` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
private theorem isOraclePPT_ihatOmufMultiKeyForgerWord (cfg : WordIhatConfig)
    {sigBound : ℕ → ℕ → ℕ} (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsOraclePPT encWordMultiKeyForgery (ihatOmufMultiKeyForgerWord cfg sigBound ext A) := by
  obtain ⟨c, d, hgrow⟩ := exists_issueRecord_growth_bound
  obtain ⟨cs, ds, hsalt⟩ := cfg.saltSample_ppt.length_le
  let callerEnc : (ℕ × List Bool) × List (List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encList encBits)
  have hrun : IsOraclePPTOn callerEnc (encProd encIhatOmufOutput (encList encWordIhatIssueRecord))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (ihatOmufSignHandlerWord cfg sigBound a.1.1 a.1.2 a.2.length))
        (A a.1.1 (encProd encBits (encList encBits) (a.1.2, a.2)))).run []) :=
    hA.run_interpret_preprocess_open_of_bounded_growth (input := callerEnc)
      (operationEncoding := encUnit) (stateEncoding := encList encWordIhatIssueRecord)
      (handler := fun a req log =>
        ihatOmufSignHandlerWord cfg sigBound a.1.1 a.1.2 a.2.length req log)
      (prepare := fun a => (a.1.1, encProd encBits (encList encBits) (a.1.2, a.2)))
      (initial := fun _ => [])
      (growth := fun a w =>
        16 * (c * (w.length + 1) ^ d) + 8 * (cs * ((callerEnc a).length + 1) ^ ds) + 64)
      (by dsimp only [callerEnc]; realize_ppt)
      (by
        dsimp only [callerEnc, encHandlerCall, ihatOmufSignHandlerWord]
        realize_ppt)
      (by dsimp only [callerEnc]; realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by growth_poly)
      (fun a req log _ res hres => by
        refine ⟨trivial, ?_⟩
        dsimp only [ihatOmufSignHandlerWord] at hres
        split_ifs at hres
        · supp_cases hres [OracleComp.support]
          exact Nat.le_add_right _ _
        · supp_cases hres [OracleComp.support] with ⟨salt, hsMem, _, _, rfl⟩
          change salt ∈ OracleComp.support (ProbOracleComp.sample (cfg.saltSample a.1.1)) at hsMem
          rw [ProbOracleComp.support_sample] at hsMem
          have hg := hgrow req.2 salt
          have hs := hsalt a.1.1 salt hsMem
          simp only [encBits_apply, encUnary_apply, List.length_replicate] at hs
          have hna : a.1.1 ≤ (callerEnc a).length := by
            dsimp only [callerEnc]
            enc_len
          have hspow : cs * (a.1.1 + 1) ^ ds ≤ cs * ((callerEnc a).length + 1) ^ ds :=
            Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hna 1) ds)
          enc_len
        · supp_cases hres [OracleComp.support]
          exact Nat.le_add_right _ _)
  let postIn : ((ℕ × List Bool) × List Bool) ×
      (IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) ↪ List Bool :=
    encProd (encProd (encProd encUnary encBits) encBits)
      (encProd encIhatOmufOutput (encList encWordIhatIssueRecord))
  have hfind : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) ×
          (IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) =>
        x.2.1.redemptions.findSome? fun r =>
          let stmt := IhatRedeemStmt.ofParams (x.2.1.redeemParams r.chal) r.req.nf
          (ext.redExtract x.1.1.1 x.1.2 stmt r.req.proof).elim none fun w =>
            if !checkIhatRedeemRel (C := wordIhatCarriers) (cfg.maxShowsCap x.1.1.1)
                  (cfg.maxAnchorsCap x.1.1.1) (cfg.deriveNf x.1.1.1)
                  (ihatBlindComOfWord cfg.com x.1.1.1 x.1.2)
                  (cfg.tag x.1.1.1 x.1.2) (cfg.sig.toScheme x.1.1.1) stmt w then none
            else x.2.1.anchors[w.anchorIdx]?.elim none fun pkJ =>
              let tgt := cfg.tag x.1.1.1 x.1.2
                (cfg.com.eval x.1.1.1 x.1.2 (encIhatComMsg ⟨w.nfKey, x.2.1.ctxIss⟩) w.r)
                w.salt x.2.1.ctxIss
              let pks := (Decoder.list Decoder.bits).decode x.1.1.2
              let alreadySigned := x.2.2.any fun e =>
                decide (pks.getD e.anchor [] = pkJ ∧
                  cfg.tag x.1.1.1 x.1.2 e.c e.salt e.ctxIss = tgt)
              if alreadySigned then none
              else ((List.range pks.length).find? fun k =>
                decide (pks.getD k [] = pkJ)).map fun k =>
                  (⟨k, tgt, w.sig⟩ : WordMultiKeyForgery))
      postIn (encSilentOption encWordMultiKeyForgery) := by
    refine ComputableInPolyTime.listFindSome?_with (by dsimp only [postIn]; realize_ppt) ?_
    dsimp only [postIn]
    realize_ppt
  have _ := cfg.com.keyGen_ppt
  rw [IsOraclePPT]
  realize_ppt [ihatOmufMultiKeyForgerWord]

/-- `ihatOmufSingleKeyForgerWord` is uniformly strict oracle PPT whenever `numKeys` and `sigBound`
are unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ihatOmufSingleKeyForgerWord (cfg : WordIhatConfig)
    {numKeys : ℕ → ℕ} {sigBound : ℕ → ℕ → ℕ} (ext : WordIhatExtractors)
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsOraclePPT (encProd encBits encBits)
      (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) :=
  Signature.isOraclePPT_singleKeyOfMultiKeyForgerWord cfg.sig hnumKeys hsigBound
    (isOraclePPT_ihatOmufMultiKeyForgerWord cfg ext hsigBound hA)

/-- Framed encoding of an optional pair of colliding IHAT tag inputs. -/
abbrev encIhatTagCollisionOut :
    Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
      IhatTagTuple (List Bool) (List Bool) (List Bool)) ↪
      List Bool :=
  encSilentOption (encProd encIhatTagTuple encIhatTagTuple)

/-- `ihatOmufTagColliderWord` is uniformly strict PPT in `(n, ck)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufTagColliderWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      encIhatTagCollisionOut
      (fun p => ihatOmufTagColliderWord cfg numKeys ext A p.1 p.2) := by
  have htr := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  let postEnc : (ℕ × List Bool) ×
      (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) ↪ List Bool :=
    encProd (encProd encUnary encBits)
      (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
  have hsearch : ComputableInPolyTime
      (fun x : (ℕ × List Bool) ×
          (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) =>
        x.2.2.1.redemptions.findSome? fun r =>
          let stmt := IhatRedeemStmt.ofParams (x.2.2.1.redeemParams r.chal) r.req.nf
          (ext.redExtract x.1.1 x.1.2 stmt r.req.proof).elim none fun w =>
            let p₂ : IhatTagTuple (List Bool) (List Bool) (List Bool) :=
              ⟨cfg.com.eval x.1.1 x.1.2 (encIhatComMsg ⟨w.nfKey, x.2.2.1.ctxIss⟩) w.r,
                w.salt, x.2.2.1.ctxIss⟩
            (x.2.2.2.find? fun e =>
              let p₁ : IhatTagTuple (List Bool) (List Bool) (List Bool) := ⟨e.c, e.salt, e.ctxIss⟩
              ihatTagDistinct (C := wordIhatCarriers) cfg.proofFreeIssue p₁ p₂ &&
                decide (cfg.tag x.1.1 x.1.2 p₁.c p₁.salt p₁.ctxIss =
                  cfg.tag x.1.1 x.1.2 p₂.c p₂.salt p₂.ctxIss)).map
              fun e => (⟨e.c, e.salt, e.ctxIss⟩, p₂))
      postEnc (encSilentOption (encProd encIhatTagTuple encIhatTagTuple)) := by
    refine ComputableInPolyTime.listFindSome?_with (by dsimp only [postEnc]; realize_ppt) ?_
    dsimp only [postEnc]
    realize_ppt
  have hword : IsPPTOn (encProd encUnary encBits) encIhatTagCollisionOut
      (fun p => do
        let (_, out, log) ← runIhatOmufTranscriptWord cfg numKeys A p.1 p.2
        return out.redemptions.findSome? fun r =>
          let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
          (ext.redExtract p.1 p.2 stmt r.req.proof).elim none fun w =>
            let p₂ : IhatTagTuple (List Bool) (List Bool) (List Bool) :=
              ⟨cfg.com.eval p.1 p.2 (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r, w.salt, out.ctxIss⟩
            (log.find? fun e =>
              let p₁ : IhatTagTuple (List Bool) (List Bool) (List Bool) := ⟨e.c, e.salt, e.ctxIss⟩
              ihatTagDistinct (C := wordIhatCarriers) cfg.proofFreeIssue p₁ p₂ &&
                decide (cfg.tag p.1 p.2 p₁.c p₁.salt p₁.ctxIss =
                  cfg.tag p.1 p.2 p₂.c p₂.salt p₂.ctxIss)).map
              fun e => (⟨e.c, e.salt, e.ctxIss⟩, p₂)) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck⟩ => ?_
  simp only [ihatOmufTagColliderWord, ihatOmufTagCollider, pmf_norm]
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg _ (funext fun ⟨_, out, log⟩ => ?_)
  dsimp only [Function.comp_apply]
  congr 2
  funext r
  cases ext.redExtract n ck (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
      r.req.proof with
  | none => rfl
  | some w =>
    dsimp only [Option.elim]
    rw [List.find?_map, Option.map_map]
    rfl

/-- `ihatOmufComBinderWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`) whenever
`numKeys` is unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufComBinderWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => ihatOmufComBinderWord cfg numKeys ext A input.1 input.2) := by
  have htr := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  let postEnc : (ℕ × List Bool) ×
      (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) ↪ List Bool :=
    encProd (encProd encUnary encBits)
      (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
  let issOpens (n : ℕ) (ck : List Bool) (log : List WordIhatIssueRecord) :
      List (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)) :=
    if cfg.proofFreeIssue then []
    else log.filterMap fun e =>
      (ext.issExtract n ck ⟨e.ctxIss, e.c⟩ e.proof).map fun iw => ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩
  let redOpens (n : ℕ) (ck : List Bool) (out : IHAT.OmufOutput wordIhatTypes) :
      List (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)) :=
    out.redemptions.filterMap fun r =>
      (ext.redExtract n ck (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
        r.req.proof).map fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩
  have hiss : ComputableInPolyTime (fun x => issOpens x.1.1 (dropDelimited x.1.2) x.2.2.2)
      postEnc (encList encIhatOpenedMsg) := by
    cases hpf : cfg.proofFreeIssue with
    | true =>
      simpa only [issOpens, hpf, ↓reduceIte] using
        (ComputableInPolyTime.const (encIn := postEnc) (encOut := encList encIhatOpenedMsg) [])
    | false =>
      simp only [issOpens, hpf, Bool.false_eq_true, ↓reduceIte]
      refine computableInPolyTime_filterMapWithInput (by dsimp only [postEnc]; realize_ppt) ?_
      dsimp only [postEnc]
      realize_ppt
  have hred : ComputableInPolyTime (fun x => redOpens x.1.1 (dropDelimited x.1.2) x.2.2.1)
      postEnc (encList encIhatOpenedMsg) := by
    refine computableInPolyTime_filterMapWithInput (by dsimp only [postEnc]; realize_ppt) ?_
    dsimp only [postEnc]
    realize_ppt
  have hcol := computableInPolyTime_findBindingCollision (encIn := postEnc) cfg.com
    (n := fun x => x.1.1) (ck := fun x => dropDelimited x.1.2)
    (opens := fun x =>
      issOpens x.1.1 (dropDelimited x.1.2) x.2.2.2 ++ redOpens x.1.1 (dropDelimited x.1.2) x.2.2.1)
    (by dsimp only [postEnc]; realize_ppt)
    (by dsimp only [postEnc]; realize_ppt)
    (by dsimp only [postEnc]; realize_ppt)
  have hword : IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => do
        let (_, out, log) ← runIhatOmufTranscriptWord cfg numKeys A input.1 (dropDelimited input.2)
        let col? := (findBindingCollision (ihatBlindComOfWord cfg.com input.1
            (dropDelimited input.2)).eval
            (issOpens input.1 (dropDelimited input.2) log ++
              redOpens input.1 (dropDelimited input.2) out)).map fun col =>
          (col.commitment, (encIhatComMsg col.msg₀, col.opening₀),
            (encIhatComMsg col.msg₁, col.opening₁))
        col?.elim
          (do
            let k₀ ← cfg.nfKeyGen input.1
            let r₀ ← cfg.com.openSample input.1
            let m₀ : IhatComMsg (List Bool) (List Bool) := ⟨k₀, out.ctxIss⟩
            return (cfg.com.eval input.1 (dropDelimited input.2) (encIhatComMsg m₀) r₀,
              (encIhatComMsg m₀, r₀), (encIhatComMsg m₀, r₀)))
          pure) := by
    have _ := cfg.nfKeyGen_ppt
    have _ := cfg.com.openSample_ppt
    realize_ppt
  refine hword.congr fun ⟨n, ckWord⟩ => ?_
  set ck := dropDelimited ckWord
  simp only [ihatOmufComBinderWord, ihatOmufComBinder, WordIhatConfig.toTyped_proofFreeIssue,
    WordIhatConfig.toTyped_mint_com, ihatBlindComOfWord, blindComOfWord, pmf_norm, PMF.map_bind]
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨_, out, log⟩ => ?_)
  have hissEq :
      issOpens n ck (log.map toWordIssueRecord) =
      if cfg.proofFreeIssue then [] else log.filterMap fun e =>
        (ext.issExtract n ck ⟨e.ctxIss, e.c⟩ e.proof).map fun iw =>
          ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩ := by
    dsimp only [issOpens]
    cases cfg.proofFreeIssue with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_map]
      rfl
  simp only [Function.comp_apply, hissEq, redOpens]
  cases findBindingCollision (fun m r => cfg.com.eval n ck (encIhatComMsg m) r) _ with
  | none =>
    simp only [Option.map_none, Option.elim, pmf_norm, PMF.map_bind, PMF.pure_map]
    rfl
  | some col =>
    simp only [Option.map_some, Option.elim, pmf_norm, PMF.pure_map]

/-- `ihatOmufNfKeyBinderWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`)
whenever `numKeys` is unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufNfKeyBinderWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => ihatOmufNfKeyBinderWord cfg numKeys ext A input.1 input.2) := by
  have _ := isPPTOn_ihatOmufComBinderWord cfg ext hnumKeys hA
  have hword : IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => do
        let col ← ihatOmufComBinderWord cfg numKeys ext A input.1 input.2
        return (col.1, ((ihatComMsgDecoder.decode col.2.1.1).nfKey, col.2.1.2),
          ((ihatComMsgDecoder.decode col.2.2.1).nfKey, col.2.2.2))) := by
    realize_ppt
  refine hword.congr fun ⟨n, ckWord⟩ => ?_
  simp only [ihatOmufNfKeyBinderWord, ihatOmufNfKeyBinder, ihatOmufComBinderWord, pmf_norm,
    PMF.bind_map, Function.comp_def, ihatComMsgDecoder.decode_enc]
  rfl

/-- `ihatOmufIssueExtractAdvWord` is uniformly strict PPT in `(n, ck)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufIssueExtractAdvWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits) (encList (encProd encIhatIssueStmt encBits))
      (fun p => ihatOmufIssueExtractAdvWord cfg numKeys A p.1 p.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have hword : IsPPTOn (encProd encUnary encBits) (encList (encProd encIhatIssueStmt encBits))
      (fun p => do
        let (_, _, log) ← runIhatOmufTranscriptWord cfg numKeys A p.1 p.2
        return log.map fun e => (⟨e.ctxIss, e.c⟩, e.proof)) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck⟩ => ?_
  simp only [ihatOmufIssueExtractAdvWord, ihatOmufIssueExtractAdv, pmf_norm]
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg _ (funext fun ⟨_, _, log⟩ => ?_)
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- Prefix-free encoding of a list of `(IhatRedeemStmt, proof)` pairs for redemption multi-proof
extraction adversaries. -/
abbrev encIhatRedeemProofList :
    List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool) ↪
      List Bool :=
  encList (encProd encIhatRedeemStmt encBits)

/-- `ihatOmufRedeemExtractAdvWord` is uniformly strict PPT in `(n, ck)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufRedeemExtractAdvWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits) encIhatRedeemProofList
      (fun p => ihatOmufRedeemExtractAdvWord cfg numKeys A p.1 p.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have hword : IsPPTOn (encProd encUnary encBits) encIhatRedeemProofList
      (fun p => do
        let (_, out, _) ← runIhatOmufTranscriptWord cfg numKeys A p.1 p.2
        return out.redemptions.map fun r =>
          (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf, r.req.proof)) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck⟩ => ?_
  simp only [ihatOmufRedeemExtractAdvWord, ihatOmufRedeemExtractAdv, pmf_norm]
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  rfl

/-! ### 4. Exact law and dyadic-scaled probability equalities -/

/-- Exact `PMF` law equality between `ihatTagCollisionWordGame` on `ihatOmufTagColliderWord` and
the `cfg.com.keyGen n`-averaged typed `ihatTagCollisionExperiment` of `ihatOmufTagCollider`. -/
theorem eval_ihatTagCollision_ihatOmufColliderWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatTagCollisionWordGame cfg
        (ihatOmufTagColliderWord cfg numKeys ext A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ck)
          (ihatOmufTagCollider (cfg.toTyped n ck) (numKeys n) (ext.redExtract n ck)
            (A.toTyped n ck (numKeys n)))) :=
  ProbComp.eval_bind _ _

/-- Exact `PMF` law equality between `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist` on
`ihatOmufComBinderWord` and the `cfg.com.keyGen n`-averaged typed `bindingExperiment` of
`ihatOmufComBinder`. -/
theorem eval_bindingGame_ihatOmufComBinderWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) (n : ℕ) :
    cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (ihatOmufComBinderWord cfg numKeys ext A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder (cfg.toTyped n ck) (numKeys n)
            (ext.issExtract n ck) (ext.redExtract n ck) (A.toTyped n ck (numKeys n)))) := by
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    Unlinkability.WordOpeningCommitment.keyDist,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
    ihatOmufComBinderWord, dropDelimited_encProd_encBits, WordIhatConfig.toTyped_mint_com,
    ihatBlindComOfWord, blindComOfWord, pmf_norm, PMF.bind_map, Function.comp_def]
  refine congrArg (ProbComp.eval (cfg.com.keyGen n)).bind (funext fun ck =>
    congrArg (PMF.bind _) (funext fun col => ?_))
  simp only [encIhatComMsg.injective.ne_iff]
  congr!

/-- Exact `PMF` law equality equating a context-free `nfKeyCom`'s `bindingGame` on
`ihatOmufNfKeyBinderWord` with `cfg.com`'s `bindingGame` on `ihatOmufComBinderWord` whenever
`cfg.proofFreeIssue = true` and `cfg.com` factors through `nfKeyCom` (independent of `ctx_iss`).
-/
theorem eval_bindingGame_ihatOmufNfKeyBinderWord_eq (cfg : WordIhatConfig)
    (hpf : cfg.proofFreeIssue = true)
    (nfKeyCom : Unlinkability.WordOpeningCommitment)
    (hkey : nfKeyCom.keyGen = cfg.com.keyGen)
    (hfac : ∀ n ck k ctx r, cfg.com.eval n ck (encIhatComMsg ⟨k, ctx⟩) r = nfKeyCom.eval n ck k r)
    (numKeys : ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) (n : ℕ) :
    nfKeyCom.toCommitmentScheme.bindingGame nfKeyCom.keyDist
        (ihatOmufNfKeyBinderWord cfg numKeys ext A) n =
      cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (ihatOmufComBinderWord cfg numKeys ext A) n := by
  rw [eval_bindingGame_ihatOmufComBinderWord_eq]
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    Unlinkability.WordOpeningCommitment.keyDist,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    ihatOmufNfKeyBinderWord, dropDelimited_encProd_encBits, hkey, pmf_norm, PMF.bind_map,
    Function.comp_def]
  refine congrArg (ProbComp.eval (cfg.com.keyGen n)).bind (funext fun ck => ?_)
  have htyped := eval_bindingExperiment_ihatOmufNfKeyBinder_eq (cfg.toTyped n ck) (numKeys n) hpf
    (blindComOfWord nfKeyCom n ck) (fun m r => hfac n ck m.nfKey m.ctxIss r)
    (ext.issExtract n ck) (ext.redExtract n ck) (A.toTyped n ck (numKeys n))
  rw [htyped]
  simp only [Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
    Commitment.Scheme.isBindingCollision, blindComOfWord, pmf_norm]
  rfl

/-- Exact `PMF` law equality between `ihatIssueMultiExtractWordGame` on
`ihatOmufIssueExtractAdvWord` and the `cfg.com.keyGen n`-averaged typed
`multiExtractFailExperiment` of `ihatOmufIssueExtractAdv`. -/
theorem eval_ihatIssueExtract_ihatOmufAdvWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (issExtract : ℕ → List Bool → IhatIssueStmt (List Bool) (List Bool) → List Bool →
      Option (IhatIssueWit (List Bool) (List Bool)))
    (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatIssueMultiExtractWordGame cfg issExtract
        (ihatOmufIssueExtractAdvWord cfg numKeys A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).mint.issueProof
          (issExtract n ck)
          (ihatOmufIssueExtractAdv (cfg.toTyped n ck) (numKeys n)
            (A.toTyped n ck (numKeys n)))) :=
  ProbComp.eval_bind _ _

/-- Exact `PMF` law equality between `ihatRedeemMultiExtractWordGame` on
`ihatOmufRedeemExtractAdvWord` and the `cfg.com.keyGen n`-averaged typed
`multiExtractFailExperiment` of `ihatOmufRedeemExtractAdv`. -/
theorem eval_ihatRedeemExtract_ihatOmufAdvWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (redExtract : ℕ → List Bool →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
      Option (IhatRedeemWit (List Bool) (List Bool) (List Bool) (List Bool)))
    (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatRedeemMultiExtractWordGame cfg redExtract
        (ihatOmufRedeemExtractAdvWord cfg numKeys A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).redeemSys
          (redExtract n ck)
          (ihatOmufRedeemExtractAdv (cfg.toTyped n ck) (numKeys n)
            (A.toTyped n ck (numKeys n)))) :=
  ProbComp.eval_bind _ _

private theorem find?_range_pks_eq_finRange {m : ℕ} (pks : Fin (m + 1) → List Bool)
    (pkJ : List Bool) :
    ((List.range (m + 1)).find? fun k => decide ((List.ofFn pks).getD k [] = pkJ)) =
      ((List.finRange (m + 1)).find? fun k => decide (pks k = pkJ)).map Fin.val := by
  have hrange : List.range (m + 1) = (List.finRange (m + 1)).map Fin.val := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hrange, List.find?_map]
  have hpred : (fun k : Fin (m + 1) => decide ((List.ofFn pks).getD k.val [] = pkJ)) =
      (fun k : Fin (m + 1) => decide (pks k = pkJ)) :=
    funext fun k => by rw [List.getD_ofFn pks k]
  simp only [Function.comp_def, hpred]

private theorem slotSignHandler_support_length_le (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) {n m : ℕ} {pk sk : List Bool} {guess : Fin (m + 1)}
    {otherKeys : Fin m → List Bool × List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hother : otherKeys ∈ (ProbComp.eval (OracleComp.replicateFin m (S.keyGen n))).support)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    {q : Signature.MultiKeySignQuery (m + 1) (List Bool)}
    {log : List (List Bool × List Bool)} {sig : List Bool} {log' : List (List Bool × List Bool)}
    (hmem : (sig, log') ∈ (ProbOracleComp.runWith
      (fun msg l => ProbComp.eval ((fun r => (r, l ++ [(msg, r)])) <$> S.sign sk msg))
      (Signature.slotSignHandler (S.toScheme n) guess otherKeys q) log).support) :
    sig.length ≤ sigBound n q.msg.length := by
  dsimp only [Signature.slotSignHandler] at hmem
  by_cases hslot : q.slot = guess
  · rw [hslot, Fin.insertNth_apply_same] at hmem
    simp only [ProbOracleComp.runWith_query, ProbComp.eval_map, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨r, hr, rfl, _⟩ := hmem
    exact hsigBound (pk, sk) hkeys q.msg r hr
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hslot
    rw [← hj, Fin.insertNth_apply_succAbove] at hmem
    simp only [WordSignatureScheme.toScheme_sign, ProbOracleComp.runWith_sample,
      PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    obtain ⟨r, hr, rfl, _⟩ := hmem
    exact hsigBound (otherKeys j) ((ProbComp.mem_support_replicateFin_iff _ _ _).mp hother j)
      q.msg r hr

private theorem eval_ihatOmufSignHandlerWord_simulate_eq
    (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ) (A : WordIhatOmufAdversary)
    {n m : ℕ} {pk sk : List Bool} {guess : Fin (m + 1)}
    {otherKeys : Fin m → List Bool × List Bool} (ck : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen n)).support)
    (hother : otherKeys ∈ (ProbComp.eval (OracleComp.replicateFin m (cfg.sig.keyGen n))).support)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    let pks : Fin (m + 1) → List Bool := guess.insertNth pk fun j => (otherKeys j).1
    ProbComp.eval ((ProbOracleComp.simulate
        (Signature.slotSignHandler (cfg.sig.toScheme n) guess otherKeys)
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            let q := wordMultiKeySignQueryDecoder.decode req.2
            if h : q.slot < m + 1 then ProbOracleComp.query ⟨⟨q.slot, h⟩, q.msg⟩ else pure [])
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (ihatOmufSignHandlerWord cfg sigBound n ck (m + 1)))
            (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))).run []))).runState
          (fun msg l => (fun r => (r, l ++ [(msg, r)])) <$> cfg.sig.sign sk msg) |>.run []) =
      (ProbComp.eval ((ProbOracleComp.simulate
        (Signature.slotSignHandler (cfg.sig.toScheme n) guess otherKeys)
        ((ProbOracleComp.simulateState (ihatOmufSignHandler (cfg.toTyped n ck) (m + 1))
          (A.toTyped n ck (m + 1) pks)).run [])).runState
          (fun msg l => (fun r => (r, l ++ [(msg, r)])) <$> cfg.sig.sign sk msg) |>.run [])).map
        fun ⟨⟨out, log⟩, l⟩ => ((out, log.map toWordIssueRecord), l) := by
  intro pks
  let typedSignO (msg : List Bool) (l : List (List Bool × List Bool)) :=
    ProbComp.eval ((fun r => (r, l ++ [(msg, r)])) <$> cfg.sig.sign sk msg)
  let slotO (mq : Signature.MultiKeySignQuery (m + 1) (List Bool)) l :=
    ProbOracleComp.runWith typedSignO
      (Signature.slotSignHandler (cfg.sig.toScheme n) guess otherKeys mq) l
  let lhsO (req : Unit × List Bool)
      (st : List WordIhatIssueRecord × List (List Bool × List Bool)) :=
    (ProbOracleComp.runWith
      (fun (wreq : Unit × List Bool) l =>
        let mq := wordMultiKeySignQueryDecoder.decode wreq.2
        if h : mq.slot < m + 1 then slotO ⟨⟨mq.slot, h⟩, mq.msg⟩ l else PMF.pure ([], l))
      (ihatOmufSignHandlerWord cfg sigBound n ck (m + 1) req st.1) st.2).map
      fun ⟨⟨rep, log'⟩, l'⟩ => (rep, (log', l'))
  let rhsO (req : Unit × List Bool)
      (st : List (IhatIssueRecord wordIhatCarriers (m + 1)) × List (List Bool × List Bool)) :=
    (ProbOracleComp.runWith slotO
      (let q := wordIhatOmufQueryDecoder.decode req.2
       if h : q.anchor < m + 1 then
         (fun (x : Option (IhatIssueResponse (List Bool) (List Bool)) ×
             List (IhatIssueRecord wordIhatCarriers (m + 1))) =>
           (encSilentOption encIhatIssueResponse x.1, x.2)) <$>
           (ihatOmufSignHandler (cfg.toTyped n ck) (m + 1)
             ⟨⟨q.anchor, h⟩, q.req, q.ctxIss⟩).run st.1
       else pure (encSilentOption encIhatIssueResponse none, st.1)) st.2).map
      fun ⟨⟨rep, log'⟩, l'⟩ => (rep, (log', l'))
  have hsim := ProbOracleComp.runWith_map_state
    (fun st : List (IhatIssueRecord wordIhatCarriers (m + 1)) × List (List Bool × List Bool) =>
      (st.1.map toWordIssueRecord, st.2)) (oracle := rhsO) (oracle' := lhsO)
    (fun req ⟨log, signLog⟩ => by
      dsimp only [rhsO, lhsO, ihatOmufSignHandlerWord]
      set q := wordIhatOmufQueryDecoder.decode req.2
      by_cases hlt : q.anchor < m + 1
      · simp only [hlt, ↓reduceDIte, ↓reduceIte, ihatOmufSignHandler,
          WordIhatConfig.toTyped_mint_tag, WordIhatConfig.toTyped_mint_saltSample, StateT.run]
        rw [WordIhatConfig.toTyped_mint_issueProof_verify]
        cases cfg.issueSys.verify n ck (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩) q.req.proof with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            wordMultiKeySignQueryDecoder.decode_enc, hlt, ↓reduceDIte, pmf_norm, PMF.map_bind,
            PMF.pure_map, Function.comp_def]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun salt _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨sig, l'⟩ hmem => ?_
          have hlen :=
            slotSignHandler_support_length_le cfg.sig sigBound hkeys hother hsigBound hmem
          simp only [Prod.map_apply, id_eq, List.take_of_length_le hlen,
            List.map_cons, toWordIssueRecord]
      · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm,
          PMF.pure_map])
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks))) ([], [])
  calc
    _ = (ProbOracleComp.runWith lhsO
          (A n (encProd encBits (encList encBits) (ck, List.ofFn pks))) ([], [])).map
          (fun ⟨out, log, l⟩ => ((out, log), l)) := by
      rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
        ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret]
      congr 2
      funext req st
      refine congrArg (fun f => (ProbOracleComp.runWith f _ _).map _)
        (funext fun wreq => funext fun l => ?_)
      dsimp only [slotO, typedSignO]
      split_ifs <;> simp [ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    _ = ((ProbOracleComp.runWith rhsO
          (A n (encProd encBits (encList encBits) (ck, List.ofFn pks))) ([], [])).map
          (fun ⟨out, log, l⟩ => ((out, log), l))).map
          (fun ⟨⟨out, log⟩, l⟩ => ((out, log.map toWordIssueRecord), l)) := by
      rw [show (([] : List WordIhatIssueRecord), ([] : List (List Bool × List Bool))) =
          (([] : List (IhatIssueRecord wordIhatCarriers (m + 1))).map toWordIssueRecord, [])
          from rfl, ← hsim, PMF.map_comp, PMF.map_comp]
      rfl
    _ = _ := by
      congr 1
      symm
      rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
        ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
        WordIhatOmufAdversary.toTyped, ProbOracleComp.runWith_simulate]
      congr 2
      funext req ⟨log, signLog⟩
      dsimp only [rhsO, slotO, typedSignO]
      split_ifs <;> simp [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_comp, Function.comp_def]

private theorem eval_singleKey_ihatOmufMultiKeyForgerWord_toTyped_eq
    (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) {n m : ℕ}
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval ((cfg.sig.toScheme n).eufCmaExperiment
        (singleKeyOfMultiKeyForger (cfg.sig.toScheme n) m
          ((ihatOmufMultiKeyForgerWord cfg sigBound ext A).toTyped n m))) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (ihatOmufSingleKeyForger (cfg.toTyped n ck) (m + 1) (ext.redExtract n ck)
            (A.toTyped n ck (m + 1)))) := by
  dsimp only [ihatOmufSingleKeyForger]
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, singleKeyOfMultiKeyForger,
    WordIhatConfig.toTyped_mint_sig, WordSignatureScheme.toScheme_keyGen,
    WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
    show ∀ sk : List Bool, Signer.ofSign cfg.sig.sign sk = fun _ msg => some (cfg.sig.sign sk msg)
      from fun _ => rfl, ProbOracleComp.runLogWith_some, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (cfg.com.keyGen n))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [PMF.bind_comm (ProbComp.eval (cfg.com.keyGen n))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun guess _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (cfg.com.keyGen n))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun otherKeys hother => ?_
  let pks : Fin (m + 1) → List Bool := guess.insertNth pk fun j => (otherKeys j).1
  simp only [WordMultiKeyForger.toTyped, ihatOmufMultiKeyForgerWord, ihatOmufMultiKeyForger,
    (Decoder.list Decoder.bits).decode_enc, List.length_ofFn,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
  refine congrArg (ProbComp.eval (cfg.com.keyGen n)).bind (funext fun ck => ?_)
  rw [eval_ihatOmufSignHandlerWord_simulate_eq cfg sigBound A ck hkeys hother hsigBound,
    PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, log⟩, signLog⟩ _ => ?_
  suffices hopt : ∀ (o₁ : Option WordMultiKeyForgery)
      (o₂ : Option (Signature.MultiKeyForgery (m + 1) (List Bool) (List Bool))),
      o₁ = o₂.map (fun f => ⟨f.slot.val, f.msg, f.sig⟩) →
      PMF.pure (cfg.sig.verify pk (o₁.getD ⟨0, [], []⟩).msg (o₁.getD ⟨0, [], []⟩).sig &&
        freshMessage (o₁.getD ⟨0, [], []⟩).msg (o₁.getD ⟨0, [], []⟩).sig signLog) =
      PMF.pure (cfg.sig.verify pk (o₂.getD ⟨0, default, default⟩).msg
          (o₂.getD ⟨0, default, default⟩).sig &&
        freshMessage (o₂.getD ⟨0, default, default⟩).msg
          (o₂.getD ⟨0, default, default⟩).sig signLog) by
    refine hopt _ _ ?_
    rw [List.map_findSome?]
    congr 1
    funext r
    dsimp only [Function.comp_apply]
    cases ext.redExtract n ck (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
        r.req.proof with
    | none => rfl
    | some w =>
      dsimp only [Option.elim]
      rw [WordIhatConfig.toTyped_maxShowsCap, WordIhatConfig.toTyped_maxAnchorsCap,
        WordIhatConfig.toTyped_deriveNf, WordIhatConfig.toTyped_mint_com,
        WordIhatConfig.toTyped_mint_tag, WordIhatConfig.toTyped_mint_sig]
      split_ifs with hchk
      · rfl
      · cases out.anchors[w.anchorIdx]? with
        | none => rfl
        | some pkJ =>
          dsimp only [Option.elim]
          have hany : (log.map toWordIssueRecord).any (fun e =>
              decide ((List.ofFn pks).getD e.anchor [] = pkJ ∧ cfg.tag n ck e.c e.salt e.ctxIss =
                cfg.tag n ck (cfg.com.eval n ck (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r)
                  w.salt out.ctxIss)) =
            log.any (fun e => decide (pks e.anchor = pkJ ∧ cfg.tag n ck e.c e.salt e.ctxIss =
              cfg.tag n ck ((ihatBlindComOfWord cfg.com n ck).eval ⟨w.nfKey, out.ctxIss⟩ w.r)
                w.salt out.ctxIss)) := by
            rw [List.any_map]
            congr 1
            funext e
            simp only [Function.comp_apply, toWordIssueRecord, ihatBlindComOfWord, blindComOfWord,
              List.getD_ofFn pks e.anchor]
            exact decide_eq_decide.mpr Iff.rfl
          rw [hany]
          split_ifs with hs
          · rfl
          · rw [find?_range_pks_eq_finRange pks pkJ, Option.map_map, Option.map_map]
            rfl
  rintro _ (_ | f) rfl <;> rfl

/-- Exact dyadic-scaled success-probability equality between `ihatOmufSingleKeyForger` (averaged
over `ck ← cfg.com.keyGen n`) and `ihatOmufSingleKeyForgerWord` (in `cfg.sig.eufCmaGame`),
holding for every `n : ℕ` (both `numKeys n = 0` and `numKeys n = m + 1`) whenever `sigBound`
bounds `cfg.sig.sign` output lengths on supported keys. -/
theorem succProbability_eufCmaGame_ihatOmufForgerWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ((numKeys n : ℕ) : ℝ) *
        (Game.succProbability
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
              (ihatOmufSingleKeyForger (cfg.toTyped n ck) (numKeys n)
                (ext.redExtract n ck) (A.toTyped n ck (numKeys n))))) : ℝ) =
      ((dyadicSize (numKeys n) : ℕ) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (cfg.sig.eufCmaGame
            (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) := by
  cases hN : numKeys n with
  | zero =>
    have hzero : ProbComp.eval (cfg.sig.eufCmaGame
        (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n) = PMF.pure false := by
      simp only [ihatOmufSingleKeyForgerWord, WordSignatureScheme.eufCmaGame,
        singleKeyOfMultiKeyForgerWord, hN, Nat.not_lt_zero, ↓reduceIte,
        ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, Prod.map_apply, id_eq,
        pmf_norm, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        Bool.false_and, PMF.bind_const]
    rw [hzero]
    simp only [Nat.cast_zero, zero_mul, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero, mul_zero]
  | succ m =>
    have hmain := Signature.succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq
      cfg.sig numKeys sigBound (ihatOmufMultiKeyForgerWord cfg sigBound ext A) hN hsigBound
    rw [Experiment.succProbability,
      eval_singleKey_ihatOmufMultiKeyForgerWord_toTyped_eq cfg sigBound ext A hsigBound] at hmain
    simpa only [ihatOmufSingleKeyForgerWord, hN] using hmain

/-! ### 5. Concrete word-level OMUF bound, asymptotic headline, and tag-collision helpers -/

/-- Concrete word-level `IHAT-OMUF` bound for every `n : ℕ` (handling `numKeys n = 0` and both
issuance modes), expressing `ihatOmufWordGame` via the five certified word-level reductions with
dyadic loss factor `dyadicSize (numKeys n) ≤ 2 * (numKeys n + 1)`. -/
theorem succProbability_ihatOmufWordGame_le
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) : ℝ) ≤
      ((dyadicSize (numKeys n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval
          (cfg.sig.eufCmaGame
            (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) +
      (Game.succProbability (ProbComp.eval
        (ihatTagCollisionWordGame cfg
          (ihatOmufTagColliderWord cfg numKeys ext A) n)) : ℝ) +
      (Game.succProbability
        (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (ihatOmufComBinderWord cfg numKeys ext A) n) : ℝ) +
      (if cfg.proofFreeIssue then (0 : ℝ) else
        (Game.succProbability (ProbComp.eval
          (ihatIssueMultiExtractWordGame cfg ext.issExtract
            (ihatOmufIssueExtractAdvWord cfg numKeys A) n)) : ℝ)) +
      (Game.succProbability (ProbComp.eval
        (ihatRedeemMultiExtractWordGame cfg ext.redExtract
          (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) : ℝ) := by
  let μ := ProbComp.eval (cfg.com.keyGen n)
  let fOmuf (ck : List Bool) :=
    ProbComp.eval (IHAT.omufExperiment (commitProveIHAT (cfg.toTyped n ck)) (numKeys n)
      (A.toTyped n ck (numKeys n)))
  let fSig (ck : List Bool) :=
    ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
      (ihatOmufSingleKeyForger (cfg.toTyped n ck) (numKeys n)
        (ext.redExtract n ck) (A.toTyped n ck (numKeys n))))
  let fTag (ck : List Bool) :=
    ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ck)
      (ihatOmufTagCollider (cfg.toTyped n ck) (numKeys n)
        (ext.redExtract n ck) (A.toTyped n ck (numKeys n))))
  let fBind (ck : List Bool) :=
    ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
      (ihatOmufComBinder (cfg.toTyped n ck) (numKeys n)
        (ext.issExtract n ck) (ext.redExtract n ck) (A.toTyped n ck (numKeys n))))
  let fIss (ck : List Bool) : PMF Bool :=
    if cfg.proofFreeIssue then PMF.pure false
    else ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).mint.issueProof
      (ext.issExtract n ck)
      (ihatOmufIssueExtractAdv (cfg.toTyped n ck) (numKeys n) (A.toTyped n ck (numKeys n))))
  let fRed (ck : List Bool) :=
    ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).redeemSys
      (ext.redExtract n ck)
      (ihatOmufRedeemExtractAdv (cfg.toTyped n ck) (numKeys n) (A.toTyped n ck (numKeys n))))
  have hpt (ck : List Bool) :
      fOmuf ck true ≤
        (numKeys n : ℝ≥0∞) * fSig ck true + fTag ck true + fBind ck true +
        fIss ck true + fRed ck true := by
    have hconc := commitProveIHAT_omufExperiment_succProbability_le
      (cfg.toTyped n ck) (numKeys n) (ext.issExtract n ck) (ext.redExtract n ck)
      (A.toTyped n ck (numKeys n))
    rw [← ENNReal.coe_le_coe] at hconc
    cases hpf : cfg.proofFreeIssue <;>
      simp only [fIss, hpf, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        WordIhatConfig.toTyped_proofFreeIssue, PMF.pure_apply, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_natCast, ENNReal.coe_zero, Experiment.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hconc ⊢ <;>
      exact hconc
  have havg :
      (μ.bind fOmuf) true ≤
        (numKeys n : ℝ≥0∞) * (μ.bind fSig) true + (μ.bind fTag) true + (μ.bind fBind) true +
        (μ.bind fIss) true + (μ.bind fRed) true := by
    simp only [PMF.bind_apply]
    calc ∑' ck, μ ck * fOmuf ck true
        ≤ ∑' ck, μ ck * ((numKeys n : ℝ≥0∞) * fSig ck true + fTag ck true + fBind ck true +
            fIss ck true + fRed ck true) :=
          tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left (hpt ck) zero_le
      _ = ∑' ck, ((numKeys n : ℝ≥0∞) * (μ ck * fSig ck true) + μ ck * fTag ck true +
            μ ck * fBind ck true + μ ck * fIss ck true + μ ck * fRed ck true) :=
          tsum_congr fun ck => by ring
      _ = (numKeys n : ℝ≥0∞) * (∑' ck, μ ck * fSig ck true) + (∑' ck, μ ck * fTag ck true) +
            (∑' ck, μ ck * fBind ck true) + (∑' ck, μ ck * fIss ck true) +
            (∑' ck, μ ck * fRed ck true) := by
          simp only [tsum_add, ENNReal.tsum_mul_left]
  have hnn :
      (Game.succProbability (μ.bind fOmuf) : ℝ) ≤
        ((numKeys n : ℕ) : ℝ) * (Game.succProbability (μ.bind fSig) : ℝ) +
        (Game.succProbability (μ.bind fTag) : ℝ) +
        (Game.succProbability (μ.bind fBind) : ℝ) +
        (Game.succProbability (μ.bind fIss) : ℝ) +
        (Game.succProbability (μ.bind fRed) : ℝ) := by
    have hnn' :
        Game.succProbability (μ.bind fOmuf) ≤
          (numKeys n : ℝ≥0) * Game.succProbability (μ.bind fSig) +
          Game.succProbability (μ.bind fTag) +
          Game.succProbability (μ.bind fBind) +
          Game.succProbability (μ.bind fIss) +
          Game.succProbability (μ.bind fRed) := by
      ennreal_to_nnreal [Game.succProbability] using havg
    have hreal : ((Game.succProbability (μ.bind fOmuf) : ℝ≥0) : ℝ) ≤ _ :=
      NNReal.coe_le_coe.mpr hnn'
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using hreal
  have homuf : ProbComp.eval (ihatOmufWordGame cfg numKeys A n) = μ.bind fOmuf :=
    ProbComp.eval_bind _ _
  have hsig := succProbability_eufCmaGame_ihatOmufForgerWord_eq
    cfg numKeys sigBound ext A n hsigBound
  have htag := eval_ihatTagCollision_ihatOmufColliderWord_eq cfg numKeys ext A n
  have hbind := eval_bindingGame_ihatOmufComBinderWord_eq cfg numKeys ext A n
  have hiss :
      (if cfg.proofFreeIssue then (0 : ℝ) else
        (Game.succProbability (ProbComp.eval
          (ihatIssueMultiExtractWordGame cfg ext.issExtract
            (ihatOmufIssueExtractAdvWord cfg numKeys A) n)) : ℝ)) =
      (Game.succProbability (μ.bind fIss) : ℝ) := by
    cases hpf : cfg.proofFreeIssue with
    | true =>
      simp only [fIss, hpf, ↓reduceIte, PMF.bind_const, Game.succProbability, PMF.pure_apply,
        Bool.true_eq_false, ENNReal.toNNReal_zero, NNReal.coe_zero]
    | false =>
      simp only [fIss, μ, hpf, Bool.false_eq_true, ↓reduceIte,
        eval_ihatIssueExtract_ihatOmufAdvWord_eq cfg numKeys ext.issExtract A n]
  have hred := eval_ihatRedeemExtract_ihatOmufAdvWord_eq
    cfg numKeys ext.redExtract A n
  rw [homuf]
  rw [← htag, ← hbind, ← hiss, ← hred] at hnn
  linarith

/-- Asymptotic word-level `IHAT-OMUF` security step: if `cfg.sig.EUFCMA` holds
(`[BonehShoup2023]`, Section 13.1, Definition 13.2), `cfg.com.toCommitmentScheme.Binding` holds
under `cfg.com.keyDist` (`[BonehShoup2023]`, Section 8.12, Definition 8.8), tag collisions are
negligible against uniform strict-PPT finders, and `ext.issExtract` (when `proofFreeIssue = false`)
and `ext.redExtract` have negligible multi-proof extraction failure against uniform strict-PPT
adversaries, then every uniform strict oracle-PPT `WordIhatOmufAdversary` has negligible winning
probability in `ihatOmufWordGame cfg numKeys A` for any unary polynomial-time anchor-count schedule
`numKeys`. -/
theorem negligible_ihatOmufWordGame_of_assumptions
    (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    {numKeys : ℕ → ℕ} (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hEUF : cfg.sig.EUFCMA)
    (hTag : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)))
    (hBind : cfg.com.toCommitmentScheme.Binding cfg.com.keyDist)
    (hIssExt : cfg.proofFreeIssue = false →
      Game.Indistinguishable
        (fun B n => ProbComp.eval (ihatIssueMultiExtractWordGame cfg ext.issExtract B n))
        (fun _ _ => PMF.pure false)
        (fun B => IsPPTOn (encProd encUnary encBits)
          (encList (encProd encIhatIssueStmt encBits)) (fun p => B p.1 p.2)))
    (hRedExt : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatRedeemMultiExtractWordGame cfg ext.redExtract B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits) encIhatRedeemProofList (fun p => B p.1 p.2)))
    (A : WordIhatOmufAdversary) (hA : IsOraclePPT encIhatOmufOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hSig := hEUF.negligible
    (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A)
    (isOraclePPT_ihatOmufSingleKeyForgerWord cfg ext hnumKeys hsigPoly hA)
  have hTagN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatTagCollisionWordGame cfg (ihatOmufTagColliderWord cfg numKeys ext A) n)) := by
    simpa only [Game.advantage_pure_false] using hTag
      (ihatOmufTagColliderWord cfg numKeys ext A)
      (isPPTOn_ihatOmufTagColliderWord cfg ext hnumKeys hA)
  have hBindN := hBind
    (ihatOmufComBinderWord cfg numKeys ext A)
    (isPPTOn_ihatOmufComBinderWord cfg ext hnumKeys hA)
  have hRedN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatRedeemMultiExtractWordGame cfg ext.redExtract
        (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) := by
    simpa only [Game.advantage_pure_false] using hRedExt
      (ihatOmufRedeemExtractAdvWord cfg numKeys A)
      (isPPTOn_ihatOmufRedeemExtractAdvWord cfg hnumKeys hA)
  let issTerm : ℕ → ℝ≥0 := fun n => if cfg.proofFreeIssue then 0 else
    Game.succProbability (ProbComp.eval
      (ihatIssueMultiExtractWordGame cfg ext.issExtract
        (ihatOmufIssueExtractAdvWord cfg numKeys A) n))
  have hIssN : Negligible issTerm := by
    cases hpf : cfg.proofFreeIssue with
    | true => simpa only [issTerm, hpf, ↓reduceIte] using negligible_zero
    | false =>
      simpa only [issTerm, hpf, Bool.false_eq_true, ↓reduceIte, Game.advantage_pure_false] using
        hIssExt hpf (ihatOmufIssueExtractAdvWord cfg numKeys A)
          (isPPTOn_ihatOmufIssueExtractAdvWord cfg hnumKeys hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) : ℝ) ≤
        ((dyadicSize (numKeys n) : ℕ) : ℝ) *
          (Game.succProbability (ProbComp.eval
            (cfg.sig.eufCmaGame
              (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) +
        (Game.succProbability (ProbComp.eval
          (ihatTagCollisionWordGame cfg
            (ihatOmufTagColliderWord cfg numKeys ext A) n)) : ℝ) +
        (Game.succProbability
          (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
            (ihatOmufComBinderWord cfg numKeys ext A) n) : ℝ) +
        (issTerm n : ℝ) +
        (Game.succProbability (ProbComp.eval
          (ihatRedeemMultiExtractWordGame cfg ext.redExtract
            (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) : ℝ) := fun n => by
    have h := succProbability_ihatOmufWordGame_le cfg numKeys sigBound ext A n (hsigLen n)
    cases hpf : cfg.proofFreeIssue <;>
      simpa only [issTerm, hpf, ↓reduceIte, Bool.false_eq_true, NNReal.coe_zero] using h
  negligible using hle

/-- Asymptotic word-level `IHAT-OMUF` security step for **proof-free, context-free** commitments
(`cfg.proofFreeIssue = true`, e.g. `vole-mole-rs` `VOLE-IHAT` where `Com(r)` ignores `ctx_iss`):
instead of assuming binding on `(nfKey, ctx_iss)` (which is false when `Com` ignores `ctx_iss`),
assumes `nfKeyCom.toCommitmentScheme.Binding nfKeyCom.keyDist` only on the context-free `nfKey`
commitment `nfKeyCom`, together with `cfg.sig.EUFCMA`, tag-collision resistance, and redemption
multi-proof extraction (with no issuance-extraction premise). -/
theorem negligible_ihatOmufWordGame_proofFree_of_assumptions
    (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    (hpf : cfg.proofFreeIssue = true)
    (nfKeyCom : Unlinkability.WordOpeningCommitment)
    (hkey : nfKeyCom.keyGen = cfg.com.keyGen)
    (hfac : ∀ n ck k ctx r, cfg.com.eval n ck (encIhatComMsg ⟨k, ctx⟩) r = nfKeyCom.eval n ck k r)
    {numKeys : ℕ → ℕ} (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hEUF : cfg.sig.EUFCMA)
    (hTag : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)))
    (hBind : nfKeyCom.toCommitmentScheme.Binding nfKeyCom.keyDist)
    (hRedExt : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatRedeemMultiExtractWordGame cfg ext.redExtract B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits) encIhatRedeemProofList (fun p => B p.1 p.2)))
    (A : WordIhatOmufAdversary) (hA : IsOraclePPT encIhatOmufOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hSig := hEUF.negligible
    (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A)
    (isOraclePPT_ihatOmufSingleKeyForgerWord cfg ext hnumKeys hsigPoly hA)
  have hTagN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatTagCollisionWordGame cfg (ihatOmufTagColliderWord cfg numKeys ext A) n)) := by
    simpa only [Game.advantage_pure_false] using hTag
      (ihatOmufTagColliderWord cfg numKeys ext A)
      (isPPTOn_ihatOmufTagColliderWord cfg ext hnumKeys hA)
  have hBindN := hBind
    (ihatOmufNfKeyBinderWord cfg numKeys ext A)
    (isPPTOn_ihatOmufNfKeyBinderWord cfg ext hnumKeys hA)
  have hRedN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatRedeemMultiExtractWordGame cfg ext.redExtract
        (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) := by
    simpa only [Game.advantage_pure_false] using hRedExt
      (ihatOmufRedeemExtractAdvWord cfg numKeys A)
      (isPPTOn_ihatOmufRedeemExtractAdvWord cfg hnumKeys hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) : ℝ) ≤
        ((dyadicSize (numKeys n) : ℕ) : ℝ) *
          (Game.succProbability (ProbComp.eval
            (cfg.sig.eufCmaGame
              (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) +
        (Game.succProbability (ProbComp.eval
          (ihatTagCollisionWordGame cfg
            (ihatOmufTagColliderWord cfg numKeys ext A) n)) : ℝ) +
        (Game.succProbability
          (nfKeyCom.toCommitmentScheme.bindingGame nfKeyCom.keyDist
            (ihatOmufNfKeyBinderWord cfg numKeys ext A) n) : ℝ) +
        (Game.succProbability (ProbComp.eval
          (ihatRedeemMultiExtractWordGame cfg ext.redExtract
            (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) : ℝ) := fun n => by
    have h := succProbability_ihatOmufWordGame_le cfg numKeys sigBound ext A n (hsigLen n)
    rw [← eval_bindingGame_ihatOmufNfKeyBinderWord_eq cfg hpf nfKeyCom hkey hfac numKeys ext A n]
      at h
    simpa only [hpf, ↓reduceIte, add_zero] using h
  negligible using hle

/-- In proof-bearing mode (`proofFreeIssue = false`), whenever `cfg.tag` is injective in its
commitment argument (e.g. `tag n ck c _ _ = c`), `ihatTagCollisionWordGame` has success
probability identically `0`, unconditionally discharging the tag-collision premise of
`negligible_ihatOmufWordGame_of_assumptions`. -/
theorem ihatTagCollisionIndist_of_com_inj (cfg : WordIhatConfig)
    (hPB : cfg.proofFreeIssue = false)
    (hInj : ∀ n ck c₁ c₂ s₁ s₂ ctx₁ ctx₂,
      cfg.tag n ck c₁ s₁ ctx₁ = cfg.tag n ck c₂ s₂ ctx₂ → c₁ = c₂) :
    Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)) := by
  intro B _
  have hzero (n : ℕ) :
      Game.advantage (ProbComp.eval (ihatTagCollisionWordGame cfg B n)) (PMF.pure false) = 0 := by
    rw [Game.advantage_pure_false]
    have hev : ProbComp.eval (ihatTagCollisionWordGame cfg B n) = PMF.pure false := by
      simp only [ihatTagCollisionWordGame, ProbComp.eval_bind]
      have hinner (ck : List Bool) :
          ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ck) (B n ck)) =
            PMF.pure false := by
        have hsp := ihatTagCollisionExperiment_eq_zero_of_com_inj (cfg.toTyped n ck) hPB
          (hInj n ck) (B n ck)
        ext b
        have ht : ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ck) (B n ck)) true =
            0 := by
          have := congrArg (ENNReal.ofNNReal) hsp
          simpa only [Experiment.succProbability, Game.succProbability,
            ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_zero] using this
        cases b with
        | true => simp [ht]
        | false =>
          have hsum := PMF.tsum_coe (ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ck)
            (B n ck)))
          rw [tsum_bool, ht, add_zero] at hsum
          simp [hsum]
      simp only [hinner, PMF.bind_const]
    simp [Game.succProbability, hev]
  simpa only [hzero] using negligible_zero

/-- Word-level `CollisionFinderFor (ℕ × List Bool)` lifting a tag-collision finder into
`CollisionResistantFor (encProd encUnary encBits) cfg.com.keyDist cfg.tagHash`. -/
private def ihatTagCollisionFinder
    (B : ℕ → List Bool →
      ProbComp (Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
        IhatTagTuple (List Bool) (List Bool) (List Bool)))) :
    CollisionFinderFor (ℕ × List Bool) := fun n k => do
  match ← B n k.2 with
  | none => return ([], [])
  | some (p₁, p₂) => return (encIhatTagTuple p₁, encIhatTagTuple p₂)

/-- `ihatTagCollisionFinder B` is uniformly strict PPT whenever `B` is uniformly strict PPT. -/
private theorem isPPTOn_ihatTagCollisionFinder
    {B : ℕ → List Bool →
      ProbComp (Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
        IhatTagTuple (List Bool) (List Bool) (List Bool)))}
    (hB : IsPPTOn (encProd encUnary encBits)
      encIhatTagCollisionOut (fun p => B p.1 p.2)) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p => ihatTagCollisionFinder B p.1 p.2) := by
  realize_ppt [ihatTagCollisionFinder]

/-- Standard `CollisionResistantFor` on `cfg.tagHash` under `cfg.com.keyDist` (`[BonehShoup2023]`,
Section 8.1, Definitions 8.1–8.2) discharges the tag-collision premise of
`negligible_ihatOmufWordGame_of_assumptions` in both proof-free and proof-bearing modes. -/
theorem ihatTagCollisionIndist_of_collisionResistantFor (cfg : WordIhatConfig)
    (hCR : CollisionResistantFor (encProd encUnary encBits) cfg.com.keyDist cfg.tagHash) :
    Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)) := by
  intro B hB
  have hneg := hCR.negligible (ihatTagCollisionFinder B) (isPPTOn_ihatTagCollisionFinder hB)
  have hle (n : ℕ) :
      Game.advantage (ProbComp.eval (ihatTagCollisionWordGame cfg B n)) (PMF.pure false) ≤
        Game.succProbability (collisionGameFor cfg.com.keyDist cfg.tagHash (fun _ _ _ => true)
          (ihatTagCollisionFinder B) n) := by
    rw [Game.advantage_pure_false]
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [ihatTagCollisionWordGame, ihatTagCollisionExperiment, collisionGameFor,
      Game.withSetup, collisionExperiment, Unlinkability.WordOpeningCommitment.keyDist,
      ihatTagCollisionFinder, pmf_norm, PMF.bind_map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
      PMF.bind_apply_mono_on_support _ true fun res _ => ?_
    cases res with
    | none => simp [isCollisionFor]
    | some pair =>
      rcases pair with ⟨p₁, p₂⟩
      simp only [pmf_norm, PMF.pure_apply, isCollisionFor, WordIhatConfig.tagHash,
        ihatTagTupleDecoder.decode_enc, Bool.true_and, WordIhatConfig.toTyped_proofFreeIssue,
        WordIhatConfig.toTyped_mint_tag]
      by_cases ht : cfg.tag n ck p₁.c p₁.salt p₁.ctxIss = cfg.tag n ck p₂.c p₂.salt p₂.ctxIss
      · by_cases hd : ihatTagDistinct (C := wordIhatCarriers) cfg.proofFreeIssue p₁ p₂ = true
        · have hne : p₁ ≠ p₂ := by
            cases hpf : cfg.proofFreeIssue <;>
              simp only [ihatTagDistinct, hpf, ↓reduceIte, Bool.false_eq_true,
                decide_eq_true_eq] at hd
            · intro heq; exact hd (congrArg IhatTagTuple.c heq)
            · exact hd
          have hneW : encIhatTagTuple p₁ ≠ encIhatTagTuple p₂ :=
            encIhatTagTuple.injective.ne_iff.mpr hne
          simp only [ht, hd, bne_iff_ne.mpr hneW, decide_true, Bool.true_and, ↓reduceIte, le_refl]
        · simp only [hd, Bool.false_and, Bool.true_eq_false, ↓reduceIte, zero_le]
      · simp only [ht, decide_false, Bool.and_false, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact negligible_of_le hneg hle

/-! ### 7. Negative witnesses for word-level IHAT-OMUF games -/

private def omufNegWitnessConfig : WordIhatConfig where
  sig :=
    { keyGen := fun _ => pure ([], [])
      sign := fun _ _ => pure []
      verify := fun _ _ _ => true
      keyGen_ppt := by realize_ppt
      sign_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      verify_sign := fun _ _ _ _ _ _ _ => rfl }
  com :=
    { keyGen := fun _ => pure []
      openSample := fun _ => pure []
      eval := fun _ _ _ _ => []
      keyGen_ppt := by realize_ppt
      openSample_ppt := by realize_ppt
      eval_polyTime := by realize_ppt }
  nfKeyGen := fun _ => pure []
  saltSample := fun _ => pure []
  deriveNf := fun _ _ _ _ => []
  tag := fun _ _ _ _ _ => []
  proofFreeIssue := false
  issueSys :=
    { prove := fun _ _ _ _ => pure []
      simulate := fun _ _ _ => pure []
      verify := fun _ _ _ _ => true
      prove_ppt := by realize_ppt
      simulate_ppt := by realize_ppt
      verify_polyTime := by realize_ppt }
  redeemSys :=
    { prove := fun _ _ _ _ => pure []
      simulate := fun _ _ _ => pure []
      verify := fun _ _ _ _ => true
      prove_ppt := by realize_ppt
      simulate_ppt := by realize_ppt
      verify_polyTime := by realize_ppt }
  nfKeyGen_ppt := by realize_ppt
  saltSample_ppt := by realize_ppt
  deriveNf_polyTime := by realize_ppt
  tag_polyTime := by realize_ppt
  maxShowsCap_polyTime := by realize_ppt
  maxAnchorsCap_polyTime := by realize_ppt

private example :
    let A : WordIhatOmufAdversary := fun _ _ =>
      pure ⟨[[]], [], [], 1, [⟨⟨[], []⟩, []⟩]⟩
    Game.succProbability (ProbComp.eval (ihatOmufWordGame omufNegWitnessConfig (fun _ => 1) A 0)) =
      1 := by
  intro A
  have hev : ProbComp.eval (ihatOmufWordGame omufNegWitnessConfig (fun _ => 1) A 0) =
      PMF.pure true := by
    simp only [ihatOmufWordGame, IHAT.omufExperiment, WordIhatOmufAdversary.toTyped, A,
      omufNegWitnessConfig, WordIhatConfig.toTyped, commitProveIHAT,
      WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
      OracleComp.replicateFin_succ, OracleComp.replicateFin_zero,
      ProbOracleComp.simulate_pure, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
      IHAT.omufAccept, IHAT.validAnchorSet, IHAT.allHonestAnchors,
      IHAT.OmufOutput.redeemParams, IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount,
      IhatConfig.withinCaps, IhatRedeemStmt.ofParams, withinCap,
      List.isEmpty_cons, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      List.all_cons, List.all_nil, List.finRange_succ, List.finRange_zero, List.any_cons,
      List.mapM_cons, List.mapM_nil, List.length_cons, List.length_nil, List.count_nil,
      List.map_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Fin.cons_zero,
      decide_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.true_or, ↓reduceIte]
    rfl
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool →
        ProbComp (Option (IhatTagTuple (List Bool) (List Bool) (List Bool) ×
          IhatTagTuple (List Bool) (List Bool) (List Bool))) :=
      fun _ _ => pure (some (⟨[], [], []⟩, ⟨[true], [], []⟩))
    Game.succProbability (ProbComp.eval (ihatTagCollisionWordGame omufNegWitnessConfig B 0)) =
      1 := by
  intro B
  have hev : ProbComp.eval (ihatTagCollisionWordGame omufNegWitnessConfig B 0) = PMF.pure true := by
    simp only [ihatTagCollisionWordGame, ihatTagCollisionExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, ihatTagDistinct, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_true, Bool.and_self]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool → ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)) :=
      fun _ _ => pure [(⟨[], []⟩, [])]
    Game.succProbability (ProbComp.eval (ihatIssueMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ => none) B 0)) = 1 := by
  intro B
  have hev : ProbComp.eval (ihatIssueMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ => none) B 0) = PMF.pure true := by
    simp only [ihatIssueMultiExtractWordGame, multiExtractFailExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.any_cons, Bool.true_and, Bool.true_or]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool →
        ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
          List Bool)) :=
      fun _ _ => pure [(⟨[], [], [], [], 0, []⟩, [])]
    Game.succProbability (ProbComp.eval (ihatRedeemMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ => none) B 0)) = 1 := by
  intro B
  have hev : ProbComp.eval (ihatRedeemMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ => none) B 0) = PMF.pure true := by
    simp only [ihatRedeemMultiExtractWordGame, multiExtractFailExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.any_cons, Bool.true_and, Bool.true_or]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.AnonymousToken.MintPresent
