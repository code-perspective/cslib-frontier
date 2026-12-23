/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind

/-!
# Unextracted ROM draft-issuer bridge to `IssuerBridge`

This module models the unextracted random-oracle draft anonymous-token issuer
(`romUnextractedDraftConservationExperiment`) and reduces it straight-line to
`IssuerBridge.extractedDraftConservationExperiment`.

The unextracted ROM issuer exposes three draft queries: out-of-band issuance balance negotiation
(`.agreeIssue`), ticket-redeeming issuance with a `leaf_hash::shake` VOLEitH proof (`.issue`),
and pre-refund spend submission with a VOLEitH proof (`.spend`), where the issuer checks `(V4)`
bounds (`< bound`) and spent-nullifier freshness before choosing a refund via `policy.chooseRefund`
and issuing a blind/fresh credential signature. Via `extractedDraftAdversaryOfROM` and the
stateful verify-gated handler transfer `VOLE.toOuterMeasure_runWith_verifyGatedHandler_le`,
overspending in the unextracted ROM game reduces cleanly to
`IssuerBridge.extractedDraftConservationExperiment` and to EUF-CMA + commitment binding +
`voleithKSBound`.

## Scope and model boundaries

* **Concrete query-bounded ROM reductions**: all security bounds in this module are concrete
  query-bounded `ProbComp`/`ProbOracleComp` reductions toward #7068 (#4987), not asymptotic
  PPT/`TimeM` certificates or QROM proofs.
* **Single repetition over a flat `2^d`-leaf commitment (`VOLE.ROExtractor` model)**: inherits
  `VOLE.ROExtractor`'s single-repetition flat `2^d`-leaf commitment model (`VOLEITHSoundnessError`)
  rather than `τ`-fold parallel repetitions.
* **Stateful verify-gated reduction**: instantiates `VOLE.verifyGatedHandlerProg` and
  `VOLE.toOuterMeasure_runWith_verifyGatedHandler_le` with `romDraftGate`, `romDraftBypass`,
  `romDraftReject`, and `romDraftAcceptReal`, bypassing VOLEitH verification on `.agreeIssue` and
  on rejected `.issue`/`.spend` preconditions while charging `romDraftVerifyCost` (`0` on
  `.agreeIssue`, `1` on `.issue`/`.spend`).
* **Sharp verification-query accounting**: `romDraftVerifyCost` charges `0` to `.agreeIssue` and
  `1` to `.issue`/`.spend` (`m_proof := q_I + q_S`).
  `extractedDraftAdversaryOfROM_verifyCostBounded` preserves `m_proof` exactly under
  `IssuerBridge.draftVerifyCost`, while `extractedDraftAdversaryOfROM_isQueryBounded` preserves
  total `DraftQuery` budgets (`m_all`).

## Main definitions

* `ROMDraftSpendStatement`, `ROMDraftQueryStmt`, `ROMDraftStmt`, `ROMDraftIssueRequest`,
  `ROMDraftSpendRequest`, `ROMDraftQuery`, `romDraftReply`, `ROMDraftConservationSpec`: draft
  unextracted ROM query and statement types.
* `romDraftVerifyCost`, `romDraftAllQueryCost`: verification-only (`q_I + q_S`) and total query
  cost weights on `ROMDraftQuery`.
* `romDraftConservationRel`: unextracted ROM draft-issuer witness relation enforcing commitment
  openings on `.issue` and `(V1)`–`(V4)` (`< bound`) plus balance conservation on `.spend`.
* `ROMDraftServerState`, `romDraftGate`, `romDraftBypass`, `romDraftReject`, `romDraftAcceptReal`,
  `romDraftOracleProg`: stateful verify-gated ROM draft-issuer handler components instantiating
  `VOLE.verifyGatedHandlerProg`.
* `runROMUnextractedDraftConservation`, `romUnextractedDraftConservationExperiment`: unextracted ROM
  draft-issuer execution and conservation game.
* `extractedDraftAdversaryOfROM`: straight-line extractor producing an
  `IssuerBridge.DraftAdversary`.

## Main results

* `extractedDraftAdversaryOfROM_verifyCostBounded`: preserves `m_proof` (`q_I + q_S`) under
  `IssuerBridge.draftVerifyCost`.
* `extractedDraftAdversaryOfROM_isQueryBounded`: preserves total `DraftQuery` budgets `m_all`.
* `unextractedDraftConservationExperiment_succProbability_le_extracted`: transfers
  `romUnextractedDraftConservationExperiment` to `IssuerBridge.extractedDraftConservationExperiment`
  with additive knowledge-soundness loss `voleithKSBound`.
* `unextractedDraftConservationExperiment_succProbability_le_prod_mk`: composes the transfer with
  `IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
  overspending by EUF-CMA against `targetForger`, commitment binding, and `voleithKSBound`.

## Implementation notes

The unextracted ROM draft-issuer handler `romDraftOracleProg` decomposes into four callbacks
(`romDraftGate`, `romDraftBypass`, `romDraftReject`, `romDraftAcceptReal`) passed to
`VOLE.verifyGatedHandlerProg`, paired with the relation-checked replacement `romDraftAcceptExt`
for `VOLE.toOuterMeasure_runWith_verifyGatedHandler_le`. The straight-line reduction
`extractedDraftAdversaryOfROM` mirrors the issuer's public bookkeeping in `ROMDraftShadowState`,
and `unextractedDraftConservationExperiment_succProbability_le_extracted` couples each query step
via `ProbOracleComp.runWith_map_state_of_redundant` to identify the extracted experiment law with
the relation-checked ROM run. Both sharp (`romDraftVerifyCost`) and total (`romDraftAllQueryCost`)
query-budget bounds factor through `extractedDraftAdversaryOfROM_costBounded_general`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20).
* [T. Zhang, C. Patton, S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Protocol Specification.
-/

public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols.VOLE IssuerBridge
open scoped ENNReal NNReal

/-! ### Draft ROM statements, queries, costs, and witness relation -/

/-- Public draft-style spend statement proved in zero knowledge (unlike `ROMSpendStatement`, the
refund `x'` is chosen later by `policy.chooseRefund` and is not bound into the client proof). -/
structure ROMDraftSpendStatement (Nullifier Context Commitment : Type) where
  /-- Issuer context bound into both input note and change commitment. -/
  ctx : Context
  /-- Spent input nullifier revealed publicly to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Commitment to the fresh change note `(newNullifier, ctx, newCredit, newOpening)`. -/
  changeCommitment : Commitment
  deriving DecidableEq

/-- Public statement variant (agreed issuance or pre-refund spend) proved in zero knowledge in
the unextracted ROM draft-issuer game. -/
inductive ROMDraftQueryStmt (Nullifier Context Commitment : Type) where
  /-- Agreed issuance commitment opening statement. -/
  | issue (stmt : ROMIssueStatement Context Commitment)
  /-- Pre-refund spend validity statement (`(V1)`–`(V4)`). -/
  | spend (stmt : ROMDraftSpendStatement Nullifier Context Commitment)
  deriving DecidableEq

/-- Public VOLEitH statement binding `publicKey` and `query` in the draft-issuer ROM game. -/
structure ROMDraftStmt (PK Nullifier Context Commitment : Type) where
  /-- Issuer public verification key bound into Fiat–Shamir challenges. -/
  publicKey : PK
  /-- Agreed issuance or pre-refund spend statement proven in zero knowledge. -/
  query : ROMDraftQueryStmt Nullifier Context Commitment
  deriving DecidableEq

/-- Client issuance submission in the unextracted ROM draft-issuer game: pairs an agreed ticket
index and commitment with its VOLEitH proof (without redundant client-supplied `(ctx, amount)`). -/
structure ROMDraftIssueRequest (Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Sequential index of the out-of-band agreement ticket. -/
  ticket : ℕ
  /-- Commitment to `(nullifier, agreed.ctx, agreed.amount, opening)`. -/
  commitment : Commitment
  /-- VOLEitH proof for `⟨pk, .issue ⟨agreed.ctx, agreed.amount, commitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Client spend submission in the unextracted ROM draft-issuer game, pairing public spend fields
with a zero-knowledge VOLEitH proof of `(V1)`–`(V4)` (without `refund`). -/
structure ROMDraftSpendRequest (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Issuer context bound into input and change notes. -/
  ctx : Context
  /-- Spent input nullifier revealed to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Fresh change commitment. -/
  changeCommitment : Commitment
  /-- VOLEitH proof for `⟨pk, .spend ⟨ctx, nullifier, debit, changeCommitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Queries admitted by the unextracted ROM draft-style issuer oracle. -/
inductive ROMDraftQuery (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg IssueHint : Type) where
  /-- Out-of-band issuance balance negotiation under `ctx` with policy hint `hint`. -/
  | agreeIssue (ctx : Context) (hint : IssueHint)
  /-- Agreed-ticket issuance submission with VOLEitH proof. -/
  | issue (req : ROMDraftIssueRequest Commitment d comLen rowLen Seed IV PreMsg)
  /-- Pre-refund spend submission with VOLEitH proof; the issuer chooses any refund `x'`. -/
  | spend (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
  deriving DecidableEq

section QuerySpecs

variable {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
  {Seed IV PreMsg IssueHint : Type}

/-- Reply type of each `ROMDraftQuery`: `Option IssueAgreement` for `.agreeIssue`, `Option Sig`
for `.issue`, and `Option (SpendReply Sig)` for `.spend`. -/
abbrev romDraftReply (Sig : Type) :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → Type
  | .agreeIssue _ _ => Option IssueAgreement
  | .issue _ => Option Sig
  | .spend _ => Option (SpendReply Sig)

/-- Combined oracle specification exposed to an unextracted ROM draft-issuer adversary. -/
abbrev ROMDraftConservationSpec (Nullifier Context Commitment : Type) (d sdLen comLen rowLen : ℕ)
    (PK Seed IV PreMsg Chal Sig IssueHint : Type) :=
  romDraftReply (Nullifier := Nullifier) (Context := Context) (Commitment := Commitment)
      (d := d) (comLen := comLen) (rowLen := rowLen) (Seed := Seed) (IV := IV) (PreMsg := PreMsg)
      (IssueHint := IssueHint) Sig ⊕ₒ
    VOLEITHROSpec d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal

/-- Verification cost charging `0` to `.agreeIssue` and `1` to each proof-carrying `.issue` or
`.spend` call (`q_I + q_S`). -/
@[expose] def romDraftVerifyCost :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 0
  | .issue _ => 1
  | .spend _ => 1

/-- Total draft-issuer query cost (`1` per `.agreeIssue`, `.issue`, or `.spend`). -/
@[expose] def romDraftAllQueryCost :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 1
  | .issue _ => 1
  | .spend _ => 1

end QuerySpecs

/-- Unextracted ROM draft-issuer witness relation, checking commitment opening on `.issue` and
`(V1)`–`(V4)` (`< bound` on `debit, oldCredit, oldRefund, newCredit`) plus balance conservation on
`.spend`. -/
@[expose] def romDraftConservationRel
    {PK SK Nullifier Context Opening Commitment Target Sig : Type}
    [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment) :
    ROMConservationWitness Nullifier Opening Sig → Bool
  | wit =>
    match stmt.query, wit with
    | .issue q, .issue w => decide (com w.nullifier q.ctx q.amount w.opening = q.commitment)
    | .spend q, .spend w =>
      decide (q.debit < bound ∧ w.oldCredit < bound ∧ w.oldRefund < bound ∧ w.newCredit < bound) &&
        S.verify stmt.publicKey
          (Credit.target com tag ⟨q.nullifier, q.ctx, w.oldCredit, w.oldRefund⟩ w.oldOpening)
          w.signature &&
        decide (com w.newNullifier q.ctx w.newCredit w.newOpening = q.changeCommitment) &&
        decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit)
    | _, _ => false

/-! ### Stateful verify-gated ROM draft-issuer oracle and experiment -/

/-- Private server state of the unextracted ROM draft-style issuer: policy state, issued agreement
tickets, consumed ticket indices, and public accepted request log. -/
structure ROMDraftServerState
    (Nullifier Context Commitment PolicyState : Type) where
  /-- Current private state of the issuer policy. -/
  policyState : PolicyState
  /-- Agreed issuance tickets indexed by allocation order. -/
  pending : List (AgreedTicket Context)
  /-- Ticket indices already redeemed by an accepted `.issue` call. -/
  consumed : List ℕ
  /-- Accepted public queries recorded in order. -/
  accepted : List (ROMConservationQuery Nullifier Context Commitment)

/-- Shadow bookkeeping state maintained by `extractedDraftAdversaryOfROM` in lockstep with the
public fields of `ROMDraftServerState` (`pending`, `consumed`, and `accepted`). -/
structure ROMDraftShadowState (Nullifier Context Commitment : Type) where
  /-- Agreed issuance tickets indexed by allocation order. -/
  pending : List (AgreedTicket Context)
  /-- Ticket indices already redeemed by an accepted `.issue` call. -/
  consumed : List ℕ
  /-- Accepted public queries recorded in order. -/
  accepted : List (ROMConservationQuery Nullifier Context Commitment)
  deriving DecidableEq

section DraftOracle

variable {d sdLen comLen rowLen : ℕ}
  {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}

/-- Stateful verification gate for the draft ROM issuer: `.agreeIssue` and precondition-failing
`.issue`/`.spend` queries return `none` (bypassing VOLEitH verification), while admitted `.issue`
and `.spend` queries return their public `(stmt, proof)` pair. -/
@[expose] def romDraftGate [DecidableEq Nullifier] [DecidableEq Context]
    (bound : ℕ) (pk : PK) :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      Option (ROMDraftStmt PK Nullifier Context Commitment ×
        VOLEITHProof d comLen rowLen Seed IV PreMsg)
  | .agreeIssue _ _, _ => none
  | .issue req, srv =>
      match srv.pending[req.ticket]? with
      | some agreed =>
          if req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then
            some (⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩, req.proof)
          else
            none
      | none => none
  | .spend req, srv =>
      if req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier then
        some (⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩, req.proof)
      else
        none

/-- Non-verified bypass handler for `romDraftOracleProg`: handles `.agreeIssue` via
`policy.agreeIssue` and returns `none` with unchanged state on rejected `.issue`/`.spend`
preconditions. -/
@[expose] noncomputable def romDraftBypass
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      ProbComp (romDraftReply Sig q ×
        ROMDraftServerState Nullifier Context Commitment PolicyState)
  | .agreeIssue ctx hint, srv => do
      let (amt?, pst') ← (policy.agreeIssue ctx hint).run srv.policyState
      match amt? with
      | none => pure (none, { srv with policyState := pst' })
      | some amt =>
          pure (some ⟨srv.pending.length, amt⟩,
            { srv with
              policyState := pst'
              pending := srv.pending ++ [⟨ctx, amt⟩] })
  | .issue _, srv => pure (none, srv)
  | .spend _, srv => pure (none, srv)

/-- Rejection reply (`none`) for every `ROMDraftQuery` variant. -/
@[expose] def romDraftReject :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      romDraftReply Sig q
  | .agreeIssue _ _ => none
  | .issue _ => none
  | .spend _ => none

/-- Post-verification acceptance continuation for the real unextracted ROM draft issuer. -/
@[expose] noncomputable def romDraftAcceptReal
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      ProbComp (romDraftReply Sig q ×
        ROMDraftServerState Nullifier Context Commitment PolicyState)
  | .agreeIssue _ _, srv => pure (none, srv)
  | .issue req, srv =>
      match srv.pending[req.ticket]? with
      | none => pure (none, srv)
      | some agreed =>
          (S.sign keys.2 (tag req.commitment 0)).map fun σ =>
            (some σ, { srv with
              consumed := req.ticket :: srv.consumed
              accepted := srv.accepted ++
                [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] })
  | .spend req, srv => do
      let (refund?, pst') ← (policy.chooseRefund req.ctx req.nullifier req.debit
        req.changeCommitment).run srv.policyState
      let srv₁ := { srv with policyState := pst' }
      match refund? with
      | none => pure (none, srv₁)
      | some refund =>
          if refund < bound then
            (S.sign keys.2 (tag req.changeCommitment refund)).map fun σ =>
              (some ⟨refund, σ⟩, { srv₁ with
                accepted := srv₁.accepted ++
                  [.spend ⟨req.ctx, req.nullifier, req.debit, refund,
                    req.changeCommitment⟩] })
          else
            pure (none, srv₁)

section OracleExecution

variable [DecidableEq Nullifier] [DecidableEq Context]
  [BEq (LeafQuery d Seed IV)]
  [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
  [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
  (tag : Commitment → ℕ → Target)

/-- `ProbComp` oracle handler implementing the unextracted ROM draft-style issuer and lazy
two-channel RO via `VOLE.verifyGatedHandlerProg`. -/
@[expose] noncomputable def romDraftOracleProg
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftServerState Nullifier Context Commitment PolicyState) ProbComp
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q) :=
  verifyGatedHandlerProg (comLen := comLen) (Seed := Seed) (IV := IV)
    expand chalToIdx (romDraftGate bound keys.1) checkRel
    (romDraftBypass policy) romDraftReject (romDraftAcceptReal tag S policy bound keys)

/-- Execute an unextracted ROM draft-style credit-conservation adversary against out-of-band
`policy.agreeIssue`, issuer-chosen `policy.chooseRefund`, `1 ≤ T < bound` / `< bound` `(V4)`
checks, VOLEitH verification (`voleithVerifyROM`), and the two-channel ROM. -/
@[expose] noncomputable def runROMUnextractedDraftConservation
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp (ROMConservationExecution PK Nullifier Context Commitment) := do
  let keys ← S.keyGen
  let pst₀ ← policy.init
  let s₀ : VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState :=
    (([], []), ⟨pst₀, [], [], []⟩)
  let ⟨targetCtx, _, finalSrv⟩ ← ((A keys.1).runState
    (romDraftOracleProg expand chalToIdx tag S policy checkRel bound keys)).run s₀
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Unextracted ROM draft-style VOLE-ACT credit-conservation experiment ([VOLEACT2026], Protocol
Specification), composing out-of-band `agreeIssue`, `chooseRefund`, `(V4)` range checks, and
straight-line extractable `leaf_hash::shake` VOLEitH proof verification. Wins if accepted spends in
`run.targetCtx` exceed accepted issuances plus granted refunds. -/
@[expose] noncomputable def romUnextractedDraftConservationExperiment
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) : Experiment :=
  romConservationAccept <$>
    runROMUnextractedDraftConservation expand chalToIdx tag checkRel S policy bound A

end OracleExecution

end DraftOracle

/-! ### Straight-line extractor and query-budget preservation -/

section ExtractedAdversary

variable {d sdLen comLen rowLen : ℕ}
  {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
  [DecidableEq Nullifier] [DecidableEq Context]
  [BEq (LeafQuery d Seed IV)]
  [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
  [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen)
  (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
  (chalToIdx : Chal → Fin (2 ^ d))
  (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
    (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
  (bound : ℕ)

/-- Stateful oracle handler implementing straight-line VOLEitH witness extraction for
`extractedDraftAdversaryOfROM`. -/
@[expose] noncomputable def consDraftToExtractedInner (pk : PK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT
        (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftShadowState Nullifier Context Commitment)
        (ProbOracleComp (draftReply (Nullifier := Nullifier) (Context := Context)
          (Opening := Opening) (Commitment := Commitment) (IssueHint := IssueHint) Sig))
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q)
  | .inl (.agreeIssue ctx hint), (roSt, sh) => do
      let ans ← ProbOracleComp.query (spec := draftReply Sig) (.agreeIssue ctx hint)
      let sh' := match ans with
        | none => sh
        | some ag => { sh with pending := sh.pending ++ [⟨ctx, ag.amount⟩] }
      pure (ans, (roSt, sh'))
  | .inl (.issue req), (roSt, sh) =>
      match sh.pending[req.ticket]? with
      | none => pure ((none : Option Sig), (roSt, sh))
      | some agreed =>
          if req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then do
            let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
              (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
                ⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ req.proof)
              voleithMemoizeProg).run roSt)
            if ok then
              match extractWitnessFromTrace expand decWit roSt.1 req.proof with
              | .spend _ => pure ((none : Option Sig), (roSt', sh))
              | .issue w => do
                  let sig? ← ProbOracleComp.query (spec := draftReply Sig)
                    (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩)
                  match sig? with
                  | none => pure ((none : Option Sig), (roSt', sh))
                  | some σ =>
                      pure ((some σ : Option Sig), (roSt', { sh with
                        consumed := req.ticket :: sh.consumed
                        accepted := sh.accepted ++
                          [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }))
            else pure ((none : Option Sig), (roSt', sh))
          else pure ((none : Option Sig), (roSt, sh))
  | .inl (.spend req), (roSt, sh) =>
      if req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier then do
        let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
          (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
            ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ req.proof)
          voleithMemoizeProg).run roSt)
        if ok then
          match extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | .issue _ => pure ((none : Option (SpendReply Sig)), (roSt', sh))
          | .spend w => do
              let rep? ← ProbOracleComp.query (spec := draftReply Sig)
                (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
                  w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                  w.newNullifier, w.newCredit, w.newOpening⟩)
              match rep? with
              | none => pure ((none : Option (SpendReply Sig)), (roSt', sh))
              | some rep =>
                  pure ((some rep : Option (SpendReply Sig)), (roSt', { sh with
                    accepted := sh.accepted ++
                      [.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund,
                        req.changeCommitment⟩] }))
        else pure ((none : Option (SpendReply Sig)), (roSt', sh))
      else pure ((none : Option (SpendReply Sig)), (roSt, sh))
  | .inr qRO, (roSt, sh) => do
      let (ans, roSt') ← ProbOracleComp.sample ((voleithMemoizeProg qRO).run roSt)
      pure (ans, (roSt', sh))

/-- Straight-line extracted-model `IssuerBridge.DraftAdversary` built from an unextracted ROM
draft-issuer adversary `A`: simulates `VOLEITHROSpec` locally, tracks agreed tickets/consumed
indices/spent nullifiers in sync with `draftIssuerOracle`, and on valid VOLEitH verification
extracts the witness without rewinding and forwards the reconstructed draft query. -/
@[expose] noncomputable def extractedDraftAdversaryOfROM
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    DraftAdversary Nullifier Context Opening Commitment PK Sig IssueHint := fun pk =>
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (consDraftToExtractedInner expand decWit chalToIdx checkRel bound pk))
    (A pk)).run (([], []), ⟨[], [], []⟩)

variable (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
  d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)

private theorem extractedDraftAdversaryOfROM_costBounded_general
    (inCost : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg
      IssueHint → ℕ)
    (outCost : DraftQuery Nullifier Context Opening Commitment Sig IssueHint → ℕ)
    (hAgree : ∀ ctx hint, outCost (.agreeIssue ctx hint) ≤ inCost (.agreeIssue ctx hint))
    (hIssueOne : ∀ req, 1 ≤ inCost (.issue req))
    (hSpendOne : ∀ req, 1 ≤ inCost (.spend req))
    (hOutLe : ∀ q, outCost q ≤ 1)
    {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim inCost (fun _ => 0)))
      (A pk) m) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) outCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m := by
  intro pk
  have hfwd (dq : DraftQuery Nullifier Context Opening Commitment Sig IssueHint)
      {α : Type} (k : draftReply Sig dq → ProbOracleComp (draftReply Sig) α)
      (hk : ∀ ans, IsCostBounded (Sum.elim (fun _ => 0) outCost) (k ans) 0) :
      IsCostBounded (Sum.elim (fun _ => 0) outCost)
        (ProbOracleComp.query (spec := draftReply Sig) dq >>= k) 1 :=
    ((ProbOracleComp.isCostBounded_query outCost dq).mono (hOutLe dq)).bind_zero_right hk
  have hgate {α β : Type} (p : ProbComp (Bool × α))
      (f : Bool × α → ProbOracleComp (draftReply Sig) β) (g : Bool × α → β)
      (hf : ∀ x, IsCostBounded (Sum.elim (fun _ => 0) outCost) (f x) 1) :
      IsCostBounded (Sum.elim (fun _ => 0) outCost)
        (ProbOracleComp.sample p >>= fun x => if x.1 then f x else pure (g x)) 1 :=
    ProbOracleComp.isCostBounded_sample_bind fun
      | (false, _) => .pure _ 1
      | (true, a) => hf (true, a)
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q ⟨roSt, sh⟩ => ?_) (hm pk) _
  rcases q with (⟨ctx, hint⟩ | req | req) | qRO <;>
    simp only [consDraftToExtractedInner, StateT.run, Sum.elim_inl, Sum.elim_inr]
  · exact ((ProbOracleComp.isCostBounded_query outCost (.agreeIssue ctx hint)).mono
      (hAgree ctx hint)).bind_pure
  · refine IsCostBounded.mono ?_ (hIssueOne req)
    rcases sh.pending[req.ticket]? with _ | agreed
    · exact .pure _ 1
    · dsimp only
      split_ifs
      · refine hgate _ _ _ fun _ => ?_
        cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
        | spend _ => exact .pure _ 1
        | issue w => exact hfwd _ _ fun ans => by cases ans <;> exact .pure _ 0
      · exact .pure _ 1
  · refine IsCostBounded.mono ?_ (hSpendOne req)
    split_ifs
    · refine hgate _ _ _ fun _ => ?_
      cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
      | issue _ => exact .pure _ 1
      | spend w => exact hfwd _ _ fun ans => by cases ans <;> exact .pure _ 0
    · exact .pure _ 1
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- `extractedDraftAdversaryOfROM` preserves sharp verification query budgets `m_proof`
(`q_I + q_S`, charging `0` to `.agreeIssue` calls) under `IssuerBridge.draftVerifyCost`. -/
theorem extractedDraftAdversaryOfROM_verifyCostBounded {m_proof : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) draftVerifyCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m_proof :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftVerifyCost draftVerifyCost
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [draftVerifyCost]) hm

/-- `extractedDraftAdversaryOfROM` preserves total draft-issuer query budgets: every
`VOLEITHROSpec` call costs `0` extracted `DraftQuery` calls, and each `ROMDraftQuery` calls
`DraftQuery` at most once. -/
theorem extractedDraftAdversaryOfROM_isQueryBounded {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftAllQueryCost (fun _ => 0))) (A pk) m) :
    ∀ pk, (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A
        pk).IsQueryBounded m :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftAllQueryCost (fun _ => 1)
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hm

end ExtractedAdversary

/-! ### Verify-gated transfer and conservation bounds -/

section ConservationReduction

variable {d sdLen comLen rowLen : ℕ}
  {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
    IssueHint : Type}

private noncomputable def romDraftAcceptExt
    [DecidableEq Commitment] [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
    (tr₁ : LeafTrace d sdLen comLen Seed IV)
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment)
    (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg)
    (srv : ROMDraftServerState Nullifier Context Commitment PolicyState) :
    ProbComp (romDraftReply Sig q × ROMDraftServerState Nullifier Context Commitment PolicyState) :=
  if romDraftConservationRel com tag S bound stmt (extractWitnessFromTrace expand decWit tr₁ prf)
  then romDraftAcceptReal tag S policy bound keys q srv
  else pure (romDraftReject q, srv)

private def romDraftAcceptPred [DecidableEq Context] :
    Context × (VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState) → Bool :=
  fun (ctx, (_, srv)) =>
    decide (romIssuedAmount srv.accepted ctx + romGrantedRefund srv.accepted ctx <
      romSpentDebit srv.accepted ctx)

private structure ROMDraftInit (PK SK PolicyState : Type) where
  pk : PK
  sk : SK
  policyState : PolicyState

private noncomputable def romDraftKeyPolDist
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) :
    PMF (ROMDraftInit PK SK PolicyState) :=
  (ProbComp.eval S.keyGen).bind fun keys =>
    (ProbComp.eval policy.init).map fun pst₀ => ⟨keys.1, keys.2, pst₀⟩

private theorem romDraftVerifyCost_pos_of_gate [DecidableEq Nullifier] [DecidableEq Context]
    (bound : ℕ) (pk : PK)
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint)
    (srv : ROMDraftServerState Nullifier Context Commitment PolicyState)
    (sp : ROMDraftStmt PK Nullifier Context Commitment ×
      VOLEITHProof d comLen rowLen Seed IV PreMsg)
    (h : romDraftGate bound pk q srv = some sp) :
    1 ≤ romDraftVerifyCost q := by
  cases q <;> simp [romDraftGate, romDraftVerifyCost] at h ⊢

private theorem acceptDraftSpendPre_eq_and_romDraftConservationRel
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (bound : ℕ) (pk : PK)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
    (w : ROMSpendWitness Nullifier Opening Sig) :
    acceptDraftSpendPre com tag S bound pk ist
        ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
          w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
          w.newNullifier, w.newCredit, w.newOpening⟩ =
      ((req.debit < bound && !romHasSpentNullifier
          (ist.accepted.map romConservationToPublicQuery) req.ctx req.nullifier) &&
        romDraftConservationRel com tag S bound
          ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ (.spend w)) := by
  refine Bool.eq_iff_iff.2 ?_
  dsimp only [acceptDraftSpendPre, DraftSpendRequest.withinRange, romDraftConservationRel,
    Conservation.acceptRequest, Conservation.acceptLocal, Conservation.SpendRequest.inputNote,
    DraftSpendRequest.toSpendRequest]
  simp only [← romHasSpentNullifier_map, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  tauto

section CouplingAndBounds

variable [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
  [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
  [LawfulBEq (FSQuery d comLen rowLen
    (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
  [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen)
  (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
  (chalToIdx : Chal → Fin (2 ^ d))
  (com : Nullifier → Context → ℕ → Opening → Commitment)

/-- Concrete query-bounded reduction (not an asymptotic PPT certificate; #7068): winning
`romUnextractedDraftConservationExperiment` transfers straight-line via
`extractedDraftAdversaryOfROM` to `IssuerBridge.extractedDraftConservationExperiment` with loss at
most `voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel`, where
`m_proof` counts `.issue` and `.spend` queries (`romDraftVerifyCost`, charging `0` to
`.agreeIssue`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_extracted
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com tag S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx tag checkRel S policy bound
        A).succProbability ≤
      (extractedDraftConservationExperiment com tag S policy bound
        (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  -- Step 1: apply the pointwise verify-gated transfer over `init ∼ romDraftKeyPolDist`.
  refine bind_tsum_add_voleithKSBound_toNNReal _ _ (romDraftKeyPolDist S policy) _ _ _
    (fun init => toOuterMeasure_runWith_verifyGatedHandler_le expand decWit chalToIdx
      (romDraftConservationRel com tag S bound) (romDraftGate bound init.pk) checkRel hSound
      (romDraftBypass policy) romDraftReject
      (romDraftAcceptReal tag S policy bound (init.pk, init.sk))
      (romDraftAcceptExt expand decWit com tag S policy bound (init.pk, init.sk))
      (fun _ _ _ _ _ _ hrel => by simp [romDraftAcceptExt, hrel])
      ⟨init.policyState, [], [], []⟩ (A init.pk) romDraftVerifyCost
      (romDraftVerifyCost_pos_of_gate bound init.pk) (hm init.pk) (hleaf init.pk) (hfs init.pk)
      romDraftAcceptPred)
    (by simp only [romUnextractedDraftConservationExperiment, runROMUnextractedDraftConservation,
      romDraftOracleProg, romDraftKeyPolDist, ProbOracleComp.eval_runState,
      verifyGatedHandlerProg_eval, romConservationAccept, romDraftAcceptPred,
      pmf_norm, PMF.map, Function.comp_def]) ?_
  -- Step 2: couple the extracted experiment to the `romDraftAcceptExt`-gated ROM run.
  simp only [extractedDraftConservationExperiment, runExtractedDraftConservation,
    extractedDraftAdversaryOfROM, romDraftKeyPolDist, ProbOracleComp.eval_runState,
    runWith_norm, pmf_norm]
  congr 1 with ⟨pk, sk⟩ : 1
  congr 1 with pst₀ : 1
  have hred := ProbOracleComp.runWith_map_state_of_redundant
    (fun q (innerSt, ist) => PMF.map (fun ((a, b), c) => (a, b, c))
      (ProbOracleComp.runWith
        (fun dq i => ProbComp.eval ((draftIssuerOracle com tag S policy bound (pk, sk) dq).run i))
        (consDraftToExtractedInner expand decWit chalToIdx checkRel bound pk q innerSt) ist))
    (verifyGatedHandler expand chalToIdx (romDraftGate bound pk) checkRel (romDraftBypass policy)
      romDraftReject (romDraftAcceptExt expand decWit com tag S policy bound (pk, sk)))
    (fun ((roSt, _), ist) => (roSt, ⟨ist.policyState, ist.pending, ist.consumed,
      ist.accepted.map romConservationToPublicQuery⟩))
    (fun ((_, sh), _) => sh) (fun (_, srv) => ⟨srv.pending, srv.consumed, srv.accepted⟩)
    ?_ (A pk) ((([], []), ⟨[], [], []⟩), ⟨pst₀, [], [], []⟩) rfl
  · simpa only [StateT.run, pmf_norm, PMF.map, Function.comp_def, extractedDraftConservationAccept,
      Conservation.extractedConservationAccept, romDraftAcceptPred,
      ← romIssuedAmount_map, ← romGrantedRefund_map, ← romSpentDebit_map, List.map_map,
      List.map_nil] using congrArg (PMF.map romDraftAcceptPred) hred
  -- Step 3: per-query coupling across `.agreeIssue`, `.issue`, `.spend`, and RO queries.
  intro q ⟨⟨roSt, sh⟩, ist⟩ hs
  obtain rfl : sh = ⟨ist.pending, ist.consumed, ist.accepted.map _⟩ := hs
  rcases q with (⟨ctx, hint⟩ | req | req) | qRO <;>
    simp only [consDraftToExtractedInner, verifyGatedHandler, romDraftGate, pmf_norm]
  · simp only [romDraftBypass, runWith_norm, pmf_norm, run_draftIssuerOracle_agreeIssue]
    congr 1 with ⟨_ | amt, pst'⟩ : 1 <;> simp [runWith_norm, pmf_norm]
  · rcases hpen : ist.pending[req.ticket]? with _ | agreed
    · simp [romDraftBypass, runWith_norm, pmf_norm]
    dsimp only
    split_ifs with hcond
    · simp only [runWith_norm, pmf_norm, ProbOracleComp.eval_runState, eval_voleithMemoizeProg]
      congr 1 with ⟨_ | _, roSt'⟩ : 1
      · simp [romDraftReject, runWith_norm, pmf_norm]
      rcases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with w | _
      · simp only [romDraftAcceptExt, hwit, ite_true, runWith_norm, pmf_norm,
          run_draftIssuerOracle_issue]
        by_cases hcom : com w.nullifier agreed.ctx agreed.amount w.opening = req.commitment <;>
          simp [acceptDraftIssue, hpen, hcond, hcom, romDraftConservationRel, romDraftAcceptReal,
            romDraftReject, Conservation.Request.signedMessage, romConservationToPublicQuery,
            runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      · simp [romDraftAcceptExt, hwit, romDraftConservationRel, romDraftReject, runWith_norm,
          pmf_norm]
    · simp [romDraftBypass, runWith_norm, pmf_norm]
  · split_ifs with hcond
    · simp only [runWith_norm, pmf_norm, ProbOracleComp.eval_runState, eval_voleithMemoizeProg]
      congr 1 with ⟨_ | _, roSt'⟩ : 1
      · simp [romDraftReject, runWith_norm, pmf_norm]
      rcases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with _ | w
      · simp [romDraftAcceptExt, hwit, romDraftConservationRel, romDraftReject, runWith_norm,
          pmf_norm]
      · simp only [romDraftAcceptExt, hwit, ite_true, runWith_norm, pmf_norm,
          run_draftIssuerOracle_spend, acceptDraftSpendPre_eq_and_romDraftConservationRel,
          hcond, Bool.true_and]
        refine Eq.trans (b := PMF.bind (α := Option (SpendReply Sig) × _)
          (ProbComp.eval (α := Option (SpendReply Sig) × _) _)
          (fun a : Option (SpendReply Sig) × _ => _)) rfl ?_
        cases romDraftConservationRel com tag S bound _ (.spend w)
        · simp [romDraftReject, runWith_norm, pmf_norm]
        · simp only [↓reduceIte, romDraftAcceptReal, pmf_norm]
          congr 1 with ⟨_ | refund, pst'⟩ : 1
          · simp [runWith_norm, pmf_norm]
          · dsimp only
            split_ifs with hlt
            · simp only [Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
                ProbComp.eval_freeMMap, pmf_norm, PMF.map, Function.comp_def]
              congr 1 with σ : 1
              simp [romConservationToPublicQuery, runWith_norm, pmf_norm]
            · simp [runWith_norm, pmf_norm]
    · simp [romDraftBypass, runWith_norm, pmf_norm]
  · simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def, StateT.run,
      eval_voleithMemoizeProg]

/-- Concrete query-bounded unextracted ROM draft-issuer credit conservation at `tag = Prod.mk`:
composes `unextractedDraftConservationExperiment_succProbability_le_extracted` with
`IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
overspending by EUF-CMA against `targetForger`, commitment binding for `CS`, and `voleithKSBound`
(charging `m_proof` only on `.issue`/`.spend`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_prod_mk
    {K : Type}
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (S : Signature.Scheme PK SK (Commitment × ℕ) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com Prod.mk S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx Prod.mk checkRel S policy bound
        A).succProbability ≤
      (S.eufCmaExperiment
          (targetForger (Credit.target com Prod.mk)
            (Conservation.noteForger com Prod.mk S
              (bridgeAdversary com Prod.mk S policy bound
                (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))
          ).succProbability +
        (CS.bindingExperiment
          (Conservation.commitmentBindingReduction com S
            (bridgeAdversary com Prod.mk S policy bound
              (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
          ).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel :=
  (unextractedDraftConservationExperiment_succProbability_le_extracted expand decWit chalToIdx com
    Prod.mk S policy checkRel hSound A hm hleaf hfs).trans
    (add_le_add_left
      (extractedDraftConservationExperiment_succProbability_le_prod_mk com CS hverify S policy bound
        _) _)

end CouplingAndBounds

end ConservationReduction

end Cslib.Crypto.AnonymousToken
