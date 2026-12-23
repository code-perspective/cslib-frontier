/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Verifiable Distributed Aggregation Functions (VDAF)

Intermediate formalization of the abstract syntax, execution semantics, and information-theoretic
security definitions for Verifiable Distributed Aggregation Functions (VDAFs), motivated by the
IRTF CFRG Internet-Draft `draft-irtf-cfrg-vdaf` (background context only; locator not verified;
tracking issue `#18077`):

* `Cslib.Crypto.Protocols.VDAF`: an `s`-aggregator VDAF parameterized by its protocol data types,
  verification-key sampler `sampleVerifyKey`, probabilistic client sharding algorithm `shard`,
  preparation lifecycle (`prepInit`, `prepSharesToPrep`, `prepNext`, `prepRounds`), per-aggregator
  `aggregate`, and collector `unshard`.
* Execution semantics: `sequenceFin`, `runPrepSteps`, `runPrep`, `runHonestBatch`, and
  `realBatchView` execute preparation, full honest batch aggregation, and the joint view observed by
  a static semi-honest coalition `I : Finset (Fin s)` together with all aggregators' final aggregate
  shares.
* Security notions:
  - `VDAF.IsCorrect`: honest sharding, preparation, aggregation, and unsharding of valid reports
    recovers the target aggregate function `aggFn` with exact probability `1`.
  - `VDAF.IsSingleReportPrepRobust`: single-report non-adaptive preparation-only robustness against
    arbitrary malformed client submissions, bounding aggregator disagreement (`disagreementGame`)
    and acceptance of submissions violating a nonce-aware `validReport` (`invalidAcceptGame`) by
    `ε : ℝ≥0`. This intermediate predicate omits aggregation refinement and multi-report shared-key
    adaptive soundness (`#18077`).
  - `VDAF.HasBatchRefinement`: aggregation-integrity / refinement property tying every accepted
    batch of `validReport`-satisfying `ClientSubmission`s through `aggregate` and `unshard` to
    `some (aggFn aggParam ...)` on valid refined measurements.
  - `VDAF.IsSingleReportRobust`: combines `IsSingleReportPrepRobust` and `HasBatchRefinement` for
    single-report fresh-`vk` non-adaptive submissions (still falling short of full multi-report
    shared-`vk` adaptive VDAF robustness, tracked in `#18077`).
  - `VDAF.IsTPrivate`: any coalition `I` of at most `t` corrupted aggregators (even together with
    all aggregators' final aggregate shares and full preparation transcripts, including shares
    emitted prior to partial aborts) has a joint view perfectly simulatable from the aggregation
    parameter, report nonces, and aggregate output alone.

## Scope

This module is an intermediate interface and information-theoretic security layer (`#18077`); no
primary-source draft revision, section/page locators, or `CslibFrontierResults/` entries are
claimed, and `draft-irtf-cfrg-vdaf` is cited only as background context (locator not verified).
In particular, full multi-report adaptive VDAF robustness under a shared verification key is not
defined here and remains open under `#18077`: `IsSingleReportPrepRobust` covers single-report
non-adaptive preparation agreement/rejection only, and `IsSingleReportRobust` adds batch
aggregation refinement while retaining the single-report fresh-`vk` robustness games.

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.ShardOutput`, `Cslib.Crypto.Protocols.VDAF.PrepInitOutput`,
  `Cslib.Crypto.Protocols.VDAF.PrepStep`, `Cslib.Crypto.Protocols.VDAF.PrepRound`,
  `Cslib.Crypto.Protocols.VDAF.PrepTranscript`, `Cslib.Crypto.Protocols.VDAF.Report`,
  `Cslib.Crypto.Protocols.VDAF.ClientSubmission`,
  `Cslib.Crypto.Protocols.VDAF.ReportCoalitionView`,
  `Cslib.Crypto.Protocols.VDAF.BatchCoalitionView`: structured VDAF protocol records.
* `Cslib.Crypto.Protocols.VDAF`: abstract `s`-aggregator VDAF interface (`shard`, `prepInit`,
  `prepSharesToPrep`, `prepNext`, `aggregate`, `unshard`).
* `Cslib.Crypto.Protocols.VDAF.runPrep`, `Cslib.Crypto.Protocols.VDAF.runSubmissionsOutShares`,
  `Cslib.Crypto.Protocols.VDAF.runHonestBatch`, `Cslib.Crypto.Protocols.VDAF.realBatchView`:
  preparation, batch submission output collection, end-to-end honest batch execution, and
  coalition view experiments.
* `Cslib.Crypto.Protocols.VDAF.disagreementGame`,
  `Cslib.Crypto.Protocols.VDAF.invalidAcceptGame`: Boolean single-report robustness games.
* `Cslib.Crypto.Protocols.VDAF.IsCorrect`, `Cslib.Crypto.Protocols.VDAF.IsSingleReportPrepRobust`,
  `Cslib.Crypto.Protocols.VDAF.HasBatchRefinement`,
  `Cslib.Crypto.Protocols.VDAF.IsSingleReportRobust`, `Cslib.Crypto.Protocols.VDAF.IsTPrivate`:
  VDAF correctness, single-report robustness / refinement predicates, and `t`-privacy.

## Main results

* `Cslib.Crypto.Protocols.VDAF.sequenceFin_eq_some_iff`: characterization of option sequencing
  over `Fin s`.
* `Cslib.Crypto.Protocols.VDAF.IsTPrivate.exists_sim_advantage_eq_zero`: exact `t`-privacy implies
  zero distinguishing advantage against the simulator for every Boolean distinguisher.

## References

* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`, background context;
  locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib.Crypto Cslib.Probability
open scoped NNReal

namespace VDAF

/-- Sequence a finite tuple of optional values into an optional tuple, returning `none` if any
coordinate is `none`. -/
@[expose] def sequenceFin {α : Type} : {s : ℕ} → (Fin s → Option α) → Option (Fin s → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => do
      let a ← f 0
      let rest ← sequenceFin (fun i => f i.succ)
      pure (Fin.cons a rest)

/-- `sequenceFin f = some g` holds if and only if every coordinate `f i` equals `some (g i)`. -/
theorem sequenceFin_eq_some_iff {α : Type} :
    ∀ {s : ℕ} (f : Fin s → Option α) (g : Fin s → α),
      sequenceFin f = some g ↔ ∀ i : Fin s, f i = some (g i)
  | 0, _, _ => by
      simp only [sequenceFin, Option.some.injEq]
      exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | s + 1, f, g => by
      constructor
      · intro h
        simp only [sequenceFin, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        rcases h with ⟨a, ha, rest, hrest, rfl⟩
        have htail := (sequenceFin_eq_some_iff (fun i => f i.succ) rest).mp hrest
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.cons_zero] using ha
        · intro j
          simpa only [Fin.cons_succ] using htail j
      · intro h
        have h0 : f 0 = some (g 0) := h 0
        have htail : sequenceFin (fun i => f i.succ) = some (fun i => g i.succ) :=
          (sequenceFin_eq_some_iff (fun i => f i.succ) (fun i => g i.succ)).mpr
            (fun i => h i.succ)
        simp only [sequenceFin, Option.bind_eq_bind, h0, Option.bind_some, htail,
          Option.pure_def, Option.some.injEq]
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
        · intro j
          simp only [Fin.cons_succ]

/-- Applying `sequenceFin` to a tuple of `some` values returns the underlying function. -/
@[simp] theorem sequenceFin_some {α : Type} {s : ℕ} (g : Fin s → α) :
    sequenceFin (fun i => some (g i)) = some g :=
  (sequenceFin_eq_some_iff _ _).mpr fun _ => rfl

/-- Output of a client's `shard` invocation: a broadcast public share and one private input share
per aggregator. -/
structure ShardOutput (PublicShare InputShare : Type) (s : ℕ) where
  /-- Public share broadcast to all aggregators. -/
  publicShare : PublicShare
  /-- Private input shares, one per aggregator. -/
  inputShares : Fin s → InputShare

/-- Output of a single aggregator's `prepInit` call: its initial preparation state and first
preparation share. -/
structure PrepInitOutput (PrepState PrepShare : Type) where
  /-- Local preparation state retained for `prepNext`. -/
  state : PrepState
  /-- Preparation share broadcast to peer aggregators. -/
  share : PrepShare

/-- Transition returned by an aggregator's `prepNext` call. -/
inductive PrepStep (PrepState PrepShare OutShare : Type) where
  /-- Continue preparation for another round with updated state and broadcast share. -/
  | continue (state : PrepState) (share : PrepShare)
  /-- Finish preparation and emit the aggregator's output share. -/
  | finish (outShare : OutShare)
  /-- Reject the report as invalid. -/
  | reject

/-- Extract the continuation state and share from a `PrepStep`, or `none` if finished/rejected. -/
@[expose] def PrepStep.toContinue? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option (PrepInitOutput PrepState PrepShare)
  | .continue st sh => some ⟨st, sh⟩
  | .finish _ => none
  | .reject => none

/-- Extract the output share from a `PrepStep`, or `none` if continuing/rejected. -/
@[expose] def PrepStep.toFinish? {PrepState PrepShare OutShare : Type} :
    PrepStep PrepState PrepShare OutShare → Option OutShare
  | .finish out => some out
  | .continue _ _ => none
  | .reject => none

/-- Broadcast transcript of one preparation round: each aggregator's optional `PrepShare` (`none`
if that aggregator aborted before emitting a share in this round) together with the combined
`PrepMessage` produced by `prepSharesToPrep` (if all aggregators emitted shares and
`prepSharesToPrep` succeeded). -/
structure PrepRound (PrepShare PrepMessage : Type) (s : ℕ) where
  /-- Per-aggregator preparation shares emitted in this round (`none` if that aggregator did not
  emit a share). -/
  shares : Fin s → Option PrepShare
  /-- Combined preparation message returned by `prepSharesToPrep`, or `none` on failure or partial
  abort. -/
  message : Option PrepMessage

/-- Trailing preparation round recording any `.continue` shares emitted by aggregators when
preparation terminates (at the round limit or because another aggregator finished or rejected), or
`[]` if no aggregator returned `.continue`. -/
@[expose] def trailingContinueRounds {PrepState PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (steps : Fin s → PrepStep PrepState PrepShare OutShare) :
    List (PrepRound PrepShare PrepMessage s) :=
  if ∃ j : Fin s, (steps j).toContinue?.isSome then
    [⟨fun j => (steps j).toContinue?.map PrepInitOutput.share, none⟩]
  else
    []

/-- Full outcome of running preparation on a single report across all `s` aggregators: the list of
round transcripts and each aggregator's optional output share (`none` on rejection). -/
structure PrepTranscript (PrepShare PrepMessage OutShare : Type) (s : ℕ) where
  /-- Broadcast round transcripts in execution order. -/
  rounds : List (PrepRound PrepShare PrepMessage s)
  /-- Per-aggregator preparation output (`some out` on acceptance, `none` on rejection). -/
  outShares : Fin s → Option OutShare

/-- `true` iff every aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.allAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∀ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff at least one aggregator accepted and produced an output share. -/
@[expose] def PrepTranscript.anyAccepted {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  decide (∃ j : Fin s, (tr.outShares j).isSome)

/-- `true` iff all aggregators agree on acceptance versus rejection. -/
@[expose] def PrepTranscript.consistent {PrepShare PrepMessage OutShare : Type} {s : ℕ}
    (tr : PrepTranscript PrepShare PrepMessage OutShare s) : Bool :=
  tr.allAccepted || !tr.anyAccepted

/-- A single client report input consisting of a measurement and its per-report nonce. -/
structure Report (Measurement Nonce : Type) where
  /-- The client's private measurement. -/
  measurement : Measurement
  /-- Public per-report nonce. -/
  nonce : Nonce

/-- A single (possibly malformed) client submission to preparation: a nonce, a broadcast public
share, and one input share per aggregator. -/
structure ClientSubmission (Nonce PublicShare InputShare : Type) (s : ℕ) where
  /-- Public per-report nonce. -/
  nonce : Nonce
  /-- Broadcast public share. -/
  publicShare : PublicShare
  /-- Input shares delivered to the `s` aggregators. -/
  inputShares : Fin s → InputShare

/-- View of a single report observed by a static coalition `I : Finset (Fin s)` of aggregators: the
public share, the coalition's input shares, and the broadcast preparation round transcripts. -/
structure ReportCoalitionView (PublicShare InputShare PrepShare PrepMessage : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Broadcast public share of the report. -/
  publicShare : PublicShare
  /-- Private input shares received by the corrupted aggregators in `I`. -/
  inputShares : (j : I) → InputShare
  /-- Broadcast preparation shares and messages exchanged during preparation. -/
  prepRounds : List (PrepRound PrepShare PrepMessage s)

/-- Joint batch view observed by a static coalition `I : Finset (Fin s)` of aggregators together
with all aggregators' final aggregate shares (modeling collusion with the collector). -/
structure BatchCoalitionView
    (VerifyKey PublicShare InputShare PrepShare PrepMessage AggShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Shared verification key sampled for the aggregation task. -/
  verifyKey : VerifyKey
  /-- Per-report views observed during sharding and preparation. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Final aggregate shares submitted by all `s` aggregators to the collector. -/
  aggShares : Fin s → AggShare

/-- Result of sharding and preparing a batch of honest client reports for a fixed verification key:
the per-report coalition views together with each aggregator's list of accepted output shares. -/
structure BatchPrepTrace
    (PublicShare InputShare PrepShare PrepMessage OutShare : Type)
    (s : ℕ) (I : Finset (Fin s)) where
  /-- Per-report coalition views in report order. -/
  reportViews : List (ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I)
  /-- Output shares collected by each aggregator (appended whenever that aggregator accepts). -/
  outShares : Fin s → List OutShare
  /-- `true` iff every report in the batch was accepted by all `s` aggregators. -/
  allReportsAccepted : Bool

end VDAF

/-- Abstract `s`-aggregator Verifiable Distributed Aggregation Function (motivated by
`draft-irtf-cfrg-vdaf`, locator not verified) parameterized by its protocol data types. -/
structure VDAF (s : ℕ)
    (Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type) where
  /-- Maximum number of preparation rounds (`1` for `Prio3`). -/
  prepRounds : ℕ
  /-- Sampler for the shared verification key. -/
  sampleVerifyKey : ProbComp VerifyKey
  /-- Probabilistic client sharding algorithm. -/
  shard : Measurement → Nonce → ProbComp (VDAF.ShardOutput PublicShare InputShare s)
  /-- Per-aggregator preparation initialization. -/
  prepInit : VerifyKey → Fin s → AggParam → Nonce → PublicShare → InputShare →
    Option (VDAF.PrepInitOutput PrepState PrepShare)
  /-- Combine all `s` preparation shares into a preparation message. -/
  prepSharesToPrep : AggParam → (Fin s → PrepShare) → Option PrepMessage
  /-- Per-aggregator preparation transition function. -/
  prepNext : PrepState → PrepMessage → VDAF.PrepStep PrepState PrepShare OutShare
  /-- Per-aggregator accumulation of output shares into an aggregate share. -/
  aggregate : AggParam → List OutShare → AggShare
  /-- Collector reconstruction of the final aggregate from all `s` aggregate shares and report
  count. -/
  unshard : AggParam → (Fin s → AggShare) → ℕ → Option Aggregate

namespace VDAF

variable {s : ℕ}
variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Execute up to `fuel` rounds of `prepSharesToPrep` and `prepNext` from initial per-aggregator
states and preparation shares, preserving every broadcast `PrepShare` emitted before termination or
partial abort. -/
@[expose] def runPrepSteps
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate) :
    ℕ → AggParam → (Fin s → PrepState) → (Fin s → PrepShare) →
      PrepTranscript PrepShare PrepMessage OutShare s
  | 0, _, _, shares => ⟨[⟨fun j => some (shares j), none⟩], fun _ => none⟩
  | 1, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩
  | k + 2, aggParam, states, shares =>
      let msg? := v.prepSharesToPrep aggParam shares
      let rd : PrepRound PrepShare PrepMessage s := ⟨fun j => some (shares j), msg?⟩
      match msg? with
      | none => ⟨[rd], fun _ => none⟩
      | some msg =>
          let steps := fun j => v.prepNext (states j) msg
          match sequenceFin (fun j => (steps j).toContinue?) with
          | some nexts =>
              let tail := v.runPrepSteps (k + 1) aggParam
                (fun j => (nexts j).state) (fun j => (nexts j).share)
              ⟨rd :: tail.rounds, tail.outShares⟩
          | none =>
              ⟨rd :: trailingContinueRounds steps, fun j => (steps j).toFinish?⟩

/-- Run full preparation across all `s` aggregators on a report `(pubShare, inShares)`, retaining
any `PrepShare`s emitted by non-failing aggregators even when another aggregator aborts in
`prepInit` or `prepNext`. -/
@[expose] def runPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) :
    PrepTranscript PrepShare PrepMessage OutShare s :=
  let inits? := fun j => v.prepInit vk j aggParam nonce pubShare (inShares j)
  match sequenceFin inits? with
  | none => ⟨[⟨fun j => (inits? j).map PrepInitOutput.share, none⟩], fun _ => none⟩
  | some inits =>
      v.runPrepSteps v.prepRounds aggParam (fun j => (inits j).state) (fun j => (inits j).share)

/-- Run preparation on a batch of client submissions under `(vk, aggParam)` and collect each
aggregator's accepted output shares in submission order, returning `none` if any aggregator rejects
any submission. -/
@[expose] def runSubmissionsOutShares
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (ClientSubmission Nonce PublicShare InputShare s) → Option (Fin s → List OutShare)
  | [] => some (fun _ => [])
  | sub :: rest => do
      let outs ← sequenceFin
        (v.runPrep vk aggParam sub.nonce sub.publicShare sub.inputShares).outShares
      let tail ← v.runSubmissionsOutShares vk aggParam rest
      pure (fun j => outs j :: tail j)

/-- Shard and prepare a list of honest client reports under a fixed verification key `vk`,
recording both the coalition `I`'s report views and each aggregator's accepted output shares. -/
@[expose] def runBatchPrep
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (vk : VerifyKey) (aggParam : AggParam) :
    List (Report Measurement Nonce) →
      ProbComp (BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare s I)
  | [] => pure ⟨[], fun _ => [], true⟩
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let tail ← v.runBatchPrep I vk aggParam rest
      let rv : ReportCoalitionView PublicShare InputShare PrepShare PrepMessage s I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin s → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tail.outShares j
        | none => tail.outShares j
      pure ⟨rv :: tail.reportViews, outs, tr.allAccepted && tail.allReportsAccepted⟩

/-- Full honest end-to-end VDAF execution on a batch of client reports: sample `vk`, shard and
prepare each report, accumulate each aggregator's output shares via `aggregate`, and combine via
`unshard` (returning `none` if any report failed preparation). -/
@[expose] def runHonestBatch
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (reports : List (Report Measurement Nonce)) :
    ProbComp (Option Aggregate) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep ∅ vk aggParam reports
  if trace.allReportsAccepted then
    pure (v.unshard aggParam (fun j => v.aggregate aggParam (trace.outShares j)) reports.length)
  else
    pure none

/-- Exact VDAF correctness: on any batch of valid reports, honest sharding, preparation,
aggregation, and unsharding recovers `aggFn` with probability `1`. -/
@[expose] def IsCorrect
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
    (∀ r ∈ reports, valid aggParam r.measurement) →
    ProbComp.eval (v.runHonestBatch aggParam reports) =
      PMF.pure (some (aggFn aggParam (reports.map Report.measurement)))

/-- Boolean game testing whether a client submission causes honest aggregators to disagree on
acceptance versus rejection during preparation. -/
@[expose] noncomputable def disagreementGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure !(v.runPrep vk aggParam nonce pubShare inShares).consistent

/-- Boolean game testing whether a client submission is accepted by at least one honest aggregator
during preparation. -/
@[expose] noncomputable def invalidAcceptGame
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (aggParam : AggParam) (nonce : Nonce)
    (pubShare : PublicShare) (inShares : Fin s → InputShare) : Game :=
  ProbComp.eval do
    let vk ← v.sampleVerifyKey
    pure (v.runPrep vk aggParam nonce pubShare inShares).anyAccepted

/-- Intermediate single-report non-adaptive preparation-only robustness predicate (`#18077`),
falling short of full VDAF robustness (`draft-irtf-cfrg-vdaf`, locator not verified) in two ways:
it does not constrain how accepted output shares aggregate/unshard to `aggFn` on valid measurements
(see `HasBatchRefinement` and `IsSingleReportRobust`), and its games draw a fresh `sampleVerifyKey`
per single non-adaptive submission rather than modeling multi-report adaptive batches under a
shared verification key.

Against any client submission `(aggParam, nonce, pubShare, inShares)`:
1. Honest aggregators disagree on acceptance with probability at most `ε`.
2. Any submission violating `validReport aggParam nonce pubShare inShares` is accepted by at least
   one honest aggregator with probability at most `ε`. -/
structure IsSingleReportPrepRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (ε : ℝ≥0) : Prop where
  /-- Probability that honest aggregators disagree on acceptance is at most `ε`. -/
  disagreement_le : ∀ aggParam nonce pubShare inShares,
    Game.succProbability (v.disagreementGame aggParam nonce pubShare inShares) ≤ ε
  /-- Probability that any honest aggregator accepts an invalid submission is at most `ε`. -/
  invalidAccept_le : ∀ aggParam nonce pubShare inShares,
    ¬ validReport aggParam nonce pubShare inShares →
    Game.succProbability (v.invalidAcceptGame aggParam nonce pubShare inShares) ≤ ε

/-- Batch aggregation-integrity / refinement property for a VDAF relative to `validReport` and a
per-submission refinement map `refine`:
1. Every submission satisfying `validReport` refines to a `valid` measurement.
2. Under every verification key `vk` in the support of `v.sampleVerifyKey`, whenever every
   submission in a batch `subs` satisfies `validReport` and all aggregators accept every submission
   in `subs` (collecting output shares `outLists`), aggregating and unsharding `outLists` recovers
   `some (aggFn aggParam ...)` applied to the refined measurements. -/
structure HasBatchRefinement
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement) : Prop where
  /-- Every submission satisfying `validReport` refines to a `valid` measurement. -/
  refine_valid : ∀ aggParam nonce pubShare inShares,
    validReport aggParam nonce pubShare inShares →
    valid aggParam (refine aggParam nonce pubShare inShares)
  /-- Aggregating and unsharding any accepted batch of `validReport`-satisfying submissions
  recovers `some (aggFn aggParam ...)` on the refined measurements. -/
  unshard_eq : ∀ vk ∈ (ProbComp.eval v.sampleVerifyKey).support,
    ∀ aggParam (subs : List (ClientSubmission Nonce PublicShare InputShare s))
      (outLists : Fin s → List OutShare),
      (∀ sub ∈ subs, validReport aggParam sub.nonce sub.publicShare sub.inputShares) →
      v.runSubmissionsOutShares vk aggParam subs = some outLists →
      v.unshard aggParam (fun j => v.aggregate aggParam (outLists j)) subs.length =
        some (aggFn aggParam
          (subs.map fun sub => refine aggParam sub.nonce sub.publicShare sub.inputShares))

/-- Intermediate single-report non-adaptive VDAF robustness with aggregation refinement (`#18077`):
combines `IsSingleReportPrepRobust` with `HasBatchRefinement`, tying accepted output shares through
`aggregate` and `unshard` to `aggFn` on valid refined measurements. This predicate still falls
short of full multi-report VDAF robustness (`draft-irtf-cfrg-vdaf`, locator not verified) because
`disagreementGame` and `invalidAcceptGame` evaluate a single non-adaptive submission under a fresh
`sampleVerifyKey` draw rather than an adaptive multi-report batch under a shared verification
key. -/
structure IsSingleReportRobust
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (validReport : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Prop)
    (refine : AggParam → Nonce → PublicShare → (Fin s → InputShare) → Measurement)
    (ε : ℝ≥0) : Prop where
  /-- Single-report preparation agreement and invalid-submission rejection bound. -/
  prepRobust : v.IsSingleReportPrepRobust validReport ε
  /-- Accepted valid submissions refine to valid measurements and unshard to `aggFn`. -/
  refinement : v.HasBatchRefinement valid aggFn validReport refine

/-- Real batch view observed by a static coalition `I : Finset (Fin s)` of corrupted aggregators
together with all aggregators' final aggregate shares. -/
@[expose] def realBatchView
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin s)) (aggParam : AggParam)
    (reports : List (Report Measurement Nonce)) :
    ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
      PrepShare PrepMessage AggShare s I) := do
  let vk ← v.sampleVerifyKey
  let trace ← v.runBatchPrep I vk aggParam reports
  pure ⟨vk, trace.reportViews, fun j => v.aggregate aggParam (trace.outShares j)⟩

/-- Information-theoretic static semi-honest `t`-privacy: for every static coalition `I` of at most
`t` corrupted aggregators, there exists a simulator that reproduces the exact joint distribution
of the verification key, all per-report coalition views (including full preparation transcripts),
and all aggregators' final aggregate shares from `aggParam`, the report nonces, and the aggregate
output alone. -/
@[expose] def IsTPrivate
    (v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (t : ℕ) (valid : AggParam → Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate) : Prop :=
  ∀ (I : Finset (Fin s)), I.card ≤ t →
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce)),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        ProbComp.eval (v.realBatchView I aggParam reports) =
          ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)))

/-- Any `t`-private VDAF gives zero distinguishing advantage against the simulator for every
coalition `I` of size at most `t` and every Boolean distinguisher `D`. -/
theorem IsTPrivate.exists_sim_advantage_eq_zero
    {v : VDAF s Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {t : ℕ} {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hpriv : v.IsTPrivate t valid aggFn) {I : Finset (Fin s)} (hI : I.card ≤ t) :
    ∃ sim : AggParam → List Nonce → Aggregate →
        ProbComp (BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I),
      ∀ (aggParam : AggParam) (reports : List (Report Measurement Nonce))
        (D : BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare s I → ProbComp Bool),
        (∀ r ∈ reports, valid aggParam r.measurement) →
        Game.advantage
          (ProbComp.eval (v.realBatchView I aggParam reports >>= D))
          (ProbComp.eval (sim aggParam (reports.map Report.nonce)
            (aggFn aggParam (reports.map Report.measurement)) >>= D)) = 0 := by
  obtain ⟨sim, hsim⟩ := hpriv I hI
  refine ⟨sim, fun aggParam reports D hvalid => ?_⟩
  simp only [pmf_norm, hsim aggParam reports hvalid]
  exact Game.advantage_self _

/-! ### Partial-Abort Transcript Retention Negative Witnesses -/

/-- Negative witness for partial-abort preparation transcripts: an `s = 2` VDAF where aggregator `0`
aborts in `prepInit` while aggregator `1` broadcasts its raw secret share `xor m r` retains
aggregator `1`'s share in `runPrep.rounds`, allowing coalition `I = {0}` to recover `m` and
refuting `IsTPrivate 1`. -/
private example :
    let vAbort : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => do
          let r ← ProbComp.uniform Bool
          pure ⟨(), fun j => if j = 0 then r else xor m r⟩
        prepInit := fun _ j _ _ _ sh => if j = 0 then none else some ⟨(), sh⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    (∀ m r : Bool,
      ((vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds.head?.bind
        (fun rd => rd.shares 1)) = some (xor m r)) ∧
    ¬ vAbort.IsTPrivate 1 (fun _ _ => True) (fun _ _ => ()) := by
  intro vAbort
  refine ⟨fun m r => by cases m <;> cases r <;> rfl, ?_⟩
  intro hPriv
  obtain ⟨sim, hSim⟩ := hPriv {0} (by simp only [Finset.card_singleton, le_refl])
  let extract : VDAF.BatchCoalitionView Unit Unit Bool Bool Unit Unit 2 {0} → Bool :=
    fun bv =>
      match bv.reportViews with
      | rv :: _ =>
          xor (rv.inputShares ⟨0, Finset.mem_singleton_self 0⟩)
            ((rv.prepRounds.head?.bind (fun rd => rd.shares 1)).getD false)
      | [] => false
  have hReal (m : Bool) :
      (ProbComp.eval (vAbort.realBatchView {0} () [⟨m, ()⟩])).map extract = PMF.pure m := by
    have hpt (r : Bool) :
        extract ⟨(), [⟨(), ({0} : Finset (Fin 2)).restrict (fun j => if j = 0 then r else xor m r),
          (vAbort.runPrep () () () () (fun j => if j = 0 then r else xor m r)).rounds⟩],
          fun _ => ()⟩ = m := by
      cases m <;> cases r <;> rfl
    simp only [VDAF.realBatchView, VDAF.runBatchPrep, vAbort, pmf_norm, PMF.map, hpt,
      PMF.bind_const]
  have hEq : PMF.pure false = PMF.pure true := by
    rw [← hReal false, ← hReal true,
      hSim () [⟨false, ()⟩] (fun _ _ => trivial),
      hSim () [⟨true, ()⟩] (fun _ _ => trivial)]
    rfl
  have hFalse : (PMF.pure false : PMF Bool) false = (PMF.pure true : PMF Bool) false :=
    congrArg (fun p => p false) hEq
  simp only [PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, one_ne_zero] at hFalse

/-- Boundary witness checking that `runPrepSteps` also retains emitted preparation shares in the
`prepRounds = 0`, `prepRounds = 1` (`.continue`), and `prepRounds = 2` (mixed `.reject`/`.continue`)
branches. -/
private example (sh : Bool) :
    let v0 : VDAF 2 Bool Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Unit :=
      { prepRounds := 0
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨(), s⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .reject
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v1 : VDAF 2 Bool Unit Unit Unit Unit Bool Bool Bool Unit Unit Unit Unit :=
      { prepRounds := 1
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ _ _ _ _ s => some ⟨s, false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => .continue st st
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    let v2 : VDAF 2 Bool Unit Unit Unit Unit Bool (Fin 2 × Bool) Bool Unit Unit Unit Unit :=
      { prepRounds := 2
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨(), fun _ => m⟩
        prepInit := fun _ j _ _ _ s => some ⟨(j, s), false⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun st _ => if st.1 = 0 then .reject else .continue st st.2
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    ((v0.runPrep () () () () (fun _ => sh)).rounds.head?.bind (fun rd => rd.shares 1)) = some sh ∧
    ((v1.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh ∧
    ((v2.runPrep () () () () (fun _ => sh)).rounds.getLast?.bind (fun rd => rd.shares 1)) =
      some sh := by
  cases sh <;> exact ⟨rfl, rfl, rfl⟩

end VDAF

end Cslib.Crypto.Protocols
