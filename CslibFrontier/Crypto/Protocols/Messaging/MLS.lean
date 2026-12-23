/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Protocols.Messaging.Common
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# IETF MLS Epoch Key Schedule and Group Session

Formalization of the IETF Messaging Layer Security (MLS) epoch key schedule and per-member group
session execution after [RFC9420] and [AlwenCorettiDodisTse2020], connecting `TreeKEM` commit
secrets, previous `init_secret`, and `GroupContext` into context-bound `joiner_secret` (via an
explicit keyed extractor `extractKDF` followed by labeled context expansion `ctxKDF`, rather than
XOR), `epoch_secret`, `application_secret`, `confirmation_key`, and next `init_secret`.

Scope: stateful multi-member session agreement (`mlsCommitEpoch_group_agreement`) and algebraic
context binding (`mls_joinerSecret_binding_of_injective`, `mls_groupContext_binding_of_injective`)
are proved on typed per-member records (`GroupContext`, the modeled 5-secret subset `EpochSecrets`,
`MLSSchedule`, `MLSMemberState`), where each member stores only the shared public ratchet tree plus
its own direct-path derived decryption keys (erasing ephemeral TreeKEM path secrets,
`joiner_secret`, and `epoch_secret`). `mlsCommitEpoch` computes `nextCtx.treeHash` and
`nextCtx.confirmedTranscriptHash` from the updated ratchet tree and `UpdatePath`, while
`mlsProcessCommit` validates all four `GroupContext` fields (`groupId`, `epoch + 1`, `treeHash`,
and `confirmedTranscriptHash`) and returns the updated `MLSMemberState` with intermediate secrets
erased. The word-level `wordMLSSchedule` instantiates `MLSSchedule` on `n`-bit secrets with
`extractKDF` and 1-bit-labeled `ctxKDF` (`false :: encCtx ctx` for `joiner_secret`, `true ::
encCtx ctx` for `epoch_secret`), bridging two-epoch execution with commit-dependent `GroupContext`
hashes to `mlsTreeKEMPCSRealGame` (`eval_mlsCommitEpoch_word_eq`). The computational theorems
(`mls_singleEpochFS_step`, `mls_treeKEM_passivePCSHealing_step`,
`mls_groupContext_twoContextSep_step`) are **intermediate steps** toward full [RFC9420] /
[AlwenCorettiDodisTse2020] security: `mls_singleEpochFS_step` is an isolated 3-tag `expandKDF`
key-separation step on a uniform `epoch_secret` (without running `mlsCommitEpoch` or exposing tree
state or commit transcripts); `mls_treeKEM_passivePCSHealing_step` models fixed height `m`, passive
epoch-boundary compromise, one honest healing commit exposing broadcast `oldPathPublicKeys` and
`newPathPublicKeys`, and transcript-dependent polynomial-time `ctxBits` via adaptive 1-query
`IsOraclePPT` reductions. Welcome/exporter/sender-data/external/membership/resumption/authenticator
epoch secrets, PSK injection, external commits, confirmation-tag MAC verification, Welcome
messages, and an active delivery service remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.MLS.GroupContext`,
  `Cslib.Crypto.Protocols.Messaging.MLS.EpochSecrets`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule.deriveEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSMemberState`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsProcessCommit`: typed MLS key schedule and hash-checked
  stateful per-member group session transitions.
* `Cslib.Crypto.Protocols.Messaging.MLS.wordMLSSchedule`: word-level `MLSSchedule` instance
  using `extractKDF` and labeled context-bound `ctxKDF` expansion for `joiner_secret` and
  `epoch_secret`.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSIdealGame`: structured 3-tag `expandKDF`
  epoch-key-separation view, typed adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSTranscript`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsPostTreeKEMToFSDistinguisher`: public two-epoch commit
  transcript, structured passive TreeKEM + MLS PCS view (including broadcast direct-path public
  keys), typed adversary class, games, and certified PPT reductions.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepIdealGame`: structured two-context
  group-context domain separation view, typed adversary class, and games.

## Main results

* `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch_group_agreement`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_joinerSecret_binding_of_injective`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_binding_of_injective`: stateful
  multi-member session agreement (keys, hash-verified context, public tree, and local invariants)
  and algebraic group-context binding on `joinerSecret` and `applicationSecret`.
* `Cslib.Crypto.Protocols.Messaging.MLS.eval_mlsCommitEpoch_word_eq`: distributional bridge
  connecting two-epoch `wordTreeKEMScheme` + `wordMLSSchedule` commits with commit-dependent
  tree/transcript hashes to `mlsTreeKEMPCSRealGame`.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_singleEpochFS_step`: isolated 3-tag `expandKDF`
  epoch-key-separation step on a uniform `epoch_secret` under `PseudorandomFunctionOver`.
* `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsPostTreeKEMToFSDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_treeKEM_passivePCSHealing_step`: certified PPT
  reductions and passive fixed-height-`m` TreeKEM + MLS PCS healing step with transcript-dependent
  `GroupContext`.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_twoContextSep_step`: passive two-context
  group-context domain separation step under `PseudorandomFunctionOver`.

## References

* [R. Barnes, B. Beurdouche, R. Robert, J. Millican, E. Omara, K. Cohn-Gordon, *The Messaging
  Layer Security (MLS) Protocol*][RFC9420], RFC 9420, July 2023.
* [J. Alwen, S. Coretti, Y. Dodis, Y. Tselekounis, *Security Analysis and Improvements for the
  IETF MLS Standard for Group Messaging*][AlwenCorettiDodisTse2020], CRYPTO 2020.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.MLS

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.Messaging
open Cslib.Crypto.Protocols.Messaging.TreeKEM Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### MLS Group Context, Key Schedule, and Session State -/

@[expose] section GroupContextType

/-- MLS `GroupContext` binding group identity, epoch counter, ratchet-tree hash, and confirmed
transcript hash (after [RFC9420]). -/
@[ext]
structure GroupContext (GroupId TreeHash TranscriptHash : Type) where
  /-- Unique identifier of the MLS group. -/
  groupId : GroupId
  /-- Monotonically increasing epoch counter. -/
  epoch : ℕ
  /-- Hash commitment to the current ratchet tree. -/
  treeHash : TreeHash
  /-- Running hash of the confirmed commit transcript. -/
  confirmedTranscriptHash : TranscriptHash
  deriving DecidableEq

end GroupContextType

/-- Modeled 5-secret subset of intermediate and output secrets derived during one MLS epoch (after
[RFC9420]; welcome, exporter, sender-data, external, membership, resumption, and
epoch-authenticator secrets are omitted). -/
structure EpochSecrets (Key : Type) where
  /-- Context-bound joiner secret derived from previous `init_secret`, TreeKEM `commit_secret`,
  and `GroupContext`. -/
  joinerSecret : Key
  /-- Epoch secret binding `joiner_secret` to `GroupContext` (erased after expansion). -/
  epochSecret : Key
  /-- Application secret used to encrypt group messages in this epoch. -/
  applicationSecret : Key
  /-- Confirmation key used to authenticate the commit transcript. -/
  confirmationKey : Key
  /-- Next epoch's `init_secret` carried forward across the epoch boundary. -/
  nextInitSecret : Key

/-- Deterministic MLS epoch key schedule parameterized by key and context types (after
[RFC9420]). -/
structure MLSSchedule (Key Context : Type) where
  /-- Combine previous `init_secret`, TreeKEM `commit_secret`, and `GroupContext` into
  `joiner_secret`. -/
  extractJoiner : Key → Key → Context → Key
  /-- Bind `joiner_secret` and `GroupContext` into `epoch_secret`. -/
  extractEpoch : Key → Context → Key
  /-- Derive `application_secret` from `epoch_secret`. -/
  deriveApplication : Key → Key
  /-- Derive `confirmation_key` from `epoch_secret`. -/
  deriveConfirmation : Key → Key
  /-- Derive next epoch's `init_secret` from `epoch_secret`. -/
  deriveNextInit : Key → Key

namespace MLSSchedule

variable {Key Context : Type}

/-- Evaluate one full epoch of the MLS key schedule from `(prevInitSecret, commitSecret, ctx)`. -/
@[expose] def deriveEpoch (sched : MLSSchedule Key Context) (prevInitSecret commitSecret : Key)
    (ctx : Context) : EpochSecrets Key :=
  let joiner := sched.extractJoiner prevInitSecret commitSecret ctx
  let epochSec := sched.extractEpoch joiner ctx
  ⟨joiner, epochSec, sched.deriveApplication epochSec, sched.deriveConfirmation epochSec,
    sched.deriveNextInit epochSec⟩

/-- `joinerSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_joinerSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).joinerSecret =
      sched.extractJoiner prevInit commitSec ctx := by rfl

/-- `epochSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_epochSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).epochSecret =
      sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx := by rfl

/-- `applicationSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_applicationSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).applicationSecret =
      sched.deriveApplication
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

/-- `confirmationKey` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_confirmationKey (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).confirmationKey =
      sched.deriveConfirmation
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

/-- `nextInitSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_nextInitSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).nextInitSecret =
      sched.deriveNextInit
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

end MLSSchedule

/-- Local MLS session state held by one group member across epoch boundaries (after [RFC9420]):
pairs the member's `TreeKEM.MemberState` (shared public ratchet tree plus own direct-path derived
secret keys only, with ephemeral TreeKEM path secrets erased) with `GroupContext`, carried
`init_secret`, and derived epoch keys while erasing `joiner_secret` and `epoch_secret`. -/
structure MLSMemberState (h : ℕ) (PK SK Secret GroupId TreeHash TranscriptHash : Type) where
  /-- Member's local TreeKEM state (public ratchet tree and own direct-path decryption keys). -/
  memberState : MemberState h PK SK
  /-- Current MLS `GroupContext`. -/
  context : GroupContext GroupId TreeHash TranscriptHash
  /-- Carried `init_secret` for deriving the next epoch. -/
  initSecret : Secret
  /-- Active `application_secret` for the current epoch. -/
  currentAppSecret : Secret
  /-- Active `confirmation_key` for the current epoch. -/
  currentConfirmationKey : Secret

section GroupSession

variable {h : ℕ} {PK SK CT Secret GroupId TreeHash TranscriptHash : Type}

/-- Execute an MLS commit epoch for committing member `st`: run `treeKEMCreateCommit`, construct
`nextCtx` locally by incrementing `epoch` and hashing the updated public ratchet tree and
`commit.updatePath` via `(hashTree, hashTranscript)`, evaluate `sched.deriveEpoch`, and erase
ephemeral TreeKEM path secrets, `joinerSecret`, and `epochSecret` in the updated
`MLSMemberState`. -/
@[expose] def mlsCommitEpoch (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (s0 : Secret) :
    ProbComp (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash ×
      TreeCommit h PK CT Secret × GroupContext GroupId TreeHash TranscriptHash) := do
  let (nextMemberSt, commit) ← treeKEMCreateCommit S st.memberState s0
  let nextCtx : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨st.context.groupId, st.context.epoch + 1, hashTree nextMemberSt.tree,
      hashTranscript st.context.confirmedTranscriptHash commit.updatePath⟩
  let sec := sched.deriveEpoch st.initSecret commit.commitSecret nextCtx
  let nextSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash :=
    ⟨nextMemberSt, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
  return (nextSt, commit, nextCtx)

/-- Process an incoming MLS commit for receiving member `st`: advance `st.memberState` and recover
`commitSecret` via `treeKEMProcessCommit` (rejecting self-commits, blank/removed receiver leaves,
non-resolution targets, and mismatched shared-ancestor `pathPublicKeys`), verify that `nextCtx`
matches `(st.context.groupId, st.context.epoch + 1, hashTree nextMemberSt.tree, hashTranscript
st.context.confirmedTranscriptHash upd)`, evaluate `sched.deriveEpoch`, and return the updated
`MLSMemberState` with `joinerSecret` and `epochSecret` erased. -/
@[expose] def mlsProcessCommit [DecidableEq PK] [DecidableEq GroupId]
    [DecidableEq TreeHash] [DecidableEq TranscriptHash]
    (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (upd : UpdatePath h PK CT)
    (nextCtx : GroupContext GroupId TreeHash TranscriptHash) :
    Option (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash) :=
  (treeKEMProcessCommit S st.memberState upd).bind fun p =>
    let expectedCtx : GroupContext GroupId TreeHash TranscriptHash :=
      ⟨st.context.groupId, st.context.epoch + 1, hashTree p.1.tree,
        hashTranscript st.context.confirmedTranscriptHash upd⟩
    if nextCtx = expectedCtx then
      let sec := sched.deriveEpoch st.initSecret p.2 nextCtx
      some ⟨p.1, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
    else none

/-- **Stateful MLS Group Session Agreement**: if `S` is a correct `TreeKEMScheme` and `senderSt`
and `memberSt` are synchronized at the same public ratchet tree, `GroupContext`, and `initSecret`
with active receiver leaf and `MemberInvariant`, then after `senderSt` commits via
`mlsCommitEpoch`, `memberSt` processes `(commit.updatePath, nextCtx)` via `mlsProcessCommit` into
an updated `MLSMemberState` agreeing identically with `nextSenderSt` on the updated public ratchet
tree, verified `GroupContext`, `initSecret`, `currentAppSecret`, and `currentConfirmationKey`,
while preserving `MemberInvariant` for both parties. -/
theorem mlsCommitEpoch_group_agreement [DecidableEq PK] [DecidableEq GroupId]
    [DecidableEq TreeHash] [DecidableEq TranscriptHash]
    {S : TreeKEMScheme PK SK CT Secret}
    {sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)}
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    {senderSt memberSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    (hS : S.Correct)
    (htree : memberSt.memberState.tree = senderSt.memberState.tree)
    (hctx : memberSt.context = senderSt.context)
    (hinit : memberSt.initSecret = senderSt.initSecret)
    (hne : senderSt.memberState.priv.leaf ≠ memberSt.memberState.priv.leaf)
    (hact : (senderSt.memberState.tree.node
      (leafPos memberSt.memberState.priv.leaf)).isBlank = false)
    (hinv : MemberInvariant S memberSt.memberState.tree memberSt.memberState.priv)
    (s0 : Secret)
    {nextSenderSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    {commit : TreeCommit h PK CT Secret}
    {nextCtx : GroupContext GroupId TreeHash TranscriptHash}
    (hcomm : (nextSenderSt, commit, nextCtx) ∈ (ProbComp.eval
      (mlsCommitEpoch S sched hashTree hashTranscript senderSt s0)).support) :
    (∃ nextMemberSt,
      mlsProcessCommit S sched hashTree hashTranscript memberSt commit.updatePath nextCtx =
        some nextMemberSt ∧
      nextMemberSt.memberState.tree = nextSenderSt.memberState.tree ∧
      nextMemberSt.context = nextSenderSt.context ∧
      nextMemberSt.initSecret = nextSenderSt.initSecret ∧
      nextMemberSt.currentAppSecret = nextSenderSt.currentAppSecret ∧
      nextMemberSt.currentConfirmationKey = nextSenderSt.currentConfirmationKey ∧
      MemberInvariant S nextMemberSt.memberState.tree nextMemberSt.memberState.priv) ∧
    nextSenderSt.context.epoch = senderSt.context.epoch + 1 ∧
    MemberInvariant S nextSenderSt.memberState.tree nextSenderSt.memberState.priv := by
  supp_cases hcomm [mlsCommitEpoch] with ⟨⟨nextSenderMem, _⟩, htk, rfl, rfl, rfl⟩
  dsimp only at *
  obtain ⟨⟨nextMem, hproc, htreeEq, hinvMem⟩, hinvSender⟩ :=
    treeKEM_group_key_agreement hS htree hne hact hinv s0 htk
  set nextCtxVal : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨senderSt.context.groupId, senderSt.context.epoch + 1, hashTree nextSenderMem.tree,
      hashTranscript senderSt.context.confirmedTranscriptHash commit.updatePath⟩
  have hctxCheck : nextCtxVal =
      ⟨memberSt.context.groupId, memberSt.context.epoch + 1, hashTree nextMem.tree,
        hashTranscript memberSt.context.confirmedTranscriptHash commit.updatePath⟩ := by
    simp [nextCtxVal, hctx, htreeEq]
  set secMem := sched.deriveEpoch memberSt.initSecret commit.commitSecret nextCtxVal
  have hsecEq : secMem = sched.deriveEpoch senderSt.initSecret commit.commitSecret nextCtxVal := by
    simp only [secMem, hinit]
  refine ⟨⟨⟨nextMem, nextCtxVal, secMem.nextInitSecret, secMem.applicationSecret,
      secMem.confirmationKey⟩, ?_, htreeEq, rfl, by rw [hsecEq], by rw [hsecEq],
    by rw [hsecEq], hinvMem⟩, rfl, hinvSender⟩
  simp only [mlsProcessCommit, hproc, Option.bind_some, ite_eq_left hctxCheck, secMem]

/-- **Algebraic Joiner-Secret Context Binding**: when `extractJoiner prevInit commitSec` is
injective in the context, distinct `GroupContext`s always yield distinct `joinerSecret`s. -/
theorem mls_joinerSecret_binding_of_injective {Key Context : Type}
    (sched : MLSSchedule Key Context) (prevInit commitSec : Key)
    (hjoinInj : Function.Injective (sched.extractJoiner prevInit commitSec))
    {ctx₁ ctx₂ : Context} (hne : ctx₁ ≠ ctx₂) :
    (sched.deriveEpoch prevInit commitSec ctx₁).joinerSecret ≠
      (sched.deriveEpoch prevInit commitSec ctx₂).joinerSecret :=
  fun heq => hne (hjoinInj heq)

/-- **Algebraic Group-Context Binding**: when `extractEpoch` determines the `GroupContext` across
any joiner secrets and `deriveApplication` is injective, distinct `GroupContext`s always yield
distinct `applicationSecret`s. -/
theorem mls_groupContext_binding_of_injective {Key Context : Type}
    (sched : MLSSchedule Key Context)
    (hctxInj : ∀ j₁ j₂ {c₁ c₂}, sched.extractEpoch j₁ c₁ = sched.extractEpoch j₂ c₂ → c₁ = c₂)
    (happInj : Function.Injective sched.deriveApplication)
    (prevInit commitSec : Key) {ctx₁ ctx₂ : Context} (hne : ctx₁ ≠ ctx₂) :
    (sched.deriveEpoch prevInit commitSec ctx₁).applicationSecret ≠
      (sched.deriveEpoch prevInit commitSec ctx₂).applicationSecret :=
  fun heq => hne (hctxInj _ _ (happInj heq))

end GroupSession

/-! ### Word-Level MLS Schedule, Structured Views, and Computational Security -/

/-- Word-level `MLSSchedule` at security parameter `n` on `n`-bit secrets and encoded
`GroupContext`s: extracts `prk = extractKDF prevInit commitSecret`, expands context-bound
`joiner_secret = ctxKDF prk (false :: encCtx ctx)` and `epoch_secret = ctxKDF joiner_secret
(true :: encCtx ctx)` with 1-bit domain separation (after [RFC9420]), and expands epoch keys via
`expandKDF`. -/
@[expose] def wordMLSSchedule {GroupId TreeHash TranscriptHash : Type}
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (n : ℕ) (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n) :
    MLSSchedule { s : List Bool // s.length = n }
      (GroupContext GroupId TreeHash TranscriptHash) where
  extractJoiner prevInit commitSec ctx :=
    let prk := extractKDF prevInit.val commitSec.val
    have hprk : prk.length = n := by
      simpa [prevInit.property] using
        hextractLen prevInit.val commitSec.val (by rw [commitSec.property, prevInit.property])
    ⟨ctxKDF prk (false :: encCtx ctx), by
      simpa [hprk] using hctxLen prk (false :: encCtx ctx) (by simp [hprk, hctxEnc ctx])⟩
  extractEpoch joiner ctx :=
    ⟨ctxKDF joiner.val (true :: encCtx ctx), by
      simpa [joiner.property] using
        hctxLen joiner.val (true :: encCtx ctx) (by simp [joiner.property, hctxEnc ctx])⟩
  deriveApplication epochSec :=
    ⟨expandKDF epochSec.val [false, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, false] rfl⟩
  deriveConfirmation epochSec :=
    ⟨expandKDF epochSec.val [false, true], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, true] rfl⟩
  deriveNextInit epochSec :=
    ⟨expandKDF epochSec.val [true, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [true, false] rfl⟩

/-- Adversary view in the isolated 3-tag `expandKDF` epoch-key-separation game. -/
structure MLSEpochFSView where
  /-- Compromised epoch `confirmation_key`. -/
  confirmationKey : List Bool
  /-- Compromised epoch `next_init_secret`. -/
  nextInitSecret : List Bool
  /-- Real or uniform challenge `application_secret`. -/
  challengeAppSecret : List Bool

/-- Encoding of `MLSEpochFSView` as the framed triple of its fields. -/
enc_structure encMLSEpochFSView : MLSEpochFSView where
  confirmationKey : encBits, nextInitSecret : encBits, challengeAppSecret : encBits

/-- Typed adversary for the 3-tag `expandKDF` epoch-key-separation games. -/
abbrev MLSEpochFSAdversary : Type := ℕ → MLSEpochFSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSEpochFSAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSEpochFSAdversary.IsPPT (A : MLSEpochFSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSEpochFSView) encBool (fun p => A p.1 p.2)

/-- Public two-epoch TreeKEM broadcast transcript available when deriving the healing epoch's
`GroupContext` (`tree_hash` and `confirmed_transcript_hash`). -/
structure MLSPCSTranscript where
  /-- Epoch-`t` broadcast direct-path public keys (`m + 1` keys, leaf to root). -/
  oldPathPublicKeys : List (List Bool)
  /-- Epoch-`t` broadcast copath ciphertexts. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing broadcast direct-path public keys (`m + 1` keys, leaf to root). -/
  newPathPublicKeys : List (List Bool)
  /-- Epoch-`(t + 1)` healing broadcast copath ciphertexts. -/
  newCopathEntries : List CopathEntry

/-- Encoding of `MLSPCSTranscript` as the framed tuple of its fields. -/
enc_structure encMLSPCSTranscript : MLSPCSTranscript where
  oldPathPublicKeys : (encList encBits),
  oldCopathEntries : (encList encCopathEntry),
  newPathPublicKeys : (encList encBits),
  newCopathEntries : (encList encCopathEntry)

/-- Adversary view in the passive word-level TreeKEM + MLS PCS healing game. -/
structure MLSPCSView where
  /-- Compromised epoch-`t` `init_secret`. -/
  prevInitSecret : List Bool
  /-- Compromised epoch-`t` TreeKEM leaf secret of the updating member. -/
  leakedOldLeaf : List Bool
  /-- Epoch-`t` broadcast TreeKEM direct-path public keys (`m + 1` keys, leaf to root). -/
  oldPathPublicKeys : List (List Bool)
  /-- Epoch-`t` TreeKEM copath ciphertexts under the persistent copath public keys. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing broadcast TreeKEM direct-path public keys (`m + 1` keys). -/
  newPathPublicKeys : List (List Bool)
  /-- Epoch-`(t + 1)` healing TreeKEM copath ciphertexts. -/
  newCopathEntries : List CopathEntry
  /-- Compromised epoch-`(t + 1)` `confirmation_key`. -/
  confirmationKey : List Bool
  /-- Compromised epoch-`(t + 1)` `next_init_secret`. -/
  nextInitSecret : List Bool
  /-- Real or uniform challenge epoch-`(t + 1)` `application_secret`. -/
  challengeAppSecret : List Bool

/-- Encoding of `MLSPCSView` as the framed tuple of its fields. -/
enc_structure encMLSPCSView : MLSPCSView where
  prevInitSecret : encBits,
  leakedOldLeaf : encBits,
  oldPathPublicKeys : (encList encBits),
  oldCopathEntries : (encList encCopathEntry),
  newPathPublicKeys : (encList encBits),
  newCopathEntries : (encList encCopathEntry),
  confirmationKey : encBits,
  nextInitSecret : encBits,
  challengeAppSecret : encBits

/-- Typed adversary for the passive word-level TreeKEM + MLS PCS healing games. -/
abbrev MLSPCSAdversary : Type := ℕ → MLSPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSPCSAdversary.IsPPT (A : MLSPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSPCSView) encBool (fun p => A p.1 p.2)

/-- Adversary view in the word-level MLS group-context domain-separation game. -/
structure MLSContextSepView where
  /-- Epoch secret derived under the first group context (or independent uniform). -/
  epochSecret₁ : List Bool
  /-- Epoch secret derived under the second group context (or independent uniform). -/
  epochSecret₂ : List Bool

/-- Encoding of `MLSContextSepView` as the framed pair of its fields. -/
enc_structure encMLSContextSepView : MLSContextSepView where
  epochSecret₁ : encBits, epochSecret₂ : encBits

/-- Typed adversary for the word-level MLS group-context domain-separation games. -/
abbrev MLSContextSepAdversary : Type := ℕ → MLSContextSepView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSContextSepAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSContextSepAdversary.IsPPT (A : MLSContextSepAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSContextSepView) encBool (fun p => A p.1 p.2)

/-! ### Single-Epoch Expand-KDF Key-Separation Step -/

/-- Isolated `expandKDF` 3-tag epoch-key-separation real game: samples an ideally uniform `n`-bit
`epoch_secret` (without invoking `mlsCommitEpoch` or exposing ratchet-tree state or commit
transcripts), leaks `(confirmationKey, nextInitSecret)`, and challenges the real
`application_secret`. -/
@[expose] noncomputable def mlsEpochFSRealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let epochSec ← BitString.sampleList n
  A n ⟨expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- Isolated `expandKDF` 3-tag epoch-key-separation ideal game: samples a uniform `n`-bit
`epoch_secret` (without running `mlsCommitEpoch` or exposing tree state or transcripts) and
replaces `application_secret` with an independent uniform `n`-bit string. -/
@[expose] noncomputable def mlsEpochFSIdealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let epochSec ← BitString.sampleList n
  let appIdeal ← BitString.sampleList n
  A n ⟨expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsEpochFSGame (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then mlsEpochFSIdealGame expandKDF A n else mlsEpochFSRealGame expandKDF A n

private noncomputable def mlsEpochFSPostproc (useIdeal : Bool) (A : MLSEpochFSAdversary) :
    Distinguisher := fun n triple => do
  let appSec := triple.take n
  let rest := triple.drop n
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨rest.take n, rest.drop n, appIdeal⟩
  else
    A n ⟨rest.take n, rest.drop n, appSec⟩

private theorem isPPT_mlsEpochFSPostproc (useIdeal : Bool) {A : MLSEpochFSAdversary}
    (hA : A.IsPPT) : IsPPT encBool (mlsEpochFSPostproc useIdeal A) := by
  dsimp only [MLSEpochFSAdversary.IsPPT] at hA
  realize_ppt [mlsEpochFSPostproc]

private theorem eval_mlsEpochFSGame_eq_prg {expandKDF : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    (useIdeal : Bool) (A : MLSEpochFSAdversary) (n : ℕ) :
    ProbComp.eval (mlsEpochFSGame expandKDF useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF expandKDF (fun _ => 3) (fun _ => 2)
        (fun _ => threeTwoBitTags)) n) (mlsEpochFSPostproc useIdeal A n) := by
  cases useIdeal <;>
    (simp only [mlsEpochFSGame, mlsEpochFSRealGame, mlsEpochFSIdealGame, mlsEpochFSPostproc,
      distinguishingGame_eq_bind, generatorEnsemble, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList]
     refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
     obtain ⟨h0, h1, h2⟩ := prgFromPRF_threeTwoBitTags_split hlen
       (BitString.length_of_mem_support_uniformList hseed)
     simp only [h0, h1, h2])

private theorem eval_mlsEpochFSPostproc_uniform_eq (A : MLSEpochFSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc false A n) =
      distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc true A n) := by
  simp only [distinguishingGame_eq_bind, mlsEpochFSPostproc, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
  rw [show 3 * n = n + (n + n) by omega,
    BitString.uniformList_bind_split3 n n n (fun app conf next =>
      ProbComp.eval (A n ⟨conf, next, app⟩)),
    BitString.uniformList_bind_split3 n n n (fun _ conf next =>
      (BitString.uniformList n).bind fun appIdeal => ProbComp.eval (A n ⟨conf, next, appIdeal⟩)),
    PMF.bind_const]
  pmf_swap

/-- **Intermediate Step: Single-Epoch Expand-KDF Key Separation**: falls short of full multi-epoch
MLS Forward Secrecy ([RFC9420], [AlwenCorettiDodisTse2020]) because it evaluates `expandKDF` on an
ideally uniform `n`-bit `epoch_secret` without running `mlsCommitEpoch` or exposing ratchet-tree
state or commit transcripts. Under `PseudorandomFunctionOver (fun _ => 2) id expandKDF`, erasing
`epoch_secret` after expanding `(application_secret, confirmation_key, next_init_secret)` ensures
that leaking `(confirmation_key, next_init_secret)` yields negligible advantage on
`application_secret` against all uniform strict PPT `MLSEpochFSAdversary`s. -/
theorem mls_singleEpochFS_step {expandKDF : List Bool → List Bool → List Bool}
    (hexpand : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame expandKDF A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame expandKDF A n))
      MLSEpochFSAdversary.IsPPT := by
  have hprg := indistinguishable_prgFromPRF hexpand (fun _ => threeTwoBitTags)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF b A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc b A n)) MLSEpochFSAdversary.IsPPT := fun A hA =>
    (hprg _ (isPPT_mlsEpochFSPostproc b hA)).congr fun n => by
      simp only [id_eq]
      rw [eval_mlsEpochFSGame_eq_prg hexpand.length_eq b A n]
  have hmid : Game.Indistinguishable
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc false A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc true A n)) MLSEpochFSAdversary.IsPPT := fun A _ =>
    negligible_zero.congr fun n => by
      dsimp only
      rw [eval_mlsEpochFSPostproc_uniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### Passive Fixed-Height-`m` TreeKEM + MLS Epoch PCS Healing Step -/

/-- Passive fixed-height-`m` TreeKEM + MLS PCS real game: compromises epoch `t`'s `prevInitSecret`,
`leakedOldLeaf`, and epoch-`t` broadcast `UpdatePath`, executes an uncorrupted healing commit
exposing `newPathPublicKeys` and `newCopathEntries`, derives the transcript-dependent context
`ctx = ctxBits n ⟨oldPathPKs, oldEntries, newPathPKs, newEntries⟩`, extracts `prk = extractKDF
prevInit commitSec`, derives context-bound `joinerSec = ctxKDF prk (false :: ctx)` and `epochSec =
ctxKDF joinerSec (true :: ctx)`, leaks `(confirmationKey, nextInitSecret)`, and challenges epoch
`(t + 1)`'s real `applicationSecret`. -/
@[expose] noncomputable def mlsTreeKEMPCSRealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  let oldPKs := wordPathPublicKeys deriveKP treeKDF n m oldLeaf
  let newPKs := wordPathPublicKeys deriveKP treeKDF n m freshLeaf
  let ctx := ctxBits n ⟨oldPKs, oldEntries, newPKs, newEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  A n ⟨prevInit, oldLeaf, oldPKs, oldEntries, newPKs, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- Passive fixed-height-`m` TreeKEM + MLS PCS ideal game: replaces epoch `(t + 1)`'s
`applicationSecret` with an independent uniform `n`-bit string. -/
@[expose] noncomputable def mlsTreeKEMPCSIdealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  let oldPKs := wordPathPublicKeys deriveKP treeKDF n m oldLeaf
  let newPKs := wordPathPublicKeys deriveKP treeKDF n m freshLeaf
  let ctx := ctxBits n ⟨oldPKs, oldEntries, newPKs, newEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  let appIdeal ← BitString.sampleList n
  A n ⟨prevInit, oldLeaf, oldPKs, oldEntries, newPKs, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsTreeKEMPCSGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then
    mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF ctxBits A n
  else
    mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF ctxBits A n

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `TreeKEMPCSAdversary`. -/
noncomputable def mlsToTreeKEMDistinguisher
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) :
    TreeKEMPCSAdversary := fun n treeView => do
  let prevInit ← BitString.sampleList n
  let ctx := ctxBits n ⟨treeView.oldPathPublicKeys, treeView.oldCopathEntries,
    treeView.newPathPublicKeys, treeView.newCopathEntries⟩
  let joiner := ctxKDF (extractKDF prevInit treeView.challengeCommitSecret) (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨prevInit, treeView.leakedOldLeaf, treeView.oldPathPublicKeys, treeView.oldCopathEntries,
      treeView.newPathPublicKeys, treeView.newCopathEntries, confKey, nextInit, appIdeal⟩
  else
    A n ⟨prevInit, treeView.leakedOldLeaf, treeView.oldPathPublicKeys, treeView.oldCopathEntries,
      treeView.newPathPublicKeys, treeView.newCopathEntries, confKey, nextInit,
      expandKDF epochSec [false, false]⟩

/-- `mlsToTreeKEMDistinguisher` is uniform strict PPT whenever `extractKDF`, `ctxKDF`, `expandKDF`,
`ctxBits`, and `A` are. -/
theorem isPPT_mlsToTreeKEMDistinguisher
    {extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (useIdeal : Bool) {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [TreeKEMPCSAdversary.IsPPT, mlsToTreeKEMDistinguisher]

private structure MLSRunAux where
  prevInit : List Bool
  oldLeaf : List Bool
  transcript : MLSPCSTranscript

private enc_structure encMLSRunAux : MLSRunAux where
  prevInit : encBits, oldLeaf : encBits, transcript : encMLSPCSTranscript

private noncomputable def sampleMLSRunAux (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) : ProbComp MLSRunAux := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  return ⟨prevInit, oldLeaf, ⟨wordPathPublicKeys deriveKP treeKDF n m oldLeaf, oldEntries,
    wordPathPublicKeys deriveKP treeKDF n m freshLeaf, newEntries⟩⟩

private theorem isPPTOn_sampleMLSRunAux (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF : List Bool → List Bool → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encUnary encMLSRunAux (sampleMLSRunAux m deriveKP encaps treeKDF) := by
  have hkg := isPPTOn_wordNodeKeyGen hderiveKP htreeKDF
  have _ := isPPTOn_sampleCopathHealingPair hkg hencaps htreeKDF 0 m
  have _ := computableInPolyTime_wordPathPublicKeys hderiveKP htreeKDF m
  realize_ppt [sampleMLSRunAux]

private noncomputable def mlsRunFinalPost
    (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary)
    (n : ℕ) (aux : MLSRunAux) (epochSec : List Bool) : ProbComp Bool := do
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨aux.prevInit, aux.oldLeaf, aux.transcript.oldPathPublicKeys,
      aux.transcript.oldCopathEntries, aux.transcript.newPathPublicKeys,
      aux.transcript.newCopathEntries, confKey, nextInit, appIdeal⟩
  else
    A n ⟨aux.prevInit, aux.oldLeaf, aux.transcript.oldPathPublicKeys,
      aux.transcript.oldCopathEntries, aux.transcript.newPathPublicKeys,
      aux.transcript.newCopathEntries, confKey, nextInit, expandKDF epochSec [false, false]⟩

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `MLSEpochFSAdversary`. -/
noncomputable def mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (A : MLSPCSAdversary) : MLSEpochFSAdversary := fun n fsView => do
  let aux ← sampleMLSRunAux m deriveKP encaps treeKDF n
  A n ⟨aux.prevInit, aux.oldLeaf, aux.transcript.oldPathPublicKeys,
    aux.transcript.oldCopathEntries, aux.transcript.newPathPublicKeys,
    aux.transcript.newCopathEntries, fsView.confirmationKey, fsView.nextInitSecret,
    fsView.challengeAppSecret⟩

/-- `mlsPostTreeKEMToFSDistinguisher` is uniform strict PPT. -/
theorem isPPT_mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF : List Bool → List Bool → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsPostTreeKEMToFSDistinguisher m deriveKP encaps treeKDF A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  have _ := isPPTOn_sampleMLSRunAux m hencaps hderiveKP htreeKDF
  realize_ppt [MLSEpochFSAdversary.IsPPT, mlsPostTreeKEMToFSDistinguisher]

private theorem eval_treeKEMReal_mlsToTreeKEM (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (mlsTreeKEMPCSGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
        ctxBits useIdeal A n) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSRealGame, mlsToTreeKEMDistinguisher, mlsTreeKEMPCSGame,
      mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
     pmf_swap)

/-- **Typed-to-word TreeKEM + MLS PCS bridge**: running a compromised epoch-`t` TreeKEM commit
followed by an honest epoch-`(t + 1)` `mlsCommitEpoch` on `(wordTreeKEMScheme, wordMLSSchedule)`
over any height-`m` `populatedCopathTree` (where `mlsCommitEpoch` computes `nextCtx.treeHash` and
`nextCtx.confirmedTranscriptHash` from the updated ratchet tree and `cNew.updatePath`, encoding to
`ctxBits n ⟨oldPathPKs, oldEntries, newPathPKs, newEntries⟩`) has the exact same distribution as
`mlsTreeKEMPCSRealGame`. -/
theorem eval_mlsCommitEpoch_word_eq
    {GroupId TreeHash TranscriptHash : Type} {m : ℕ}
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hashTree : PublicRatchetTree m (List Bool) → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath m (List Bool) (List Bool × List Bool) →
      TranscriptHash)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (gid : GroupId) (epoch : ℕ) (th0 : TreeHash) (tr0 : TranscriptHash)
    (sender : LeafIndex m) (n : ℕ)
    (leafSecrets : LeafIndex m → { s : List Bool // s.length = n })
    (A : MLSPCSAdversary)
    (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (hnextCtx : ∀ (t0 : PublicRatchetTree m (List Bool))
      (updOld updNew : UpdatePath m (List Bool) (List Bool × List Bool)),
      let t1 := applyUpdatePathPublic t0 updOld
      let t2 := applyUpdatePathPublic t1 updNew
      encCtx ⟨gid, epoch + 1, hashTree t2, hashTranscript tr0 updNew⟩ =
        ctxBits n ⟨extractPathPublicKeys updOld, extractUpdatePathEntries t0 updOld,
          extractPathPublicKeys updNew, extractUpdatePathEntries t1 updNew⟩) :
    ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
        ctxBits A n) =
      ProbComp.eval (do
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathSeeds ← sampleCopathSeeds n m
        let prevInit ← BitString.sampleList n
        let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n
        let sched := wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
          hexpandLen n hctxEnc
        let mem0 : MemberState m (List Bool) (List Bool) :=
          ⟨populatedCopathTree S sender copathSeeds leafSecrets, ⟨sender, fun _ _ => none⟩⟩
        let (mem1, cOld) ← treeKEMCreateCommit S mem0
          ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩
        let st1 : MLSMemberState m (List Bool) (List Bool) { s : List Bool // s.length = n }
            GroupId TreeHash TranscriptHash :=
          ⟨mem1, ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n prevInit), List.length_ofFn⟩,
            ⟨List.replicate n false, List.length_replicate⟩,
            ⟨List.replicate n false, List.length_replicate⟩⟩
        let (nextSt, cNew, _) ← mlsCommitEpoch S sched hashTree hashTranscript st1
          ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩
        A n ⟨prevInit, oldLeaf, extractPathPublicKeys cOld.updatePath,
          extractUpdatePathEntries mem0.tree cOld.updatePath,
          extractPathPublicKeys cNew.updatePath,
          extractUpdatePathEntries mem1.tree cNew.updatePath,
          nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
          nextSt.currentAppSecret.val⟩) := by
  have h0 := (eval_treeKEMReal_mlsToTreeKEM m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
    ctxBits false A n).symm
  simp only [mlsTreeKEMPCSGame, Bool.false_eq_true, ↓reduceIte] at h0
  rw [h0, eval_twoEpoch_wordTreeKEM_eq encaps decaps deriveKP treeKDF htreeLen m sender n
    leafSecrets _]
  simp only [mlsToTreeKEMDistinguisher, mlsCommitEpoch, treeKEMCreateCommit, wordMLSSchedule,
    MLSSchedule.deriveEpoch_confirmationKey, MLSSchedule.deriveEpoch_nextInitSecret,
    MLSSchedule.deriveEpoch_applicationSecret, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  symm
  refine congrArg _ (funext fun o => congrArg _ (funext fun f =>
    congrArg _ (funext fun cs => ?_)))
  pmf_hoist (BitString.uniformList n)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hp)]
  refine congrArg _ (funext fun ctsOld => congrArg _ (funext fun ctsNew => ?_))
  rw [hnextCtx]

private theorem eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSIdealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (do
        let aux ← sampleMLSRunAux m deriveKP encaps treeKDF n
        let k ← BitString.sampleList n
        let ctx := ctxBits n aux.transcript
        mlsRunFinalPost expandKDF useIdeal A n aux
          (ctxKDF (ctxKDF (Function.swap extractKDF k aux.prevInit) (false :: ctx))
            (true :: ctx))) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSIdealGame, mlsToTreeKEMDistinguisher, sampleMLSRunAux, mlsRunFinalPost,
      Function.swap, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     symm
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun _ => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun _ => ?_)
     pmf_swap)

private theorem eval_mlsEpochFSGame_postDist (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (do
        let aux ← sampleMLSRunAux m deriveKP encaps treeKDF n
        let y ← BitString.sampleList n
        mlsRunFinalPost expandKDF useIdeal A n aux y) =
      ProbComp.eval (mlsEpochFSGame expandKDF useIdeal
        (mlsPostTreeKEMToFSDistinguisher m deriveKP encaps treeKDF A) n) := by
  cases useIdeal <;>
    (simp only [mlsEpochFSGame, mlsEpochFSRealGame, mlsEpochFSIdealGame,
      mlsPostTreeKEMToFSDistinguisher, mlsRunFinalPost, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList]
     pmf_swap)

/-- **Intermediate Step: Passive Fixed-Height-`m` TreeKEM + MLS PCS Healing**: falls short of full
adaptive active-adversary MLS security ([RFC9420], [AlwenCorettiDodisTse2020]) because it fixes
the tree height `m`, models passive epoch-boundary compromise of epoch `t`'s `prevInitSecret`,
updating leaf secret `leakedOldLeaf`, and epoch-`t` broadcast `UpdatePath` under persistent
singleton-resolution copath KEM keys followed by one honest healing commit exposing
`newPathPublicKeys` and `newCopathEntries`, and omits PSK injection, external commits, confirmation
MAC verification, Welcome messages, and an active delivery service. Under `KEMINDCPA` (with
`keyGen` tied to `deriveKP` on a uniform `n`-bit seed), `treeKDF` PRF, right-keyed
`Function.swap extractKDF` PRF, transcript-dependent polynomial-time `ctxBits`, 1-bit-labeled
`ctxKDF` PRF, and `expandKDF` PRF, epoch `(t + 1)`'s `application_secret` is indistinguishable from
uniform against all uniform strict PPT `MLSPCSAdversary`s even when `(confirmation_key,
next_init_secret)` are also compromised. -/
theorem mls_treeKEM_passivePCSHealing_step (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hkeyGenEq : ∀ n, ProbComp.eval (keyGen n) = (BitString.uniformList n).map (deriveKP n))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hextractKDF : PseudorandomFunction (Function.swap extractKDF))
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver (fun n => ctxLen n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  have hExtPoly := polyTime_of_swapPRF hextractKDF.polyTime
  have _ := hctxKDF.polyTime
  have _ := hexpandKDF.polyTime
  have hAuxPPT := isPPTOn_sampleMLSRunAux m hencaps hderiveKP htreeKDF.polyTime
  have htk := treeKEM_passivePCSHealing_step m hencaps hderiveKP hkeyGenEq hkem htreeKDF
  let sampleQExt (n : ℕ) : ProbComp (MLSRunAux × List Bool) := do
    let aux ← sampleMLSRunAux m deriveKP encaps treeKDF n
    return (aux, aux.prevInit)
  have hQExtLen : ∀ n, ∀ p ∈ (ProbComp.eval (sampleQExt n)).support, p.2.length = n :=
    fun n p hp => by
      supp_cases hp [sampleQExt] with ⟨aux, haux, rfl⟩
      supp_cases haux [sampleMLSRunAux] with ⟨prevInit, hprev, _, _, _, _, _, _, rfl⟩
      exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hprev)
  let G0 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (mlsTreeKEMPCSGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
      ctxBits b A n)
  let G1 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (treeKEMPCSIdealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits b A) n)
  let G2 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (do
      let aux ← sampleMLSRunAux m deriveKP encaps treeKDF n
      let k ← BitString.sampleList n
      let ctx := ctxBits n aux.transcript
      mlsRunFinalPost expandKDF b A n aux (ctxKDF (ctxKDF k (false :: ctx)) (true :: ctx)))
  let G3 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (mlsEpochFSGame expandKDF b
      (mlsPostTreeKEMToFSDistinguisher m deriveKP encaps treeKDF A) n)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G3 b) MLSPCSAdversary.IsPPT := by
    have h1 : Game.Indistinguishable (G0 b) (G1 b) MLSPCSAdversary.IsPPT := fun A hA =>
      (htk _ (isPPT_mlsToTreeKEMDistinguisher hExtPoly hctxKDF.polyTime hexpandKDF.polyTime
        hctxBitsPoly b hA)).congr fun n => by
          simp only [G0, G1, eval_treeKEMReal_mlsToTreeKEM]
    have h2 : Game.Indistinguishable (G1 b) (G2 b) MLSPCSAdversary.IsPPT := fun A hA => by
      dsimp only [MLSPCSAdversary.IsPPT] at hA
      refine (negligible_singleQueryExtractPRF encMLSRunAux hextractKDF
        (sampleQ := sampleQExt)
        (post := fun n aux prk =>
          let ctx := ctxBits n aux.transcript
          mlsRunFinalPost expandKDF b A n aux (ctxKDF (ctxKDF prk (false :: ctx)) (true :: ctx)))
        (by realize_ppt [sampleQExt]) (by cases b <;> realize_ppt [mlsRunFinalPost])
        hQExtLen).congr fun n => by
          dsimp only [G1, G2]
          rw [eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal]
          simp [sampleQExt, pmf_norm]
    have h3 : Game.Indistinguishable (G2 b) (G3 b) MLSPCSAdversary.IsPPT := fun A hA => by
      dsimp only [MLSPCSAdversary.IsPPT] at hA
      exact (negligible_twoStageLabeledCtxPRF encMLSRunAux hctxKDF hAuxPPT
        (q := fun n aux => ctxBits n aux.transcript) (post := mlsRunFinalPost expandKDF b A)
        (by realize_ppt) (fun n aux => hctxBitsLen n aux.transcript)
        (by cases b <;> realize_ppt [mlsRunFinalPost])).congr fun n => by
          dsimp only [G2, G3]
          rw [← eval_mlsEpochFSGame_postDist]
    exact (h1.trans h2).trans h3
  have hmid : Game.Indistinguishable (G3 false) (G3 true) MLSPCSAdversary.IsPPT := fun A hA =>
    mls_singleEpochFS_step hexpandKDF _
      (isPPT_mlsPostTreeKEMToFSDistinguisher m hencaps hderiveKP htreeKDF.polyTime hA)
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### Computational Group-Context Domain Separation -/

/-- MLS group-context domain-separation real game: derives `(ctxKDF joiner (ctx₁ n),
ctxKDF joiner (ctx₂ n))` from a single uniform `joiner_secret`. -/
noncomputable def mlsContextSepRealGame (ctxKDF : List Bool → List Bool → List Bool)
    (ctx₁ ctx₂ : ℕ → List Bool) (A : MLSContextSepAdversary) (n : ℕ) : ProbComp Bool := do
  let joiner ← BitString.sampleList n
  A n ⟨ctxKDF joiner (ctx₁ n), ctxKDF joiner (ctx₂ n)⟩

/-- MLS group-context domain-separation ideal game: supplies two independent uniform `n`-bit
epoch secrets. -/
noncomputable def mlsContextSepIdealGame (A : MLSContextSepAdversary) (n : ℕ) : ProbComp Bool := do
  let e1 ← BitString.sampleList n
  let e2 ← BitString.sampleList n
  A n ⟨e1, e2⟩

private noncomputable def mlsContextSepPostproc (A : MLSContextSepAdversary) : Distinguisher :=
  fun n pair => A n ⟨pair.take n, pair.drop n⟩

private theorem isPPT_mlsContextSepPostproc {A : MLSContextSepAdversary} (hA : A.IsPPT) :
    IsPPT encBool (mlsContextSepPostproc A) := by
  dsimp only [MLSContextSepAdversary.IsPPT] at hA
  realize_ppt [mlsContextSepPostproc]

/-- **Intermediate Step: Passive Two-Context Group-Context Domain Separation**: falls short of
adaptive multi-context MLS security ([RFC9420]) because it compares two fixed polynomial-time
`GroupContext` families `ctx₁ n ≠ ctx₂ n` under a single uniform `joiner_secret` against a passive
uniform strict PPT `MLSContextSepAdversary`. Under `PseudorandomFunctionOver ctxLen id ctxKDF`,
deriving epoch secrets from the same `joiner_secret` under `ctx₁` and `ctx₂` produces
computationally independent pseudorandom keys. -/
theorem mls_groupContext_twoContextSep_step
    {ctxKDF : List Bool → List Bool → List Bool} {ctxLen : ℕ → ℕ}
    {ctx₁ ctx₂ : ℕ → List Bool}
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hctx₁Poly : ComputableInPolyTime ctx₁ encUnary encBits)
    (hctx₂Poly : ComputableInPolyTime ctx₂ encUnary encBits)
    (h1 : ∀ n, (ctx₁ n).length = ctxLen n) (h2 : ∀ n, (ctx₂ n).length = ctxLen n)
    (hne : ∀ n, ctx₁ n ≠ ctx₂ n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT := by
  let tags (n : ℕ) : Fin 2 ↪ BitString (ctxLen n) :=
    pairCtxTags (ctx₁ n) (ctx₂ n) (h1 n) (h2 n) (hne n)
  have hxPoly : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) encUnary (encList encBits) := by
    have heq : (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) =
        fun n => [ctx₁ n, ctx₂ n] := by
      funext n
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
        pairCtxTags_zero, pairCtxTags_one, BitString.ofFn_ofList (h1 n),
        BitString.ofFn_ofList (h2 n)]
    rw [heq]
    realize_ppt
  have hprg := indistinguishable_prgFromPRF hctxKDF tags hxPoly ComputableInPolyTime.id'
  intro A hA
  refine (hprg _ (isPPT_mlsContextSepPostproc hA)).congr fun n => ?_
  simp only [id_eq]
  have hreal : ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF ctxKDF (fun _ => 2) ctxLen tags) n)
        (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepRealGame, mlsContextSepPostproc, distinguishingGame_eq_bind,
      generatorEnsemble, pmf_norm, BitString.eval_sampleList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    have hseedLen := BitString.length_of_mem_support_uniformList hseed
    obtain ⟨h0, h1'⟩ := prgFromPRF_pairCtxTags_split hctxKDF.length_eq h1 h2 hne hseedLen
    rw [h0, h1']
  have hideal : ProbComp.eval (mlsContextSepIdealGame A n) =
      distinguishingGame (BitString.uniformList (2 * n)) (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepIdealGame, mlsContextSepPostproc, distinguishingGame_eq_bind,
      pmf_norm, BitString.eval_sampleList]
    rw [show 2 * n = n + n by omega, BitString.uniformList_bind_split n n
      (fun a b => ProbComp.eval (A n ⟨a, b⟩))]
  rw [hreal, hideal]

/-! ### Checked Non-Vacuity and Negative Attack Witnesses -/

private def idealMLSExpandKDF (seed tag : List Bool) : List Bool :=
  if tag = [false, false] then seed else []

-- Non-vacuity witness for `mlsEpochFSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : MLSEpochFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n))
      (ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n)) = 0 := by
  suffices ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n) =
      ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n) by
    rw [this, Game.advantage_self]
  simp only [mlsEpochFSRealGame, mlsEpochFSIdealGame, idealMLSExpandKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]

-- Non-vacuity witness for `mlsTreeKEMPCSRealGame` with arbitrary transcript-dependent `ctxBits`:
-- exact `Game.advantage = 0` for all adversaries.
private example (m : ℕ) (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) (A : MLSPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n))
      (ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n) =
      ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n) by
    rw [this, Game.advantage_self]
  have hid (s : List Bool) : wordPathSecret idealNodeSepTreeKDF s m = s := by
    induction m with
    | zero => rfl
    | succ k ih => simpa [wordPathSecret_succ, idealNodeSepTreeKDF] using ih
  have hpks (d : ℕ) : ∀ s : List Bool,
      wordPathPublicKeys deriveKP idealNodeSepTreeKDF n d s =
        List.replicate (d + 1) (deriveKP n []).1 := by
    induction d with
    | zero => intro _; simp [wordPathPublicKeys, idealNodeSepTreeKDF]
    | succ d ih =>
      intro s; simp [wordPathPublicKeys, idealNodeSepTreeKDF, ih, List.replicate_succ]
  have henc (k : ℕ) (pk : List Bool) :
      ProbComp.eval (idealWordEncaps k pk) =
        (BitString.uniformList k).bind fun key =>
          (BitString.uniformList k).map fun ct => (key, ct) := by
    simp [idealWordEncaps, pmf_norm, BitString.eval_sampleList]
  simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, idealMLSExpandKDF, hid, hpks,
    idealNodeSepTreeKDF, ↓reduceIte,
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList]
  let sc (o : List Bool) :=
    ProbComp.eval (sampleCopathHealingPair (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
      idealWordEncaps idealNodeSepTreeKDF n o [] m 0)
  have hind (o f : List Bool) :
      ProbComp.eval (sampleCopathHealingPair (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
        idealWordEncaps idealNodeSepTreeKDF n o f m 0) = sc o :=
    eval_sampleCopathHealingPair_indep_freshLeaf (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
      idealWordEncaps (fun k _ => BitString.uniformList k) henc idealNodeSepTreeKDF n o f [] m
  simp_rw [hind]
  simp only [PMF.bind_const]
  pmf_swap

-- Positive witness: concrete transcript-dependent `ctxBits` reading BOTH
-- `tr.newPathPublicKeys` and `tr.newCopathEntries` is certified polynomial-time and instantiates
-- `mls_treeKEM_passivePCSHealing_step` directly.
private def transcriptDepCtxBits (n : ℕ) (tr : MLSPCSTranscript) : List Bool :=
  BitString.listXor n [tr.newPathPublicKeys.headD [],
    (tr.newCopathEntries.headD ⟨[], [], []⟩).kemCiphertext]

private example (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hkeyGenEq : ∀ n, ProbComp.eval (keyGen n) = (BitString.uniformList n).map (deriveKP n))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hextractKDF : PseudorandomFunction (Function.swap extractKDF))
    (hctxKDF : PseudorandomFunctionOver (fun n => n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF transcriptDepCtxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF transcriptDepCtxBits A n))
      MLSPCSAdversary.IsPPT :=
  mls_treeKEM_passivePCSHealing_step m hencaps hderiveKP hkeyGenEq hkem htreeKDF hextractKDF
    (by realize_ppt [transcriptDepCtxBits]) (fun n _ => BitString.length_listXor n _) hctxKDF
    hexpandKDF

-- Positive witness: `wordMLSSchedule` binds `GroupContext` into `joinerSecret`, so distinct
-- contexts `ctx₁ ≠ ctx₂` produce distinct `joinerSecret`s whenever `ctxKDF prk` is injective, while
-- XOR combiner leaks `prevInit` from `(joinerPRK, commitSec)` and collapses to `0^n` on equal
-- inputs.
private example :
    let encCtx (c : GroupContext Unit Unit Bool) : List Bool := [c.confirmedTranscriptHash]
    let ctxKDF (k q : List Bool) : List Bool :=
      BitString.listXor k.length [k, List.replicate k.length (q.getD 1 false)]
    let sched := wordMLSSchedule encCtx (fun p _ => p) ctxKDF (fun e _ => e)
      (fun _ => 1) (fun _ _ _ => rfl)
      (fun k _ _ => BitString.length_listXor k.length _) (fun _ _ _ => rfl) 1 (fun _ => rfl)
    let s : { x : List Bool // x.length = 1 } := ⟨[true], rfl⟩
    let ctxF : GroupContext Unit Unit Bool := ⟨(), 0, (), false⟩
    let ctxT : GroupContext Unit Unit Bool := ⟨(), 0, (), true⟩
    (sched.deriveEpoch s s ctxF).joinerSecret ≠ (sched.deriveEpoch s s ctxT).joinerSecret ∧
    BitString.listXor 1 [s.val, s.val] = [false] ∧
    BitString.listXor 1 [BitString.listXor 1 [s.val, [false]], [false]] = s.val := by
  decide

-- Positive & negative witnesses: on a height-2 `populatedCopathTree`, `member = 2`
-- agrees with `sender = 0` via `mlsCommitEpoch_group_agreement`, while `mlsProcessCommit` rejects
-- wrong `groupId`, rolled-back `epoch` (`0` vs `6`), mismatched `treeHash`, and mismatched
-- `confirmedTranscriptHash`.
private example :
    let S : TreeKEMScheme ℕ ℕ ℕ ℕ :=
      ⟨(· + 10), fun s => (s + 100, s), (· + 7), fun pk sec => pure (pk + sec),
        fun sk ct => if sk + 100 ≤ ct then some (ct - (sk + 100)) else none⟩
    let sched : MLSSchedule ℕ (GroupContext ℕ ℕ ℕ) :=
      ⟨fun p c ctx => p + c + ctx.epoch,
        fun j ctx => j + ctx.treeHash + ctx.confirmedTranscriptHash,
        (· + 1), (· + 2), (· + 3)⟩
    let hashTree (t : PublicRatchetTree 2 ℕ) : ℕ := ((t.node (rootPos 2)).publicKey).getD 0
    let hashTr (prev : ℕ) (u : UpdatePath 2 ℕ ℕ) : ℕ := prev + u.pathPublicKeys 2 (by decide)
    let sender : LeafIndex 2 := ⟨0, by decide⟩
    let member : LeafIndex 2 := ⟨2, by decide⟩
    let hne : sender ≠ member := by decide
    let t0 := populatedCopathTree S sender (fun k _ => k + 1) (fun ℓ => ℓ.val + 5)
    let memSt : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ :=
      ⟨⟨t0, populatedCopathMemberPriv S hne (fun k _ => k + 1) (fun ℓ => ℓ.val + 5)⟩,
        ⟨42, 5, 0, 20⟩, 7, 0, 0⟩
    let upd : UpdatePath 2 ℕ ℕ :=
      ⟨sender, fun k _ => 105 + 10 * k,
        fun k _ => if k = 0 then [⟨copathNode sender 0 (by decide), 116⟩]
          else [⟨copathNode sender 1 (by decide), 127⟩]⟩
    let validCtx : GroupContext ℕ ℕ ℕ := ⟨42, 6, 125, 145⟩
    (mlsProcessCommit S sched hashTree hashTr memSt upd validCtx).isSome = true ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨99, 6, 125, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 0, 125, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 6, 999, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 6, 125, 999⟩ = none := by
  decide

-- Non-vacuity check for `mls_groupContext_twoContextSep_step`: concrete polytime distinct contexts
-- satisfy every side hypothesis simultaneously.
private example {ctxKDF : List Bool → List Bool → List Bool}
    (hctxKDF : PseudorandomFunctionOver (fun n => n + 1) id ctxKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF
        (fun n => List.replicate (n + 1) false) (fun n => List.replicate (n + 1) true) A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT :=
  mls_groupContext_twoContextSep_step hctxKDF (by realize_ppt) (by realize_ppt)
    (fun _ => List.length_replicate) (fun _ => List.length_replicate)
    (fun _ h => by simpa [List.replicate_succ] using congrArg List.head? h)

private def brokenMLSEpochFSAttacker : MLSEpochFSAdversary := fun _ view =>
  pure (view.confirmationKey == view.challengeAppSecret)

private theorem isPPT_brokenMLSEpochFSAttacker : brokenMLSEpochFSAttacker.IsPPT := by
  realize_ppt [MLSEpochFSAdversary.IsPPT, brokenMLSEpochFSAttacker]

-- Negative witness for `mlsEpochFSRealGame` / `mlsEpochFSIdealGame` on an unseparated expand-KDF.
private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame (fun s _ => s) A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame (fun s _ => s) A n))
      MLSEpochFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenMLSEpochFSAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsEpochFSRealGame, brokenMLSEpochFSAttacker, beq_self_eq_true, pmf_norm,
      PMF.bind_const]
  · simp only [mlsEpochFSIdealGame, brokenMLSEpochFSAttacker, id_eq, pmf_norm,
      BitString.eval_sampleList]

-- Negative witness: when `extractKDF` ignores `commitSecret` (`fun prev _ => prev`),
-- compromised `prevInitSecret` predicts `joinerSecret`, `epochSecret`, and `applicationSecret`
-- with probability `1` even under `idealWordEncaps`.
private def brokenIgnoreCommitExtractAttacker
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) : MLSPCSAdversary := fun n view =>
  let ctx := ctxBits n ⟨view.oldPathPublicKeys, view.oldCopathEntries,
    view.newPathPublicKeys, view.newCopathEntries⟩
  let joiner := ctxKDF view.prevInitSecret (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  pure (expandKDF epochSec [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenIgnoreCommitExtractAttacker
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits) :
    (brokenIgnoreCommitExtractAttacker ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenIgnoreCommitExtractAttacker]

private example (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF
        (fun prev _ => prev) ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF
        (fun prev _ => prev) ctxKDF expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenIgnoreCommitExtractAttacker hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => ProbComp.eval (sampleMLSRunAux m deriveKP encaps treeKDF n))
    (fun n aux =>
      let ctx := ctxBits n aux.transcript
      expandKDF (ctxKDF (ctxKDF aux.prevInit (false :: ctx)) (true :: ctx)) [false, false])
    (fun n aux hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · supp_cases hsupp [sampleMLSRunAux] with ⟨prevInit, hprev, o, _, f, _, entries, _, rfl⟩
    have hl := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hprev)
    let ctx := ctxBits n ⟨wordPathPublicKeys deriveKP treeKDF n m o, entries.1,
      wordPathPublicKeys deriveKP treeKDF n m f, entries.2⟩
    let j := ctxKDF prevInit (false :: ctx)
    have hj : j.length = n := by
      simpa [j, hl] using hctxLen prevInit (false :: ctx) (by simp [hl, ctx, hctxBitsLen])
    let e := ctxKDF j (true :: ctx)
    have he : e.length = n := by
      simpa [e, hj] using hctxLen j (true :: ctx) (by simp [hj, ctx, hctxBitsLen])
    simpa [j, e, he] using hexpandLen e [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, brokenIgnoreCommitExtractAttacker, beq_self_eq_true,
      pmf_norm, PMF.bind_const]
  · simp only [mlsTreeKEMPCSIdealGame, brokenIgnoreCommitExtractAttacker, sampleMLSRunAux,
      pmf_norm, BitString.eval_sampleList]

private def brokenMLSPCSStaticKEMAttacker
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) : MLSPCSAdversary := fun n view =>
  let entry := view.newCopathEntries.headD ⟨[], [], []⟩
  let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
  let ctx := ctxBits n ⟨view.oldPathPublicKeys, view.oldCopathEntries,
    view.newPathPublicKeys, view.newCopathEntries⟩
  let joiner := ctxKDF (extractKDF view.prevInitSecret (treeKDF pathSec1 [true, false]))
    (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  pure (expandKDF epochSec [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenMLSPCSStaticKEMAttacker
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits) :
    (brokenMLSPCSStaticKEMAttacker treeKDF extractKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenMLSPCSStaticKEMAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame 1` / `mlsTreeKEMPCSIdealGame 1` under static copath
-- KEM keys (`deriveKP := fun _ _ => ([], [])`, `brokenStaticEncaps`) and generalized `ctxBits`.
private example
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame 1 (fun _ _ => ([], [])) brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame 1 (fun _ _ => ([], [])) brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  let sampleTriple (n : ℕ) :=
    (BitString.uniformList n).bind fun p =>
      (BitString.uniformList n).bind fun o =>
        (BitString.uniformList n).map fun f => (p, o, f)
  let mkTr (n : ℕ) (o f : List Bool) : MLSPCSTranscript :=
    ⟨wordPathPublicKeys (fun _ _ => ([], [])) treeKDF n 1 o,
      [⟨[], [], BitString.listXor n [List.replicate n false, treeKDF o [false, false]]⟩],
      wordPathPublicKeys (fun _ _ => ([], [])) treeKDF n 1 f,
      [⟨[], [], BitString.listXor n [List.replicate n false, treeKDF f [false, false]]⟩]⟩
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenMLSPCSStaticKEMAttacker htreeKDF hextractKDF hctxKDF hexpandKDF hctxBitsPoly)
    sampleTriple
    (fun n pof =>
      let ctx := ctxBits n (mkTr n pof.2.1 pof.2.2)
      let prk := extractKDF pof.1 (treeKDF (treeKDF pof.2.2 [false, false]) [true, false])
      expandKDF (ctxKDF (ctxKDF prk (false :: ctx)) (true :: ctx)) [false, false])
    (fun n pof hpof => ?_) (fun n => ?_) (fun n => ?_)
  · supp_cases hpof [sampleTriple] with ⟨p, hp, o, _, f, hf, rfl⟩
    have hpLen := BitString.length_of_mem_support_uniformList hp
    have hfLen := BitString.length_of_mem_support_uniformList hf
    have h1Len : (treeKDF f [false, false]).length = n := by
      simpa [hfLen] using htreeLen f [false, false] rfl
    have hcLen : (treeKDF (treeKDF f [false, false]) [true, false]).length = n := by
      simpa [h1Len] using htreeLen (treeKDF f [false, false]) [true, false] rfl
    let ctx := ctxBits n (mkTr n o f)
    let prk := extractKDF p (treeKDF (treeKDF f [false, false]) [true, false])
    have hprk : prk.length = n := by
      simpa [prk, hpLen] using
        hextractLen p (treeKDF (treeKDF f [false, false]) [true, false]) (by rw [hcLen, hpLen])
    let j := ctxKDF prk (false :: ctx)
    have hj : j.length = n := by
      simpa [j, hprk] using hctxLen prk (false :: ctx) (by simp [hprk, ctx, hctxBitsLen])
    let e := ctxKDF j (true :: ctx)
    have he : e.length = n := by
      simpa [e, hj] using hctxLen j (true :: ctx) (by simp [hj, ctx, hctxBitsLen])
    simpa [prk, j, e, he] using hexpandLen e [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, sampleCopathHealingPair, wordNodeKeyGen,
      brokenStaticEncaps, brokenMLSPCSStaticKEMAttacker, Nat.not_lt_zero, ↓reduceIte,
      List.headD_cons, wordPathSecret_succ, wordPathSecret_zero, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => by
          have h1 : (treeKDF f [false, false]).length = n := by
            simpa [BitString.length_of_mem_support_uniformList hf] using
              htreeLen f [false, false] rfl
          rw [BitString.listXor_pair_self_left_of_length _ h1, beq_self_eq_true]).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsTreeKEMPCSIdealGame, sampleCopathHealingPair, wordNodeKeyGen,
      brokenStaticEncaps, brokenMLSPCSStaticKEMAttacker, sampleTriple, mkTr, Nat.not_lt_zero,
      ↓reduceIte, List.headD_cons, wordPathSecret_succ, wordPathSecret_zero, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun o _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    have h1 : (treeKDF f [false, false]).length = n := by
      simpa [BitString.length_of_mem_support_uniformList hf] using htreeLen f [false, false] rfl
    rw [BitString.listXor_pair_self_left_of_length _ h1]

private def brokenNoContextAttacker : MLSContextSepAdversary := fun _ view =>
  pure (view.epochSecret₁ == view.epochSecret₂)

private theorem isPPT_brokenNoContextAttacker : brokenNoContextAttacker.IsPPT := by
  realize_ppt [MLSContextSepAdversary.IsPPT, brokenNoContextAttacker]

-- Negative witness for `mlsContextSepRealGame` / `mlsContextSepIdealGame` when `ctxKDF` ignores
-- `GroupContext`.
private example (ctx₁ ctx₂ : ℕ → List Bool) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame (fun joiner _ => joiner) ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenNoContextAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsContextSepRealGame, brokenNoContextAttacker, beq_self_eq_true, pmf_norm,
      PMF.bind_const]
  · simp only [mlsContextSepIdealGame, brokenNoContextAttacker, id_eq, pmf_norm,
      BitString.eval_sampleList]

private def xorCtxKDF (joiner ctx : List Bool) : List Bool :=
  BitString.listXor joiner.length [joiner, ctx]

-- Attacker non-constancy check for `brokenNoContextAttacker` on `mlsContextSepRealGame`.
private example {ctx₁ ctx₂ : ℕ → List Bool} {n : ℕ}
    (h1 : (ctx₁ n).length = n) (h2 : (ctx₂ n).length = n) (hne : ctx₁ n ≠ ctx₂ n) :
    Game.advantage
      (ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n))
      (ProbComp.eval (mlsContextSepIdealGame brokenNoContextAttacker n)) =
      (2 ^ n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂
      brokenNoContextAttacker n) = PMF.pure false := by
    simp only [mlsContextSepRealGame, xorCtxKDF, brokenNoContextAttacker, pmf_norm,
      BitString.eval_sampleList]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun j hj =>
      ?_).trans (PMF.bind_const _ _)
    have hneq :
        BitString.listXor j.length [j, ctx₁ n] ≠ BitString.listXor j.length [j, ctx₂ n] := by
      rw [BitString.length_of_mem_support_uniformList hj, BitString.listXor_pair_comm n j (ctx₁ n),
        BitString.listXor_pair_comm n j (ctx₂ n)]
      exact mt (BitString.listXor_pair_left_inj h1 h2 j).mp hne
    exact congrArg PMF.pure (beq_eq_false_iff_ne.mpr hneq)
  have hideal : ProbComp.eval (mlsContextSepIdealGame brokenNoContextAttacker n) =
      (BitString.uniformList n).bind fun e1 =>
        (BitString.uniformList n).bind fun e2 => PMF.pure (e1 == e2) := by
    simp only [mlsContextSepIdealGame, brokenNoContextAttacker, pmf_norm, BitString.eval_sampleList]
  rw [hreal, hideal, Game.advantage_comm, Game.advantage_pure_false]
  exact Game.succProbability_bind_uniformList_beq (BitString.uniformList n) n id
    (fun _ hx => BitString.length_of_mem_support_uniformList hx)

end Cslib.Crypto.Protocols.Messaging.MLS
