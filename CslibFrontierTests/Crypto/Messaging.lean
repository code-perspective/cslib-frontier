/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.Messaging.DoubleRatchet
import CslibFrontier.Crypto.Protocols.Messaging.MLS
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Messaging Protocols (TreeKEM, MLS, Double Ratchet) Functional and Boundary Tests

Concrete positive, negative, and boundary witnesses verifying:
1. **Stateful TreeKEM and MLS commit processing (`treeKEMProcessCommit`, `mlsProcessCommit`):**
   * Receivers genuinely update both their public ratchet tree (`PublicRatchetTree`) and their
     local shared-ancestor private keys (`MemberPrivateState`, with ephemeral path secrets erased),
     enabling a second consecutive epoch committed by another member using its updated state.
   * Invalid commits are rejected (`none`): self-commits, blank/removed receiver leaves, tampered
     shared-ancestor `UpdatePath.pathPublicKeys`, non-copath shared-ancestor ciphertext targets
     (`rootPos 2`), wrong-epoch `GroupContext`s, wrong-`groupId` `GroupContext`s, wrong-`treeHash`
     `GroupContext`s, and wrong-`confirmedTranscriptHash` `GroupContext`s.
2. **`UpdatePath.pathPublicKeys` sensitivity:**
   * Distinct `pathPublicKeys` on non-shared nodes are genuinely read by `treeKEMProcessCommit`
     and written into the receiver's updated public tree.
   * Tampering with `pathPublicKeys` on a shared ancestor causes `treeKEMProcessCommit` to reject.
3. **RFC 5869 HKDF-SHA256 MLS schedule instantiation (toy unframed encoding):**
   * `MLSSchedule.deriveEpoch` instantiated with `HKDF.hkdfExtractSHA256` and
     `HKDF.hkdfExpandSHA256` (binding `GroupContext` into both `joinerSecret` and `epochSecret`)
     produces 32-byte epoch secrets, differs from XOR on `joinerSecret`, and separates distinct
     `GroupContext` epochs on both `joinerSecret` and `applicationSecret` (kernel-checked via
     `decide +kernel`).
4. **Double Ratchet `chainKDF` exercise:**
   * `DoubleRatchetScheme.asymmetricStep` genuinely invokes `chainKDF` (advancing `chainKey`,
     deriving `senderMsgKey`, setting `msgIndex := 1`, and synchronizing with subsequent
     `symmetricChain` steps), and two schemes differing only in `chainKDF` yield distinct outputs.
   * Both `wordFSRealGame` and `wordPCSRealGame` genuinely invoke `chainKDF`: changing only
     `chainKDF` flips the game output from `PMF.pure true` to `PMF.pure false`.
-/

-- This module checks the exported Messaging API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Messaging

open Cslib Cslib.Crypto Cslib.Crypto.HKDF Cslib.Probability
open Cslib.Crypto.Protocols.Messaging.TreeKEM
open Cslib.Crypto.Protocols.Messaging.MLS
open Cslib.Crypto.Protocols.Messaging.DoubleRatchet

/-! ## 1. Stateful TreeKEM & MLS Commit Processing, `pathPublicKeys`, and Rejections -/

private def toyTreeKEMScheme : TreeKEMScheme ℕ ℕ ℕ ℕ where
  derivePathSecret s := s + 10
  deriveKeyPair s := (s + 100, s)
  deriveCommitSecret s := s + 7
  encryptPathSecret pk sec := pure (pk + sec)
  decryptPathSecret sk ct := if sk + 100 ≤ ct then some (ct - (sk + 100)) else none

private theorem toyTreeKEMScheme_correct : toyTreeKEMScheme.Correct := by
  intro nodeSec pathSec ct hct
  supp_cases hct [toyTreeKEMScheme]
  simp only [toyTreeKEMScheme, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

private def leafAlice : LeafIndex 2 := ⟨0, by decide⟩
private def leafBob : LeafIndex 2 := ⟨1, by decide⟩
private def leafCarol : LeafIndex 2 := ⟨2, by decide⟩

private def initPubTree : PublicRatchetTree 2 ℕ :=
  ⟨fun p =>
    if p = leafPos leafAlice then ⟨some 101⟩
    else if p = leafPos leafBob then ⟨some 102⟩
    else if p = leafPos leafCarol then ⟨some 103⟩
    else PublicTreeNode.blank⟩

private def mkLeafPriv (ℓ : LeafIndex 2) (s0 : ℕ) : MemberPrivateState 2 ℕ :=
  ⟨ℓ, fun k _ => if k = 0 then some ⟨s0⟩ else none⟩

private def aliceSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafAlice 1⟩
private def bobSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafBob 2⟩
private def carolSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafCarol 3⟩

private def toyMLSSchedule : MLSSchedule ℕ (GroupContext ℕ ℕ ℕ) where
  extractJoiner prevInit commitSec ctx := 3 * prevInit + 5 * commitSec + 19 * ctx.epoch + 1
  extractEpoch joiner ctx :=
    joiner + 7 * ctx.groupId + 11 * ctx.epoch + 13 * ctx.treeHash + 17 * ctx.confirmedTranscriptHash
  deriveApplication e := 2 * e + 1
  deriveConfirmation e := 2 * e + 2
  deriveNextInit e := 2 * e + 3

private def toyHashTree (t : PublicRatchetTree 2 ℕ) : ℕ :=
  ((t.node (rootPos 2)).publicKey).getD 10

private def toyHashTranscript (prev : ℕ) (u : UpdatePath 2 ℕ ℕ) : ℕ :=
  prev + u.pathPublicKeys 2 (by decide)

private def initCtx : GroupContext ℕ ℕ ℕ := ⟨42, 0, 10, 20⟩
private def ctx1 : GroupContext ℕ ℕ ℕ := ⟨42, 1, 125, 145⟩
private def ctx2 : GroupContext ℕ ℕ ℕ := ⟨42, 2, 129, 274⟩

private def mlsAlice0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨aliceSt0, initCtx, 7, 0, 0⟩
private def mlsBob0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨bobSt0, initCtx, 7, 0, 0⟩
private def mlsCarol0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨carolSt0, initCtx, 7, 0, 0⟩

-- Concrete UpdatePath matching `treeKEMCreateCommit toyTreeKEMScheme aliceSt0 5`:
-- path secrets: level 0 = 5 (pk 105), level 1 = 15 (pk 115), level 2 = 25 (pk 125), commit = 32.
-- copath(Alice, 0) = leaf Bob (pk 102) -> ct = 102 + 15 = 117.
-- copath(Alice, 1) = right subtree -> resolution = [leaf Carol (pk 103)] -> ct = 103 + 25 = 128.
private def aliceUpd1 : UpdatePath 2 ℕ ℕ where
  sender := leafAlice
  pathPublicKeys
    | 0, _ => 105
    | 1, _ => 115
    | _, _ => 125
  copathCiphertexts
    | 0, _ => [⟨leafPos leafBob, 117⟩]
    | _, _ => [⟨leafPos leafCarol, 128⟩]

private def aliceSt1 : MemberState 2 ℕ ℕ :=
  ⟨applyUpdatePathPublic initPubTree aliceUpd1,
    applyUpdateSenderPrivate toyTreeKEMScheme leafAlice 5⟩

/-- Epoch-1 positive witness: Bob and Carol process Alice's commit, recover `commitSecret = 32`,
update their public ratchet trees to match Alice's new public keys (`105`, `115`, `125`), and
update their private direct-path secret keys on shared ancestors with Alice. -/
theorem treeKEM_epoch1_receiver_state_updates :
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 aliceUpd1 with
      | some (bobSt1, cs) =>
        decide (cs = 32 ∧
          (bobSt1.tree.node (leafPos leafAlice)).publicKey = some 105 ∧
          (bobSt1.tree.node (directNode leafBob 1 (by decide))).publicKey = some 115 ∧
          (bobSt1.tree.node (rootPos 2)).publicKey = some 125 ∧
          bobSt1.priv.directSecret 0 (by decide) = some ⟨2⟩ ∧
          bobSt1.priv.directSecret 1 (by decide) = some ⟨15⟩ ∧
          bobSt1.priv.directSecret 2 (by decide) = some ⟨25⟩ ∧
          bobSt1.tree.node (leafPos leafAlice) = aliceSt1.tree.node (leafPos leafAlice) ∧
          bobSt1.tree.node (rootPos 2) = aliceSt1.tree.node (rootPos 2))
      | none => false) = true ∧
    (match treeKEMProcessCommit toyTreeKEMScheme carolSt0 aliceUpd1 with
      | some (carolSt1, cs) =>
        decide (cs = 32 ∧
          (carolSt1.tree.node (leafPos leafAlice)).publicKey = some 105 ∧
          (carolSt1.tree.node (rootPos 2)).publicKey = some 125 ∧
          carolSt1.priv.directSecret 0 (by decide) = some ⟨3⟩ ∧
          carolSt1.priv.directSecret 1 (by decide) = none ∧
          carolSt1.priv.directSecret 2 (by decide) = some ⟨25⟩)
      | none => false) = true := by
  decide

-- Concrete Epoch-2 UpdatePath from Carol (`s0 = 9`) on the UPDATED epoch-1 tree:
-- path secrets: level 0 = 9 (pk 109), level 1 = 19 (pk 119), level 2 = 29 (pk 129), commit = 36.
-- copath(Carol, 0) = leaf Dave (blank -> []); copath(Carol, 1) = (1, 0) (NOW populated with pk 115
-- from Alice's epoch-1 commit!) -> ct = 115 + 29 = 144.
private def carolUpd2 : UpdatePath 2 ℕ ℕ where
  sender := leafCarol
  pathPublicKeys
    | 0, _ => 109
    | 1, _ => 119
    | _, _ => 129
  copathCiphertexts
    | 0, _ => []
    | _, _ => [⟨directNode leafBob 1 (by decide), 144⟩]

/-- Two-epoch MLS chained agreement witness: Bob processes Alice's epoch-1 MLS commit into
`mlsBob1` (updating tree, shared level-1 private key, hash-verified `GroupContext`, and
`initSecret`), then processes Carol's epoch-2 commit encrypted ONLY to the newly installed level-1
shared key `115` and recovers the exact epoch-2 `currentAppSecret` and updated epoch-2 tree! -/
theorem mls_twoEpoch_chained_receiver_update :
    (match mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
             aliceUpd1 ctx1,
           mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsCarol0
             aliceUpd1 ctx1 with
      | some mlsBob1, some mlsCarol1 =>
        match mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob1
                carolUpd2 ctx2 with
        | none => false
        | some mlsBob2 =>
          let expected1 := toyMLSSchedule.deriveEpoch 7 32 ctx1
          let expected2 := toyMLSSchedule.deriveEpoch expected1.nextInitSecret 36 ctx2
          decide (mlsBob1.context = ctx1 ∧
            mlsBob2.context = ctx2 ∧
            mlsBob1.currentAppSecret = expected1.applicationSecret ∧
            mlsCarol1.currentAppSecret = expected1.applicationSecret ∧
            mlsBob2.currentAppSecret = expected2.applicationSecret ∧
            (mlsBob2.memberState.tree.node (leafPos leafCarol)).publicKey = some 109 ∧
            (mlsBob2.memberState.tree.node (rootPos 2)).publicKey = some 129)
      | _, _ => false) = true := by
  decide

/-- Positive `UpdatePath.pathPublicKeys` sensitivity: two commits differing ONLY in the sender's
non-shared leaf `pathPublicKeys 0 _` are both accepted by Bob and yield distinct updated public
trees at `leafPos leafAlice`. -/
theorem treeKEM_pathPublicKeys_updates_public_tree :
    let updA : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 0 then 901 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    let updB : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 0 then 902 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 updA,
           treeKEMProcessCommit toyTreeKEMScheme bobSt0 updB with
      | some (stA, _), some (stB, _) =>
        decide ((stA.tree.node (leafPos leafAlice)).publicKey = some 901 ∧
          (stB.tree.node (leafPos leafAlice)).publicKey = some 902)
      | _, _ => false) = true := by
  decide

/-- Negative/boundary witnesses for TreeKEM and MLS commit rejection:
1. Self-commit is rejected (`none`).
2. Tampered shared-ancestor `pathPublicKeys` (root changed from `125` to `999`) is rejected.
3. Removed member retaining stale pre-removal private keys rejects both a post-removal empty-copath
   commit and `aliceUpd1` (and even a post-`applyUpdatePublic` commit after another leaf repopulates
   shared ancestors, because `leafPos leafCarol` is blank).
4. Receiver `bobSt1` rejects a crafted `UpdatePath` from `leafAlice` (`k = 0`) whose ciphertext
   targets non-copath shared ancestor `rootPos 2`.
5. `mlsProcessCommit` rejects stale (`epoch = 0`), skipped (`epoch = 2`), wrong-`groupId`,
   wrong-`treeHash`, and wrong-`confirmedTranscriptHash` `GroupContext`s. -/
theorem treeKEM_mls_invalid_commits_rejected :
    let tamperedUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 2 then 999 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    let postRemoveUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, aliceUpd1.pathPublicKeys,
        fun k _ => if k = 0 then [⟨leafPos leafBob, 117⟩] else []⟩
    let rootTargetUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, aliceUpd1.pathPublicKeys,
        fun k _ => if k = 0 then [⟨rootPos 2, 140⟩] else []⟩
    let staleCarolSt : MemberState 2 ℕ ℕ :=
      ⟨applyRemovePublic initPubTree leafCarol, carolSt0.priv⟩
    let staleCarolAfterUpdateSt : MemberState 2 ℕ ℕ :=
      ⟨applyUpdatePublic toyTreeKEMScheme staleCarolSt.tree leafAlice 5, carolSt0.priv⟩
    (treeKEMProcessCommit toyTreeKEMScheme aliceSt0 aliceUpd1).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsAlice0
      aliceUpd1 ctx1).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme bobSt0 tamperedUpd).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolSt postRemoveUpd).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolSt aliceUpd1).isNone = true ∧
    (staleCarolAfterUpdateSt.tree.node (rootPos 2)).isBlank = false ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolAfterUpdateSt aliceUpd1).isNone = true ∧
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 aliceUpd1 with
      | some (bobSt1, _) => (treeKEMProcessCommit toyTreeKEMScheme bobSt1 rootTargetUpd).isNone
      | none => false) = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 initCtx).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ctx2).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨99, 1, 125, 145⟩).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨42, 1, 999, 145⟩).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨42, 1, 125, 999⟩).isNone = true := by
  decide

/-- Direct instantiation of `treeKEM_group_key_agreement` on `toyTreeKEMScheme` and the separated
`(aliceSt0, bobSt0)` initial state: for any leaf secret `s0` and supported commit
`(nextAliceSt, commit)` of `treeKEMCreateCommit toyTreeKEMScheme aliceSt0 s0`,
`treeKEMProcessCommit toyTreeKEMScheme bobSt0 commit.updatePath` succeeds with a synchronized
updated state and matching `commit.commitSecret`, preserving `MemberInvariant` for both parties. -/
theorem toyTreeKEM_agreement_instantiated (s0 : ℕ)
    {nextAliceSt : MemberState 2 ℕ ℕ} {commit : TreeCommit 2 ℕ ℕ ℕ}
    (hcomm : (nextAliceSt, commit) ∈
      (ProbComp.eval (treeKEMCreateCommit toyTreeKEMScheme aliceSt0 s0)).support) :
    (∃ nextBobSt,
      treeKEMProcessCommit toyTreeKEMScheme bobSt0 commit.updatePath =
        some (nextBobSt, commit.commitSecret) ∧
      nextBobSt.tree = nextAliceSt.tree ∧
      MemberInvariant toyTreeKEMScheme nextBobSt.tree nextBobSt.priv) ∧
    MemberInvariant toyTreeKEMScheme nextAliceSt.tree nextAliceSt.priv := by
  have hinvBob : MemberInvariant toyTreeKEMScheme bobSt0.tree bobSt0.priv := ⟨fun k hk pk hpk => by
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 0 (by decide))).publicKey = some 102 := by
        decide
      rw [hval, Option.some.injEq] at hpk
      exact ⟨⟨2⟩, 2, rfl, Prod.ext hpk.symm rfl⟩
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 1 (by decide))).publicKey = none := by
        decide
      exact nomatch hval ▸ hpk
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 2 (by decide))).publicKey = none := by
        decide
      exact nomatch hval ▸ hpk⟩
  exact treeKEM_group_key_agreement (senderSt := aliceSt0) (memberSt := bobSt0)
    toyTreeKEMScheme_correct rfl (by decide) (by decide) hinvBob s0 hcomm

/-! ## 2. Concrete RFC 5869 HKDF-SHA256 MLS Key-Schedule Instantiation -/

private def hkdfExpand32 (prk info : List Byte) : List Byte :=
  (hkdfExpandSHA256 prk info 32).get ((hkdfExpandSHA256_isSome_iff ..).mpr (by decide))

private def encodeToyCtx (ctx : GroupContext (List Byte) (List Byte) (List Byte)) : List Byte :=
  ctx.groupId ++ [⟨ctx.epoch % 256, Nat.mod_lt _ (by decide)⟩] ++
    ctx.treeHash ++ ctx.confirmedTranscriptHash

/-- Toy RFC 5869 `HKDF-SHA256` instantiation of `MLSSchedule` binding `GroupContext` into both
`joinerSecret` (`0x00` label) and `epochSecret` (`0x01` label) via `hkdfExpandSHA256`; this is a
minimal unframed test encoding, not the RFC 9420 `ExpandWithLabel`/`KDFLabel` wire format. -/
private def hkdfMLSSchedule :
    MLSSchedule (List Byte) (GroupContext (List Byte) (List Byte) (List Byte)) where
  extractJoiner prevInit commitSec ctx :=
    hkdfExpand32 (hkdfExtractSHA256 prevInit commitSec) ([0x00] ++ encodeToyCtx ctx)
  extractEpoch joiner ctx := hkdfExpand32 joiner ([0x01] ++ encodeToyCtx ctx)
  deriveApplication epochSec := hkdfExpand32 epochSec [0x02]
  deriveConfirmation epochSec := hkdfExpand32 epochSec [0x03]
  deriveNextInit epochSec := hkdfExpand32 epochSec [0x04]

/-- Kernel-verified concrete RFC 5869 `HKDF-SHA256` MLS key-schedule witness (under the toy
unframed `hkdfMLSSchedule` encoding): `joinerSecret` has 32 bytes, differs from bytewise XOR of
`(prevInit, commitSecret)`, and distinct `GroupContext` epochs produce distinct 32-byte
`joinerSecret`s and `applicationSecret`s. -/
theorem mls_hkdfSHA256_schedule_concrete :
    let prevInit : List Byte := List.replicate 32 0x11
    let commitSec : List Byte := List.replicate 32 0x22
    let ctxA : GroupContext (List Byte) (List Byte) (List Byte) := ⟨[0x01], 1, [0xaa], [0xbb]⟩
    let ctxB : GroupContext (List Byte) (List Byte) (List Byte) := ⟨[0x01], 2, [0xaa], [0xbb]⟩
    let secA := hkdfMLSSchedule.deriveEpoch prevInit commitSec ctxA
    let secB := hkdfMLSSchedule.deriveEpoch prevInit commitSec ctxB
    secA.joinerSecret.length = 32 ∧
    secA.applicationSecret.length = 32 ∧
    secA.joinerSecret ≠ List.replicate 32 0x33 ∧
    secA.joinerSecret ≠ secB.joinerSecret ∧
    secA.applicationSecret ≠ secB.applicationSecret ∧
    secA.applicationSecret ≠ secA.confirmationKey ∧
    secA.applicationSecret ≠ secA.nextInitSecret := by
  decide +kernel

/-! ## 3. Double Ratchet `chainKDF` Advancement and Sensitivity Witnesses -/

private def detCKA : CKA ℕ ℕ ℕ ℕ where
  init := pure (10, 10)
  send s := pure (s + 1, s, s + 5)
  receive r msg := if r = msg then some (r + 1, r + 5) else none

private def toyDRScheme (chainKDF : ℕ → ℕ × ℕ) :
    DoubleRatchetScheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ where
  cka := detCKA
  initRootKey := pure 100
  initChainKey := pure 101
  rootKDF rk ckaKey := ⟨rk + ckaKey, rk + 2 * ckaKey⟩
  chainKDF := chainKDF

private def chainKDF1 (ck : ℕ) : ℕ × ℕ := (ck + 3, ck + 100)
private def chainKDF2 (ck : ℕ) : ℕ × ℕ := (ck + 5, ck + 200)

/-- Positive and sensitivity witness for `DoubleRatchetScheme.asymmetricStep` and `symmetricChain`:
1. `asymmetricStep` genuinely calls `chainKDF` on `rootKDF`'s `initEpochChainKey` (`130`),
   advancing `chainKey` to `133 ≠ 130`, deriving `senderMsgKey = 230`, setting `msgIndex = 1`, and
   agreeing identically between sender and receiver.
2. Subsequent `symmetricChain 2` continues advancing `chainKey` (`133 → 136 → 139`) and derives
   distinct agreeing message keys `[233, 236]`.
3. Replacing ONLY `chainKDF` (`chainKDF1` vs `chainKDF2`) while keeping `cka` and `rootKDF`
   identical changes BOTH `senderChainKey` (`133` vs `135`) and `senderMsgKey` (`230` vs `330`). -/
theorem doubleRatchet_asymmetricStep_exercises_chainKDF :
    let s0 : DoubleRatchetState ℕ ℕ ℕ := ⟨10, 100, 101, 0, 0⟩
    let r0 : DoubleRatchetState ℕ ℕ ℕ := ⟨10, 100, 101, 0, 0⟩
    let S1 := toyDRScheme chainKDF1
    let S2 := toyDRScheme chainKDF2
    let exp1 : ProbComp Bool := do
      let (opt1, rec1) ← S1.asymmetricStep s0 r0
      let (opt2, rec2) ← S2.asymmetricStep s0 r0
      match opt1, opt2 with
      | some (nextS1, nextR1), some _ =>
        let (symS, keysS) := S1.symmetricChain 2 nextS1
        let (symR, keysR) := S1.symmetricChain 2 nextR1
        return decide (
          rec1.senderRootKey = 115 ∧
          rec1.senderChainKey = 133 ∧
          rec1.senderMsgKey = 230 ∧
          rec1.receiverChainKey = some 133 ∧
          rec1.receiverMsgKey = some 230 ∧
          nextS1.msgIndex = 1 ∧
          nextR1.msgIndex = 1 ∧
          keysS = [233, 236] ∧
          keysS = keysR ∧
          symS.chainKey = 139 ∧
          symS.chainKey = symR.chainKey ∧
          rec1.senderChainKey ≠ rec2.senderChainKey ∧
          rec1.senderMsgKey ≠ rec2.senderMsgKey)
      | _, _ => return false
    ProbComp.eval exp1 = PMF.pure true := by
  simp only [toyDRScheme, detCKA, chainKDF1, chainKDF2, DoubleRatchetScheme.asymmetricStep,
    DoubleRatchetScheme.symmetricChain, DoubleRatchetScheme.symmetricStep, ↓reduceIte, pmf_norm]
  rfl

private def detKeyGen (_n : ℕ) : ProbComp (List Bool × List Bool) := pure ([false], [false])
private def detEncaps (_n : ℕ) (_pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure ([false], [false])

private def checkHeadTrueFS : WordFSAdversary := fun _ view =>
  pure (view.challengeKey == [true])

private def checkHeadTruePCS : WordPCSAdversary := fun _ view =>
  pure (view.challengeKey == [true])

/-- Sensitivity witness for `wordFSRealGame` and `wordPCSRealGame`: keeping `keyGen`, `encaps`,
`rootExtract`, and `expandKDF` fixed and changing ONLY `chainKDF` (`fun _ _ => [true]` vs
`fun _ _ => [false]`) flips both games from `PMF.pure true` to `PMF.pure false`. -/
theorem wordFS_wordPCS_realGames_depend_on_chainKDF :
    ProbComp.eval (wordFSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [true]) checkHeadTrueFS 1) = PMF.pure true ∧
    ProbComp.eval (wordFSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [false]) checkHeadTrueFS 1) = PMF.pure false ∧
    ProbComp.eval (wordPCSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [true]) checkHeadTruePCS 1) = PMF.pure true ∧
    ProbComp.eval (wordPCSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [false]) checkHeadTruePCS 1) = PMF.pure false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [wordFSRealGame, wordPCSRealGame, wordChainKDF, detKeyGen, detEncaps,
      checkHeadTrueFS, checkHeadTruePCS, pmf_norm, PMF.map, PMF.bind_const]

end CslibFrontierTests.Crypto.Messaging
