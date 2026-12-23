/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Protocols.Messaging.Common
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Continuous Key Agreement and the Double Ratchet

Continuous Key Agreement (`CKA`) and the Double Ratchet after [AlwenCorettiDodis2019]: typed
multi-epoch execution and correctness where `initStates` samples independent initial root and
symmetric chain keys and every asymmetric epoch steps both `rootKDF` and `chainKDF`, the word-level
instantiation `wordDoubleRatchet` using an explicit keyed root extractor `rootExtract`, root
expansion `expandKDF`, and symmetric chain KDF `chainKDF`, distributional bridges to the word-level
games, a passive 1-epoch Forward Secrecy step (`wordDoubleRatchet_passiveOneEpochFS_step`) under
left-keyed `PseudorandomFunction rootExtract` and 2-bit-labeled PRFs `expandKDF`, `chainKDF`, and a
passive 2-step (one round-trip) Post-Compromise Security healing step
(`wordDoubleRatchet_passiveOneEpochPCS_step`) under `Encryption.KEMINDCPA`, right-keyed
`PseudorandomFunction (Function.swap rootExtract)`, `expandKDF`, and `chainKDF` (jointly separating
post-healing `(rk₂, ck₂, mk₁)`), with certified PPT and oracle-PPT reductions.

Scope: `wordDoubleRatchet` instantiates `DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)`
with independent `n`-bit initial `(rk₀, ck₀)` samplers (never querying `rk₀` outside `rootExtract`),
`wordRootKDF`, and `wordChainKDF`, so the exact word-level scheme proved functionally correct
(`wordDoubleRatchet_correct`) is bridged distributionally to the computational games
(`eval_wordFSRealGame_eq_run`, `eval_wordPCSRealGame_eq_run`). Both
`wordDoubleRatchet_passiveOneEpochFS_step` and `wordDoubleRatchet_passiveOneEpochPCS_step` are
**intermediate steps** toward full [AlwenCorettiDodis2019] security: `wordPCSRealGame` executes two
`asymmetricStep`s (one ping-pong round-trip: uncorrupted key generation `(pk₁, sk₁)` in step `0`
while `mk₀` remains compromised via `(sk₀, rk₀)`, followed by healing encapsulation to `pk₁` in
step `1` deriving `(rk₂, ck₂, mk₁)`), modeling passive epoch-boundary compromise against uniform
strict PPT adversaries. AEAD authenticated encryption, message headers, out-of-order
skipped-message key storage, and active transcript tampering remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKA`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKAState`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKAEpochRecord`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.kemCKA`: alternating Continuous Key Agreement
  and its KEM instantiation.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetState`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.RootKDFOutput`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.EpochRecord`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.RatchetTranscript`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.ofKEM`: Double Ratchet
  scheme, state, and multi-epoch execution exercising both `rootKDF` and `chainKDF`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordRootKDF`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordChainKDF`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet`: word-level extract-and-expand
  root KDF, symmetric chain KDF, and `DoubleRatchetScheme` instance built from `Encryption.wordKEM`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSIdealGame`: structured passive 1-epoch
  Forward Secrecy view, adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSToKEMDistinguisher`: structured passive
  2-step (one round-trip) PCS healing view (including `rk₂` and `ck₂`), adversary class, games,
  and KEM PPT reduction.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.PCSLeakage`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.pcsKeyRecoveryExperiment`: typed 2-step (one
  round-trip) PCS key-recovery experiment.

## Main results

* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.kemCKA_correct`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.symmetricChain_agree`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.ofKEM_correct`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_correct`: multi-epoch CKA,
  symmetric chain, and KEM Double Ratchet correctness.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.eval_wordFSRealGame_eq_run`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.eval_wordPCSRealGame_eq_run`: distributional
  bridges identifying `wordFSRealGame` and `wordPCSRealGame` with 1-step and 2-step (one
  round-trip) executions of `wordDoubleRatchet`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_passiveOneEpochFS_step`:
  passive 1-epoch Forward Secrecy step of `wordDoubleRatchet`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.isPPT_wordPCSToKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_passiveOneEpochPCS_step`:
  certified KEM PPT reduction and passive 2-step (one round-trip) PCS healing step under
  `Encryption.KEMINDCPA`, right-keyed `Function.swap rootExtract` PRF, `expandKDF`, and `chainKDF`.

## References

* [J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*][AlwenCorettiDodis2019], EUROCRYPT 2019.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.DoubleRatchet

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Messaging
open scoped NNReal

/-! ### Continuous Key Agreement (`CKA`) -/

/-- Alternating (ping-pong) Continuous Key Agreement (`CKA`) with sender states `SendState`,
receiver states `RecvState`, ratchet messages `Msg`, and epoch keys `Key`
(after [AlwenCorettiDodis2019]). -/
structure CKA (SendState RecvState Msg Key : Type) where
  /-- Sample synchronized initial sender and receiver states. -/
  init : ProbComp (SendState × RecvState)
  /-- Advance an epoch as sender, transitioning to a receiver state and outputting `(msg, key)`. -/
  send : SendState → ProbComp (RecvState × Msg × Key)
  /-- Process an incoming ratchet message, transitioning to a sender state and deriving `key`. -/
  receive : RecvState → Msg → Option (SendState × Key)

/-- Joint synchronized state of a two-party CKA execution at an epoch boundary. -/
structure CKAState (SendState RecvState Msg Key : Type) where
  /-- Current active sender's CKA state. -/
  senderState : SendState
  /-- Current active receiver's CKA state. -/
  receiverState : RecvState
  /-- Number of completed CKA epochs. -/
  epoch : ℕ

/-- Record of one completed CKA epoch. -/
structure CKAEpochRecord (Msg Key : Type) where
  /-- Zero-based epoch index. -/
  epoch : ℕ
  /-- Public ratchet message transmitted during this epoch. -/
  msg : Msg
  /-- Epoch key derived by the active sender. -/
  senderKey : Key
  /-- Epoch key derived by the active receiver, or `none` if rejected. -/
  receiverKey : Option Key

namespace CKA

variable {SendState RecvState Msg Key : Type} (cka : CKA SendState RecvState Msg Key)

/-- Execute one alternating CKA epoch from `st`, swapping sender and receiver roles. -/
def step (st : CKAState SendState RecvState Msg Key) :
    ProbComp (Option (CKAState SendState RecvState Msg Key) × CKAEpochRecord Msg Key) := do
  let (nextRecv, msg, sKey) ← cka.send st.senderState
  match cka.receive st.receiverState msg with
  | none => return (none, ⟨st.epoch, msg, sKey, none⟩)
  | some (nextSend, rKey) =>
    return (some ⟨nextSend, nextRecv, st.epoch + 1⟩, ⟨st.epoch, msg, sKey, some rKey⟩)

/-- Run `numEpochs` alternating CKA epochs from `st`, halting early on rejection. -/
def runFrom : ℕ → CKAState SendState RecvState Msg Key →
    ProbComp (Option (CKAState SendState RecvState Msg Key) × List (CKAEpochRecord Msg Key))
  | 0, st => pure (some st, [])
  | k + 1, st => do
    let (nextOpt, rec) ← cka.step st
    match nextOpt with
    | none => return (none, [rec])
    | some nextSt =>
      let (finalOpt, rest) ← runFrom k nextSt
      return (finalOpt, rec :: rest)

/-- Run `numEpochs` alternating CKA epochs from freshly initialized states. -/
def runEpochs (numEpochs : ℕ) :
    ProbComp (Option (CKAState SendState RecvState Msg Key) × List (CKAEpochRecord Msg Key)) := do
  let (s0, r0) ← cka.init
  cka.runFrom numEpochs ⟨s0, r0, 0⟩

/-- A `CKA` is correct if across any number of epochs every receiver step accepts and recovers
the sender's exact epoch key. -/
@[expose] def Correct : Prop :=
  ∀ numEpochs finalOpt records,
    (finalOpt, records) ∈ (ProbComp.eval (cka.runEpochs numEpochs)).support →
      finalOpt.isSome = true ∧ records.length = numEpochs ∧
      ∀ rec ∈ records, rec.receiverKey = some rec.senderKey

/-- Running zero CKA epochs leaves the state unchanged with an empty record list. -/
@[simp, scoped grind =]
theorem runFrom_zero (st : CKAState SendState RecvState Msg Key) :
    cka.runFrom 0 st = pure (some st, []) := by rfl

end CKA

/-! ### KEM-Based Continuous Key Agreement -/

/-- Sender-role state of `kemCKA`: holds only the peer's current public key (no secret key). -/
structure KEMSendState (PK : Type) where
  /-- Peer's current KEM public key used to encapsulate the next epoch key. -/
  peerPublicKey : PK

/-- Receiver-role state of `kemCKA`: holds the party's current KEM secret key. -/
structure KEMRecvState (SK : Type) where
  /-- Own current KEM secret key used to decapsulate the incoming epoch key. -/
  ownSecretKey : SK

/-- Public ratchet message transmitted during one epoch of `kemCKA`. -/
structure KEMCKAMsg (PK CT : Type) where
  /-- KEM ciphertext encapsulating the current epoch key under the peer's public key. -/
  ciphertext : CT
  /-- Fresh KEM public key advertised by the sender for the peer's next epoch. -/
  nextPublicKey : PK

/-- Alternating `CKA` built from any `E : KEM PK SK CT K`. Receiving decapsulates and erases
`ownSecretKey` by transitioning to `KEMSendState`. -/
def kemCKA {PK SK CT K : Type} (E : KEM PK SK CT K) :
    CKA (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K where
  init := do
    let (pk, sk) ← E.keyGen
    return (⟨pk⟩, ⟨sk⟩)
  send st := do
    let (ct, key) ← E.encaps st.peerPublicKey
    let (nextPK, nextSK) ← E.keyGen
    return (⟨nextSK⟩, ⟨ct, nextPK⟩, key)
  receive st msg :=
    (E.decaps st.ownSecretKey msg.ciphertext).map fun key => (⟨msg.nextPublicKey⟩, key)

private theorem kemCKA_runFrom_correct {PK SK CT K : Type} {E : KEM PK SK CT K} (hE : E.Correct) :
    ∀ numEpochs (st : CKAState (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K),
      (st.senderState.peerPublicKey, st.receiverState.ownSecretKey) ∈
        (ProbComp.eval E.keyGen).support →
      ∀ finalOpt records,
        (finalOpt, records) ∈ (ProbComp.eval ((kemCKA E).runFrom numEpochs st)).support →
          finalOpt.isSome = true ∧ records.length = numEpochs ∧
          ∀ rec ∈ records, rec.receiverKey = some rec.senderKey
  | 0, _, _, _, _, hmem => by
    supp_cases hmem [CKA.runFrom_zero]
    exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | k + 1, _, hsync, finalOpt, _, hmem => by
    supp_cases hmem [CKA.runFrom, CKA.step, kemCKA] with
      ⟨⟨nextOpt, rec⟩, ⟨_, ⟨⟨ct, key⟩, hct, ⟨nextPK, nextSK⟩, hnext, rfl⟩, hmatch⟩, hrest⟩
    rw [hE _ hsync _ hct] at hmatch
    supp_cases hmatch [Option.map_some]
    supp_cases hrest with ⟨⟨_, rest⟩, hrun, rfl, rfl⟩
    obtain ⟨hsome, hlen, hrecs⟩ := kemCKA_runFrom_correct hE k _ hnext finalOpt rest hrun
    exact ⟨hsome, by simp [hlen], fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ rfl) (hrecs r)⟩

/-- **Multi-epoch `kemCKA` correctness**: for any correct KEM `E`, `kemCKA E` agrees on every
epoch key across any number of alternating epochs. -/
theorem kemCKA_correct {PK SK CT K : Type} {E : KEM PK SK CT K} (hE : E.Correct) :
    (kemCKA E).Correct := by
  intro numEpochs finalOpt records hmem
  supp_cases hmem [CKA.runEpochs, kemCKA] with ⟨⟨s0, r0⟩, ⟨⟨pk, sk⟩, hks, hsr⟩, hrun⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsr
  exact kemCKA_runFrom_correct hE numEpochs _ hks finalOpt records hrun

/-! ### Double Ratchet Syntax and Execution -/

/-- Output bundle of one root-KDF evaluation: next root key and initial symmetric chain key for
the new epoch (message keys are derived by stepping `chainKDF`). -/
structure RootKDFOutput (RootKey ChainKey : Type) where
  /-- Next asymmetric epoch's root key. -/
  nextRootKey : RootKey
  /-- Initial symmetric chain key seeding the epoch's symmetric chain ratchet. -/
  initEpochChainKey : ChainKey

/-- A Double Ratchet messaging scheme (after [AlwenCorettiDodis2019]) combining an alternating
`CKA`, independent initial root/chain key samplers, a root-key derivation `rootKDF`, and a
symmetric chain ratchet `chainKDF`. -/
structure DoubleRatchetScheme (SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type)
    where
  /-- Underlying alternating Continuous Key Agreement primitive. -/
  cka : CKA SendState RecvState CKAMsg CKAKey
  /-- Sampler for the initial shared root key. -/
  initRootKey : ProbComp RootKey
  /-- Sampler for the initial shared symmetric chain key (independent of `initRootKey`). -/
  initChainKey : ProbComp ChainKey
  /-- Root-chain KDF mapping `(rootKey, ckaKey)` to `(nextRootKey, initEpochChainKey)`. -/
  rootKDF : RootKey → CKAKey → RootKDFOutput RootKey ChainKey
  /-- Symmetric chain KDF advancing `chainKey` to `(nextChainKey, msgKey)`. -/
  chainKDF : ChainKey → ChainKey × MsgKey

/-- Local Double Ratchet state held by one participant at a given epoch and message index. -/
structure DoubleRatchetState (CKAState RootKey ChainKey : Type) where
  /-- Current asymmetric CKA state. -/
  ckaState : CKAState
  /-- Current root key. -/
  rootKey : RootKey
  /-- Current symmetric chain key. -/
  chainKey : ChainKey
  /-- Current asymmetric ratchet epoch index. -/
  epoch : ℕ
  /-- Number of symmetric chain steps taken in the current epoch. -/
  msgIndex : ℕ

/-- Record of one asymmetric Double Ratchet epoch execution. -/
structure EpochRecord (CKAMsg RootKey ChainKey MsgKey : Type) where
  /-- Zero-based epoch index. -/
  epoch : ℕ
  /-- Public CKA ratchet message sent during this epoch. -/
  ratchetMsg : CKAMsg
  /-- Root key derived by the sender after this epoch. -/
  senderRootKey : RootKey
  /-- Chain key derived by the sender after this epoch. -/
  senderChainKey : ChainKey
  /-- Epoch message key derived by the sender. -/
  senderMsgKey : MsgKey
  /-- Root key derived by the receiver, or `none` if CKA rejected. -/
  receiverRootKey : Option RootKey
  /-- Chain key derived by the receiver, or `none` if CKA rejected. -/
  receiverChainKey : Option ChainKey
  /-- Epoch message key derived by the receiver, or `none` if CKA rejected. -/
  receiverMsgKey : Option MsgKey

/-- Transcript of a multi-epoch Double Ratchet execution. -/
structure RatchetTranscript (CKAMsg RootKey ChainKey MsgKey : Type) where
  /-- Chronological list of epoch records. -/
  records : List (EpochRecord CKAMsg RootKey ChainKey MsgKey)
  /-- Final completed epoch count. -/
  finalEpoch : ℕ

namespace DoubleRatchetScheme

variable {SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type}
variable (S : DoubleRatchetScheme SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey)

section SymmetricChain

variable {CSt : Type}

/-- Advance one symmetric chain ratchet step, deriving a message key and incrementing `msgIndex`. -/
@[expose] def symmetricStep (st : DoubleRatchetState CSt RootKey ChainKey) :
    DoubleRatchetState CSt RootKey ChainKey × MsgKey :=
  let stepOut := S.chainKDF st.chainKey
  (⟨st.ckaState, st.rootKey, stepOut.1, st.epoch, st.msgIndex + 1⟩, stepOut.2)

/-- Advance `k` symmetric chain steps, returning the updated state and `k` derived message keys. -/
@[expose] def symmetricChain : ℕ → DoubleRatchetState CSt RootKey ChainKey →
    DoubleRatchetState CSt RootKey ChainKey × List MsgKey
  | 0, st => (st, [])
  | k + 1, st =>
    let step1 := S.symmetricStep st
    let rest := symmetricChain k step1.1
    (rest.1, step1.2 :: rest.2)

/-- Zero symmetric chain steps leave the state unchanged with no message keys. -/
@[simp, scoped grind =]
theorem symmetricChain_zero (st : DoubleRatchetState CSt RootKey ChainKey) :
    S.symmetricChain 0 st = (st, []) := by rfl

/-- Advancing `k` symmetric chain steps yields exactly `k` message keys. -/
@[simp, scoped grind =]
theorem length_symmetricChain (k : ℕ) (st : DoubleRatchetState CSt RootKey ChainKey) :
    (S.symmetricChain k st).2.length = k := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [symmetricChain, List.length_cons, ih]

/-- Advancing `k` symmetric chain steps increments `msgIndex` by `k`. -/
@[simp, scoped grind =]
theorem msgIndex_symmetricChain (k : ℕ) (st : DoubleRatchetState CSt RootKey ChainKey) :
    (S.symmetricChain k st).1.msgIndex = st.msgIndex + k := by
  induction k generalizing st with
  | zero => simp [symmetricChain]
  | succ k ih =>
    simp only [symmetricChain, symmetricStep, ih]
    omega

end SymmetricChain

/-- **Symmetric chain consistency**: two parties holding the same `chainKey` derive identical
message-key sequences of any length `k`, and end with equal chain keys. -/
theorem symmetricChain_agree {CSt₁ CSt₂ : Type} (k : ℕ)
    (st₁ : DoubleRatchetState CSt₁ RootKey ChainKey)
    (st₂ : DoubleRatchetState CSt₂ RootKey ChainKey) (hck : st₁.chainKey = st₂.chainKey) :
    (S.symmetricChain k st₁).2 = (S.symmetricChain k st₂).2 ∧
      (S.symmetricChain k st₁).1.chainKey = (S.symmetricChain k st₂).1.chainKey := by
  induction k generalizing st₁ st₂ with
  | zero => exact ⟨rfl, hck⟩
  | succ k ih =>
    simp only [symmetricChain, symmetricStep, hck]
    have hstep := ih ⟨st₁.ckaState, st₁.rootKey, (S.chainKDF st₂.chainKey).1, st₁.epoch,
      st₁.msgIndex + 1⟩ ⟨st₂.ckaState, st₂.rootKey, (S.chainKDF st₂.chainKey).1, st₂.epoch,
      st₂.msgIndex + 1⟩ rfl
    exact ⟨congrArg _ hstep.1, hstep.2⟩

/-- Sample synchronized initial sender and receiver Double Ratchet states with independent
initial root and symmetric chain keys. -/
@[expose] def initStates :
    ProbComp (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) := do
  let (s0, r0) ← S.cka.init
  let rk0 ← S.initRootKey
  let ck0 ← S.initChainKey
  return (⟨s0, rk0, ck0, 0, 0⟩, ⟨r0, rk0, ck0, 0, 0⟩)

/-- Execute one asymmetric Double Ratchet epoch: advance `CKA`, derive `(nextRootKey,
initEpochChainKey)` via `rootKDF`, step `chainKDF` to obtain `(nextChainKey, msgKey)`, advance
`epoch` with `msgIndex := 1`, and swap sender/receiver roles. -/
@[expose] def asymmetricStep (senderSt : DoubleRatchetState SendState RootKey ChainKey)
    (receiverSt : DoubleRatchetState RecvState RootKey ChainKey) :
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      EpochRecord CKAMsg RootKey ChainKey MsgKey) := do
  let (nextRecvCKA, msg, sCKAKey) ← S.cka.send senderSt.ckaState
  let sRoot := S.rootKDF senderSt.rootKey sCKAKey
  let (sNextCK, sMsgKey) := S.chainKDF sRoot.initEpochChainKey
  match S.cka.receive receiverSt.ckaState msg with
  | none => return (none, ⟨senderSt.epoch, msg, sRoot.nextRootKey, sNextCK,
      sMsgKey, none, none, none⟩)
  | some (nextSendCKA, rCKAKey) =>
    let rRoot := S.rootKDF receiverSt.rootKey rCKAKey
    let (rNextCK, rMsgKey) := S.chainKDF rRoot.initEpochChainKey
    return (some (⟨nextSendCKA, rRoot.nextRootKey, rNextCK, receiverSt.epoch + 1, 1⟩,
        ⟨nextRecvCKA, sRoot.nextRootKey, sNextCK, senderSt.epoch + 1, 1⟩),
      ⟨senderSt.epoch, msg, sRoot.nextRootKey, sNextCK, sMsgKey,
        some rRoot.nextRootKey, some rNextCK, some rMsgKey⟩)

/-- Run `numEpochs` alternating asymmetric Double Ratchet epochs from `(senderSt, receiverSt)`. -/
def runFrom : ℕ → DoubleRatchetState SendState RootKey ChainKey →
    DoubleRatchetState RecvState RootKey ChainKey →
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      RatchetTranscript CKAMsg RootKey ChainKey MsgKey)
  | 0, sSt, rSt => pure (some (sSt, rSt), ⟨[], sSt.epoch⟩)
  | k + 1, sSt, rSt => do
    let (nextOpt, rec) ← S.asymmetricStep sSt rSt
    match nextOpt with
    | none => return (none, ⟨[rec], sSt.epoch⟩)
    | some (nextS, nextR) =>
      let (finalOpt, tr) ← runFrom k nextS nextR
      return (finalOpt, ⟨rec :: tr.records, tr.finalEpoch⟩)

/-- Running zero asymmetric epochs leaves the states unchanged with an empty transcript. -/
@[simp, scoped grind =]
theorem runFrom_zero (sSt : DoubleRatchetState SendState RootKey ChainKey)
    (rSt : DoubleRatchetState RecvState RootKey ChainKey) :
    S.runFrom 0 sSt rSt = pure (some (sSt, rSt), ⟨[], sSt.epoch⟩) := by rfl

/-- Run `numEpochs` alternating asymmetric Double Ratchet epochs from freshly initialized
states. -/
def runEpochs (numEpochs : ℕ) :
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      RatchetTranscript CKAMsg RootKey ChainKey MsgKey) := do
  let (s0, r0) ← S.initStates
  S.runFrom numEpochs s0 r0

/-- A Double Ratchet scheme is correct if across any number of alternating epochs, no receiver
step rejects and every epoch record has agreeing sender and receiver keys. -/
@[expose] def Correct : Prop :=
  ∀ numEpochs finalOpt tr,
    (finalOpt, tr) ∈ (ProbComp.eval (S.runEpochs numEpochs)).support →
      finalOpt.isSome = true ∧ tr.records.length = numEpochs ∧ tr.finalEpoch = numEpochs ∧
      ∀ rec ∈ tr.records,
        rec.receiverRootKey = some rec.senderRootKey ∧
        rec.receiverChainKey = some rec.senderChainKey ∧
        rec.receiverMsgKey = some rec.senderMsgKey

private theorem runFrom_correct_of_ckaInv (Inv : SendState → RecvState → Prop)
    (hstep : ∀ s r, Inv s r → ∀ nextR msg key,
      (nextR, msg, key) ∈ (ProbComp.eval (S.cka.send s)).support →
        ∃ nextS, S.cka.receive r msg = some (nextS, key) ∧ Inv nextS nextR) :
    ∀ numEpochs sSt rSt, Inv sSt.ckaState rSt.ckaState →
      sSt.rootKey = rSt.rootKey → sSt.epoch = rSt.epoch →
      ∀ finalOpt tr,
        (finalOpt, tr) ∈ (ProbComp.eval (S.runFrom numEpochs sSt rSt)).support →
          finalOpt.isSome = true ∧ tr.records.length = numEpochs ∧
          tr.finalEpoch = sSt.epoch + numEpochs ∧
          ∀ rec ∈ tr.records,
            rec.receiverRootKey = some rec.senderRootKey ∧
            rec.receiverChainKey = some rec.senderChainKey ∧
            rec.receiverMsgKey = some rec.senderMsgKey
  | 0, _, _, _, _, _, _, _, hmem => by
    supp_cases hmem [runFrom_zero]
    exact ⟨rfl, rfl, by simp, fun _ h => nomatch h⟩
  | k + 1, _, _, hinv, hrk, hep, finalOpt, _, hmem => by
    supp_cases hmem [runFrom, asymmetricStep] with
      ⟨⟨nextOpt, rec⟩, ⟨⟨nextR, msg, key⟩, hsend, hmatch⟩, hrest⟩
    obtain ⟨nextS, hrecv, hinvNext⟩ := hstep _ _ hinv nextR msg key hsend
    rw [hrecv] at hmatch
    supp_cases hmatch
    supp_cases hrest with ⟨⟨_, trRest⟩, hrun, rfl, rfl⟩
    obtain ⟨hsome, hlen, hfin, hrecs⟩ :=
      runFrom_correct_of_ckaInv Inv hstep k _ _ hinvNext (by rw [hrk]) (by simp [hep]) finalOpt
        trRest hrun
    refine ⟨hsome, by simp [hlen], ?_, fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ by simp [hrk]) (hrecs r)⟩
    dsimp only at hfin ⊢
    omega

/-- Prove `DoubleRatchetScheme.Correct` from an invariant `Inv` on synchronized CKA states. -/
theorem correct_of_ckaInv (Inv : SendState → RecvState → Prop)
    (hinit : ∀ s r, (s, r) ∈ (ProbComp.eval S.cka.init).support → Inv s r)
    (hstep : ∀ s r, Inv s r → ∀ nextR msg key,
      (nextR, msg, key) ∈ (ProbComp.eval (S.cka.send s)).support →
        ∃ nextS, S.cka.receive r msg = some (nextS, key) ∧ Inv nextS nextR) :
    S.Correct := by
  intro numEpochs finalOpt tr hmem
  supp_cases hmem [runEpochs, initStates] with
    ⟨⟨s0, r0⟩, ⟨⟨s, r⟩, hsr, _, _, _, _, hinitEq⟩, hrun⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinitEq
  simpa using runFrom_correct_of_ckaInv S Inv hstep numEpochs _ _ (hinit s r hsr) rfl rfl
    finalOpt tr hrun

/-- Construct a `DoubleRatchetScheme` from a `KEM`, independent initial root/chain key samplers,
and explicit root/chain KDFs. -/
def ofKEM {PK SK CT K RootKey ChainKey MsgKey : Type} (E : KEM PK SK CT K)
    (initRootKey : ProbComp RootKey) (initChainKey : ProbComp ChainKey)
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    DoubleRatchetScheme (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K
      RootKey ChainKey MsgKey :=
  ⟨kemCKA E, initRootKey, initChainKey, rootKDF, chainKDF⟩

/-- **Multi-epoch KEM Double Ratchet correctness**: for any correct KEM `E`, the Double Ratchet
built from `kemCKA E` agrees on root, chain, and message keys across every epoch. -/
theorem ofKEM_correct {PK SK CT K RootKey ChainKey MsgKey : Type} {E : KEM PK SK CT K}
    (hE : E.Correct) (initRootKey : ProbComp RootKey) (initChainKey : ProbComp ChainKey)
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    (ofKEM E initRootKey initChainKey rootKDF chainKDF).Correct := by
  refine correct_of_ckaInv _ (fun s r => (s.peerPublicKey, r.ownSecretKey) ∈
    (ProbComp.eval E.keyGen).support) (fun s r hsr => ?_) (fun s r hinv nextR msg key hsend => ?_)
  · supp_cases hsr [ofKEM, kemCKA] with ⟨⟨pk, sk⟩, hks, rfl, rfl⟩
    exact hks
  · supp_cases hsend [ofKEM, kemCKA] with ⟨⟨ct, k⟩, hct, ⟨nextPK, nextSK⟩, hnext, rfl, rfl, rfl⟩
    exact ⟨⟨nextPK⟩, by simp [ofKEM, kemCKA, hE _ hinv _ hct], hnext⟩

end DoubleRatchetScheme

/-! ### Word-Level Double Ratchet, Views, Bridges, and Passive Security Steps -/

/-- Word-level root-KDF evaluation: extract a root PRK via `rootExtract rootKey ckaKey` and expand
`(nextRootKey, initEpochChainKey)` via domain-separated 2-bit tags on `expandKDF`. -/
@[expose] def wordRootKDF (rootExtract expandKDF : List Bool → List Bool → List Bool)
    (rootKey ckaKey : List Bool) : RootKDFOutput (List Bool) (List Bool) :=
  ⟨expandKDF (rootExtract rootKey ckaKey) [false, false],
   expandKDF (rootExtract rootKey ckaKey) [false, true]⟩

/-- Word-level symmetric chain-KDF step: advance `chainKey` to `(nextChainKey, msgKey)` via
domain-separated 2-bit tags on `chainKDF`. -/
@[expose] def wordChainKDF (chainKDF : List Bool → List Bool → List Bool)
    (chainKey : List Bool) : List Bool × List Bool :=
  (chainKDF chainKey [false, true], chainKDF chainKey [true, false])

/-- Word-level `DoubleRatchetScheme` at security parameter `n` built from `Encryption.wordKEM`,
independent `n`-bit initial `(rk₀, ck₀)` samplers (never querying `rk₀` outside `rootExtract`),
`wordRootKDF`, and `wordChainKDF`, matching `wordFSRealGame` and `wordPCSRealGame`. -/
@[expose] noncomputable def wordDoubleRatchet
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) (n : ℕ) :
    DoubleRatchetScheme (KEMSendState (List Bool)) (KEMRecvState (List Bool))
      (KEMCKAMsg (List Bool) (List Bool)) (List Bool) (List Bool) (List Bool) (List Bool) :=
  DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)
    (BitString.sampleList n)
    (BitString.sampleList n)
    (wordRootKDF rootExtract expandKDF)
    (wordChainKDF chainKDF)

/-- **Word-level Double Ratchet correctness**: `wordDoubleRatchet` satisfies full multi-epoch
`DoubleRatchetScheme.Correct` whenever `wordKEM keyGen encaps decaps n` is correct. -/
theorem wordDoubleRatchet_correct
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) (n : ℕ)
    (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    (wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n).Correct :=
  DoubleRatchetScheme.ofKEM_correct hKEM _ _ _ _

/-- Adversary view in the word-level Double Ratchet passive 1-epoch Forward Secrecy game. -/
structure WordFSView where
  /-- Epoch-`0` KEM public key. -/
  pk0 : List Bool
  /-- Epoch-`0` KEM ciphertext. -/
  ct0 : List Bool
  /-- Epoch-`1` KEM public key advertised in epoch `0`. -/
  pk1 : List Bool
  /-- Compromised epoch-`1` KEM secret key. -/
  sk1 : List Bool
  /-- Compromised epoch-`1` root key. -/
  rk1 : List Bool
  /-- Compromised epoch-`1` post-`chainKDF` symmetric chain key. -/
  ck1 : List Bool
  /-- Real or uniform challenge epoch-`0` `chainKDF`-derived message key. -/
  challengeKey : List Bool

/-- Encoding of `WordFSView` as the framed tuple of its fields. -/
enc_structure encWordFSView : WordFSView where
  pk0 : encBits, ct0 : encBits, pk1 : encBits, sk1 : encBits,
  rk1 : encBits, ck1 : encBits, challengeKey : encBits

/-- Typed adversary for the word-level Double Ratchet Forward Secrecy games. -/
abbrev WordFSAdversary : Type := ℕ → WordFSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `WordFSAdversary` on `(1ⁿ, view)`. -/
@[expose] def WordFSAdversary.IsPPT (A : WordFSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encWordFSView) encBool (fun p => A p.1 p.2)

/-- Adversary view in the word-level Double Ratchet passive 2-step (one round-trip) PCS healing
game, including both the post-healing root key `rk2` and post-`chainKDF` symmetric chain key
`ck2` alongside `challengeKey`. -/
structure WordPCSView where
  /-- Compromised initial KEM public key at step `0`. -/
  pk0 : List Bool
  /-- Compromised initial KEM secret key at step `0`. -/
  sk0 : List Bool
  /-- Compromised initial root key `rk₀`. -/
  rk0 : List Bool
  /-- Compromised independent initial symmetric chain key `ck₀`. -/
  ck0 : List Bool
  /-- Step-`0` KEM ciphertext (encapsulating under compromised `pk₀`). -/
  ct0 : List Bool
  /-- Uncorrupted step-`1` KEM public key generated during step `0`. -/
  pk1 : List Bool
  /-- Healing step-`1` KEM ciphertext (encapsulating under uncorrupted `pk₁`). -/
  ct1 : List Bool
  /-- Step-`2` KEM public key advertised in step `1`. -/
  pk2 : List Bool
  /-- Post-healing root key `rk₂` derived in step `1`. -/
  rk2 : List Bool
  /-- Post-healing post-`chainKDF` symmetric chain key `ck₂` after step `1`'s message derivation. -/
  ck2 : List Bool
  /-- Real or uniform challenge step-`1` `chainKDF`-derived message key `mk₁`. -/
  challengeKey : List Bool

/-- Encoding of `WordPCSView` as the framed tuple of its fields. -/
enc_structure encWordPCSView : WordPCSView where
  pk0 : encBits, sk0 : encBits, rk0 : encBits, ck0 : encBits, ct0 : encBits,
  pk1 : encBits, ct1 : encBits, pk2 : encBits, rk2 : encBits, ck2 : encBits, challengeKey : encBits

/-- Typed adversary for the word-level Double Ratchet 2-step (one round-trip) PCS healing games. -/
abbrev WordPCSAdversary : Type := ℕ → WordPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `WordPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def WordPCSAdversary.IsPPT (A : WordPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encWordPCSView) encBool (fun p => A p.1 p.2)

section WordLevel

variable (keyGen : ℕ → ProbComp (List Bool × List Bool))
variable (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
variable (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool)

/-- Word-level Forward Secrecy real game: runs one asymmetric + symmetric Double Ratchet epoch via
`wordRootKDF` and `wordChainKDF`, leaks epoch-`1` state `(pk₁, sk₁, rk₁, ck₁)` after erasing `rk₀`
and `initEpochChainKey`, and challenges epoch `0`'s real `chainKDF`-derived message key. -/
@[expose] noncomputable def wordFSRealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rootOut := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let (ck1, mk0) := wordChainKDF chainKDF rootOut.initEpochChainKey
  A n ⟨pk0, ct0, pk1, sk1, rootOut.nextRootKey, ck1, mk0⟩

/-- Word-level Forward Secrecy ideal game: replaces epoch `0`'s `chainKDF`-derived message key
with an independent uniform `n`-bit string. -/
@[expose] noncomputable def wordFSIdealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rootOut := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let (ck1, _) := wordChainKDF chainKDF rootOut.initEpochChainKey
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, ct0, pk1, sk1, rootOut.nextRootKey, ck1, mkIdeal⟩

/-- **Typed-to-word Forward Secrecy bridge**: whenever `wordKEM keyGen encaps decaps n` is
correct, running `wordDoubleRatchet`'s `initStates` and one `asymmetricStep` (exercising both
`wordRootKDF` and `wordChainKDF`) and presenting the epoch-`1` compromised state with epoch `0`'s
transcript and message key has the exact same law as `wordFSRealGame`. -/
theorem eval_wordFSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordFSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n
        let (s0, r0) ← S.initStates
        let (opt1, rec0) ← S.asymmetricStep s0 r0
        match opt1 with
        | none => return false
        | some (_, r1) =>
          A n ⟨s0.ckaState.peerPublicKey, rec0.ratchetMsg.ciphertext,
            rec0.ratchetMsg.nextPublicKey, r1.ckaState.ownSecretKey,
            r1.rootKey, r1.chainKey, rec0.senderMsgKey⟩) := by
  simp only [wordFSRealGame, wordDoubleRatchet, DoubleRatchetScheme.ofKEM,
    DoubleRatchetScheme.initStates, DoubleRatchetScheme.asymmetricStep, kemCKA, wordKEM,
    Prod.fst_swap, Prod.snd_swap, pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys0 hkeys0 => ?_
  refine congrArg _ (funext fun rk0 => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc0 henc0 => ?_
  have hencSwap : (enc0.2, enc0.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys0.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc0, henc0, rfl⟩
  have hdec : decaps n keys0.2 enc0.2 = some enc0.1 := hKEM keys0 hkeys0 (enc0.2, enc0.1) hencSwap
  simp only [hdec, Option.map_some, pmf_norm]

/-- Word-level 2-step (one round-trip) PCS real game: compromises full initial state
`(pk₀, sk₀, rk₀, ck₀)` (with `ck₀` sampled independently of `rk₀`), executes two `asymmetricStep`s
(step `0` encapsulates under `pk₀` and generates uncorrupted `(pk₁, sk₁)`; step `1` encapsulates
under `pk₁` and steps `wordRootKDF` and `wordChainKDF`), leaks post-healing `(rk₂, ck₂)`, and
challenges step `1`'s real `chainKDF`-derived message key `mk₁`. -/
@[expose] noncomputable def wordPCSRealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let ck0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (ckaKey1, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let root0 := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey ckaKey1
  let (ck2, mk1) := wordChainKDF chainKDF root1.initEpochChainKey
  A n ⟨pk0, sk0, rk0, ck0, ct0, pk1, ct1, pk2, root1.nextRootKey, ck2, mk1⟩

/-- Word-level 2-step (one round-trip) PCS ideal game: replaces step `1`'s `chainKDF`-derived
message key `mk₁` with an independent uniform `n`-bit string while still leaking `(rk₂, ck₂)`. -/
@[expose] noncomputable def wordPCSIdealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let ck0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (ckaKey1, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let root0 := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey ckaKey1
  let (ck2, _) := wordChainKDF chainKDF root1.initEpochChainKey
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, sk0, rk0, ck0, ct0, pk1, ct1, pk2, root1.nextRootKey, ck2, mkIdeal⟩

/-- **Typed-to-word 2-step (one round-trip) PCS bridge**: whenever
`wordKEM keyGen encaps decaps n` is correct, running `wordDoubleRatchet`'s `initStates` followed by
two `asymmetricStep`s (one ping-pong round-trip exercising both `wordRootKDF` and `wordChainKDF`)
and projecting the compromised initial state `(pk₀, sk₀, rk₀, ck₀)`, both ratchet messages, step
`1`'s updated root and chain keys `(rk₂, ck₂)`, and step `1`'s message key `mk₁` has the exact same
law as `wordPCSRealGame`. -/
theorem eval_wordPCSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordPCSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n
        let (s0, r0) ← S.initStates
        let (opt1, rec0) ← S.asymmetricStep s0 r0
        match opt1 with
        | none => return false
        | some (s1, r1) =>
          let (_, rec1) ← S.asymmetricStep s1 r1
          A n ⟨s0.ckaState.peerPublicKey, r0.ckaState.ownSecretKey, s0.rootKey, s0.chainKey,
            rec0.ratchetMsg.ciphertext, rec0.ratchetMsg.nextPublicKey,
            rec1.ratchetMsg.ciphertext, rec1.ratchetMsg.nextPublicKey,
            rec1.senderRootKey, rec1.senderChainKey, rec1.senderMsgKey⟩) := by
  simp only [wordPCSRealGame, wordDoubleRatchet, DoubleRatchetScheme.ofKEM,
    DoubleRatchetScheme.initStates, DoubleRatchetScheme.asymmetricStep, kemCKA, wordKEM,
    Prod.fst_swap, Prod.snd_swap, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys0 hkeys0 => ?_
  refine congrArg _ (funext fun rk0 => congrArg _ (funext fun ck0 => ?_))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc0 henc0 => ?_
  have henc0' : (enc0.2, enc0.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys0.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc0, henc0, rfl⟩
  have hdec0 : decaps n keys0.2 enc0.2 = some enc0.1 := hKEM keys0 hkeys0 (enc0.2, enc0.1) henc0'
  simp only [hdec0, Option.map_some, Prod.fst_swap, Prod.snd_swap, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys1 hkeys1 => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc1 henc1 => ?_
  have henc1' : (enc1.2, enc1.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys1.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc1, henc1, rfl⟩
  have hdec1 : decaps n keys1.2 enc1.2 = some enc1.1 := hKEM keys1 hkeys1 (enc1.2, enc1.1) henc1'
  simp only [hdec1, Option.map_some, pmf_norm]

private structure WordFSAux where
  pk0 : List Bool
  ct0 : List Bool
  pk1 : List Bool
  sk1 : List Bool

private enc_structure encWordFSAux : WordFSAux where
  pk0 : encBits, ct0 : encBits, pk1 : encBits, sk1 : encBits

private noncomputable def wordFSSampleQ (n : ℕ) : ProbComp (WordFSAux × List Bool) := do
  let (pk0, _) ← keyGen n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  return (⟨pk0, ct0, pk1, sk1⟩, ckaKey0)

private noncomputable def wordFSPost (useIdeal : Bool) (A : WordFSAdversary)
    (n : ℕ) (aux : WordFSAux) (prk0 : List Bool) : ProbComp Bool := do
  let rk1 := expandKDF prk0 [false, false]
  let ckInit0 := expandKDF prk0 [false, true]
  let (ck1, mk0) := wordChainKDF chainKDF ckInit0
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨aux.pk0, aux.ct0, aux.pk1, aux.sk1, rk1, ck1, mkIdeal⟩
  else
    A n ⟨aux.pk0, aux.ct0, aux.pk1, aux.sk1, rk1, ck1, mk0⟩

private noncomputable def wordFSGame (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp Bool :=
  if useIdeal then wordFSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n
  else wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n

private theorem eval_wordFSGame_eq_extractReal (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp.eval (wordFSGame keyGen encaps rootExtract expandKDF chainKDF useIdeal A n) =
      ProbComp.eval (do
        let p ← wordFSSampleQ keyGen encaps n
        let k ← BitString.sampleList n
        wordFSPost expandKDF chainKDF useIdeal A n p.1 (rootExtract k p.2)) := by
  cases useIdeal <;>
    (simp only [wordFSGame, wordFSRealGame, wordFSIdealGame, wordFSSampleQ, wordFSPost,
      wordRootKDF, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     pmf_swap)

private theorem negligible_expandAndChain_real_vs_ideal {expandKDF chainKDF}
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    (hchainKDF : PseudorandomFunctionOver (fun _ => 2) id chainKDF)
    {finish : ℕ → List Bool × List Bool → List Bool → ProbComp Bool}
    (hfinish : IsPPTOn (encProd encUnary (encProd (encProd encBits encBits) encBits)) encBool
      (fun p => finish p.1 p.2.1 p.2.2)) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (do
          let prk ← BitString.sampleList n
          let (ckNext, mkey) := wordChainKDF chainKDF (expandKDF prk [false, true])
          finish n (expandKDF prk [false, false], ckNext) mkey))
        (ProbComp.eval (do
          let prk ← BitString.sampleList n
          let (ckNext, _) := wordChainKDF chainKDF (expandKDF prk [false, true])
          let mkIdeal ← BitString.sampleList n
          finish n (expandKDF prk [false, false], ckNext) mkIdeal)) := by
  have _ := hexpandKDF.polyTime
  have _ := hchainKDF.polyTime
  let E0 (b : Bool) (_ : Unit) (n : ℕ) : PMF Bool :=
    ProbComp.eval (do
      let prk ← BitString.sampleList n
      let (ckNext, mkey) := wordChainKDF chainKDF (expandKDF prk [false, true])
      let chal ← cond b (BitString.sampleList n) (pure mkey)
      finish n (expandKDF prk [false, false], ckNext) chal)
  let E1 (b : Bool) (_ : Unit) (n : ℕ) : PMF Bool :=
    ProbComp.eval (do
      let ckInit ← BitString.sampleList n
      let rkNext ← BitString.sampleList n
      let (ckNext, mkey) := wordChainKDF chainKDF ckInit
      let chal ← cond b (BitString.sampleList n) (pure mkey)
      finish n (rkNext, ckNext) chal)
  let E2 (b : Bool) (_ : Unit) (n : ℕ) : PMF Bool :=
    ProbComp.eval (do
      let ckNext ← BitString.sampleList n
      let mkey ← BitString.sampleList n
      let rkNext ← BitString.sampleList n
      let chal ← cond b (BitString.sampleList n) (pure mkey)
      finish n (rkNext, ckNext) chal)
  have hstep (b : Bool) : Game.Indistinguishable (E0 b) (E2 b) (fun _ => True) := by
    have h01 : Game.Indistinguishable (E0 b) (E1 b) (fun _ => True) := fun _ _ =>
      (indistinguishable_twoTwoBitPRF_bind hexpandKDF [false, true] [false, false]
        rfl rfl (by decide)
        (post := fun n ckInit rkNext => do
          let (ckNext, mkey) := wordChainKDF chainKDF ckInit
          let chal ← cond b (BitString.sampleList n) (pure mkey)
          finish n (rkNext, ckNext) chal)
        (by cases b <;> realize_ppt [wordChainKDF, cond])).congr fun _ => rfl
    have h12 : Game.Indistinguishable (E1 b) (E2 b) (fun _ => True) := fun _ _ =>
      (indistinguishable_twoTwoBitPRF_bind hchainKDF [false, true] [true, false]
        rfl rfl (by decide)
        (post := fun n ckNext mkey => do
          let rkNext ← BitString.sampleList n
          let chal ← cond b (BitString.sampleList n) (pure mkey)
          finish n (rkNext, ckNext) chal)
        (by cases b <;> realize_ppt [cond])).congr fun _ => by
          simp only [E1, E2, wordChainKDF, pmf_norm]
    exact h01.trans h12
  have hmid : Game.Indistinguishable (E2 false) (E2 true) (fun _ => True) := fun _ _ =>
    negligible_zero.congr fun n => by
      have hEq : E2 false () n = E2 true () n := by
        simp only [E2, Bool.cond_false, Bool.cond_true, pmf_norm, BitString.eval_sampleList,
          PMF.bind_const]
        pmf_swap
      rw [hEq, Game.advantage_self]
  refine (((hstep false).trans hmid).trans (hstep true).symm () trivial).congr fun n => ?_
  simp only [E0, Bool.cond_false, Bool.cond_true, pmf_norm]

/-- **Intermediate Step: Passive 1-Epoch Double Ratchet Forward Secrecy**: falls short of full
adaptive active-adversary Double Ratchet security ([AlwenCorettiDodis2019]) because it models
passive compromise of epoch-`1` state `(pk₁, sk₁, rk₁, ck₁)` after a single honest asymmetric +
symmetric ratchet epoch against a uniform strict PPT `WordFSAdversary` (omitting AEAD, headers,
and out-of-order skipped-message keys). Under left-keyed `PseudorandomFunction rootExtract`
(requiring no KEM security for epoch `0` since the erased initial root key `rk₀` is uniform and
never queried outside `rootExtract`) and 2-bit-labeled PRFs `expandKDF`, `chainKDF`, epoch `0`'s
`chainKDF`-derived message key is indistinguishable from uniform. -/
theorem wordDoubleRatchet_passiveOneEpochFS_step {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hEncLen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (encaps n keys.1)).support, enc.1.length = n)
    (hrootExtract : PseudorandomFunction rootExtract)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    (hchainKDF : PseudorandomFunctionOver (fun _ => 2) id chainKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordFSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      WordFSAdversary.IsPPT := by
  have _ := hexpandKDF.polyTime
  have _ := hchainKDF.polyTime
  have hSampleQ : IsPPTOn encUnary (encProd encWordFSAux encBits)
      (wordFSSampleQ keyGen encaps) := by realize_ppt [wordFSSampleQ]
  have hQLen : ∀ n, ∀ p ∈ (ProbComp.eval (wordFSSampleQ keyGen encaps n)).support,
      p.2.length = n := fun n p hp => by
    supp_cases hp [wordFSSampleQ] with ⟨keys0, hkeys0, enc0, henc0, _, _, rfl⟩
    exact hEncLen n keys0 hkeys0 enc0 henc0
  let G0 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    ProbComp.eval (wordFSGame keyGen encaps rootExtract expandKDF chainKDF b A n)
  let G1 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    ProbComp.eval (do
      let prk ← BitString.sampleList n
      let p ← wordFSSampleQ keyGen encaps n
      wordFSPost expandKDF chainKDF b A n p.1 prk)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G1 b) WordFSAdversary.IsPPT :=
    fun A hA => by
      dsimp only [WordFSAdversary.IsPPT] at hA
      refine (negligible_singleQueryExtractPRF encWordFSAux hrootExtract hSampleQ
        (post := wordFSPost expandKDF chainKDF b A)
        (by cases b <;> realize_ppt [wordFSPost, wordChainKDF]) hQLen).congr fun n => by
          dsimp only [G0, G1]
          rw [eval_wordFSGame_eq_extractReal]
          simp only [pmf_norm, BitString.eval_sampleList, PMF.bind_comm (BitString.uniformList n)]
  have hmid : Game.Indistinguishable (G1 false) (G1 true) WordFSAdversary.IsPPT := fun A hA => by
    dsimp only [WordFSAdversary.IsPPT] at hA
    refine (negligible_expandAndChain_real_vs_ideal hexpandKDF hchainKDF
      (finish := fun n kc chal => do
        let p ← wordFSSampleQ keyGen encaps n
        A n ⟨p.1.pk0, p.1.ct0, p.1.pk1, p.1.sk1, kc.1, kc.2, chal⟩)
      (by realize_ppt)).congr fun n => ?_
    have hR : ProbComp.eval (do
          let prk ← BitString.sampleList n
          let (ckNext, _) := wordChainKDF chainKDF (expandKDF prk [false, true])
          let mkIdeal ← BitString.sampleList n
          let p ← wordFSSampleQ keyGen encaps n
          A n ⟨p.1.pk0, p.1.ct0, p.1.pk1, p.1.sk1, expandKDF prk [false, false], ckNext,
            mkIdeal⟩) = G1 true A n := by
      simp only [G1, wordFSPost, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
      pmf_swap
    dsimp only
    rw [hR]
    rfl
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-- Explicit KEM IND-CPA reduction for word-level passive 2-step (one round-trip) PCS healing. -/
noncomputable def wordPCSToKEMDistinguisher (useIdeal : Bool) (A : WordPCSAdversary) :
    Distinguisher := fun n challenge => do
  let pk1 := undelimit challenge
  let rest := dropDelimited challenge
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let ck0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk2, _) ← keyGen n
  let rk1 := (wordRootKDF rootExtract expandKDF rk0 ckaKey0).nextRootKey
  let root1 := wordRootKDF rootExtract expandKDF rk1 (undelimit rest)
  let (ck2, mk1) := wordChainKDF chainKDF root1.initEpochChainKey
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨pk0, sk0, rk0, ck0, ct0, pk1, dropDelimited rest, pk2, root1.nextRootKey, ck2, mkIdeal⟩
  else
    A n ⟨pk0, sk0, rk0, ck0, ct0, pk1, dropDelimited rest, pk2, root1.nextRootKey, ck2, mk1⟩

/-- `wordPCSToKEMDistinguisher` is uniform strict PPT whenever `keyGen`, `encaps`, `rootExtract`,
`expandKDF`, `chainKDF`, and `A` are. -/
theorem isPPT_wordPCSToKEMDistinguisher {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF
      useIdeal A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordPCSToKEMDistinguisher, wordRootKDF, wordChainKDF]

private structure WordPCSAux where
  pk0 : List Bool
  sk0 : List Bool
  rk0 : List Bool
  ck0 : List Bool
  ct0 : List Bool
  pk1 : List Bool
  ct1 : List Bool
  pk2 : List Bool

private enc_structure encWordPCSAux : WordPCSAux where
  pk0 : encBits, sk0 : encBits, rk0 : encBits, ck0 : encBits, ct0 : encBits,
  pk1 : encBits, ct1 : encBits, pk2 : encBits

private noncomputable def wordPCSSampleQ (n : ℕ) : ProbComp (WordPCSAux × List Bool) := do
  let keys1 ← keyGen n
  let enc1 ← encaps n keys1.1
  let keys0 ← keyGen n
  let rk0 ← BitString.sampleList n
  let enc0 ← encaps n keys0.1
  let keys2 ← keyGen n
  let ck0 ← BitString.sampleList n
  let rk1 := (wordRootKDF rootExtract expandKDF rk0 enc0.1).nextRootKey
  return (⟨keys0.1, keys0.2, rk0, ck0, enc0.2, keys1.1, enc1.2, keys2.1⟩, rk1)

private noncomputable def wordPCSExtractPost (useIdeal : Bool) (A : WordPCSAdversary)
    (n : ℕ) (aux : WordPCSAux) (prk1 : List Bool) : ProbComp Bool := do
  let rk2 := expandKDF prk1 [false, false]
  let ckInit1 := expandKDF prk1 [false, true]
  let (ck2, mk1) := wordChainKDF chainKDF ckInit1
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨aux.pk0, aux.sk0, aux.rk0, aux.ck0, aux.ct0, aux.pk1, aux.ct1, aux.pk2, rk2, ck2, mkIdeal⟩
  else
    A n ⟨aux.pk0, aux.sk0, aux.rk0, aux.ck0, aux.ct0, aux.pk1, aux.ct1, aux.pk2, rk2, ck2, mk1⟩

private def kemKeyLenDistinguisher : Distinguisher :=
  fun n ch => pure ((undelimit (dropDelimited ch)).length == n)

private theorem isPPT_kemKeyLenDistinguisher : IsPPT encBool kemKeyLenDistinguisher := by
  realize_ppt [kemKeyLenDistinguisher]

private theorem negligible_kem_keyLength_ne
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA id keyGen encaps) :
    Negligible fun n =>
      Game.succProbability ((ProbComp.eval (keyGen n)).bind fun keys =>
        (ProbComp.eval (encaps n keys.1)).bind fun enc =>
          PMF.pure (decide (enc.1.length ≠ n))) := by
  refine (hkem kemKeyLenDistinguisher isPPT_kemKeyLenDistinguisher).congr fun n => ?_
  have hk : ((BitString.uniformList n).bind fun k => PMF.pure (k.length == n)) = PMF.pure true :=
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k hk => by
      simp [BitString.length_of_mem_support_uniformList hk]).trans (PMF.bind_const _ _)
  have hnot (k : ℕ) : (!(k == n)) = decide (k ≠ n) := by by_cases h : k = n <;> simp [h]
  dsimp only
  rw [show ProbComp.eval (kemIdealGame id keyGen encaps kemKeyLenDistinguisher n) = PMF.pure true by
      simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, kemKeyLenDistinguisher,
        encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append, id_eq, pmf_norm, BitString.eval_sampleList, hk,
        PMF.bind_const],
    Game.advantage_pure_true, ← Game.succProbability_not]
  simp only [kemRealGame, kemRealGameWith, kemKeyLenDistinguisher, encKEMChallenge, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm, PMF.pure_map,
    hnot]

private theorem negligible_wordPCSSampleQ_badLen {keyGen encaps rootExtract expandKDF}
    (hkem : KEMINDCPA id keyGen encaps)
    (hrootLen : ∀ k q, q.length = k.length → (Function.swap rootExtract k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length) :
    Negligible fun n =>
      Game.succProbability
        ((ProbComp.eval (wordPCSSampleQ keyGen encaps rootExtract expandKDF n)).bind fun p =>
          PMF.pure (decide (p.2.length ≠ n))) := by
  refine negligible_of_le (negligible_kem_keyLength_ne hkem) fun n =>
    ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_
  simp only [wordPCSSampleQ, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
    Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun keys0 _ => ?_
  rw [PMF.bind_comm (BitString.uniformList n)]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun enc0 _ =>
    Probability.PMF.bind_apply_le_on_support _ fun rk0 hrk0 =>
      Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
        Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
  by_cases hcka : enc0.1.length = n
  · have hprk : (rootExtract rk0 enc0.1).length = n := by
      simpa only [Function.swap, hcka] using hrootLen enc0.1 rk0
        ((BitString.length_of_mem_support_uniformList hrk0).trans hcka.symm)
    simp [wordRootKDF, hexpandLen (rootExtract rk0 enc0.1) [false, false] rfl, hprk]
  · exact (PMF.coe_le_one _ true).trans_eq (by simp [hcka])

private noncomputable def wordPCSGame (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp Bool :=
  if useIdeal then wordPCSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n
  else wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n

private theorem eval_kemRealGame_wordPCSToKEM (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemRealGame keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF useIdeal A) n) =
      ProbComp.eval (wordPCSGame keyGen encaps rootExtract expandKDF chainKDF useIdeal A n) := by
  cases useIdeal <;>
    (simp only [kemRealGame, kemRealGameWith, wordPCSToKEMDistinguisher, wordPCSGame,
      wordPCSRealGame, wordPCSIdealGame, encKEMChallenge, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte]
     pmf_swap)

private theorem eval_kemIdealGame_wordPCSToKEM_eq_extractReal
    (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemIdealGame id keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF useIdeal A) n) =
      ProbComp.eval (do
        let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
        let k ← BitString.sampleList n
        wordPCSExtractPost expandKDF chainKDF useIdeal A n p.1
          (Function.swap rootExtract k p.2)) := by
  cases useIdeal <;>
    (simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, wordPCSToKEMDistinguisher,
      wordPCSSampleQ, wordPCSExtractPost, wordRootKDF, Function.swap, encKEMChallenge,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      id_eq, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
     pmf_swap)

/-- **Intermediate Step: Passive 2-Step (One Round-Trip) Double Ratchet PCS Healing**: falls short
of full adaptive active-adversary Double Ratchet security ([AlwenCorettiDodis2019]) because it
models passive compromise of initial state `(pk₀, sk₀, rk₀, ck₀)` followed by one honest two-step
ping-pong round-trip (uncorrupted key generation `(pk₁, sk₁)` in step `0` while `mk₀` remains
compromised via `(sk₀, rk₀)`, then healing encapsulation to `pk₁` in step `1`) against a uniform
strict PPT `WordPCSAdversary` (omitting AEAD, headers, and skipped-message keys). Under
`Encryption.KEMINDCPA`, right-keyed `PseudorandomFunction (Function.swap rootExtract)`, and
2-bit-labeled PRFs `expandKDF`, `chainKDF`, step `1`'s `chainKDF`-derived message key `mk₁` is
indistinguishable from uniform even given both the post-healing root key `rk₂` and updated chain
key `ck₂`. -/
theorem wordDoubleRatchet_passiveOneEpochPCS_step {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (hrootExtractR : PseudorandomFunction (Function.swap rootExtract))
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    (hchainKDF : PseudorandomFunctionOver (fun _ => 2) id chainKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      WordPCSAdversary.IsPPT := by
  have _ := hexpandKDF.polyTime
  have _ := hchainKDF.polyTime
  have hExtPoly := polyTime_of_swapPRF hrootExtractR.polyTime
  have hSampleQ : IsPPTOn encUnary (encProd encWordPCSAux encBits)
      (wordPCSSampleQ keyGen encaps rootExtract expandKDF) := by
    realize_ppt [wordPCSSampleQ, wordRootKDF]
  have hBadLen := negligible_wordPCSSampleQ_badLen hkem
    (fun k q hq => by simpa only [id_eq] using hrootExtractR.length_eq k q hq) hexpandKDF.length_eq
  let G0 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    ProbComp.eval (wordPCSGame keyGen encaps rootExtract expandKDF chainKDF b A n)
  let G1 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    ProbComp.eval (kemIdealGame id keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF b A) n)
  let G2 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    ProbComp.eval (do
      let prk1 ← BitString.sampleList n
      let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
      wordPCSExtractPost expandKDF chainKDF b A n p.1 prk1)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G2 b) WordPCSAdversary.IsPPT := by
    have h1 : Game.Indistinguishable (G0 b) (G1 b) WordPCSAdversary.IsPPT := fun A hA =>
      (hkem _ (isPPT_wordPCSToKEMDistinguisher hkeyGen hencaps hExtPoly hexpandKDF.polyTime
        hchainKDF.polyTime b hA)).congr fun n => by
          simp only [G0, G1, eval_kemRealGame_wordPCSToKEM]
    have h2 : Game.Indistinguishable (G1 b) (G2 b) WordPCSAdversary.IsPPT := fun A hA => by
      dsimp only [WordPCSAdversary.IsPPT] at hA
      refine (negligible_singleQueryExtractPRF_of_badLen encWordPCSAux
        (post := wordPCSExtractPost expandKDF chainKDF b A) hrootExtractR hSampleQ
        (by cases b <;> realize_ppt [wordPCSExtractPost, wordChainKDF]) hBadLen).congr fun n => by
          dsimp only [G1, G2]
          rw [eval_kemIdealGame_wordPCSToKEM_eq_extractReal]
          simp only [pmf_norm, BitString.eval_sampleList, PMF.bind_comm (BitString.uniformList n)]
    exact h1.trans h2
  have hmid : Game.Indistinguishable (G2 false) (G2 true) WordPCSAdversary.IsPPT := fun A hA => by
    dsimp only [WordPCSAdversary.IsPPT] at hA
    refine (negligible_expandAndChain_real_vs_ideal hexpandKDF hchainKDF
      (finish := fun n kc chal => do
        let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
        A n ⟨p.1.pk0, p.1.sk0, p.1.rk0, p.1.ck0, p.1.ct0, p.1.pk1, p.1.ct1, p.1.pk2, kc.1, kc.2,
          chal⟩)
      (by realize_ppt)).congr fun n => ?_
    have hR : ProbComp.eval (do
          let prk1 ← BitString.sampleList n
          let (ckNext, _) := wordChainKDF chainKDF (expandKDF prk1 [false, true])
          let mkIdeal ← BitString.sampleList n
          let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
          A n ⟨p.1.pk0, p.1.sk0, p.1.rk0, p.1.ck0, p.1.ct0, p.1.pk1, p.1.ct1, p.1.pk2,
            expandKDF prk1 [false, false], ckNext, mkIdeal⟩) = G2 true A n := by
      simp only [G2, wordPCSExtractPost, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
      pmf_swap
    dsimp only
    rw [hR]
    rfl
  exact ((hstep false).trans hmid).trans (hstep true).symm

end WordLevel

/-! ### Typed 2-Step (One Round-Trip) PCS Key-Recovery Experiment -/

/-- Adversary leakage in the 2-step (one round-trip) PCS key-recovery experiment (without the
challenge key). -/
structure PCSLeakage (SendState RecvState CKAMsg RootKey ChainKey : Type) where
  /-- Compromised initial sender state at step `0`. -/
  leakedSenderState : DoubleRatchetState SendState RootKey ChainKey
  /-- Compromised initial receiver state at step `0`. -/
  leakedReceiverState : DoubleRatchetState RecvState RootKey ChainKey
  /-- Public CKA ratchet message from compromised step `0`. -/
  epochZeroMsg : CKAMsg
  /-- Public CKA ratchet message from healing step `1`. -/
  epochOneMsg : CKAMsg

/-- 2-step (one round-trip) PCS key-recovery experiment: attacker wins iff its output equals step
`1`'s healed message key. -/
def pcsKeyRecoveryExperiment {SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type}
    [DecidableEq MsgKey]
    (S : DoubleRatchetScheme SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey)
    (A : PCSLeakage SendState RecvState CKAMsg RootKey ChainKey → ProbComp MsgKey) :
    Experiment := do
  let (s0, r0) ← S.initStates
  let (opt1, rec0) ← S.asymmetricStep s0 r0
  match opt1 with
  | none => return false
  | some (s1, r1) =>
    let (_, rec1) ← S.asymmetricStep s1 r1
    let guess ← A ⟨s0, r0, rec0.ratchetMsg, rec1.ratchetMsg⟩
    return decide (guess = rec1.senderMsgKey)

/-! ### Checked Non-Vacuity and Negative Attack Witnesses -/

private noncomputable def otpKEM (n : ℕ) :
    KEM (BitString n) (BitString n) (BitString n) (BitString n) where
  keyGen := do
    let pad ← ProbComp.uniform (BitString n)
    return (pad, pad)
  encaps pk := do
    let key ← ProbComp.uniform (BitString n)
    return (fun i => pk i ^^ key i, key)
  decaps sk ct := some (fun i => sk i ^^ ct i)

private example (n : ℕ) : (otpKEM n).Correct := by
  intro ⟨pk, sk⟩ hks ⟨ct, key⟩ hck
  supp_cases hks [otpKEM]
  supp_cases hck [otpKEM]
  simp only [otpKEM, Option.some.injEq]
  exact funext fun i => by cases sk i <;> cases key i <;> rfl

private def idealExpandWitnessKDF (seed tag : List Bool) : List Bool :=
  if tag = [false, true] then seed else []

private def idealChainWitnessKDF (seed tag : List Bool) : List Bool :=
  if tag = [true, false] then seed else []

-- Non-vacuity witness for `wordFSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : WordFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n))
      (ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n)) = 0 := by
  suffices ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n) =
      ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n) by
    rw [this, Game.advantage_self]
  simp only [wordFSRealGame, wordFSIdealGame, wordRootKDF, wordChainKDF, idealExpandWitnessKDF,
    idealChainWitnessKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [true, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  pmf_swap

-- Non-vacuity witness for `wordPCSRealGame` (with `rk2` and independent `ck0` in `WordPCSView`):
-- exact `Game.advantage = 0` for all adversaries.
private example (A : WordPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n))
      (ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n)) = 0 := by
  suffices ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n) =
      ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n) by
    rw [this, Game.advantage_self]
  simp only [wordPCSRealGame, wordPCSIdealGame, wordRootKDF, wordChainKDF, idealWordEncaps,
    idealExpandWitnessKDF, idealChainWitnessKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [true, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  pmf_swap

-- Positive witness: because `ck0` is sampled independently of `rk0` in `wordDoubleRatchet`,
-- even under `brokenStaticKeyGen` and `brokenStaticEncaps` (where `ckaKey0 = 0^n`), `ck0` collides
-- with post-ratchet `ck1` with probability only `(2 ^ n)⁻¹` (rather than `1`) for any length-`n`
-- KDFs.
private example (n : ℕ) (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool)
    (hrootLen : ∀ k q, q.length = k.length → (rootExtract k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hchainLen : ∀ k q, q.length = 2 → (chainKDF k q).length = k.length) :
    let S := wordDoubleRatchet brokenStaticKeyGen brokenStaticEncaps
      (fun m _ _ => some (List.replicate m false)) rootExtract expandKDF chainKDF n
    let collideExp : Experiment := do
      let (s0, r0) ← S.initStates
      let (_, rec0) ← S.asymmetricStep s0 r0
      return (s0.chainKey == rec0.senderChainKey)
    Game.succProbability (ProbComp.eval collideExp) = (2 ^ n : ℝ≥0)⁻¹ := by
  intro S collideExp
  have hck1Len (rk0 : List Bool) (hrk0 : rk0 ∈ (BitString.uniformList n).support) :
      ((wordChainKDF chainKDF (wordRootKDF rootExtract expandKDF rk0
        (List.replicate n false)).initEpochChainKey).1).length = n := by
    have h0 := BitString.length_of_mem_support_uniformList hrk0
    have h1 : (rootExtract rk0 (List.replicate n false)).length = n := by
      simpa [h0] using hrootLen rk0 (List.replicate n false) (by simp [h0])
    have h2 : (expandKDF (rootExtract rk0 (List.replicate n false)) [false, true]).length = n := by
      simpa [h1] using hexpandLen (rootExtract rk0 (List.replicate n false)) [false, true] rfl
    simpa [wordRootKDF, wordChainKDF, h2] using
      hchainLen (expandKDF (rootExtract rk0 (List.replicate n false)) [false, true]) [false, true]
        rfl
  have heq : ProbComp.eval collideExp =
      (BitString.uniformList n).bind fun rk0 =>
        (BitString.uniformList n).bind fun ck0 =>
          PMF.pure ((wordChainKDF chainKDF
            (wordRootKDF rootExtract expandKDF rk0
              (List.replicate n false)).initEpochChainKey).1 == ck0) := by
    simp only [collideExp, S, wordDoubleRatchet, DoubleRatchetScheme.ofKEM,
      DoubleRatchetScheme.initStates, DoubleRatchetScheme.asymmetricStep, kemCKA, wordKEM,
      brokenStaticKeyGen, brokenStaticEncaps, Prod.fst_swap, Prod.snd_swap, Option.map_some,
      pmf_norm, BitString.eval_sampleList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rk0 _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun ck0 _ => by
        rw [BEq.comm]
  rw [heq]
  exact Game.succProbability_bind_uniformList_beq (BitString.uniformList n) n _ hck1Len

private def staticCKA (n : ℕ) : CKA Unit Unit Unit (List Bool) :=
  ⟨pure ((), ()), fun _ => pure ((), (), List.replicate n false),
    fun _ _ => some ((), List.replicate n false)⟩

private noncomputable def staticDoubleRatchet (n : ℕ) :
    DoubleRatchetScheme Unit Unit Unit (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨staticCKA n, BitString.sampleList n, BitString.sampleList n, fun rk _ => ⟨rk, rk⟩,
    fun ck => (ck, ck)⟩

private example (n : ℕ) : (staticDoubleRatchet n).Correct := by
  refine DoubleRatchetScheme.correct_of_ckaInv _ (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ nextR msg key hsend => ?_)
  supp_cases hsend [staticDoubleRatchet, staticCKA]
  exact ⟨(), rfl, trivial⟩

private def staticPCSKeyRecoveryAttacker
    (leak : PCSLeakage Unit Unit Unit (List Bool) (List Bool)) : ProbComp (List Bool) :=
  pure leak.leakedSenderState.rootKey

-- Negative witness for `pcsKeyRecoveryExperiment`: static ratchet yields advantage 1.
private example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
        staticPCSKeyRecoveryAttacker))
      (PMF.pure false) = 1 := by
  suffices ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
      staticPCSKeyRecoveryAttacker) = PMF.pure true by
    rw [this, Game.advantage_pure_false, Game.succProbability]
    simp
  simp only [pcsKeyRecoveryExperiment, DoubleRatchetScheme.initStates,
    DoubleRatchetScheme.asymmetricStep, staticDoubleRatchet, staticCKA,
    staticPCSKeyRecoveryAttacker, pmf_norm, BitString.eval_sampleList, decide_true, PMF.bind_const]

private def brokenLeakKDF (seed _tag : List Bool) : List Bool := seed

private def brokenWordFSChainAttacker : WordFSAdversary := fun _ view =>
  pure (view.ck1 == view.challengeKey)

private theorem isPPT_brokenWordFSChainAttacker : brokenWordFSChainAttacker.IsPPT := by
  realize_ppt [WordFSAdversary.IsPPT, brokenWordFSChainAttacker]

-- Negative witness for `wordFSRealGame` / `wordFSIdealGame` when `chainKDF` fails to
-- domain-separate the updated chain key `ck1` from the message key `mk0`.
private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        brokenLeakKDF brokenLeakKDF A n))
      (fun A n => ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        brokenLeakKDF brokenLeakKDF A n))
      WordFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenWordFSChainAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ ht => BitString.length_of_mem_support_uniformList ht) (fun n => ?_) (fun n => ?_)
  · simp only [wordFSRealGame, wordRootKDF, wordChainKDF, brokenLeakKDF, brokenWordFSChainAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordFSIdealGame, wordRootKDF, wordChainKDF, brokenLeakKDF, brokenWordFSChainAttacker,
      idealWordKeyGen, idealWordEncaps, id_eq, pmf_norm, BitString.eval_sampleList, PMF.bind_const]

-- Negative witness for `rk2` in `WordPCSView`: when `expandKDF` fails to domain-separate
-- `nextRootKey` (`[false, false]`) from `initEpochChainKey` (`[false, true]`), leaking `rk2` in
-- `WordPCSView` lets a PPT attacker compute `mk1` even under `idealWordKeyGen` and
-- `idealWordEncaps`.
private def brokenWordPCSUnsepExpandAttacker
    (chainKDF : List Bool → List Bool → List Bool) : WordPCSAdversary := fun _ view =>
  pure ((wordChainKDF chainKDF view.rk2).2 == view.challengeKey)

private theorem isPPT_brokenWordPCSUnsepExpandAttacker
    {chainKDF : List Bool → List Bool → List Bool}
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    (brokenWordPCSUnsepExpandAttacker chainKDF).IsPPT := by
  realize_ppt [WordPCSAdversary.IsPPT, brokenWordPCSUnsepExpandAttacker, wordChainKDF]

private example {chainKDF : List Bool → List Bool → List Bool}
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainLen : ∀ key query, query.length = 2 → (chainKDF key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps
        (fun _ cka => cka) brokenLeakKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps
        (fun _ cka => cka) brokenLeakKDF chainKDF A n))
      WordPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenWordPCSUnsepExpandAttacker hchainKDF) BitString.uniformList
    (fun _ cka1 => chainKDF cka1 [true, false])
    (fun n cka1 h1 => by
      simpa [BitString.length_of_mem_support_uniformList h1] using
        hchainLen cka1 [true, false] rfl)
    (fun n => ?_) (fun n => ?_)
  · simp only [wordPCSRealGame, wordRootKDF, wordChainKDF, brokenLeakKDF,
      brokenWordPCSUnsepExpandAttacker, beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordPCSIdealGame, wordRootKDF, wordChainKDF, brokenLeakKDF,
      brokenWordPCSUnsepExpandAttacker, idealWordKeyGen, idealWordEncaps, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]

private def brokenWordPCSAttacker
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) : WordPCSAdversary :=
  fun n view =>
    let root0 := wordRootKDF rootExtract expandKDF view.rk0 (List.replicate n false)
    let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey (List.replicate n false)
    let (_, mk1) := wordChainKDF chainKDF root1.initEpochChainKey
    pure (mk1 == view.challengeKey)

private theorem isPPT_brokenWordPCSAttacker
    {rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool}
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    (brokenWordPCSAttacker rootExtract expandKDF chainKDF).IsPPT := by
  realize_ppt [WordPCSAdversary.IsPPT, brokenWordPCSAttacker, wordRootKDF, wordChainKDF]

-- Negative witness for `wordPCSRealGame` / `wordPCSIdealGame` under a static zero-entropy KEM.
private example {rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool}
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hrootLen : ∀ k q, q.length = k.length → (rootExtract k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainLen : ∀ key query, query.length = 2 → (chainKDF key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame brokenStaticKeyGen brokenStaticEncaps
        rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame brokenStaticKeyGen brokenStaticEncaps
        rootExtract expandKDF chainKDF A n))
      WordPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenWordPCSAttacker hrootExtract hexpandKDF hchainKDF) BitString.uniformList
    (fun n rk0 =>
      let root0 := wordRootKDF rootExtract expandKDF rk0 (List.replicate n false)
      let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey (List.replicate n false)
      (wordChainKDF chainKDF root1.initEpochChainKey).2)
    (fun n rk0 hrk0 => ?_) (fun n => ?_) (fun n => ?_)
  · have hlen0 : rk0.length = n := BitString.length_of_mem_support_uniformList hrk0
    let prk0 := rootExtract rk0 (List.replicate n false)
    have hprk0 : prk0.length = n := by
      simpa [prk0, hlen0] using hrootLen rk0 (List.replicate n false) (by simp [hlen0])
    let rk1 := expandKDF prk0 [false, false]
    have hrk1 : rk1.length = n := by
      simpa [rk1, hprk0] using hexpandLen prk0 [false, false] rfl
    let prk1 := rootExtract rk1 (List.replicate n false)
    have hprk1 : prk1.length = n := by
      simpa [prk1, hrk1] using hrootLen rk1 (List.replicate n false) (by simp [hrk1])
    let ck1 := expandKDF prk1 [false, true]
    have hck1 : ck1.length = n := by
      simpa [ck1, hprk1] using hexpandLen prk1 [false, true] rfl
    simpa [wordRootKDF, wordChainKDF, prk0, rk1, prk1, ck1, hck1] using
      hchainLen ck1 [true, false] rfl
  · simp only [wordPCSRealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordPCSIdealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      pmf_norm, BitString.eval_sampleList, PMF.bind_const]

end Cslib.Crypto.Protocols.Messaging.DoubleRatchet
