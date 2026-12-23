/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.CommonPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word-Level Encodings, Decoders, and Configuration for Commit-and-Prove IHAT

Provides the shared uniform strict-PPT word-level encoding, total-decoder, adversary-interface,
and protocol-configuration layer for `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT`,
reusing `Unlinkability.WordOpeningCommitment`, `Unlinkability.WordProverSystem`,
`MintPresent.blindComOfWord`, and `WordSignatureScheme`.

This module is designed as the common foundation for strict-PPT word-level certification of all
three Commit-and-Prove IHAT security theorems (`OMUF`, `ChallengeBinding`, and `Unlinkability`):

* **Word carriers (`wordIhatCarriersOf`, `wordIhatCarriers`, `wordIhatTypes`)**: instantiates
  `IhatCarriers` with bit-string words (`List Bool`) for every cryptographic payload (plus a
  parametric `Nullifier` carrier supporting fixed-length `BitString (nfLen n)` nullifiers for
  lazy-PRF reductions).
* **Bijective word encodings and total decoders**: `dec_structure` / `dec_inductive` encodings and
  decoders with `@[fun_prop]` certificates for `IhatComMsg`, `IhatTagTuple`, `IhatDeriveArg`,
  `IhatDerivePreimage`, `IhatIssueStmt`, `IhatIssueWit`, `IhatRedeemStmt`, `IhatRedeemWit`,
  `IhatIssueRequest`, `IhatIssueResponse`, `IhatRedeemRequest`, `IhatPendingToken`, `IhatToken`,
  `IhatRedeemAux`, `IhatSimToken`, `IhatZKStmt`, `IhatZKWit`, `IhatZKProof`, `IhatZKAux`,
  `SecretOpeningZKQuery`, `OpenedMsg`, `IHAT.RedeemParams`, `IHAT.OmufRedemption`,
  `IHAT.OmufOutput`, `WordIhatOmufQuery`, `WordIhatIssueRecord`, `WordIhatChalBindQuery`,
  `IHAT.ClientIssueReply`, `IHAT.ChalBindOutput`, `IHAT.ChalBindEntry`, `IHAT.UnlinkNormRecord`,
  `IHAT.UnlinkChalRecord`, and `IHAT.UnlinkQuery`.
* **Word protocol interfaces (`WordPresentationSystem`, `WordIhatConfig`, `WordIhatExtractors`)**:
  extends `Unlinkability.WordProverSystem` with polynomial-time `verify`, bundles the full
  word-level IHAT configuration with `.toTyped` (`IhatConfig wordIhatCarriers`) and
  `.toFixedNfTyped` (`IhatConfig (wordIhatCarriersOf (BitString (nfLen n)))`), and separates
  polynomial-time straight-line extractors (`WordIhatExtractors`) so extraction-failure
  reductions remain syntactically extractor-independent.
* **Reusable polynomial-time helpers**: certifies `Cslib.ForMathlib.List.findLastMatchIdx?`,
  `withinCap`, `IHAT.validAnchorSet`, `checkIhatRedeemRel`, `findBindingCollision`, and
  `decide (xs.Perm ys)` on bit-string lists.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.wordIhatCarriersOf`,
  `Cslib.Crypto.AnonymousToken.MintPresent.wordIhatCarriers`,
  `Cslib.Crypto.AnonymousToken.MintPresent.wordIhatTypes`: word-level IHAT carrier bundles.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatOmufQuery`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatIssueRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatChalBindQuery`: fixed-type word query and
  issuance-log records independent of anchor count `N`.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatOmufAdversary`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatChalBindAdversary`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatUnlinkAdversary`: word-level adaptive IHAT
  adversary interfaces and their `.toTyped` adapters.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatConfig`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatExtractors`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatSecretOpeningZKWordOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatSecretOpeningZKWordGame`: word-level IHAT
  configuration, straight-line extractors, and secret-opening ZK word oracle and game.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_findLastMatchIdxWithInput`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_findBindingCollision`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_checkIhatRedeemRel`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_decide_perm_bits`: reusable
  polynomial-time combinators for IHAT reduction certificates.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment WordProverSystem
  encSecWordTriple)

/-! ### 1. Word-level IHAT carrier bundles -/

/-- Word-level `IhatCarriers` with bit strings (`List Bool`) for all cryptographic payloads and a
configurable `Nullifier` carrier (`List Bool` for OMUF, or `BitString (nfLen n)` for finite-range
lazy-PRF reductions). -/
abbrev wordIhatCarriersOf (Nullifier : Type) : IhatCarriers where
  PK := List Bool
  SK := List Bool
  Context := List Bool
  Challenge := List Bool
  NfKey := List Bool
  Nullifier := Nullifier
  Com := List Bool
  Opening := List Bool
  Salt := List Bool
  Target := List Bool
  Sig := List Bool
  IssueProof := List Bool
  RedeemProof := List Bool

/-- Word-level `IhatCarriers` where every carrier (including `Nullifier`) is `List Bool`. -/
abbrev wordIhatCarriers : IhatCarriers := wordIhatCarriersOf (List Bool)

/-- `IHAT.Types` induced by `wordIhatCarriers`. -/
abbrev wordIhatTypes : IHAT.Types := ihatTypes wordIhatCarriers

/-! ### 2. Core IHAT record encodings and total decoders -/

section CoreEncodings

/-- Word encoding and total decoder for `IhatComMsg (List Bool) (List Bool)`. -/
dec_structure encIhatComMsg ihatComMsgDecoder : IhatComMsg (List Bool) (List Bool) where
  nfKey : Decoder.bits, ctxIss : Decoder.bits

attribute [fun_prop] encIhatComMsg_nfKey_polyTime encIhatComMsg_ctxIss_polyTime
  encIhatComMsg_mk_polyTime

/-- Word encoding and total decoder for `IhatTagTuple (List Bool) (List Bool) (List Bool)`. -/
dec_structure encIhatTagTuple ihatTagTupleDecoder :
    IhatTagTuple (List Bool) (List Bool) (List Bool) where
  c : Decoder.bits, salt : Decoder.bits, ctxIss : Decoder.bits

attribute [fun_prop] encIhatTagTuple_c_polyTime encIhatTagTuple_salt_polyTime
  encIhatTagTuple_ctxIss_polyTime encIhatTagTuple_mk_polyTime

/-- Word encoding and total decoder for `IhatDeriveArg (List Bool)` (binary `showIndex`). -/
dec_structure encIhatDeriveArg ihatDeriveArgDecoder : IhatDeriveArg (List Bool) where
  ctxRed : Decoder.bits, showIndex : Decoder.nat

attribute [fun_prop] encIhatDeriveArg_ctxRed_polyTime encIhatDeriveArg_showIndex_polyTime
  encIhatDeriveArg_mk_polyTime

/-- Word encoding and total decoder for `IhatDerivePreimage (List Bool) (List Bool)` (binary
`showIndex`). -/
dec_structure encIhatDerivePreimage ihatDerivePreimageDecoder :
    IhatDerivePreimage (List Bool) (List Bool) where
  nfKey : Decoder.bits, ctxRed : Decoder.bits, showIndex : Decoder.nat

attribute [fun_prop] encIhatDerivePreimage_nfKey_polyTime encIhatDerivePreimage_ctxRed_polyTime
  encIhatDerivePreimage_showIndex_polyTime encIhatDerivePreimage_mk_polyTime

/-- Word encoding and total decoder for `IhatIssueStmt (List Bool) (List Bool)`. -/
dec_structure encIhatIssueStmt ihatIssueStmtDecoder : IhatIssueStmt (List Bool) (List Bool) where
  ctxIss : Decoder.bits, c : Decoder.bits

attribute [fun_prop] encIhatIssueStmt_ctxIss_polyTime encIhatIssueStmt_c_polyTime
  encIhatIssueStmt_mk_polyTime

/-- Word encoding and total decoder for `IhatIssueWit (List Bool) (List Bool)`. -/
dec_structure encIhatIssueWit ihatIssueWitDecoder : IhatIssueWit (List Bool) (List Bool) where
  nfKey : Decoder.bits, r : Decoder.bits

attribute [fun_prop] encIhatIssueWit_nfKey_polyTime encIhatIssueWit_r_polyTime
  encIhatIssueWit_mk_polyTime

/-- Word encoding and total decoder for `IhatRedeemStmt` over bit strings (binary `maxShows`). -/
dec_structure encIhatRedeemStmt ihatRedeemStmtDecoder :
    IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  anchors : (Decoder.list Decoder.bits), ctxIss : Decoder.bits, ctxRed : Decoder.bits,
  chal : Decoder.bits, maxShows : Decoder.nat, nf : Decoder.bits

attribute [fun_prop] encIhatRedeemStmt_anchors_polyTime encIhatRedeemStmt_ctxIss_polyTime
  encIhatRedeemStmt_ctxRed_polyTime encIhatRedeemStmt_chal_polyTime
  encIhatRedeemStmt_maxShows_polyTime encIhatRedeemStmt_nf_polyTime encIhatRedeemStmt_mk_polyTime

/-- Word encoding and total decoder for `IhatRedeemWit` over bit strings (binary `anchorIdx` and
`showIndex`). -/
dec_structure encIhatRedeemWit ihatRedeemWitDecoder :
    IhatRedeemWit (List Bool) (List Bool) (List Bool) (List Bool) where
  anchorIdx : Decoder.nat, nfKey : Decoder.bits, r : Decoder.bits, salt : Decoder.bits,
  showIndex : Decoder.nat, sig : Decoder.bits

attribute [fun_prop] encIhatRedeemWit_anchorIdx_polyTime encIhatRedeemWit_nfKey_polyTime
  encIhatRedeemWit_r_polyTime encIhatRedeemWit_salt_polyTime encIhatRedeemWit_showIndex_polyTime
  encIhatRedeemWit_sig_polyTime encIhatRedeemWit_mk_polyTime

/-- Word encoding and total decoder for `IhatIssueRequest (List Bool) (List Bool)`. -/
dec_structure encIhatIssueRequest ihatIssueRequestDecoder :
    IhatIssueRequest (List Bool) (List Bool) where
  c : Decoder.bits, proof : Decoder.bits

attribute [fun_prop] encIhatIssueRequest_c_polyTime encIhatIssueRequest_proof_polyTime
  encIhatIssueRequest_mk_polyTime

/-- Word encoding and total decoder for `IhatIssueResponse (List Bool) (List Bool)`. -/
dec_structure encIhatIssueResponse ihatIssueResponseDecoder :
    IhatIssueResponse (List Bool) (List Bool) where
  salt : Decoder.bits, sig : Decoder.bits

attribute [fun_prop] encIhatIssueResponse_salt_polyTime encIhatIssueResponse_sig_polyTime
  encIhatIssueResponse_mk_polyTime

/-- Word encoding and total decoder for `IhatRedeemRequest (List Bool) (List Bool)`. -/
dec_structure encIhatRedeemRequest ihatRedeemRequestDecoder :
    IhatRedeemRequest (List Bool) (List Bool) where
  nf : Decoder.bits, proof : Decoder.bits

attribute [fun_prop] encIhatRedeemRequest_nf_polyTime encIhatRedeemRequest_proof_polyTime
  encIhatRedeemRequest_mk_polyTime

/-- Word encoding and total decoder for `IhatPendingToken (List Bool) (List Bool) (List Bool)`. -/
dec_structure encIhatPendingToken ihatPendingTokenDecoder :
    IhatPendingToken (List Bool) (List Bool) (List Bool) where
  nfKey : Decoder.bits, r : Decoder.bits, c : Decoder.bits

attribute [fun_prop] encIhatPendingToken_nfKey_polyTime encIhatPendingToken_r_polyTime
  encIhatPendingToken_c_polyTime encIhatPendingToken_mk_polyTime

/-- Word encoding and total decoder for
`IhatToken (List Bool) (List Bool) (List Bool) (List Bool)`. -/
dec_structure encIhatToken ihatTokenDecoder :
    IhatToken (List Bool) (List Bool) (List Bool) (List Bool) where
  nfKey : Decoder.bits, r : Decoder.bits, salt : Decoder.bits, sig : Decoder.bits

attribute [fun_prop] encIhatToken_nfKey_polyTime encIhatToken_r_polyTime
  encIhatToken_salt_polyTime encIhatToken_sig_polyTime encIhatToken_mk_polyTime

/-- Word encoding and total decoder for `IhatRedeemAux wordIhatCarriers`. -/
dec_structure encIhatRedeemAux ihatRedeemAuxDecoder : IhatRedeemAux wordIhatCarriers where
  anchorIdx : Decoder.nat, salt : Decoder.bits, showIndex : Decoder.nat, sig : Decoder.bits

attribute [fun_prop] encIhatRedeemAux_anchorIdx_polyTime encIhatRedeemAux_salt_polyTime
  encIhatRedeemAux_showIndex_polyTime encIhatRedeemAux_sig_polyTime encIhatRedeemAux_mk_polyTime

/-- Word encoding and total decoder for `IhatSimToken wordIhatCarriers`. -/
dec_structure encIhatSimToken ihatSimTokenDecoder : IhatSimToken wordIhatCarriers where
  cid : Decoder.nat, pk : Decoder.bits, ctxIss : Decoder.bits, nfKey : Decoder.bits,
  c : Decoder.bits, salt : Decoder.bits, sig : Decoder.bits

attribute [fun_prop] encIhatSimToken_cid_polyTime encIhatSimToken_pk_polyTime
  encIhatSimToken_ctxIss_polyTime encIhatSimToken_nfKey_polyTime encIhatSimToken_c_polyTime
  encIhatSimToken_salt_polyTime encIhatSimToken_sig_polyTime encIhatSimToken_mk_polyTime

/-- Word encoding and total decoder for
`OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)`. -/
dec_structure encIhatOpenedMsg ihatOpenedMsgDecoder :
    OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool) where
  msg : ihatComMsgDecoder, opening : Decoder.bits

attribute [fun_prop] encIhatOpenedMsg_msg_polyTime encIhatOpenedMsg_opening_polyTime
  encIhatOpenedMsg_mk_polyTime

/-- Word encoding for `IhatZKStmt wordIhatCarriers`. -/
abbrev encIhatZKStmt : IhatZKStmt wordIhatCarriers ↪ List Bool :=
  encSum encIhatIssueStmt encIhatRedeemStmt

/-- Total decoder for `encIhatZKStmt`. -/
def ihatZKStmtDecoder : Decoder encIhatZKStmt :=
  Decoder.sum ihatIssueStmtDecoder ihatRedeemStmtDecoder

/-- Word encoding for `IhatZKWit wordIhatCarriers`. -/
abbrev encIhatZKWit : IhatZKWit wordIhatCarriers ↪ List Bool :=
  encSum encIhatIssueWit encIhatRedeemWit

/-- Total decoder for `encIhatZKWit`. -/
def ihatZKWitDecoder : Decoder encIhatZKWit :=
  Decoder.sum ihatIssueWitDecoder ihatRedeemWitDecoder

/-- Word encoding for `IhatZKProof wordIhatCarriers`. -/
abbrev encIhatZKProof : IhatZKProof wordIhatCarriers ↪ List Bool :=
  encSum encBits encBits

/-- Total decoder for `encIhatZKProof`. -/
def ihatZKProofDecoder : Decoder encIhatZKProof :=
  Decoder.sum Decoder.bits Decoder.bits

/-- Word encoding for `IhatZKAux wordIhatCarriers`. -/
abbrev encIhatZKAux : IhatZKAux wordIhatCarriers ↪ List Bool :=
  encSum encUnit encIhatRedeemAux

/-- Total decoder for `encIhatZKAux`. -/
def ihatZKAuxDecoder : Decoder encIhatZKAux :=
  Decoder.sum Decoder.unit ihatRedeemAuxDecoder

/-- Word-level `SecretOpeningZKQuery` type for IHAT. -/
abbrev WordIhatZKQuery : Type :=
  SecretOpeningZKQuery (IhatComMsg (List Bool) (List Bool))
    (IhatZKStmt wordIhatCarriers) (IhatZKAux wordIhatCarriers)

/-- Equivalence identifying `WordIhatZKQuery` with a tagged sum for encoding and total decoding. -/
def ihatZKQueryEquivSum :
    WordIhatZKQuery ≃
      IhatComMsg (List Bool) (List Bool) ⊕
        (List ℕ × IhatZKStmt wordIhatCarriers × IhatZKAux wordIhatCarriers) where
  toFun
    | .commit msg => .inl msg
    | .prove handles stmt aux => .inr (handles, stmt, aux)
  invFun
    | .inl msg => .commit msg
    | .inr (handles, stmt, aux) => .prove handles stmt aux
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with m | ⟨h, st, a⟩ <;> rfl

/-- Word encoding for `WordIhatZKQuery`. -/
abbrev encIhatZKQuery : WordIhatZKQuery ↪ List Bool :=
  encOfEquiv ihatZKQueryEquivSum
    (encSum encIhatComMsg (encProd (encList encNat) (encProd encIhatZKStmt encIhatZKAux)))

/-- Total decoder for `encIhatZKQuery`. -/
def ihatZKQueryDecoder : Decoder encIhatZKQuery :=
  (Decoder.sum ihatComMsgDecoder
    (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.pair ihatZKStmtDecoder ihatZKAuxDecoder))).map
    ihatZKQueryEquivSum.symm ihatZKQueryEquivSum
    ihatZKQueryEquivSum.left_inv
    (fun s => by rcases s with m | ⟨h, st, a⟩ <;> rfl)

/-- Polynomial-time constructor for `SecretOpeningZKQuery.commit`. -/
@[fun_prop]
theorem encIhatZKQuery_commit_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → IhatComMsg (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encIhatComMsg) :
    ComputableInPolyTime (fun a => (SecretOpeningZKQuery.commit (f a) : WordIhatZKQuery))
      encIn encIhatZKQuery :=
  (ComputableInPolyTime.of_eq (f := ihatZKQueryEquivSum.symm)
    (encOut := encIhatZKQuery) (fun s => by rcases s with _ | ⟨_, _, _⟩ <;> rfl)).comp
    ((ComputableInPolyTime.sumInl _ _).comp hf)

/-- Polynomial-time constructor for `SecretOpeningZKQuery.prove`. -/
@[fun_prop]
theorem encIhatZKQuery_prove_polyTime {α : Type} {encIn : α ↪ List Bool}
    {h : α → List ℕ} {s : α → IhatZKStmt wordIhatCarriers} {aux : α → IhatZKAux wordIhatCarriers}
    (hh : ComputableInPolyTime h encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encIhatZKStmt)
    (haux : ComputableInPolyTime aux encIn encIhatZKAux) :
    ComputableInPolyTime (fun a => (SecretOpeningZKQuery.prove (h a) (s a) (aux a) :
      WordIhatZKQuery)) encIn encIhatZKQuery :=
  (ComputableInPolyTime.of_eq (f := ihatZKQueryEquivSum.symm)
    (encOut := encIhatZKQuery) (fun s => by rcases s with _ | ⟨_, _, _⟩ <;> rfl)).comp
    ((ComputableInPolyTime.sumInr _ _).comp (hh.prod (hs.prod haux)))

/-- Encode a dependent `IhatZKSpec wordIhatCarriers` reply as a bit string. -/
def encIhatZKReplyFor : (q : WordIhatZKQuery) → IhatZKSpec wordIhatCarriers q → List Bool
  | .commit _, r => encProd encNat encBits r
  | .prove _ _ _, r => encSilentOption encIhatZKProof r

end CoreEncodings

/-! ### 3. IHAT game records, oracle query/reply encodings, and word adversaries -/

section GameEncodings

/-- Word encoding and total decoder for `IHAT.RedeemParams wordIhatTypes`. -/
dec_structure encIhatRedeemParams ihatRedeemParamsDecoder : IHAT.RedeemParams wordIhatTypes where
  anchors : (Decoder.list Decoder.bits), ctxIss : Decoder.bits, ctxRed : Decoder.bits,
  chal : Decoder.bits, maxShows : Decoder.nat

attribute [fun_prop] encIhatRedeemParams_anchors_polyTime encIhatRedeemParams_ctxIss_polyTime
  encIhatRedeemParams_ctxRed_polyTime encIhatRedeemParams_chal_polyTime
  encIhatRedeemParams_maxShows_polyTime encIhatRedeemParams_mk_polyTime

/-- Word encoding and total decoder for `IHAT.OmufRedemption wordIhatTypes`. -/
dec_structure encIhatOmufRedemption ihatOmufRedemptionDecoder :
    IHAT.OmufRedemption wordIhatTypes where
  req : ihatRedeemRequestDecoder, chal : Decoder.bits

attribute [fun_prop] encIhatOmufRedemption_req_polyTime encIhatOmufRedemption_chal_polyTime
  encIhatOmufRedemption_mk_polyTime

/-- Word encoding and total decoder for `IHAT.OmufOutput wordIhatTypes`. -/
dec_structure encIhatOmufOutput ihatOmufOutputDecoder : IHAT.OmufOutput wordIhatTypes where
  anchors : (Decoder.list Decoder.bits), ctxIss : Decoder.bits, ctxRed : Decoder.bits,
  maxShows : Decoder.nat, redemptions : (Decoder.list ihatOmufRedemptionDecoder)

attribute [fun_prop] encIhatOmufOutput_anchors_polyTime encIhatOmufOutput_ctxIss_polyTime
  encIhatOmufOutput_ctxRed_polyTime encIhatOmufOutput_maxShows_polyTime
  encIhatOmufOutput_redemptions_polyTime encIhatOmufOutput_mk_polyTime

/-- Fixed-type word-level `IHAT-OMUF` issuance query carrying a unary anchor index `anchor : ℕ`,
an `IhatIssueRequest`, and `ctxIss`. -/
structure WordIhatOmufQuery where
  /-- Target Anchor slot index (encoded in unary, matching `Signature.WordMultiKeySignQuery`). -/
  anchor : ℕ
  /-- Blinded issuance request `(c, proof)`. -/
  req : IhatIssueRequest (List Bool) (List Bool)
  /-- Issuance context `ctx_iss`. -/
  ctxIss : List Bool
  deriving DecidableEq

/-- Word encoding and total decoder for `WordIhatOmufQuery`. -/
dec_structure encWordIhatOmufQuery wordIhatOmufQueryDecoder : WordIhatOmufQuery where
  anchor : Decoder.unary, req : ihatIssueRequestDecoder, ctxIss : Decoder.bits

attribute [fun_prop] encWordIhatOmufQuery_anchor_polyTime encWordIhatOmufQuery_req_polyTime
  encWordIhatOmufQuery_ctxIss_polyTime encWordIhatOmufQuery_mk_polyTime

/-- Fixed-type logged accepted issuance record for word-level `IHAT-OMUF` reductions (independent
of anchor count `N`). -/
structure WordIhatIssueRecord where
  /-- Honest Anchor slot index that signed the request (encoded in unary). -/
  anchor : ℕ
  /-- Issuance context passed to `issueResp`. -/
  ctxIss : List Bool
  /-- Submitted commitment `c`. -/
  c : List Bool
  /-- Fresh Anchor-sampled signing salt `salt`. -/
  salt : List Bool
  /-- Accepted issuance proof. -/
  proof : List Bool
  deriving DecidableEq

/-- Word encoding and total decoder for `WordIhatIssueRecord`. -/
dec_structure encWordIhatIssueRecord wordIhatIssueRecordDecoder : WordIhatIssueRecord where
  anchor : Decoder.unary, ctxIss : Decoder.bits, c : Decoder.bits, salt : Decoder.bits,
  proof : Decoder.bits

attribute [fun_prop] encWordIhatIssueRecord_anchor_polyTime encWordIhatIssueRecord_ctxIss_polyTime
  encWordIhatIssueRecord_c_polyTime encWordIhatIssueRecord_salt_polyTime
  encWordIhatIssueRecord_proof_polyTime encWordIhatIssueRecord_mk_polyTime

/-- Word encoding and total decoder for `IHAT.ClientIssueReply wordIhatTypes`. -/
dec_structure encIhatClientIssueReply ihatClientIssueReplyDecoder :
    IHAT.ClientIssueReply wordIhatTypes where
  tid : Decoder.nat, req : ihatIssueRequestDecoder, resp : ihatIssueResponseDecoder

attribute [fun_prop] encIhatClientIssueReply_tid_polyTime encIhatClientIssueReply_req_polyTime
  encIhatClientIssueReply_resp_polyTime encIhatClientIssueReply_mk_polyTime

/-- Word encoding and total decoder for `IHAT.ChalBindOutput wordIhatTypes`. -/
dec_structure encIhatChalBindOutput ihatChalBindOutputDecoder :
    IHAT.ChalBindOutput wordIhatTypes where
  params : ihatRedeemParamsDecoder, req : ihatRedeemRequestDecoder

attribute [fun_prop] encIhatChalBindOutput_params_polyTime encIhatChalBindOutput_req_polyTime
  encIhatChalBindOutput_mk_polyTime

/-- Word encoding and total decoder for `IHAT.ChalBindEntry wordIhatTypes`. -/
dec_structure encIhatChalBindEntry ihatChalBindEntryDecoder :
    IHAT.ChalBindEntry wordIhatTypes where
  nf : Decoder.bits, params : ihatRedeemParamsDecoder

attribute [fun_prop] encIhatChalBindEntry_nf_polyTime encIhatChalBindEntry_params_polyTime
  encIhatChalBindEntry_mk_polyTime

/-- Fixed-type word-level `IHAT-ChalBind` query (independent of anchor count `N`). -/
inductive WordIhatChalBindQuery where
  /-- Colluding-client issuance request to Anchor `anchor`. -/
  | issue (anchor : ℕ) (req : IhatIssueRequest (List Bool) (List Bool)) (ctxIss : List Bool)
  /-- Trigger an honest client issuance against Anchor `anchor`. -/
  | clientIssue (anchor : ℕ) (ctxIss : List Bool)
  /-- Trigger honest client redemption of token `tid`. -/
  | clientRedeem (tid : ℕ) (anchors : List (List Bool)) (ctxRed chal : List Bool)
      (showIndex maxShows : ℕ)
  deriving DecidableEq

/-- Word encoding, sum equivalence, and total decoder for `WordIhatChalBindQuery`. -/
dec_inductive encWordIhatChalBindQuery wordIhatChalBindQueryDecoder wordIhatChalBindQueryEquiv :
    WordIhatChalBindQuery where
  | issue : Decoder.unary, ihatIssueRequestDecoder, Decoder.bits
  | clientIssue : Decoder.unary, Decoder.bits
  | clientRedeem : Decoder.nat, (Decoder.list Decoder.bits), Decoder.bits, Decoder.bits,
      Decoder.nat, Decoder.nat

/-- Word encoding and total decoder for `IHAT.UnlinkNormRecord wordIhatTypes`. -/
dec_structure encIhatUnlinkNormRecord ihatUnlinkNormRecordDecoder :
    IHAT.UnlinkNormRecord wordIhatTypes where
  tid : Decoder.nat, ctxRed : Decoder.bits, showIndex : Decoder.nat

attribute [fun_prop] encIhatUnlinkNormRecord_tid_polyTime encIhatUnlinkNormRecord_ctxRed_polyTime
  encIhatUnlinkNormRecord_showIndex_polyTime encIhatUnlinkNormRecord_mk_polyTime

/-- Word encoding and total decoder for `IHAT.UnlinkChalRecord wordIhatTypes`. -/
dec_structure encIhatUnlinkChalRecord ihatUnlinkChalRecordDecoder :
    IHAT.UnlinkChalRecord wordIhatTypes where
  tid0 : Decoder.nat, tid1 : Decoder.nat, ctxRed : Decoder.bits,
  showIndex0 : Decoder.nat, showIndex1 : Decoder.nat

attribute [fun_prop] encIhatUnlinkChalRecord_tid0_polyTime encIhatUnlinkChalRecord_tid1_polyTime
  encIhatUnlinkChalRecord_ctxRed_polyTime encIhatUnlinkChalRecord_showIndex0_polyTime
  encIhatUnlinkChalRecord_showIndex1_polyTime encIhatUnlinkChalRecord_mk_polyTime

/-- Equivalence identifying `IHAT.UnlinkQuery wordIhatTypes` with a nested sum for encoding and
total decoding. -/
def ihatUnlinkQueryEquivSum :
    IHAT.UnlinkQuery wordIhatTypes ≃
      (List Bool × List Bool) ⊕
        ((ℕ × IhatIssueResponse (List Bool) (List Bool)) ⊕
          ((ℕ × List (List Bool) × List Bool × List Bool × ℕ × ℕ) ⊕
            (ℕ × ℕ × List (List Bool) × List Bool × List Bool × ℕ × ℕ × ℕ))) where
  toFun
    | .issueStart pk ctxIss => .inl (pk, ctxIss)
    | .issueFinish pid resp => .inr (.inl (pid, resp))
    | .redeem tid anchors ctxRed chal showIndex maxShows =>
      .inr (.inr (.inl (tid, anchors, ctxRed, chal, showIndex, maxShows)))
    | .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
      .inr (.inr (.inr (tid0, tid1, anchors, ctxRed, chal, showIndex0, showIndex1, maxShows)))
  invFun
    | .inl (pk, ctxIss) => .issueStart pk ctxIss
    | .inr (.inl (pid, resp)) => .issueFinish pid resp
    | .inr (.inr (.inl (tid, anchors, ctxRed, chal, showIndex, maxShows))) =>
      .redeem tid anchors ctxRed chal showIndex maxShows
    | .inr (.inr (.inr (tid0, tid1, anchors, ctxRed, chal, showIndex0, showIndex1, maxShows))) =>
      .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows
  left_inv q := by cases q <;> rfl
  right_inv s := by
    rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ <;> rfl

/-- Word encoding for `IHAT.UnlinkQuery wordIhatTypes`. -/
abbrev encIhatUnlinkQuery : IHAT.UnlinkQuery wordIhatTypes ↪ List Bool :=
  encOfEquiv ihatUnlinkQueryEquivSum
    (encSum (encProd encBits encBits)
      (encSum (encProd encNat encIhatIssueResponse)
        (encSum (encProd encNat (encProd (encList encBits)
            (encProd encBits (encProd encBits (encProd encNat encNat)))))
          (encProd encNat (encProd encNat (encProd (encList encBits)
            (encProd encBits (encProd encBits (encProd encNat (encProd encNat encNat))))))))))

/-- Total decoder for `encIhatUnlinkQuery`. -/
def ihatUnlinkQueryDecoder : Decoder encIhatUnlinkQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
    (Decoder.sum (Decoder.pair Decoder.nat ihatIssueResponseDecoder)
      (Decoder.sum
        (Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.bits)
          (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
            (Decoder.pair Decoder.nat Decoder.nat)))))
        (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
          (Decoder.pair (Decoder.list Decoder.bits)
            (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
              (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat)))))))))).map
    ihatUnlinkQueryEquivSum.symm ihatUnlinkQueryEquivSum
    ihatUnlinkQueryEquivSum.left_inv
    (fun s => by
      rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ <;> rfl)

/-- Encode a dependent `IHAT.unlinkReply wordIhatTypes` value as a bit string. -/
def encIhatUnlinkReplyFor :
    (q : IHAT.UnlinkQuery wordIhatTypes) → IHAT.unlinkReply wordIhatTypes q → List Bool
  | .issueStart _ _, r => encProd encNat encIhatIssueRequest r
  | .issueFinish _ _, r => encSilentOption encNat r
  | .redeem _ _ _ _ _ _, r => encSilentOption encIhatRedeemRequest r
  | .challenge _ _ _ _ _ _ _ _, r => encSilentOption encIhatRedeemRequest r

/-- Encode a dependent `IHAT.chalBindReply wordIhatTypes` value as a bit string. -/
def encIhatChalBindReplyFor {N : ℕ} :
    (q : IHAT.ChalBindQuery wordIhatTypes N) → IHAT.chalBindReply wordIhatTypes q → List Bool
  | .issue _ _ _, r => encSilentOption encIhatIssueResponse r
  | .clientIssue _ _, r => encSilentOption encIhatClientIssueReply r
  | .clientRedeem _ _ _ _ _ _, r => encSilentOption encIhatRedeemRequest r

/-- Adaptive word-level `IHAT-OMUF` adversary receiving unary `n` and
`encProd encBits (encList encBits) (ck, pks)`, querying encoded `WordIhatOmufQuery` words on the
single `Unit` port, receiving `encSilentOption encIhatIssueResponse resp?`, and outputting an
`IHAT.OmufOutput wordIhatTypes`. -/
abbrev WordIhatOmufAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit (IHAT.OmufOutput wordIhatTypes)

/-- Adapt a `WordIhatOmufAdversary` to a typed `IHAT.OmufAdversary wordIhatTypes N` at `(n, ck)`.
Out-of-range anchor queries (`q.anchor ≥ N`) return `encSilentOption encIhatIssueResponse none`
locally without querying any Anchor. -/
def WordIhatOmufAdversary.toTyped (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) (N : ℕ) :
    IHAT.OmufAdversary wordIhatTypes N := fun pks =>
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := wordIhatOmufQueryDecoder.decode req.2
      if h : q.anchor < N then
        encSilentOption encIhatIssueResponse <$>
          ProbOracleComp.query ⟨⟨q.anchor, h⟩, q.req, q.ctxIss⟩
      else
        pure (encSilentOption encIhatIssueResponse none))
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))

/-- Adaptive word-level `IHAT-ChalBind` adversary receiving unary `n` and
`encProd encBits (encList encBits) (ck, pks)`, querying encoded `WordIhatChalBindQuery` words, and
outputting an `IHAT.ChalBindOutput wordIhatTypes`. -/
abbrev WordIhatChalBindAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit (IHAT.ChalBindOutput wordIhatTypes)

/-- Adapt a `WordIhatChalBindAdversary` to a typed `IHAT.ChalBindAdversary wordIhatTypes N` at
`(n, ck)`. Out-of-range anchor queries return `encSilentOption ... none` locally. -/
def WordIhatChalBindAdversary.toTyped (A : WordIhatChalBindAdversary) (n : ℕ) (ck : List Bool)
    (N : ℕ) : IHAT.ChalBindAdversary wordIhatTypes N := fun pks =>
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      match wordIhatChalBindQueryDecoder.decode req.2 with
      | .issue anchor ireq ctxIss =>
        if h : anchor < N then
          encSilentOption encIhatIssueResponse <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
        else pure (encSilentOption encIhatIssueResponse none)
      | .clientIssue anchor ctxIss =>
        if h : anchor < N then
          encSilentOption encIhatClientIssueReply <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
        else pure (encSilentOption encIhatClientIssueReply none)
      | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        encSilentOption encIhatRedeemRequest <$>
          ProbOracleComp.query
            (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows))
    (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))

/-- Adaptive word-level malicious-Anchor `IHAT-UNLINK` adversary receiving unary `n` and commitment
key `ck`, querying encoded `IHAT.UnlinkQuery wordIhatTypes` words, and outputting `Bool`. -/
abbrev WordIhatUnlinkAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Adapt a `WordIhatUnlinkAdversary` to a typed `IHAT.UnlinkAdversary wordIhatTypes` at `(n, ck)`.
-/
def WordIhatUnlinkAdversary.toTyped (A : WordIhatUnlinkAdversary) (n : ℕ) (ck : List Bool) :
    IHAT.UnlinkAdversary wordIhatTypes :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := ihatUnlinkQueryDecoder.decode req.2
      encIhatUnlinkReplyFor q <$> ProbOracleComp.query q)
    (A n ck)

end GameEncodings

/-! ### 4. Word-level presentation system, IHAT configuration, and extractors -/

section Config

/-- Typed `BlindCom` over `IhatComMsg (List Bool) (List Bool)` built from `blindComOfWord` by
encoding semantic commitment messages via `encIhatComMsg`. -/
def ihatBlindComOfWord (Com : WordOpeningCommitment) (n : ℕ) (ck : List Bool) :
    BlindCom (IhatComMsg (List Bool) (List Bool)) (List Bool) (List Bool) where
  openSample := (blindComOfWord Com n ck).openSample
  eval m r := (blindComOfWord Com n ck).eval (encIhatComMsg m) r

/-- Uniform word-level configuration for Commit-and-Prove IHAT, bundling a `WordSignatureScheme`,
a `WordOpeningCommitment`, nullifier key sampler, deterministic nullifier PRF `deriveNf`,
commitment-context tag function `tag`, optional polynomial-time wire caps, and issuance/redemption
`WordPresentationSystem`s. Extractors are kept separate in `WordIhatExtractors` so extraction
adversaries remain syntactically extractor-independent. -/
structure WordIhatConfig where
  /-- Anchor signature scheme on arbitrary bit strings. -/
  sig : WordSignatureScheme
  /-- Blind opening commitment scheme (with setup `ck ← com.keyGen n`). -/
  com : WordOpeningCommitment
  /-- Uniform strict-PPT sampler for fresh secret nullifier keys `nf_key`. -/
  nfKeyGen : ℕ → ProbComp (List Bool)
  /-- Uniform strict-PPT sampler for fresh Anchor signing salts `salt`. -/
  saltSample : ℕ → ProbComp (List Bool)
  /-- Deterministic polynomial-time multishow nullifier derivation `(n, nfKey, ctxRed, showIndex)`.
  -/
  deriveNf : ℕ → List Bool → List Bool → ℕ → List Bool
  /-- Deterministic polynomial-time salted target binding `(n, ck, c, salt, ctxIss)`. -/
  tag : ℕ → List Bool → List Bool → List Bool → List Bool → List Bool
  /-- `false` for proof-bearing issuance; `true` for proof-free tagged issuance. -/
  proofFreeIssue : Bool := false
  /-- Optional polynomial-time wire cap on `maxShows` (`fun _ => none` for unbounded). -/
  maxShowsCap : ℕ → Option ℕ := fun _ => none
  /-- Optional polynomial-time wire cap on `anchors.length` (`fun _ => none` for unbounded). -/
  maxAnchorsCap : ℕ → Option ℕ := fun _ => none
  /-- Issuance presentation proof system. -/
  issueSys : WordPresentationSystem
  /-- Redemption presentation proof system. -/
  redeemSys : WordPresentationSystem
  /-- `nfKeyGen` is uniform strict PPT in unary `n`. -/
  nfKeyGen_ppt : IsPPTOn encUnary encBits nfKeyGen
  /-- `saltSample` is uniform strict PPT in unary `n`. -/
  saltSample_ppt : IsPPTOn encUnary encBits saltSample
  /-- `deriveNf` is computable in plain polynomial time (binary `showIndex`). -/
  deriveNf_polyTime : ComputableInPolyTime
    (fun ⟨n, k, ctxRed, idx⟩ => deriveNf n k ctxRed idx)
    (encProd encUnary (encProd encBits (encProd encBits encNat))) encBits
  /-- `tag` is computable in plain polynomial time. -/
  tag_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, c, salt, ctxIss⟩ => tag n ck c salt ctxIss)
    (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits
  /-- `maxShowsCap` is computable in plain polynomial time from unary `n`. -/
  maxShowsCap_polyTime : ComputableInPolyTime maxShowsCap encUnary (encSilentOption encNat)
  /-- `maxAnchorsCap` is computable in plain polynomial time from unary `n`. -/
  maxAnchorsCap_polyTime : ComputableInPolyTime maxAnchorsCap encUnary (encSilentOption encNat)

namespace WordIhatConfig

attribute [program_certificate] nfKeyGen_ppt saltSample_ppt deriveNf_polyTime tag_polyTime
  maxShowsCap_polyTime maxAnchorsCap_polyTime

/-- Curried strict-PPT certificate for `WordIhatConfig.nfKeyGen`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_nfKeyGen_comp (cfg : WordIhatConfig) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => cfg.nfKeyGen (n a)) :=
  cfg.nfKeyGen_ppt.preprocess hn

/-- Curried strict-PPT certificate for `WordIhatConfig.saltSample`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_saltSample_comp (cfg : WordIhatConfig) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => cfg.saltSample (n a)) :=
  cfg.saltSample_ppt.preprocess hn

/-- Curried polynomial-time certificate for `WordIhatConfig.deriveNf`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_deriveNf_comp (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {k ctxRed : γ → List Bool} {idx : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encBits)
    (hctx : ComputableInPolyTime ctxRed encIn encBits)
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun a => cfg.deriveNf (n a) (k a) (ctxRed a) (idx a)) encIn encBits :=
  cfg.deriveNf_polyTime.comp (hn.prod (hk.prod (hctx.prod hidx)))

/-- Curried polynomial-time certificate for `WordIhatConfig.tag`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_tag_comp (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck c salt ctxIss : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hc : ComputableInPolyTime c encIn encBits)
    (hsalt : ComputableInPolyTime salt encIn encBits)
    (hctx : ComputableInPolyTime ctxIss encIn encBits) :
    ComputableInPolyTime (fun a => cfg.tag (n a) (ck a) (c a) (salt a) (ctxIss a)) encIn encBits :=
  cfg.tag_polyTime.comp (hn.prod (hck.prod (hc.prod (hsalt.prod hctx))))

/-- Curried polynomial-time certificate for `WordIhatConfig.maxShowsCap`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_maxShowsCap_comp (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => cfg.maxShowsCap (n a)) encIn (encSilentOption encNat) :=
  cfg.maxShowsCap_polyTime.comp hn

/-- Curried polynomial-time certificate for `WordIhatConfig.maxAnchorsCap`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_maxAnchorsCap_comp (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => cfg.maxAnchorsCap (n a)) encIn (encSilentOption encNat) :=
  cfg.maxAnchorsCap_polyTime.comp hn

/-- Setup-parameterized word hash view of `cfg.tag` on `IhatTagTuple` words under `cfg.com.keyDist`,
compatible with standard `CollisionResistantFor (encProd encUnary encBits) cfg.com.keyDist`. -/
def tagHash (cfg : WordIhatConfig) (k : ℕ × List Bool) (w : List Bool) : List Bool :=
  let p := ihatTagTupleDecoder.decode w
  cfg.tag k.1 k.2 p.c p.salt p.ctxIss

/-- Typed `IhatConfig wordIhatCarriers` slice of `cfg` at security parameter `n` and commitment
key `ck`. -/
def toTyped (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) : IhatConfig wordIhatCarriers :=
  let com := ihatBlindComOfWord cfg.com n ck
  let sig := cfg.sig.toScheme n
  { nfKeyGen := cfg.nfKeyGen n
    deriveNf := cfg.deriveNf n
    proofFreeIssue := cfg.proofFreeIssue
    maxShowsCap := cfg.maxShowsCap n
    maxAnchorsCap := cfg.maxAnchorsCap n
    mint :=
      { com := com
        saltSample := cfg.saltSample n
        tag := cfg.tag n ck
        sig := sig
        issueProof := cfg.issueSys.toPresentationSystem
          encIhatIssueStmt encIhatIssueWit (IhatIssueRel cfg.proofFreeIssue com) n ck }
    redeemSys := cfg.redeemSys.toPresentationSystem
      encIhatRedeemStmt encIhatRedeemWit
      (IhatRedeemRel (cfg.maxShowsCap n) (cfg.maxAnchorsCap n) (cfg.deriveNf n)
        com (cfg.tag n ck) sig)
      n ck
    issueRel_iff := fun _ _ => Iff.rfl
    redeemRel_iff := fun _ _ => Iff.rfl }

/-- Fixed-nullifier-length `IhatConfig (wordIhatCarriersOf (BitString (nfLen n)))` slice of `cfg`
at `(n, ck)`, providing `[Fintype C.Nullifier] [Nonempty C.Nullifier]` for lazy-PRF unlinkability
and challenge-binding reductions. -/
def toFixedNfTyped (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (n : ℕ) (ck : List Bool) :
    IhatConfig (wordIhatCarriersOf (BitString (nfLen n))) :=
  let com := ihatBlindComOfWord cfg.com n ck
  let sig := cfg.sig.toScheme n
  let derive := fun k ctxRed idx => BitString.ofList (nfLen n) (cfg.deriveNf n k ctxRed idx)
  let encStmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      List Bool :=
    fun s => encIhatRedeemStmt ⟨s.anchors, s.ctxIss, s.ctxRed, s.chal, s.maxShows, List.ofFn s.nf⟩
  { nfKeyGen := cfg.nfKeyGen n
    deriveNf := derive
    proofFreeIssue := cfg.proofFreeIssue
    maxShowsCap := cfg.maxShowsCap n
    maxAnchorsCap := cfg.maxAnchorsCap n
    mint :=
      { com := com
        saltSample := cfg.saltSample n
        tag := cfg.tag n ck
        sig := sig
        issueProof := cfg.issueSys.toPresentationSystem
          encIhatIssueStmt encIhatIssueWit (IhatIssueRel cfg.proofFreeIssue com) n ck }
    redeemSys := cfg.redeemSys.toPresentationSystem
      encStmt encIhatRedeemWit
      (IhatRedeemRel (cfg.maxShowsCap n) (cfg.maxAnchorsCap n) derive com (cfg.tag n ck) sig)
      n ck
    issueRel_iff := fun _ _ => Iff.rfl
    redeemRel_iff := fun _ _ => Iff.rfl }

/-- The `proofFreeIssue` flag on `cfg.toTyped n ck` equals `cfg.proofFreeIssue`. -/
@[simp, scoped grind =]
theorem toTyped_proofFreeIssue (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).proofFreeIssue = cfg.proofFreeIssue := rfl

/-- The mint signature scheme on `cfg.toTyped n ck` equals `cfg.sig.toScheme n`. -/
@[simp, scoped grind =]
theorem toTyped_mint_sig (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).mint.sig = cfg.sig.toScheme n := rfl

/-- The mint blind commitment on `cfg.toTyped n ck` equals `ihatBlindComOfWord cfg.com n ck`. -/
@[simp, scoped grind =]
theorem toTyped_mint_com (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).mint.com = ihatBlindComOfWord cfg.com n ck := rfl

/-- The mint salt sampler on `cfg.toTyped n ck` equals `cfg.saltSample n`. -/
@[simp, scoped grind =]
theorem toTyped_mint_saltSample (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).mint.saltSample = cfg.saltSample n := rfl

/-- The mint tag map on `cfg.toTyped n ck` equals `cfg.tag n ck`. -/
@[simp, scoped grind =]
theorem toTyped_mint_tag (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).mint.tag = cfg.tag n ck := rfl

/-- The nullifier derivation map on `cfg.toTyped n ck` equals `cfg.deriveNf n`. -/
@[simp, scoped grind =]
theorem toTyped_deriveNf (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).deriveNf = cfg.deriveNf n := rfl

/-- The maximum show-count cap on `cfg.toTyped n ck` equals `cfg.maxShowsCap n`. -/
@[simp, scoped grind =]
theorem toTyped_maxShowsCap (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).maxShowsCap = cfg.maxShowsCap n := rfl

/-- The maximum anchor-set size cap on `cfg.toTyped n ck` equals `cfg.maxAnchorsCap n`. -/
@[simp, scoped grind =]
theorem toTyped_maxAnchorsCap (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) :
    (cfg.toTyped n ck).maxAnchorsCap = cfg.maxAnchorsCap n := rfl

/-- Issuance-proof verification on `cfg.toTyped n ck` delegates to `cfg.issueSys.verify`. -/
@[simp, scoped grind =]
theorem toTyped_mint_issueProof_verify (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool)
    (stmt : IhatIssueStmt (List Bool) (List Bool)) (pf : List Bool) :
    (cfg.toTyped n ck).mint.issueProof.verify stmt pf =
      cfg.issueSys.verify n ck (encIhatIssueStmt stmt) pf := rfl

end WordIhatConfig

/-- Polynomial-time straight-line issuance and redemption proof extractors for word-level IHAT,
kept separate from `WordIhatConfig` so extraction-failure adversaries remain syntactically
extractor-independent. -/
structure WordIhatExtractors where
  /-- Deterministic issuance-proof extractor taking `(n, ck, stmt, pf)`. -/
  issExtract : ℕ → List Bool → IhatIssueStmt (List Bool) (List Bool) → List Bool →
    Option (IhatIssueWit (List Bool) (List Bool))
  /-- Deterministic redemption-proof extractor taking `(n, ck, stmt, pf)`. -/
  redExtract : ℕ → List Bool →
    IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
    Option (IhatRedeemWit (List Bool) (List Bool) (List Bool) (List Bool))
  /-- `issExtract` is computable in plain polynomial time. -/
  issExtract_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, stmt, pf⟩ => issExtract n ck stmt pf)
    (encProd encUnary (encProd encBits (encProd encIhatIssueStmt encBits)))
    (encSilentOption encIhatIssueWit)
  /-- `redExtract` is computable in plain polynomial time. -/
  redExtract_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, stmt, pf⟩ => redExtract n ck stmt pf)
    (encProd encUnary (encProd encBits (encProd encIhatRedeemStmt encBits)))
    (encSilentOption encIhatRedeemWit)

namespace WordIhatExtractors

attribute [program_certificate] issExtract_polyTime redExtract_polyTime

/-- Curried polynomial-time certificate for `WordIhatExtractors.issExtract`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_issExtract_comp (ext : WordIhatExtractors)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck pf : γ → List Bool}
    {stmt : γ → IhatIssueStmt (List Bool) (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmt encIn encIhatIssueStmt)
    (hpf : ComputableInPolyTime pf encIn encBits) :
    ComputableInPolyTime (fun a => ext.issExtract (n a) (ck a) (stmt a) (pf a))
      encIn (encSilentOption encIhatIssueWit) :=
  ext.issExtract_polyTime.comp (hn.prod (hck.prod (hstmt.prod hpf)))

/-- Curried polynomial-time certificate for `WordIhatExtractors.redExtract`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_redExtract_comp (ext : WordIhatExtractors)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck pf : γ → List Bool}
    {stmt : γ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmt encIn encIhatRedeemStmt)
    (hpf : ComputableInPolyTime pf encIn encBits) :
    ComputableInPolyTime (fun a => ext.redExtract (n a) (ck a) (stmt a) (pf a))
      encIn (encSilentOption encIhatRedeemWit) :=
  ext.redExtract_polyTime.comp (hn.prod (hck.prod (hstmt.prod hpf)))

end WordIhatExtractors

end Config

/-! ### 5. Reusable polynomial-time helpers for IHAT reductions -/

section PolyTimeHelpers

open Cslib.ForMathlib.List

private theorem findLastMatchIdx?_eq_find?_reverse_zipIdx {α : Type} (p : α → Bool) (xs : List α) :
    findLastMatchIdx? p xs = (xs.zipIdx.reverse.find? fun pair => p pair.1).map Prod.snd := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [findLastMatchIdx?_append_singleton, List.zipIdx_append, List.zipIdx_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases hp : p x with
    | true => simp
    | false => simp [ih]

/-- `Cslib.ForMathlib.List.findLastMatchIdx?` with an input-dependent predicate is polynomial-time
computable (returning a unary-encoded optional index). -/
theorem computableInPolyTime_findLastMatchIdxWithInput {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encProd encIn encA) encBool) :
    ComputableInPolyTime (fun x => findLastMatchIdx? (test x) (list x))
      encIn (encSilentOption encUnary) := by
  have hzipRev : ComputableInPolyTime (fun x => (list x).zipIdx.reverse)
      encIn (encList (encProd encA encUnary)) :=
    (ComputableInPolyTime.listReverse _).comp ((ComputableInPolyTime.zipIdx encA).comp hlist)
  have hfind : ComputableInPolyTime
      (fun x => (list x).zipIdx.reverse.find? fun pair => test x pair.1)
      encIn (encSilentOption (encProd encA encUnary)) :=
    ComputableInPolyTime.findWithInput hzipRev
      (htest.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst'))
  have hmap : ComputableInPolyTime
      (fun x => ((list x).zipIdx.reverse.find? fun pair => test x pair.1).map Prod.snd)
      encIn (encSilentOption encUnary) :=
    ComputableInPolyTime.optionMapWithInput hfind (ComputableInPolyTime.snd _ _).snd'
  exact hmap.of_enc_eq fun x =>
    congrArg (encSilentOption encUnary) (findLastMatchIdx?_eq_find?_reverse_zipIdx _ _)

/-- `withinCap` is polynomial-time computable with binary cap and value encodings. -/
@[fun_prop]
theorem computableInPolyTime_withinCap {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → Option ℕ} {val : γ → ℕ}
    (hcap : ComputableInPolyTime cap encIn (encSilentOption encNat))
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun x => withinCap (cap x) (val x)) encIn encBool := by
  realize_ppt [withinCap]

/-- `IHAT.validAnchorSet` on a list of bit-string public keys is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_validAnchorSet {γ : Type} {encIn : γ ↪ List Bool}
    {anchors : γ → List (List Bool)}
    (hanchors : ComputableInPolyTime anchors encIn (encList encBits)) :
    ComputableInPolyTime (fun x => IHAT.validAnchorSet (anchors x)) encIn encBool := by
  realize_ppt [IHAT.validAnchorSet]

/-- `IhatRedeemStmt.ofParams` is polynomial-time computable over `wordIhatCarriers`. -/
@[fun_prop]
theorem computableInPolyTime_ihatRedeemStmt_ofParams {γ : Type} {encIn : γ ↪ List Bool}
    {params : γ → IHAT.RedeemParams wordIhatTypes} {nf : γ → List Bool}
    (hparams : ComputableInPolyTime params encIn encIhatRedeemParams)
    (hnf : ComputableInPolyTime nf encIn encBits) :
    ComputableInPolyTime (fun x => IhatRedeemStmt.ofParams (params x) (nf x))
      encIn encIhatRedeemStmt := by
  realize_ppt [IhatRedeemStmt.ofParams]

/-- `IHAT.OmufOutput.redeemParams` is polynomial-time computable over `wordIhatTypes`. -/
@[fun_prop]
theorem computableInPolyTime_omufOutput_redeemParams {γ : Type} {encIn : γ ↪ List Bool}
    {out : γ → IHAT.OmufOutput wordIhatTypes} {chal : γ → List Bool}
    (hout : ComputableInPolyTime out encIn encIhatOmufOutput)
    (hchal : ComputableInPolyTime chal encIn encBits) :
    ComputableInPolyTime (fun x => (out x).redeemParams (chal x)) encIn encIhatRedeemParams := by
  realize_ppt [IHAT.OmufOutput.redeemParams]

/-- `checkIhatRedeemRel` at `cfg.toTyped n ck` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_checkIhatRedeemRel (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck : γ → List Bool}
    {stmt : γ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool)}
    {wit : γ → IhatRedeemWit (List Bool) (List Bool) (List Bool) (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmt encIn encIhatRedeemStmt)
    (hwit : ComputableInPolyTime wit encIn encIhatRedeemWit) :
    ComputableInPolyTime (fun x =>
      checkIhatRedeemRel (C := wordIhatCarriers) (cfg.maxShowsCap (n x)) (cfg.maxAnchorsCap (n x))
        (cfg.deriveNf (n x)) (ihatBlindComOfWord cfg.com (n x) (ck x))
        (cfg.tag (n x) (ck x)) (cfg.sig.toScheme (n x)) (stmt x) (wit x))
      encIn encBool := by
  have hget : ComputableInPolyTime (fun x => (stmt x).anchors[(wit x).anchorIdx]?)
      encIn (encSilentOption encBits) :=
    ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  realize_ppt [checkIhatRedeemRel, ihatBlindComOfWord, blindComOfWord, WordSignatureScheme.toScheme]

private theorem findSome?_congr_mem {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.findSome?_cons, h a List.mem_cons_self]
    cases g a with
    | none => exact ih fun x hx => h x (List.mem_cons_of_mem a hx)
    | some _ => rfl

private theorem findBindingCollision_eq_zipIdx_findSome? {Msg Com Opening : Type}
    [DecidableEq Msg] [DecidableEq Com]
    (eval : Msg → Opening → Com) (xs : List (OpenedMsg Msg Opening)) :
    findBindingCollision eval xs =
      xs.zipIdx.findSome? fun (x, i) =>
        let cx := eval x.msg x.opening
        ((xs.drop (i + 1)).find? fun y =>
          decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = cx)).map fun y =>
            ⟨cx, x.msg, x.opening, y.msg, y.opening⟩ := by
  suffices ∀ (k : ℕ) (ys : List (OpenedMsg Msg Opening)),
      findBindingCollision eval ys =
        (ys.zipIdx k).findSome? fun (x, i) =>
          let cx := eval x.msg x.opening
          ((ys.drop (i + 1 - k)).find? fun y =>
            decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = cx)).map fun y =>
              ⟨cx, x.msg, x.opening, y.msg, y.opening⟩ by
    simpa only [Nat.sub_zero] using this 0 xs
  intro k ys
  induction ys generalizing k with
  | nil => rfl
  | cons x rest ih =>
    simp only [findBindingCollision, List.zipIdx_cons, List.findSome?_cons,
      show k + 1 - k = 1 by omega, List.drop_succ_cons, List.drop_zero]
    cases hfind : rest.find? (fun y =>
        decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = eval x.msg x.opening)) with
    | some y => rfl
    | none =>
      simp only [Option.map_none]
      rw [ih (k + 1)]
      refine findSome?_congr_mem fun ⟨z, i⟩ hmem => ?_
      have hge : k + 1 ≤ i := (List.mem_zipIdx hmem).1
      have hdrop : (x :: rest).drop (i + 1 - k) = rest.drop (i + 1 - (k + 1)) := by
        rw [show i + 1 - k = (i + 1 - (k + 1)) + 1 by omega, List.drop_succ_cons]
      simp only [hdrop]

/-- `findBindingCollision` mapped to raw word-binding tuples `(c, (m₀Word, o₀), (m₁Word, o₁))`
is polynomial-time computable for `ihatBlindComOfWord`. -/
theorem computableInPolyTime_findBindingCollision (Com : WordOpeningCommitment)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck : γ → List Bool}
    {opens : γ → List (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hopens : ComputableInPolyTime opens encIn (encList encIhatOpenedMsg)) :
    ComputableInPolyTime (fun x =>
      (findBindingCollision (ihatBlindComOfWord Com (n x) (ck x)).eval (opens x)).map fun col =>
        (col.commitment, (encIhatComMsg col.msg₀, col.opening₀),
          (encIhatComMsg col.msg₁, col.opening₁)))
      encIn (encSilentOption
        (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))) := by
  let encTuple :
      (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
    encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))
  have hzip : ComputableInPolyTime (fun x => (opens x).zipIdx)
      encIn (encList (encProd encIhatOpenedMsg encUnary)) :=
    (ComputableInPolyTime.zipIdx encIhatOpenedMsg).comp hopens
  have hsearch : ComputableInPolyTime (fun x =>
      (opens x).zipIdx.findSome? fun (a, i) =>
        let cx := Com.eval (n x) (ck x) (encIhatComMsg a.msg) a.opening
        (((opens x).drop (i + 1)).find? fun b =>
          decide (a.msg ≠ b.msg ∧
            Com.eval (n x) (ck x) (encIhatComMsg b.msg) b.opening = cx)).elim none fun b =>
          some (cx, (encIhatComMsg a.msg, a.opening), (encIhatComMsg b.msg, b.opening)))
      encIn (encSilentOption encTuple) := by
    refine ComputableInPolyTime.listFindSome?_with hzip ?_
    realize_ppt
  refine hsearch.of_enc_eq fun x => congrArg (encSilentOption encTuple) ?_
  rw [findBindingCollision_eq_zipIdx_findSome?, List.map_findSome?]
  congr 1
  funext ⟨a, i⟩
  dsimp only [Function.comp_apply, ihatBlindComOfWord, blindComOfWord]
  rw [Option.map_map,
    show ∀ {α β : Type} (f : α → β) (o : Option α),
      o.map f = o.elim none (fun y => some (f y)) from fun _ o => by cases o <;> rfl]
  exact congrArg
    (fun o : Option (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)) =>
      o.elim none fun b => some
        (Com.eval (n x) (ck x) (encIhatComMsg a.msg) a.opening,
          (encIhatComMsg a.msg, a.opening), (encIhatComMsg b.msg, b.opening)))
    (congrArg (fun p => ((opens x).drop (i + 1)).find? p)
      (funext fun _ => decide_eq_decide.mpr Iff.rfl))

/-- Deciding `List.Perm` on lists of bit strings is polynomial-time computable (used by
`IHAT.chalBindAccept` / `ihatChalBindSimAccept`). -/
@[fun_prop]
theorem computableInPolyTime_decide_perm_bits {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List (List Bool)}
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hys : ComputableInPolyTime ys encIn (encList encBits)) :
    ComputableInPolyTime (fun x => decide ((xs x).Perm (ys x))) encIn encBool := by
  have hcountX : ComputableInPolyTime (fun p : γ × List Bool => (xs p.1).count p.2)
      (encProd encIn encBits) encUnary :=
    ComputableInPolyTime.countWithInput (hxs.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hcountY : ComputableInPolyTime (fun p : γ × List Bool => (ys p.1).count p.2)
      (encProd encIn encBits) encUnary :=
    ComputableInPolyTime.countWithInput (hys.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have heqCount := ComputableInPolyTime.decide_eq' hcountX hcountY
  have hallX : ComputableInPolyTime
      (fun x => (xs x).all fun a => decide ((xs x).count a = (ys x).count a)) encIn encBool :=
    ComputableInPolyTime.allWith heqCount ComputableInPolyTime.id' hxs
  have hallY : ComputableInPolyTime
      (fun x => (ys x).all fun a => decide ((xs x).count a = (ys x).count a)) encIn encBool :=
    ComputableInPolyTime.allWith heqCount ComputableInPolyTime.id' hys
  have hcheck : ComputableInPolyTime (fun x =>
      ((xs x).all fun a => decide ((xs x).count a = (ys x).count a)) &&
      ((ys x).all fun a => decide ((xs x).count a = (ys x).count a))) encIn encBool := by
    realize_ppt
  refine hcheck.of_enc_eq fun x => congrArg encBool ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro hperm
    exact ⟨fun a _ => hperm.count_eq a, fun a _ => hperm.count_eq a⟩
  · intro ⟨hax, hay⟩
    rw [List.perm_iff_count]
    intro a
    by_cases hx : a ∈ xs x
    · exact hax a hx
    · by_cases hy : a ∈ ys x
      · exact hay a hy
      · rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr hy]

end PolyTimeHelpers

/-! ### 6. Shared word-level `SecretOpeningZK` oracle and experiment for IHAT -/

/-- Stateful word-level `SecretOpeningZK` oracle for `cfg.toTyped n ck` answering decoded
`WordIhatZKQuery` words with encoded `IhatZKSpec wordIhatCarriers` replies. -/
noncomputable def ihatSecretOpeningZKWordOracle (cfg : WordIhatConfig) (useSim : Bool)
    (n : ℕ) (ck : List Bool) (req : Unit × List Bool) :
    StateT (List (IhatComMsg (List Bool) (List Bool) × List Bool)) ProbComp (List Bool) :=
  let q := ihatZKQueryDecoder.decode req.2
  encIhatZKReplyFor q <$>
    secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim q

/-- Word-level multi-instance `SecretOpeningZK` experiment averaged over `ck ← cfg.com.keyGen n`,
running `D n ck` against `ihatSecretOpeningZKWordOracle cfg useSim n ck`. -/
noncomputable def ihatSecretOpeningZKWordGame (cfg : WordIhatConfig)
    (D : ℕ → List Bool → FunctionOracleComp Unit Bool) (useSim : Bool) (n : ℕ) :
    ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  Prod.fst <$> ((D n ck).runState (ihatSecretOpeningZKWordOracle cfg useSim n ck)).run []

/-! ### 7. Negative witness for `ihatSecretOpeningZKWordGame` -/

private example :
    let cfg : WordIhatConfig :=
      { sig :=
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
          { prove := fun _ _ _ _ => pure [true]
            simulate := fun _ _ _ => pure [false]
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
        maxAnchorsCap_polyTime := by realize_ppt }
    let qCom : WordIhatZKQuery := .commit ⟨[], []⟩
    let qPrv : WordIhatZKQuery := .prove [0] (.inl ⟨[], []⟩) (.inl ())
    let D : ℕ → List Bool → FunctionOracleComp Unit Bool := fun _ _ => do
      let _ ← ProbOracleComp.query ((), encIhatZKQuery qCom)
      let rep ← ProbOracleComp.query ((), encIhatZKQuery qPrv)
      return decide (rep = encIhatZKReplyFor qPrv (some (.inl [true])))
    Game.advantage (ProbComp.eval (ihatSecretOpeningZKWordGame cfg D false 0))
      (ProbComp.eval (ihatSecretOpeningZKWordGame cfg D true 0)) = 1 := by
  intro cfg qCom qPrv D
  have hne : encSilentOption encIhatZKProof (some (.inl [false])) ≠
      encSilentOption encIhatZKProof (some (.inl [true])) := by
    intro h
    have h1 := (encSilentOption encIhatZKProof).injective h
    cases Option.some.inj h1 |> Sum.inl.inj
  have hcom (useSim : Bool) :
      ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim 0 [] ((), encIhatZKQuery qCom) []) =
        PMF.pure (encIhatZKReplyFor qCom (0, []), [(⟨[], []⟩, [])]) := by
    dsimp only [ihatSecretOpeningZKWordOracle]
    rw [ihatZKQueryDecoder.decode_enc]
    change ProbComp.eval ((encIhatZKReplyFor qCom <$>
      secretOpeningZKOracle (cfg.toTyped 0 []).mint.com (ihatCombinedSys (cfg.toTyped 0 []))
        ihatMkWit useSim qCom).run []) = _
    rw [StateT.run_map]
    simp only [StateT.run, qCom, secretOpeningZKOracle, WordIhatConfig.toTyped,
      ihatBlindComOfWord, blindComOfWord, cfg, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map, List.length_nil, List.nil_append]
  have hprv (useSim : Bool) :
      ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim 0 [] ((), encIhatZKQuery qPrv)
          [(⟨[], []⟩, [])]) =
        PMF.pure (encIhatZKReplyFor qPrv (some (.inl (if useSim then [false] else [true]))),
          [(⟨[], []⟩, [])]) := by
    dsimp only [ihatSecretOpeningZKWordOracle]
    rw [ihatZKQueryDecoder.decode_enc]
    change ProbComp.eval ((encIhatZKReplyFor qPrv <$>
      secretOpeningZKOracle (cfg.toTyped 0 []).mint.com (ihatCombinedSys (cfg.toTyped 0 []))
        ihatMkWit useSim qPrv).run [(⟨[], []⟩, [])]) = _
    rw [StateT.run_map]
    cases useSim <;>
      simp only [StateT.run, qPrv, secretOpeningZKOracle, ihatCombinedSys, PresentationSystem.sum,
        WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem, ihatBlindComOfWord,
        blindComOfWord, IhatIssueRel, ihatMkWit, cfg, List.mapM_cons, List.mapM_nil,
        List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  have hreal : ProbComp.eval (ihatSecretOpeningZKWordGame cfg D false 0) = PMF.pure true := by
    simp only [ihatSecretOpeningZKWordGame, D, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      cfg, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.pure_map,
      hcom, hprv, Bool.false_eq_true, ↓reduceIte, decide_true]
  have hsim : ProbComp.eval (ihatSecretOpeningZKWordGame cfg D true 0) = PMF.pure false := by
    simp only [ihatSecretOpeningZKWordGame, D, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      cfg, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.pure_map,
      hcom, hprv, qPrv, ↓reduceIte, encIhatZKReplyFor, hne, decide_false]
  simp only [hreal, hsim, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.AnonymousToken.MintPresent
