/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACT
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Basic
import CslibFrontier.Tactic.SuppCases

/-!
# Generic Commit-and-Prove Anonymous Credit Tokens (`ACT`)

Instantiates the unmodified `Cslib.Crypto.AnonymousToken.ACT.Scheme` interface from a salted
`MintPresent.TagMint`, a spend `MintPresent.PresentationSystem`, and a deterministic nullifier
derivation map `deriveNf : ActComMsg NfSecret Context → Opening → Nullifier` (supporting both
squeezed `Com(t, r) → (c, nf)` derivation with `NfSecret = Unit` as in `vole-mole-rs`, and legacy
raw-nullifier derivation `fun m _ => m.nfSec`).

Two issuance modes are supported uniformly via `ActConfig.proofFreeIssue`:

* **Proof-free salted tagged issuance (`proofFreeIssue = true`):** `IssueProof := Unit`, trivial
  issuance relation `True`, issuer-sampled `salt ← mint.saltSample`, initial credit `c₀` bound
  into the salted five-argument tag `Tag(c, salt, isInit = true, c₀, ctxIss)` with committed
  balance `t = 0`, and spend relation enforcing `isInit = true → t = 0`.
* **Proof-bearing issuance (`proofFreeIssue = false`):** initial credit `c₀` committed inside
  `c = Com(nfSec, ctxIss, c₀, r)` with an issuance proof and tag `Tag(c, salt, false, 0, ctxIss)`
  (setting `Salt := Unit` recovers unsalted tagging).

## Scope

This module defines the generic Commit-and-Prove `ACT.Scheme` construction and proves modular
multi-round correctness across arbitrary spend-and-refund chains. Proof-free salted tagged
issuance (`proofFreeIssue = true`) and squeezed `(c, nf)` nullifier derivation align directly with
`vole-mole-rs` ([VoleMoleRs2026], commit `653e0e88`) while retaining full compatibility with the
earlier [VOLEACT2026] (`8869b725`) and [VoleMole2026] (`87af6871`) revisions. All algorithms live
in `ProbComp` without running-time certificates; security reductions are not proved here and are
tracked under `#7068`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActCarriers`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTypes`: bundled primitive carrier types and the
  induced publicly verifiable `ACT.Types`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActComMsg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActTagAttr`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueStmt`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendStmt`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActRefundState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActToken`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActPendingToken`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActPendingSpend`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueRequest`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueResponse`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendRequest`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendResponse`: protocol record and wire types.
* `Cslib.Crypto.AnonymousToken.MintPresent.actIssueAttr`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActIssueRel`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendRel`,
  `Cslib.Crypto.AnonymousToken.MintPresent.checkActSpendRel`: issuance and spend relations and
  decidable spend relation check.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActConfig`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actValidInitCredit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT`: configuration bundle and generic
  `ACT.Scheme` instantiation.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.checkActSpendRel_eq_true_iff`: the computable Boolean
  checker `checkActSpendRel` is equivalent to `ActSpendRel`.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_issueCorrect`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_spendCorrect`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_refundCorrect`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_correct`: modular multi-round
  correctness of `commitProveACT` from signature correctness and proof-system completeness.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Protocol Specification
  (`#issuance`, `#spending`).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], base commit-and-prove ACT construction.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026], `src/act/`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Carrier bundle, record types, and `ActConfig` -/

/-- Bundled primitive carrier types for a Commit-and-Prove ACT construction (mirrors `ACT.Types`
so definitions and theorems avoid 12 positional type parameters). Define concrete instances with
`abbrev` so typeclass search reduces field projections transparently. -/
structure ActCarriers : Type 1 where
  /-- Issuer public key (also used as `VK` since `commitProveACT` is publicly verifiable). -/
  PK : Type
  /-- Issuer secret signing key. -/
  SK : Type
  /-- Issuance context separating epochs or policies. -/
  Context : Type
  /-- Per-spend challenge bound into the spend proof statement. -/
  Challenge : Type
  /-- Secret nullifier seed committed inside `Com` (`= Nullifier` when `deriveNf = id`). -/
  NfSecret : Type
  /-- Public per-spend nullifier revealed during spending. -/
  Nullifier : Type
  /-- Blind commitment digest type. -/
  Com : Type
  /-- Secret commitment opening randomness type. -/
  Opening : Type
  /-- Per-signature issuer salt type (`Unit` for unsalted minting). -/
  Salt : Type
  /-- Target type signed by `mint.sig` (output of `mint.tag`). -/
  Target : Type
  /-- Issuer signature / trapdoor-preimage type. -/
  Sig : Type
  /-- Issuance proof type (`Unit` for proof-free tagged issuance). -/
  IssueProof : Type
  /-- Spend presentation proof type. -/
  SpendProof : Type

/-- Semantic message committed inside an ACT commitment `Com(nfSec, ctxIss, credit, r)`. -/
structure ActComMsg (NfSecret Context : Type) where
  /-- Secret nullifier seed (raw `nf` when `deriveNf = id`). -/
  nfSec : NfSecret
  /-- Issuance context bound into the commitment. -/
  ctxIss : Context
  /-- Committed credit balance `t` (`0` for proof-free initial tokens). -/
  credit : ℕ
  deriving DecidableEq

/-- Public attribute bound alongside commitment `c` and `salt` by
`Tag(c, salt, isInit, delta, ctxIss)`. -/
structure ActTagAttr (Context : Type) where
  /-- Initial-token flag (`true` for proof-free issuance, `false` for change/refund tokens). -/
  isInit : Bool
  /-- Issuer-assigned credit delta (`c₀` at proof-free issuance, `refund` at spend update). -/
  delta : ℕ
  /-- Issuance context bound into the tag (may be ignored by 2-argument proof-bearing tags). -/
  ctxIss : Context
  deriving DecidableEq

/-- Public statement for the ACT issuance proof system. -/
structure ActIssueStmt (Context Com : Type) where
  /-- Issuance context. -/
  ctxIss : Context
  /-- Initial credit amount `c₀`. -/
  initialCredits : ℕ
  /-- Blinded commitment `c`. -/
  c : Com
  deriving DecidableEq

/-- Private witness for the ACT issuance proof system. -/
structure ActIssueWit (NfSecret Opening : Type) where
  /-- Secret nullifier seed. -/
  nfSec : NfSecret
  /-- Commitment opening randomness. -/
  r : Opening
  deriving DecidableEq

/-- Public statement for the ACT spend presentation proof system. `chal` is bound into the statement
for fresh-statement simulation-extractability, even though `ActSpendRel` places no algebraic
constraint on `chal`. -/
structure ActSpendStmt (PK Context Challenge Nullifier Com : Type) where
  /-- Issuer public key. -/
  pk : PK
  /-- Issuance context. -/
  ctxIss : Context
  /-- Per-spend challenge bound into the spend transcript. -/
  chal : Challenge
  /-- Revealed nullifier of the spent token. -/
  nf : Nullifier
  /-- Public credit amount debited by this spend. -/
  debit : ℕ
  /-- Commitment to the successor (change) token state. -/
  cNext : Com
  deriving DecidableEq

/-- Private witness for the ACT spend presentation proof system. -/
structure ActSpendWit (NfSecret Opening Com Salt Sig : Type) where
  /-- Spent token's secret nullifier seed. -/
  nfSec : NfSecret
  /-- Spent token's committed credit `t`. -/
  t : ℕ
  /-- Spent token's commitment opening `r`. -/
  r : Opening
  /-- Spent token's tag-bound credit delta `x`. -/
  x : ℕ
  /-- Spent token's secret initial-token flag `is_init`. -/
  isInit : Bool
  /-- Spent token's commitment `c = Com(nfSec, ctxIss, t, r)`. -/
  c : Com
  /-- Issuer-sampled signing salt bound into `Tag(c, salt, isInit, x, ctxIss)`. -/
  salt : Salt
  /-- Issuer signature / preimage certifying `Tag(c, salt, isInit, x, ctxIss)`. -/
  s : Sig
  /-- Change token's fresh secret nullifier seed. -/
  nfSecNext : NfSecret
  /-- Change token's committed credit `t_next = t + x - debit`. -/
  tNext : ℕ
  /-- Change token's fresh commitment opening `r_next`. -/
  rNext : Opening
  deriving DecidableEq

/-- Authenticated server-side refund state returned by `verifySpend` and passed to `issueRefund`.
Carries `ctxIss` because `ACT.Scheme.issueRefund` does not take `ctxIss` separately, while
proof-free tagged issuance binds `ctxIss` into `Tag(cNext, salt, false, refund, ctxIss)`. -/
structure ActRefundState (Com Context : Type) where
  /-- Verified change-token commitment `c_next`. -/
  cNext : Com
  /-- Issuance context under which the spend was verified. -/
  ctxIss : Context
  deriving DecidableEq

/-- Finalized client ACT token holding committed credit `t` and tag-bound delta `x`. -/
structure ActToken (NfSecret Com Opening Salt Sig : Type) where
  /-- Secret nullifier seed. -/
  nfSec : NfSecret
  /-- Committed credit `t` (`≤ maxCredit`; `0` when `isInit = true`). -/
  t : ℕ
  /-- Secret commitment opening `r`. -/
  r : Opening
  /-- Tag-bound credit delta `x` (`≤ maxCredit`). -/
  x : ℕ
  /-- Whether this token is a proof-free initial token (`true`) or a change token (`false`). -/
  isInit : Bool
  /-- Cached commitment `c = Com(nfSec, ctxIss, t, r)`. -/
  c : Com
  /-- Issuer-sampled signing salt `salt`. -/
  salt : Salt
  /-- Issuer signature certifying `Tag(c, salt, isInit, x, ctxIss)`. -/
  s : Sig
  deriving DecidableEq

/-- Client one-shot pending issuance state awaiting an `ActIssueResponse`. -/
structure ActPendingToken (NfSecret Context Com Opening : Type) where
  /-- Fresh secret nullifier seed. -/
  nfSec : NfSecret
  /-- Fresh commitment opening `r`. -/
  r : Opening
  /-- Issuance context used to form `c`. -/
  ctxIss : Context
  /-- Cached commitment `c`. -/
  c : Com
  deriving DecidableEq

/-- Client one-shot pending spend state awaiting an optional `ActSpendResponse`. -/
structure ActPendingSpend (NfSecret Context Com Opening : Type) where
  /-- Change token's secret nullifier seed. -/
  nfSecNext : NfSecret
  /-- Change token's committed remaining balance `t_next`. -/
  tNext : ℕ
  /-- Change token's commitment opening `r_next`. -/
  rNext : Opening
  /-- Issuance context used to form `cNext`. -/
  ctxIss : Context
  /-- Cached change commitment `cNext`. -/
  cNext : Com
  deriving DecidableEq

/-- Wire issuance request `(c, proof)` (`proof = ()` gives a bare commitment in proof-free
mode). -/
structure ActIssueRequest (Com IssueProof : Type) where
  /-- Blinded initial commitment `c`. -/
  c : Com
  /-- Issuance proof (`Unit` in proof-free mode). -/
  proof : IssueProof
  deriving DecidableEq

/-- Wire issuance response `(amount, salt, sig)` pairing initial credit amount, issuer signing
salt, and issuer signature. -/
structure ActIssueResponse (Salt Sig : Type) where
  /-- Initial credit amount assigned or echoed by the issuer. -/
  amount : ℕ
  /-- Fresh issuer signing salt bound into the initial tag target. -/
  salt : Salt
  /-- Issuer signature on the initial tag target. -/
  sig : Sig
  deriving DecidableEq

/-- Wire spend request `(nf, debit, cNext, proof)`. -/
structure ActSpendRequest (Nullifier Com SpendProof : Type) where
  /-- Revealed nullifier of the spent token. -/
  nf : Nullifier
  /-- Credit amount debited (may be `0` for a refresh spend). -/
  debit : ℕ
  /-- Commitment to the change token. -/
  cNext : Com
  /-- Spend presentation proof. -/
  proof : SpendProof
  deriving DecidableEq

/-- Wire spend/refund response `(refund, salt, sig)`. -/
structure ActSpendResponse (Salt Sig : Type) where
  /-- Refund amount granted onto `cNext`. -/
  refund : ℕ
  /-- Fresh issuer signing salt bound into `Tag(cNext, salt, false, refund, ctxIss)`. -/
  salt : Salt
  /-- Issuer signature on `Tag(cNext, salt, false, refund, ctxIss)`. -/
  sig : Sig
  deriving DecidableEq

/-- `ACT.Types` induced by `C : ActCarriers` (publicly verifiable: `VK := C.PK`). -/
abbrev actTypes (C : ActCarriers) : ACT.Types where
  PK := C.PK
  VK := C.PK
  SK := C.SK
  Context := C.Context
  Challenge := C.Challenge
  Nullifier := C.Nullifier
  PendingToken := ActPendingToken C.NfSecret C.Context C.Com C.Opening
  Token := ActToken C.NfSecret C.Com C.Opening C.Salt C.Sig
  PendingSpend := ActPendingSpend C.NfSecret C.Context C.Com C.Opening
  RefundState := ActRefundState C.Com C.Context
  IssueRequest := ActIssueRequest C.Com C.IssueProof
  IssueResponse := ActIssueResponse C.Salt C.Sig
  SpendRequest := ActSpendRequest C.Nullifier C.Com C.SpendProof
  SpendResponse := ActSpendResponse C.Salt C.Sig

/-- Tag attribute signed during initial issuance of `c₀` credits under `ctxIss`. -/
@[expose] def actIssueAttr {Context : Type} (proofFreeIssue : Bool) (c₀ : ℕ) (ctxIss : Context) :
    ActTagAttr Context :=
  if proofFreeIssue then ⟨true, c₀, ctxIss⟩ else ⟨false, 0, ctxIss⟩

/-- Exact semantic issuance relation: trivially `True` in proof-free tagged issuance mode, and
`c = Com(nfSec, ctxIss, c₀, r) ∧ c₀ ≤ maxCredit` in proof-bearing issuance mode. -/
@[expose] def ActIssueRel {C : ActCarriers} (maxCredit : ℕ) (proofFreeIssue : Bool)
    (com : BlindCom (ActComMsg C.NfSecret C.Context) C.Com C.Opening)
    (stmt : ActIssueStmt C.Context C.Com) (wit : ActIssueWit C.NfSecret C.Opening) : Prop :=
  if proofFreeIssue then True
  else stmt.initialCredits ≤ maxCredit ∧
    com.eval ⟨wit.nfSec, stmt.ctxIss, stmt.initialCredits⟩ wit.r = stmt.c

instance {C : ActCarriers} [DecidableEq C.Com] (maxCredit : ℕ) (proofFreeIssue : Bool)
    (com : BlindCom (ActComMsg C.NfSecret C.Context) C.Com C.Opening)
    (stmt : ActIssueStmt C.Context C.Com) (wit : ActIssueWit C.NfSecret C.Opening) :
    Decidable (ActIssueRel maxCredit proofFreeIssue com stmt wit) :=
  match proofFreeIssue with
  | false => inferInstanceAs (Decidable (_ ∧ _))
  | true => isTrue trivial

/-- Exact semantic spend relation combining range bounds, non-wrapping balance conservation, the
initial-token guard, nullifier derivation, commitment openings, and salted issuer signature
verification. All four credit values `t, x, tNext, debit` are individually bounded by `maxCredit`,
while `t + x = tNext + debit` holds exactly in `ℕ` (allowing `t + x` up to `2 * maxCredit` and
allowing `debit = 0`). -/
structure ActSpendRel {C : ActCarriers} (maxCredit : ℕ) (proofFreeIssue : Bool)
    (deriveNf : ActComMsg C.NfSecret C.Context → C.Opening → C.Nullifier)
    (com : BlindCom (ActComMsg C.NfSecret C.Context) C.Com C.Opening)
    (tag : C.Com → C.Salt → ActTagAttr C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
    (wit : ActSpendWit C.NfSecret C.Opening C.Com C.Salt C.Sig) : Prop where
  /-- Old committed credit fits in `[0, maxCredit]`. -/
  t_le : wit.t ≤ maxCredit
  /-- Old tag-bound delta fits in `[0, maxCredit]`. -/
  x_le : wit.x ≤ maxCredit
  /-- New committed change credit fits in `[0, maxCredit]`. -/
  tNext_le : wit.tNext ≤ maxCredit
  /-- Public debit fits in `[0, maxCredit]`. -/
  debit_le : stmt.debit ≤ maxCredit
  /-- Exact non-wrapping balance conservation `t + x = tNext + debit`. -/
  balance_eq : wit.t + wit.x = wit.tNext + stmt.debit
  /-- Proof-free mode enforces `isInit = true → t = 0`; proof-bearing mode fixes
  `isInit = false`. -/
  init_guard : if proofFreeIssue then (wit.isInit = true → wit.t = 0) else wit.isInit = false
  /-- Revealed nullifier matches `deriveNf ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r`. -/
  nf_eq : deriveNf ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = stmt.nf
  /-- Old commitment opens to `(nfSec, ctxIss, t)` under `r`. -/
  com_eq : com.eval ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = wit.c
  /-- Issuer signature verifies on `tag c salt (isInit, x, ctxIss)`. -/
  sig_valid :
    sig.verify stmt.pk (tag wit.c wit.salt ⟨wit.isInit, wit.x, stmt.ctxIss⟩) wit.s = true
  /-- New commitment `cNext` opens to `(nfSecNext, ctxIss, tNext)` under `rNext`. -/
  comNext_eq : com.eval ⟨wit.nfSecNext, stmt.ctxIss, wit.tNext⟩ wit.rNext = stmt.cNext

/-- Computable Boolean check equivalent to `ActSpendRel`. -/
@[expose] def checkActSpendRel {C : ActCarriers} [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (maxCredit : ℕ) (proofFreeIssue : Bool)
    (deriveNf : ActComMsg C.NfSecret C.Context → C.Opening → C.Nullifier)
    (com : BlindCom (ActComMsg C.NfSecret C.Context) C.Com C.Opening)
    (tag : C.Com → C.Salt → ActTagAttr C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
    (wit : ActSpendWit C.NfSecret C.Opening C.Com C.Salt C.Sig) : Bool :=
  decide (wit.t ≤ maxCredit) &&
  decide (wit.x ≤ maxCredit) &&
  decide (wit.tNext ≤ maxCredit) &&
  decide (stmt.debit ≤ maxCredit) &&
  decide (wit.t + wit.x = wit.tNext + stmt.debit) &&
  (if proofFreeIssue then (!wit.isInit || decide (wit.t = 0)) else !wit.isInit) &&
  decide (deriveNf ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = stmt.nf) &&
  decide (com.eval ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = wit.c) &&
  sig.verify stmt.pk (tag wit.c wit.salt ⟨wit.isInit, wit.x, stmt.ctxIss⟩) wit.s &&
  decide (com.eval ⟨wit.nfSecNext, stmt.ctxIss, wit.tNext⟩ wit.rNext = stmt.cNext)

/-- `checkActSpendRel` accepts iff the witness satisfies `ActSpendRel`. -/
theorem checkActSpendRel_eq_true_iff {C : ActCarriers} [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (maxCredit : ℕ) (proofFreeIssue : Bool)
    (deriveNf : ActComMsg C.NfSecret C.Context → C.Opening → C.Nullifier)
    (com : BlindCom (ActComMsg C.NfSecret C.Context) C.Com C.Opening)
    (tag : C.Com → C.Salt → ActTagAttr C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
    (wit : ActSpendWit C.NfSecret C.Opening C.Com C.Salt C.Sig) :
    checkActSpendRel maxCredit proofFreeIssue deriveNf com tag sig stmt wit = true ↔
      ActSpendRel maxCredit proofFreeIssue deriveNf com tag sig stmt wit := by
  have hinit :
      ((if proofFreeIssue then (!wit.isInit || decide (wit.t = 0)) else !wit.isInit) = true) ↔
        (if proofFreeIssue then (wit.isInit = true → wit.t = 0) else wit.isInit = false) := by
    cases proofFreeIssue <;> cases wit.isInit <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true,
        Bool.true_or, Bool.false_or, decide_eq_true_eq, true_implies, false_implies]
  simp only [checkActSpendRel, Bool.and_eq_true, decide_eq_true_eq, hinit]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, htn⟩, hd⟩, hbal⟩, hi⟩, hnf⟩, hc⟩, hsig⟩, hcn⟩
    exact ⟨ht, hx, htn, hd, hbal, hi, hnf, hc, hsig, hcn⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.t_le, h.x_le⟩, h.tNext_le⟩, h.debit_le⟩, h.balance_eq⟩,
      h.init_guard⟩, h.nf_eq⟩, h.com_eq⟩, h.sig_valid⟩, h.comNext_eq⟩

/-- Configuration bundle for the generic Commit-and-Prove ACT scheme. -/
structure ActConfig (C : ActCarriers) where
  /-- Maximum representable single-field credit value, satisfying `1 ≤ maxCredit` (e.g.
  `2^64 - 1`). -/
  maxCredit : ℕ
  /-- The maximum credit balance is at least `1`. -/
  maxCredit_pos : 1 ≤ maxCredit
  /-- Sampler for fresh secret nullifier seeds (`pure ()` in squeezed-nullifier mode). -/
  nfSecretGen : ProbComp C.NfSecret
  /-- Deterministic nullifier derivation from committed message and opening
  (`fun m _ => m.nfSec` for raw-nullifier mode, or squeezed `Com(t, r).2` in `vole-mole-rs`). -/
  deriveNf : ActComMsg C.NfSecret C.Context → C.Opening → C.Nullifier
  /-- `true` for proof-free tagged issuance; `false` for proof-bearing issuance. -/
  proofFreeIssue : Bool := true
  /-- Underlying salted commit-tag-sign-issue layer. -/
  mint : TagMint C.PK C.SK (ActComMsg C.NfSecret C.Context) C.Com C.Opening C.Salt
    (ActTagAttr C.Context) C.Target C.Sig
    (ActIssueStmt C.Context C.Com) (ActIssueWit C.NfSecret C.Opening) C.IssueProof
  /-- Spend presentation proof system. -/
  spendSys : PresentationSystem
    (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
    (ActSpendWit C.NfSecret C.Opening C.Com C.Salt C.Sig) C.SpendProof
  /-- `spendSys.rel` matches `ActSpendRel` identically. -/
  spendRel_iff : ∀ stmt wit,
    spendSys.rel stmt wit ↔
      ActSpendRel maxCredit proofFreeIssue deriveNf mint.com mint.tag mint.sig stmt wit
  /-- `mint.issueProof.rel` matches `ActIssueRel` identically in both modes, so
  `issueProof.Complete` applies uniformly. -/
  issueRel_iff : ∀ stmt wit,
    mint.issueProof.rel stmt wit ↔ ActIssueRel maxCredit proofFreeIssue mint.com stmt wit

/-- Initial-credit range guard: proof-free mode allows `c₀ = 0` (`c₀ ≤ maxCredit`), while
proof-bearing mode enforces `0 < c₀ ≤ maxCredit`. (All `ACT` security games additionally guard
`0 < c₀ ∧ c₀ ≤ maxCredit` before invoking `issueReq`/`issueResp`.) -/
@[expose] def actValidInitCredit {C : ActCarriers} (cfg : ActConfig C) (c₀ : ℕ) : Bool :=
  (cfg.proofFreeIssue || decide (0 < c₀)) && decide (c₀ ≤ cfg.maxCredit)

/-- Generic Commit-and-Prove ACT construction directly instantiating `ACT.Scheme (actTypes C)`.
* `finalizeIssue` checks `resp.amount = c₀` so a malicious issuer cannot misreport the tracked
  initial balance.
* `spendReq` and `verifySpend` allow `debit = 0` (refresh spends), and allow
  `tok.t + tok.x > maxCredit` provided `debit ≤ maxCredit` and
  `tok.t + tok.x - debit ≤ maxCredit`.
* `finalizeSpend` checks only `resp.refund ≤ maxCredit` (not rejecting
  `tNext + refund > maxCredit`). -/
@[expose] def commitProveACT {C : ActCarriers} [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) : ACT.Scheme (actTypes C) where
  maxCredit := cfg.maxCredit
  maxCredit_pos := cfg.maxCredit_pos
  componentwise := true
  keyGen := (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen
  issueReq c₀ ctxIss :=
    if !actValidInitCredit cfg c₀ then pure none
    else do
      let nfSec ← cfg.nfSecretGen
      let r ← cfg.mint.com.openSample
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let c := cfg.mint.com.eval ⟨nfSec, ctxIss, tInit⟩ r
      let pf ← cfg.mint.issueProof.prove ⟨ctxIss, c₀, c⟩ ⟨nfSec, r⟩
      return some (⟨nfSec, r, ctxIss, c⟩, ⟨c, pf⟩)
  issueResp sk req c₀ ctxIss :=
    if !actValidInitCredit cfg c₀ then pure none
    else if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof then pure none
    else do
      let salt ← cfg.mint.saltSample
      let σ ← cfg.mint.sig.sign sk
        (cfg.mint.tag req.c salt (actIssueAttr cfg.proofFreeIssue c₀ ctxIss))
      return some ⟨c₀, salt, σ⟩
  finalizeIssue pend pk c₀ ctxIss resp :=
    if decide (resp.amount = c₀ ∧ pend.ctxIss = ctxIss) && actValidInitCredit cfg c₀ &&
        cfg.mint.sig.verify pk
          (cfg.mint.tag pend.c resp.salt (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) resp.sig then
      let t := if cfg.proofFreeIssue then 0 else c₀
      let x := if cfg.proofFreeIssue then c₀ else 0
      some ⟨pend.nfSec, t, pend.r, x, cfg.proofFreeIssue, pend.c, resp.salt, resp.sig⟩
    else none
  balance tok := tok.t + tok.x
  spendReq tok pk ctxIss chal debit :=
    let initOk : Bool :=
      if cfg.proofFreeIssue then !tok.isInit || decide (tok.t = 0) else !tok.isInit
    if !(decide (tok.t ≤ cfg.maxCredit ∧ tok.x ≤ cfg.maxCredit ∧ debit ≤ cfg.maxCredit ∧
            debit ≤ tok.t + tok.x ∧ tok.t + tok.x - debit ≤ cfg.maxCredit) &&
        initOk &&
        decide (cfg.mint.com.eval ⟨tok.nfSec, ctxIss, tok.t⟩ tok.r = tok.c) &&
        cfg.mint.sig.verify pk (cfg.mint.tag tok.c tok.salt ⟨tok.isInit, tok.x, ctxIss⟩) tok.s) then
      pure none
    else do
      let nfSecNext ← cfg.nfSecretGen
      let rNext ← cfg.mint.com.openSample
      let tNext := tok.t + tok.x - debit
      let cNext := cfg.mint.com.eval ⟨nfSecNext, ctxIss, tNext⟩ rNext
      let nf := cfg.deriveNf ⟨tok.nfSec, ctxIss, tok.t⟩ tok.r
      let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
        ⟨pk, ctxIss, chal, nf, debit, cNext⟩
      let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Salt C.Sig :=
        ⟨tok.nfSec, tok.t, tok.r, tok.x, tok.isInit, tok.c, tok.salt, tok.s,
          nfSecNext, tNext, rNext⟩
      let pf ← cfg.spendSys.prove stmt wit
      return some (⟨nfSecNext, tNext, rNext, ctxIss, cNext⟩, ⟨nf, debit, cNext, pf⟩)
  verifySpend vk req ctxIss chal :=
    if decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨vk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof then
      some ⟨req.nf, req.debit, ⟨req.cNext, ctxIss⟩⟩
    else none
  issueRefund sk refSt refund :=
    if !decide (refund ≤ cfg.maxCredit) then pure none
    else do
      let salt ← cfg.mint.saltSample
      let σ ← cfg.mint.sig.sign sk (cfg.mint.tag refSt.cNext salt ⟨false, refund, refSt.ctxIss⟩)
      return some ⟨refund, salt, σ⟩
  parseRefund resp := some resp.refund
  finalizeSpend psp pk ctxIss resp :=
    if decide (psp.ctxIss = ctxIss ∧ resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk
          (cfg.mint.tag psp.cNext resp.salt ⟨false, resp.refund, ctxIss⟩) resp.sig then
      some ⟨psp.nfSecNext, psp.tNext, psp.rNext, resp.refund, false, psp.cNext, resp.salt, resp.sig⟩
    else none

/-! ### Modular multi-round correctness -/

section Correctness

variable {C : ActCarriers} [DecidableEq C.Context] [DecidableEq C.Com]

omit [DecidableEq C.Context] [DecidableEq C.Com] in
private lemma actValidInitCredit_eq_true (cfg : ActConfig C) {c₀ : ℕ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ cfg.maxCredit) :
    actValidInitCredit cfg c₀ = true := by
  simp only [actValidInitCredit, hc₀_pos, hc₀_le, decide_true, Bool.or_true, Bool.and_true]

/-- Invariant satisfied by every reachable token of `commitProveACT cfg`. -/
private structure ActTokenInv (cfg : ActConfig C)
    (kt : ACT.KeyTriple (actTypes C).PK (actTypes C).VK (actTypes C).SK)
    (ctxIss : (actTypes C).Context) (bal : ℕ)
    (tok : (actTypes C).Token) : Prop where
  keyGen_mem : (kt.pk, kt.sk) ∈ (ProbComp.eval cfg.mint.sig.keyGen).support
  vk_eq_pk : kt.vk = kt.pk
  t_le : tok.t ≤ cfg.maxCredit
  x_le : tok.x ≤ cfg.maxCredit
  bal_eq : tok.t + tok.x = bal
  initOk : (if cfg.proofFreeIssue then !tok.isInit || decide (tok.t = 0) else !tok.isInit) = true
  com_eq : cfg.mint.com.eval ⟨tok.nfSec, ctxIss, tok.t⟩ tok.r = tok.c
  sig_valid :
    cfg.mint.sig.verify kt.pk (cfg.mint.tag tok.c tok.salt ⟨tok.isInit, tok.x, ctxIss⟩) tok.s =
      true

omit [DecidableEq C.Context] in
private lemma spendReq_guard_eq_true (cfg : ActConfig C)
    {kt : ACT.KeyTriple (actTypes C).PK (actTypes C).VK (actTypes C).SK}
    {ctxIss : (actTypes C).Context} {bal debit : ℕ} {tok : (actTypes C).Token}
    (hinv : ActTokenInv cfg kt ctxIss bal tok)
    (hdebit_le : debit ≤ bal ∧ debit ≤ cfg.maxCredit ∧ bal - debit ≤ cfg.maxCredit) :
    (decide (tok.t ≤ cfg.maxCredit ∧ tok.x ≤ cfg.maxCredit ∧
        debit ≤ cfg.maxCredit ∧ debit ≤ tok.t + tok.x ∧
        tok.t + tok.x - debit ≤ cfg.maxCredit) &&
      (if cfg.proofFreeIssue then !tok.isInit || decide (tok.t = 0) else !tok.isInit) &&
      decide (cfg.mint.com.eval ⟨tok.nfSec, ctxIss, tok.t⟩ tok.r = tok.c) &&
      cfg.mint.sig.verify kt.pk (cfg.mint.tag tok.c tok.salt ⟨tok.isInit, tok.x, ctxIss⟩) tok.s) =
      true := by
  have hbalEq := hinv.bal_eq
  obtain ⟨_, _, _⟩ := hdebit_le
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hinv.t_le, hinv.x_le, by omega, by omega, by omega⟩, hinv.initOk⟩,
    hinv.com_eq⟩, hinv.sig_valid⟩

private lemma reachableToken_inv (cfg : ActConfig C)
    {kt : ACT.KeyTriple (actTypes C).PK (actTypes C).VK (actTypes C).SK}
    {ctxIss : (actTypes C).Context} {bal : ℕ}
    {tok : (actTypes C).Token}
    (htok : (commitProveACT cfg).ReachableToken kt ctxIss bal tok) :
    ActTokenInv cfg kt ctxIss bal tok := by
  induction htok with
  | @of_issue c₀ pending req resp tok hkey hc₀_pos hc₀_le hreq _ hfin =>
    change c₀ ≤ cfg.maxCredit at hc₀_le
    have hval := actValidInitCredit_eq_true cfg hc₀_pos hc₀_le
    supp_cases hkey [commitProveACT] with ⟨kp, hkp, rfl⟩
    supp_cases hreq [commitProveACT, hval, Bool.not_true, Bool.false_eq_true]
    cases hpf : cfg.proofFreeIssue <;>
      simp only [commitProveACT, hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte] at hfin
    · split at hfin
      · rename_i hcond
        cases hfin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hkp, rfl, hc₀_le, Nat.zero_le _, add_zero _, by simp [hpf], rfl, hcond.2⟩
      · cases hfin
    · split at hfin
      · rename_i hcond
        cases hfin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hkp, rfl, Nat.zero_le _, hc₀_le, zero_add _, by simp [hpf], rfl, hcond.2⟩
      · cases hfin
  | @of_spend_refund bal debit refund chal tok tok' psp sreq vs sresp hprev _ hdebit_le hcap
      hsreq _ href hfin ih =>
    change refund ≤ cfg.maxCredit at hcap
    change debit ≤ bal ∧ debit ≤ cfg.maxCredit ∧ bal - debit ≤ cfg.maxCredit at hdebit_le
    have hrem := hdebit_le.2.2
    have hbalEq := ih.bal_eq
    have hguard := spendReq_guard_eq_true cfg ih hdebit_le
    supp_cases hsreq [commitProveACT, hguard, Bool.not_true, Bool.false_eq_true]
    have hhref : refund ≤ cfg.maxCredit := by omega
    supp_cases href [commitProveACT, hhref, decide_true, Bool.not_true, Bool.false_eq_true]
    dsimp only [commitProveACT] at hfin
    split at hfin
    · rename_i hcond
      cases hfin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨ih.keyGen_mem, ih.vk_eq_pk, by dsimp only; omega, hhref, by dsimp only; omega,
        ?_, rfl, hcond.2⟩
      cases cfg.proofFreeIssue <;> rfl
    · cases hfin

/-- Issuance-phase correctness of `commitProveACT`. Note `cfg.mint.issueProof.Complete` is required
in both modes (for proof-free `issueProof.verify := fun _ _ => true`, it is trivial by `rfl`). -/
theorem commitProveACT_issueCorrect (cfg : ActConfig C)
    (hSig : cfg.mint.sig.Correct) (hIss : cfg.mint.issueProof.Complete) :
    (commitProveACT cfg).IssueCorrect := by
  have hissRel (c₀ : ℕ) (ctxIss : C.Context) (nfSec : C.NfSecret) (r : C.Opening)
      (hc₀_le : c₀ ≤ cfg.maxCredit) :
      cfg.mint.issueProof.rel
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩
        ⟨nfSec, r⟩ := by
    rw [cfg.issueRel_iff]
    cases cfg.proofFreeIssue
    · exact ⟨hc₀_le, rfl⟩
    · trivial
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ ctxIss ireq? hc₀_pos hc₀_le hreq
    change c₀ ≤ cfg.maxCredit at hc₀_le
    have hval := actValidInitCredit_eq_true cfg hc₀_pos hc₀_le
    supp_cases hreq [commitProveACT, hval, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, _, rfl⟩
  · intro kt c₀ ctxIss pending req iresp? _ hc₀_pos hc₀_le hreq hresp
    change c₀ ≤ cfg.maxCredit at hc₀_le
    have hval := actValidInitCredit_eq_true cfg hc₀_pos hc₀_le
    supp_cases hreq [commitProveACT, hval, Bool.not_true, Bool.false_eq_true]
      with ⟨nfSec, _, r, _, pf, hpf, hpair⟩
    cases hpair
    have hver := hIss _ _ (hissRel c₀ ctxIss nfSec r hc₀_le) pf hpf
    supp_cases hresp [commitProveACT, hval, hver, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · intro kt c₀ ctxIss pending req iresp hkey hc₀_pos hc₀_le hreq hresp
    change c₀ ≤ cfg.maxCredit at hc₀_le
    have hval := actValidInitCredit_eq_true cfg hc₀_pos hc₀_le
    supp_cases hkey [commitProveACT] with ⟨kp, hkp, rfl⟩
    supp_cases hreq [commitProveACT, hval, Bool.not_true, Bool.false_eq_true]
      with ⟨nfSec, _, r, _, pf, hpf, hpair⟩
    cases hpair
    have hver := hIss _ _ (hissRel c₀ ctxIss nfSec r hc₀_le) pf hpf
    supp_cases hresp [commitProveACT, hval, hver, Bool.not_true, Bool.false_eq_true]
      with ⟨salt, _, σ, hσ, hrespEq⟩
    cases hrespEq
    have hsig := hSig kp hkp _ σ hσ
    refine ⟨⟨nfSec, if cfg.proofFreeIssue then 0 else c₀, r,
      if cfg.proofFreeIssue then c₀ else 0, cfg.proofFreeIssue,
      cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r, salt, σ⟩, ?_, ?_⟩
    · simp only [commitProveACT, hval, hsig, decide_true, and_self, Bool.and_true, ↓reduceIte]
    · cases cfg.proofFreeIssue <;> simp [commitProveACT]

/-- Spend-phase correctness of `commitProveACT` across arbitrary reachable multi-round tokens. -/
theorem commitProveACT_spendCorrect (cfg : ActConfig C)
    (hSpend : cfg.spendSys.Complete) :
    (commitProveACT cfg).SpendCorrect := by
  refine ⟨?_, ?_⟩
  · intro kt ctxIss bal tok chal debit sreq? htok _ hdebit_le hsreq
    have hguard := spendReq_guard_eq_true cfg (reachableToken_inv cfg htok) hdebit_le
    supp_cases hsreq [commitProveACT, hguard, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, _, rfl⟩
  · intro kt ctxIss bal tok chal debit psp sreq htok _ hdebit_le hsreq
    have hinv := reachableToken_inv cfg htok
    have hbalEq := hinv.bal_eq
    change debit ≤ bal ∧ debit ≤ cfg.maxCredit ∧ bal - debit ≤ cfg.maxCredit at hdebit_le
    have hdebit := hdebit_le.1
    have hbound := hdebit_le.2.1
    have hrem := hdebit_le.2.2
    have hguard := spendReq_guard_eq_true cfg hinv hdebit_le
    supp_cases hsreq [commitProveACT, hguard, Bool.not_true, Bool.false_eq_true]
      with ⟨nfSecNext, _, rNext, _, pf, hpf, hpair⟩
    cases hpair
    have hinit : if cfg.proofFreeIssue then (tok.isInit = true → tok.t = 0)
        else tok.isInit = false := by
      have hi := hinv.initOk
      cases hpfMode : cfg.proofFreeIssue <;> cases his : tok.isInit <;>
        simp only [hpfMode, his, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
          Bool.false_or, decide_eq_true_eq, true_implies, false_implies] at hi ⊢
      exact hi
    have hver := hSpend _ _
      ((cfg.spendRel_iff _ _).mpr ⟨hinv.t_le, hinv.x_le, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, hinit, rfl, hinv.com_eq, hinv.sig_valid, rfl⟩)
      pf hpf
    refine ⟨⟨cfg.deriveNf ⟨tok.nfSec, ctxIss, tok.t⟩ tok.r, debit,
      ⟨cfg.mint.com.eval ⟨nfSecNext, ctxIss, tok.t + tok.x - debit⟩ rNext, ctxIss⟩⟩, ?_, rfl⟩
    simp only [commitProveACT, hinv.vk_eq_pk, show debit ≤ cfg.maxCredit by omega, decide_true,
      hver, Bool.and_true, ↓reduceIte]

/-- Refund-phase correctness of `commitProveACT`. -/
theorem commitProveACT_refundCorrect (cfg : ActConfig C)
    (hSig : cfg.mint.sig.Correct) :
    (commitProveACT cfg).RefundCorrect := by
  have unpack {kt ctxIss remBal psp refSt}
      (hpend : (commitProveACT cfg).ReachablePendingSpend kt ctxIss remBal psp refSt) :
      (kt.pk, kt.sk) ∈ (ProbComp.eval cfg.mint.sig.keyGen).support ∧
      psp.tNext = remBal ∧ psp.ctxIss = ctxIss ∧ refSt = ⟨psp.cNext, ctxIss⟩ := by
    cases hpend with
    | intro htok _ hdebit_le hsreq hver =>
      have hinv := reachableToken_inv cfg htok
      have hbalEq := hinv.bal_eq
      have hguard := spendReq_guard_eq_true cfg hinv hdebit_le
      supp_cases hsreq [commitProveACT, hguard, Bool.not_true, Bool.false_eq_true]
      dsimp only [commitProveACT] at hver
      split at hver
      · cases hver
        exact ⟨hinv.keyGen_mem, by dsimp only; omega, rfl, rfl⟩
      · cases hver
  refine ⟨?_, ?_, ?_⟩
  · intro kt ctxIss remBal psp refSt refund sresp? _ hcap href
    change refund ≤ cfg.maxCredit at hcap
    have hle : refund ≤ cfg.maxCredit := by omega
    supp_cases href [commitProveACT, hle, decide_true, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · intro kt ctxIss remBal psp refSt refund sresp _ hcap href
    change refund ≤ cfg.maxCredit at hcap
    have hle : refund ≤ cfg.maxCredit := by omega
    supp_cases href [commitProveACT, hle, decide_true, Bool.not_true, Bool.false_eq_true]
    rfl
  · intro kt ctxIss remBal psp refSt refund sresp hpend hcap href
    change refund ≤ cfg.maxCredit at hcap
    obtain ⟨hkp, htNext, hctx, rfl⟩ := unpack hpend
    have hle : refund ≤ cfg.maxCredit := by omega
    supp_cases href [commitProveACT, hle, decide_true, Bool.not_true, Bool.false_eq_true]
      with ⟨salt, _, σ, hσ, hrespEq⟩
    cases hrespEq
    have hsig := hSig (kt.pk, kt.sk) hkp _ σ hσ
    refine ⟨⟨psp.nfSecNext, psp.tNext, psp.rNext, refund, false, psp.cNext, salt, σ⟩, ?_, ?_⟩
    · simp only [commitProveACT, hctx, hle, and_self, decide_true, hsig, Bool.and_true, ↓reduceIte]
    · simp only [commitProveACT, htNext]

/-- Full modular multi-round ACT correctness of `commitProveACT`. -/
theorem commitProveACT_correct (cfg : ActConfig C)
    (hSig : cfg.mint.sig.Correct) (hIss : cfg.mint.issueProof.Complete)
    (hSpend : cfg.spendSys.Complete) :
    (commitProveACT cfg).Correct :=
  { toIssueCorrect := commitProveACT_issueCorrect cfg hSig hIss
    toSpendCorrect := commitProveACT_spendCorrect cfg hSpend
    toRefundCorrect := commitProveACT_refundCorrect cfg hSig }

end Correctness

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Bool, Challenge := ℕ, NfSecret := ℕ, Nullifier := ℕ,
        Com := ActComMsg ℕ Bool, Opening := Unit, Salt := Unit,
        Target := ActComMsg ℕ Bool × ActTagAttr Bool,
        Sig := Unit, IssueProof := Unit,
        SpendProof := ActSpendWit ℕ Unit (ActComMsg ℕ Bool) Unit Unit }
    let derive : ActComMsg ℕ Bool → Unit → ℕ := fun m _ => m.nfSec
    let mkCfg (pf : Bool) : ActConfig C :=
      { maxCredit := 10
        maxCredit_pos := by decide
        nfSecretGen := pure 0
        deriveNf := derive
        proofFreeIssue := pf
        mint :=
          { com := ⟨pure (), fun m _ => m⟩
            saltSample := pure ()
            tag := fun c _ attr => ⟨c, attr⟩
            sig := ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            issueProof :=
              { rel := fun stmt wit =>
                  ActIssueRel (C := C) 10 pf ⟨pure (), fun m _ => m⟩ stmt wit
                prove := fun _ _ => pure ()
                verify := fun _ _ => true
                simProve := fun _ => pure () } }
        spendSys :=
          { rel := fun stmt wit =>
              ActSpendRel (C := C) 10 pf derive ⟨pure (), fun m _ => m⟩
                (fun c _ attr => ⟨c, attr⟩)
                ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩ stmt wit
            prove := fun _ wit => pure wit
            verify := fun stmt wit =>
              checkActSpendRel (C := C) 10 pf derive ⟨pure (), fun m _ => m⟩
                (fun c _ attr => ⟨c, attr⟩)
                ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩ stmt wit
            simProve := fun _ => pure ⟨0, 0, (), 0, false, ⟨0, false, 0⟩, (), (), 0, 0, ()⟩ }
        spendRel_iff := fun _ _ => Iff.rfl
        issueRel_iff := fun _ _ => Iff.rfl }
    let cfgPF := mkCfg true
    let cfgPB := mkCfg false
    let c₀ : ActComMsg ℕ Bool := ⟨1, true, 0⟩
    let cNext : ActComMsg ℕ Bool := ⟨2, true, 3⟩
    let stmt : ActSpendStmt Unit Bool ℕ ℕ (ActComMsg ℕ Bool) := ⟨(), true, 7, 1, 2, cNext⟩
    let goodWit : ActSpendWit ℕ Unit (ActComMsg ℕ Bool) Unit Unit :=
      ⟨1, 0, (), 5, true, c₀, (), (), 2, 3, ()⟩
    let badInitWit : ActSpendWit ℕ Unit (ActComMsg ℕ Bool) Unit Unit :=
      ⟨1, 2, (), 3, true, ⟨1, true, 2⟩, (), (), 2, 3, ()⟩
    (commitProveACT cfgPF).Correct ∧
    (commitProveACT cfgPB).Correct ∧
    (commitProveACT cfgPF).DebitFits 10 2 ∧
    (commitProveACT cfgPF).RefundFits (10 - 2) 5 ∧
    (commitProveACT cfgPF).finalizeSpend ⟨0, 8, (), true, ⟨0, true, 8⟩⟩ () true ⟨5, (), ()⟩ =
      some ⟨0, 8, (), 5, false, ⟨0, true, 8⟩, (), ()⟩ ∧
    (commitProveACT cfgPF).DebitFits (10 - 2 + 5) 3 ∧
    ¬ (commitProveACT cfgPF).DebitFits (10 - 2 + 5) 2 ∧
    actValidInitCredit cfgPF 0 = true ∧
    actValidInitCredit cfgPB 0 = false ∧
    actValidInitCredit cfgPF 11 = false ∧
    cfgPF.spendSys.verify stmt goodWit = true ∧
    cfgPF.spendSys.verify stmt badInitWit = false ∧
    cfgPB.spendSys.verify stmt goodWit = false := by
  intro C derive mkCfg cfgPF cfgPB c₀ cNext stmt goodWit badInitWit
  have hSpendComplete (pf : Bool) : (mkCfg pf).spendSys.Complete := by
    intro s w hrel p hp
    supp_cases hp [mkCfg]
    exact (checkActSpendRel_eq_true_iff (C := C) ..).mpr hrel
  refine ⟨commitProveACT_correct cfgPF (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (hSpendComplete true),
    commitProveACT_correct cfgPB (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (hSpendComplete false),
    by change 2 ≤ 10 ∧ 2 ≤ 10 ∧ 10 - 2 ≤ 10; decide,
    by change 5 ≤ 10; decide, rfl,
    by change 3 ≤ 13 ∧ 3 ≤ 10 ∧ 13 - 3 ≤ 10; decide,
    by change ¬ (2 ≤ 13 ∧ 2 ≤ 10 ∧ 13 - 2 ≤ 10); decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.AnonymousToken.MintPresent
