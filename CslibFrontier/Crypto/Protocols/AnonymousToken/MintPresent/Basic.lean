/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Commit–Mint–Present Primitives for Anonymous Tokens

Standard-model (`ProbComp`) abstractions shared by Commit-and-Prove Anonymous Credit Tokens (`ACT`)
and Issuer-Hiding Anonymous Tokens (`IHAT`), reusing `Cslib.Crypto.Commitment.Scheme` and
`Cslib.Crypto.Signature.Scheme`. These definitions specify protocol interfaces without running-time
claims; zero-knowledge games and security reductions are outside this module (tracked under
`#7068`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom`,
  `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom.toCommitmentScheme`: keyless
  deterministic-evaluation blind commitment and adapter to `Commitment.Scheme`.
* `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem`,
  `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.Complete`: proof-system interface
  (carrying a witness-free `simProve` field for downstream zero-knowledge reductions; extractors are
  supplied explicitly to downstream soundness theorems) and completeness.
* `Cslib.Crypto.AnonymousToken.MintPresent.TagMint`: salted tag-and-mint layer pairing a blind
  commitment, issuer signing-salt sampler `saltSample : ProbComp Salt`, salted target binding
  `tag : Com → Salt → PubAttr → Target`, signature scheme, and issuance `PresentationSystem`
  (`Salt := Unit`, `saltSample := pure ()` recovers unsalted minting; `IssueProof := Unit` in
  proof-free mode; verifier is `PK`-free).

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom.toCommitmentScheme_correct`: every honest
  commitment-opening pair produced by `BlindCom.toCommitmentScheme` verifies.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Commit–Mint–Present abstractions -/

section Abstractions
variable {PK SK Msg Com Opening Salt PubAttr Target Sig IssueStmt IssueWit IssueProof : Type}
variable {Stmt Wit Proof : Type}

/-- Keyless deterministic-evaluation blind commitment with a fresh opening sampler.

This is the keyless specialization of
`Cslib.Crypto.AnonymousToken.Unlinkability.OpeningCommitment`, omitting `CommitKey` and `keyGen` so
keyless `ACT.Scheme.issueReq` and `IHAT.Scheme.issueReq` constructions do not thread dummy `Unit`
keys. -/
structure BlindCom (Msg Com Opening : Type) where
  /-- Sampler for fresh opening randomness `r`. -/
  openSample : ProbComp Opening
  /-- Deterministic commitment evaluation `Com(m, r)`. -/
  eval : Msg → Opening → Com

/-- View a `BlindCom` as a keyless `Cslib.Crypto.Commitment.Scheme`. -/
@[expose] def BlindCom.toCommitmentScheme [DecidableEq Com] [Nontrivial Msg]
    (C : BlindCom Msg Com Opening) :
    Commitment.Scheme Unit Msg Com Opening where
  keyGen := pure ()
  commit _ m := (fun r => (C.eval m r, r)) <$> C.openSample
  verify _ m c r := decide (C.eval m r = c)
  nontrivial_msg := exists_pair_ne Msg

/-- Every honest commitment-opening pair produced by `C.toCommitmentScheme` verifies. -/
theorem BlindCom.toCommitmentScheme_correct [DecidableEq Com] [Nontrivial Msg]
    (C : BlindCom Msg Com Opening) :
    C.toCommitmentScheme.Correct := by
  intro _ _ m c r hmem
  dsimp only [BlindCom.toCommitmentScheme] at hmem ⊢
  supp_cases hmem
  simp only [decide_true]

/-- Proof-system interface with explicit relation, honest prover, deterministic verifier, and
witness-free simulator. Extractors are passed explicitly to downstream soundness theorems rather
than baked into this structure. -/
structure PresentationSystem (Stmt Wit Proof : Type) where
  /-- Target NP relation checked by the proof system. -/
  rel : Stmt → Wit → Prop
  /-- Honest prover algorithm. -/
  prove : Stmt → Wit → ProbComp Proof
  /-- Deterministic proof verifier. -/
  verify : Stmt → Proof → Bool
  /-- Witness-free zero-knowledge simulator. -/
  simProve : Stmt → ProbComp Proof

/-- Perfect completeness of a `PresentationSystem`. -/
@[expose] def PresentationSystem.Complete (P : PresentationSystem Stmt Wit Proof) : Prop :=
  ∀ stmt wit, P.rel stmt wit →
    ∀ pf ∈ (P.prove stmt wit).eval.support, P.verify stmt pf = true

/-- Salted tag-and-mint layer pairing a blind commitment, issuer signing-salt sampler `saltSample`,
deterministic target binding `Tag(c, salt, pubAttr)`, signature scheme, and issuance
`PresentationSystem`. Setting `Salt := Unit` with `saltSample := pure ()` recovers unsalted
minting; for proof-free tagged minting, instantiate `IssueProof := Unit` with
`issueProof.verify := fun _ _ => true` (note `issueProof.verify` takes no `PK`). -/
structure TagMint
    (PK SK Msg Com Opening Salt PubAttr Target Sig IssueStmt IssueWit IssueProof : Type) where
  /-- Underlying blind commitment `Com(msg, r)`. -/
  com : BlindCom Msg Com Opening
  /-- Issuer/Anchor sampler for fresh per-signature salt `salt`. -/
  saltSample : ProbComp Salt
  /-- Deterministic target binding `Tag(c, salt, pubAttr)`. -/
  tag : Com → Salt → PubAttr → Target
  /-- Issuer/Anchor signature scheme on `Target`. -/
  sig : Signature.Scheme PK SK Target Sig
  /-- Issuance proof system (`IssueProof := Unit` in proof-free mode; `PK`-free verifier). -/
  issueProof : PresentationSystem IssueStmt IssueWit IssueProof

end Abstractions

/-! ### Non-vacuity and boundary witnesses -/

private def otpBlindCom : BlindCom (Fin 2) (Fin 2) (Fin 2) := ⟨ProbComp.unifFin 1, (· + ·)⟩

private example :
    let proofFreeMint :
        TagMint Unit Unit (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 2) Unit Unit Unit Unit :=
      ⟨otpBlindCom, pure (), fun c _ _ => c,
        ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩,
        ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩⟩
    let badPres : PresentationSystem Bool Bool Bool :=
      ⟨fun s w => s = w, fun _ _ => pure false, fun s pf => decide (s = pf), fun _ => pure false⟩
    otpBlindCom.toCommitmentScheme.Correct ∧
    otpBlindCom.toCommitmentScheme.verify () 0 1 1 = true ∧
    otpBlindCom.toCommitmentScheme.verify () 1 1 1 = false ∧
    proofFreeMint.issueProof.Complete ∧
    ¬ badPres.Complete := by
  intro proofFreeMint badPres
  refine ⟨otpBlindCom.toCommitmentScheme_correct, rfl, rfl, fun _ _ _ _ _ => rfl, fun h => ?_⟩
  have hbad := h true true rfl false (by simp only [badPres, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff])
  simp only [badPres, Bool.true_eq_false, decide_false, Bool.false_eq_true] at hbad

end Cslib.Crypto.AnonymousToken.MintPresent
