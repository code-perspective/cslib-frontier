/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Signature.OneMore
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# PoMFRIT Post-Quantum Blind Signatures (`vole-mole-rs/src/blind_sign`)

Formalizes the two-message post-quantum blind signature protocol of [PoMFRIT2026] (Algorithm 2)
as implemented in `vole-mole-rs/src/blind_sign/{mod,issue,verify}.rs` ([VoleMoleRs2026], commit
`653e0e88`) over `OV(256, 119, 45)` and delayed-binding partial-witness FAEST v3 VOLEitH.

## Protocol overview

Given a signer key pair `(vk, sk)` for `sig : Signature.Scheme PK SK Target Sig` over a finite
abelian target group `(Target, +)` (concretely `Fin 45 → UOV.F256`, where `+` is bytewise XOR
matching `h[i] ^ r[i]` in `src/blind_sign/issue.rs`) and a two-phase delayed-binding
commit-and-prove proof system `cp : DelayedCP`:

1. **User blind request (`blindRequest`):** samples uniform mask `r : Target` and `32`-byte
   refresher `rand : Refresher`, sets `rand_com := hRef rand`, runs Phase 1
   `(st, d) ← cp.commitPrefix r rand_com` (committing `r` into `d = vole_gen_digest` before the
   message hash is derived), computes `h := H(vk, d, msg)`, and sends `target := h + r` to the
   signer.
2. **Signer blind sign (`blindSign`):** computes `s ← sig.sign sk target` and returns `s`.
3. **User finalization (`finalize`):** checks `sig.verify vk (h + r) s = true`, completes Phase 2
   `proof ← cp.proveFinish st r s (vk, h) rand` (proving `sig.verify vk (h + r) s = true` with
   `chal1_binder = rand_com` and `chal2_binder = rand`), and outputs `⟨proof, rand⟩`
   (`5611 = 5579 + 32` bytes in `vole-mole-rs`).
4. **Verification (`verify`):** computes `rand_com := hRef rand`, runs fallible digest
   reconstruction `cp.proofDigest rand_com proof` (matching `vole_reconstruct` +
   `PendingVerification::vole_gen_digest`, rejecting on `none`), recomputes `h := H(vk, d, msg)`,
   and checks `cp.verify (vk, h) rand_com rand proof`.

## Scope

* **Correctness and fallible-signer rate:** `pomfrit_correct` proves perfect correctness under
  `sig.Correct` and `cp.Complete sig`. Without assuming `sig.Correct` (retaining occasional UOV
  signing failures), `pomfrit_romHonest_succProbability_eq` proves that the end-to-end acceptance
  probability in the fresh-target ROM equals
  `Signature.signingCorrectnessExperiment sig (fun _ => ProbComp.uniform Target)` identically.
* **Two-message malicious-signer blindness:** `pomfrit_simBlindnessView_eq` proves exact
  distributional equality `simBlindnessView b = false = simBlindnessView b = true` (advantage `0`
  against an unbounded stateful malicious signer, using the both-must-verify `Option` guard of
  Juels–Luby–Ostrovsky 1997) in the witness-independent simulated-proof world where both sessions'
  `(commitPrefix, proveFinish)` are replaced by `simJoint`. `pomfrit_blindness_advantage_le`
  bounds real blindness advantage by the sum of the two simultaneous two-session real-to-simulated
  advantages (`b = false` and `b = true`) via the triangle inequality.
* **Concrete `OV(256, 119, 45)` QuickSilver RLC circuit:** `pomfritUovRlcResidual` captures the
  exact degree-`2` constraint
  `qsEvalCombinedPublicMap P l (embedByte ∘ s) + combineBytes l r + combineBytes l h = 0` with
  completeness (`pomfritUovRlc_complete`) and exact `2^-128` RLC soundness error
  (`pomfritUovRlc_soundness_error`).
* **One-More Unforgeability:** the tight `1×` ROM OMUF reduction to `Signature.oneMoreExperiment`
  (with online internal-VOLEitH-RO extraction) and the unbound-`r` probability-`1` ablation live
  in `CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.OMUF` and
  `CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.OMUFPolyTime`.
* **Modeling boundaries relative to `vole-mole-rs/src/blind_sign`:** `vole-mole-rs` additionally
  binds a `32`-byte `challenge_digest` into `SigRelation::hash_instance` (`mod.rs`/`issue.rs`/
  `verify.rs`) and derives `(rho, refresher, r)` via `SEED_DST` XOF (`mod.rs`); here the
  statement interface abstracts over `challenge_digest` and models `(r, refresher)` as independent
  uniform draws (standard ROM idealization).

## Main definitions

* `DelayedCP`, `DelayedCP.Complete`: two-phase delayed-binding commit-and-prove interface.
* `PomfritPending`, `PomfritSig`, `blindRequest`, `blindSign`, `finalize`, `verify`: PoMFRIT
  protocol algorithms.
* `pomfritRomHonestExperiment`: fresh-target honest execution experiment retaining fallible
  signers.
* `BlindnessView`, `blindnessView`, `simBlindnessView`: two-message malicious-signer blindness
  views (real and witness-independent simulated).
* `pomfritUovRlcResidual`: concrete `OV(256, 119, 45)` degree-`2` QuickSilver RLC residual.

## Main results

* `pomfrit_correct`, `pomfrit_romHonest_succProbability_eq`: perfect correctness and exact
  fallible-signer rate equality.
* `pomfrit_simBlindnessView_eq`, `pomfrit_blindness_advantage_le`: exact statistical blindness in
  the simulated world and hybrid blindness bound.
* `pomfritUovRlc_complete`, `pomfritUovRlc_soundness_error`: concrete RLC completeness and exact
  `2^-128` soundness error.

## References

* [C. Baum et al., *PoMFRIT: Post-Quantum Blind Signatures from VOLEitH*][PoMFRIT2026],
  Algorithm 2, Definition 3.1, and Theorem 4.2.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/blind_sign/{mod,issue,verify}.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.PoMFRIT

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.UOV
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open scoped ENNReal NNReal

/-! ### Two-phase delayed-binding commit-and-prove interface -/

/-- Two-phase delayed-binding commit-and-prove proof system matching `vole-mole-rs/src/voleith`
(`vole_gen` + `PendingProof` + `prove_commit` + `vole_reconstruct` /
`PendingVerification::vole_gen_digest` + `verify_commit`). Phase 1 commits the witness prefix
`r : Target` together with `chal1_binder : Binder` to produce a digest `d : Digest`
(`vole_gen_digest`); Phase 2 completes the proof once the delayed statement `(vk, h)` and
`chal2_binder : Refresher` are determined. -/
structure DelayedCP (PK Target Sig Digest Binder Refresher Proof : Type) where
  /-- Intermediate prover state after Phase 1 (`PendingProof`). -/
  State : Type
  /-- Phase 1: commit witness prefix `r` with `chal1_binder`, outputting `(st, vole_gen_digest)`.
  -/
  commitPrefix : Target → Binder → ProbComp (State × Digest)
  /-- Phase 2: complete the proof for `(vk, h)` using `(st, r, s)` and `chal2_binder`. -/
  proveFinish : State → Target → Sig → PK × Target → Refresher → ProbComp Proof
  /-- Fallible digest reconstruction taking `chal1_binder` (`hRef refresher`) and `proof`
  (`vole_reconstruct` + `PendingVerification::vole_gen_digest`), returning `none` if reconstruction
  fails. -/
  proofDigest : Binder → Proof → Option Digest
  /-- Deterministic proof verifier taking `(vk, h)`, `chal1_binder`, `chal2_binder`, and `proof`. -/
  verify : PK × Target → Binder → Refresher → Proof → Bool
  /-- Witness-independent simulator for Phase 1 + Phase 2 given
  `(vk, chal1_binder, chal2_binder)` (used in the blindness hybrid). -/
  simJoint : PK → Binder → Refresher → ProbComp (Digest × (Target → ProbComp Proof))

section Protocol

variable {PK SK Target Sig Digest Binder Refresher Proof Msg : Type}
variable [AddCommGroup Target]

/-- Perfect completeness of `DelayedCP` for the relation `sig.verify pk (h + r) s = true`:
every honestly committed `(st, d)` and completed `pf` reconstructs `some d` under `randCom` and
verifies. -/
@[expose] def DelayedCP.Complete
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) : Prop :=
  ∀ pk r randCom st d s h rand pf,
    (st, d) ∈ (cp.commitPrefix r randCom).eval.support →
    sig.verify pk (h + r) s = true →
    pf ∈ (cp.proveFinish st r s (pk, h) rand).eval.support →
    cp.proofDigest randCom pf = some d ∧ cp.verify (pk, h) randCom rand pf = true

/-- Client pending state between `blindRequest` and `finalize`. -/
structure PomfritPending (PK Target Digest Binder Refresher Msg State : Type) where
  /-- Signer public verification key `vk`. -/
  vk : PK
  /-- Message being blind-signed. -/
  msg : Msg
  /-- Uniform blinding mask `r : Target`. -/
  r : Target
  /-- Uniform `32`-byte refresher `rand` (`chal2_binder`). -/
  refresher : Refresher
  /-- Refresher commitment `rand_com = hRef rand` (`chal1_binder`). -/
  randCom : Binder
  /-- Phase-1 VOLE generation state. -/
  state : State
  /-- Reconstructible partial-witness digest `d = vole_gen_digest`. -/
  digest : Digest
  /-- Message digest `h = H(vk, d, msg)`. -/
  h : Target

/-- Finalized PoMFRIT blind signature `(proof, refresher)` (`5611` B in `vole-mole-rs`). -/
structure PomfritSig (Proof Refresher : Type) where
  /-- Delayed-binding VOLEitH proof (`5579` B for `Em128f`). -/
  proof : Proof
  /-- `32`-byte refresher (`chal2_binder`). -/
  refresher : Refresher
  deriving DecidableEq

/-- Phase 1 (User): sample uniform `r` and `refresher`, commit `r` into `d`, hash
`h = H(vk, d, msg)`, and output `(pending, h + r)`. -/
@[expose] noncomputable def blindRequest [Fintype Target] [Nonempty Target]
    [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (msg : Msg) :
    ProbComp (PomfritPending PK Target Digest Binder Refresher Msg cp.State × Target) := do
  let r ← ProbComp.uniform Target
  let rand ← ProbComp.uniform Refresher
  let randCom := hRef rand
  let (st, d) ← cp.commitPrefix r randCom
  let h := H vk d msg
  return (⟨vk, msg, r, rand, randCom, st, d, h⟩, h + r)

/-- Phase 2 (Signer): sign the blinded target `t` directly via `sig.sign sk t`. -/
@[expose] def blindSign (sig : Signature.Scheme PK SK Target Sig)
    (sk : SK) (target : Target) : ProbComp Sig :=
  sig.sign sk target

/-- Phase 3 (User): check `sig.verify vk (h + r) s`, complete the delayed-binding proof, and
return `some ⟨proof, refresher⟩` (or `none` if the signer returned an invalid preimage). -/
@[expose] def finalize
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (pend : PomfritPending PK Target Digest Binder Refresher Msg cp.State)
    (s : Sig) : ProbComp (Option (PomfritSig Proof Refresher)) :=
  if !sig.verify pend.vk (pend.h + pend.r) s then pure none
  else do
    let pf ← cp.proveFinish pend.state pend.r s (pend.vk, pend.h) pend.refresher
    return some ⟨pf, pend.refresher⟩

/-- Deterministic PoMFRIT blind-signature verification (`src/blind_sign/verify.rs`): compute
`rand_com := hRef σ.refresher`, run `cp.proofDigest rand_com σ.proof` (`vole_reconstruct` +
`vole_gen_digest`, rejecting on `none`), compute `h := H(vk, d, msg)`, and invoke `cp.verify`. -/
@[expose] def verify
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (msg : Msg) (σ : PomfritSig Proof Refresher) : Bool :=
  let randCom := hRef σ.refresher
  match cp.proofDigest randCom σ.proof with
  | none => false
  | some d => cp.verify (vk, H vk d msg) randCom σ.refresher σ.proof

/-! ### Correctness and exact fallible-signer rate -/

/-- **Perfect correctness of PoMFRIT:** assuming `sig.Correct` and `cp.Complete sig`, every
honestly generated blind signature succeeds in `finalize` and passes `verify`. -/
theorem pomfrit_correct [Fintype Target] [Nonempty Target]
    [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (hSig : sig.Correct) (hCP : cp.Complete sig)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder) (msg : Msg)
    {kp : PK × SK} (hkp : kp ∈ sig.keyGen.eval.support)
    {pend : PomfritPending PK Target Digest Binder Refresher Msg cp.State} {t : Target}
    (hreq : (pend, t) ∈ (blindRequest cp H hRef kp.1 msg).eval.support)
    {s : Sig} (hs : s ∈ (blindSign sig kp.2 t).eval.support)
    {σ? : Option (PomfritSig Proof Refresher)}
    (hfin : σ? ∈ (finalize cp sig pend s).eval.support) :
    ∃ σ, σ? = some σ ∧ verify cp H hRef kp.1 msg σ = true := by
  supp_cases hreq [blindRequest] with ⟨r, rand, sd, hcp, hpend⟩
  rcases sd with ⟨st, d⟩
  obtain ⟨rfl, rfl⟩ := hpend
  have hsigOk : sig.verify kp.1 (H kp.1 d msg + r) s = true := hSig kp hkp _ s hs
  supp_cases hfin [finalize, hsigOk, Bool.not_true, Bool.false_eq_true] with ⟨pf, hpf, rfl⟩
  obtain ⟨hdig, hver⟩ := hCP kp.1 r (hRef rand) st d s (H kp.1 d msg) rand pf hcp hsigOk hpf
  refine ⟨⟨pf, rand⟩, rfl, ?_⟩
  simp only [verify, hdig, hver]

/-- Honest PoMFRIT execution in the fresh-target random oracle model (sampling `h ← uniform Target`
after `d` is committed), retaining fallible signers (no `sig.Correct` assumption). -/
@[expose] noncomputable def pomfritRomHonestExperiment
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher] [DecidableEq Digest]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (hRef : Refresher → Binder) : Experiment := do
  let (pk, sk) ← sig.keyGen
  let r ← ProbComp.uniform Target
  let rand ← ProbComp.uniform Refresher
  let randCom := hRef rand
  let (st, d) ← cp.commitPrefix r randCom
  let h ← ProbComp.uniform Target
  let s ← sig.sign sk (h + r)
  if !sig.verify pk (h + r) s then return false
  else do
    let pf ← cp.proveFinish st r s (pk, h) rand
    return decide (cp.proofDigest randCom pf = some d) && cp.verify (pk, h) randCom rand pf

/-- **Exact fallible-signer correctness rate:** without assuming `sig.Correct` (so raw UOV signers
with nonzero failure probability are retained identically), `pomfritRomHonestExperiment` accepts
with probability **exactly** equal to
`Signature.signingCorrectnessExperiment sig (fun _ => ProbComp.uniform Target)`. -/
theorem pomfrit_romHonest_succProbability_eq
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher] [DecidableEq Digest]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (hCP : cp.Complete sig) (hRef : Refresher → Binder) :
    Experiment.succProbability (pomfritRomHonestExperiment cp sig hRef) =
      Experiment.succProbability
        (Signature.signingCorrectnessExperiment sig (fun _ => ProbComp.uniform Target)) := by
  have heval : (pomfritRomHonestExperiment cp sig hRef).eval =
      (Signature.signingCorrectnessExperiment sig (fun _ => ProbComp.uniform Target)).eval := by
    simp only [pomfritRomHonestExperiment, Signature.signingCorrectnessExperiment,
      ProbComp.eval_uniform, apply_ite ProbComp.eval, pmf_norm]
    refine congrArg sig.keyGen.eval.bind (funext fun ⟨pk, sk⟩ => ?_)
    have hinner (r : Target) (rand : Refresher) (st : cp.State) (d : Digest)
        (hcp : (st, d) ∈ (cp.commitPrefix r (hRef rand)).eval.support) :
        ((PMF.uniformOfFintype Target).bind fun h =>
          (sig.sign sk (h + r)).eval.bind fun s =>
            if !sig.verify pk (h + r) s then PMF.pure false
            else (cp.proveFinish st r s (pk, h) rand).eval.bind fun pf =>
              PMF.pure (decide (cp.proofDigest (hRef rand) pf = some d) &&
                cp.verify (pk, h) (hRef rand) rand pf)) =
        (PMF.uniformOfFintype Target).bind fun y =>
          (sig.sign sk y).eval.bind fun s => PMF.pure (sig.verify pk y s) := by
      have hshift : PMF.uniformOfFintype Target =
          (PMF.uniformOfFintype Target).map (fun h => h + r) :=
        (PMF.uniformOfFintype_map_equiv (Equiv.addRight r)).symm
      conv_rhs => rw [hshift]
      rw [PMF.bind_map]
      refine congrArg (PMF.uniformOfFintype Target).bind (funext fun h =>
        congrArg (sig.sign sk (h + r)).eval.bind (funext fun s => ?_))
      cases hv : sig.verify pk (h + r) s with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
        obtain ⟨hdig, hver⟩ := hCP pk r (hRef rand) st d s h rand pf hcp hv hpf
        simp only [hdig, decide_true, hver, Bool.and_self]
    have hstep (r : Target) (rand : Refresher) :
        ((cp.commitPrefix r (hRef rand)).eval.bind fun sd =>
          (PMF.uniformOfFintype Target).bind fun h =>
            (sig.sign sk (h + r)).eval.bind fun s =>
              if !sig.verify pk (h + r) s then PMF.pure false
              else (cp.proveFinish sd.1 r s (pk, h) rand).eval.bind fun pf =>
                PMF.pure (decide (cp.proofDigest (hRef rand) pf = some sd.2) &&
                  cp.verify (pk, h) (hRef rand) rand pf)) =
        (PMF.uniformOfFintype Target).bind fun y =>
          (sig.sign sk y).eval.bind fun s => PMF.pure (sig.verify pk y s) := by
      calc
        _ = (cp.commitPrefix r (hRef rand)).eval.bind (fun _ =>
              (PMF.uniformOfFintype Target).bind fun y =>
                (sig.sign sk y).eval.bind fun s => PMF.pure (sig.verify pk y s)) :=
            Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st, d⟩ hsd => hinner r rand st d hsd
        _ = _ := PMF.bind_const _ _
    simp only [hstep, PMF.bind_const]
  simp only [Experiment.succProbability, Game.succProbability, heval]

/-! ### Two-message malicious-signer blindness (exact statistical unlinkability in sim world) -/

/-- Observable outcome of the two-message malicious-signer blindness game with the both-must-verify
`Option` guard (Juels–Luby–Ostrovsky 1997, paralleling `ChaumBlindRSA.BlindnessView`): the
malicious signer's final internal state together with `some (σ₀, σ₁)` when both unblinded
signatures succeeded, or `none` if either session failed. -/
structure BlindnessView (St Proof Refresher : Type) where
  /-- Malicious signer's final internal state. -/
  state : St
  /-- Recovered unblinded signatures `(σ₀, σ₁)` in canonical `(m₀, m₁)` order if both verified. -/
  signatures : Option (PomfritSig Proof Refresher × PomfritSig Proof Refresher)
  deriving DecidableEq

/-- Real two-message malicious-signer blindness view for PoMFRIT against an arbitrary stateful
malicious signer `signer : Target × Target → ProbComp (St × Sig × Sig)` and arbitrary `vk, H`. -/
@[expose] noncomputable def blindnessView {St : Type}
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (signer : Target × Target → ProbComp (St × Sig × Sig))
    (m₀ m₁ : Msg) (b : Bool) : ProbComp (BlindnessView St Proof Refresher) := do
  let (p₀, t₀) ← blindRequest cp H hRef vk (if b then m₁ else m₀)
  let (p₁, t₁) ← blindRequest cp H hRef vk (if b then m₀ else m₁)
  let (st, s₀, s₁) ← signer (t₀, t₁)
  let σ₀? ← finalize cp sig p₀ s₀
  let σ₁? ← finalize cp sig p₁ s₁
  match σ₀?, σ₁? with
  | some σ₀, some σ₁ => return ⟨st, some (if b then (σ₁, σ₀) else (σ₀, σ₁))⟩
  | _, _ => return ⟨st, none⟩

/-- Witness-independent simulated two-message blindness view: each session's `(commitPrefix,
proveFinish)` is replaced by `cp.simJoint` (independent of `(r, s)`), while still sending exact
blinded targets `h + r` to `signer` and enforcing the exact `sig.verify` both-must-verify guard. -/
@[expose] noncomputable def simBlindnessView {St : Type}
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (signer : Target × Target → ProbComp (St × Sig × Sig))
    (m₀ m₁ : Msg) (b : Bool) : ProbComp (BlindnessView St Proof Refresher) := do
  let r₀ ← ProbComp.uniform Target
  let rand₀ ← ProbComp.uniform Refresher
  let (d₀, simP₀) ← cp.simJoint vk (hRef rand₀) rand₀
  let h₀ := H vk d₀ (if b then m₁ else m₀)
  let r₁ ← ProbComp.uniform Target
  let rand₁ ← ProbComp.uniform Refresher
  let (d₁, simP₁) ← cp.simJoint vk (hRef rand₁) rand₁
  let h₁ := H vk d₁ (if b then m₀ else m₁)
  let (st, s₀, s₁) ← signer (h₀ + r₀, h₁ + r₁)
  if !(sig.verify vk (h₀ + r₀) s₀ && sig.verify vk (h₁ + r₁) s₁) then
    return ⟨st, none⟩
  else do
    let pf₀ ← simP₀ h₀
    let pf₁ ← simP₁ h₁
    let σ₀ : PomfritSig Proof Refresher := ⟨pf₀, rand₀⟩
    let σ₁ : PomfritSig Proof Refresher := ⟨pf₁, rand₁⟩
    return ⟨st, some (if b then (σ₁, σ₀) else (σ₀, σ₁))⟩

/-- **Exact statistical blindness in the simulated-proof world:** for EVERY `vk`, EVERY hash `H`,
EVERY stateful unbounded malicious signer `signer`, and EVERY message pair `(m₀, m₁)`,
`simBlindnessView b = false` and `simBlindnessView b = true` have the **exact same distribution**
(advantage `0`). Because `r₀, r₁` are uniform on `Target`, shifting by `h₀, h₁` decouples
`(t₀, t₁)` from `(d₀, d₁, rand₀, rand₁, m₀, m₁, b)` completely! -/
theorem pomfrit_simBlindnessView_eq {St : Type}
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (signer : Target × Target → ProbComp (St × Sig × Sig))
    (m₀ m₁ : Msg) :
    (simBlindnessView cp sig H hRef vk signer m₀ m₁ false).eval =
      (simBlindnessView cp sig H hRef vk signer m₀ m₁ true).eval := by
  have factor (msgA msgB : Msg) (swap : Bool) :
      (simBlindnessView cp sig H hRef vk signer
        (if swap then msgB else msgA) (if swap then msgA else msgB) swap).eval =
      (PMF.uniformOfFintype Target).bind fun t₀ =>
      (PMF.uniformOfFintype Target).bind fun t₁ =>
      (signer (t₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
      if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then PMF.pure ⟨st, none⟩
      else
        (PMF.uniformOfFintype Refresher).bind fun rand₀ =>
        (cp.simJoint vk (hRef rand₀) rand₀).eval.bind fun ⟨d₀, simP₀⟩ =>
        (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
        (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
        (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
        (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
          PMF.pure ⟨st, some (if swap then (⟨pf₁, rand₁⟩, ⟨pf₀, rand₀⟩)
            else (⟨pf₀, rand₀⟩, ⟨pf₁, rand₁⟩))⟩ := by
    have hmsg0 : (if swap then (if swap then msgA else msgB) else (if swap then msgB else msgA)) =
        msgA := by cases swap <;> rfl
    have hmsg1 : (if swap then (if swap then msgB else msgA) else (if swap then msgA else msgB)) =
        msgB := by cases swap <;> rfl
    simp only [simBlindnessView, hmsg0, hmsg1, ProbComp.eval_uniform, apply_ite ProbComp.eval,
      pmf_norm]
    -- Reorder `r₀, r₁` inside `(rand₀, simJoint, rand₁, simJoint)`, shift by `+ h₀, + h₁`,
    -- then push `(t₀, t₁, signer)` to the front.
    have hshift0 (h : Target) (f : Target → PMF (BlindnessView St Proof Refresher)) :
        (PMF.uniformOfFintype Target).bind (fun r => f (h + r)) =
          (PMF.uniformOfFintype Target).bind f := by
      have heq : PMF.uniformOfFintype Target =
          (PMF.uniformOfFintype Target).map (fun r => h + r) :=
        (PMF.uniformOfFintype_map_equiv (Equiv.addLeft h)).symm
      conv_rhs => rw [heq, PMF.bind_map]
      rfl
    -- Commute `r₀` past `rand₀, simJoint₀`:
    rw [PMF.bind_comm (PMF.uniformOfFintype Target) (PMF.uniformOfFintype Refresher)]
    have h1 : ∀ rand₀ : Refresher,
        (PMF.uniformOfFintype Target).bind (fun r₀ =>
          (cp.simJoint vk (hRef rand₀) rand₀).eval.bind fun ⟨d₀, simP₀⟩ =>
            (PMF.uniformOfFintype Target).bind fun r₁ =>
              (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
                (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
                  (signer (H vk d₀ msgA + r₀, H vk d₁ msgB + r₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
                    if !(sig.verify vk (H vk d₀ msgA + r₀) s₀ &&
                        sig.verify vk (H vk d₁ msgB + r₁) s₁) then
                      PMF.pure (BlindnessView.mk st none)
                    else
                      (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                        (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                          PMF.pure (BlindnessView.mk st (some (if swap then
                            (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                            else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))) =
        (cp.simJoint vk (hRef rand₀) rand₀).eval.bind fun ⟨d₀, simP₀⟩ =>
          (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
            (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
              (PMF.uniformOfFintype Target).bind fun t₀ =>
                (PMF.uniformOfFintype Target).bind fun t₁ =>
                  (signer (t₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
                    if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
                      PMF.pure (BlindnessView.mk st none)
                    else
                      (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                        (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                          PMF.pure (BlindnessView.mk st (some (if swap then
                            (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                            else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁)))) := by
      intro rand₀
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun ⟨d₀, simP₀⟩ => ?_)
      have h2 (r₀ : Target) :
          (PMF.uniformOfFintype Target).bind (fun r₁ =>
            (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
              (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
                (signer (H vk d₀ msgA + r₀, H vk d₁ msgB + r₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
                  if !(sig.verify vk (H vk d₀ msgA + r₀) s₀ &&
                      sig.verify vk (H vk d₁ msgB + r₁) s₁) then
                    PMF.pure (BlindnessView.mk st none)
                  else
                    (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                      (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                        PMF.pure (BlindnessView.mk st (some (if swap then
                          (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                          else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))) =
          (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
            (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
              (PMF.uniformOfFintype Target).bind fun t₁ =>
                (signer (H vk d₀ msgA + r₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
                  if !(sig.verify vk (H vk d₀ msgA + r₀) s₀ && sig.verify vk t₁ s₁) then
                    PMF.pure (BlindnessView.mk st none)
                  else
                    (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                      (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                        PMF.pure (BlindnessView.mk st (some (if swap then
                          (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                          else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁)))) := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun rand₁ => ?_)
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun ⟨d₁, simP₁⟩ => ?_)
        dsimp only
        exact hshift0 (H vk d₁ msgB) fun t₁ =>
          (signer (H vk d₀ msgA + r₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
            if !(sig.verify vk (H vk d₀ msgA + r₀) s₀ && sig.verify vk t₁ s₁) then
              PMF.pure (BlindnessView.mk st none)
            else
              (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                  PMF.pure (BlindnessView.mk st (some (if swap then
                    (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                    else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))
      simp only [h2]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun rand₁ => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun ⟨d₁, simP₁⟩ => ?_)
      dsimp only
      exact hshift0 (H vk d₀ msgA) fun t₀ =>
        (PMF.uniformOfFintype Target).bind fun t₁ =>
          (signer (t₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
            if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
              PMF.pure (BlindnessView.mk st none)
            else
              (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                  PMF.pure (BlindnessView.mk st (some (if swap then
                    (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                    else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))
    simp only [h1]
    -- Pull `t₀, t₁, signer` outside `(rand₀, simJoint₀, rand₁, simJoint₁)`:
    let S0 := (PMF.uniformOfFintype Refresher).bind fun rand₀ =>
      (cp.simJoint vk (hRef rand₀) rand₀).eval.map fun p => (rand₀, p)
    let S1 := (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
      (cp.simJoint vk (hRef rand₁) rand₁).eval.map fun p => (rand₁, p)
    let T := (PMF.uniformOfFintype Target).bind fun t₀ =>
      (PMF.uniformOfFintype Target).bind fun t₁ =>
        (signer (t₀, t₁)).eval.map fun x => (t₀, t₁, x)
    have hL :
        (PMF.uniformOfFintype Refresher).bind (fun rand₀ =>
          (cp.simJoint vk (hRef rand₀) rand₀).eval.bind fun ⟨d₀, simP₀⟩ =>
            (PMF.uniformOfFintype Refresher).bind fun rand₁ =>
              (cp.simJoint vk (hRef rand₁) rand₁).eval.bind fun ⟨d₁, simP₁⟩ =>
                (PMF.uniformOfFintype Target).bind fun t₀ =>
                  (PMF.uniformOfFintype Target).bind fun t₁ =>
                    (signer (t₀, t₁)).eval.bind fun ⟨st, s₀, s₁⟩ =>
                      if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
                        PMF.pure (BlindnessView.mk st none)
                      else
                        (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
                          (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                            PMF.pure (BlindnessView.mk st (some (if swap then
                              (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                              else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))) =
        S0.bind fun ⟨rand₀, d₀, simP₀⟩ => S1.bind fun ⟨rand₁, d₁, simP₁⟩ =>
          T.bind fun ⟨t₀, t₁, st, s₀, s₁⟩ =>
            if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
              PMF.pure (BlindnessView.mk st none)
            else (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
              (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                PMF.pure (BlindnessView.mk st (some (if swap then
                  (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                  else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁)))) := by
      simp only [S0, S1, T, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hSwap :
        (S0.bind fun ⟨rand₀, d₀, simP₀⟩ => S1.bind fun ⟨rand₁, d₁, simP₁⟩ =>
          T.bind fun ⟨t₀, t₁, st, s₀, s₁⟩ =>
            if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
              PMF.pure (BlindnessView.mk st none)
            else (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
              (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                PMF.pure (BlindnessView.mk st (some (if swap then
                  (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                  else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁))))) =
        T.bind fun ⟨t₀, t₁, st, s₀, s₁⟩ =>
          S0.bind fun ⟨rand₀, d₀, simP₀⟩ => S1.bind fun ⟨rand₁, d₁, simP₁⟩ =>
            if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
              PMF.pure (BlindnessView.mk st none)
            else (simP₀ (H vk d₀ msgA)).eval.bind fun pf₀ =>
              (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                PMF.pure (BlindnessView.mk st (some (if swap then
                  (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ rand₀)
                  else (PomfritSig.mk pf₀ rand₀, PomfritSig.mk pf₁ rand₁)))) := by
      have hInner : ∀ x : Refresher × Digest × (Target → ProbComp Proof),
          (S1.bind fun ⟨rand₁, d₁, simP₁⟩ =>
            T.bind fun ⟨t₀, t₁, st, s₀, s₁⟩ =>
              if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
                PMF.pure (BlindnessView.mk st none)
              else (x.2.2 (H vk x.2.1 msgA)).eval.bind fun pf₀ =>
                (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                  PMF.pure (BlindnessView.mk st (some (if swap then
                    (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ x.1)
                    else (PomfritSig.mk pf₀ x.1, PomfritSig.mk pf₁ rand₁))))) =
          T.bind fun ⟨t₀, t₁, st, s₀, s₁⟩ =>
            S1.bind fun ⟨rand₁, d₁, simP₁⟩ =>
              if !(sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) then
                PMF.pure (BlindnessView.mk st none)
              else (x.2.2 (H vk x.2.1 msgA)).eval.bind fun pf₀ =>
                (simP₁ (H vk d₁ msgB)).eval.bind fun pf₁ =>
                  PMF.pure (BlindnessView.mk st (some (if swap then
                    (PomfritSig.mk pf₁ rand₁, PomfritSig.mk pf₀ x.1)
                    else (PomfritSig.mk pf₀ x.1, PomfritSig.mk pf₁ rand₁)))) :=
        fun _ => PMF.bind_comm S1 T _
      rw [congrArg S0.bind (funext hInner)]
      exact PMF.bind_comm S0 T _
    rw [hL, hSwap]
    simp only [T, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.uniformOfFintype Target).bind (funext fun t₀ =>
      congrArg (PMF.uniformOfFintype Target).bind (funext fun t₁ =>
        congrArg (signer (t₀, t₁)).eval.bind (funext fun ⟨st, s₀, s₁⟩ => ?_)))
    cases (sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, PMF.bind_const]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, S0, S1, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
      refine congrArg (PMF.uniformOfFintype Refresher).bind (funext fun rand₀ =>
        congrArg (cp.simJoint vk (hRef rand₀) rand₀).eval.bind (funext fun ⟨d₀, simP₀⟩ => ?_))
      rw [PMF.bind_comm]
      refine congrArg (PMF.uniformOfFintype Refresher).bind (funext fun rand₁ => ?_)
      exact PMF.bind_comm _ _ _
  have hF := factor m₀ m₁ false
  have hT := factor m₁ m₀ true
  simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
  rw [hF, hT]
  refine congrArg _ (funext fun t₀ => congrArg _ (funext fun t₁ =>
    congrArg _ (funext fun ⟨st, s₀, s₁⟩ => ?_)))
  cases (sig.verify vk t₀ s₀ && sig.verify vk t₁ s₁) with
  | false => simp only [Bool.not_false, ↓reduceIte]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Swap the two independent `(rand, simJoint, simP)` draws!
    let draw (msg : Msg) : PMF (PomfritSig Proof Refresher) :=
      (PMF.uniformOfFintype Refresher).bind fun rand =>
        (cp.simJoint vk (hRef rand) rand).eval.bind fun ⟨d, simP⟩ =>
          (simP (H vk d msg)).eval.map fun pf => ⟨pf, rand⟩
    have hcomm := PMF.bind_comm (draw m₀) (draw m₁)
      (fun σ₀ σ₁ => PMF.pure (BlindnessView.mk st (some (σ₀, σ₁))))
    simpa only [draw, PMF.bind_bind, PMF.bind_map, Function.comp_def] using hcomm

/-- **Two-message malicious-signer blindness hybrid bound:** any distinguisher `D` on
`blindnessView` has advantage bounded by the sum of its real-vs-simulated distinguishing advantages
on `b = false` and `b = true` (which is `0` when `(commitPrefix, proveFinish)` is perfectly
witness-hiding and zero-knowledge). -/
theorem pomfrit_blindness_advantage_le {St : Type}
    [Fintype Target] [Nonempty Target] [Fintype Refresher] [Nonempty Refresher]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig)
    (H : PK → Digest → Msg → Target) (hRef : Refresher → Binder)
    (vk : PK) (signer : Target × Target → ProbComp (St × Sig × Sig))
    (m₀ m₁ : Msg) (D : BlindnessView St Proof Refresher → ProbComp Bool) :
    Game.advantage ((blindnessView cp sig H hRef vk signer m₀ m₁ false >>= D).eval)
        ((blindnessView cp sig H hRef vk signer m₀ m₁ true >>= D).eval) ≤
      Game.advantage ((blindnessView cp sig H hRef vk signer m₀ m₁ false >>= D).eval)
        ((simBlindnessView cp sig H hRef vk signer m₀ m₁ false >>= D).eval) +
      Game.advantage ((simBlindnessView cp sig H hRef vk signer m₀ m₁ true >>= D).eval)
        ((blindnessView cp sig H hRef vk signer m₀ m₁ true >>= D).eval) := by
  have hmid : (simBlindnessView cp sig H hRef vk signer m₀ m₁ false >>= D).eval =
      (simBlindnessView cp sig H hRef vk signer m₀ m₁ true >>= D).eval := by
    simp only [ProbComp.eval_bind, pomfrit_simBlindnessView_eq]
  rw [← hmid]
  exact Game.advantage_triangle _ _ _

end Protocol

/-! ### Concrete `OV(256, 119, 45)` QuickSilver degree-`2` RLC circuit (`src/blind_sign/mod.rs`) -/

/-- Exact degree-`2` QuickSilver RLC constraint for `vole-mole-rs/src/blind_sign` (`OV(256, 119,
45)`): `qsEvalCombinedPublicMap P l (embedByte ∘ s) + combineBytes l r + combineBytes l h = 0`
in `GF128`, verifying `P(s) = h ⊕ r` with witness `r : FixedBytes 45 || s : FixedBytes 119`
(`164` B, `SIGNATURE_BYTES = 5611`). -/
@[expose] noncomputable def pomfritUovRlcResidual
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256) (l : Fin uovM → GF128)
    (h r : FixedBytes uovM) (s : FixedBytes uovN) : GF128 :=
  qsEvalCombinedPublicMap P l (fun i => embedByte (s i)) + combineBytes l r + combineBytes l h

/-- Exact algebraic equivalence: `pomfritUovRlcResidual P l h r s = 0` iff
`combine l (uovEval s + (h + r)) = 0` (in char `2`, `bytesToF256Vec` turns bytewise XOR into `+`).
-/
theorem pomfritUovRlcResidual_eq_combine
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular) (l : Fin uovM → GF128)
    (h r : FixedBytes uovM) (s : FixedBytes uovN) :
    pomfritUovRlcResidual P l h r s =
      combine l (bytesToF256Vec (uovEvalBytes P s) + bytesToF256Vec r + bytesToF256Vec h) := by
  simp only [pomfritUovRlcResidual, qsEvalCombinedPublicMap_uovEvalBytes P hUT,
    combineBytes_eq_combine, combine_add]

/-- Completeness of `pomfritUovRlcResidual`: any valid UOV preimage `P(s) = h ⊕ r` satisfies
`pomfritUovRlcResidual P l h r s = 0` for **every** challenge `l : Fin 45 → GF128`. -/
theorem pomfritUovRlc_complete
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular) (l : Fin uovM → GF128)
    (h r : FixedBytes uovM) (s : FixedBytes uovN)
    (hvalid : bytesToF256Vec (uovEvalBytes P s) = bytesToF256Vec h + bytesToF256Vec r) :
    pomfritUovRlcResidual P l h r s = 0 := by
  rw [pomfritUovRlcResidual_eq_combine P hUT, hvalid]
  have hzero : bytesToF256Vec h + bytesToF256Vec r + bytesToF256Vec r + bytesToF256Vec h = 0 := by
    funext k
    simp only [Pi.add_apply, Pi.zero_apply]
    have hself (x : F256) : x + x = 0 := CharTwo.add_self_eq_zero x
    calc
      bytesToF256Vec h k + bytesToF256Vec r k + bytesToF256Vec r k + bytesToF256Vec h k
        = (bytesToF256Vec h k + bytesToF256Vec h k) +
          (bytesToF256Vec r k + bytesToF256Vec r k) := by ring
      _ = 0 := by simp only [hself]
  rw [hzero]
  simp only [combine, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]

/-- **Exact `2^-128` RLC soundness error for PoMFRIT UOV verification:** if `P(s) ≠ h ⊕ r`, a
uniform RLC challenge `l : Fin 45 → GF128` accepts `pomfritUovRlcResidual P l h r s = 0` with
probability **exactly** `2^-128`. -/
theorem pomfritUovRlc_soundness_error
    (P : Fin uovM → Matrix (Fin uovN) (Fin uovN) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular)
    (h r : FixedBytes uovM) (s : FixedBytes uovN)
    (hinvalid : bytesToF256Vec (uovEvalBytes P s) ≠ bytesToF256Vec h + bytesToF256Vec r) :
    (PMF.uniformOfFintype (Fin uovM → GF128)).toOuterMeasure
        {l | pomfritUovRlcResidual P l h r s = 0} =
      1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have hd : bytesToF256Vec (uovEvalBytes P s) + bytesToF256Vec r + bytesToF256Vec h ≠ 0 := by
    intro hzero
    apply hinvalid
    funext k
    have hk := congrFun hzero k
    simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
    have hself (x : F256) : x + x = 0 := CharTwo.add_self_eq_zero x
    calc
      bytesToF256Vec (uovEvalBytes P s) k
        = (bytesToF256Vec (uovEvalBytes P s) k + bytesToF256Vec r k + bytesToF256Vec h k) +
            (bytesToF256Vec h k + bytesToF256Vec r k) := by
          have : (bytesToF256Vec (uovEvalBytes P s) k + bytesToF256Vec r k + bytesToF256Vec h k) +
              (bytesToF256Vec h k + bytesToF256Vec r k) =
            bytesToF256Vec (uovEvalBytes P s) k +
              (bytesToF256Vec r k + bytesToF256Vec r k) +
              (bytesToF256Vec h k + bytesToF256Vec h k) := by ring
          rw [this, hself, hself, add_zero, add_zero]
      _ = bytesToF256Vec h k + bytesToF256Vec r k := by rw [hk, zero_add]
  have hset : {l : Fin uovM → GF128 | pomfritUovRlcResidual P l h r s = 0} =
      {l : Fin uovM → GF128 |
        combine l (bytesToF256Vec (uovEvalBytes P s) +
          bytesToF256Vec r + bytesToF256Vec h) = 0} := by
    ext l
    simp only [Set.mem_ofPred_eq, pomfritUovRlcResidual_eq_combine P hUT]
  rw [hset]
  exact toOuterMeasure_uniform_combine_eq_zero hd

/-! ### Checked non-vacuity witness -/

private example :
    let sig : Signature.Scheme Unit Unit (ZMod 2) (ZMod 2) :=
      ⟨pure ((), ()), fun _ y => pure y, fun _ y s => decide (s = y)⟩
    let cp : DelayedCP Unit (ZMod 2) (ZMod 2) Unit Unit Unit (ZMod 2 × ZMod 2) :=
      { State := Unit
        commitPrefix := fun _ _ => pure ((), ())
        proveFinish := fun _ r s _ _ => pure (r, s)
        proofDigest := fun _ _ => some ()
        verify := fun (_, h) _ _ rs => decide (rs.2 = h + rs.1)
        simJoint := fun _ _ _ => pure ((), fun h => pure (0, h)) }
    cp.Complete sig ∧ pomfritSigBytes = 5611 := by
  intro sig cp
  have hComp : cp.Complete sig := fun _ _ _ _ _ _ _ _ _ _ hv hpf => by
    supp_cases hpf [cp]
    exact ⟨rfl, hv⟩
  exact ⟨hComp, pomfritSigBytes_eq⟩

end Cslib.Crypto.AnonymousToken.PoMFRIT
