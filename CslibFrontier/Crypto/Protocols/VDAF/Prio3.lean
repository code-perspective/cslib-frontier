/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.FLP
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Information-Theoretic `Prio3` VDAF Core

Intermediate formalization of the information-theoretic `Prio3` VDAF core (motivated by
`draft-irtf-cfrg-vdaf`, background context; locator not verified; tracking issue `#18077`) over
any finite field `F`, any quotient-polynomial arithmetic-circuit `flp : FLP F inputLen numMul`,
and any linear truncation map `truncate : (Fin inputLen → F) →+ Agg`.

Each client computes a blinded FLP proof `π ← flp.prove x` and additively secret-shares
`⟨x, π⟩ : Prio3InputShare F inputLen numMul` across `s` aggregators via
`Cslib.ProbComp.sampleAdditiveShares`. In one preparation round (`prepRounds = 1`), aggregator `j`
evaluates the strictly linear FLP query `flp.query r x_j π_j`, `prepSharesToPrep` sums all `s`
query shares into the full verifier message `flp.query r (∑ x_j) (∑ π_j)`, and `prepNext` runs
`flp.decide` before emitting the truncated share `truncate x_j`.

## Scope

This module is an intermediate information-theoretic core under `#18077`, not a source-indexed
formalization of the full computational CFRG `Prio3` specification; no primary-source draft
revision, section/page locators, or `CslibFrontierResults/` entries are claimed, and
`draft-irtf-cfrg-vdaf` and Boneh–Boyle–Corrigan-Gibbs–Gilboa–Ishai (CRYPTO 2019) are cited only as
background context (locators not verified).

* **Idealized `query_rand` and single-challenge-per-batch reuse:** `prio3SingleChallengeCore`
  samples the shared verification key directly as a single uniform verifier challenge
  (`query_rand`) `r ←$ flp.Challenge` shared across all reports in a batch (setting `Nonce := Unit`,
  `PublicShare := Unit`, `AggParam := Unit`). This intermediate step falls short of full
  computational CFRG `Prio3` (`#18077`): it abstracts per-report secret `query_rand` derivation
  from `(verify_key, nonce)` via an XOF/PRF, omits public Fiat-Shamir `joint_rand` committed in
  `PublicShare`, and omits PRG-compressed input-share seeds. Reusing a single `r` across a batch
  suffices for single-report non-adaptive robustness with refinement
  (`prio3SingleChallengeCore_singleReport_robustness_le`, which evaluates one report under a fresh
  uniform `r`) and for per-challenge perfect zero-knowledge (`FLP.flp_zk` holds for every fixed
  `r : flp.Challenge`, so `prio3SingleChallengeCore_semiHonest_privacy` simulates every report in
  the batch conditioned on `r`). Under a shared `r`, however, multi-report soundness fails both
  adaptively (observing one honest-support `PrepMessage` reveals `r` and permits probability-`1`
  forgery on subsequent reports, witnessed below on `ZMod 17`) and non-adaptively with correlated
  acceptance (while the union bound `Pr[∃ i, accept_i] ≤ B * ε` still holds non-adaptively,
  simultaneous acceptance of `B` copies of a cheating report degrades from `ε ^ B` to `ε`, and
  partitioning the challenge space hits `Pr[∃ i, accept_i] = 1` at `B = 8` on `ZMod 17`).
* **Security regimes:** Robustness (`prio3SingleChallengeCore_singleReport_robustness_le`, for all
  `s : ℕ`) is proved in the single-report non-adaptive information-theoretic setting with batch
  aggregation refinement (`IsSingleReportRobust`); privacy
  (`prio3SingleChallengeCore_semiHonest_privacy`, requiring `[NeZero s]` to avoid `0 - 1 = 0`
  truncation) is proved in the information-theoretic static semi-honest coalition model.
* **Noncomputable specification:** All definitions are `noncomputable` probabilistic
  specifications over `ProbComp`/`PMF`; no computational running-time bounds, XOF/PRG reductions,
  or Poplar1 / VDPF multi-round VDAFs are proved here (remaining tracked in `#18077`).

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.Prio3InputShare`, `Cslib.Crypto.Protocols.VDAF.Prio3PrepState`:
  structured input-share and preparation-state records for `Prio3`.
* `Cslib.Crypto.Protocols.VDAF.prio3SingleChallengeCore`: the intermediate single-challenge
  information-theoretic `Prio3` VDAF core over any `FLP` and linear `truncate` map (falls short of
  full CFRG `Prio3`; tracked in `#18077`).
* `Cslib.Crypto.Protocols.VDAF.prio3ValidReport`: report validity predicate requiring the
  reconstructed measurement `∑ j, (inShares j).measurementShare` to satisfy `flp.circuit.Valid`.
* `Cslib.Crypto.Protocols.VDAF.prio3Refine`: refinement map reconstructing the submitted
  measurement vector `∑ j, (inShares j).measurementShare`.
* `Cslib.Crypto.Protocols.VDAF.uncheckedPrio3SingleChallengeCore`: ablation of
  `prio3SingleChallengeCore` omitting the FLP `decide` check in `prepNext`, used to witness the
  necessity of FLP verification for robustness.

## Main results

* `Cslib.Crypto.Protocols.VDAF.prio3SingleChallengeCore_correct`: exact honest-run correctness
  (`IsCorrect`) for the single-challenge IT core on all valid measurement batches and all `s ≥ 1`.
* `Cslib.Crypto.Protocols.VDAF.prio3SingleChallengeCore_batchRefinement`: aggregation refinement
  (`HasBatchRefinement`) showing every accepted batch of `prio3ValidReport`-satisfying submissions
  unshards to `(ms.map truncate).sum` with all refined measurements valid.
* `Cslib.Crypto.Protocols.VDAF.prio3SingleChallengeCore_singleReport_robustness_le`: single-report
  non-adaptive robustness with refinement (`IsSingleReportRobust`) for every `s : ℕ`, with zero
  disagreement error and invalid-acceptance error bounded by `flp.soundnessError`
  (`(2 * numMul) / (|F| - numMul)`).
* `Cslib.Crypto.Protocols.VDAF.prio3SingleChallengeCore_semiHonest_privacy`: exact
  `(s - 1)`-privacy (`IsTPrivate`) against any static semi-honest coalition of up to `s - 1`
  aggregators, even when observing all preparation transcripts and all aggregators' final aggregate
  shares.
* `Cslib.Crypto.Protocols.VDAF.uncheckedPrio3SingleChallengeCore_robustness_attack_advantage_one`:
  checked negative attack witness showing that omitting the FLP `decide` check lets a malicious
  client inject any invalid measurement with acceptance probability `= 1`.

## References

* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`, background context;
  locator not verified).
* D. Boneh, E. Boyle, H. Corrigan-Gibbs, N. Gilboa, Y. Ishai,
  *Zero-Knowledge Proofs on Secret-Shared Data via Fully Linear PCPs*, CRYPTO 2019
  (background context; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.VDAF

open Cslib.Crypto Cslib.Probability
open scoped BigOperators NNReal

/-! ### `Prio3` records and `AddCommGroup` structure -/

/-- Per-aggregator `Prio3` input share pairing an additive share of the measurement vector with an
additive share of the FLP proof. -/
@[ext]
structure Prio3InputShare (F : Type) (inputLen numMul : ℕ) where
  /-- Additive share of the client's measurement vector. -/
  measurementShare : Fin inputLen → F
  /-- Additive share of the client's FLP proof. -/
  proofShare : FLPProof F numMul

namespace Prio3InputShare

variable {F : Type} {inputLen numMul : ℕ}

/-- Equivalence between `Prio3InputShare F inputLen numMul` and its pair of coordinate fields. -/
@[expose] def equivProd (F : Type) (inputLen numMul : ℕ) :
    Prio3InputShare F inputLen numMul ≃ (Fin inputLen → F) × FLPProof F numMul where
  toFun sh := (sh.measurementShare, sh.proofShare)
  invFun
    | (x, π) => ⟨x, π⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance [DecidableEq F] : DecidableEq (Prio3InputShare F inputLen numMul) :=
  (equivProd F inputLen numMul).decidableEq

instance [Nonempty F] : Nonempty (Prio3InputShare F inputLen numMul) :=
  (equivProd F inputLen numMul).nonempty

instance [Fintype F] : Fintype (Prio3InputShare F inputLen numMul) :=
  Fintype.ofEquiv _ (equivProd F inputLen numMul).symm

instance [Zero F] : Zero (Prio3InputShare F inputLen numMul) :=
  ⟨⟨0, 0⟩⟩

instance [Add F] : Add (Prio3InputShare F inputLen numMul) :=
  ⟨fun a b => ⟨a.measurementShare + b.measurementShare, a.proofShare + b.proofShare⟩⟩

instance [Neg F] : Neg (Prio3InputShare F inputLen numMul) :=
  ⟨fun a => ⟨-a.measurementShare, -a.proofShare⟩⟩

instance [Sub F] : Sub (Prio3InputShare F inputLen numMul) :=
  ⟨fun a b => ⟨a.measurementShare - b.measurementShare, a.proofShare - b.proofShare⟩⟩

/-- Addition of `Prio3InputShare` values adds `measurementShare` coordinatewise. -/
@[simp] theorem add_measurementShare [Add F] (a b : Prio3InputShare F inputLen numMul) :
    (a + b).measurementShare = a.measurementShare + b.measurementShare := rfl

/-- Addition of `Prio3InputShare` values adds `proofShare` coordinatewise. -/
@[simp] theorem add_proofShare [Add F] (a b : Prio3InputShare F inputLen numMul) :
    (a + b).proofShare = a.proofShare + b.proofShare := rfl

/-- Zero `Prio3InputShare` has `measurementShare = 0`. -/
@[simp] theorem zero_measurementShare [Zero F] :
    (0 : Prio3InputShare F inputLen numMul).measurementShare = 0 := rfl

/-- Zero `Prio3InputShare` has `proofShare = 0`. -/
@[simp] theorem zero_proofShare [Zero F] :
    (0 : Prio3InputShare F inputLen numMul).proofShare = 0 := rfl

/-- Subtraction of `Prio3InputShare` values subtracts `measurementShare` coordinatewise. -/
@[simp] theorem sub_measurementShare [Sub F] (a b : Prio3InputShare F inputLen numMul) :
    (a - b).measurementShare = a.measurementShare - b.measurementShare := rfl

/-- Subtraction of `Prio3InputShare` values subtracts `proofShare` coordinatewise. -/
@[simp] theorem sub_proofShare [Sub F] (a b : Prio3InputShare F inputLen numMul) :
    (a - b).proofShare = a.proofShare - b.proofShare := rfl

instance [AddCommGroup F] : AddCommGroup (Prio3InputShare F inputLen numMul) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Prio3InputShare.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Prio3InputShare.ext (zero_add _) (zero_add _)
  add_zero a := Prio3InputShare.ext (add_zero _) (add_zero _)
  neg_add_cancel a := Prio3InputShare.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := Prio3InputShare.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := Prio3InputShare.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private theorem sum_measurementShare {ι : Type*} [AddCommGroup F]
    (s : Finset ι) (f : ι → Prio3InputShare F inputLen numMul) :
    (∑ j ∈ s, f j).measurementShare = ∑ j ∈ s, (f j).measurementShare := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_measurementShare]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_measurementShare, ih]

private theorem sum_proofShare {ι : Type*} [AddCommGroup F]
    (s : Finset ι) (f : ι → Prio3InputShare F inputLen numMul) :
    (∑ j ∈ s, f j).proofShare = ∑ j ∈ s, (f j).proofShare := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_proofShare]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_proofShare, ih]

end Prio3InputShare

/-- Local preparation state carried by a `Prio3` aggregator between `prepInit` and `prepNext`. -/
structure Prio3PrepState (F Agg : Type) where
  /-- Secret verifier challenge (`query_rand`) field element `r` used by `FLP.decide`. -/
  verifyKey : F
  /-- Precomputed truncated output share released if `FLP.decide` accepts. -/
  outShare : Agg

/-! ### `Prio3` VDAF construction -/

section Prio3Scheme

variable {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
variable {inputLen numMul : ℕ}

/-- Intermediate single-challenge information-theoretic `s`-aggregator `Prio3` VDAF core (`#18077`),
falling short of full CFRG `Prio3` (`draft-irtf-cfrg-vdaf`, locator not verified): it samples a
single shared verifier challenge (`query_rand`) `r ←$ flp.Challenge` reused across all reports in a
batch (setting `Nonce := Unit`, `PublicShare := Unit`, `AggParam := Unit`) and omits per-report
XOF/PRF `query_rand` derivation, public `joint_rand`, and PRG seed compression. -/
@[expose] noncomputable def prio3SingleChallengeCore (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    VDAF s (Fin inputLen → F) Unit flp.Challenge Unit Unit
      (Prio3InputShare F inputLen numMul) (Prio3PrepState F Agg)
      (FLPVerifierMsg F) (FLPVerifierMsg F) Agg Agg Agg where
  prepRounds := 1
  sampleVerifyKey := $ᵗ flp.Challenge
  shard := fun x _ => do
    let π ← flp.prove x
    let shares ← ProbComp.sampleAdditiveShares s ⟨x, π⟩
    pure ⟨(), shares⟩
  prepInit := fun r _ _ _ _ sh =>
    some ⟨⟨r.val, truncate sh.measurementShare⟩, flp.query r.val sh.measurementShare sh.proofShare⟩
  prepSharesToPrep := fun _ prepShares =>
    some (∑ j : Fin s, prepShares j)
  prepNext := fun st msg =>
    if flp.decide st.verifyKey msg then
      .finish st.outShare
    else
      .reject
  aggregate := fun _ outs => outs.sum
  unshard := fun _ aggShares _ => some (∑ j : Fin s, aggShares j)

/-- Report validity for `prio3SingleChallengeCore`: the sum of the submitted measurement shares
satisfies the FLP validity circuit. -/
@[expose] def prio3ValidReport (flp : FLP F inputLen numMul) {s : ℕ}
    (_aggParam : Unit) (_nonce : Unit) (_pubShare : Unit)
    (inShares : Fin s → Prio3InputShare F inputLen numMul) : Prop :=
  flp.circuit.Valid (∑ j : Fin s, (inShares j).measurementShare)

/-- Per-submission refinement map for `prio3SingleChallengeCore`: reconstructs the submitted
measurement vector as the sum of all `s` aggregators' measurement shares. -/
@[expose] def prio3Refine {s : ℕ}
    (_aggParam : Unit) (_nonce : Unit) (_pubShare : Unit)
    (inShares : Fin s → Prio3InputShare F inputLen numMul) : Fin inputLen → F :=
  ∑ j : Fin s, (inShares j).measurementShare

/-- Ablation of `prio3SingleChallengeCore` that omits the FLP `decide` check in `prepNext`,
accepting every submitted share unconditionally. Used to witness that FLP verification is necessary
for robustness. -/
@[expose] noncomputable def uncheckedPrio3SingleChallengeCore (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    VDAF s (Fin inputLen → F) Unit flp.Challenge Unit Unit
      (Prio3InputShare F inputLen numMul) (Prio3PrepState F Agg)
      (FLPVerifierMsg F) (FLPVerifierMsg F) Agg Agg Agg :=
  { prio3SingleChallengeCore flp truncate s with
    prepNext := fun st _ => .finish st.outShare }

private theorem prio3_runPrep_eq (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ)
    (r : flp.Challenge) (inShares : Fin s → Prio3InputShare F inputLen numMul) :
    (prio3SingleChallengeCore flp truncate s).runPrep r () () () inShares =
      let prepShares : Fin s → FLPVerifierMsg F :=
        fun j => flp.query r.val (inShares j).measurementShare (inShares j).proofShare
      let msg : FLPVerifierMsg F :=
        flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
          (∑ j : Fin s, (inShares j).proofShare)
      ⟨[⟨fun j => some (prepShares j), some msg⟩],
        fun j =>
          if flp.decide r.val msg then
            some (truncate (inShares j).measurementShare)
          else
            none⟩ := by
  have hsum : (∑ j : Fin s, flp.query r.val (inShares j).measurementShare
      (inShares j).proofShare) =
      flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
        (∑ j : Fin s, (inShares j).proofShare) :=
    flp.query_sum r.val Finset.univ (fun j => (inShares j).measurementShare)
      (fun j => (inShares j).proofShare)
  simp only [VDAF.runPrep, VDAF.runPrepSteps, prio3SingleChallengeCore, VDAF.sequenceFin_some, hsum]
  by_cases hdec : flp.decide r.val
      (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
        (∑ j : Fin s, (inShares j).proofShare)) = true
  · simp only [VDAF.trailingContinueRounds, hdec, ↓reduceIte, VDAF.PrepStep.toContinue?,
      Option.isSome_none, Bool.false_eq_true, exists_false, VDAF.PrepStep.toFinish?]
  · simp only [VDAF.trailingContinueRounds, hdec, Bool.false_eq_true, ↓reduceIte,
      VDAF.PrepStep.toContinue?, Option.isSome_none, exists_false, VDAF.PrepStep.toFinish?]

private theorem prio3_shard_support_valid (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (r : flp.Challenge) {x : Fin inputLen → F} (hx : flp.circuit.Valid x)
    {sh : VDAF.ShardOutput Unit (Prio3InputShare F inputLen numMul) s}
    (hsh : sh ∈ (ProbComp.eval ((prio3SingleChallengeCore flp truncate s).shard x ())).support) :
    (∑ j : Fin s, (sh.inputShares j).measurementShare) = x ∧
    ∀ j : Fin s,
      ((prio3SingleChallengeCore flp truncate s).runPrep r () () () sh.inputShares).outShares j =
        some (truncate (sh.inputShares j).measurementShare) := by
  simp only [prio3SingleChallengeCore, pmf_norm] at hsh
  rw [PMF.mem_support_bind_iff] at hsh
  rcases hsh with ⟨π, hπ, hsh⟩
  rw [PMF.mem_support_bind_iff] at hsh
  rcases hsh with ⟨shares, hshares, hsh⟩
  rw [PMF.mem_support_pure_iff] at hsh
  subst hsh
  have hsum_all := ProbComp.sum_sampleAdditiveShares _ hshares
  have hsum_x : ∑ j : Fin s, (shares j).measurementShare = x := by
    rw [← Prio3InputShare.sum_measurementShare, hsum_all]
  have hsum_π : ∑ j : Fin s, (shares j).proofShare = π := by
    rw [← Prio3InputShare.sum_proofShare, hsum_all]
  refine ⟨hsum_x, fun j => ?_⟩
  rw [prio3_runPrep_eq]
  have hdec : flp.decide r.val (flp.query r.val
      (∑ i : Fin s, (shares i).measurementShare) (∑ i : Fin s, (shares i).proofShare)) = true := by
    rw [hsum_x, hsum_π]
    exact flp.decide_query_of_mem_support_prove hx hπ r.val
  simp only [hdec, ↓reduceIte]

/-! ### Exact Honest-Run Correctness -/

private theorem prio3_runBatchPrep_support (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (r : flp.Challenge) :
    ∀ (reports : List (VDAF.Report (Fin inputLen → F) Unit)),
      (∀ rep ∈ reports, flp.circuit.Valid rep.measurement) →
      ∀ trace ∈ (ProbComp.eval
        ((prio3SingleChallengeCore flp truncate s).runBatchPrep I r () reports)).support,
        trace.allReportsAccepted = true ∧
        (∑ j : Fin s, (trace.outShares j).sum) =
          (reports.map (fun rep => truncate rep.measurement)).sum
  | [], _, trace, hsupp => by
      simp only [VDAF.runBatchPrep, pmf_norm] at hsupp
      rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      simp only [List.sum_nil, Finset.sum_const_zero, List.map_nil, and_self]
  | rep :: rest, hvalid, trace, hsupp => by
      have hrep : flp.circuit.Valid rep.measurement := hvalid rep List.mem_cons_self
      have hrest : ∀ r' ∈ rest, flp.circuit.Valid r'.measurement :=
        fun r' hr' => hvalid r' (List.mem_cons_of_mem rep hr')
      simp only [VDAF.runBatchPrep, pmf_norm] at hsupp
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨sh, hsh, hsupp⟩
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨tail, htail, hsupp⟩
      rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      have ⟨hsum_x, hout⟩ := prio3_shard_support_valid flp truncate s r hrep hsh
      have hih := prio3_runBatchPrep_support flp truncate s I r rest hrest tail htail
      have hall :
          ((prio3SingleChallengeCore flp truncate s).runPrep r () () ()
            sh.inputShares).allAccepted = true := by
        simp only [VDAF.PrepTranscript.allAccepted, hout, Option.isSome_some, implies_true,
          decide_true]
      refine ⟨by simp only [hall, hih.1, Bool.and_self], ?_⟩
      dsimp only
      have hnonce : rep.nonce = () := rfl
      have hpub : sh.publicShare = () := rfl
      rw [hnonce, hpub]
      simp only [hout, List.sum_cons, Finset.sum_add_distrib, ← map_sum, hsum_x, hih.2,
        List.map_cons]

/-- Intermediate single-challenge IT core step (falls short of full computational CFRG `Prio3`,
tracked in `#18077`): exact honest-run correctness (`IsCorrect`) for `prio3SingleChallengeCore`
over any finite field `F`, quotient-polynomial FLP `flp`, linear truncation map `truncate`, and
aggregator count `s ≥ 1` (in particular all `s ≥ 2`), recovering `(ms.map truncate).sum` with
probability `1` on every batch of valid measurements. -/
theorem prio3SingleChallengeCore_correct (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s] :
    (prio3SingleChallengeCore flp truncate s).IsCorrect
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum) := by
  intro ⟨⟩ reports hvalid
  simp only [VDAF.runHonestBatch, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun trace hsupp => ?_
  have ⟨hacc, hsum⟩ := prio3_runBatchPrep_support flp truncate s ∅ r reports hvalid trace hsupp
  simp only [hacc, ↓reduceIte, prio3SingleChallengeCore, hsum, List.map_map, Function.comp_def,
    ProbComp.eval_pure]

/-! ### Batch Aggregation Refinement and Single-Report Non-Adaptive Robustness -/

private theorem prio3_runSubmissionsOutShares_sum (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) (r : flp.Challenge) :
    ∀ (subs : List (VDAF.ClientSubmission Unit Unit (Prio3InputShare F inputLen numMul) s))
      (outLists : Fin s → List Agg),
      (prio3SingleChallengeCore flp truncate s).runSubmissionsOutShares r () subs =
        some outLists →
      (∑ j : Fin s, (outLists j).sum) =
        (subs.map fun sub => truncate (prio3Refine () () () sub.inputShares)).sum
  | [], outLists, h => by
      simp only [VDAF.runSubmissionsOutShares, Option.some.injEq] at h
      subst h
      simp only [List.sum_nil, Finset.sum_const_zero, List.map_nil]
  | sub :: rest, outLists, h => by
      simp only [VDAF.runSubmissionsOutShares, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨outs, houts, tail, htail, rfl⟩
      have hih := prio3_runSubmissionsOutShares_sum flp truncate s r rest tail htail
      have hseq := (VDAF.sequenceFin_eq_some_iff _ _).mp houts
      have houtj : ∀ j : Fin s, outs j = truncate (sub.inputShares j).measurementShare := by
        intro j
        have hj := hseq j
        have hnonce : sub.nonce = () := rfl
        have hpub : sub.publicShare = () := rfl
        rw [hnonce, hpub, prio3_runPrep_eq] at hj
        dsimp only at hj
        split_ifs at hj with hdec
        exact Option.some.inj hj.symm
      simp only [List.sum_cons, houtj, Finset.sum_add_distrib, ← map_sum, hih, List.map_cons,
        prio3Refine]

/-- Intermediate single-challenge IT core step (falls short of full CFRG `Prio3`, `#18077`):
aggregation refinement (`HasBatchRefinement`) for `prio3SingleChallengeCore` for every `s : ℕ`.
Every accepted batch of `prio3ValidReport`-satisfying submissions refines to valid measurements
`ms` (`prio3Refine`) and unshards to `some ((ms.map truncate).sum)`. -/
theorem prio3SingleChallengeCore_batchRefinement (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    (prio3SingleChallengeCore flp truncate s).HasBatchRefinement
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum)
      (prio3ValidReport flp)
      prio3Refine where
  refine_valid := fun _ _ _ _ h => h
  unshard_eq := fun r _ _ subs outLists _ hrun => by
    simp only [prio3SingleChallengeCore,
      prio3_runSubmissionsOutShares_sum flp truncate s r subs outLists hrun,
      List.map_map, Function.comp_def]

/-- Intermediate single-report non-adaptive IT core step (falls short of full CFRG `Prio3` and
multi-report shared-key soundness, tracked in `#18077`): single-report non-adaptive robustness with
aggregation refinement (`IsSingleReportRobust`) for `prio3SingleChallengeCore`, holding for every
aggregator count `s : ℕ`. Against any malicious client submitting arbitrary malformed input shares
`inShares : Fin s → Prio3InputShare F inputLen numMul`:
1. Honest aggregators never disagree (`disagreementGame` has success probability `0`).
2. Whenever `prio3ValidReport` fails (`¬ flp.circuit.Valid (∑ j, (inShares j).measurementShare)`),
   the probability over uniform `r ←$ flp.Challenge` that any honest aggregator accepts is at most
   `flp.soundnessError` (`(2 * numMul) / (|F| - numMul)`).
3. Every accepted batch of `prio3ValidReport`-satisfying submissions unshards to
   `some ((ms.map truncate).sum)` for valid refined measurements `ms`. -/
theorem prio3SingleChallengeCore_singleReport_robustness_le (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) :
    (prio3SingleChallengeCore flp truncate s).IsSingleReportRobust
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum)
      (prio3ValidReport flp)
      prio3Refine
      flp.soundnessError where
  prepRobust :=
    { disagreement_le := by
        intro _ _ _ inShares
        have hconst : ∀ r : flp.Challenge,
            (!((prio3SingleChallengeCore flp truncate s).runPrep r () () () inShares).consistent) =
              false := by
          intro r
          rw [prio3_runPrep_eq]
          by_cases hdec : flp.decide r.val
              (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
                (∑ j : Fin s, (inShares j).proofShare)) = true
          · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted, hdec,
              ↓reduceIte, Option.isSome_some, implies_true, decide_true, Bool.true_or,
              Bool.not_true]
          · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.anyAccepted, hdec,
              Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, exists_false,
              decide_false, Bool.not_false, Bool.or_true, Bool.not_true]
        have hgame : (prio3SingleChallengeCore flp truncate s).disagreementGame () () () inShares =
            PMF.pure false := by
          simp only [VDAF.disagreementGame, pmf_norm, hconst, PMF.bind_const]
        simp only [hgame, Game.succProbability_pure_false, zero_le]
      invalidAccept_le := by
        intro _ _ _ inShares hinvalid
        rcases eq_or_ne s 0 with rfl | hs
        · have hfalse : ∀ r : flp.Challenge,
              ((prio3SingleChallengeCore flp truncate 0).runPrep r () () () inShares).anyAccepted =
                false :=
            fun _ => by
              simp only [VDAF.PrepTranscript.anyAccepted, IsEmpty.exists_iff, decide_false]
          simp only [VDAF.invalidAcceptGame, pmf_norm, hfalse, PMF.bind_const,
            Game.succProbability_pure_false, zero_le]
        · have : NeZero s := ⟨hs⟩
          have hgame : (prio3SingleChallengeCore flp truncate s).invalidAcceptGame
              () () () inShares =
              flp.verifyGame (∑ j : Fin s, (inShares j).measurementShare)
                (∑ j : Fin s, (inShares j).proofShare) := by
            have hpoint : ∀ r : flp.Challenge,
                ((prio3SingleChallengeCore flp truncate s).runPrep r () () ()
                  inShares).anyAccepted =
                  flp.decide r.val (flp.query r.val
                    (∑ j : Fin s, (inShares j).measurementShare)
                    (∑ j : Fin s, (inShares j).proofShare)) := by
              intro r
              rw [prio3_runPrep_eq]
              by_cases hdec : flp.decide r.val
                  (flp.query r.val (∑ j : Fin s, (inShares j).measurementShare)
                    (∑ j : Fin s, (inShares j).proofShare)) = true
              · simp only [VDAF.PrepTranscript.anyAccepted, hdec, ↓reduceIte, Option.isSome_some,
                  decide_eq_true_eq]
                exact ⟨0, trivial⟩
              · simp only [VDAF.PrepTranscript.anyAccepted, hdec, Bool.false_eq_true, ↓reduceIte,
                  Option.isSome_none, exists_false, decide_false]
            simp only [VDAF.invalidAcceptGame, FLP.verifyGame, pmf_norm, hpoint]
            rfl
          rw [hgame]
          exact flp.succProbability_verifyGame_le hinvalid _ }
  refinement := prio3SingleChallengeCore_batchRefinement flp truncate s

/-! ### Information-Theoretic Static Semi-Honest `(s - 1)`-Privacy -/

private structure SimOneOutput (F Agg : Type) (inputLen numMul s : ℕ)
    (I : Finset (Fin s)) (j₀ : Fin s) where
  reportView : VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
    (FLPVerifierMsg F) (FLPVerifierMsg F) s I
  partialOut : (k : Finset.univ.erase j₀) → Agg

private structure SimBatchOutput (F Agg : Type) (inputLen numMul s : ℕ)
    (I : Finset (Fin s)) (j₀ : Fin s) where
  reportViews : List (VDAF.ReportCoalitionView Unit (Prio3InputShare F inputLen numMul)
    (FLPVerifierMsg F) (FLPVerifierMsg F) s I)
  partialAgg : (k : Finset.univ.erase j₀) → Agg

private noncomputable def mkSimOne (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge)
    (v : FLPVerifierMsg F)
    (sub : (k : Finset.univ.erase j₀) → Prio3InputShare F inputLen numMul) :
    SimOneOutput F Agg inputLen numMul s I j₀ :=
  let prepShares : Fin s → FLPVerifierMsg F := fun j =>
    if h : j = j₀ then
      v - ∑ k : Finset.univ.erase j₀,
        flp.query r.val (sub k).measurementShare (sub k).proofShare
    else
      flp.query r.val
        (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).measurementShare
        (sub ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩).proofShare
  ⟨⟨(), fun j => sub ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ j.property),
      Finset.mem_univ j.val⟩⟩, [⟨fun j => some (prepShares j), some v⟩]⟩,
    fun k => truncate (sub k).measurementShare⟩

private noncomputable def realOneOut (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (r : flp.Challenge)
    (shares : Fin s → Prio3InputShare F inputLen numMul) :
    SimOneOutput F Agg inputLen numMul s I j₀ :=
  ⟨⟨(), I.restrict shares,
    ((prio3SingleChallengeCore flp truncate s).runPrep r () () () shares).rounds⟩,
    fun k => truncate (shares k.val).measurementShare⟩

private def combineSimOne {s : ℕ} {I : Finset (Fin s)} {j₀ : Fin s}
    (one : SimOneOutput F Agg inputLen numMul s I j₀)
    (tail : SimBatchOutput F Agg inputLen numMul s I j₀) :
    SimBatchOutput F Agg inputLen numMul s I j₀ :=
  ⟨one.reportView :: tail.reportViews, fun k => one.partialOut k + tail.partialAgg k⟩

private noncomputable def prio3SimOne (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    ProbComp (SimOneOutput F Agg inputLen numMul s I j₀) := do
  let v ← flp.simVerifier r.val
  let sub ← $ᵗ ((k : Finset.univ.erase j₀) → Prio3InputShare F inputLen numMul)
  pure (mkSimOne flp truncate I j₀ hj₀ r v sub)

private noncomputable def prio3SimBatch (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    List Unit → ProbComp (SimBatchOutput F Agg inputLen numMul s I j₀)
  | [] => pure ⟨[], fun _ => 0⟩
  | _ :: rest => do
      let one ← prio3SimOne flp truncate I j₀ hj₀ r
      let tail ← prio3SimBatch flp truncate I j₀ hj₀ r rest
      pure (combineSimOne one tail)

private def finishAggShares {s : ℕ} (j₀ : Fin s) (agg : Agg)
    (partialAgg : (k : Finset.univ.erase j₀) → Agg) : Fin s → Agg :=
  fun j =>
    if h : j = j₀ then
      agg - ∑ k : Finset.univ.erase j₀, partialAgg k
    else
      partialAgg ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩

private noncomputable def prio3Simulator (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) {s : ℕ}
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) :
    Unit → List Unit → Agg →
      ProbComp (VDAF.BatchCoalitionView flp.Challenge Unit
        (Prio3InputShare F inputLen numMul) (FLPVerifierMsg F) (FLPVerifierMsg F) Agg s I) :=
  fun _ nonces agg => do
    let r ← $ᵗ flp.Challenge
    let batch ← prio3SimBatch flp truncate I j₀ hj₀ r nonces
    pure ⟨r, batch.reportViews, finishAggShares j₀ agg batch.partialAgg⟩

private theorem prio3_simOne_eq_real (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) :
    (ProbComp.eval ((prio3SingleChallengeCore flp truncate s).shard x ())).map
      (fun sh => realOneOut flp truncate I j₀ r sh.inputShares) =
    ProbComp.eval (prio3SimOne flp truncate I j₀ hj₀ r) := by
  have hreal_step : ∀ π : FLPProof F numMul,
      (ProbComp.eval (ProbComp.sampleAdditiveShares s (Prio3InputShare.mk x π))).map
        (realOneOut flp truncate I j₀ r) =
      (PMF.uniformOfFintype ((k : Finset.univ.erase j₀) → Prio3InputShare F inputLen numMul)).map
        (mkSimOne flp truncate I j₀ hj₀ r (flp.query r.val x π)) := by
    intro π
    rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ (Prio3InputShare.mk x π),
      PMF.map_comp]
    congr 1
    funext sub
    have hsum_all := ProbComp.sum_completeSharesErase j₀ (Prio3InputShare.mk x π) sub
    simp only [Function.comp_def, realOneOut, mkSimOne, prio3_runPrep_eq,
      ← Prio3InputShare.sum_measurementShare, ← Prio3InputShare.sum_proofShare, hsum_all,
      SimOneOutput.mk.injEq, VDAF.ReportCoalitionView.mk.injEq, List.cons.injEq,
      VDAF.PrepRound.mk.injEq, and_true, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · funext ⟨j, hj⟩
      simp only [Finset.restrict, ProbComp.completeSharesErase,
        show j ≠ j₀ from fun h => hj₀ (h ▸ hj), ↓reduceDIte]
    · funext j
      congr 1
      by_cases hj : j = j₀
      · subst hj
        simp only [ProbComp.completeSharesErase, ↓reduceDIte,
          Prio3InputShare.sub_measurementShare, Prio3InputShare.sub_proofShare,
          Prio3InputShare.sum_measurementShare, Prio3InputShare.sum_proofShare,
          flp.query_sub, flp.query_sum]
      · simp only [ProbComp.completeSharesErase, hj, ↓reduceDIte]
    · funext ⟨k, hk⟩
      simp only [ProbComp.completeSharesErase, (Finset.mem_erase.mp hk).1, ↓reduceDIte]
  have hzk := flp.flp_zk hx r
  simp only [pmf_norm] at hzk
  simp only [prio3SingleChallengeCore, pmf_norm, prio3SimOne, ProbComp.eval_uniform]
  change (ProbComp.eval (flp.prove x)).bind (fun π =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares s (Prio3InputShare.mk x π))).map
        (realOneOut flp truncate I j₀ r)) = _
  simp only [hreal_step]
  rw [← hzk, PMF.bind_bind]
  simp only [PMF.pure_bind]
  rfl

private theorem prio3_simBatch_eq_real (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (I : Finset (Fin s)) (j₀ : Fin s) (hj₀ : j₀ ∉ I) (r : flp.Challenge) :
    ∀ (reports : List (VDAF.Report (Fin inputLen → F) Unit)),
      (∀ rep ∈ reports, flp.circuit.Valid rep.measurement) →
      (ProbComp.eval
        ((prio3SingleChallengeCore flp truncate s).runBatchPrep I r () reports)).map
        (fun trace => SimBatchOutput.mk trace.reportViews
          (fun k : Finset.univ.erase j₀ => (trace.outShares k.val).sum)) =
      ProbComp.eval (prio3SimBatch flp truncate I j₀ hj₀ r (reports.map VDAF.Report.nonce))
  | [], _ => by
      simp only [VDAF.runBatchPrep, prio3SimBatch, List.map_nil, pmf_norm, List.sum_nil]
  | ⟨m, ()⟩ :: rest, hvalid => by
      have hrep : flp.circuit.Valid m := hvalid ⟨m, ()⟩ List.mem_cons_self
      have ih := prio3_simBatch_eq_real flp truncate s I j₀ hj₀ r rest
        (fun r' hr' => hvalid r' (List.mem_cons_of_mem _ hr'))
      have hone := prio3_simOne_eq_real flp truncate s I j₀ hj₀ r hrep
      simp only [VDAF.runBatchPrep, List.map_cons, prio3SimBatch, pmf_norm]
      rw [← hone, ← ih]
      simp only [pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun sh hsh => ?_
      have hout := (prio3_shard_support_valid flp truncate s r hrep hsh).2
      congr 1
      funext tail
      have hpub : sh.publicShare = () := rfl
      simp only [combineSimOne, realOneOut, hpub, hout, List.sum_cons]

/-- Intermediate single-challenge IT core step (falls short of full computational CFRG `Prio3`,
tracked in `#18077`): information-theoretic static semi-honest `(s - 1)`-privacy for
`prio3SingleChallengeCore` (requiring `[NeZero s]` to avoid `0 - 1 = 0` truncation). For every
static semi-honest coalition `I` of at most `s - 1` corrupted aggregators, the joint distribution
of the shared challenge `r`, all per-report coalition views (including every honest aggregator's
broadcast preparation shares), and all aggregators' final aggregate shares is perfectly
simulatable from the report count and aggregate sum alone. -/
theorem prio3SingleChallengeCore_semiHonest_privacy (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s] :
    (prio3SingleChallengeCore flp truncate s).IsTPrivate (s - 1)
      (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map truncate).sum) := by
  intro I hI
  have hne : I ≠ Finset.univ := by
    intro huniv
    subst huniv
    have hcard : (Finset.univ : Finset (Fin s)).card = s := by
      simp only [Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < s := NeZero.pos s
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, j₀ ∉ I := by
    by_contra! h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨prio3Simulator flp truncate I j₀ hj₀, fun _ reports hvalid => ?_⟩
  simp only [VDAF.realBatchView, prio3Simulator, pmf_norm]
  change (ProbComp.eval ($ᵗ flp.Challenge)).bind _ = (ProbComp.eval ($ᵗ flp.Challenge)).bind _
  congr 1
  funext r
  have hagg :
      (ProbComp.eval
        ((prio3SingleChallengeCore flp truncate s).runBatchPrep I r () reports)).bind
        (fun trace => PMF.pure
          (VDAF.BatchCoalitionView.mk r trace.reportViews
            (fun j => (prio3SingleChallengeCore flp truncate s).aggregate ()
              (trace.outShares j)))) =
      ((ProbComp.eval
        ((prio3SingleChallengeCore flp truncate s).runBatchPrep I r () reports)).map
        (fun trace => SimBatchOutput.mk trace.reportViews
          (fun k : Finset.univ.erase j₀ => (trace.outShares k.val).sum))).map
        (fun batch => VDAF.BatchCoalitionView.mk r batch.reportViews
          (finishAggShares j₀ ((reports.map VDAF.Report.measurement).map truncate).sum
            batch.partialAgg)) := by
    rw [PMF.map_comp]
    change (ProbComp.eval
      ((prio3SingleChallengeCore flp truncate s).runBatchPrep I r () reports)).map _ = _
    refine PMF.map_congr_on_support _ _ _ fun trace hsupp => ?_
    have hsum := (prio3_runBatchPrep_support flp truncate s I r reports hvalid trace hsupp).2
    simp only [Function.comp_def, List.map_map, prio3SingleChallengeCore]
    congr 1
    funext j
    by_cases hj : j = j₀
    · subst hj
      simp only [finishAggShares, ↓reduceDIte]
      have hsplit : (∑ i : Fin s, (trace.outShares i).sum) =
          (trace.outShares j).sum + ∑ k : Finset.univ.erase j, (trace.outShares k.val).sum := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.sum_attach]
        rfl
      rw [← hsum, hsplit, add_sub_cancel_right]
    · simp only [finishAggShares, hj, ↓reduceDIte]
  rw [hagg, prio3_simBatch_eq_real flp truncate s I j₀ hj₀ r reports hvalid]
  rfl

/-! ### Checked Negative Attack Witness (Omitting the FLP Check) -/

/-- **Checked Negative Attack Witness**: when the FLP `decide` check is omitted
(`uncheckedPrio3SingleChallengeCore`), any invalid measurement `x` (`¬ flp.circuit.Valid x`) can be
split into malformed input shares that violate `prio3ValidReport` yet are accepted by honest
aggregators with exact probability `1`. -/
theorem uncheckedPrio3SingleChallengeCore_robustness_attack_advantage_one
    (flp : FLP F inputLen numMul)
    (truncate : (Fin inputLen → F) →+ Agg) (s : ℕ) [NeZero s]
    (x : Fin inputLen → F) (hx : ¬ flp.circuit.Valid x) :
    ∃ inShares : Fin s → Prio3InputShare F inputLen numMul,
      ¬ prio3ValidReport flp () () () inShares ∧
      Game.succProbability
        ((uncheckedPrio3SingleChallengeCore flp truncate s).invalidAcceptGame () () () inShares) =
        1 := by
  let inShares : Fin s → Prio3InputShare F inputLen numMul :=
    fun j => if j = 0 then ⟨x, 0⟩ else 0
  have hsum : ∑ j : Fin s, (inShares j).measurementShare = x := by
    rw [Finset.sum_eq_single (0 : Fin s)]
    · simp only [inShares, ↓reduceIte]
    · intro j _ hj
      simp only [inShares, hj, ↓reduceIte, Prio3InputShare.zero_measurementShare]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  refine ⟨inShares, by simp only [prio3ValidReport, hsum]; exact hx, ?_⟩
  have hgame : (uncheckedPrio3SingleChallengeCore flp truncate s).invalidAcceptGame
      () () () inShares = PMF.pure true := by
    have hconst : ∀ r : flp.Challenge,
        ((uncheckedPrio3SingleChallengeCore flp truncate s).runPrep r () () ()
          inShares).anyAccepted = true := by
      intro r
      simp only [VDAF.runPrep, VDAF.runPrepSteps, uncheckedPrio3SingleChallengeCore,
        prio3SingleChallengeCore, VDAF.sequenceFin_some, VDAF.PrepStep.toFinish?,
        VDAF.PrepTranscript.anyAccepted, Option.isSome_some, decide_eq_true_eq]
      exact ⟨0, trivial⟩
    simp only [VDAF.invalidAcceptGame, pmf_norm, hconst, PMF.bind_const]
  rw [hgame, Game.succProbability_pure_true]

end Prio3Scheme

/-! ### Concrete finite-field non-vacuity witnesses (`F = ZMod 17`, `s = 2`) -/

section ConcreteWitnesses

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def prio3CountPts17 : Fin 2 → ZMod 17 :=
  Fin.cases 0 (fun _ => 1)

private theorem prio3CountPts17_injective : Function.Injective prio3CountPts17 := by
  decide

private def prio3CountFLP17 : FLP (ZMod 17) 1 1 where
  circuit := prio3CountCircuit (ZMod 17)
  pts := prio3CountPts17
  pts_injective := prio3CountPts17_injective

private def evalZeroHom {F : Type} [AddCommGroup F] {n : ℕ} [NeZero n] :
    (Fin n → F) →+ F where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

private example :
    let flp := prio3CountFLP17
    let v := prio3SingleChallengeCore flp (evalZeroHom (F := ZMod 17) (n := 1)) 2
    let xValid : Fin 1 → ZMod 17 := fun _ => 1
    let xInvalid : Fin 1 → ZMod 17 := fun _ => 2
    flp.circuit.Valid xValid ∧
    ¬ flp.circuit.Valid xInvalid ∧
    Pr[flp.honestVerifyGame xValid] = 1 ∧
    (flp.soundnessError : ℝ) < 1 ∧
    v.IsCorrect (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum) ∧
    v.IsSingleReportRobust (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum)
      (prio3ValidReport flp) prio3Refine flp.soundnessError ∧
    v.IsTPrivate 1 (fun _ x => flp.circuit.Valid x)
      (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum) ∧
    ∃ inShares : Fin 2 → Prio3InputShare (ZMod 17) 1 1,
      ¬ prio3ValidReport flp () () () inShares ∧
      Game.succProbability
        ((uncheckedPrio3SingleChallengeCore flp (evalZeroHom (F := ZMod 17) (n := 1))
          2).invalidAcceptGame () () () inShares) = 1 := by
  have hxV : prio3CountFLP17.circuit.Valid (fun _ => (1 : ZMod 17)) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inr rfl)
  have hxI : ¬ prio3CountFLP17.circuit.Valid (fun _ => (2 : ZMod 17)) := by
    dsimp only [prio3CountFLP17]
    rw [prio3CountCircuit_valid_iff]
    decide
  have hlt : (prio3CountFLP17.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]
    norm_num
  exact ⟨hxV, hxI, prio3CountFLP17.flp_complete hxV, hlt,
    prio3SingleChallengeCore_correct prio3CountFLP17 evalZeroHom 2,
    prio3SingleChallengeCore_singleReport_robustness_le prio3CountFLP17 evalZeroHom 2,
    prio3SingleChallengeCore_semiHonest_privacy prio3CountFLP17 evalZeroHom 2,
    uncheckedPrio3SingleChallengeCore_robustness_attack_advantage_one
      prio3CountFLP17 evalZeroHom 2 _ hxI⟩

private def prio3SumPts17 : Fin 5 → ZMod 17 :=
  fun i => (i.val : ZMod 17)

private theorem prio3SumPts17_injective : Function.Injective prio3SumPts17 := by
  decide

private def prio3SumFLP17 : FLP (ZMod 17) 4 4 where
  circuit := prio3SumCircuit (ZMod 17) 3
  pts := prio3SumPts17
  pts_injective := prio3SumPts17_injective

private example :
    let flp := prio3SumFLP17
    let xValid : Fin 4 → ZMod 17 := ![5, 1, 0, 1]
    let xInvalid : Fin 4 → ZMod 17 := ![5, 1, 1, 1]
    flp.circuit.Valid xValid ∧
    ¬ flp.circuit.Valid xInvalid ∧
    (flp.soundnessError : ℝ) < 1 := by
  have hxV : prio3SumFLP17.circuit.Valid (![5, 1, 0, 1] : Fin 4 → ZMod 17) := by
    dsimp only [prio3SumFLP17]
    rw [prio3SumCircuit_valid_iff]
    refine ⟨by decide, fun i => ?_⟩
    fin_cases i <;> simp
  have hxI : ¬ prio3SumFLP17.circuit.Valid (![5, 1, 1, 1] : Fin 4 → ZMod 17) := by
    dsimp only [prio3SumFLP17]
    rw [prio3SumCircuit_valid_iff]
    rintro ⟨hsum, _⟩
    revert hsum
    decide
  have hlt : (prio3SumFLP17.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]
    norm_num
  exact ⟨hxV, hxI, hlt⟩

private noncomputable def pubNonceMismatchVDAF :
    VDAF 2 (Fin 1 → ZMod 17) Unit prio3CountFLP17.Challenge Bool Bool
      (Prio3InputShare (ZMod 17) 1 1) (Prio3PrepState (ZMod 17) (ZMod 17))
      (FLPVerifierMsg (ZMod 17)) (FLPVerifierMsg (ZMod 17)) (ZMod 17) (ZMod 17) (ZMod 17) where
  prepRounds := 1
  sampleVerifyKey := $ᵗ prio3CountFLP17.Challenge
  shard := fun x n => do
    let π ← prio3CountFLP17.prove x
    let shares ← ProbComp.sampleAdditiveShares 2 ⟨x, π⟩
    pure ⟨n, shares⟩
  prepInit := fun r _ _ nonce pub sh =>
    some ⟨⟨r.val, if pub != nonce then (5 : ZMod 17) else sh.measurementShare 0⟩,
      prio3CountFLP17.query r.val sh.measurementShare sh.proofShare⟩
  prepSharesToPrep := fun _ prepShares => some (∑ j : Fin 2, prepShares j)
  prepNext := fun st msg =>
    if prio3CountFLP17.decide st.verifyKey msg then .finish st.outShare else .reject
  aggregate := fun _ outs => outs.sum
  unshard := fun _ aggShares _ => some (∑ j : Fin 2, aggShares j)

private theorem pubNonceMismatchVDAF_outShares (r : prio3CountFLP17.Challenge) (n pub : Bool)
    (sh : Fin 2 → Prio3InputShare (ZMod 17) 1 1) :
    (pubNonceMismatchVDAF.runPrep r () n pub sh).outShares = fun j =>
      if prio3CountFLP17.decide r.val (prio3CountFLP17.query r.val
          (∑ i : Fin 2, (sh i).measurementShare) (∑ i : Fin 2, (sh i).proofShare)) then
        some (if pub != n then (5 : ZMod 17) else (sh j).measurementShare 0)
      else none := by
  have hsum := prio3CountFLP17.query_sum r.val Finset.univ (fun i => (sh i).measurementShare)
    (fun i => (sh i).proofShare)
  simp only [VDAF.runPrep, VDAF.runPrepSteps, pubNonceMismatchVDAF, VDAF.sequenceFin_some, hsum]
  funext j
  split_ifs <;> rfl

/-- Boundary witness showing that preparation-only robustness (`IsSingleReportPrepRobust`) accepts
the `pub`/`nonce`-mismatch output-corrupting VDAF `pubNonceMismatchVDAF` at `2 / 16 < 1`. -/
private example :
    pubNonceMismatchVDAF.IsSingleReportPrepRobust
      (fun _ _ _ sh => prio3CountFLP17.circuit.Valid (∑ j : Fin 2, (sh j).measurementShare))
      prio3CountFLP17.soundnessError := by
  have hBase :=
    (prio3SingleChallengeCore_singleReport_robustness_le prio3CountFLP17 evalZeroHom 2).prepRobust
  refine ⟨fun _ n pub sh => ?_, fun _ n pub sh hinv => ?_⟩
  · have hEq : pubNonceMismatchVDAF.disagreementGame () n pub sh =
        (prio3SingleChallengeCore prio3CountFLP17 evalZeroHom 2).disagreementGame () () () sh := by
      refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
      simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted,
        VDAF.PrepTranscript.anyAccepted, pubNonceMismatchVDAF_outShares, prio3_runPrep_eq]
      split_ifs <;> rfl
    rw [hEq]
    exact hBase.disagreement_le () () () sh
  · have hEq : pubNonceMismatchVDAF.invalidAcceptGame () n pub sh =
        (prio3SingleChallengeCore prio3CountFLP17 evalZeroHom 2).invalidAcceptGame () () () sh := by
      refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
      simp only [VDAF.PrepTranscript.anyAccepted, pubNonceMismatchVDAF_outShares, prio3_runPrep_eq]
      split_ifs <;> rfl
    rw [hEq]
    exact hBase.invalidAccept_le () () () sh hinv

/-- Negative witness showing that `IsSingleReportRobust` rejects `pubNonceMismatchVDAF` for every
choice of `validReport`, `refine`, and `ε < 1`: submitting `(nonce = true, pub = false)` with valid
shares of `![0]` is accepted w.p. `1` and unshards to `some 10 ∉ {some 0, some 1}`. -/
private example :
    ∀ validReport refine (ε : ℝ≥0), (ε : ℝ) < 1 →
      ¬ pubNonceMismatchVDAF.IsSingleReportRobust (fun _ x => prio3CountFLP17.circuit.Valid x)
          (fun _ ms => (ms.map (evalZeroHom (F := ZMod 17) (n := 1))).sum)
          validReport refine ε := by
  intro validReport refine ε hε hRob
  have hx0 : prio3CountFLP17.circuit.Valid (fun _ : Fin 1 => (0 : ZMod 17)) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inl rfl)
  obtain ⟨π, hπ⟩ := PMF.support_nonempty (ProbComp.eval (prio3CountFLP17.prove (fun _ => 0)))
  let sh : Fin 2 → Prio3InputShare (ZMod 17) 1 1 := fun j => if j = 0 then ⟨fun _ => 0, π⟩ else 0
  have hsumX : ∑ i : Fin 2, (sh i).measurementShare = fun _ => 0 := by
    simp only [sh, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Prio3InputShare.zero_measurementShare, add_zero]
  have hsumP : ∑ i : Fin 2, (sh i).proofShare = π := by
    simp only [sh, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Prio3InputShare.zero_proofShare, add_zero]
  have hAcc (r : prio3CountFLP17.Challenge) :
      (pubNonceMismatchVDAF.runPrep r () true false sh).outShares = fun _ => some 5 := by
    rw [pubNonceMismatchVDAF_outShares, hsumX, hsumP,
      prio3CountFLP17.decide_query_of_mem_support_prove hx0 hπ r.val]
    rfl
  have hValid : validReport () true false sh := by
    by_contra hNot
    have hOne :
        Game.succProbability (pubNonceMismatchVDAF.invalidAcceptGame () true false sh) = 1 := by
      have hpt : ∀ r : prio3CountFLP17.Challenge,
          (pubNonceMismatchVDAF.runPrep r () true false sh).anyAccepted = true := by
        intro r
        simp only [VDAF.PrepTranscript.anyAccepted, hAcc, Option.isSome_some, decide_eq_true_eq]
        exact ⟨0, trivial⟩
      simp only [VDAF.invalidAcceptGame, pmf_norm, hpt, PMF.bind_const,
        Game.succProbability_pure_true]
    have hle : (1 : ℝ) ≤ (ε : ℝ) := by
      exact_mod_cast hOne ▸ hRob.prepRobust.invalidAccept_le () true false sh hNot
    linarith
  let r₀ : prio3CountFLP17.Challenge := Classical.arbitrary _
  have hr₀ : r₀ ∈ (ProbComp.eval pubNonceMismatchVDAF.sampleVerifyKey).support := by
    simp only [pubNonceMismatchVDAF, ProbComp.eval_uniform, PMF.mem_support_iff,
      PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top,
      not_false_eq_true]
  have hRun : pubNonceMismatchVDAF.runSubmissionsOutShares r₀ () [⟨true, false, sh⟩] =
      some (fun _ => [5]) := by
    simp only [VDAF.runSubmissionsOutShares, hAcc, VDAF.sequenceFin_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  have hUn := hRob.refinement.unshard_eq r₀ hr₀ () [⟨true, false, sh⟩] (fun _ => [5])
    (fun sub hsub => (List.mem_singleton.mp hsub) ▸ hValid) hRun
  simp only [pubNonceMismatchVDAF, List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_two,
    List.map_cons, List.map_nil, evalZeroHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Option.some.injEq] at hUn
  have hRef :=
    (prio3CountCircuit_valid_iff _).mp (hRob.refinement.refine_valid () true false sh hValid)
  rw [← hUn] at hRef
  revert hRef
  decide

/-- Negative witness for single-challenge reuse in `prio3SingleChallengeCore` (`#18077`): under a
shared challenge `r : prio3CountFLP17.Challenge`, observing the round-`1` `PrepMessage` of a single
valid report (`x = 0`, proof in `support (prio3CountFLP17.prove 0)`) uniquely recovers `r.val`,
enabling a probability-`1` adaptive forgery of an invalid report (`x* = ![2]`). -/
private example :
    let flp := prio3CountFLP17
    let v := prio3SingleChallengeCore flp (evalZeroHom (F := ZMod 17) (n := 1)) 2
    ∃ (inShares₁ : Fin 2 → Prio3InputShare (ZMod 17) 1 1)
      (forge : FLPVerifierMsg (ZMod 17) → Fin 2 → Prio3InputShare (ZMod 17) 1 1),
      prio3ValidReport flp () () () inShares₁ ∧
      (∀ msg, ¬ prio3ValidReport flp () () () (forge msg)) ∧
      ∀ r : flp.Challenge,
        let tr₁ := v.runPrep r () () () inShares₁
        tr₁.allAccepted = true ∧
        ∃ msg₁, (tr₁.rounds.head?.bind VDAF.PrepRound.message) = some msg₁ ∧
          1 - msg₁.leftEval = r.val ∧
          (v.runPrep r () () () (forge msg₁)).allAccepted = true := by
  intro flp v
  obtain ⟨π₁, hπ₁, hrec⟩ := flp.exists_mem_support_prove_zero_recover_challenge
  let inShares₁ : Fin 2 → Prio3InputShare (ZMod 17) 1 1 := fun j => if j = 0 then ⟨0, π₁⟩ else 0
  let xBad : Fin 1 → ZMod 17 := fun _ => 2
  let forge : FLPVerifierMsg (ZMod 17) → Fin 2 → Prio3InputShare (ZMod 17) 1 1 :=
    fun msg j => if j = 0 then ⟨xBad, flp.forgeProof xBad (1 - msg.leftEval)⟩ else 0
  have hx0 : flp.circuit.Valid (0 : Fin 1 → ZMod 17) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inl rfl)
  have hxBad : ¬ flp.circuit.Valid xBad := by
    dsimp only [flp, prio3CountFLP17, xBad]
    rw [prio3CountCircuit_valid_iff]
    decide
  have hsum1X : ∑ j : Fin 2, (inShares₁ j).measurementShare = 0 := by
    simp only [inShares₁, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Prio3InputShare.zero_measurementShare, add_zero]
  have hsum1P : ∑ j : Fin 2, (inShares₁ j).proofShare = π₁ := by
    simp only [inShares₁, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Prio3InputShare.zero_proofShare, add_zero]
  refine ⟨inShares₁, forge, by simp only [prio3ValidReport, hsum1X, hx0],
    fun msg => ?_, fun r => ?_⟩
  · have hsumFX : ∑ j : Fin 2, (forge msg j).measurementShare = xBad := by
      simp only [forge, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Prio3InputShare.zero_measurementShare, add_zero]
    simp only [prio3ValidReport, hsumFX]
    exact hxBad
  · have hdec1 : flp.decide r.val (flp.query r.val 0 π₁) = true :=
      flp.decide_query_of_mem_support_prove hx0 hπ₁ r.val
    have hrVal : 1 - (flp.query r.val 0 π₁).leftEval = r.val := by
      have h := hrec r.val
      have h0 : flp.pts 0 = 0 := rfl
      have h1 : flp.pts 1 = 1 := rfl
      rw [h0, h1] at h
      simpa only [zero_sub, neg_one_mul, ← sub_eq_add_neg] using h
    have hsumFX : ∑ j : Fin 2, (forge (flp.query r.val 0 π₁) j).measurementShare = xBad := by
      simp only [forge, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Prio3InputShare.zero_measurementShare, add_zero]
    have hsumFP : ∑ j : Fin 2, (forge (flp.query r.val 0 π₁) j).proofShare =
        flp.forgeProof xBad r.val := by
      simp only [forge, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Prio3InputShare.zero_proofShare, add_zero, hrVal]
    refine ⟨by simp only [v, prio3_runPrep_eq, hsum1X, hsum1P, hdec1, ↓reduceIte,
        VDAF.PrepTranscript.allAccepted, Option.isSome_some, implies_true, decide_true],
      flp.query r.val 0 π₁,
      by simp only [v, prio3_runPrep_eq, hsum1X, hsum1P, List.head?_cons, Option.bind_some],
      hrVal, ?_⟩
    simp only [v, prio3_runPrep_eq, hsumFX, hsumFP, flp.decide_query_forgeProof xBad r, ↓reduceIte,
      VDAF.PrepTranscript.allAccepted, Option.isSome_some, implies_true, decide_true]

end ConcreteWitnesses

end Cslib.Crypto.Protocols.VDAF
