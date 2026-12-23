/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# PoMFRIT Tight `1×` ROM One-More Unforgeability Reduction

Formalizes the tight (`1×`, no `qH` loss, no forking lemma) Random Oracle Model One-More
Unforgeability (OMUF) reduction for PoMFRIT ([PoMFRIT2026], Definition 3.1 / Algorithm 2 /
Theorem 4.2) directly to `Cslib.Crypto.Signature.oneMoreExperiment`, together with a necessity
ablation showing that dropping prefix binding of `r` in `vole_gen_digest` breaks `2`-for-`1`
OMUF with probability `1` using a single blind-signing query.

## Online ROM extraction model

In [PoMFRIT2026] Theorem 4.2 and `vole-mole-rs/src/blind_sign`, straight-line extraction of both
the Phase-1 mask `r` (at `H(vk, d, m)` query time) and the full witness `(r, s)` (at verification
time) is an **online ROM extraction** that inspects the adversary's query transcript to the
internal VOLEitH random oracle `H_vole` (BAVC leaf commitments, `hash_chal1`, `hash_vole_gen`).
A stateless extractor taking only the `32`-byte `vole_gen_digest` or `(proof, refresher)` cannot
exist (by pigeonhole against a `45`-byte `r`, and because public witness recovery from
`(proof, refresher)` would break blindness and ZK). Accordingly, `PomfritOmufQuery` exposes three
oracles:

1. `.inl qv`: internal VOLEitH random oracle `H_vole : VoleQ → VoleR` (lazily sampled uniformly,
   logged as `voleTbl : List (VoleQ × VoleR)`),
2. `.inr (.inl (d, msg))`: blind-signature message-hash random oracle `H(vk, d, msg) : Target`,
3. `.inr (.inr target)`: blind-signing oracle `sig.sign sk target : Sig`.

The online prefix extractor `prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target` sees
the adversary's `H_vole` query transcript `voleSnap` recorded **at the moment `(d, msg)` is first
queried to `H`**, while `proofExtract : List (VoleQ × VoleR) → ... → Option (Target × Sig)` sees
the final `H_vole` query transcript `voleTbl`. The real OMUF game `pomfritOmufExperiment` does not
depend on either extractor.

## Scope

* **Tight `1×` ROM OMUF reduction:** `pomfrit_omuf_succProbability_le` reduces
  `pomfritOmufExperiment` (`qH` message-hash `H` queries on supported keys, unbounded `H_vole`
  queries, at most `budget` blind-signing queries) to
  `Signature.oneMoreExperiment sig (fun _ => ProbComp.uniform _) budget` via `pomfritToOneMore`
  (preserving exact signing-query count by `pomfritToOneMore_queryBounded`), plus explicit online
  ROM extraction-failure and prefix-binding-failure terms. Asymptotic strict oracle-PPT
  certification lives in
  `CslibFrontier/Crypto/Protocols/AnonymousToken/PoMFRIT/OMUFPolyTime.lean`.
* **Necessity ablation:** `pomfrit_ablation_unboundR_omuf_eq_one` proves that without binding `r`
  into `vole_gen_digest` before `h = H(vk, d, msg)` is derived, `pomfritUnboundRAblationAdv`
  wins `2`-for-`1` OMUF (`budget = 1`) with probability `1` on any two distinct messages.

## Main definitions

* `PomfritOmufQuery`, `pomfritOmufReply`, `PomfritOmufAdversary`, `roLookupInsert`,
  `roLookupInsertSnap`, `pomfritOmufOracle`, `verifyClaimsWithRO`, `pomfritOmufExperiment`:
  adaptive three-oracle ROM OMUF game.
* `ProgROState`, `progLookup`, `progROStep`, `verifyClaimsProg`, `pomfritProgHandler`,
  `extractPomfritClaims`, `pomfritToOneMore`, `pomfritExtractFailExperiment`,
  `pomfritPrefixBindFailExperiment`: explicit `1×` reduction and online-RO bad-event games.
* `pomfritUnboundRAblationAdv`: `1`-signing-query adversary exploiting unbound `r`.

## Main results

* `pomfritToOneMore_queryBounded`: exact signing-query preservation (`0` extra signing queries).
* `pomfrit_omuf_succProbability_le`: tight `1×` ROM OMUF reduction.
* `pomfrit_ablation_unboundR_omuf_eq_one`: probability-`1` unbound-`r` ablation.

## References

* [C. Baum et al., *PoMFRIT: Post-Quantum Blind Signatures from VOLEitH*][PoMFRIT2026],
  Definition 3.1, Algorithm 2, and Theorem 4.2.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/blind_sign/{mod,issue,verify}.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.PoMFRIT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleMole
open scoped ENNReal NNReal

section OMUF

variable {PK SK VoleQ VoleR Target Sig Digest Binder Refresher Proof Msg : Type}
variable [AddCommGroup Target]

/-! ### Tight `1×` ROM One-More Unforgeability (OMUF) reduction to `Signature.oneMoreExperiment` -/

/-- Query type for the PoMFRIT ROM OMUF adversary:
* `.inl qv`: internal VOLEitH random-oracle query `H_vole(qv)` (whose query log feeds online
  straight-line extraction),
* `.inr (.inl (d, msg))`: message-hash random-oracle query `H(vk, d, msg)`,
* `.inr (.inr target)`: blind-signing query `sig.sign sk target`. -/
abbrev PomfritOmufQuery (VoleQ Digest Msg Target : Type) : Type :=
  VoleQ ⊕ ((Digest × Msg) ⊕ Target)

/-- Reply specification for `PomfritOmufQuery`. -/
abbrev pomfritOmufReply (VoleR Target Sig : Type)
    (q : PomfritOmufQuery VoleQ Digest Msg Target) : Type :=
  q.casesOn (fun _ => VoleR) (fun q' => q'.casesOn (fun _ => Target) (fun _ => Sig))

/-- Adaptive PoMFRIT ROM OMUF adversary outputting candidate `(msg, σ)` claims. -/
abbrev PomfritOmufAdversary (PK VoleQ VoleR Digest Msg Target Sig Proof Refresher : Type) : Type :=
  PK → ProbOracleComp
    (pomfritOmufReply (VoleQ := VoleQ) (Digest := Digest) (Msg := Msg) VoleR Target Sig)
    (List (Msg × PomfritSig Proof Refresher))

/-- Lazy-table random oracle lookup/insertion: returns `(v, tbl')` where `tbl'` records `(k, v)`.
-/
@[expose] noncomputable def roLookupInsert {K V : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (k : K) (tbl : List (K × V)) : ProbComp (V × List (K × V)) :=
  match tbl.lookup k with
  | some v => pure (v, tbl)
  | none => do
    let v ← ProbComp.uniform V
    return (v, (k, v) :: tbl)

/-- Lazy-table random oracle lookup/insertion recording an auxiliary snapshot `snap` (specifically
the internal `H_vole` transcript `voleTbl`) at the moment `k` is first queried. -/
@[expose] noncomputable def roLookupInsertSnap {K V S : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (k : K) (snap : S) (tbl : List (K × V × S)) :
    ProbComp (V × List (K × V × S)) :=
  match tbl.lookup k with
  | some (v, _) => pure (v, tbl)
  | none => do
    let v ← ProbComp.uniform V
    return (v, (k, v, snap) :: tbl)

/-- Stateful ROM OMUF oracle answering `H_vole` and `H` lazily (recording `voleTbl` snapshots on
first `H` queries) and logging blind-signing queries. -/
@[expose] noncomputable def pomfritOmufOracle
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [Fintype Target] [Nonempty Target]
    (sig : Signature.Scheme PK SK Target Sig) (sk : SK)
    (q : PomfritOmufQuery VoleQ Digest Msg Target) :
    StateT (List (VoleQ × VoleR) ×
      List ((Digest × Msg) × Target × List (VoleQ × VoleR)) ×
      List (Target × Sig)) ProbComp
      (pomfritOmufReply VoleR Target Sig q) := fun ⟨voleTbl, roTbl, signLog⟩ =>
  match q with
  | .inl qv => do
    let (rv, voleTbl') ← roLookupInsert qv voleTbl
    return (rv, (voleTbl', roTbl, signLog))
  | .inr (.inl k) => do
    let (h, roTbl') ← roLookupInsertSnap k voleTbl roTbl
    return (h, (voleTbl, roTbl', signLog))
  | .inr (.inr target) => do
    let s ← sig.sign sk target
    return (s, (voleTbl, roTbl, (target, s) :: signLog))

/-- Run the verifier's `proofDigest` + `H` queries on a list of `(msg, σ)` claims using the same
lazy `H` table (with final `voleTbl` as snapshot for any previously unqueried `(d, msg)`),
returning `(verifiedAll, finalRoTbl)`. Claims whose `proofDigest` returns `none` fail verification
immediately without querying `H`. -/
@[expose] noncomputable def verifyClaimsWithRO [DecidableEq Digest] [DecidableEq Msg]
    [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder) (pk : PK) (voleTbl : List (VoleQ × VoleR)) :
    List (Msg × PomfritSig Proof Refresher) →
      List ((Digest × Msg) × Target × List (VoleQ × VoleR)) →
      ProbComp (Bool × List ((Digest × Msg) × Target × List (VoleQ × VoleR)))
  | [], tbl => pure (true, tbl)
  | (msg, σ) :: rest, tbl =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none => do
      let (_, tbl'') ← verifyClaimsWithRO cp hRef pk voleTbl rest tbl
      return (false, tbl'')
    | some d => do
      let (h, tbl') ← roLookupInsertSnap (d, msg) voleTbl tbl
      let ok := cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof
      let (restOk, tbl'') ← verifyClaimsWithRO cp hRef pk voleTbl rest tbl'
      return (ok && restOk, tbl'')

/-- PoMFRIT ROM One-More Unforgeability experiment (`PoMFRIT2026`, Definition 3.1 / Algorithm 2):
`A` has oracle access to the internal VOLEitH RO `H_vole`, the message-hash RO `H`, and blind
signing `sig.sign sk`, and wins by outputting `budget + 1` pairwise-distinct messages with valid
PoMFRIT signatures after at most `budget` signing queries. Independent of any extractor. -/
@[expose] noncomputable def pomfritOmufExperiment
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hRef : Refresher → Binder)
    (budget : ℕ)
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher) :
    Experiment := do
  let (pk, sk) ← sig.keyGen
  let (claims, (voleTbl, roTbl, signLog)) ←
    ((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])
  let (allVer, _) ← verifyClaimsWithRO cp hRef pk voleTbl claims roTbl
  return decide (signLog.length ≤ budget ∧ claims.length = budget + 1 ∧
      (claims.map Prod.fst).Nodup) && allVer

/-- Programmed RO state storing the lazy `H_vole` transcript `voleTbl`, the programmed `H`
association list `(key, slot, programmedValue)`, and the next free slot index. -/
structure ProgROState (VoleQ VoleR K Target : Type) (N : ℕ) where
  /-- Lazy internal VOLEitH RO query transcript `(qv, rv)` observed so far. -/
  voleTbl : List (VoleQ × VoleR)
  /-- Association list of `(key, (slot, programmedValue))` entries recorded so far. -/
  entries : List (K × Fin N × Target)
  /-- Next free slot index in `[0, N]`. -/
  nextSlot : ℕ

/-- Association-list lookup in `ProgROState.entries`. -/
@[expose] def progLookup {K Target : Type} [DecidableEq K] {N : ℕ}
    (k : K) (entries : List (K × Fin N × Target)) : Option (Fin N × Target) :=
  entries.lookup k

/-- Deterministic programmed `H` step using fresh slots from `ys : Fin N → Target` and the online
prefix extractor `prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target`: on fresh
`(d, msg)` at slot `k < N`, programs `H(d, msg) := ys k - (prefixOfDigest st.voleTbl d).getD 0`. -/
@[expose] def progROStep [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (k : Digest × Msg) (st : ProgROState VoleQ VoleR (Digest × Msg) Target N) :
    Target × ProgROState VoleQ VoleR (Digest × Msg) Target N :=
  match progLookup k st.entries with
  | some (_, h) => (h, st)
  | none =>
    if hlt : st.nextSlot < N then
      let slot : Fin N := ⟨st.nextSlot, hlt⟩
      let r : Target := (prefixOfDigest st.voleTbl k.1).getD 0
      let h : Target := ys slot - r
      (h, ⟨st.voleTbl, (k, slot, h) :: st.entries, st.nextSlot + 1⟩)
    else
      (0, st)

/-- Programmed verification loop mirroring `verifyClaimsWithRO` deterministically on `ProgROState`.
-/
@[expose] def verifyClaimsProg [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder) (pk : PK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    List (Msg × PomfritSig Proof Refresher) →
      ProgROState VoleQ VoleR (Digest × Msg) Target N →
      Bool × ProgROState VoleQ VoleR (Digest × Msg) Target N
  | [], st => (true, st)
  | (msg, σ) :: rest, st =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none =>
      let (_, st'') := verifyClaimsProg cp hRef pk ys prefixOfDigest rest st
      (false, st'')
    | some d =>
      let (h, st') := progROStep ys prefixOfDigest (d, msg) st
      let ok := cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof
      let (restOk, st'') := verifyClaimsProg cp hRef pk ys prefixOfDigest rest st'
      (ok && restOk, st'')

/-- Stateful handler forwarding blind-signing queries directly to `Signature.oneMoreExperiment`'s
signing oracle, lazily simulating `H_vole` via uniform samples, and answering `H` queries via
`progROStep`. -/
@[expose] noncomputable def pomfritProgHandler
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    (q : PomfritOmufQuery VoleQ Digest Msg Target) →
    StateT (ProgROState VoleQ VoleR (Digest × Msg) Target N)
      (ProbOracleComp (fun _ : Target => Sig))
      (pomfritOmufReply VoleR Target Sig q)
  | .inl qv, st =>
    match st.voleTbl.lookup qv with
    | some rv => pure (rv, st)
    | none => do
      let rv ← ProbOracleComp.sample (ProbComp.uniform VoleR)
      return (rv, ⟨(qv, rv) :: st.voleTbl, st.entries, st.nextSlot⟩)
  | .inr (.inl k), st =>
    let res : Target × ProgROState VoleQ VoleR (Digest × Msg) Target N :=
      progROStep ys prefixOfDigest k st
    pure res
  | .inr (.inr target), st => do
    let s ← ProbOracleComp.query target
    return (s, st)

/-- Extract `Signature.PreimageClaim` entries from a list of `(msg, σ)` claims using the final
programmed RO state `st'` (passing the observed `H_vole` transcript `st'.voleTbl` to
`proofExtract`). -/
@[expose] def extractPomfritClaims [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (pk : PK) (st' : ProgROState VoleQ VoleR (Digest × Msg) Target N)
    (claims : List (Msg × PomfritSig Proof Refresher)) :
    List (Signature.PreimageClaim N Sig) :=
  claims.filterMap fun ⟨msg, σ⟩ =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none => none
    | some d =>
      match progLookup (d, msg) st'.entries with
      | none => none
      | some (slot, h) =>
        match proofExtract st'.voleTbl (pk, h) (hRef σ.refresher) σ.refresher σ.proof with
        | none => none
        | some (_, s) => some ⟨slot, s⟩

/-- **Explicit tight `1×` reduction from PoMFRIT OMUF to `Signature.oneMoreExperiment`:**
given `N = qH + budget + 1` uniform targets `ys : Fin N → Target` and a signing oracle, lazily
simulates `H_vole` (logging `voleTbl`), programs `H(d, msg) := ys k - prefixOfDigest(voleTbl, d)`
at consecutive slots `k < N`, runs `A`, extracts `(r_j, s_j)` from each output proof using the
final `voleTbl`, and outputs `PreimageClaim N Sig` pairs `(slot_j, s_j)`. Makes the exact same
number of signing queries as `A`. -/
@[expose] noncomputable def pomfritToOneMore
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder)
    (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (qH budget : ℕ)
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher) :
    PK → (Fin (qH + budget + 1) → Target) →
      ProbOracleComp (fun _ : Target => Sig)
        (List (Signature.PreimageClaim (qH + budget + 1) Sig)) := fun pk ys => do
  let (claims, st) ←
    (ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) (A pk)).run ⟨[], [], 0⟩
  let (_, st') := verifyClaimsProg cp hRef pk ys prefixOfDigest claims st
  return extractPomfritClaims cp hRef proofExtract pk st' claims

/-- `pomfritToOneMore` makes at most `qSign` signing queries whenever `A` makes at most `qSign`
signing queries (both `H_vole` and `H` queries cost `0` signing queries). -/
theorem pomfritToOneMore_queryBounded
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder)
    (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (qH budget qSign : ℕ)
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher)
    (hSign : ∀ pk, IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery VoleQ Digest Msg Target =>
        match q with | .inl _ => 0 | .inr (.inl _) => 0 | .inr (.inr _) => 1)) (A pk) qSign)
    (pk : PK) (ys : Fin (qH + budget + 1) → Target) :
    (pomfritToOneMore cp hRef prefixOfDigest proofExtract qH budget A pk ys).IsQueryBounded
      qSign := by
  dsimp only [pomfritToOneMore]
  let costA : (ℕ ⊕ PomfritOmufQuery VoleQ Digest Msg Target) → ℕ :=
    Sum.elim (fun _ => 0) (fun q =>
      match q with | .inl _ => 0 | .inr (.inl _) => 0 | .inr (.inr _) => 1)
  have hsim : ∀ (comp : ProbOracleComp
      (pomfritOmufReply (VoleQ := VoleQ) (Digest := Digest) (Msg := Msg) VoleR Target Sig)
      (List (Msg × PomfritSig Proof Refresher))) (q : ℕ)
      (_ : IsCostBounded costA comp q)
      (st0 : ProgROState VoleQ VoleR (Digest × Msg) Target (qH + budget + 1)),
      IsCostBounded (Sum.elim (fun _ => 0) (fun _ : Target => 1))
        ((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) comp).run st0)
        q := by
    intro comp q hB
    induction hB with
    | pure a m =>
      intro st0
      simp only [ProbOracleComp.simulateState_pure, StateT.run_pure]
      exact .pure _ m
    | liftBind q' cont m _ ih =>
      intro st0
      cases q' with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin k]
        simp only [costA, Sum.elim_inl, add_zero, ProbOracleComp.simulateState_bind,
          ProbOracleComp.simulateState_sample, StateT.run_bind, StateT.run_lift, bind_assoc,
          pure_bind]
        exact ProbOracleComp.isCostBounded_sample_bind fun r => ih r st0
      | inr oq =>
        change IsCostBounded (Sum.elim (fun _ => 0) (fun _ : Target => 1))
          ((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest)
            (ProbOracleComp.query oq >>= cont)).run st0) (m + costA (Sum.inr oq))
        cases oq with
        | inl qv =>
          simp only [costA, Sum.elim_inr, add_zero, ProbOracleComp.simulateState_bind,
            ProbOracleComp.simulateState_query, StateT.run_bind]
          dsimp only [StateT.run, pomfritProgHandler]
          cases st0.voleTbl.lookup qv with
          | some rv =>
            simp only [pure_bind]
            exact ih rv st0
          | none =>
            simp only [bind_assoc, pure_bind]
            exact ProbOracleComp.isCostBounded_sample_bind fun rv =>
              ih rv ⟨(qv, rv) :: st0.voleTbl, st0.entries, st0.nextSlot⟩
        | inr oq' =>
          cases oq' with
          | inl roq =>
            simp only [costA, Sum.elim_inr, add_zero, ProbOracleComp.simulateState_bind,
              ProbOracleComp.simulateState_query, StateT.run_bind]
            exact ih _ _
          | inr target =>
            simp only [costA, Sum.elim_inr, ProbOracleComp.simulateState_bind,
              ProbOracleComp.simulateState_query, StateT.run_bind]
            exact ProbOracleComp.isCostBounded_query_bind fun s => ih s st0
  exact (hsim (A pk) qSign (hSign pk) ⟨[], [], 0⟩).bind fun _ => .pure _ 0

/-- Online ROM extraction-failure event in a PoMFRIT OMUF execution: some output claim reconstructs
`some d` and verifies under `cp.verify`, yet `proofExtract voleTbl` fails to extract a valid
`(r, s)` satisfying `sig.verify pk (h + r) s = true`. -/
@[expose] noncomputable def pomfritExtractFailExperiment
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hRef : Refresher → Binder)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher) :
    Experiment := do
  let (pk, sk) ← sig.keyGen
  let (claims, (voleTbl, roTbl, _)) ←
    ((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])
  let (_, roTbl') ← verifyClaimsWithRO cp hRef pk voleTbl claims roTbl
  return claims.any fun ⟨msg, σ⟩ =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none => false
    | some d =>
      match roTbl'.lookup (d, msg) with
      | none => false
      | some (h, _) =>
        cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof &&
          match proofExtract voleTbl (pk, h) (hRef σ.refresher) σ.refresher σ.proof with
          | none => true
          | some (r, s) => !sig.verify pk (h + r) s

/-- Online ROM prefix-binding failure event in a PoMFRIT OMUF execution: some verifying output
claim extracts `(r, s)` from the final `H_vole` transcript `voleTbl`, yet `prefixOfDigest voleSnap
d ≠ some r` where `voleSnap` is the `H_vole` query transcript at the moment `(d, msg)` was first
queried to `H`. -/
@[expose] noncomputable def pomfritPrefixBindFailExperiment
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hRef : Refresher → Binder)
    (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher) :
    Experiment := do
  let (pk, sk) ← sig.keyGen
  let (claims, (voleTbl, roTbl, _)) ←
    ((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])
  let (_, roTbl') ← verifyClaimsWithRO cp hRef pk voleTbl claims roTbl
  return claims.any fun ⟨msg, σ⟩ =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none => false
    | some d =>
      match roTbl'.lookup (d, msg) with
      | none => false
      | some (h, voleSnap) =>
        cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof &&
          match proofExtract voleTbl (pk, h) (hRef σ.refresher) σ.refresher σ.proof with
          | none => false
          | some (r, _) => decide (prefixOfDigest voleSnap d ≠ some r)

/-! ### Private shadow-snapshot coupling and invariant machinery -/

/-- Strip slot indices from `ProgROState.entries` to obtain the plain `(key, h)` table. -/
private def stripSlots {K Target : Type} {N : ℕ}
    (entries : List (K × Fin N × Target)) : List (K × Target) :=
  entries.map fun e => (e.1, e.2.2)

/-- Strip snapshots from the real `roTbl` to obtain the plain `(key, h)` table. -/
private def stripSnaps {K Target S : Type} (roTbl : List (K × Target × S)) : List (K × Target) :=
  roTbl.map fun e => (e.1, e.2.1)

private lemma lookup_stripSlots {K Target : Type} [DecidableEq K] {N : ℕ}
    (k : K) (entries : List (K × Fin N × Target)) :
    (stripSlots entries).lookup k = (progLookup k entries).map Prod.snd := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k', s', v'⟩
    simp only [stripSlots, progLookup, List.map_cons, List.lookup_cons]
    cases h : (k == k')
    · simpa only [stripSlots, progLookup] using ih
    · rfl

private lemma lookup_stripSnaps {K Target S : Type} [DecidableEq K]
    (k : K) (roTbl : List (K × Target × S)) :
    (stripSnaps roTbl).lookup k = (roTbl.lookup k).map Prod.fst := by
  induction roTbl with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k', v', s'⟩
    simp only [stripSnaps, List.map_cons, List.lookup_cons]
    cases h : (k == k')
    · simpa only [stripSnaps] using ih
    · rfl

private lemma lookup_isNone_of_strip_eq {K Target S : Type} [DecidableEq K] {N : ℕ}
    {entries : List (K × Fin N × Target)} {snapTbl : List (K × Target × S)}
    (hstrip : stripSnaps snapTbl = stripSlots entries) (k : K) :
    (snapTbl.lookup k).map Prod.fst = (progLookup k entries).map Prod.snd := by
  rw [← lookup_stripSnaps, ← lookup_stripSlots, hstrip]

/-- Proof-only shadow step updating `ProgROState` together with the coupled `snapTbl` recording
`st.voleTbl` at first-insertion time (without altering runtime `ProgROState`). -/
private def progSnapStep [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (k : Digest × Msg)
    (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
    (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))) :
    Target × ProgROState VoleQ VoleR (Digest × Msg) Target N ×
      List ((Digest × Msg) × Target × List (VoleQ × VoleR)) :=
  match progLookup k st.entries with
  | some (_, h) => (h, st, snapTbl)
  | none =>
    if hlt : st.nextSlot < N then
      let slot : Fin N := ⟨st.nextSlot, hlt⟩
      let r : Target := (prefixOfDigest st.voleTbl k.1).getD 0
      let h : Target := ys slot - r
      (h, ⟨st.voleTbl, (k, slot, h) :: st.entries, st.nextSlot + 1⟩,
        (k, h, st.voleTbl) :: snapTbl)
    else
      (0, st, snapTbl)

private lemma progSnapStep_fst_snd [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (k : Digest × Msg) (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
    (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))) :
    ((progSnapStep ys prefixOfDigest k st snapTbl).1,
      (progSnapStep ys prefixOfDigest k st snapTbl).2.1) =
      progROStep ys prefixOfDigest k st := by
  dsimp only [progSnapStep, progROStep]
  cases progLookup k st.entries with
  | some p => rfl
  | none => by_cases hlt : st.nextSlot < N <;> simp only [hlt, ↓reduceDIte]

/-- Shadow verification loop tracking both `ProgROState` and `snapTbl`. -/
private def verifyClaimsSnap [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder) (pk : PK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    List (Msg × PomfritSig Proof Refresher) →
      ProgROState VoleQ VoleR (Digest × Msg) Target N →
      List ((Digest × Msg) × Target × List (VoleQ × VoleR)) →
      Bool × ProgROState VoleQ VoleR (Digest × Msg) Target N ×
        List ((Digest × Msg) × Target × List (VoleQ × VoleR))
  | [], st, snapTbl => (true, st, snapTbl)
  | (msg, σ) :: rest, st, snapTbl =>
    match cp.proofDigest (hRef σ.refresher) σ.proof with
    | none =>
      let (_, st'', snap'') := verifyClaimsSnap cp hRef pk ys prefixOfDigest rest st snapTbl
      (false, st'', snap'')
    | some d =>
      let (h, st', snap') := progSnapStep ys prefixOfDigest (d, msg) st snapTbl
      let ok := cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof
      let (restOk, st'', snap'') :=
        verifyClaimsSnap cp hRef pk ys prefixOfDigest rest st' snap'
      (ok && restOk, st'', snap'')

private lemma verifyClaimsSnap_fst_snd [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder) (pk : PK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    ∀ (claims : List (Msg × PomfritSig Proof Refresher))
      (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
      (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))),
      ((verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl).1,
        (verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl).2.1) =
        verifyClaimsProg cp hRef pk ys prefixOfDigest claims st
  | [], _, _ => rfl
  | (msg, σ) :: rest, st, snapTbl => by
    cases hdig : cp.proofDigest (hRef σ.refresher) σ.proof with
    | none =>
      have ih2 : (verifyClaimsSnap cp hRef pk ys prefixOfDigest rest st snapTbl).2.1 =
          (verifyClaimsProg cp hRef pk ys prefixOfDigest rest st).2 :=
        congrArg Prod.snd (verifyClaimsSnap_fst_snd cp hRef pk ys prefixOfDigest rest st snapTbl)
      simp only [verifyClaimsSnap, verifyClaimsProg, hdig, ih2]
    | some d =>
      have hstep := progSnapStep_fst_snd ys prefixOfDigest (d, msg) st snapTbl
      have h1 : (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).1 =
          (progROStep ys prefixOfDigest (d, msg) st).1 := congrArg Prod.fst hstep
      have h2 : (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.1 =
          (progROStep ys prefixOfDigest (d, msg) st).2 := congrArg Prod.snd hstep
      have ih := verifyClaimsSnap_fst_snd cp hRef pk ys prefixOfDigest rest
        (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.1
        (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.2
      have ih1 : (verifyClaimsSnap cp hRef pk ys prefixOfDigest rest
          (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.1
          (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.2).1 =
          (verifyClaimsProg cp hRef pk ys prefixOfDigest rest
            (progROStep ys prefixOfDigest (d, msg) st).2).1 := by
        rw [← h2]; exact congrArg Prod.fst ih
      have ih2 : (verifyClaimsSnap cp hRef pk ys prefixOfDigest rest
          (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.1
          (progSnapStep ys prefixOfDigest (d, msg) st snapTbl).2.2).2.1 =
          (verifyClaimsProg cp hRef pk ys prefixOfDigest rest
            (progROStep ys prefixOfDigest (d, msg) st).2).2 := by
        rw [← h2]; exact congrArg Prod.snd ih
      simp only [verifyClaimsSnap, verifyClaimsProg, hdig, h1, ih1, ih2]

/-- Invariant relating `ProgROState` and the coupled snapshot table `snapTbl`. -/
private structure ProgROInv [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
    (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))) : Prop where
  next_le : st.nextSlot ≤ N
  len_eq : st.entries.length = st.nextSlot
  keys_nodup : (st.entries.map Prod.fst).Nodup
  slots_lt : ∀ e ∈ st.entries, e.2.1.val < st.nextSlot
  slots_nodup : (st.entries.map fun e => e.2.1).Nodup
  strip_eq : stripSnaps snapTbl = stripSlots st.entries
  val_eq : ∀ k slot h snap, (k, slot, h) ∈ st.entries → snapTbl.lookup k = some (h, snap) →
    h = ys slot - (prefixOfDigest snap k.1).getD 0

private lemma progROInv_empty [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    ProgROInv ys prefixOfDigest
      (⟨[], [], 0⟩ : ProgROState VoleQ VoleR (Digest × Msg) Target N) [] :=
  ⟨Nat.zero_le _, rfl, List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, rfl,
    (fun _ _ _ _ h => nomatch h)⟩

private lemma progSnapStep_preserves_inv [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    {k : Digest × Msg} {st : ProgROState VoleQ VoleR (Digest × Msg) Target N}
    {snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))}
    (hinv : ProgROInv ys prefixOfDigest st snapTbl) (hlt : st.nextSlot < N) :
    let (_, st', snap') := progSnapStep ys prefixOfDigest k st snapTbl
    ProgROInv ys prefixOfDigest st' snap' ∧
      st'.voleTbl = st.voleTbl ∧
      st'.nextSlot ≤ st.nextSlot + 1 ∧
      (progLookup k st'.entries).isSome = true ∧
      (∀ k' p, progLookup k' st.entries = some p → progLookup k' st'.entries = some p) ∧
      (∀ k' p, snapTbl.lookup k' = some p → snap'.lookup k' = some p) := by
  dsimp only [progSnapStep]
  cases hl : progLookup k st.entries with
  | some p =>
    exact ⟨hinv, rfl, Nat.le_succ _, by simp only [hl, Option.isSome_some],
      fun _ _ h => h, fun _ _ h => h⟩
  | none =>
    simp only [hlt, ↓reduceDIte]
    have hnotMem : k ∉ st.entries.map Prod.fst := fun hm => by
      obtain ⟨⟨k', v'⟩, hmem, rfl⟩ := List.mem_map.mp hm
      have hfalse := List.lookup_eq_none_iff.mp hl (k', v') hmem
      simp only [bne_self_eq_false, Bool.false_eq_true] at hfalse
    have hsnapNone : snapTbl.lookup k = none := by
      have h := lookup_isNone_of_strip_eq hinv.strip_eq k
      rw [hl, Option.map_none] at h
      exact Option.map_eq_none_iff.mp h
    have hslotNotMem : (⟨st.nextSlot, hlt⟩ : Fin N) ∉ st.entries.map fun e => e.2.1 := fun hm => by
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      exact Nat.lt_irrefl _ (congrArg Fin.val heq ▸ hinv.slots_lt e he)
    refine ⟨⟨hlt, by simp [hinv.len_eq], List.nodup_cons.mpr ⟨hnotMem, hinv.keys_nodup⟩,
      fun e he => (List.mem_cons.mp he).elim (fun h => by rw [h]; exact Nat.lt_succ_self _)
        (fun h => Nat.lt_succ_of_lt (hinv.slots_lt e h)),
      List.nodup_cons.mpr ⟨hslotNotMem, hinv.slots_nodup⟩,
      by simp only [stripSnaps, stripSlots, List.map_cons]; exact congrArg _ hinv.strip_eq,
      fun k' slot' h' snap' hmem hlook => ?_⟩,
      trivial, le_rfl,
      by simp only [progLookup, List.lookup_cons, beq_self_eq_true, Option.isSome_some],
      fun k' p hk' => ?_,
      fun k' p hk' => ?_⟩
    · rcases List.mem_cons.mp hmem with hhead | htail
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hhead
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
        rw [← hlook.2]
      · have hne : k' ≠ k := fun heq => hnotMem (heq ▸ List.mem_map_of_mem htail)
        simp only [List.lookup_cons, beq_false_of_ne hne] at hlook
        exact hinv.val_eq k' slot' h' snap' htail hlook
    · have hne : k' ≠ k := fun heq => by rw [← heq, hk'] at hl; exact nomatch hl
      simp only [progLookup, List.lookup_cons, beq_false_of_ne hne]
      exact hk'
    · have hne : k' ≠ k := fun heq => by rw [← heq, hk'] at hsnapNone; exact nomatch hsnapNone
      simp only [List.lookup_cons, beq_false_of_ne hne]
      exact hk'

omit [AddCommGroup Target] in
private lemma progLookup_mem [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    {k : Digest × Msg} {p : Fin N × Target}
    {entries : List ((Digest × Msg) × Fin N × Target)}
    (h : progLookup k entries = some p) : (k, p) ∈ entries := by
  induction entries with
  | nil => simp only [progLookup, List.lookup_nil] at h; exact nomatch h
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [progLookup, List.lookup_cons] at h
    cases hbeq : (k == k')
    · rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [hbeq] at h
      have hk : k = k' := eq_of_beq hbeq
      have hp : v' = p := Option.some.inj h
      rw [hk, ← hp]
      exact List.mem_cons_self

omit [AddCommGroup Target] in
private lemma progLookup_inj_slot [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    {k₁ k₂ : Digest × Msg} {s₁ s₂ : Fin N} {h₁ h₂ : Target}
    {entries : List ((Digest × Msg) × Fin N × Target)}
    (hslots : (entries.map fun e => e.2.1).Nodup)
    (hl₁ : progLookup k₁ entries = some (s₁, h₁))
    (hl₂ : progLookup k₂ entries = some (s₂, h₂))
    (hs : s₁ = s₂) : k₁ = k₂ := by
  have hm₁ := progLookup_mem hl₁
  have hm₂ := progLookup_mem hl₂
  obtain ⟨i₁, hi₁, he₁⟩ := List.mem_iff_getElem.mp hm₁
  obtain ⟨i₂, hi₂, he₂⟩ := List.mem_iff_getElem.mp hm₂
  have hslotEq : (entries.map fun e => e.2.1)[i₁]'(by simpa using hi₁) =
      (entries.map fun e => e.2.1)[i₂]'(by simpa using hi₂) := by
    simp only [List.getElem_map, he₁, he₂, hs]
  have hiEq := (List.Nodup.getElem_inj_iff hslots).mp hslotEq
  subst hiEq
  exact (Prod.mk.inj (he₁.symm.trans he₂)).1

private lemma verifyClaimsSnap_spec [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (hRef : Refresher → Binder) (pk : PK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    ∀ (claims : List (Msg × PomfritSig Proof Refresher))
      (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
      (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR))),
      ProgROInv ys prefixOfDigest st snapTbl →
      st.nextSlot + claims.length ≤ N →
      let (allVer, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
      ProgROInv ys prefixOfDigest st' snap' ∧
        st'.voleTbl = st.voleTbl ∧
        (∀ k p, progLookup k st.entries = some p → progLookup k st'.entries = some p) ∧
        (allVer = true → ∀ c ∈ claims, ∃ d slot h snap,
          cp.proofDigest (hRef c.2.refresher) c.2.proof = some d ∧
          progLookup (d, c.1) st'.entries = some (slot, h) ∧
          snap'.lookup (d, c.1) = some (h, snap) ∧
          cp.verify (pk, h) (hRef c.2.refresher) c.2.refresher c.2.proof = true)
  | [], st, snapTbl, hinv, _ => ⟨hinv, rfl, fun _ _ h => h, fun _ _ hc => nomatch hc⟩
  | (msg, σ) :: rest, st, snapTbl, hinv, hcap => by
    dsimp only [verifyClaimsSnap]
    cases hd : cp.proofDigest (hRef σ.refresher) σ.proof with
    | none =>
      have hcap' : st.nextSlot + rest.length ≤ N := by
        simp only [List.length_cons] at hcap; omega
      have ih := verifyClaimsSnap_spec cp hRef pk ys prefixOfDigest rest st snapTbl hinv hcap'
      exact ⟨ih.1, ih.2.1, ih.2.2.1, fun h => nomatch h⟩
    | some d =>
      have hlt : st.nextSlot < N := by simp only [List.length_cons] at hcap; omega
      have hstep := progSnapStep_preserves_inv ys prefixOfDigest (k := (d, msg)) hinv hlt
      set res := progSnapStep ys prefixOfDigest (d, msg) st snapTbl
      have hinv1 : ProgROInv ys prefixOfDigest res.2.1 res.2.2 := hstep.1
      have hvole1 : res.2.1.voleTbl = st.voleTbl := hstep.2.1
      have hnextLe : res.2.1.nextSlot ≤ st.nextSlot + 1 := hstep.2.2.1
      have hcap1 : res.2.1.nextSlot + rest.length ≤ N := by
        simp only [List.length_cons] at hcap; omega
      have ih := verifyClaimsSnap_spec cp hRef pk ys prefixOfDigest rest res.2.1 res.2.2 hinv1 hcap1
      refine ⟨ih.1, ih.2.1.trans hvole1, fun k p hk => ih.2.2.1 k p (hstep.2.2.2.2.1 k p hk),
        fun hall c hc => ?_⟩
      simp only [Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hc with rfl | hrest
      · obtain ⟨⟨slot, h⟩, hlook⟩ := Option.isSome_iff_exists.mp hstep.2.2.2.1
        have hres1 : res.1 = h := by
          dsimp only [res, progSnapStep] at hlook ⊢
          cases hl : progLookup (d, msg) st.entries with
          | some p =>
            rw [hl] at hlook
            dsimp only at hlook
            rw [hl] at hlook
            exact (Prod.mk.inj (Option.some.inj hlook)).2
          | none =>
            rw [hl] at hlook
            simp only [hlt, ↓reduceDIte, progLookup, List.lookup_cons, beq_self_eq_true] at hlook
            simp only [hlt, ↓reduceDIte]
            exact (Prod.mk.inj (Option.some.inj hlook)).2
        have hlook' := ih.2.2.1 _ _ hlook
        have hsnapEq := lookup_isNone_of_strip_eq ih.1.strip_eq (d, msg)
        rw [hlook', Option.map_some] at hsnapEq
        cases hsn : (verifyClaimsSnap cp hRef pk ys prefixOfDigest rest res.2.1 res.2.2).2.2.lookup
            (d, msg) with
        | none => rw [hsn, Option.map_none] at hsnapEq; exact nomatch hsnapEq
        | some hs =>
          rcases hs with ⟨h', snap'⟩
          rw [hsn, Option.map_some, Option.some.injEq] at hsnapEq
          have hh' : h' = h := hsnapEq
          subst hh'
          exact ⟨d, slot, h', snap', hd, hlook', hsn, hres1 ▸ hall.1⟩
      · exact ih.2.2.2 hall.2 c hrest

private lemma uniform_pi_split_first {α : Type} [Fintype α] [Nonempty α] (m : ℕ) :
    PMF.uniformOfFintype (Fin (m + 1) → α) =
      (PMF.uniformOfFintype α).bind fun y₀ =>
        (PMF.uniformOfFintype (Fin m → α)).map fun rest => Fin.cons y₀ rest := by
  have heq : (PMF.uniformOfFintype (α × (Fin m → α))).map
      (fun p : α × (Fin m → α) => Fin.cons p.1 p.2) =
      PMF.uniformOfFintype (Fin (m + 1) → α) :=
    PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ => α))
  rw [← heq, ← PMF.uniformOfFintype_prod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Helper for advancing the prefix-suffix split of `ys : Fin N → Target` by one slot. -/
private lemma split_ys_advance {Target : Type} {N m' nextSlot : ℕ}
    (hm : nextSlot + (m' + 1) = N) (prefixFn : Fin nextSlot → Target) (y₀ : Target)
    (rest : Fin m' → Target) :
    (fun i : Fin N =>
      if hi : i.val < nextSlot then prefixFn ⟨i.val, hi⟩
      else (Fin.cons y₀ rest : Fin (m' + 1) → Target) ⟨i.val - nextSlot, by omega⟩) =
    (fun i : Fin N =>
      if hi : i.val < nextSlot + 1 then
        (fun j : Fin (nextSlot + 1) =>
          if hj : j.val < nextSlot then prefixFn ⟨j.val, hj⟩ else y₀) ⟨i.val, hi⟩
      else rest ⟨i.val - (nextSlot + 1), by omega⟩) := by
  funext i
  by_cases h1 : i.val < nextSlot
  · have h2 : i.val < nextSlot + 1 := Nat.lt_succ_of_lt h1
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : i.val = nextSlot
    · have h3 : i.val < nextSlot + 1 := by omega
      simp only [h1, h3, ↓reduceDIte]
      simp only [h2, Nat.sub_self, Fin.mk_zero, Fin.cons_zero]
    · have h3 : ¬ i.val < nextSlot + 1 := by omega
      have hsub : (⟨i.val - nextSlot, by omega⟩ : Fin (m' + 1)) =
          Fin.succ ⟨i.val - (nextSlot + 1), by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      simp only [h1, h3, ↓reduceDIte, hsub, Fin.cons_succ]

/-- Proof-only shadow oracle step combining `pomfritProgHandler`, `progSnapStep`, and `sig.sign`. -/
private noncomputable def progSnapOracle
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (sig : Signature.Scheme PK SK Target Sig) (sk : SK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target) :
    (q : PomfritOmufQuery VoleQ Digest Msg Target) →
    ProgROState VoleQ VoleR (Digest × Msg) Target N ×
      List ((Digest × Msg) × Target × List (VoleQ × VoleR)) ×
      List (Target × Sig) →
    PMF (pomfritOmufReply VoleR Target Sig q ×
      (ProgROState VoleQ VoleR (Digest × Msg) Target N ×
        List ((Digest × Msg) × Target × List (VoleQ × VoleR)) ×
        List (Target × Sig)))
  | .inl qv, (st, snapTbl, sl) =>
    (roLookupInsert qv st.voleTbl).eval.map fun ⟨rv, voleTbl'⟩ =>
      (rv, ⟨voleTbl', st.entries, st.nextSlot⟩, snapTbl, sl)
  | .inr (.inl k), (st, snapTbl, sl) =>
    let res := progSnapStep ys prefixOfDigest k st snapTbl
    PMF.pure (res.1, res.2.1, res.2.2, sl)
  | .inr (.inr target), (st, snapTbl, sl) =>
    (sig.sign sk target).eval.map fun s => (s, st, snapTbl, (target, s) :: sl)

/-- Projecting `progSnapOracle` by dropping `snapTbl` recovers the exact runtime reduction
`simulateState (pomfritProgHandler ...)` composed with signing-log state! -/
private lemma eval_progSnapOracle_dropSnap
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] {N : ℕ}
    (sig : Signature.Scheme PK SK Target Sig) (sk : SK)
    (ys : Fin N → Target) (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (comp : ProbOracleComp
      (pomfritOmufReply (VoleQ := VoleQ) (Digest := Digest) (Msg := Msg) VoleR Target Sig)
      (List (Msg × PomfritSig Proof Refresher))) :
    (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) comp
        (⟨[], [], 0⟩, [], [])).map (fun ⟨claims, st, _, sl⟩ => ((claims, st), sl)) =
      ((((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) comp).run
          ⟨[], [], 0⟩).runState
        (fun (t : Target) (sl : List (Target × Sig)) =>
          (fun s => (s, (t, s) :: sl)) <$> sig.sign sk t)).run []).eval := by
  let progO :
      (q : PomfritOmufQuery VoleQ Digest Msg Target) →
      ProgROState VoleQ VoleR (Digest × Msg) Target N × List (Target × Sig) →
      PMF (pomfritOmufReply VoleR Target Sig q ×
        (ProgROState VoleQ VoleR (Digest × Msg) Target N × List (Target × Sig)))
    | .inl qv, (st, sl) =>
      (roLookupInsert qv st.voleTbl).eval.map fun ⟨rv, voleTbl'⟩ =>
        (rv, ⟨voleTbl', st.entries, st.nextSlot⟩, sl)
    | .inr (.inl k), (st, sl) =>
      let res := progROStep ys prefixOfDigest k st
      PMF.pure (res.1, res.2, sl)
    | .inr (.inr target), (st, sl) =>
      (sig.sign sk target).eval.map fun s => (s, st, (target, s) :: sl)
  have hDrop := ProbOracleComp.runWith_map_state
    (progSnapOracle sig sk ys prefixOfDigest) progO
    (fun s => (s.1, s.2.2))
    (fun q ⟨st, snapTbl, sl⟩ => by
      cases q with
      | inl qv =>
        simp only [progSnapOracle, progO, PMF.map_comp, Function.comp_def]
      | inr oq =>
        cases oq with
        | inl k =>
          have hstep := progSnapStep_fst_snd ys prefixOfDigest k st snapTbl
          simp only [progSnapOracle, progO, PMF.pure_map]
          have h1 : (progSnapStep ys prefixOfDigest k st snapTbl).1 =
              (progROStep ys prefixOfDigest k st).1 := congrArg Prod.fst hstep
          have h2 : (progSnapStep ys prefixOfDigest k st snapTbl).2.1 =
              (progROStep ys prefixOfDigest k st).2 := congrArg Prod.snd hstep
          exact congrArg PMF.pure (Prod.ext h1 (Prod.ext h2 rfl))
        | inr target =>
          simp only [progSnapOracle, progO, PMF.map_comp, Function.comp_def])
    comp (⟨[], [], 0⟩, [], [])
  have hCollapse :
      ((((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) comp).run
        ⟨[], [], 0⟩).runState
        (fun (t : Target) (sl : List (Target × Sig)) =>
          (fun s => (s, (t, s) :: sl)) <$> sig.sign sk t)).run []).eval =
      (ProbOracleComp.runWith progO comp (⟨[], [], 0⟩, [])).map
        fun ⟨claims, st, sl⟩ => ((claims, st), sl) := by
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulateState]
    congr 2
    funext q ⟨st', sl'⟩
    cases q with
    | inl qv =>
      dsimp only [StateT.run, pomfritProgHandler, progO, roLookupInsert]
      cases st'.voleTbl.lookup qv with
      | some rv =>
        rw [ProbOracleComp.runWith_pure, PMF.pure_map]
        simp only [ProbComp.eval_pure, PMF.pure_map]
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Function.comp_def]
    | inr oq =>
      cases oq with
      | inl k =>
        dsimp only [StateT.run, pomfritProgHandler, progO]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      | inr target =>
        simp only [StateT.run, pomfritProgHandler, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def,
          progO]
        rfl
  rw [hCollapse, ← hDrop, PMF.map_comp]
  rfl

/-- Exact equivalence between the three-oracle lazy uniform RO (`pomfritOmufOracle` +
`verifyClaimsWithRO`) and the `N`-target programmed shadow RO (`progSnapOracle` +
`verifyClaimsSnap`) on any execution where `A pk` makes at most `qH` message-hash `H` queries
(`N = qH + budget + 1`) and `claims.length ≤ budget + 1`. Preserves the exact `(voleTbl, roTbl')`
snapshot table! -/
private lemma eval_progSnap_coupled_with_lazyRO
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hRef : Refresher → Binder)
    (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (qH budget : ℕ)
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher)
    (pk : PK) (sk : SK)
    (hRO : IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery VoleQ Digest Msg Target =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0)) (A pk) qH) :
    ((PMF.uniformOfFintype (Fin (qH + budget + 1) → Target)).bind fun ys =>
      (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
        (⟨[], [], 0⟩, [], [])).map fun ⟨claims, st, snapTbl, signLog⟩ =>
        let (allVer, st', snap') :=
          verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
        if claims.length ≤ budget + 1 then
          some (claims, st'.voleTbl, snap', signLog, allVer)
        else none) =
    (((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])).eval.bind
      fun ⟨claims, voleTbl, roTbl, signLog⟩ =>
        (verifyClaimsWithRO cp hRef pk voleTbl claims roTbl).eval.map fun ⟨allVer, roTbl'⟩ =>
          if claims.length ≤ budget + 1 then
            some (claims, voleTbl, roTbl', signLog, allVer)
          else none := by
  let N := qH + budget + 1
  have hVerify : ∀ (claims : List (Msg × PomfritSig Proof Refresher))
      (m : ℕ) (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
      (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR)))
      (hstrip : stripSnaps snapTbl = stripSlots st.entries)
      (hm : st.nextSlot + m = N) (hcap : claims.length ≤ m)
      (prefixFn : Fin st.nextSlot → Target),
      (PMF.uniformOfFintype (Fin m → Target)).map (fun rest =>
        let ys : Fin N → Target := fun i =>
          if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
          else rest ⟨i.val - st.nextSlot, by omega⟩
        let (allVer, st', snap') :=
          verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
        (st'.voleTbl, snap', allVer)) =
      (verifyClaimsWithRO cp hRef pk st.voleTbl claims snapTbl).eval.map
        fun ⟨allVer, roTbl'⟩ => (st.voleTbl, roTbl', allVer) := by
    intro claims
    induction claims with
    | nil =>
      intro m st snapTbl _ _ _ _
      simp only [verifyClaimsSnap, verifyClaimsWithRO, ProbComp.eval_pure,
        PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_bind]
    | cons c restClaims ih =>
      intro m st snapTbl hstrip hm hcap prefixFn
      rcases c with ⟨msg, σ⟩
      simp only [verifyClaimsSnap, verifyClaimsWithRO]
      cases hd : cp.proofDigest (hRef σ.refresher) σ.proof with
      | none =>
        have hcap' : restClaims.length ≤ m := by
          simp only [List.length_cons] at hcap; omega
        have ih' := ih m st snapTbl hstrip hm hcap' prefixFn
        have hmap := congrArg (PMF.map fun x :
            List (VoleQ × VoleR) × List ((Digest × Msg) × Target × List (VoleQ × VoleR)) × Bool =>
          (x.1, x.2.1, false)) ih'
        rw [PMF.map_comp, PMF.map_comp] at hmap
        simpa only [pmf_norm, PMF.map, Function.comp_def] using hmap
      | some d =>
        cases m with
        | zero => simp only [List.length_cons] at hcap; omega
        | succ m' =>
          have hlt : st.nextSlot < N := by omega
          have hcap' : restClaims.length ≤ m' := by
            simp only [List.length_cons] at hcap; omega
          simp only [roLookupInsertSnap, pmf_norm]
          have hlookEq := lookup_isNone_of_strip_eq hstrip (d, msg)
          cases hl : progLookup (d, msg) st.entries with
          | some p =>
            rw [hl, Option.map_some] at hlookEq
            cases hsn : snapTbl.lookup (d, msg) with
            | none => rw [hsn, Option.map_none] at hlookEq; exact nomatch hlookEq
            | some hs =>
              rcases hs with ⟨h', snap'⟩
              rw [hsn, Option.map_some, Option.some.injEq] at hlookEq
              have hstepEq (ys : Fin N → Target) :
                  progSnapStep ys prefixOfDigest (d, msg) st snapTbl = (h', st, snapTbl) := by
                simp only [progSnapStep, hl, ← hlookEq]
              simp only [hstepEq, pmf_norm]
              have ih' := ih (m' + 1) st snapTbl hstrip hm (Nat.le_succ_of_le hcap') prefixFn
              have hmap := congrArg (PMF.map fun x :
                  List (VoleQ × VoleR) ×
                  List ((Digest × Msg) × Target × List (VoleQ × VoleR)) × Bool =>
                (x.1, x.2.1, cp.verify (pk, h') (hRef σ.refresher) σ.refresher σ.proof && x.2.2))
                ih'
              rw [PMF.map_comp, PMF.map_comp] at hmap
              simpa only [PMF.map, Function.comp_def] using hmap
          | none =>
            rw [hl, Option.map_none] at hlookEq
            have hsn : snapTbl.lookup (d, msg) = none := Option.map_eq_none_iff.mp hlookEq
            simp only [hsn, ProbComp.eval_uniform, pmf_norm]
            rw [uniform_pi_split_first m', PMF.map_bind]
            have hshift : PMF.uniformOfFintype Target =
                (PMF.uniformOfFintype Target).map
                  (fun y => y - (prefixOfDigest st.voleTbl d).getD 0) :=
              (PMF.uniformOfFintype_map_equiv (Equiv.subRight _)).symm
            conv_rhs => rw [hshift, PMF.bind_map]
            refine congrArg (PMF.uniformOfFintype Target).bind (funext fun y₀ => ?_)
            let r0 := (prefixOfDigest st.voleTbl d).getD 0
            let h0 := y₀ - r0
            let st1 : ProgROState VoleQ VoleR (Digest × Msg) Target N :=
              ⟨st.voleTbl, ((d, msg), ⟨st.nextSlot, hlt⟩, h0) :: st.entries, st.nextSlot + 1⟩
            let snap1 := ((d, msg), h0, st.voleTbl) :: snapTbl
            let prefixFn1 : Fin st1.nextSlot → Target := fun i =>
              if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩ else y₀
            have hstepEq (rest : Fin m' → Target) :
                progSnapStep (fun i : Fin N =>
                  if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
                  else (Fin.cons y₀ rest : Fin (m' + 1) → Target)
                    ⟨i.val - st.nextSlot, by omega⟩)
                  prefixOfDigest (d, msg) st snapTbl = (h0, st1, snap1) := by
              simp only [progSnapStep, hl, hlt, ↓reduceDIte, Nat.lt_irrefl, Nat.sub_self,
                Fin.mk_zero, Fin.cons_zero, r0, h0, st1, snap1]
            have hstrip1 : stripSnaps snap1 = stripSlots st1.entries := by
              simp only [snap1, st1, stripSnaps, stripSlots, List.map_cons]
              exact congrArg _ hstrip
            have ih1 := ih m' st1 snap1 hstrip1 (by dsimp only [st1]; omega) hcap' prefixFn1
            have hmap := congrArg (PMF.map fun x :
                List (VoleQ × VoleR) ×
                List ((Digest × Msg) × Target × List (VoleQ × VoleR)) × Bool =>
              (x.1, x.2.1, cp.verify (pk, h0) (hRef σ.refresher) σ.refresher σ.proof && x.2.2)) ih1
            rw [PMF.map_comp, PMF.map_comp] at hmap
            rw [PMF.map_comp]
            simp only [Function.comp_def, hstepEq]
            have hfnEq (rest : Fin m' → Target) :
                (fun i : Fin N =>
                  if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
                  else (Fin.cons y₀ rest : Fin (m' + 1) → Target)
                    ⟨i.val - st.nextSlot, by omega⟩) =
                (fun i : Fin N =>
                  if hi : i.val < st1.nextSlot then prefixFn1 ⟨i.val, hi⟩
                  else rest ⟨i.val - st1.nextSlot, by dsimp only [st1] at hi ⊢; omega⟩) :=
              split_ys_advance hm prefixFn y₀ rest
            simpa only [hfnEq, PMF.map, Function.comp_def] using hmap
  have hMain : ∀ (q : ℕ) (comp : ProbOracleComp
      (pomfritOmufReply (VoleQ := VoleQ) (Digest := Digest) (Msg := Msg) VoleR Target Sig)
      (List (Msg × PomfritSig Proof Refresher)))
      (_hB : IsCostBounded
        (Sum.elim (fun _ => 0) (fun qry : PomfritOmufQuery VoleQ Digest Msg Target =>
          match qry with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0)) comp q)
      (m : ℕ) (st : ProgROState VoleQ VoleR (Digest × Msg) Target N)
      (snapTbl : List ((Digest × Msg) × Target × List (VoleQ × VoleR)))
      (signLog : List (Target × Sig))
      (hstrip : stripSnaps snapTbl = stripSlots st.entries)
      (hm : st.nextSlot + m = N) (hqm : q + (budget + 1) ≤ m)
      (prefixFn : Fin st.nextSlot → Target),
      ((PMF.uniformOfFintype (Fin m → Target)).bind fun rest =>
        let ys : Fin N → Target := fun i =>
          if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
          else rest ⟨i.val - st.nextSlot, by omega⟩
        (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) comp
          (st, snapTbl, signLog)).map fun ⟨claims, st1, snap1, signLog1⟩ =>
          let (allVer, st2, snap2) :=
            verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st1 snap1
          if claims.length ≤ budget + 1 then
            some (claims, st2.voleTbl, snap2, signLog1, allVer)
          else none) =
      (ProbOracleComp.runWith (fun q s => (pomfritOmufOracle sig sk q s).eval)
        comp (st.voleTbl, snapTbl, signLog)).bind
        fun ⟨claims, voleTbl1, roTbl1, signLog1⟩ =>
          (verifyClaimsWithRO cp hRef pk voleTbl1 claims roTbl1).eval.map fun ⟨allVer, roTbl'⟩ =>
            if claims.length ≤ budget + 1 then
              some (claims, voleTbl1, roTbl', signLog1, allVer)
            else none := by
    intro q comp hB
    induction hB with
    | pure claims k =>
      intro m st snapTbl signLog hstrip hm hqm prefixFn
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      by_cases hlen : claims.length ≤ budget + 1
      · simp only [hlen, ↓reduceIte]
        have hv := hVerify claims m st snapTbl hstrip hm (by omega) prefixFn
        have hmap := congrArg (PMF.map fun x :
            List (VoleQ × VoleR) ×
            List ((Digest × Msg) × Target × List (VoleQ × VoleR)) × Bool =>
          some (claims, x.1, x.2.1, signLog, x.2.2)) hv
        rw [PMF.map_comp, PMF.map_comp] at hmap
        simpa only [PMF.map, Function.comp_def] using hmap
      · simp only [hlen, ↓reduceIte, PMF.map, Function.comp_def, PMF.bind_const]
    | liftBind qry f q' _ ih =>
      intro m st snapTbl signLog hstrip hm hqm prefixFn
      cases qry with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin k]
        simp only [Sum.elim_inl, add_zero] at hqm
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
          PMF.bind_map, PMF.bind_bind, Function.comp_def]
        rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m → Target))]
        exact congrArg (ProbComp.unifFin k).eval.bind (funext fun r =>
          ih r m st snapTbl signLog hstrip hm hqm prefixFn)
      | inr oq =>
        change ((PMF.uniformOfFintype (Fin m → Target)).bind fun rest =>
            let ys : Fin N → Target := fun i =>
              if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
              else rest ⟨i.val - st.nextSlot, by omega⟩
            (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest)
              (ProbOracleComp.query oq >>= f) (st, snapTbl, signLog)).map
              fun ⟨claims, st1, snap1, signLog1⟩ =>
              let (allVer, st2, snap2) :=
                verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st1 snap1
              if claims.length ≤ budget + 1 then
                some (claims, st2.voleTbl, snap2, signLog1, allVer)
              else none) =
          (ProbOracleComp.runWith (fun q s => (pomfritOmufOracle sig sk q s).eval)
            (ProbOracleComp.query oq >>= f) (st.voleTbl, snapTbl, signLog)).bind
            fun ⟨claims, voleTbl1, roTbl1, signLog1⟩ =>
              (verifyClaimsWithRO cp hRef pk voleTbl1 claims roTbl1).eval.map
                fun ⟨allVer, roTbl'⟩ =>
                if claims.length ≤ budget + 1 then
                  some (claims, voleTbl1, roTbl', signLog1, allVer)
                else none
        cases oq with
        | inl qv =>
          simp only [Sum.elim_inr, add_zero] at hqm
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          have hStepL (ys : Fin N → Target) :
              progSnapOracle sig sk ys prefixOfDigest (Sum.inl qv) (st, snapTbl, signLog) =
                (roLookupInsert qv st.voleTbl).eval.map fun ⟨rv, voleTbl'⟩ =>
                  (rv, ⟨voleTbl', st.entries, st.nextSlot⟩, snapTbl, signLog) := rfl
          have hStepR : (pomfritOmufOracle sig sk (Sum.inl qv)
              (st.voleTbl, snapTbl, signLog)).eval =
              (roLookupInsert qv st.voleTbl).eval.map fun ⟨rv, voleTbl'⟩ =>
                (rv, voleTbl', snapTbl, signLog) := by
            simp only [pomfritOmufOracle, pmf_norm, PMF.map, Function.comp_def]
          simp only [hStepL, hStepR, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
          rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m → Target))]
          exact congrArg (roLookupInsert qv st.voleTbl).eval.bind (funext fun ⟨rv, voleTbl'⟩ =>
            ih rv m ⟨voleTbl', st.entries, st.nextSlot⟩ snapTbl signLog hstrip hm hqm prefixFn)
        | inr oq' =>
          cases oq' with
          | inr target =>
            simp only [Sum.elim_inr, add_zero] at hqm
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            have hStepL (ys : Fin N → Target) :
                progSnapOracle sig sk ys prefixOfDigest (Sum.inr (Sum.inr target))
                    (st, snapTbl, signLog) =
                  (sig.sign sk target).eval.map fun s => (s, st, snapTbl, (target, s) :: signLog) :=
              rfl
            have hStepR : (pomfritOmufOracle sig sk (Sum.inr (Sum.inr target))
                (st.voleTbl, snapTbl, signLog)).eval =
                (sig.sign sk target).eval.map fun s =>
                  (s, st.voleTbl, snapTbl, (target, s) :: signLog) := by
              simp only [pomfritOmufOracle, pmf_norm, PMF.map, Function.comp_def]
            simp only [hStepL, hStepR, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
            rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m → Target))]
            exact congrArg (sig.sign sk target).eval.bind (funext fun s =>
              ih s m st snapTbl ((target, s) :: signLog) hstrip hm hqm prefixFn)
          | inl roKey =>
            simp only [Sum.elim_inr] at hqm
            cases m with
            | zero => omega
            | succ m' =>
              have hlt : st.nextSlot < N := by omega
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
              have hStepL (ys : Fin N → Target) :
                  progSnapOracle sig sk ys prefixOfDigest (Sum.inr (Sum.inl roKey))
                      (st, snapTbl, signLog) =
                    let res := progSnapStep ys prefixOfDigest roKey st snapTbl
                    PMF.pure (res.1, res.2.1, res.2.2, signLog) := rfl
              have hStepR : (pomfritOmufOracle sig sk (Sum.inr (Sum.inl roKey))
                  (st.voleTbl, snapTbl, signLog)).eval =
                  (roLookupInsertSnap roKey st.voleTbl snapTbl).eval.map
                    fun p => (p.1, st.voleTbl, p.2, signLog) := by
                simp only [pomfritOmufOracle, pmf_norm, PMF.map, Function.comp_def]
              simp only [hStepL, hStepR, roLookupInsertSnap, PMF.pure_bind, PMF.bind_map,
                Function.comp_def]
              have hlookEq := lookup_isNone_of_strip_eq hstrip roKey
              cases hl : progLookup roKey st.entries with
              | some p =>
                rw [hl, Option.map_some] at hlookEq
                cases hsn : snapTbl.lookup roKey with
                | none => rw [hsn, Option.map_none] at hlookEq; exact nomatch hlookEq
                | some hs =>
                  rcases hs with ⟨h', snap'⟩
                  rw [hsn, Option.map_some, Option.some.injEq] at hlookEq
                  have hstepEq (ys : Fin N → Target) :
                      progSnapStep ys prefixOfDigest roKey st snapTbl = (h', st, snapTbl) := by
                    simp only [progSnapStep, hl, ← hlookEq]
                  simp only [hstepEq, pmf_norm]
                  exact ih h' (m' + 1) st snapTbl signLog hstrip hm (by omega) prefixFn
              | none =>
                rw [hl, Option.map_none] at hlookEq
                have hsn : snapTbl.lookup roKey = none := Option.map_eq_none_iff.mp hlookEq
                simp only [hsn, ProbComp.eval_uniform, pmf_norm]
                rw [uniform_pi_split_first m', PMF.bind_bind]
                have hshift : PMF.uniformOfFintype Target =
                    (PMF.uniformOfFintype Target).map
                      (fun y => y - (prefixOfDigest st.voleTbl roKey.1).getD 0) :=
                  (PMF.uniformOfFintype_map_equiv (Equiv.subRight _)).symm
                conv_rhs => rw [hshift, PMF.bind_map]
                dsimp only [Function.comp_def]
                refine congrArg (PMF.uniformOfFintype Target).bind (funext fun y₀ => ?_)
                let r0 := (prefixOfDigest st.voleTbl roKey.1).getD 0
                let h0 := y₀ - r0
                let st1 : ProgROState VoleQ VoleR (Digest × Msg) Target N :=
                  ⟨st.voleTbl, (roKey, ⟨st.nextSlot, hlt⟩, h0) :: st.entries, st.nextSlot + 1⟩
                let snap1 := (roKey, h0, st.voleTbl) :: snapTbl
                let prefixFn1 : Fin st1.nextSlot → Target := fun i =>
                  if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩ else y₀
                have hstepEq (rest : Fin m' → Target) :
                    progSnapStep (fun i : Fin N =>
                      if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
                      else (Fin.cons y₀ rest : Fin (m' + 1) → Target)
                        ⟨i.val - st.nextSlot, by omega⟩)
                      prefixOfDigest roKey st snapTbl = (h0, st1, snap1) := by
                  simp only [progSnapStep, hl, hlt, ↓reduceDIte, Nat.lt_irrefl, Nat.sub_self,
                    Fin.mk_zero, Fin.cons_zero, r0, h0, st1, snap1]
                have hstrip1 : stripSnaps snap1 = stripSlots st1.entries := by
                  simp only [snap1, st1, stripSnaps, stripSlots, List.map_cons]
                  exact congrArg _ hstrip
                have hfnEq (rest : Fin m' → Target) :
                    (fun i : Fin N =>
                      if hi : i.val < st.nextSlot then prefixFn ⟨i.val, hi⟩
                      else (Fin.cons y₀ rest : Fin (m' + 1) → Target)
                        ⟨i.val - st.nextSlot, by omega⟩) =
                    (fun i : Fin N =>
                      if hi : i.val < st1.nextSlot then prefixFn1 ⟨i.val, hi⟩
                      else rest ⟨i.val - st1.nextSlot, by dsimp only [st1] at hi ⊢; omega⟩) :=
                  split_ys_advance hm prefixFn y₀ rest
                simp only [PMF.bind_map, Function.comp_def, hstepEq]
                simp only [hfnEq]
                exact ih h0 m' st1 snap1 signLog hstrip1 (by dsimp only [st1]; omega)
                  (by omega) prefixFn1
  have hzero := hMain qH (A pk) hRO N ⟨[], [], 0⟩ [] [] rfl (Nat.zero_add N) (le_refl N) Fin.elim0
  have hid : ∀ rest : Fin N → Target,
      (fun i : Fin N => if hi : i.val < 0 then Fin.elim0 ⟨i.val, hi⟩
        else rest ⟨i.val - 0, by omega⟩) = rest := fun rest => by
    funext i
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.eta]
  simp only [ProbOracleComp.eval_runState]
  simpa only [hid] using hzero

/-- **Tight `1×` ROM One-More Unforgeability reduction (`PoMFRIT2026`, Algorithm 2 →
`Signature.oneMoreExperiment`):** for any adversary `A` making at most `qH` message-hash `H`
queries on supported keys `(pk, sk) ∈ sig.keyGen.eval.support` (and unbounded internal `H_vole`
queries; runs exceeding `budget` signing calls lose), its OMUF winning probability is bounded by:
* **1×** `Signature.oneMoreExperiment` against `pomfritToOneMore` on `qH + budget + 1` uniform
  targets (exact `1×` factor — no `qH` loss and no forking), PLUS
* online ROM extraction failure (`pomfritExtractFailExperiment`), PLUS
* online ROM prefix-binding failure (`pomfritPrefixBindFailExperiment`, where an extracted `r`
  disagrees with `prefixOfDigest voleSnap d` at the moment `(d, msg)` was first queried to `H`). -/
theorem pomfrit_omuf_succProbability_le
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hRef : Refresher → Binder)
    (prefixOfDigest : List (VoleQ × VoleR) → Digest → Option Target)
    (proofExtract : List (VoleQ × VoleR) → PK × Target → Binder → Refresher → Proof →
      Option (Target × Sig))
    (qH budget : ℕ)
    (A : PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher)
    (hRO : ∀ pk sk, (pk, sk) ∈ sig.keyGen.eval.support → IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery VoleQ Digest Msg Target =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0)) (A pk) qH) :
    Experiment.succProbability (pomfritOmufExperiment cp sig hRef budget A) ≤
      Experiment.succProbability
        (Signature.oneMoreExperiment sig
          (fun _ => ProbComp.uniform (Fin (qH + budget + 1) → Target)) budget
          (pomfritToOneMore cp hRef prefixOfDigest proofExtract qH budget A)) +
      Experiment.succProbability (pomfritExtractFailExperiment cp sig hRef proofExtract A) +
      Experiment.succProbability
        (pomfritPrefixBindFailExperiment cp sig hRef prefixOfDigest proofExtract A) := by
  let N := qH + budget + 1
  let SnapTbl := List ((Digest × Msg) × Target × List (VoleQ × VoleR))
  let ProgRec := PK × (Fin N → Target) × List (Msg × PomfritSig Proof Refresher) ×
    ProgROState VoleQ VoleR (Digest × Msg) Target N × SnapTbl × List (Target × Sig)
  let progTr : PMF ProgRec :=
    sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
      (PMF.uniformOfFintype (Fin N → Target)).bind fun ys =>
        (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
          (⟨[], [], 0⟩, [], [])).map fun ⟨claims, st, snapTbl, signLog⟩ =>
          (pk, ys, claims, st, snapTbl, signLog)
  have hProgSupport : ∀ x ∈ progTr.support,
      ProgROInv x.2.1 prefixOfDigest x.2.2.2.1 x.2.2.2.2.1 ∧ x.2.2.2.1.nextSlot ≤ qH := by
    rintro ⟨pk, ys, claims, st, snapTbl, signLog⟩ hmem
    simp only [progTr, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨pk', sk⟩, hkp, ys', _, ⟨claims', st', snap', signLog'⟩, hrun, heq⟩ := hmem
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hInvRun : ∀ (q : ℕ) (comp : ProbOracleComp
        (pomfritOmufReply (VoleQ := VoleQ) (Digest := Digest) (Msg := Msg) VoleR Target Sig)
        (List (Msg × PomfritSig Proof Refresher)))
        (_ : IsCostBounded
          (Sum.elim (fun _ => 0) (fun qry : PomfritOmufQuery VoleQ Digest Msg Target =>
            match qry with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0)) comp q)
        (st0 : ProgROState VoleQ VoleR (Digest × Msg) Target N) (snap0 : SnapTbl)
        (sl0 : List (Target × Sig))
        (_ : ProgROInv ys prefixOfDigest st0 snap0) (_ : st0.nextSlot + q ≤ qH)
        {res : List (Msg × PomfritSig Proof Refresher) ×
          ProgROState VoleQ VoleR (Digest × Msg) Target N × SnapTbl × List (Target × Sig)},
        res ∈ (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) comp
          (st0, snap0, sl0)).support →
        ProgROInv ys prefixOfDigest res.2.1 res.2.2.1 ∧ res.2.1.nextSlot ≤ st0.nextSlot + q := by
      intro q comp hB
      induction hB with
      | pure a k =>
        intro st0 snap0 sl0 hinv0 _ res hres
        simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
        subst hres
        exact ⟨hinv0, Nat.le_add_right _ _⟩
      | liftBind qry f q' _ ih =>
        intro st0 snap0 sl0 hinv0 hcap res hres
        cases qry with
        | inl k =>
          rw [← ProbOracleComp.sample_unifFin k] at hres
          simp only [Sum.elim_inl, add_zero] at hcap ⊢
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
          obtain ⟨_, ⟨r, _, rfl⟩, hrest⟩ := hres
          exact ih r st0 snap0 sl0 hinv0 hcap hrest
        | inr oq =>
          change res ∈ (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest)
            (ProbOracleComp.query oq >>= f) (st0, snap0, sl0)).support at hres
          cases oq with
          | inl qv =>
            simp only [Sum.elim_inr, add_zero] at hcap ⊢
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, progSnapOracle,
              PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
            obtain ⟨_, ⟨⟨rv, voleTbl'⟩, hlook, rfl⟩, hrest⟩ := hres
            have hinv' : ProgROInv ys prefixOfDigest
                ⟨voleTbl', st0.entries, st0.nextSlot⟩ snap0 :=
              ⟨hinv0.next_le, hinv0.len_eq, hinv0.keys_nodup, hinv0.slots_lt, hinv0.slots_nodup,
                hinv0.strip_eq, hinv0.val_eq⟩
            exact ih rv ⟨voleTbl', st0.entries, st0.nextSlot⟩ snap0 sl0 hinv' hcap hrest
          | inr oq' =>
            cases oq' with
            | inr target =>
              simp only [Sum.elim_inr, add_zero] at hcap ⊢
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, progSnapOracle,
                PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
              obtain ⟨_, ⟨s, _, rfl⟩, hrest⟩ := hres
              exact ih s st0 snap0 ((target, s) :: sl0) hinv0 hcap hrest
            | inl roKey =>
              simp only [Sum.elim_inr] at hcap ⊢
              have hlt : st0.nextSlot < N := by omega
              have hst := progSnapStep_preserves_inv ys prefixOfDigest (k := roKey) hinv0 hlt
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, progSnapOracle,
                PMF.pure_bind] at hres
              set stepRes := progSnapStep ys prefixOfDigest roKey st0 snap0
              have hstepLe : stepRes.2.1.nextSlot ≤ st0.nextSlot + 1 := hst.2.2.1
              obtain ⟨h1, h2⟩ := ih stepRes.1 stepRes.2.1 stepRes.2.2 sl0 hst.1 (by omega) hres
              exact ⟨h1, by omega⟩
    have := hInvRun qH (A pk') (hRO pk' sk hkp) ⟨[], [], 0⟩ [] []
      (progROInv_empty ys prefixOfDigest) (by simp) hrun
    simpa only [Nat.zero_add] using this
  let evOmuf : ProgRec → Bool :=
    fun ⟨pk, ys, claims, st, snapTbl, signLog⟩ =>
      let (allVer, _, _) := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
      decide (signLog.length ≤ budget ∧ claims.length = budget + 1 ∧
        (claims.map Prod.fst).Nodup) && allVer
  let evOneMore : ProgRec → Bool :=
    fun ⟨pk, ys, claims, st, _, signLog⟩ =>
      let (_, st') := verifyClaimsProg cp hRef pk ys prefixOfDigest claims st
      let out := extractPomfritClaims cp hRef proofExtract pk st' claims
      Signature.oneMoreAccept sig pk ys budget out signLog
  let extPred (pk : PK) (claims : List (Msg × PomfritSig Proof Refresher))
      (voleTbl : List (VoleQ × VoleR)) (roTbl' : SnapTbl) : Bool :=
    claims.any fun ⟨msg, σ⟩ =>
      match cp.proofDigest (hRef σ.refresher) σ.proof with
      | none => false
      | some d =>
        match roTbl'.lookup (d, msg) with
        | none => false
        | some (h, _) =>
          cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof &&
            match proofExtract voleTbl (pk, h) (hRef σ.refresher) σ.refresher σ.proof with
            | none => true
            | some (r, s) => !sig.verify pk (h + r) s
  let bindPred (pk : PK) (claims : List (Msg × PomfritSig Proof Refresher))
      (voleTbl : List (VoleQ × VoleR)) (roTbl' : SnapTbl) : Bool :=
    claims.any fun ⟨msg, σ⟩ =>
      match cp.proofDigest (hRef σ.refresher) σ.proof with
      | none => false
      | some d =>
        match roTbl'.lookup (d, msg) with
        | none => false
        | some (h, voleSnap) =>
          cp.verify (pk, h) (hRef σ.refresher) σ.refresher σ.proof &&
            match proofExtract voleTbl (pk, h) (hRef σ.refresher) σ.refresher σ.proof with
            | none => false
            | some (r, _) => decide (prefixOfDigest voleSnap d ≠ some r)
  let evExtFail : ProgRec → Bool :=
    fun ⟨pk, ys, claims, st, snapTbl, _⟩ =>
      let (_, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
      decide (claims.length ≤ budget + 1) && extPred pk claims st'.voleTbl snap'
  let evBindFail : ProgRec → Bool :=
    fun ⟨pk, ys, claims, st, snapTbl, _⟩ =>
      let (_, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
      decide (claims.length ≤ budget + 1) && bindPred pk claims st'.voleTbl snap'
  have hDet : ∀ x ∈ progTr.support, evOmuf x = true →
      evOneMore x = true ∨ evExtFail x = true ∨ evBindFail x = true := by
    intro x hx hAcc
    obtain ⟨hinv, hqLe⟩ := hProgSupport x hx
    rcases x with ⟨pk, ys, claims, st, snapTbl, signLog⟩
    dsimp only at hinv hqLe
    by_contra hnone
    push Not at hnone
    obtain ⟨hNoOM, hNoExt, hNoBind⟩ := hnone
    have hNoExt' : evExtFail (pk, ys, claims, st, snapTbl, signLog) = false :=
      Bool.eq_false_iff.mpr hNoExt
    have hNoBind' : evBindFail (pk, ys, claims, st, snapTbl, signLog) = false :=
      Bool.eq_false_iff.mpr hNoBind
    dsimp only [evOmuf] at hAcc
    set verRes := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAcc
    obtain ⟨⟨hLogLen, hClaimsLen, hMsgNodup⟩, hAllVer⟩ := hAcc
    have hLenLe : claims.length ≤ budget + 1 := hClaimsLen.le
    have hVerSpec := verifyClaimsSnap_spec cp hRef pk ys prefixOfDigest claims st snapTbl hinv
      (by dsimp only [N]; omega)
    have hinv' : ProgROInv ys prefixOfDigest verRes.2.1 verRes.2.2 := hVerSpec.1
    have hProgEq : (verifyClaimsProg cp hRef pk ys prefixOfDigest claims st).2 = verRes.2.1 :=
      (congrArg Prod.snd (verifyClaimsSnap_fst_snd cp hRef pk ys prefixOfDigest claims st
        snapTbl)).symm
    have hClaimGood : ∀ c ∈ claims, ∃ d slot h r s,
        cp.proofDigest (hRef c.2.refresher) c.2.proof = some d ∧
        progLookup (d, c.1) verRes.2.1.entries = some (slot, h) ∧
        proofExtract verRes.2.1.voleTbl (pk, h) (hRef c.2.refresher) c.2.refresher c.2.proof =
          some (r, s) ∧
        sig.verify pk (ys slot) s = true := by
      intro c hc
      obtain ⟨d, slot, h, snap, hd, hlook, hsnap, hcpVer⟩ := hVerSpec.2.2.2 hAllVer c hc
      rcases c with ⟨msg, σ⟩
      have hExtFalse : extPred pk claims verRes.2.1.voleTbl verRes.2.2 = false := by
        simpa only [evExtFail, verRes, hLenLe, decide_true, Bool.true_and] using hNoExt'
      have hBindFalse : bindPred pk claims verRes.2.1.voleTbl verRes.2.2 = false := by
        simpa only [evBindFail, verRes, hLenLe, decide_true, Bool.true_and] using hNoBind'
      dsimp only [extPred] at hExtFalse
      dsimp only [bindPred] at hBindFalse
      have hec := List.any_eq_false.mp hExtFalse (msg, σ) hc
      have hbc := List.any_eq_false.mp hBindFalse (msg, σ) hc
      dsimp only [verRes] at hec hbc
      simp only [hd, hsnap, hcpVer, Bool.true_and] at hec hbc
      cases hext : proofExtract verRes.2.1.voleTbl (pk, h) (hRef σ.refresher)
          σ.refresher σ.proof with
      | none =>
        dsimp only [verRes] at hext
        simp only [hext] at hec
        exact absurd trivial hec
      | some rs =>
        rcases rs with ⟨r, s⟩
        dsimp only [verRes] at hext
        simp only [hext, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq,
          not_not] at hec hbc
        have hprogVal : h = ys slot - (prefixOfDigest snap d).getD 0 :=
          hinv'.val_eq (d, msg) slot h snap (progLookup_mem hlook) hsnap
        have hEqY : h + r = ys slot := by
          rw [hprogVal, hbc, Option.getD_some, sub_add_cancel]
        exact ⟨d, slot, h, r, s, hd, hlook, hext, hEqY ▸ hec⟩
    apply hNoOM
    dsimp only [evOneMore, Signature.oneMoreAccept, extractPomfritClaims]
    rw [hProgEq]
    set fClaim : Msg × PomfritSig Proof Refresher → Option (Signature.PreimageClaim N Sig) :=
      fun ⟨msg, σ⟩ =>
        match cp.proofDigest (hRef σ.refresher) σ.proof with
        | none => none
        | some d =>
          match progLookup (d, msg) verRes.2.1.entries with
          | none => none
          | some (slot, h) =>
            match proofExtract verRes.2.1.voleTbl (pk, h) (hRef σ.refresher)
                σ.refresher σ.proof with
            | none => none
            | some (_, s) => some ⟨slot, s⟩
    have hfSome : ∀ c ∈ claims, ∃ pc, fClaim c = some pc ∧
        sig.verify pk (ys pc.index) pc.preimage = true ∧
        ∃ d h, cp.proofDigest (hRef c.2.refresher) c.2.proof = some d ∧
          progLookup (d, c.1) verRes.2.1.entries = some (pc.index, h) := by
      intro c hc
      obtain ⟨d, slot, h, r, s, hd, hlook, hext, hsig⟩ := hClaimGood c hc
      exact ⟨⟨slot, s⟩, by simp only [fClaim, hd, hlook, hext], hsig, d, h, hd, hlook⟩
    have hLenOut : (claims.filterMap fClaim).length = claims.length := by
      have hgen : ∀ cs : List (Msg × PomfritSig Proof Refresher),
          (∀ c ∈ cs, ∃ pc, fClaim c = some pc) → (cs.filterMap fClaim).length = cs.length := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons c cs' ih =>
          obtain ⟨pc, hpc⟩ := hcs c List.mem_cons_self
          simp only [List.filterMap_cons, hpc, List.length_cons]
          exact congrArg Nat.succ (ih fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
      exact hgen claims fun c hc => let ⟨pc, hpc, _, _⟩ := hfSome c hc; ⟨pc, hpc⟩
    have hAllSig :
        (claims.filterMap fClaim).all (fun pc => sig.verify pk (ys pc.index) pc.preimage) =
        true := by
      refine List.all_eq_true.mpr fun pc hpc => ?_
      obtain ⟨c, hc, hfc⟩ := List.mem_filterMap.mp hpc
      obtain ⟨pc', hpc', hsig, _⟩ := hfSome c hc
      cases Option.some.inj (hfc.symm.trans hpc')
      exact hsig
    have hNodupIdx : ((claims.filterMap fClaim).map Signature.PreimageClaim.index).Nodup := by
      have hgen : ∀ cs : List (Msg × PomfritSig Proof Refresher),
          (cs.map Prod.fst).Nodup →
          (∀ c ∈ cs, ∃ pc, fClaim c = some pc ∧
            ∃ d h, progLookup (d, c.1) verRes.2.1.entries = some (pc.index, h)) →
          ((cs.filterMap fClaim).map Signature.PreimageClaim.index).Nodup := by
        intro cs hnd hcs
        induction cs with
        | nil => exact List.nodup_nil
        | cons c cs' ih =>
          obtain ⟨pc, hpc, d, h, hlook⟩ := hcs c List.mem_cons_self
          rw [List.map_cons, List.nodup_cons] at hnd
          simp only [List.filterMap_cons, hpc, List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_,
            ih hnd.2 fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')⟩
          obtain ⟨pc', hpc'Mem, hidxEq⟩ := List.mem_map.mp hmem
          obtain ⟨c', hc'Mem, hfc'⟩ := List.mem_filterMap.mp hpc'Mem
          obtain ⟨pc'', hpc'', d', h', hlook'⟩ := hcs c' (List.mem_cons_of_mem c hc'Mem)
          cases Option.some.inj (hfc'.symm.trans hpc'')
          have hkeyEq := progLookup_inj_slot hinv'.slots_nodup hlook hlook' hidxEq.symm
          have hmsgEq : c.1 = c'.1 := (Prod.mk.inj hkeyEq).2
          exact hnd.1 (hmsgEq ▸ List.mem_map_of_mem hc'Mem)
      exact hgen claims hMsgNodup fun c hc =>
        let ⟨pc, hpc, _, d, h, _, hlook⟩ := hfSome c hc; ⟨pc, hpc, d, h, hlook⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hLogLen, hLenOut.trans hClaimsLen, hNodupIdx⟩, hAllSig⟩
  have hUnion : (progTr.map evOmuf) true ≤
      (progTr.map evOneMore) true + (progTr.map evExtFail) true + (progTr.map evBindFail) true := by
    let evs : Fin 3 → ProgRec → Bool := ![evOneMore, evExtFail, evBindFail]
    have h := Probability.PMF.map_true_le_sum progTr (Finset.univ : Finset (Fin 3)) (F := evs)
      fun x hx hacc => by
        rcases hDet x hx hacc with h0 | h1 | h2
        · exact ⟨(0 : Fin 3), Finset.mem_univ _, h0⟩
        · exact ⟨(1 : Fin 3), Finset.mem_univ _, h1⟩
        · exact ⟨(2 : Fin 3), Finset.mem_univ _, h2⟩
    simpa only [Fin.sum_univ_three, evs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, add_assoc] using h
  -- Shared coupling bridge for any post-processing predicate on supported keys:
  let projTr (pk : PK) (ys : Fin N → Target) :
      List (Msg × PomfritSig Proof Refresher) ×
        ProgROState VoleQ VoleR (Digest × Msg) Target N × SnapTbl × List (Target × Sig) →
      Option (List (Msg × PomfritSig Proof Refresher) ×
        List (VoleQ × VoleR) × SnapTbl × List (Target × Sig) × Bool) :=
    fun ⟨claims, st, snapTbl, signLog⟩ =>
      let (allVer, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
      if claims.length ≤ budget + 1 then
        some (claims, st'.voleTbl, snap', signLog, allVer)
      else none
  have hCoupMap (fOpt : PK → Option (List (Msg × PomfritSig Proof Refresher) ×
      List (VoleQ × VoleR) × SnapTbl × List (Target × Sig) × Bool) → Bool) :
      (sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
        ((PMF.uniformOfFintype (Fin N → Target)).bind fun ys =>
          (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
            (⟨[], [], 0⟩, [], [])).map (projTr pk ys)).map (fOpt pk)) =
      sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
        ((((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])).eval.bind
          fun ⟨claims, voleTbl, roTbl, signLog⟩ =>
            (verifyClaimsWithRO cp hRef pk voleTbl claims roTbl).eval.map fun ⟨allVer, roTbl'⟩ =>
              if claims.length ≤ budget + 1 then
                some (claims, voleTbl, roTbl', signLog, allVer)
              else none).map (fOpt pk) :=
    Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkp =>
      congrArg (PMF.map (fOpt pk))
        (eval_progSnap_coupled_with_lazyRO cp sig hRef prefixOfDigest qH budget A pk sk
          (hRO pk sk hkp))
  have hOmufEq : (progTr.map evOmuf) true =
      (pomfritOmufExperiment cp sig hRef budget A).eval true := by
    let fOpt (_ : PK) : Option (List (Msg × PomfritSig Proof Refresher) ×
        List (VoleQ × VoleR) × SnapTbl × List (Target × Sig) × Bool) → Bool
      | none => false
      | some (claims, _, _, signLog, allVer) =>
        decide (signLog.length ≤ budget ∧ claims.length = budget + 1 ∧
          (claims.map Prod.fst).Nodup) && allVer
    have hL : progTr.map evOmuf = sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
        ((PMF.uniformOfFintype (Fin N → Target)).bind fun ys =>
          (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
            (⟨[], [], 0⟩, [], [])).map (projTr pk ys)).map (fOpt pk) := by
      simp only [progTr, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg sig.keyGen.eval.bind (funext fun ⟨pk, sk⟩ =>
        congrArg (PMF.uniformOfFintype (Fin N → Target)).bind (funext fun ys =>
          congrArg (PMF.map · _) (funext fun ⟨claims, st, snapTbl, signLog⟩ => ?_)))
      by_cases hle : claims.length ≤ budget + 1
      · simp only [projTr, hle, ↓reduceIte, fOpt, evOmuf]
      · have hne : claims.length ≠ budget + 1 := fun h => hle h.le
        simp only [projTr, hle, ↓reduceIte, fOpt, evOmuf, hne, false_and, and_false, decide_false,
          Bool.false_and]
    rw [hL, hCoupMap fOpt]
    have hR : (pomfritOmufExperiment cp sig hRef budget A).eval =
        sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
          ((((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])).eval.bind
            fun ⟨claims, voleTbl, roTbl, signLog⟩ =>
              (verifyClaimsWithRO cp hRef pk voleTbl claims roTbl).eval.map fun ⟨allVer, roTbl'⟩ =>
                if claims.length ≤ budget + 1 then
                  some (claims, voleTbl, roTbl', signLog, allVer)
                else none).map (fOpt pk) := by
      simp only [pomfritOmufExperiment, pmf_norm, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg sig.keyGen.eval.bind (funext fun ⟨pk, sk⟩ =>
        congrArg _ (funext fun ⟨claims, voleTbl, roTbl, signLog⟩ =>
          congrArg _ (funext fun ⟨allVer, roTbl'⟩ => ?_)))
      by_cases hle : claims.length ≤ budget + 1
      · simp only [hle, ↓reduceIte, fOpt, Function.comp_def]
      · have hne : claims.length ≠ budget + 1 := fun h => hle h.le
        simp only [hle, ↓reduceIte, fOpt, hne, false_and, and_false, decide_false, Bool.false_and,
          Function.comp_def]
    rw [hR]
  have hOneMoreEq : (progTr.map evOneMore) true =
      (Signature.oneMoreExperiment sig
        (fun _ => ProbComp.uniform (Fin N → Target)) budget
        (pomfritToOneMore cp hRef prefixOfDigest proofExtract qH budget A)).eval true := by
    have hLogLen (pk : PK) (sk : SK) (ys : Fin N → Target) :
        ((ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
            (⟨[], [], 0⟩, [], [])).map fun ⟨claims, st, snapTbl, signLog⟩ =>
            evOneMore (pk, ys, claims, st, snapTbl, signLog)) =
        (((pomfritToOneMore cp hRef prefixOfDigest proofExtract qH budget A pk ys).runLog
          (sig.sign sk)).eval.map fun ⟨out, log⟩ =>
            Signature.oneMoreAccept sig pk ys budget out log) := by
      have hDrop := eval_progSnapOracle_dropSnap sig sk ys prefixOfDigest (A pk)
      have hLmap :
          ((ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
            (⟨[], [], 0⟩, [], [])).map fun ⟨claims, st, snapTbl, signLog⟩ =>
            evOneMore (pk, ys, claims, st, snapTbl, signLog)) =
          (((((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) (A pk)).run
            ⟨[], [], 0⟩).runState
            (fun (t : Target) (sl : List (Target × Sig)) =>
              (fun s => (s, (t, s) :: sl)) <$> sig.sign sk t)).run []).eval.map
            fun ⟨⟨claims, st⟩, signLog⟩ =>
            let (_, st') := verifyClaimsProg cp hRef pk ys prefixOfDigest claims st
            Signature.oneMoreAccept sig pk ys budget
              (extractPomfritClaims cp hRef proofExtract pk st' claims) signLog) := by
        rw [← hDrop, PMF.map_comp]
        rfl
      rw [hLmap]
      simp only [pomfritToOneMore, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
        ProbOracleComp.eval_runState, pmf_norm]
      have hrev := ProbOracleComp.runWith_map_state
        (fun (t : Target) (sl : List (Target × Sig)) =>
          (sig.sign sk t).eval.map fun s => (s, (t, s) :: sl))
        (fun (t : Target) (sl : List (Target × Sig)) =>
          (sig.sign sk t).eval.map fun s => (s, sl ++ [(t, s)]))
        List.reverse
        (fun t sl => by
          simp only [PMF.map_comp, Function.comp_def, List.reverse_cons])
        ((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) (A pk)).run
          ⟨[], [], 0⟩) []
      have hrev' :
          ProbOracleComp.runWith
            (fun (t : Target) (sl : List (Target × Sig)) =>
              (sig.sign sk t).eval.map fun s => (s, sl ++ [(t, s)]))
            ((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) (A pk)).run
              ⟨[], [], 0⟩) [] =
          (ProbOracleComp.runWith
            (fun (t : Target) (sl : List (Target × Sig)) =>
              (sig.sign sk t).eval.map fun s => (s, (t, s) :: sl))
            ((ProbOracleComp.simulateState (pomfritProgHandler ys prefixOfDigest) (A pk)).run
              ⟨[], [], 0⟩) []).map fun ⟨a, s'⟩ => (a, s'.reverse) := by
        simpa only [List.reverse_nil] using hrev.symm
      rw [hrev']
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg _ (funext fun ⟨⟨claims, st⟩, signLog⟩ => congrArg PMF.pure ?_)
      simp only [Signature.oneMoreAccept, List.length_reverse]
    simp only [progTr, Signature.oneMoreExperiment, ProbComp.eval_uniform, pmf_norm, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    refine congrArg (fun p => p true) (congrArg sig.keyGen.eval.bind (funext fun ⟨pk, sk⟩ =>
      congrArg (PMF.uniformOfFintype (Fin N → Target)).bind (funext fun ys => hLogLen pk sk ys)))
  -- Shared bound for both bad-event predicates (`extPred` and `bindPred`):
  have hBadLe (pred : PK → List (Msg × PomfritSig Proof Refresher) →
      List (VoleQ × VoleR) → SnapTbl → Bool) :
      (progTr.map fun ⟨pk, ys, claims, st, snapTbl, _⟩ =>
        let (_, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
        decide (claims.length ≤ budget + 1) && pred pk claims st'.voleTbl snap') true ≤
      (sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
        (((A pk).runState (pomfritOmufOracle sig sk)).run ([], [], [])).eval.bind
          fun ⟨claims, voleTbl, roTbl, _⟩ =>
            (verifyClaimsWithRO cp hRef pk voleTbl claims roTbl).eval.bind fun ⟨_, roTbl'⟩ =>
              PMF.pure (pred pk claims voleTbl roTbl')) true := by
    let fOpt (pk : PK) : Option (List (Msg × PomfritSig Proof Refresher) ×
        List (VoleQ × VoleR) × SnapTbl × List (Target × Sig) × Bool) → Bool
      | none => false
      | some (claims, voleTbl, roTbl', _, _) => pred pk claims voleTbl roTbl'
    have hL : (progTr.map fun ⟨pk, ys, claims, st, snapTbl, _⟩ =>
        let (_, st', snap') := verifyClaimsSnap cp hRef pk ys prefixOfDigest claims st snapTbl
        decide (claims.length ≤ budget + 1) && pred pk claims st'.voleTbl snap') =
        sig.keyGen.eval.bind fun ⟨pk, sk⟩ =>
          ((PMF.uniformOfFintype (Fin N → Target)).bind fun ys =>
            (ProbOracleComp.runWith (progSnapOracle sig sk ys prefixOfDigest) (A pk)
              (⟨[], [], 0⟩, [], [])).map (projTr pk ys)).map (fOpt pk) := by
      simp only [progTr, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg sig.keyGen.eval.bind (funext fun ⟨pk, sk⟩ =>
        congrArg (PMF.uniformOfFintype (Fin N → Target)).bind (funext fun ys =>
          congrArg (PMF.map · _) (funext fun ⟨claims, st, snapTbl, signLog⟩ => ?_)))
      by_cases hle : claims.length ≤ budget + 1 <;>
        simp only [projTr, hle, ↓reduceIte, fOpt, decide_true, decide_false, Bool.true_and,
          Bool.false_and]
    rw [hL, hCoupMap fOpt]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ =>
      PMF.bind_apply_mono_on_support _ true fun ⟨claims, voleTbl, roTbl, signLog⟩ _ =>
        PMF.bind_apply_mono_on_support _ true fun ⟨allVer, roTbl'⟩ _ => ?_
    by_cases hle : claims.length ≤ budget + 1
    · simp only [hle, ↓reduceIte, fOpt]; exact le_refl _
    · simp only [hle, ↓reduceIte, fOpt, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      exact bot_le
  have hExtLe : (progTr.map evExtFail) true ≤
      (pomfritExtractFailExperiment cp sig hRef proofExtract A).eval true := by
    simpa only [pomfritExtractFailExperiment, pmf_norm, extPred, evExtFail] using hBadLe extPred
  have hBindLe : (progTr.map evBindFail) true ≤
      (pomfritPrefixBindFailExperiment cp sig hRef prefixOfDigest proofExtract A).eval true := by
    simpa only [pomfritPrefixBindFailExperiment, pmf_norm, bindPred, evBindFail] using
      hBadLe bindPred
  have hFinal : (pomfritOmufExperiment cp sig hRef budget A).eval true ≤
      (Signature.oneMoreExperiment sig
        (fun _ => ProbComp.uniform (Fin N → Target)) budget
        (pomfritToOneMore cp hRef prefixOfDigest proofExtract qH budget A)).eval true +
      (pomfritExtractFailExperiment cp sig hRef proofExtract A).eval true +
      (pomfritPrefixBindFailExperiment cp sig hRef prefixOfDigest proofExtract A).eval true := by
    rw [← hOmufEq, ← hOneMoreEq]
    exact hUnion.trans (add_le_add (add_le_add le_rfl hExtLe) hBindLe)
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hFinal

/-! ### Necessity ablation: unbound `r` breaks `2`-for-`1` OMUF with probability `1` -/

/-- One-signing-query adversary demonstrating the necessity of binding `r` into `vole_gen_digest`
before `h = H(vk, d, msg)` is derived: if a delayed proof system accepts any `(r, s)` with
`sig.verify pk (h + r) s = true` regardless of whether `r` was committed in `d`, the adversary
makes **one** blind-signing query `blindSign(0) → s₀`, queries `h₀ = H(d, m₀)` and
`h₁ = H(d, m₁)` on two distinct messages `m₀ ≠ m₁`, and chooses `rᵢ := -hᵢ` (`= hᵢ` in char `2`)
so `hᵢ + rᵢ = 0` verifies under `s₀`. -/
@[expose] def pomfritUnboundRAblationAdv
    (d₀ : Digest) (rand₀ : Refresher) (m₀ m₁ : Msg)
    (proveUnbound : PK × Target → Target → Sig → Refresher → ProbComp Proof) :
    PomfritOmufAdversary PK VoleQ VoleR Digest Msg Target Sig Proof Refresher := fun pk => do
  let s₀ : Sig ← ProbOracleComp.query (Sum.inr (Sum.inr (0 : Target)))
  let h₀ : Target ← ProbOracleComp.query (Sum.inr (Sum.inl (d₀, m₀)))
  let h₁ : Target ← ProbOracleComp.query (Sum.inr (Sum.inl (d₀, m₁)))
  let pf₀ ← ProbOracleComp.sample (proveUnbound (pk, h₀) (-h₀) s₀ rand₀)
  let pf₁ ← ProbOracleComp.sample (proveUnbound (pk, h₁) (-h₁) s₀ rand₀)
  return [(m₀, ⟨pf₀, rand₀⟩), (m₁, ⟨pf₁, rand₀⟩)]

/-- **Necessity of prefix binding (`r` committed in `vole_gen_digest` before `h`):** if `cp`
admits a prover `proveUnbound` that produces verifying proofs with digest `some d₀` for any
`(r, s)` satisfying `sig.verify pk (h + r) s = true` (without binding `r` to `d₀`), then assuming
`sig.Correct`, `pomfritUnboundRAblationAdv` wins `2`-for-`1` OMUF (`budget = 1`) with probability
**1** using a single blind-signing query. -/
theorem pomfrit_ablation_unboundR_omuf_eq_one
    [DecidableEq VoleQ] [Fintype VoleR] [Nonempty VoleR]
    [DecidableEq Digest] [DecidableEq Msg] [Fintype Target] [Nonempty Target]
    (cp : DelayedCP PK Target Sig Digest Binder Refresher Proof)
    (sig : Signature.Scheme PK SK Target Sig) (hSig : sig.Correct)
    (hRef : Refresher → Binder) (d₀ : Digest) (rand₀ : Refresher)
    {m₀ m₁ : Msg} (hne : m₀ ≠ m₁)
    (proveUnbound : PK × Target → Target → Sig → Refresher → ProbComp Proof)
    (hUnbound : ∀ pk h r s pf,
      sig.verify pk (h + r) s = true →
      pf ∈ (proveUnbound (pk, h) r s rand₀).eval.support →
      cp.proofDigest (hRef rand₀) pf = some d₀ ∧
        cp.verify (pk, h) (hRef rand₀) rand₀ pf = true) :
    Experiment.succProbability
      (pomfritOmufExperiment cp sig hRef 1
        (pomfritUnboundRAblationAdv (VoleQ := VoleQ) (VoleR := VoleR)
          d₀ rand₀ m₀ m₁ proveUnbound)) = 1 := by
  have heval : (pomfritOmufExperiment cp sig hRef 1
      (pomfritUnboundRAblationAdv (VoleQ := VoleQ) (VoleR := VoleR)
        d₀ rand₀ m₀ m₁ proveUnbound)).eval = PMF.pure true := by
    simp only [pomfritOmufExperiment, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkp => ?_
    rw [ProbOracleComp.eval_runState]
    dsimp only [pomfritUnboundRAblationAdv]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      pomfritOmufOracle, roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₀ hs₀ => ?_
    have hsig0 : sig.verify pk 0 s₀ = true := hSig (pk, sk) hkp 0 s₀ hs₀
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
    have hneKey : (d₀, m₁) ≠ (d₀, m₀) := fun h => hne (Prod.mk.inj h).2.symm
    simp only [List.lookup_cons, beq_false_of_ne hneKey, List.lookup_nil, ProbComp.eval_uniform,
      pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf₀ hpf₀ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf₁ hpf₁ => ?_
    obtain ⟨hd₀, hv₀⟩ := hUnbound pk h₀ (-h₀) s₀ pf₀
      (by simpa only [add_neg_cancel] using hsig0) hpf₀
    obtain ⟨hd₁, hv₁⟩ := hUnbound pk h₁ (-h₁) s₀ pf₁
      (by simpa only [add_neg_cancel] using hsig0) hpf₁
    have hneKey' : (d₀, m₀) ≠ (d₀, m₁) := hneKey.symm
    simp only [verifyClaimsWithRO, roLookupInsertSnap, hd₀, hd₁,
      List.lookup_cons, beq_false_of_ne hneKey', beq_self_eq_true,
      hv₀, hv₁, Bool.and_self, pmf_norm, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil, hne,
      not_false_eq_true, le_refl, true_and, decide_true, Bool.and_true]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end OMUF

/-! ### Checked non-vacuity, boundary, and ablation witnesses -/

/-- Non-vacuity and negative witnesses covering `pomfrit_ablation_unboundR_omuf_eq_one`,
`pomfrit_omuf_succProbability_le`, `pomfritExtractFailExperiment`, and
`pomfritPrefixBindFailExperiment` (including an online `H_vole`-log prefix extractor that recovers
a larger `r` from a smaller `Unit` digest via the `H_vole` transcript). -/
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
    let advUnbound : PomfritOmufAdversary Unit (ZMod 2) Unit Unit Bool (ZMod 2) (ZMod 2)
        (ZMod 2 × ZMod 2) Unit :=
      pomfritUnboundRAblationAdv () () false true fun _ r s _ => pure (r, s)
    let onlinePref : List (ZMod 2 × Unit) → Unit → Option (ZMod 2) :=
      fun voleTbl _ => voleTbl.head?.map Prod.fst
    let goodExt : List (ZMod 2 × Unit) → Unit × ZMod 2 → Unit → Unit → ZMod 2 × ZMod 2 →
        Option (ZMod 2 × ZMod 2) :=
      fun _ _ _ _ rs => some rs
    let badExt : List (ZMod 2 × Unit) → Unit × ZMod 2 → Unit → Unit → ZMod 2 × ZMod 2 →
        Option (ZMod 2 × ZMod 2) :=
      fun _ _ _ _ _ => none
    cp.Complete sig ∧
      Experiment.succProbability (pomfritOmufExperiment cp sig (fun _ => ()) 1 advUnbound) = 1 ∧
      Experiment.succProbability
        (pomfritExtractFailExperiment cp sig (fun _ => ()) badExt advUnbound) = 1 ∧
      Experiment.succProbability
        (pomfritPrefixBindFailExperiment cp sig (fun _ => ()) onlinePref goodExt advUnbound) = 1 ∧
      Experiment.succProbability (pomfritOmufExperiment cp sig (fun _ => ()) 1 advUnbound) ≤
        Experiment.succProbability
          (Signature.oneMoreExperiment sig
            (fun _ => ProbComp.uniform (Fin (2 + 1 + 1) → ZMod 2)) 1
            (pomfritToOneMore cp (fun _ => ()) onlinePref goodExt 2 1 advUnbound)) +
        Experiment.succProbability
          (pomfritExtractFailExperiment cp sig (fun _ => ()) goodExt advUnbound) +
        Experiment.succProbability
          (pomfritPrefixBindFailExperiment cp sig (fun _ => ()) onlinePref goodExt advUnbound) := by
  intro sig cp advUnbound onlinePref goodExt badExt
  have hSig : sig.Correct := fun _ _ _ _ hs => by
    supp_cases hs [sig]
    exact decide_eq_true rfl
  have hComp : cp.Complete sig := fun _ _ _ _ _ _ _ _ _ _ hv hpf => by
    supp_cases hpf [cp]
    exact ⟨rfl, hv⟩
  have hRO : ∀ pk sk, (pk, sk) ∈ sig.keyGen.eval.support → IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery (ZMod 2) Unit Bool (ZMod 2) =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0))
      (advUnbound pk) 2 := fun _ _ _ => by
    dsimp only [advUnbound, pomfritUnboundRAblationAdv]
    let spec := pomfritOmufReply (VoleQ := ZMod 2) (Digest := Unit) (Msg := Bool)
      Unit (ZMod 2) (ZMod 2)
    let cost : ℕ ⊕ PomfritOmufQuery (ZMod 2) Unit Bool (ZMod 2) → ℕ :=
      Sum.elim (fun _ => 0) (fun q =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0)
    have h0 : ∀ (h₀ h₁ s₀ : ZMod 2), IsCostBounded cost
        (ProbOracleComp.sample (spec := spec) (pure (-h₀, s₀)) >>= fun pf₀ =>
          ProbOracleComp.sample (spec := spec) (pure (-h₁, s₀)) >>= fun pf₁ =>
            pure [(false, PomfritSig.mk pf₀ ()), (true, PomfritSig.mk pf₁ ())]) 0 := fun _ _ _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    have h1 : ∀ (h₀ s₀ : ZMod 2), IsCostBounded cost
        (ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inl ((), true))) >>= fun h₁ =>
          ProbOracleComp.sample (spec := spec) (pure (-h₀, s₀)) >>= fun pf₀ =>
            ProbOracleComp.sample (spec := spec) (pure (-h₁, s₀)) >>= fun pf₁ =>
              pure [(false, PomfritSig.mk pf₀ ()), (true, PomfritSig.mk pf₁ ())]) 1 := by
      intro h₀ s₀
      refine IsCostBounded.mono ?_
        (by decide : 0 + cost (Sum.inr (Sum.inr (Sum.inl ((), true)))) ≤ 1)
      exact IsCostBounded.liftBind (Sum.inr (Sum.inr (Sum.inl ((), true)))) _ 0
        (fun h₁ => h0 h₀ h₁ s₀)
    have h2 : ∀ (s₀ : ZMod 2), IsCostBounded cost
        (ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inl ((), false))) >>= fun h₀ =>
          ProbOracleComp.query (spec := spec) (Sum.inr (Sum.inl ((), true))) >>= fun h₁ =>
            ProbOracleComp.sample (spec := spec) (pure (-h₀, s₀)) >>= fun pf₀ =>
              ProbOracleComp.sample (spec := spec) (pure (-h₁, s₀)) >>= fun pf₁ =>
                pure [(false, PomfritSig.mk pf₀ ()), (true, PomfritSig.mk pf₁ ())]) 2 := by
      intro s₀
      refine IsCostBounded.mono ?_
        (by decide : 1 + cost (Sum.inr (Sum.inr (Sum.inl ((), false)))) ≤ 2)
      exact IsCostBounded.liftBind (Sum.inr (Sum.inr (Sum.inl ((), false)))) _ 1
        (fun h₀ => h1 h₀ s₀)
    refine IsCostBounded.mono ?_
      (by decide : 2 + cost (Sum.inr (Sum.inr (Sum.inr (0 : ZMod 2)))) ≤ 2)
    exact IsCostBounded.liftBind (Sum.inr (Sum.inr (Sum.inr (0 : ZMod 2)))) _ 2 h2
  have hExt1 : Experiment.succProbability
      (pomfritExtractFailExperiment cp sig (fun _ => ()) badExt advUnbound) = 1 := by
    have hev : (pomfritExtractFailExperiment cp sig (fun _ => ()) badExt advUnbound).eval =
        PMF.pure true := by
      simp only [pomfritExtractFailExperiment, sig, cp, badExt, advUnbound,
        pomfritUnboundRAblationAdv, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
        pomfritOmufOracle, roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      have hne1 : (((), true) == ((), false)) = false := by decide
      have hne2 : (((), false) == ((), true)) = false := by decide
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.lookup_cons, hne2,
        beq_self_eq_true, add_neg_cancel, decide_true, pmf_norm, List.any_cons, Bool.true_and,
        Bool.true_or]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  have hBind1 : Experiment.succProbability
      (pomfritPrefixBindFailExperiment cp sig (fun _ => ()) onlinePref goodExt advUnbound) = 1 := by
    have hev : (pomfritPrefixBindFailExperiment cp sig (fun _ => ())
        onlinePref goodExt advUnbound).eval = PMF.pure true := by
      simp only [pomfritPrefixBindFailExperiment, sig, cp, onlinePref, goodExt, advUnbound,
        pomfritUnboundRAblationAdv, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
        pomfritOmufOracle, roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      have hne1 : (((), true) == ((), false)) = false := by decide
      have hne2 : (((), false) == ((), true)) = false := by decide
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.lookup_cons, hne2,
        beq_self_eq_true, add_neg_cancel, decide_true, pmf_norm, List.any_cons, List.head?_nil,
        Option.map_none, ne_eq, reduceCtorEq, not_false_eq_true, Bool.true_and, Bool.true_or]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  refine ⟨hComp,
    pomfrit_ablation_unboundR_omuf_eq_one cp sig hSig (fun _ => ()) () ()
      Bool.false_ne_true (fun _ r s _ => pure (r, s)) (fun _ _ _ _ _ hv hpf => by
        supp_cases hpf
        exact ⟨rfl, hv⟩),
    hExt1, hBind1,
    pomfrit_omuf_succProbability_le cp sig (fun _ => ()) onlinePref goodExt 2 1 advUnbound
      (fun pk sk hkp => by
        convert hRO pk sk hkp using 1
        funext x
        cases x with
        | inl _ => rfl
        | inr q => cases q with | inl _ => rfl | inr q' => cases q' <;> rfl)⟩

end Cslib.Crypto.AnonymousToken.PoMFRIT
