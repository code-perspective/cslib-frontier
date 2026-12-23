/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.MultiKey
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Multishow One-More Unforgeability (`IHAT-OMUF`) for Commit-and-Prove IHAT

Concrete finite-query reduction of `IHAT.omufExperiment (commitProveIHAT cfg) N A` across `N`
honest Anchors to single-key signature unforgeability (`Signature.Scheme.eufCmaExperiment` with
exact loss factor `N`), tag collision resistance (`ihatTagCollisionExperiment`), commitment
binding (`Commitment.Scheme.bindingExperiment`), and straight-line issuance/redemption proof
extraction (`multiExtractFailExperiment`).

Supports both proof-bearing issuance (`proofFreeIssue = false`, where `ihatTagCollisionExperiment`
vanishes identically when `tag` is injective in `c`) and proof-free tagged issuance
(`proofFreeIssue = true`, where the issuance-extraction term vanishes), as well as `N = 0` and
duplicate honest Anchor public keys `pks k₁ = pks k₂`.

## Scope

All security statements here are **original concrete, finite, query-bounded reduction lemmas**
over `ProbComp` and `ProbOracleComp`, parameterized by explicit straight-line extractors
`issExtract` and `redExtract` with extractor-independent extraction-failure adversaries on the
right-hand side. No asymptotic PPT runtime certificates are claimed (tracked under `#7068`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.IhatIssueRecord`: logged accepted issuance query in an
  `IHAT-OMUF` execution.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatTagDistinct`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatTagCollisionExperiment`: mode-appropriate tag
  collision game for proof-bearing and proof-free issuance.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSignHandler`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runIhatOmufTranscript`: stateful issuance-logging
  handler and local transcript sampler.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufMultiKeyForger`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSingleKeyForger`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufTagCollider`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufComBinder`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufIssueExtractAdv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufRedeemExtractAdv`: explicit OMUF reduction
  adversaries.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmuf_pigeonhole_le`: pure deterministic multishow
  pigeonhole core handling `N = 0`, duplicate Anchor public keys, and both issuance modes.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSingleKeyForger_queryBound`: exact signing
  query-budget preservation for `ihatOmufSingleKeyForger`.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_omufExperiment_succProbability_le`:
  concrete `N`-factor reduction of `IHAT.omufExperiment` to single-key EUF-CMA, tag collision,
  commitment binding, and multi-proof extraction failure.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatTagCollisionExperiment_eq_zero_of_com_inj`:
  vanishing of `ihatTagCollisionExperiment` in proof-bearing mode when `tag` is injective in `c`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Security / Multishow One-More Unforgeability (`IHAT-OMUF`).
* [*vole-mole*][VoleMole2026], Proof-bearing and proof-free tagged IHAT issuance modes.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Signature (MultiKeySignQuery MultiKeyForgery MultiKeyForger
  singleKeyOfMultiKeyForger)
open scoped ENNReal NNReal

section OMUF

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Logged accepted issuance query in an `IHAT-OMUF` execution against `N` honest Anchors. -/
structure IhatIssueRecord (C : IhatCarriers) (N : ℕ) where
  /-- Honest Anchor slot that signed the request. -/
  anchor : Fin N
  /-- Issuance context passed to `issueResp`. -/
  ctxIss : C.Context
  /-- Submitted commitment `c`. -/
  c : C.Com
  /-- Fresh Anchor-sampled signing salt `salt`. -/
  salt : C.Salt
  /-- Accepted issuance proof. -/
  proof : C.IssueProof

/-- Mode-appropriate tag-collision distinction predicate:
* `proofFreeIssue = false` (proof-bearing issuance): `c₁ ≠ c₂` only.
* `proofFreeIssue = true` (proof-free salted tagged issuance): full `(c₁, salt₁, ctx₁) ≠
  (c₂, salt₂, ctx₂)`. -/
@[expose] def ihatTagDistinct [DecidableEq C.Com] [DecidableEq C.Salt] [DecidableEq C.Context]
    (proofFreeIssue : Bool) (p₁ p₂ : IhatTagTuple C.Com C.Salt C.Context) : Bool :=
  if proofFreeIssue then decide (p₁ ≠ p₂) else decide (p₁.c ≠ p₂.c)

/-- Tag-collision experiment for IHAT (identically `0` when `proofFreeIssue = false` and
`tag c _ _ = c`). -/
@[expose] def ihatTagCollisionExperiment [DecidableEq C.Com] [DecidableEq C.Salt]
    [DecidableEq C.Context] [DecidableEq C.Target] (cfg : IhatConfig C)
    (B : ProbComp (Option (IhatTagTuple C.Com C.Salt C.Context ×
      IhatTagTuple C.Com C.Salt C.Context))) :
    Experiment := do
  match ← B with
  | none => return false
  | some (p₁, p₂) =>
    return ihatTagDistinct cfg.proofFreeIssue p₁ p₂ &&
      decide (cfg.mint.tag p₁.c p₁.salt p₁.ctxIss = cfg.mint.tag p₂.c p₂.salt p₂.ctxIss)

private lemma omufState_budgetOn_eq_card_filter [DecidableEq C.Context]
    {N : ℕ} (pks : Fin N → C.PK) (anchors : List C.PK) (ctxIss : C.Context)
    (issLog : List (IhatIssueRecord C N)) :
    (IHAT.OmufState.mk (T := ihatTypes C)
        (issLog.map fun e => (e.anchor, e.ctxIss))).budgetOn pks anchors ctxIss =
      (Finset.univ.filter fun a : Fin issLog.length =>
        pks issLog[a].anchor ∈ anchors ∧ issLog[a].ctxIss = ctxIss).card := by
  dsimp only [IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount]
  rw [← List.sum_toFinset _ ((List.nodup_finRange N).filter _),
    show ((List.finRange N).filter fun k => decide (pks k ∈ anchors)).toFinset =
      Finset.univ.filter fun k : Fin N => pks k ∈ anchors from Finset.ext fun k => by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
          true_and, Finset.mem_filter, Finset.mem_univ],
    Finset.card_eq_sum_card_fiberwise (f := fun a : Fin issLog.length => issLog[a].anchor)
      (t := Finset.univ.filter fun k : Fin N => pks k ∈ anchors)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_card_filter_getElem]
  refine congrArg Finset.card (Finset.ext fun a => ?_)
  simp only [Function.comp_apply, beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ (Finset.mem_filter.mp hk).2, h2⟩, h1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- **Pure deterministic multishow OMUF pigeonhole core** (handles duplicate honest Anchor public
keys `pks k₁ = pks k₂` with zero injectivity hypothesis, and both proof-bearing and proof-free
modes): if all `m` redemptions satisfy `IhatRedeemRel` with pairwise-distinct nullifiers under
honest `out.anchors`, all issuances satisfy `IhatIssueRel`, no unsigned target verifies under any
matching honest Anchor, no `ihatTagDistinct` tag collision occurs, and `com` is message-binding on
the extracted openings, then `m ≤ out.maxShows * budgetOn`. -/
theorem ihatOmuf_pigeonhole_le [DecidableEq C.Context] [DecidableEq C.Com] [DecidableEq C.Salt]
    (cfg : IhatConfig C) {N : ℕ} (pks : Fin N → C.PK)
    (issLog : List (IhatIssueRecord C N))
    (issWits : Fin issLog.length → IhatIssueWit C.NfKey C.Opening)
    (out : IHAT.OmufOutput (ihatTypes C))
    (redWits : Fin out.redemptions.length → IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig)
    (hNodupNf : (out.redemptions.map fun r => r.req.nf).Nodup)
    (hIssRel : ∀ a, IhatIssueRel cfg.proofFreeIssue cfg.mint.com
      ⟨issLog[a].ctxIss, issLog[a].c⟩ (issWits a))
    (hRedRel : ∀ j, IhatRedeemRel cfg.maxShowsCap cfg.maxAnchorsCap cfg.deriveNf
      cfg.mint.com cfg.mint.tag cfg.mint.sig
      (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal) out.redemptions[j].req.nf)
      (redWits j))
    (hNoForge : ∀ j, ∃ a : Fin issLog.length,
      pks issLog[a].anchor = out.anchors[(redWits j).anchorIdx]'(hRedRel j).anchorIdx_lt ∧
      cfg.mint.tag issLog[a].c issLog[a].salt issLog[a].ctxIss =
        cfg.mint.tag (cfg.mint.com.eval ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r)
          (redWits j).salt out.ctxIss)
    (hNoTagColl : ∀ (a : Fin issLog.length) (j : Fin out.redemptions.length),
      let cj := cfg.mint.com.eval ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r
      cfg.mint.tag issLog[a].c issLog[a].salt issLog[a].ctxIss =
          cfg.mint.tag cj (redWits j).salt out.ctxIss →
        ihatTagDistinct cfg.proofFreeIssue ⟨issLog[a].c, issLog[a].salt, issLog[a].ctxIss⟩
          ⟨cj, (redWits j).salt, out.ctxIss⟩ = false)
    (hComBind :
      let redOpens : List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
        List.ofFn fun j => ⟨⟨(redWits j).nfKey, out.ctxIss⟩, (redWits j).r⟩
      let issOpens : List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
        if cfg.proofFreeIssue then []
        else List.ofFn fun a => ⟨⟨(issWits a).nfKey, issLog[a].ctxIss⟩, (issWits a).r⟩
      ∀ x ∈ issOpens ++ redOpens, ∀ y ∈ issOpens ++ redOpens,
        cfg.mint.com.eval x.msg x.opening = cfg.mint.com.eval y.msg y.opening → x.msg = y.msg) :
    out.redemptions.length ≤
      out.maxShows *
        (IHAT.OmufState.mk (T := ihatTypes C)
          (issLog.map fun e => (e.anchor, e.ctxIss))).budgetOn pks out.anchors out.ctxIss := by
  let S : Finset (Fin issLog.length) :=
    Finset.univ.filter fun a => pks issLog[a].anchor ∈ out.anchors ∧ issLog[a].ctxIss = out.ctxIss
  let cOf (j : Fin out.redemptions.length) : C.Com :=
    cfg.mint.com.eval ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r
  let aOf (j : Fin out.redemptions.length) : Fin issLog.length := Classical.choose (hNoForge j)
  have hMatch (j : Fin out.redemptions.length) :
      issLog[aOf j].c = cOf j ∧ issLog[aOf j].ctxIss = out.ctxIss := by
    have hnt := hNoTagColl (aOf j) j (Classical.choose_spec (hNoForge j)).2
    cases hpf : cfg.proofFreeIssue with
    | true =>
      simp only [ihatTagDistinct, hpf, ↓reduceIte, decide_eq_false_iff_not, not_not,
        IhatTagTuple.mk.injEq] at hnt
      exact ⟨hnt.1, hnt.2.2⟩
    | false =>
      simp only [ihatTagDistinct, hpf, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
        not_not] at hnt
      have hiss : cfg.mint.com.eval ⟨(issWits (aOf j)).nfKey, issLog[aOf j].ctxIss⟩
          (issWits (aOf j)).r = issLog[aOf j].c := by
        simpa only [IhatIssueRel, hpf, Bool.false_eq_true, ↓reduceIte] using hIssRel (aOf j)
      have hmsg := hComBind ⟨⟨(issWits (aOf j)).nfKey, issLog[aOf j].ctxIss⟩, (issWits (aOf j)).r⟩
        (List.mem_append_left _ (by
          simpa only [hpf, Bool.false_eq_true, ↓reduceIte] using List.mem_ofFn.mpr ⟨aOf j, rfl⟩))
        ⟨⟨(redWits j).nfKey, out.ctxIss⟩, (redWits j).r⟩
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) (hiss.trans hnt)
      exact ⟨hnt, congrArg IhatComMsg.ctxIss hmsg⟩
  have haMem (j : Fin out.redemptions.length) : aOf j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Classical.choose_spec (hNoForge j)).1 ▸
      List.getElem_mem (hRedRel j).anchorIdx_lt, (hMatch j).2⟩
  let f : Fin out.redemptions.length → {a // a ∈ S} × Fin out.maxShows :=
    fun j => (⟨aOf j, haMem j⟩, ⟨(redWits j).showIndex, (hRedRel j).showIndex_lt⟩)
  have hinj : Function.Injective f := fun j₁ j₂ heq => by
    have ha : aOf j₁ = aOf j₂ := congrArg (fun p => p.1.val) heq
    have hshow : (redWits j₁).showIndex = (redWits j₂).showIndex := congrArg (fun p => p.2.val) heq
    have hmsg := hComBind ⟨⟨(redWits j₁).nfKey, out.ctxIss⟩, (redWits j₁).r⟩
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j₁, rfl⟩))
      ⟨⟨(redWits j₂).nfKey, out.ctxIss⟩, (redWits j₂).r⟩
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j₂, rfl⟩))
      ((hMatch j₁).1.symm.trans ((congrArg (fun a => issLog[a].c) ha).trans (hMatch j₂).1))
    let nfs := out.redemptions.map fun r => r.req.nf
    have hlen : nfs.length = out.redemptions.length := List.length_map _
    have hnf : nfs[j₁.val]'(hlen.symm ▸ j₁.isLt) = nfs[j₂.val]'(hlen.symm ▸ j₂.isLt) := by
      simp only [nfs, List.getElem_map]
      exact ((hRedRel j₁).nf_eq.symm.trans (congrArg₂ (fun k s => cfg.deriveNf k out.ctxRed s)
        (congrArg IhatComMsg.nfKey hmsg) hshow)).trans (hRedRel j₂).nf_eq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodupNf).mp hnf)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, mul_comm S.card] at hcard
  rwa [omufState_budgetOn_eq_card_filter]

/-- Stateful `IHAT-OMUF` handler forwarding accepted issuance queries to the `N`-key signing oracle
while sampling fresh per-signature salt and recording `List (IhatIssueRecord C N)`. -/
@[expose] def ihatOmufSignHandler (cfg : IhatConfig C) (N : ℕ)
    (q : IHAT.OmufQuery (ihatTypes C) N) :
    StateT (List (IhatIssueRecord C N))
      (ProbOracleComp (fun _ : MultiKeySignQuery N C.Target => C.Sig))
      (Option (IhatIssueResponse C.Salt C.Sig)) := fun log =>
  if !cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof then
    pure (none, log)
  else do
    let salt ← ProbOracleComp.sample cfg.mint.saltSample
    let σ ← ProbOracleComp.query ⟨q.anchor, cfg.mint.tag q.req.c salt q.ctxIss⟩
    return (some ⟨salt, σ⟩, ⟨q.anchor, q.ctxIss, q.req.c, salt, q.req.proof⟩ :: log)

/-- Run an `IHAT-OMUF` adversary locally with `N` freshly generated key pairs. -/
@[expose] def runIhatOmufTranscript (cfg : IhatConfig C) (N : ℕ)
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    ProbComp ((Fin N → C.PK) × IHAT.OmufOutput (ihatTypes C) × List (IhatIssueRecord C N)) := do
  let keys ← OracleComp.replicateFin N cfg.mint.sig.keyGen
  let pks : Fin N → C.PK := fun k => (keys k).1
  let (out, log) ← ((ProbOracleComp.simulateState (ihatOmufSignHandler cfg N) (A pks)).run []).run
    (fun q => cfg.mint.sig.sign (keys q.slot).2 q.msg)
  return (pks, out, log)

/-- Explicit `(n + 1)`-key EUF-CMA forger for `IHAT-OMUF` (does NOT depend on `issExtract`).
Handles duplicate honest public keys `pks k₁ = pks k₂` by checking whether any slot `e.anchor`
with `pks e.anchor = pk_j` signed `tgt_j`. -/
@[expose] def ihatOmufMultiKeyForger [DecidableEq C.Nullifier] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) (n + 1)) :
    MultiKeyForger (n + 1) C.PK C.Target C.Sig := fun pks => do
  let (out, log) ← (ProbOracleComp.simulateState (ihatOmufSignHandler cfg (n + 1)) (A pks)).run []
  let found? := out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    match redExtract stmt r.req.proof with
    | none => none
    | some w =>
      if !checkIhatRedeemRel cfg.maxShowsCap cfg.maxAnchorsCap cfg.deriveNf
            cfg.mint.com cfg.mint.tag cfg.mint.sig stmt w then none
      else match out.anchors[w.anchorIdx]? with
      | none => none
      | some pkJ =>
        let tgt := cfg.mint.tag (cfg.mint.com.eval ⟨w.nfKey, out.ctxIss⟩ w.r) w.salt out.ctxIss
        let alreadySigned := log.any fun e =>
          decide (pks e.anchor = pkJ ∧ cfg.mint.tag e.c e.salt e.ctxIss = tgt)
        if alreadySigned then none
        else ((List.finRange (n + 1)).find? fun k => decide (pks k = pkJ)).map
          fun k => (⟨k, tgt, w.sig⟩ : MultiKeyForgery (n + 1) C.Target C.Sig)
  return found?.getD ⟨0, default, default⟩

/-- Explicit single-key EUF-CMA forger for `IHAT-OMUF` across `N` honest Anchors (handles `N = 0`
trivially with zero queries; delegates `N = n + 1` to `singleKeyOfMultiKeyForger`). -/
@[expose] def ihatOmufSingleKeyForger [DecidableEq C.Nullifier] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : IhatConfig C) (N : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    Signature.Forger C.PK C.Target C.Sig :=
  match N with
  | 0 => fun _ => pure (default, default)
  | n + 1 => singleKeyOfMultiKeyForger cfg.mint.sig n (ihatOmufMultiKeyForger cfg n redExtract A)

/-- `ihatOmufSingleKeyForger` makes at most `q` signing queries for any `q`-query OMUF adversary. -/
theorem ihatOmufSingleKeyForger_queryBound [DecidableEq C.Nullifier] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : IhatConfig C) (N : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) {q : ℕ}
    (hA : ∀ pks, (A pks).IsQueryBounded q) (pk : C.PK) :
    (ihatOmufSingleKeyForger cfg N redExtract A pk).IsQueryBounded q := by
  cases N with
  | zero => exact .pure _ q
  | succ n =>
    refine Signature.singleKeyOfMultiKeyForger_queryBound cfg.mint.sig n _ (fun pks => ?_) pk
    dsimp only [ihatOmufMultiKeyForger]
    have hsim := ProbOracleComp.simulateState_isQueryBounded (ihatOmufSignHandler cfg (n + 1))
      (k := 1) (fun qry log => by
        unfold ihatOmufSignHandler
        split_ifs
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind_pure)
      (hA pks) []
    rw [Nat.one_mul] at hsim
    exact hsim.bind_pure

/-- Explicit tag-collision reduction for `IHAT-OMUF` (independent of `issExtract`). -/
@[expose] def ihatOmufTagCollider [DecidableEq C.Context] [DecidableEq C.Salt]
    [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : IhatConfig C) (N : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    ProbComp (Option (IhatTagTuple C.Com C.Salt C.Context ×
      IhatTagTuple C.Com C.Salt C.Context)) := do
  let (_, out, log) ← runIhatOmufTranscript cfg N A
  return out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    match redExtract stmt r.req.proof with
    | none => none
    | some w =>
      let p₂ : IhatTagTuple C.Com C.Salt C.Context :=
        ⟨cfg.mint.com.eval ⟨w.nfKey, out.ctxIss⟩ w.r, w.salt, out.ctxIss⟩
      (log.find? fun e =>
        let p₁ : IhatTagTuple C.Com C.Salt C.Context := ⟨e.c, e.salt, e.ctxIss⟩
        ihatTagDistinct cfg.proofFreeIssue p₁ p₂ &&
          decide (cfg.mint.tag p₁.c p₁.salt p₁.ctxIss = cfg.mint.tag p₂.c p₂.salt p₂.ctxIss)).map
        fun e => (⟨e.c, e.salt, e.ctxIss⟩, p₂)

/-- Explicit `Commitment.Scheme.bindingExperiment` reduction for `IHAT-OMUF`. -/
@[expose] def ihatOmufComBinder [DecidableEq C.Context] [DecidableEq C.NfKey]
    [DecidableEq C.Com]
    (cfg : IhatConfig C) (N : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    Unit → ProbComp (Commitment.BindingCollision
      (IhatComMsg C.NfKey C.Context) C.Com C.Opening) := fun _ => do
  let (_, out, log) ← runIhatOmufTranscript cfg N A
  let issOpens : List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
    if cfg.proofFreeIssue then []
    else log.filterMap fun e =>
      (issExtract ⟨e.ctxIss, e.c⟩ e.proof).map fun iw => ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩
  let redOpens : List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
    out.redemptions.filterMap fun r =>
      (redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof).map
        fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩
  match findBindingCollision cfg.mint.com.eval (issOpens ++ redOpens) with
  | some col => return col
  | none =>
    let k₀ ← cfg.nfKeyGen
    let r₀ ← cfg.mint.com.openSample
    let m₀ : IhatComMsg C.NfKey C.Context := ⟨k₀, out.ctxIss⟩
    return ⟨cfg.mint.com.eval m₀ r₀, m₀, r₀, m₀, r₀⟩

/-- Context-free `NfKey`-only binding reduction derived from `ihatOmufComBinder`: projects both
opened messages `(nfKey, ctxIss)` onto their `nfKey` component. When `cfg.proofFreeIssue = true`
and `cfg.mint.com.eval` depends only on `nfKey` (as in `vole-mole-rs` `Com(r)`),
`eval_bindingExperiment_ihatOmufNfKeyBinder_eq` proves that every binding win of
`ihatOmufComBinder` is already a genuine `nfKey` collision `nfKey₀ ≠ nfKey₁`. -/
@[expose] def ihatOmufNfKeyBinder [DecidableEq C.Context] [DecidableEq C.NfKey]
    [DecidableEq C.Com]
    (cfg : IhatConfig C) (N : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    Unit → ProbComp (Commitment.BindingCollision C.NfKey C.Com C.Opening) := fun _ =>
  (fun col => ⟨col.commitment, col.msg₀.nfKey, col.opening₀, col.msg₁.nfKey, col.opening₁⟩) <$>
    ihatOmufComBinder cfg N issExtract redExtract A ()

/-- When `cfg.proofFreeIssue = true` and `cfg.mint.com.eval` factors through a context-free
`nfCom : BlindCom C.NfKey C.Com C.Opening`, `ihatOmufComBinder`'s binding experiment has the exact
same law as `nfCom`'s `NfKey`-only binding experiment with `ihatOmufNfKeyBinder`, because every
extracted opening in `redOpens` shares `out.ctxIss` so `msg₀ ≠ msg₁ ↔ msg₀.nfKey ≠ msg₁.nfKey`. -/
theorem eval_bindingExperiment_ihatOmufNfKeyBinder_eq
    [DecidableEq C.Context] [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial C.NfKey] [Nonempty C.Context]
    (cfg : IhatConfig C) (N : ℕ)
    (hpf : cfg.proofFreeIssue = true)
    (nfCom : BlindCom C.NfKey C.Com C.Opening)
    (hfac : ∀ m r, cfg.mint.com.eval m r = nfCom.eval m.nfKey r)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder cfg N issExtract redExtract A)).eval =
      (nfCom.toCommitmentScheme.bindingExperiment
        (ihatOmufNfKeyBinder cfg N issExtract redExtract A)).eval := by
  simp only [Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
    Commitment.Scheme.isBindingCollision, ihatOmufNfKeyBinder, ihatOmufComBinder, hpf, ↓reduceIte,
    List.nil_append, pmf_norm]
  refine congrArg (ProbComp.eval (runIhatOmufTranscript cfg N A)).bind
    (funext fun ⟨pks, out, log⟩ => ?_)
  let redOpens : List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
    out.redemptions.filterMap fun r =>
      (redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof).map
        fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩
  cases hcol : findBindingCollision cfg.mint.com.eval redOpens with
  | some col =>
    obtain ⟨h0, h1, _, _, _⟩ := findBindingCollision_some hcol
    have hctx : ∀ x ∈ redOpens, x.msg.ctxIss = out.ctxIss := by
      intro x hx
      obtain ⟨r, _, hmap⟩ := List.mem_filterMap.mp hx
      cases hred : redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
          r.req.proof with
      | none => simp [hred] at hmap
      | some w =>
        simp only [hred, Option.map_some, Option.some.injEq] at hmap
        rw [← hmap]
    have hc0 := hctx _ h0
    have hc1 := hctx _ h1
    have hneq : (col.msg₀ ≠ col.msg₁) ↔ (col.msg₀.nfKey ≠ col.msg₁.nfKey) := by
      constructor
      · intro hne heq
        apply hne
        cases hm0 : col.msg₀; cases hm1 : col.msg₁
        simp only [hm0, hm1] at hc0 hc1 heq
        rw [heq, hc0, hc1]
      · intro hne heq; exact hne (congrArg IhatComMsg.nfKey heq)
    simp only [pmf_norm, hfac, decide_eq_decide.mpr hneq]
  | none =>
    simp only [pmf_norm, ne_eq, not_true_eq_false, decide_false, Bool.false_and]

/-- Extractor-independent issuance-proof extraction-failure adversary for `IHAT-OMUF`. -/
@[expose] def ihatOmufIssueExtractAdv (cfg : IhatConfig C) (N : ℕ)
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    ProbComp (List (IhatIssueStmt C.Context C.Com × C.IssueProof)) := do
  let (_, _, log) ← runIhatOmufTranscript cfg N A
  return log.map fun e => (⟨e.ctxIss, e.c⟩, e.proof)

/-- Extractor-independent redemption-proof extraction-failure adversary for `IHAT-OMUF`. -/
@[expose] def ihatOmufRedeemExtractAdv (cfg : IhatConfig C) (N : ℕ)
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    ProbComp (List (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof)) := do
  let (_, out, _) ← runIhatOmufTranscript cfg N A
  return out.redemptions.map fun r =>
    (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf, r.req.proof)

/-- Transcript tuple `(pks, out, log)` sampled by `runIhatOmufTranscript`. -/
abbrev OmufTr (C : IhatCarriers) (N : ℕ) : Type :=
  (Fin N → C.PK) × IHAT.OmufOutput (ihatTypes C) × List (IhatIssueRecord C N)

private def omufSignQueries {N : ℕ} (cfg : IhatConfig C)
    (log : List (IhatIssueRecord C N)) : List (MultiKeySignQuery N C.Target) :=
  (log.map fun e =>
    (⟨e.anchor, cfg.mint.tag e.c e.salt e.ctxIss⟩ : MultiKeySignQuery N C.Target)).reverse

private def omufFindForge [DecidableEq C.Nullifier] [DecidableEq C.Target]
    (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (pks : Fin (n + 1) → C.PK) (out : IHAT.OmufOutput (ihatTypes C))
    (log : List (IhatIssueRecord C (n + 1))) :
    Option (MultiKeyForgery (n + 1) C.Target C.Sig) :=
  out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    match redExtract stmt r.req.proof with
    | none => none
    | some w =>
      if !checkIhatRedeemRel cfg.maxShowsCap cfg.maxAnchorsCap cfg.deriveNf
            cfg.mint.com cfg.mint.tag cfg.mint.sig stmt w then none
      else match out.anchors[w.anchorIdx]? with
      | none => none
      | some pkJ =>
        let tgt := cfg.mint.tag (cfg.mint.com.eval ⟨w.nfKey, out.ctxIss⟩ w.r) w.salt out.ctxIss
        let alreadySigned := log.any fun e =>
          decide (pks e.anchor = pkJ ∧ cfg.mint.tag e.c e.salt e.ctxIss = tgt)
        if alreadySigned then none
        else ((List.finRange (n + 1)).find? fun k => decide (pks k = pkJ)).map
          fun k => (⟨k, tgt, w.sig⟩ : MultiKeyForgery (n + 1) C.Target C.Sig)

private def omufFindTagColl [DecidableEq C.Context] [DecidableEq C.Salt]
    [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : IhatConfig C) {N : ℕ}
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (out : IHAT.OmufOutput (ihatTypes C)) (log : List (IhatIssueRecord C N)) :
    Option (IhatTagTuple C.Com C.Salt C.Context × IhatTagTuple C.Com C.Salt C.Context) :=
  out.redemptions.findSome? fun r =>
    match redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof with
    | none => none
    | some w =>
      let p₂ : IhatTagTuple C.Com C.Salt C.Context :=
        ⟨cfg.mint.com.eval ⟨w.nfKey, out.ctxIss⟩ w.r, w.salt, out.ctxIss⟩
      (log.find? fun e =>
        let p₁ : IhatTagTuple C.Com C.Salt C.Context := ⟨e.c, e.salt, e.ctxIss⟩
        ihatTagDistinct cfg.proofFreeIssue p₁ p₂ &&
          decide (cfg.mint.tag p₁.c p₁.salt p₁.ctxIss = cfg.mint.tag p₂.c p₂.salt p₂.ctxIss)).map
        fun e => (⟨e.c, e.salt, e.ctxIss⟩, p₂)

/-- Committed `(msg, opening)` pairs extracted from logged issuance and output redemption proofs. -/
@[expose] def omufOpenedMsgs (cfg : IhatConfig C) {N : ℕ}
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (out : IHAT.OmufOutput (ihatTypes C)) (log : List (IhatIssueRecord C N)) :
    List (OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening) :=
  (if cfg.proofFreeIssue then [] else log.filterMap fun e =>
    (issExtract ⟨e.ctxIss, e.c⟩ e.proof).map fun iw => ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩) ++
  out.redemptions.filterMap fun r =>
    (redExtract (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof).map
      fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩

/-- Transcript predicate checking whether `IHAT.omufAccept` succeeds on `(pks, out, log)`. -/
@[expose] def omufEvAcc [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} : OmufTr C N → Bool
  | (pks, out, log) =>
    IHAT.omufAccept (commitProveIHAT cfg) pks ⟨log.map fun e => (e.anchor, e.ctxIss)⟩ out

private def omufEvForge [DecidableEq C.Nullifier] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig] (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig)) :
    OmufTr C (n + 1) → Bool
  | (pks, out, log) =>
    let f := (omufFindForge cfg n redExtract pks out log).getD ⟨0, default, default⟩
    cfg.mint.sig.verify (pks f.slot) f.msg f.sig &&
      decide (⟨f.slot, f.msg⟩ ∉ omufSignQueries cfg log)

private def omufEvTag [DecidableEq C.Context] [DecidableEq C.Salt]
    [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : IhatConfig C) {N : ℕ}
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig)) : OmufTr C N → Bool
  | (_, out, log) =>
    match omufFindTagColl cfg redExtract out log with
    | none => false
    | some (p₁, p₂) => ihatTagDistinct cfg.proofFreeIssue p₁ p₂ &&
        decide (cfg.mint.tag p₁.c p₁.salt p₁.ctxIss = cfg.mint.tag p₂.c p₂.salt p₂.ctxIss)

/-- Transcript predicate checking whether `findBindingCollision` finds a collision among extracted
openings in `omufOpenedMsgs`. -/
@[expose] def omufEvBind [DecidableEq C.Context] [DecidableEq C.NfKey] [DecidableEq C.Com]
    (cfg : IhatConfig C) {N : ℕ}
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig)) : OmufTr C N → Bool
  | (_, out, log) =>
    (findBindingCollision cfg.mint.com.eval
      (omufOpenedMsgs cfg issExtract redExtract out log)).isSome

/-- Classical boolean check that some `(stmt, proof)` pair verifies yet fails extraction. -/
@[expose] noncomputable def omufListExtractFail {S W P : Type}
    (sys : PresentationSystem S W P) (extract : S → P → Option W) (pairs : List (S × P)) : Bool :=
  open Classical in pairs.any fun sp =>
    sys.verify sp.1 sp.2 &&
      match extract sp.1 sp.2 with | none => true | some w => !decide (sys.rel sp.1 w)

/-- Transcript predicate for issuance-proof extraction failure (identically `false` when
`cfg.proofFreeIssue = true`). -/
@[expose] noncomputable def omufEvIss (cfg : IhatConfig C) {N : ℕ}
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening)) : OmufTr C N → Bool
  | (_, _, log) =>
    if cfg.proofFreeIssue then false
    else omufListExtractFail cfg.mint.issueProof issExtract
      (log.map fun e => (⟨e.ctxIss, e.c⟩, e.proof))

/-- Transcript predicate for redemption-proof extraction failure. -/
@[expose] noncomputable def omufEvRed (cfg : IhatConfig C) {N : ℕ}
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig)) : OmufTr C N → Bool
  | (_, out, _) =>
    omufListExtractFail cfg.redeemSys redExtract
      (out.redemptions.map fun r =>
        (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf, r.req.proof))

private lemma ihatOmufSignHandler_run (cfg : IhatConfig C) (N : ℕ)
    (q : IHAT.OmufQuery (ihatTypes C) N) (log : List (IhatIssueRecord C N)) :
    (ihatOmufSignHandler cfg N q).run log =
      if !cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof then pure (none, log)
      else ProbOracleComp.sample cfg.mint.saltSample >>= fun salt =>
        ProbOracleComp.query ⟨q.anchor, cfg.mint.tag q.req.c salt q.ctxIss⟩ >>= fun σ =>
        pure (some ⟨salt, σ⟩, ⟨q.anchor, q.ctxIss, q.req.c, salt, q.req.proof⟩ :: log) := rfl

/-- Evaluates `IHAT.omufExperiment (commitProveIHAT cfg) N A` by mapping `omufEvAcc cfg` over the
logged transcript `runIhatOmufTranscript cfg N A`. -/
theorem eval_omufExperiment_eq_map_transcript [DecidableEq C.Context]
    [DecidableEq C.Nullifier] (cfg : IhatConfig C) (N : ℕ)
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (IHAT.omufExperiment (commitProveIHAT cfg) N A).eval =
      (runIhatOmufTranscript cfg N A).eval.map (omufEvAcc cfg) := by
  have hkg : (commitProveIHAT cfg).keyGen = (fun kp => ⟨kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen := rfl
  simp only [IHAT.omufExperiment, runIhatOmufTranscript, hkg, ProbComp.eval_replicateFin_map_coords,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)).bind
    (funext fun keys => ?_)
  rw [show (⟨[]⟩ : IHAT.OmufState (ihatTypes C) N) =
      ⟨([] : List (IhatIssueRecord C N)).map fun e => (e.anchor, e.ctxIss)⟩ from rfl,
    ← ProbOracleComp.runWith_map_state
      (oracle := fun q log => (((ihatOmufSignHandler cfg N q).run log).run
        fun sq => cfg.mint.sig.sign (keys sq.slot).2 sq.msg).eval)
      (oracle' := fun q st => (IHAT.omufOracle (commitProveIHAT cfg)
        (fun k => ⟨(keys k).1, (keys k).2⟩) q st).eval)
      (represent := fun log => ⟨log.map fun e => (e.anchor, e.ctxIss)⟩)
      (step := fun q log => by
        rw [ihatOmufSignHandler_run]
        dsimp only [IHAT.omufOracle, commitProveIHAT]
        cases cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
            ProbOracleComp.run_pure, List.map_cons, pmf_norm]) (A fun k => (keys k).1) []]
  simp only [omufEvAcc, pmf_norm]

private lemma mem_support_runIhatOmufTranscript_verify (cfg : IhatConfig C) (N : ℕ)
    (A : IHAT.OmufAdversary (ihatTypes C) N) {pks : Fin N → C.PK}
    {out : IHAT.OmufOutput (ihatTypes C)} {log : List (IhatIssueRecord C N)}
    (hmem : (pks, out, log) ∈ (runIhatOmufTranscript cfg N A).eval.support) :
    ∀ e ∈ log, cfg.mint.issueProof.verify ⟨e.ctxIss, e.c⟩ e.proof = true := by
  simp only [runIhatOmufTranscript, ProbOracleComp.run_simulateState] at hmem
  supp_cases hmem with ⟨keys, _, res, hres, rfl, rfl, rfl⟩
  refine ProbOracleComp.runWith_invariant _ (fun (l : List (IhatIssueRecord C N)) =>
      ∀ e ∈ l, cfg.mint.issueProof.verify ⟨e.ctxIss, e.c⟩ e.proof = true)
    (fun q l hl _ _ hstep => ?_) (A fun k => (keys k).1) [] (fun _ h => nomatch h) res.1 res.2
    (ProbOracleComp.eval_runState _ _ _ ▸ hres)
  rw [ihatOmufSignHandler_run] at hstep
  cases hv : cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof <;>
    simp only [hv, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_query] at hstep <;>
    supp_cases hstep
  · exact hl
  · exact fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hv) (hl e)

private lemma eval_multiKeyEufCma_eq_map_transcript [DecidableEq C.Nullifier]
    [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig] (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) (n + 1)) :
    (Signature.multiKeyEufCmaExperiment cfg.mint.sig (n + 1)
        (ihatOmufMultiKeyForger cfg n redExtract A)).eval =
      (runIhatOmufTranscript cfg (n + 1) A).eval.map (omufEvForge cfg n redExtract) := by
  simp only [Signature.multiKeyEufCmaExperiment, runIhatOmufTranscript, ihatOmufMultiKeyForger,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure, ProbOracleComp.runState_simulateState,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg (ProbComp.eval (OracleComp.replicateFin (n + 1) cfg.mint.sig.keyGen)).bind
    (funext fun keys => ?_)
  let pks : Fin (n + 1) → C.PK := fun k => (keys k).1
  let jointO (q : IHAT.OmufQuery (ihatTypes C) (n + 1))
      (st : List (IhatIssueRecord C (n + 1)) ×
        List (MultiKeySignQuery (n + 1) C.Target × C.Sig)) :=
    PMF.map (fun x => (x.1.1, x.1.2, x.2)) (ProbOracleComp.runWith
      (fun sq sl => PMF.map (fun r => (r, sl ++ [(sq, r)]))
        (cfg.mint.sig.sign (keys sq.slot).2 sq.msg).eval)
      ((ihatOmufSignHandler cfg (n + 1) q).run st.1) st.2)
  let trO (q : IHAT.OmufQuery (ihatTypes C) (n + 1)) (log : List (IhatIssueRecord C (n + 1))) :=
    (((ihatOmufSignHandler cfg (n + 1) q).run log).run
      fun sq => cfg.mint.sig.sign (keys sq.slot).2 sq.msg).eval
  have hinv := ProbOracleComp.runWith_invariant jointO
    (fun st => st.2.map Prod.fst = omufSignQueries cfg st.1) (fun q st hq _ _ hstep => by
      dsimp only [jointO] at hstep
      rw [ihatOmufSignHandler_run] at hstep
      cases hv : cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof <;>
        simp only [hv, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hstep <;> supp_cases hstep
      · exact hq
      · simp only [omufSignQueries, List.map_append, List.map_cons, List.map_nil,
          List.reverse_cons, hq]) (A pks) ([], []) rfl
  have hproj := ProbOracleComp.runWith_map_state (oracle := jointO) (oracle' := trO)
    Prod.fst (fun q st => by
      dsimp only [jointO, trO]
      rw [ihatOmufSignHandler_run]
      cases cfg.mint.issueProof.verify ⟨q.ctxIss, q.req.c⟩ q.req.proof <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, pmf_norm])
    (A pks) ([], [])
  change (ProbOracleComp.runWith jointO (A pks) ([], [])).map _ =
    (ProbOracleComp.runWith trO (A pks) []).map _
  rw [← hproj, PMF.map_comp]
  refine PMF.ext fun b => ?_
  simp only [PMF.map_apply, Function.comp_apply]
  refine tsum_congr fun ⟨out, log, signLog⟩ => ?_
  by_cases h0 : ProbOracleComp.runWith jointO (A pks) ([], []) (out, log, signLog) = 0
  · simp only [h0, ite_self]
  · simp only [hinv out (log, signLog) h0, omufEvForge, omufFindForge, pks]

private lemma eval_tagCollider_eq_map_transcript [DecidableEq C.Context] [DecidableEq C.Salt]
    [DecidableEq C.Com] [DecidableEq C.Target] (cfg : IhatConfig C) (N : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (ihatTagCollisionExperiment cfg (ihatOmufTagCollider cfg N redExtract A)).eval =
      (runIhatOmufTranscript cfg N A).eval.map (omufEvTag cfg redExtract) := by
  simp only [ihatTagCollisionExperiment, ihatOmufTagCollider, pmf_norm]
  rw [← PMF.bind_pure_comp]
  refine congrArg (runIhatOmufTranscript cfg N A).eval.bind (funext fun ⟨_, out, log⟩ => ?_)
  cases h : omufFindTagColl cfg redExtract out log <;>
    simp only [omufFindTagColl] at h <;>
    simp only [h, omufEvTag, omufFindTagColl, ProbComp.eval_pure, Function.comp_apply]

/-- Evaluates the commitment-binding experiment on `ihatOmufComBinder` by mapping `omufEvBind`
over `runIhatOmufTranscript`. -/
theorem eval_comBinder_eq_map_transcript [DecidableEq C.Context] [DecidableEq C.NfKey]
    [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (cfg : IhatConfig C) (N : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder cfg N issExtract redExtract A)).eval =
      (runIhatOmufTranscript cfg N A).eval.map (omufEvBind cfg issExtract redExtract) := by
  simp only [Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
    BlindCom.toCommitmentScheme, ihatOmufComBinder, pmf_norm, PMF.map]
  refine congrArg _ (funext fun ⟨_, out, log⟩ => ?_)
  cases hcol : findBindingCollision cfg.mint.com.eval
      (omufOpenedMsgs cfg issExtract redExtract out log) with
  | some col =>
    obtain ⟨_, _, hne, he0, he1⟩ := findBindingCollision_some hcol
    simp only [omufOpenedMsgs] at hcol
    simp only [hcol, omufEvBind, omufOpenedMsgs, hne, ne_eq, not_false_eq_true, decide_true,
      he0, he1, Bool.and_self, Option.isSome_some, pmf_norm]
  | none =>
    simp only [omufOpenedMsgs] at hcol
    simp only [hcol, omufEvBind, omufOpenedMsgs, ne_eq, not_true_eq_false, decide_false,
      Bool.false_and, Option.isSome_none, pmf_norm, PMF.bind_const]

/-- Evaluates the issuance-extraction failure experiment on `ihatOmufIssueExtractAdv` by
mapping `omufEvIss` over `runIhatOmufTranscript` (reducing to `PMF.pure false` in proof-free
mode). -/
theorem eval_issExtractAdv_eq_map_transcript (cfg : IhatConfig C) (N : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (if cfg.proofFreeIssue then PMF.pure false
      else (multiExtractFailExperiment cfg.mint.issueProof issExtract
        (ihatOmufIssueExtractAdv cfg N A)).eval) =
      (runIhatOmufTranscript cfg N A).eval.map (omufEvIss cfg issExtract) := by
  cases hpf : cfg.proofFreeIssue with
  | true =>
    simp only [↓reduceIte]
    have hconst : omufEvIss (N := N) cfg issExtract = Function.const _ false := by
      funext tr
      rcases tr with ⟨_, _, _⟩
      simp only [omufEvIss, hpf, ↓reduceIte, Function.const_apply]
    rw [hconst, PMF.map_const]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, multiExtractFailExperiment,
      ihatOmufIssueExtractAdv, pmf_norm]
    refine congrArg (PMF.map · _) (funext fun tr => ?_)
    rcases tr with ⟨_, _, _⟩
    simp only [omufEvIss, omufListExtractFail, hpf, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Evaluates the redemption-extraction failure experiment on `ihatOmufRedeemExtractAdv` by
mapping `omufEvRed` over `runIhatOmufTranscript`. -/
theorem eval_redExtractAdv_eq_map_transcript (cfg : IhatConfig C) (N : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    (multiExtractFailExperiment cfg.redeemSys redExtract
        (ihatOmufRedeemExtractAdv cfg N A)).eval =
      (runIhatOmufTranscript cfg N A).eval.map (omufEvRed cfg redExtract) := by
  simp only [multiExtractFailExperiment, ihatOmufRedeemExtractAdv, pmf_norm]
  exact congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)

/-- Unpacks `mapM (verifyRedeem ...)` on an OMUF redemption list into the extracted nullifier list
and per-redemption `redeemSys.verify` validity. -/
private theorem omufAccept_redemptions_spec (cfg : IhatConfig C)
    (out : IHAT.OmufOutput (ihatTypes C)) :
    ∀ (rs : List (IHAT.OmufRedemption (ihatTypes C))) {nfs : List C.Nullifier},
      rs.mapM (fun r => (commitProveIHAT cfg).verifyRedeem (out.redeemParams r.chal) r.req) =
        some nfs →
      nfs = (rs.map fun r => r.req.nf) ∧
        ∀ r ∈ rs, cfg.redeemSys.verify
          (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof = true
  | [], _, h => ⟨(Option.some.inj h).symm, fun _ hr => nomatch hr⟩
  | r :: rs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨nf, hv, nfs', hrest, hEq⟩ := h
    cases Option.some.inj hEq
    obtain ⟨hnfs', hrest_ver⟩ := omufAccept_redemptions_spec cfg out rs hrest
    dsimp only [commitProveIHAT] at hv
    split at hv
    · rename_i hcond
      cases Option.some.inj hv
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hnfs' ▸ rfl, fun r' hr' =>
        (List.mem_cons.mp hr').elim (fun h => h ▸ hcond.2) (hrest_ver r')⟩
    · exact nomatch hv

private lemma omufFindForge_some_valid [DecidableEq C.Nullifier] [DecidableEq C.Target]
    (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    {pks : Fin (n + 1) → C.PK} {out : IHAT.OmufOutput (ihatTypes C)}
    {log : List (IhatIssueRecord C (n + 1))} {f : MultiKeyForgery (n + 1) C.Target C.Sig}
    (hf : omufFindForge cfg n redExtract pks out log = some f) :
    cfg.mint.sig.verify (pks f.slot) f.msg f.sig = true ∧
      ⟨f.slot, f.msg⟩ ∉ omufSignQueries cfg log := by
  obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some hf
  dsimp only at hr
  split at hr
  · exact nomatch hr
  · rename_i w _
    split at hr
    · exact nomatch hr
    · rename_i hchk
      have hrel := (checkIhatRedeemRel_eq_true_iff _ _ _ _ _ _ _ _).mp
        (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hchk)
      have hlt : w.anchorIdx < out.anchors.length := hrel.anchorIdx_lt
      rw [List.getElem?_eq_getElem hlt] at hr
      dsimp only at hr
      split at hr
      · exact nomatch hr
      · rename_i hnotSigned
        obtain ⟨k, hkfind, rfl⟩ := Option.map_eq_some_iff.mp hr
        have hpk : pks k = out.anchors[w.anchorIdx]'hlt :=
          of_decide_eq_true (List.find?_some (p := fun k =>
            decide (pks k = out.anchors[w.anchorIdx]'hlt)) hkfind)
        refine ⟨hpk.symm ▸ hrel.sig_valid, fun hmem => ?_⟩
        simp only [omufSignQueries, List.mem_reverse, List.mem_map, MultiKeySignQuery.mk.injEq]
          at hmem
        obtain ⟨e, he, hslot, htag⟩ := hmem
        exact hnotSigned (List.any_eq_true.mpr ⟨e, he, decide_eq_true ⟨hslot ▸ hpk, htag⟩⟩)

private lemma omufNoForge_of_evForge_false [DecidableEq C.Nullifier] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig] (cfg : IhatConfig C) (n : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    {pks : Fin (n + 1) → C.PK} {out : IHAT.OmufOutput (ihatTypes C)}
    {log : List (IhatIssueRecord C (n + 1))}
    {redWits : Fin out.redemptions.length → IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig}
    (hHonest : IHAT.allHonestAnchors pks out.anchors = true)
    (hEv : omufEvForge cfg n redExtract (pks, out, log) = false)
    (hRedExt : ∀ j : Fin out.redemptions.length,
      redExtract (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
        out.redemptions[j].req.nf) out.redemptions[j].req.proof = some (redWits j))
    (hRedRel : ∀ j : Fin out.redemptions.length,
      IhatRedeemRel cfg.maxShowsCap cfg.maxAnchorsCap cfg.deriveNf cfg.mint.com cfg.mint.tag
        cfg.mint.sig (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
          out.redemptions[j].req.nf) (redWits j)) :
    ∀ j : Fin out.redemptions.length, ∃ a : Fin log.length,
      pks log[a].anchor = out.anchors[(redWits j).anchorIdx]'(hRedRel j).anchorIdx_lt ∧
      cfg.mint.tag log[a].c log[a].salt log[a].ctxIss =
        cfg.mint.tag (cfg.mint.com.eval ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r)
          (redWits j).salt out.ctxIss := by
  have hFindNone : omufFindForge cfg n redExtract pks out log = none := by
    cases hf : omufFindForge cfg n redExtract pks out log with
    | none => rfl
    | some f =>
      obtain ⟨hver, hfresh⟩ := omufFindForge_some_valid cfg n redExtract hf
      simp only [omufEvForge, hf, Option.getD_some, hver, hfresh, not_false_eq_true, decide_true,
        Bool.and_self, Bool.true_eq_false] at hEv
  intro j
  have hnone := List.findSome?_eq_none_iff.mp hFindNone out.redemptions[j] (List.getElem_mem j.isLt)
  have hchk := (checkIhatRedeemRel_eq_true_iff _ _ _ _ _ _ _ _).mpr (hRedRel j)
  have hlt : (redWits j).anchorIdx < out.anchors.length := (hRedRel j).anchorIdx_lt
  obtain ⟨k, hkmem, hkpk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hHonest
    (out.anchors[(redWits j).anchorIdx]'hlt) (List.getElem_mem _))
  cases hfindk : (List.finRange (n + 1)).find? (fun k =>
      decide (pks k = out.anchors[(redWits j).anchorIdx]'hlt)) with
  | none => exact absurd hkpk (List.find?_eq_none.mp hfindk k hkmem)
  | some k' =>
    simp only [hRedExt j, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_eq_getElem hlt, hfindk, Option.map_some] at hnone
    split at hnone
    · rename_i hany
      obtain ⟨e, he, hpred⟩ := List.any_eq_true.mp hany
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨a, ha⟩, of_decide_eq_true hpred⟩
    · exact nomatch hnone

private lemma omufNoTagColl_of_evTag_false [DecidableEq C.Context] [DecidableEq C.Salt]
    [DecidableEq C.Com] [DecidableEq C.Target] (cfg : IhatConfig C) {N : ℕ}
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    {pks : Fin N → C.PK} {out : IHAT.OmufOutput (ihatTypes C)} {log : List (IhatIssueRecord C N)}
    {redWits : Fin out.redemptions.length → IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig}
    (hEv : omufEvTag cfg redExtract (pks, out, log) = false)
    (hRedExt : ∀ j : Fin out.redemptions.length,
      redExtract (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
        out.redemptions[j].req.nf) out.redemptions[j].req.proof = some (redWits j)) :
    ∀ (a : Fin log.length) (j : Fin out.redemptions.length),
      let cj := cfg.mint.com.eval ⟨(redWits j).nfKey, out.ctxIss⟩ (redWits j).r
      cfg.mint.tag log[a].c log[a].salt log[a].ctxIss =
          cfg.mint.tag cj (redWits j).salt out.ctxIss →
        ihatTagDistinct cfg.proofFreeIssue ⟨log[a].c, log[a].salt, log[a].ctxIss⟩
          ⟨cj, (redWits j).salt, out.ctxIss⟩ = false := by
  have htcNone : omufFindTagColl cfg redExtract out log = none := by
    cases htc : omufFindTagColl cfg redExtract out log with
    | none => rfl
    | some p =>
      obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some htc
      dsimp only at hr
      split at hr
      · exact nomatch hr
      · obtain ⟨e, hefind, rfl⟩ := Option.map_eq_some_iff.mp hr
        simp only [omufEvTag, htc, List.find?_some hefind, Bool.true_eq_false] at hEv
  intro a j cj htag
  have hnone := List.findSome?_eq_none_iff.mp htcNone out.redemptions[j] (List.getElem_mem j.isLt)
  simp only [hRedExt j] at hnone
  simpa only [cj, htag, decide_true, Bool.and_true, Bool.not_eq_true] using
    List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) log[a] (List.getElem_mem a.isLt)

/-- When `omufListExtractFail sys extract pairs = false`, every verifying pair `(s, p) ∈ pairs`
extracts a valid witness `w` satisfying `sys.rel s w`. -/
private theorem extract_of_listExtractFail_false {S W P : Type}
    {sys : PresentationSystem S W P} {extract : S → P → Option W} {pairs : List (S × P)}
    (hfail : omufListExtractFail sys extract pairs = false)
    {s : S} {p : P} (hmem : (s, p) ∈ pairs) (hver : sys.verify s p = true) :
    ∃ w, extract s p = some w ∧ sys.rel s w := by
  have hfalse := List.any_eq_false.mp hfail (s, p) hmem
  cases he : extract s p with
  | none => simp only [hver, he, Bool.and_true, not_true_eq_false] at hfalse
  | some w =>
    simp only [hver, he, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      at hfalse
    exact ⟨w, rfl, hfalse⟩

/-- Unpacks an accepting OMUF transcript (`omufEvAcc = true`) together with zero redemption
extraction failures (`omufEvRed = false`) into anchor honesty, nullifier uniqueness, cap overflow,
per-redemption verification, and per-redemption witness extraction. -/
theorem omufAccept_unpack [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ}
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    {pks : Fin N → C.PK} {out : IHAT.OmufOutput (ihatTypes C)}
    {log : List (IhatIssueRecord C N)}
    (hAcc : omufEvAcc cfg (pks, out, log) = true)
    (hNoRed : omufEvRed cfg redExtract (pks, out, log) = false) :
    IHAT.allHonestAnchors pks out.anchors = true ∧
      (out.redemptions.map fun r => r.req.nf).Nodup ∧
      out.maxShows *
        (IHAT.OmufState.mk (T := ihatTypes C)
          (log.map fun e => (e.anchor, e.ctxIss))).budgetOn pks out.anchors out.ctxIss <
        out.redemptions.length ∧
      (∀ r ∈ out.redemptions, cfg.redeemSys.verify
        (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof = true) ∧
      ∀ j : Fin out.redemptions.length, ∃ rw,
        redExtract (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
          out.redemptions[j].req.nf) out.redemptions[j].req.proof = some rw ∧
        cfg.redeemSys.rel (IhatRedeemStmt.ofParams (out.redeemParams out.redemptions[j].chal)
          out.redemptions[j].req.nf) rw := by
  dsimp only [omufEvAcc, IHAT.omufAccept] at hAcc
  split at hAcc
  · exact nomatch hAcc
  · rename_i hpre
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hpre
    cases hmapM : out.redemptions.mapM (fun r =>
        (commitProveIHAT cfg).verifyRedeem (out.redeemParams r.chal) r.req) with
    | none => simp only [hmapM, Bool.false_eq_true] at hAcc
    | some nfs =>
      simp only [hmapM, decide_eq_true_eq] at hAcc
      obtain ⟨rfl, hRedVer⟩ := omufAccept_redemptions_spec cfg out out.redemptions hmapM
      refine ⟨hpre.1.2, hAcc.1, hAcc.2, hRedVer, fun j => extract_of_listExtractFail_false hNoRed
        (List.mem_map.mpr ⟨out.redemptions[j], List.getElem_mem j.isLt, rfl⟩)
        (hRedVer out.redemptions[j] (List.getElem_mem j.isLt))⟩

private lemma omufTranscript_accept_implies_bad
    [DecidableEq C.Context] [DecidableEq C.NfKey] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Salt] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : IhatConfig C) (n : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    {pks : Fin (n + 1) → C.PK} {out : IHAT.OmufOutput (ihatTypes C)}
    {log : List (IhatIssueRecord C (n + 1))}
    (hLogVer : ∀ e ∈ log, cfg.mint.issueProof.verify ⟨e.ctxIss, e.c⟩ e.proof = true)
    (hAcc : omufEvAcc cfg (pks, out, log) = true)
    (hNoForgeEv : omufEvForge cfg n redExtract (pks, out, log) = false)
    (hNoTagEv : omufEvTag cfg redExtract (pks, out, log) = false)
    (hNoBindEv : omufEvBind cfg issExtract redExtract (pks, out, log) = false)
    (hNoIssFail : omufEvIss cfg issExtract (pks, out, log) = false)
    (hNoRedFail : omufEvRed cfg redExtract (pks, out, log) = false) : False := by
  obtain ⟨hHonest, hNfs, hCap, _, hRedExt⟩ := omufAccept_unpack cfg redExtract hAcc hNoRedFail
  let redWits := fun j => Classical.choose (hRedExt j)
  have hRedSpec (j : Fin out.redemptions.length) := Classical.choose_spec (hRedExt j)
  have hIssExt (a : Fin log.length) : ∃ iw,
      (cfg.proofFreeIssue = false →
        issExtract ⟨log[a].ctxIss, log[a].c⟩ log[a].proof = some iw) ∧
      IhatIssueRel cfg.proofFreeIssue cfg.mint.com ⟨log[a].ctxIss, log[a].c⟩ iw := by
    cases hpf : cfg.proofFreeIssue with
    | true =>
      obtain ⟨k₀, _⟩ := PMF.support_nonempty cfg.nfKeyGen.eval
      obtain ⟨r₀, _⟩ := PMF.support_nonempty cfg.mint.com.openSample.eval
      exact ⟨⟨k₀, r₀⟩, (fun h => nomatch h), by simp only [IhatIssueRel, ↓reduceIte]⟩
    | false =>
      simp only [omufEvIss, hpf, Bool.false_eq_true, ↓reduceIte] at hNoIssFail
      obtain ⟨iw, hext, hrel⟩ := extract_of_listExtractFail_false hNoIssFail
        (List.mem_map.mpr ⟨log[a], List.getElem_mem a.isLt, rfl⟩)
        (hLogVer log[a] (List.getElem_mem a.isLt))
      exact ⟨iw, fun _ => hext, hpf ▸ (cfg.issueRel_iff _ _).mp hrel⟩
  let issWits := fun a => Classical.choose (hIssExt a)
  have hIssSpec (a : Fin log.length) := Classical.choose_spec (hIssExt a)
  have hBindAll := findBindingCollision_eq_none_iff.mp
    (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hNoBindEv))
  have hSub {x} (hx : x ∈ (if cfg.proofFreeIssue then [] else List.ofFn fun a =>
        (⟨⟨(issWits a).nfKey, log[a].ctxIss⟩, (issWits a).r⟩ :
          OpenedMsg (IhatComMsg C.NfKey C.Context) C.Opening)) ++
      List.ofFn (fun j => ⟨⟨(redWits j).nfKey, out.ctxIss⟩, (redWits j).r⟩)) :
      x ∈ omufOpenedMsgs cfg issExtract redExtract out log := by
    rcases List.mem_append.mp hx with hxi | hxr
    · cases hpf : cfg.proofFreeIssue with
      | true => simp only [hpf, ↓reduceIte, List.not_mem_nil] at hxi
      | false =>
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.mem_ofFn] at hxi
        obtain ⟨a, rfl⟩ := hxi
        exact List.mem_append_left _ (by
          simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
          exact ⟨log[a], List.getElem_mem a.isLt, congrArg (Option.map _) ((hIssSpec a).1 hpf)⟩)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxr
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨out.redemptions[j], List.getElem_mem j.isLt, congrArg (Option.map _) (hRedSpec j).1⟩)
  exact Nat.not_lt.mpr (ihatOmuf_pigeonhole_le cfg pks log issWits out redWits hNfs
    (fun a => (hIssSpec a).2) (fun j => (cfg.redeemRel_iff _ _).mp (hRedSpec j).2)
    (omufNoForge_of_evForge_false cfg n redExtract hHonest hNoForgeEv
      (fun j => (hRedSpec j).1) (fun j => (cfg.redeemRel_iff _ _).mp (hRedSpec j).2))
    (omufNoTagColl_of_evTag_false cfg redExtract hNoTagEv (fun j => (hRedSpec j).1))
    (fun x hx y hy heq => hBindAll x (hSub hx) y (hSub hy) heq)) hCap

private lemma omufAccept_zero_eq_false [DecidableEq C.Context] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (pks : Fin 0 → C.PK) (st : IHAT.OmufState (ihatTypes C) 0)
    (out : IHAT.OmufOutput (ihatTypes C)) :
    IHAT.omufAccept (commitProveIHAT cfg) pks st out = false := by
  dsimp only [IHAT.omufAccept]
  cases ha : out.anchors with
  | nil =>
    simp only [IHAT.validAnchorSet, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.not_false, ↓reduceIte]
  | cons pk rest =>
    simp only [IHAT.allHonestAnchors, List.all_cons, List.finRange_zero, List.any_nil,
      Bool.false_and, Bool.and_false, Bool.not_false, ↓reduceIte]

/-- **Concrete multishow OMUF reduction lemma (`IHAT.omufExperiment`, `N` honest Anchors →
single-key EUF-CMA with exact factor `N`):** intermediate extractor-parameterized bound (not an
asymptotic PPT theorem; `#7068`) covering both proof-bearing and proof-free tagged issuance modes,
and handling `N = 0` and duplicate Anchor public keys without extra hypotheses. -/
theorem commitProveIHAT_omufExperiment_succProbability_le
    [DecidableEq C.Context] [DecidableEq C.NfKey] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [DecidableEq C.Salt] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (cfg : IhatConfig C) (N : ℕ)
    (issExtract : IhatIssueStmt C.Context C.Com → C.IssueProof →
      Option (IhatIssueWit C.NfKey C.Opening))
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig))
    (A : IHAT.OmufAdversary (ihatTypes C) N) :
    Experiment.succProbability (IHAT.omufExperiment (commitProveIHAT cfg) N A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment (ihatOmufSingleKeyForger cfg N redExtract A)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment cfg (ihatOmufTagCollider cfg N redExtract A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfg N issExtract redExtract A)) +
      (if cfg.proofFreeIssue then 0 else Experiment.succProbability
        (multiExtractFailExperiment cfg.mint.issueProof issExtract
          (ihatOmufIssueExtractAdv cfg N A))) +
      Experiment.succProbability
        (multiExtractFailExperiment cfg.redeemSys redExtract
          (ihatOmufRedeemExtractAdv cfg N A)) := by
  cases N with
  | zero =>
    have hzero : (IHAT.omufExperiment (commitProveIHAT cfg) 0 A).eval = PMF.pure false := by
      simp only [IHAT.omufExperiment, omufAccept_zero_eq_false, pmf_norm, PMF.bind_const]
    simp only [Experiment.succProbability, Game.succProbability, hzero, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
    exact zero_le
  | succ n =>
    let μ := (runIhatOmufTranscript cfg (n + 1) A).eval
    let evs : Fin 5 → OmufTr C (n + 1) → Bool :=
      ![omufEvForge cfg n redExtract, omufEvTag cfg redExtract,
        omufEvBind cfg issExtract redExtract, omufEvIss cfg issExtract, omufEvRed cfg redExtract]
    have hUnion : (μ.map (omufEvAcc cfg)) true ≤ ∑ i : Fin 5, (μ.map (evs i)) true := by
      refine Probability.PMF.map_true_le_sum μ Finset.univ fun ⟨pks, out, log⟩ htr hacc => ?_
      by_contra hnot
      push Not at hnot
      have hfalse (i : Fin 5) : evs i (pks, out, log) = false :=
        Bool.eq_false_iff.mpr (hnot i (Finset.mem_univ i))
      exact omufTranscript_accept_implies_bad cfg n issExtract redExtract
        (mem_support_runIhatOmufTranscript_verify cfg (n + 1) A htr) hacc
        (hfalse 0) (hfalse 1) (hfalse 2) (hfalse 3) (hfalse 4)
    simp only [Fin.sum_univ_five, evs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hUnion
    rw [← eval_omufExperiment_eq_map_transcript, ← eval_multiKeyEufCma_eq_map_transcript,
      ← eval_tagCollider_eq_map_transcript,
      ← eval_comBinder_eq_map_transcript cfg (n + 1) issExtract redExtract A,
      ← eval_issExtractAdv_eq_map_transcript, ← eval_redExtractAdv_eq_map_transcript] at hUnion
    refine le_trans (b := Experiment.succProbability
      (Signature.multiKeyEufCmaExperiment cfg.mint.sig (n + 1)
        (ihatOmufMultiKeyForger cfg n redExtract A)) + _ + _ + _ + _) ?_
      (add_le_add (add_le_add (add_le_add (add_le_add
        (Signature.multiKeyEufCma_succProbability_le cfg.mint.sig n
          (ihatOmufMultiKeyForger cfg n redExtract A)) le_rfl) le_rfl) le_rfl) le_rfl)
    cases hpf : cfg.proofFreeIssue <;>
      simp only [hpf, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply, Bool.true_eq_false,
        add_zero] at hUnion ⊢ <;>
      ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hUnion

/-- When `proofFreeIssue = false` and `tag` is injective in its commitment argument (in particular
`tag c _ _ = c`), the tag-collision term is identically `0`. -/
theorem ihatTagCollisionExperiment_eq_zero_of_com_inj
    [DecidableEq C.Com] [DecidableEq C.Salt] [DecidableEq C.Context] [DecidableEq C.Target]
    (cfg : IhatConfig C) (hPB : cfg.proofFreeIssue = false)
    (hInj : ∀ c₁ c₂ s₁ s₂ ctx₁ ctx₂,
      cfg.mint.tag c₁ s₁ ctx₁ = cfg.mint.tag c₂ s₂ ctx₂ → c₁ = c₂)
    (B : ProbComp (Option (IhatTagTuple C.Com C.Salt C.Context ×
      IhatTagTuple C.Com C.Salt C.Context))) :
    Experiment.succProbability (ihatTagCollisionExperiment cfg B) = 0 := by
  have hstep : ∀ x : Option (IhatTagTuple C.Com C.Salt C.Context ×
      IhatTagTuple C.Com C.Salt C.Context),
      (match x with
        | none => pure false
        | some (p₁, p₂) =>
          pure (ihatTagDistinct cfg.proofFreeIssue p₁ p₂ &&
            decide (cfg.mint.tag p₁.c p₁.salt p₁.ctxIss =
              cfg.mint.tag p₂.c p₂.salt p₂.ctxIss)) :
          ProbComp Bool).eval =
        PMF.pure false := by
    rintro (_ | ⟨p₁, p₂⟩)
    · exact ProbComp.eval_pure false
    · by_cases ht : cfg.mint.tag p₁.c p₁.salt p₁.ctxIss = cfg.mint.tag p₂.c p₂.salt p₂.ctxIss
      · have hc : p₁.c = p₂.c := hInj _ _ _ _ _ _ ht
        simp only [ihatTagDistinct, hPB, Bool.false_eq_true, ↓reduceIte, hc, ne_eq,
          not_true_eq_false, decide_false, Bool.false_and, ProbComp.eval_pure]
      · simp only [ht, decide_false, Bool.and_false, ProbComp.eval_pure]
  have heval : (ihatTagCollisionExperiment cfg B).eval = PMF.pure false := by
    simp only [ihatTagCollisionExperiment, ProbComp.eval_bind, hstep, PMF.bind_const]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

end OMUF

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : IhatCarriers :=
      { PK := Fin 3, SK := Fin 3, Context := Bool, Challenge := Unit, NfKey := Bool
        Nullifier := Bool × ℕ, Com := Bool, Opening := Unit, Salt := Bool, Target := Bool
        Sig := Fin 3, IssueProof := Unit, RedeemProof := IhatRedeemWit Bool Unit Bool (Fin 3) }
    let mkCfg (pf : Bool) : IhatConfig C :=
      let com : BlindCom (IhatComMsg Bool Bool) Bool Unit := ⟨pure (), fun m _ => m.nfKey⟩
      let sig : Signature.Scheme (Fin 3) (Fin 3) Bool (Fin 3) :=
        ⟨(fun k => (k, k)) <$> ProbComp.unifFin 2, fun sk _ => pure sk,
          fun pk m σ => decide (m = true ∧ σ = pk)⟩
      { nfKeyGen := pure true
        deriveNf := fun k ctxRed idx => (xor k ctxRed, idx)
        proofFreeIssue := pf
        mint :=
          { com := com, saltSample := pure false, tag := fun c _ _ => c, sig := sig
            issueProof :=
              { rel := IhatIssueRel pf com, prove := fun _ _ => pure ()
                verify := fun _ _ => true, simProve := fun _ => pure () } }
        redeemSys :=
          { rel := IhatRedeemRel none none (fun k ctxRed idx => (xor k ctxRed, idx))
              com (fun c _ _ => c) sig
            prove := fun _ wit => pure wit
            verify := fun stmt pf => checkIhatRedeemRel none none
              (fun k ctxRed idx => (xor k ctxRed, idx)) com (fun c _ _ => c) sig stmt pf
            simProve := fun _ => pure ⟨0, false, (), false, 0, 0⟩ }
        issueRel_iff := fun _ _ => Iff.rfl, redeemRel_iff := fun _ _ => Iff.rfl }
    let cfgPB := mkCfg false
    let cfgPF := mkCfg true
    let A : IHAT.OmufAdversary (ihatTypes C) 2 := fun pks => do
      let _ ← ProbOracleComp.query (⟨1, ⟨true, ()⟩, false⟩ : IHAT.OmufQuery (ihatTypes C) 2)
      return ⟨[pks 0], true, false, 1, [⟨⟨(true, 0), ⟨0, true, (), false, 0, 0⟩⟩, ()⟩]⟩
    let redExt : IhatRedeemStmt (Fin 3) Bool Unit (Bool × ℕ) →
        IhatRedeemWit Bool Unit Bool (Fin 3) → Option (IhatRedeemWit Bool Unit Bool (Fin 3)) :=
      fun _ pf => some pf
    let issExt : IhatIssueStmt Bool Bool → Unit → Option (IhatIssueWit Bool Unit) :=
      fun _ _ => none
    (ihatTagCollisionExperiment cfgPB
      (pure (some (⟨true, false, false⟩, ⟨true, false, true⟩)))).succProbability = 0 ∧
    (ihatTagCollisionExperiment cfgPF
      (pure (some (⟨true, false, false⟩, ⟨true, false, true⟩)))).succProbability = 1 ∧
    (ihatTagCollisionExperiment cfgPF
      (pure (some (⟨true, false, false⟩, ⟨true, true, false⟩)))).succProbability = 1 ∧
    (∀ pk, (ihatOmufSingleKeyForger cfgPF 2 redExt A pk).IsQueryBounded 1) ∧
    (IHAT.omufExperiment (commitProveIHAT cfgPF) 0
      (fun _ => pure ⟨[], false, false, 1, []⟩)).succProbability = 0 ∧
    (IHAT.omufExperiment (commitProveIHAT cfgPF) 2 A).succProbability = 1 / 3 ∧
    (IHAT.omufExperiment (commitProveIHAT cfgPF) 2 A).succProbability ≤
      (2 : ℝ≥0) * (cfgPF.mint.sig.eufCmaExperiment
          (ihatOmufSingleKeyForger cfgPF 2 redExt A)).succProbability +
        (ihatTagCollisionExperiment cfgPF (ihatOmufTagCollider cfgPF 2 redExt A)).succProbability +
        (cfgPF.mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfgPF 2 issExt redExt A)).succProbability +
        0 + (multiExtractFailExperiment cfgPF.redeemSys redExt
          (ihatOmufRedeemExtractAdv cfgPF 2 A)).succProbability := by
  intro C mkCfg cfgPB cfgPF A redExt issExt
  refine ⟨ihatTagCollisionExperiment_eq_zero_of_com_inj cfgPB rfl (fun _ _ _ _ _ _ h => h) _,
    NNReal.eq ?_, NNReal.eq ?_, fun pk => ihatOmufSingleKeyForger_queryBound cfgPF 2 redExt A
      (fun _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure) pk,
    NNReal.eq ?_, NNReal.eq ?_,
    commitProveIHAT_omufExperiment_succProbability_le cfgPF 2 issExt redExt A⟩
  · have hne : ({ c := true, salt := false, ctxIss := false } : IhatTagTuple Bool Bool Bool) ≠
        { c := true, salt := false, ctxIss := true } :=
      fun h => Bool.false_ne_true (congrArg IhatTagTuple.ctxIss h)
    simp only [ihatTagCollisionExperiment, ihatTagDistinct, cfgPF, mkCfg,
      Experiment.succProbability, Game.succProbability, hne, ne_eq, not_false_eq_true, decide_true,
      Bool.and_self, ↓reduceIte, pmf_norm, PMF.pure_apply_self, ENNReal.toNNReal_one,
      NNReal.coe_one]
  · have hne : ({ c := true, salt := false, ctxIss := false } : IhatTagTuple Bool Bool Bool) ≠
        { c := true, salt := true, ctxIss := false } :=
      fun h => Bool.false_ne_true (congrArg IhatTagTuple.salt h)
    simp only [ihatTagCollisionExperiment, ihatTagDistinct, cfgPF, mkCfg,
      Experiment.succProbability, Game.succProbability, hne, ne_eq, not_false_eq_true, decide_true,
      Bool.and_self, ↓reduceIte, pmf_norm, PMF.pure_apply_self, ENNReal.toNNReal_one,
      NNReal.coe_one]
  · simp only [IHAT.omufExperiment, Experiment.succProbability, Game.succProbability,
      OracleComp.replicateFin_zero, ProbOracleComp.runState_pure, StateT.run_pure,
      IHAT.omufAccept, IHAT.validAnchorSet, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.not_false, ↓reduceIte, pmf_norm, PMF.pure_apply, Bool.true_eq_false,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
  · have heval : (IHAT.omufExperiment (commitProveIHAT cfgPF) 2 A).eval =
        (PMF.uniformOfFintype (Fin 3)).map fun k => decide (k = 0) := by
      simp only [IHAT.omufExperiment, commitProveIHAT, cfgPF, mkCfg, A,
        OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, pmf_norm, ProbComp.eval_unifFin, Fin.cons_zero]
      refine congrArg _ (funext fun k => ?_)
      have hcnt : ∀ i : Fin 2, List.count (i, true) [(1, false)] = 0 := fun i => by
        fin_cases i <;> rfl
      have hsum0 : ∀ xs : List (Fin 2), (xs.map fun _ => 0).sum = 0 := fun xs =>
        List.sum_eq_zero fun _ hx => (List.mem_map.mp hx).choose_spec.2.symm
      simp only [StateT.run, IHAT.omufOracle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        pmf_norm, IHAT.omufAccept, IHAT.validAnchorSet, IHAT.allHonestAnchors,
        IHAT.OmufOutput.redeemParams, IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount,
        IhatConfig.withinCaps, IhatRedeemStmt.ofParams, withinCap, checkIhatRedeemRel,
        List.isEmpty_cons, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        List.all_cons, List.all_nil, List.finRange_succ, List.finRange_zero, List.any_cons,
        List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Fin.cons_zero, decide_true, Bool.not_false,
        Bool.true_and, Bool.and_true, Bool.true_or, hcnt, hsum0, PMF.bind_const]
      fin_cases k <;> rfl
    simp only [Experiment.succProbability, Game.succProbability, heval,
      Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    norm_num

end Cslib.Crypto.AnonymousToken.MintPresent
