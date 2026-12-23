/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
public import CslibFrontier.Init
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Mastic VIDPF Tree-Consistency and Malformed-Input Robustness Reductions

Concrete and uniform strict-PPT L3 security reductions for Mastic VIDPF (`draft-mouris-cfrg-mastic`,
background context; locator not verified; tracking issue `#18410`):

1. **VIDPF Tree-Consistency from Standard CRHF (`CollisionResistant`):**
   - `vidpfProofHashCollisionRed` extracts a colliding pair of encoded per-node proof lists for
     `hProof` whenever a well-formed VIDPF submission passes `H_proof` tag equality (`tag₀ = tag₁`)
     while disagreeing on at least one per-node proof `π₀(q) ≠ π₁(q)`.
   - `vidpfNodeHashCollisionRed` scans `sub.queries` for the first query where both servers share
     equal control bits (`ctrl₀ = ctrl₁`) yet derive distinct pads (`outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠
     proofPad₁`), extracting a direct collision in `hNode` via fixed-length XOR cancellation.
   - Both reductions carry direct uniform strict-PPT efficiency certificates
     (`isPPT_vidpfProofHashCollisionRed`, `isPPT_vidpfNodeHashCollisionRed`), yielding the concrete
     bound (`vidpf_treeConsistency_succProbability_le`) and the asymptotic theorem
     (`vidpf_treeConsistency_negligible_of_crhf`) assuming only standard `CollisionResistant hProof`
     and `CollisionResistant hNode`.
2. **Mastic (`VIDPF + FLP`) Level-`0` + Conservation Robustness
   (`mastic_rootConservation_robustness_le`):**
   - Composes `masticVDAF`'s library-specific parent-child additive weight-conservation check
     (`vidpfConservationShare`) with `VDAF.FLP` soundness
     (`Cslib.Crypto.Protocols.VDAF.FLP.succProbability_verifyGame_le`) to prove
     `(masticVDAF ...).IsSingleReportPrepRobust (masticRootConservationValid prg convert flp)`
     `flp.soundnessError`:
     honest aggregators disagree with probability `0`, any submission violating parent-child weight
     conservation on any queried ancestor edge is rejected with probability `1` (acceptance
     probability `0`), and any conservation-satisfying submission whose level-`0` root weight
     violates `flp.circuit.Valid` is accepted with probability at most `flp.soundnessError`
     (`(2 * numMul) / (|F| - numMul)`). This theorem is unconditional in `nodeHash`/`proofHash`
     (it does not consume `tagOk = true`) and does not enforce off-path pad consistency or
     single-active-path structure (full Mastic robustness is tracked under `#18410`).
   - Proves the conditional algebraic output step
     (`mastic_outputs_of_rootConservation_and_singleActivePath`) and its closure-wired corollary
     (`mastic_outputs_of_rootConservation_and_closureConsistency`, via
     `vidpf_closureQueries_offPath_zero`): whenever `masticRootConservationValid` holds together
     with same-control-bit `outPad` consistency over `vidpfClosureQueries queries` and
     at-most-one-active-sibling control bits at each checked pair, every queried output at every
     depth `0..n` is either `0` or equal to the FLP-valid level-`0` root weight `w`.
   - Includes a defensive ablation (`level0OnlyMasticVDAF`,
     `level0OnlyMastic_higherLevel_invalid_accept_prob_one`) showing that omitting the parent-child
     conservation check allows probability-`1` acceptance (with zero hash collisions, even on
     `vidpfClosureQueries`) while releasing a differing weight `wBad ≠ wOk` at any queried depth
     `k ≥ 1`.

## Scope

This module proves:
- the CRHF tree-consistency reduction on the separate word-level `VIDPFWordSubmission` game
  (`vidpf_treeConsistency_negligible_of_crhf`, not yet bridged to typed `masticVDAF` /
  `vidpfClosureQueries`, tracked under `#18410`); and
- single-report non-adaptive robustness of `masticVDAF` with respect to the information-theoretic
  predicate `masticRootConservationValid` (`mastic_rootConservation_robustness_le`, unconditional in
  `nodeHash`/`proofHash` — it does not consume `tagOk = true` — with full Mastic robustness tracked
  under `#18410`).

A restricted bijective-node-hash single-server PRG privacy step for VIDPF lives in
`DAP.VIDPFPrivacy` (full Mastic VIDPF privacy remains open under `#18410`), and fixed-instance
concrete end-to-end DAP confidentiality and anti-replay batch privacy bounds live in
`DAP.Security`.

**Computational boundary (two-active-sibling splits, `#18410`):** both `vidpfNodeProof` and
`vidpfWordNodeProof` bind `st.ctrl` into the `nodeHash` domain (`prefix ++ [st.ctrl]`), so
activating both siblings `L ≠ R` (`ctrl₀ ≠ ctrl₁` on both children of a node, splitting a valid
level-`0` weight `w = w_L + w_R` across two branches while preserving parent-child conservation)
produces four pairwise-distinct `nodeHash` inputs (`(L, false)`, `(L, true)`, `(R, false)`,
`(R, true)`). Ruling out such two-active-sibling splits therefore reduces to 4-XOR soundness of
`H_node`, which is strictly stronger than plain `CollisionResistant`.

## Main definitions

* `Cslib.Crypto.Protocols.DAP.vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.vidpfNodeHashCollisionRed`: explicit CRHF collision extractors.
* `Cslib.Crypto.Protocols.DAP.masticRootConservationValid`: information-theoretic level-`0` FLP
  validity plus additive parent-child weight-conservation predicate (does not enforce off-path pad
  consistency or single-active-path structure; full Mastic robustness tracked under `#18410`).
* `Cslib.Crypto.Protocols.DAP.level0OnlyMasticVDAF`: ablation of `masticVDAF` omitting the
  parent-child conservation check.

## Main results

* `Cslib.Crypto.Protocols.DAP.isPPT_vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.isPPT_vidpfNodeHashCollisionRed`: uniform strict-PPT certificates
  for both CRHF reductions.
* `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_succProbability_le`,
  `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_negligible_of_crhf`: concrete and asymptotic
  word-level VIDPF tree-consistency reductions from standard `CollisionResistant`.
* `Cslib.Crypto.Protocols.DAP.mastic_rootConservation_robustness_le`: information-theoretic
  level-`0` FLP + parent-child conservation preparation robustness (`VDAF.IsSingleReportPrepRobust`
  against `masticRootConservationValid`, unconditional in `nodeHash`/`proofHash`; full Mastic
  robustness tracked under `#18410`).
* `Cslib.Crypto.Protocols.DAP.mastic_outputs_of_rootConservation_and_singleActivePath`,
  `Cslib.Crypto.Protocols.DAP.mastic_outputs_of_rootConservation_and_closureConsistency`:
  conditional algebraic and closure-consistency output consequences showing every queried output at
  depth `0..n` is `0` or the FLP-valid level-`0` root weight `w` under `masticRootConservationValid`
  plus off-path cancellation / closure pad consistency and single-active-path control bits.

## References

* D. Mouris, C. Patton, N. G. Tsoutsos, *Mastic: Private Weighted Heavy-Hitters and
  Attribute-Based Metrics* (`draft-mouris-cfrg-mastic`, background context; locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1 (collision-resistant hash families).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.VDAF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Explicit CRHF Collision Reductions for VIDPF Tree Consistency -/

/-- Explicit CRHF reduction extracting a colliding pair of encoded per-node proof lists for
`hProof` from a VIDPF tree-consistency adversary `A`. -/
noncomputable def vidpfProofHashCollisionRed
    (gen : List Bool → List Bool) (hNode : List Bool → List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kProof => do
    let kNode ← BitString.sampleList n
    let sub ← A n kProof kNode
    let p₀ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) false sub.seed₀ sub.levels sub.queries)
    let p₁ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) true sub.seed₁ sub.levels sub.queries)
    pure (p₀, p₁)

/-- Predicate identifying a query where both servers share equal control bits (`ctrl₀ = ctrl₁`) yet
derive distinct `(outPad, proofPad)` values. -/
private def isNodePadDivergent (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) (q : VIDPFWordQuery) : Bool :=
  let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
  let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
  st₀.ctrl == st₁.ctrl &&
    (vidpfWordOutPad gen κ st₀.seed != vidpfWordOutPad gen κ st₁.seed ||
      vidpfWordProofPad gen κ st₀.seed != vidpfWordProofPad gen κ st₁.seed)

/-- Deterministic extractor scanning `sub.queries` for the first query satisfying
`isNodePadDivergent`, returning the two framed `H_node` inputs `(in₀, in₁)`. -/
private def findNodeHashCollisionPair (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) : List Bool × List Bool :=
  match sub.queries.find? (isNodePadDivergent gen κ sub) with
  | none => ([], [])
  | some q =>
    let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
    let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
    let pref := q.path.take q.depth
    (encTripleBits (pref ++ [st₀.ctrl], vidpfWordOutPad gen κ st₀.seed,
       vidpfWordProofPad gen κ st₀.seed),
     encTripleBits (pref ++ [st₁.ctrl], vidpfWordOutPad gen κ st₁.seed,
       vidpfWordProofPad gen κ st₁.seed))

/-- Explicit CRHF reduction extracting a colliding pair of framed `H_node` inputs from a VIDPF
tree-consistency adversary `A`. -/
noncomputable def vidpfNodeHashCollisionRed
    (gen : List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kNode => do
    let kProof ← BitString.sampleList n
    let sub ← A n kProof kNode
    pure (findNodeHashCollisionPair gen (κ n) sub)

/-! ### 2. Strict-PPT Efficiency Certificates for Both CRHF Reductions -/

private theorem length_vidpfWordStep_seed_le (gen : List Bool → List Bool) (κ : ℕ)
    (st : VIDPFWordNode) (cw : VIDPFWordLevelCW) (dir : Bool) :
    (vidpfWordStep gen κ st cw dir).seed.length ≤ κ := by
  dsimp only [vidpfWordStep]
  cases dir <;> cases st.ctrl <;> simp

private theorem vidpfWordStep_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × VIDPFWordNode) × (VIDPFWordLevelCW × Bool) =>
        vidpfWordStep gen p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encVIDPFWordNode) (encProd encVIDPFWordLevelCW encBool))
      encVIDPFWordNode := by
  realize_ppt [vidpfWordStep]

private theorem vidpfWordEvalNode_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) × VIDPFWordQuery =>
        vidpfWordEvalNode gen x.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encVIDPFWordNode := by
  let encIn := encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
    encVIDPFWordQuery
  have hstep := vidpfWordStep_polyTime hgen
  unfold vidpfWordEvalNode
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encUnary)
    (encL := encList (encProd encVIDPFWordLevelCW encBool))
    (encB := encVIDPFWordNode)
    (encA := encProd encVIDPFWordLevelCW encBool)
    (encIn := encIn)
    (par := fun x => x.1.1)
    (list := fun x => (x.1.2.2.take x.2.depth).zip x.2.path)
    (init := fun x => ⟨x.1.2.1, b⟩)
    (step := fun κ st p => vidpfWordStep gen κ st p.1 p.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep
    (growth := fun x => 2 * x.1.1 + 2)
    (by
      simpa only [encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) ×
          VIDPFWordQuery => 2 * x.1.1 + 2) encIn encUnary).polyBounded_length)
    (fun x st p _ => by
      have hlen := length_vidpfWordStep_seed_le gen x.1.1 st p.1 p.2
      simp only [encVIDPFWordNode_apply, length_encProd, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

private theorem vidpfWordNodeProof_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List VIDPFWordLevelCW)) × VIDPFWordQuery =>
        vidpfWordNodeProof gen hNode x.1.1.2 x.1.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd (encProd encUnary encBits)
          (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encBits := by
  have _ := vidpfWordEvalNode_polyTime hgen b
  realize_ppt [vidpfWordNodeProof, vidpfWordOutPad, vidpfWordProofPad, defaultVIDPFWordLevelCW,
    encTripleBits]

private theorem vidpfWordNodeProofList_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × VIDPFWordSubmission =>
        vidpfWordNodeProofList gen hNode x.1.2 x.1.1 b
          (if b then x.2.seed₁ else x.2.seed₀) x.2.levels x.2.queries)
      (encProd (encProd encUnary encBits) encVIDPFWordSubmission)
      (encList encBits) := by
  have _ := vidpfWordNodeProof_polyTime hgen hHNode b
  realize_ppt [vidpfWordNodeProofList]

/-- Framed bit-string encoding of a VIDPF tree-consistency adversary's input
`(n, kProof, kNode)`. -/
abbrev encVIDPFAdvInput : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- **Strict-PPT certificate for `vidpfProofHashCollisionRed`**: whenever `gen`, `hNode`, and `κ`
are polynomial-time and `A` is uniform strict PPT, `vidpfProofHashCollisionRed` is a uniform strict
PPT `CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfProofHashCollisionRed
    {gen : List Bool → List Bool} {hNode : List Bool → List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfProofHashCollisionRed gen hNode κ A) := by
  have h0 := vidpfWordNodeProofList_polyTime hgen hHNode false
  have h1 := vidpfWordNodeProofList_polyTime hgen hHNode true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  unfold vidpfProofHashCollisionRed
  realize_ppt

/-- **Strict-PPT certificate for `vidpfNodeHashCollisionRed`**: whenever `gen` and `κ` are
polynomial-time and `A` is uniform strict PPT, `vidpfNodeHashCollisionRed` is a uniform strict PPT
`CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfNodeHashCollisionRed
    {gen : List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfNodeHashCollisionRed gen κ A) := by
  have _ := vidpfWordEvalNode_polyTime hgen false
  have _ := vidpfWordEvalNode_polyTime hgen true
  have hfind : ComputableInPolyTime
      (fun x : ℕ × VIDPFWordSubmission => findNodeHashCollisionPair gen x.1 x.2)
      (encProd encUnary encVIDPFWordSubmission) (encProd encBits encBits) := by
    realize_ppt [findNodeHashCollisionPair, isNodePadDivergent, vidpfWordOutPad,
      vidpfWordProofPad, encTripleBits]
  unfold vidpfNodeHashCollisionRed
  realize_ppt

/-! ### 3. Concrete and Asymptotic CRHF Tree-Consistency Reduction Theorems -/

private theorem zipWith_xor_eq_of_eq_length {a b c : List Bool}
    (ha : a.length = c.length) (hb : b.length = c.length)
    (h : List.zipWith xor a c = List.zipWith xor b c) : a = b := by
  have h1 := congrArg (fun l => List.zipWith xor l c) h
  simpa only [BitString.zipWith_xor_self_right a c ha,
    BitString.zipWith_xor_self_right b c hb] using h1

private theorem vidpfWordTreeInconsistent_implies_collision
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    {κ ν n : ℕ} (kNode kProof : List Bool) (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (sub : VIDPFWordSubmission)
    (hinc : vidpfWordTreeInconsistent gen hNode hProof ν kNode kProof κ sub = true) :
    isCollision hProof (fun _ _ => true) n kProof
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀
          sub.levels sub.queries))
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁
          sub.levels sub.queries)) = true ∨
      isCollision hNode (fun _ _ => true) n kNode
        (findNodeHashCollisionPair gen κ sub).1
        (findNodeHashCollisionPair gen κ sub).2 = true := by
  simp only [vidpfWordTreeInconsistent, vidpfWordSubmissionWellFormed, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hinc
  obtain ⟨⟨⟨hwfCW, hwfQ⟩, htagEq⟩, q0, hq0Mem, hq0Inc⟩ := hinc
  by_cases hproofDiff :
      vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀ sub.levels sub.queries ≠
        vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁ sub.levels sub.queries
  · left
    rw [isCollision_eq_true_iff]
    exact ⟨rfl, rfl, fun heq => hproofDiff ((encList encBits).injective heq), htagEq⟩
  · right
    push Not at hproofDiff
    have hpiEq := List.map_eq_map_iff.mp hproofDiff
    have hdiv0 : isNodePadDivergent gen κ sub q0 = true := by
      simp only [vidpfWordQueryInconsistent, Bool.or_eq_true, bne_iff_ne] at hq0Inc
      simpa only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
        bne_iff_ne] using hq0Inc.resolve_left (not_not.mpr (hpiEq q0 hq0Mem))
    obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨q0, hq0Mem, hdiv0⟩)
    have hqMem := List.mem_of_find?_eq_some hfind
    have hqDiv := List.find?_some hfind
    simp only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne] at hqDiv
    obtain ⟨hctrlEq, hpadDiff⟩ := hqDiv
    have hpi := hpiEq q hqMem
    simp only [vidpfWordNodeProof, hctrlEq] at hpi
    have hlt : q.depth - 1 < sub.levels.length :=
      Nat.sub_lt_left_of_lt_add (hwfQ q hqMem).1
        (Nat.add_comm sub.levels.length 1 ▸ Nat.lt_succ_of_le (hwfQ q hqMem).2)
    have hcwLen : (sub.levels.getD (q.depth - 1) defaultVIDPFWordLevelCW).proofCW.length = ν := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hwfCW _ (List.getElem_mem hlt)
    set in0 := encTripleBits (q.path.take q.depth ++
        [(vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).ctrl],
      vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed,
      vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed)
    set in1 := encTripleBits (q.path.take q.depth ++
        [(vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).ctrl],
      vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed,
      vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed)
    have hhashEq : hNode kNode in0 = hNode kNode in1 := by
      cases hct : (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).ctrl
      · simpa only [hct, Bool.false_eq_true, ↓reduceIte] using hpi
      · simp only [hct, ↓reduceIte] at hpi
        exact zipWith_xor_eq_of_eq_length ((hNodeLen _).trans hcwLen.symm)
          ((hNodeLen _).trans hcwLen.symm) hpi
    have hinNe : in0 ≠ in1 := fun heq =>
      let hpair := encTripleBits.injective heq
      hpadDiff.elim (fun h1 => h1 (congrArg (fun x => x.2.1) hpair))
        (fun h2 => h2 (congrArg (fun x => x.2.2) hpair))
    simp only [findNodeHashCollisionPair, hfind, hctrlEq, isCollision_eq_true_iff]
    exact ⟨trivial, trivial, hinNe, hhashEq⟩

/-- **Concrete CRHF reduction bound for VIDPF tree consistency:** for every adversary `A` and
security parameter `n`, whenever `hNode` has digest length `ν n` on `n`-bit keys, the probability
that `A` breaks VIDPF tree consistency is bounded by the sum of the collision-finding probabilities
of `vidpfProofHashCollisionRed` (against `hProof`) and `vidpfNodeHashCollisionRed` (against
`hNode`). -/
theorem vidpf_treeConsistency_succProbability_le
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (κ ν : ℕ → ℕ) (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) (n : ℕ)
    (hNodeLen : ∀ k m, k.length = n → (hNode k m).length = ν n) :
    Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n) ≤
      Game.succProbability (ProbComp.eval (collisionGame hProof (fun _ _ => true)
        (vidpfProofHashCollisionRed gen hNode κ A) n)) +
      Game.succProbability (ProbComp.eval (collisionGame hNode (fun _ _ => true)
        (vidpfNodeHashCollisionRed gen κ A) n)) := by
  let μ : PMF (List Bool × List Bool × VIDPFWordSubmission) :=
    ProbComp.eval do
      let kProof ← BitString.sampleList n
      let kNode ← BitString.sampleList n
      let sub ← A n kProof kNode
      pure (kProof, kNode, sub)
  let eInc (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    vidpfWordTreeInconsistent gen hNode hProof (ν n) t.2.1 t.1 (κ n) t.2.2
  let eProof (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    let f b sd := encList encBits
      (vidpfWordNodeProofList gen hNode t.2.1 (κ n) b sd t.2.2.levels t.2.2.queries)
    isCollision hProof (fun _ _ => true) n t.1 (f false t.2.2.seed₀) (f true t.2.2.seed₁)
  let eNode (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    let p := findNodeHashCollisionPair gen (κ n) t.2.2
    isCollision hNode (fun _ _ => true) n t.2.1 p.1 p.2
  have hG0 : vidpfTreeConsistencyGame gen hNode hProof κ ν A n =
      μ.bind (fun t => PMF.pure (eInc t)) := by
    simp only [vidpfTreeConsistencyGame, μ, eInc, pmf_norm, PMF.bind_bind, PMF.pure_bind]
  have hG1 : ProbComp.eval (collisionGame hProof (fun _ _ => true)
      (vidpfProofHashCollisionRed gen hNode κ A) n) = μ.bind (fun t => PMF.pure (eProof t)) := by
    simp only [collisionGame, vidpfProofHashCollisionRed, μ, eProof, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
  have hG2 : ProbComp.eval (collisionGame hNode (fun _ _ => true)
      (vidpfNodeHashCollisionRed gen κ A) n) = μ.bind (fun t => PMF.pure (eNode t)) := by
    simp only [collisionGame, vidpfNodeHashCollisionRed, μ, eNode, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
  have henn : (μ.bind (fun t => PMF.pure (eInc t))) true ≤
      (μ.bind (fun t => PMF.pure (eProof t))) true +
      (μ.bind (fun t => PMF.pure (eNode t))) true := by
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun t => ?_
    by_cases hμ0 : μ t = 0
    · simp [hμ0]
    · have hkLen : t.2.1.length = n := by
        have hsupp := (PMF.mem_support_iff μ t).mpr hμ0
        supp_cases hsupp [μ] with ⟨_, _, kNode, hkNode, _, _, rfl⟩
        exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hkNode)
      rw [← mul_add]
      gcongr
      cases h : eInc t
      · simp
      · exact (vidpfWordTreeInconsistent_implies_collision (n := n) gen hNode hProof t.2.1 t.1
          (fun m => hNodeLen t.2.1 m hkLen) t.2.2 h).elim
          (fun hp => by simp [eProof, hp]) (fun hn => by simp [eNode, hn])
  rw [hG0, hG1, hG2, ← NNReal.coe_le_coe, NNReal.coe_add]
  simp only [Game.coe_succProbability]
  ennreal_to_real using henn

/-- **Asymptotic VIDPF Tree-Consistency Theorem (from standard `CollisionResistant`):**
if `hProof` and `hNode` are collision-resistant hash families (`CollisionResistant`), `gen`,
`hNode`, and `κ` are computable in polynomial time, and `hNode` has digest length `ν n` on `n`-bit
keys, then every uniform strict-PPT adversary `A` has negligible probability of producing a
tree-inconsistent Mastic VIDPF submission that passes `H_proof` verification. -/
theorem vidpf_treeConsistency_negligible_of_crhf
    {gen : List Bool → List Bool} {hNode hProof : List Bool → List Bool → List Bool}
    {κ ν : ℕ → ℕ} (hCRProof : CollisionResistant hProof) (hCRNode : CollisionResistant hNode)
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hNodeLen : ∀ n k m, k.length = n → (hNode k m).length = ν n)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    Negligible (fun n =>
      Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n)) := by
  have hneg1 := hCRProof.negligible (vidpfProofHashCollisionRed gen hNode κ A)
    (isPPT_vidpfProofHashCollisionRed hgen hHNode hκ hA)
  have hneg2 := hCRNode.negligible (vidpfNodeHashCollisionRed gen κ A)
    (isPPT_vidpfNodeHashCollisionRed hgen hκ hA)
  negligible using fun n =>
    vidpf_treeConsistency_succProbability_le gen hNode hProof κ ν A n (hNodeLen n)

/-! ### 4. Mastic (`VIDPF + FLP`) Single-Report Malformed-Input Robustness -/

section MasticValidity

variable {F : Type} [Ring F] {κ n inputLen numMul ν : ℕ}

/-- Information-theoretic level-`0` FLP validity plus additive parent-child weight-conservation
predicate for `masticVDAF` on `queries`; this predicate does **not** enforce off-path pad
consistency or single-active-path structure (full Mastic robustness is tracked in `#18410`).
Specifically, it requires:
1. the VIDPF-derived level-`0` weight vector `vidpfRootWeightShare false k₀ +
   vidpfRootWeightShare true k₁` satisfies the FLP validity circuit `flp.circuit.Valid`, and
2. exact parent-child additive weight conservation holds at every ancestor edge along `queries`:
   for all `q ∈ queries` and `j < q.level` (with `k = j`, `k' = j + 1`),
   `E(child_false, k') + E(child_true, k') = E(q.path, k)`. -/
@[expose] def masticRootConservationValid (prg : VIDPFPRG κ)
    (convert : BitString κ → (Fin inputLen → F))
    (flp : FLP F inputLen numMul)
    (queries : List (VIDPFQuery (n + 1)))
    (_nonce : Unit)
    (pubShare : MasticPublicShare F κ (n + 1) inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ numMul) : Prop :=
  let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
  let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
  flp.circuit.Valid (vidpfRootWeightShare prg convert false k₀ +
    vidpfRootWeightShare prg convert true k₁) ∧
  ∀ q ∈ queries, ∀ j : Fin q.level.val,
    let k : Fin (n + 1) := ⟨j.val, Nat.lt_trans j.isLt q.level.isLt⟩
    let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
    (vidpfEvalLevel prg convert false k₀ (Function.update q.path k' false) k' +
      vidpfEvalLevel prg convert true k₁ (Function.update q.path k' false) k') +
    (vidpfEvalLevel prg convert false k₀ (Function.update q.path k' true) k' +
      vidpfEvalLevel prg convert true k₁ (Function.update q.path k' true) k') =
    vidpfEvalLevel prg convert false k₀ q.path k +
      vidpfEvalLevel prg convert true k₁ q.path k

/-- **Conditional algebraic output step:** given `masticRootConservationValid` together with
explicit off-path cancellation hypotheses forcing at least one child to evaluate to `0` at level `0`
(`hroot`) and at every checked sibling pair along `queries` (`hsingle`), every queried output at
every depth `0..n` is either `0` or equal to the FLP-valid level-`0` root weight `w`. This is a
purely algebraic step — not an unqualified robustness theorem — since `hroot` and `hsingle` are
supplied externally (full computational Mastic robustness is tracked in `#18410`). -/
theorem mastic_outputs_of_rootConservation_and_singleActivePath
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (flp : FLP F inputLen numMul)
    (queries : List (VIDPFQuery (n + 1)))
    (pubShare : MasticPublicShare F κ (n + 1) inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ numMul)
    (hvalid : masticRootConservationValid prg convert flp queries () pubShare inShares)
    (hroot :
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
      vidpfEvalLevel prg convert false k₀ (fun _ => false) 0 +
        vidpfEvalLevel prg convert true k₁ (fun _ => false) 0 = 0 ∨
      vidpfEvalLevel prg convert false k₀ (fun _ => true) 0 +
        vidpfEvalLevel prg convert true k₁ (fun _ => true) 0 = 0)
    (hsingle :
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
      ∀ q ∈ queries, ∀ j : Fin q.level.val,
        let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
        vidpfEvalLevel prg convert false k₀ (Function.update q.path k' false) k' +
          vidpfEvalLevel prg convert true k₁ (Function.update q.path k' false) k' = 0 ∨
        vidpfEvalLevel prg convert false k₀ (Function.update q.path k' true) k' +
          vidpfEvalLevel prg convert true k₁ (Function.update q.path k' true) k' = 0) :
    let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
      ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
    let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
      ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
    let w := vidpfRootWeightShare prg convert false k₀ +
      vidpfRootWeightShare prg convert true k₁
    flp.circuit.Valid w ∧
    ∀ q ∈ queries,
      let out := vidpfEvalLevel prg convert false k₀ q.path q.level +
        vidpfEvalLevel prg convert true k₁ q.path q.level
      out = 0 ∨ out = w := by
  let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
  let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
  let E (x : Fin (n + 1) → Bool) (k : Fin (n + 1)) : Fin inputLen → F :=
    vidpfEvalLevel prg convert false k₀ x k + vidpfEvalLevel prg convert true k₁ x k
  let w := vidpfRootWeightShare prg convert false k₀ + vidpfRootWeightShare prg convert true k₁
  have hwEq : E (fun _ => false) 0 + E (fun _ => true) 0 = w := by
    simp only [w, E, vidpfRootWeightShare]
    abel
  have hpick {a b c : Fin inputLen → F} (hsum : a + b = c) (hz : a = 0 ∨ b = 0) :
      (a = 0 ∨ a = c) ∧ (b = 0 ∨ b = c) := by
    rcases hz with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr (by simpa only [zero_add] using hsum)⟩
    · exact ⟨Or.inr (by simpa only [add_zero] using hsum), Or.inl rfl⟩
  refine ⟨hvalid.1, fun q hq => ?_⟩
  suffices hstep : ∀ m (hm : m ≤ q.level.val),
      E q.path ⟨m, Nat.lt_of_le_of_lt hm q.level.isLt⟩ = 0 ∨
      E q.path ⟨m, Nat.lt_of_le_of_lt hm q.level.isLt⟩ = w by
    simpa only [Fin.eta] using hstep q.level.val (le_refl _)
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : ∀ i : Fin (n + 1), i.val ≤ (0 : Fin (n + 1)).val → q.path i = q.path 0 :=
      fun i hi => congrArg q.path (Fin.ext (Nat.eq_zero_of_le_zero hi))
    have hcongr : E q.path 0 = E (fun _ => q.path 0) 0 := by
      simp only [E, vidpfEvalLevel_congr prg convert false k₀ h0,
        vidpfEvalLevel_congr prg convert true k₁ h0]
    obtain ⟨hF, hT⟩ := hpick hwEq hroot
    change E q.path 0 = 0 ∨ E q.path 0 = w
    rw [hcongr]
    cases q.path 0
    · exact hF
    · exact hT
  | succ m ih =>
    intro hm
    let j : Fin q.level.val := ⟨m, hm⟩
    let k : Fin (n + 1) := ⟨m, Nat.lt_trans j.isLt q.level.isLt⟩
    let k' : Fin (n + 1) := ⟨m + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
    obtain ⟨hF, hT⟩ := hpick
      (a := E (Function.update q.path k' false) k')
      (b := E (Function.update q.path k' true) k')
      (c := E q.path k) (hvalid.2 q hq j) (hsingle q hq j)
    have hcur : E q.path k' = 0 ∨ E q.path k' = E q.path k := by
      cases hqb : q.path k'
      · have hself : Function.update q.path k' false = q.path := by
          rw [← hqb, Function.update_eq_self]
        simpa only [hself] using hF
      · have hself : Function.update q.path k' true = q.path := by
          rw [← hqb, Function.update_eq_self]
        simpa only [hself] using hT
    rcases hcur with hz | heq
    · exact Or.inl hz
    · exact heq.symm ▸ ih (Nat.le_of_lt hm)

/-- **Conditional closure-consistency output corollary:** wires `vidpf_closureQueries_offPath_zero`
into `mastic_outputs_of_rootConservation_and_singleActivePath`. Under
`masticRootConservationValid`, whenever same-control-bit `outPad` consistency holds across
`vidpfClosureQueries queries` and at most one sibling is active (`ctrl₀ = ctrl₁` on at least one
child) at level `0` and at every checked depth-`≥ 1` sibling pair, every queried output at depth
`0..n` is either `0` or equal to the FLP-valid level-`0` root weight `w`. This remains a
conditional corollary (not an unqualified robustness theorem): bridging `tagOk = true` to pad
consistency and ruling out two-active-sibling splits via 4-XOR soundness of `H_node` are tracked
under `#18410`. -/
theorem mastic_outputs_of_rootConservation_and_closureConsistency
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (flp : FLP F inputLen numMul)
    (queries : List (VIDPFQuery (n + 1)))
    (pubShare : MasticPublicShare F κ (n + 1) inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ numMul)
    (hvalid : masticRootConservationValid prg convert flp queries () pubShare inShares)
    (hconsistent :
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
      ∀ q ∈ vidpfClosureQueries queries,
        (vidpfEvalNode prg false k₀ q.path q.level).ctrl =
          (vidpfEvalNode prg true k₁ q.path q.level).ctrl →
        prg.outPad (vidpfEvalNode prg false k₀ q.path q.level).seed =
          prg.outPad (vidpfEvalNode prg true k₁ q.path q.level).seed)
    (hrootCtrl :
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
      (vidpfEvalNode prg false k₀ (fun _ => false) 0).ctrl =
        (vidpfEvalNode prg true k₁ (fun _ => false) 0).ctrl ∨
      (vidpfEvalNode prg false k₀ (fun _ => true) 0).ctrl =
        (vidpfEvalNode prg true k₁ (fun _ => true) 0).ctrl)
    (hsibCtrl :
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
        ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
      ∀ q ∈ queries, ∀ j : Fin q.level.val,
        let k' : Fin (n + 1) := ⟨j.val + 1, Nat.lt_of_le_of_lt j.isLt q.level.isLt⟩
        (vidpfEvalNode prg false k₀ (Function.update q.path k' false) k').ctrl =
          (vidpfEvalNode prg true k₁ (Function.update q.path k' false) k').ctrl ∨
        (vidpfEvalNode prg false k₀ (Function.update q.path k' true) k').ctrl =
          (vidpfEvalNode prg true k₁ (Function.update q.path k' true) k').ctrl) :
    let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
      ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
    let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν :=
      ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
    let w := vidpfRootWeightShare prg convert false k₀ +
      vidpfRootWeightShare prg convert true k₁
    flp.circuit.Valid w ∧
    ∀ q ∈ queries,
      let out := vidpfEvalLevel prg convert false k₀ q.path q.level +
        vidpfEvalLevel prg convert true k₁ q.path q.level
      out = 0 ∨ out = w := by
  obtain ⟨hroot, hsingle⟩ := vidpf_closureQueries_offPath_zero prg convert
    ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩ ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
    rfl queries hconsistent hrootCtrl hsibCtrl
  exact mastic_outputs_of_rootConservation_and_singleActivePath prg convert flp queries
    pubShare inShares hvalid hroot hsingle

end MasticValidity

section MasticRobustness

variable {F Tag : Type} [Field F] [Fintype F] [DecidableEq F] [DecidableEq Tag]
variable {κ n inputLen numMul ν : ℕ}

/-- **Information-theoretic level-`0` FLP + conservation preparation robustness
(`VDAF.IsSingleReportPrepRobust`):** proves `(masticVDAF ...).IsSingleReportPrepRobust` against
`masticRootConservationValid prg convert flp` at soundness error `flp.soundnessError`
unconditionally in `nodeHash` and `proofHash` (without consuming `tagOk = true`; does not enforce
off-path pad consistency, single-active-path structure, or batch refinement; full Mastic robustness
is tracked in `#18410`). Against any malformed `(pubShare, inShares)`:
1. Honest aggregators never disagree (`disagreementGame` has success probability
   `0 ≤ flp.soundnessError`).
2. Whenever `masticRootConservationValid` fails on `queries`:
   - if parent-child additive weight conservation fails on any queried ancestor edge, preparation
     rejects deterministically with acceptance probability `0 ≤ flp.soundnessError`;
   - if parent-child conservation holds and the level-`0` root weight violates `flp.circuit.Valid`,
     the probability over uniform `r ←$ flp.Challenge` that either honest aggregator accepts is at
     most `flp.soundnessError` (`(2 * numMul) / (|F| - numMul)`). -/
theorem mastic_rootConservation_robustness_le
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    (masticVDAF (n := n) prg convert nodeHash proofHash flp).IsSingleReportPrepRobust
      (masticRootConservationValid prg convert flp) flp.soundnessError where
  disagreement_le := by
    intro queries _ pub inShares
    have hconst : ∀ r : flp.Challenge,
        (!((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
          inShares).consistent) = false := by
      intro r
      have hrun := mastic_runPrep_eq prg convert nodeHash proofHash flp r queries pub inShares
      simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted,
        VDAF.PrepTranscript.anyAccepted, hrun]
      split_ifs <;> simp
    have hgame : (masticVDAF prg convert nodeHash proofHash flp).disagreementGame queries () pub
        inShares = PMF.pure false := by
      simp only [VDAF.disagreementGame, pmf_norm, hconst, PMF.bind_const]
    simp only [hgame, Game.succProbability_pure_false, zero_le]
  invalidAccept_le := by
    intro queries _ pub inShares hinvalid
    let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩
    let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
    let w := vidpfRootWeightShare prg convert false k₀ + vidpfRootWeightShare prg convert true k₁
    let π := (inShares 0).flpProofShare + (inShares 1).flpProofShare
    let tagOk := vidpfVerify prg nodeHash proofHash k₀ k₁ (vidpfClosureQueries queries)
    let consOk := decide (vidpfConservationShare prg convert false k₀ queries =
      vidpfConservationShare prg convert true k₁ queries)
    have hpoint : ∀ r : flp.Challenge,
        ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
          inShares).anyAccepted = (tagOk && consOk && flp.decide r.val (flp.query r.val w π)) := by
      intro r
      have hrun := mastic_runPrep_eq prg convert nodeHash proofHash flp r queries pub inShares
      simp only [VDAF.PrepTranscript.anyAccepted, hrun]
      dsimp only [k₀, k₁, w, π, tagOk, consOk]
      split_ifs with h
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h]
    cases hgate : (tagOk && consOk)
    · have hgame : (masticVDAF prg convert nodeHash proofHash flp).invalidAcceptGame queries () pub
          inShares = PMF.pure false := by
        simp only [VDAF.invalidAcceptGame, pmf_norm, hpoint, hgate, Bool.false_and, PMF.bind_const]
      simp only [hgame, Game.succProbability_pure_false, zero_le]
    · have hconsProp :=
        (vidpf_conservationShare_eq_iff prg convert k₀ k₁ queries).mp
          (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hgate).2)
      have hwInvalid : ¬ flp.circuit.Valid w := fun hw => hinvalid ⟨hw, hconsProp⟩
      have hgame : (masticVDAF prg convert nodeHash proofHash flp).invalidAcceptGame queries () pub
          inShares = flp.verifyGame w π := by
        simp only [VDAF.invalidAcceptGame, FLP.verifyGame, pmf_norm, hpoint, hgate, Bool.true_and]
        rfl
      rw [hgame]
      exact flp.succProbability_verifyGame_le hwInvalid π

/-- Ablation of `masticVDAF` that omits the parent-child additive weight-conservation check in
`prepNext`, checking only VIDPF `H_proof` tag agreement (even over `vidpfClosureQueries`) and
level-`0` FLP validity. Used to witness that parent-child conservation checking is necessary to
block probability-`1` acceptance of FLP-invalid outputs at depth `k ≥ 1`. -/
@[expose] noncomputable def level0OnlyMasticVDAF
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    VDAF 2 (MasticMeasurement F (n + 1) inputLen) (List (VIDPFQuery (n + 1))) flp.Challenge Unit
      (MasticPublicShare F κ (n + 1) inputLen ν) (MasticInputShare F κ numMul)
      (MasticPrepState F Tag inputLen) (MasticPrepShare F Tag inputLen) (MasticPrepMessage F)
      (List (Fin inputLen → F)) (List (Fin inputLen → F)) (List (Fin inputLen → F)) :=
  { masticVDAF prg convert nodeHash proofHash flp with
    prepNext := fun st msg =>
      if msg.vidpfTagsMatch && flp.decide st.verifyKey msg.flpMsg then
        .finish st.queryOutShares
      else
        .reject }

/-- **Defensive ablation witness (unchecked higher-level `outCW`):**
for any depth `n + 1`, any query list containing a query `qStar` at depth `≥ 1`, and any
FLP-valid level-`0` weight `wOk` paired with a distinct higher-level weight `wBad ≠ wOk`, honest
VIDPF keys generated with per-level payload `β 0 = wOk` and `β k = wBad` (`k ≥ 1`) plus an honest
FLP proof for `wOk`:
1. violate `masticRootConservationValid`;
2. reconstruct `wBad` at `qStar`;
3. are accepted by `level0OnlyMasticVDAF` with exact probability `1` (zero hash collisions, even
   when `vidpfTreeTag` checks `vidpfClosureQueries`); and
4. are rejected deterministically by `masticVDAF` (acceptance probability `0`). -/
theorem level0OnlyMastic_higherLevel_invalid_accept_prob_one
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul)
    (queries : List (VIDPFQuery (n + 1)))
    (qStar : VIDPFQuery (n + 1)) (hqMem : qStar ∈ queries) (hqLvl : 1 ≤ qStar.level.val)
    (wOk wBad : Fin inputLen → F)
    (hOk : flp.circuit.Valid wOk) (hne : wBad ≠ wOk) :
    ∃ (pub : MasticPublicShare F κ (n + 1) inputLen ν)
      (inShares : Fin 2 → MasticInputShare F κ numMul),
      let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩
      let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
      ¬ masticRootConservationValid prg convert flp queries () pub inShares ∧
      vidpfEvalLevel prg convert false k₀ qStar.path qStar.level +
        vidpfEvalLevel prg convert true k₁ qStar.path qStar.level = wBad ∧
      Game.succProbability
        ((level0OnlyMasticVDAF (n := n) prg convert nodeHash proofHash flp).invalidAcceptGame
          queries () pub inShares) = 1 ∧
      Game.succProbability
        ((masticVDAF (n := n) prg convert nodeHash proofHash flp).invalidAcceptGame
          queries () pub inShares) = 0 := by
  let β : Fin (n + 1) → (Fin inputLen → F) := fun i => if i.val = 0 then wOk else wBad
  let gen := vidpfGenOfSeeds prg convert nodeHash 0 0 qStar.path β
  obtain ⟨π, hπ⟩ := PMF.support_nonempty (ProbComp.eval (flp.prove wOk))
  let pub : MasticPublicShare F κ (n + 1) inputLen ν := ⟨gen.1.pub⟩
  let inShares : Fin 2 → MasticInputShare F κ numMul := fun j => ⟨0, if j = 0 then 0 else π⟩
  have heval (x : Fin (n + 1) → Bool) (lvl : Fin (n + 1)) :
      vidpfEvalLevel prg convert false ⟨0, pub.vidpfPub⟩ x lvl +
        vidpfEvalLevel prg convert true ⟨0, pub.vidpfPub⟩ x lvl =
        pointFn (vidpfPrefixBits qStar.path lvl) (β lvl) (vidpfPrefixBits x lvl) :=
    vidpf_evalLevel_correct_of_seeds prg convert nodeHash 0 0 qStar.path x β lvl
  have hwOk : vidpfRootWeightShare prg convert false ⟨0, pub.vidpfPub⟩ +
      vidpfRootWeightShare prg convert true ⟨0, pub.vidpfPub⟩ = wOk := by
    simpa only [pub, gen, vidpfGenOfSeeds, β, Fin.val_zero, ↓reduceIte] using
      vidpf_rootWeightShare_correct prg convert nodeHash 0 0 qStar.path β
  have htagEq :
      vidpfTreeTag prg nodeHash proofHash false ⟨0, pub.vidpfPub⟩ (vidpfClosureQueries queries) =
      vidpfTreeTag prg nodeHash proofHash true ⟨0, pub.vidpfPub⟩ (vidpfClosureQueries queries) :=
    of_decide_eq_true (vidpf_verify_honest prg convert nodeHash proofHash 0 0 qStar.path β
      (vidpfClosureQueries queries))
  have hinvalid : ¬ masticRootConservationValid prg convert flp queries () pub inShares := by
    intro hvalid
    let k1 : Fin (n + 1) := ⟨1, Nat.lt_of_le_of_lt hqLvl qStar.level.isLt⟩
    have hcons := hvalid.2 qStar hqMem ⟨0, hqLvl⟩
    dsimp only [inShares] at hcons
    rw [heval, heval, heval, pointFn_self] at hcons
    have hiff (b : Bool) :
        vidpfPrefixBits (Function.update qStar.path k1 b) k1 = vidpfPrefixBits qStar.path k1 ↔
        b = qStar.path k1 :=
      ⟨fun h => by
          simpa only [Function.update_self] using vidpfPrefixBits_eq_iff.mp h k1 (le_refl _),
       fun hb => by rw [hb, Function.update_eq_self]⟩
    dsimp only [k1] at hiff
    simp only [β, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, pointFn, hiff] at hcons
    cases hqb : qStar.path k1 <;>
      exact hne (by simpa only [k1, hqb, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        add_zero, zero_add] using hcons)
  have hconsNe : vidpfConservationShare prg convert false ⟨0, pub.vidpfPub⟩ queries ≠
      vidpfConservationShare prg convert true ⟨0, pub.vidpfPub⟩ queries := fun hc =>
    hinvalid ⟨hwOk.symm ▸ hOk,
      (vidpf_conservationShare_eq_iff prg convert ⟨0, pub.vidpfPub⟩ ⟨0, pub.vidpfPub⟩ queries).mp
        hc⟩
  refine ⟨pub, inShares, hinvalid,
    by simpa only [inShares, pointFn_self, β, show qStar.level.val ≠ 0 by omega, ↓reduceIte]
      using heval qStar.path qStar.level, ?_, ?_⟩
  · simp only [VDAF.invalidAcceptGame, VDAF.runPrep, VDAF.runPrepSteps, level0OnlyMasticVDAF,
      masticVDAF, VDAF.sequenceFin_some, VDAF.PrepTranscript.anyAccepted, pmf_norm, decide_true,
      inShares, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      show decide ((0 : Fin 2) = 1) = false by decide, ← flp.query_add, zero_add, htagEq, hwOk,
      flp.decide_query_of_mem_support_prove hOk hπ, Bool.and_self, VDAF.PrepStep.toFinish?,
      Option.isSome_some, exists_const, PMF.bind_const, Game.succProbability_pure_true]
  · simp only [VDAF.invalidAcceptGame, VDAF.PrepTranscript.anyAccepted, pmf_norm,
      mastic_runPrep_eq prg convert nodeHash proofHash flp _ queries pub inShares, inShares,
      decide_eq_false hconsNe, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none, exists_const, decide_false, PMF.bind_const,
      Game.succProbability_pure_false]

end MasticRobustness

/-! ### 5. Inline Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `vidpf_treeConsistency_negligible_of_crhf`: a polynomial-time hash
family whose digest length `ν n = n` genuinely grows with key length `k.length = n` satisfies
`hHNode` and `hNodeLen` simultaneously. -/
private example {hProof : List Bool → List Bool → List Bool}
    (hCRProof : CollisionResistant hProof)
    (hCRNode : CollisionResistant fun k m =>
      List.zipWith xor k (m.take k.length ++ List.replicate (k.length - m.length) false)) :
    Negligible (fun n => Game.succProbability
      (vidpfTreeConsistencyGame (fun w => w ++ w ++ w ++ w ++ [false, false])
        (fun k m =>
          List.zipWith xor k (m.take k.length ++ List.replicate (k.length - m.length) false))
        hProof (fun n => n) (fun n => n)
        (fun _ _ _ => pure ⟨[], [], [], []⟩) n)) :=
  vidpf_treeConsistency_negligible_of_crhf hCRProof hCRNode
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun n k m hk => by simp [hk]; omega)
    (fun _ _ _ => pure ⟨[], [], [], []⟩) (by realize_ppt)

/-- Concrete non-vacuity witness for `masticVDAF`, `mastic_correct`,
`mastic_rootConservation_robustness_le`, and `level0OnlyMastic_higherLevel_invalid_accept_prob_one`
on `ZMod 17` (`prio3CountCircuit`, `numMul = 1`, depth `2`, soundness error `2 / 16 = 1 / 8 < 1`,
exhibiting higher-level `outCW` tampering with `wOk = 1` and `wBad = 2`). -/
private example (prg : VIDPFPRG 2) (convert : BitString 2 → (Fin 1 → ZMod 17))
    (nodeHash : VIDPFNodeHash 2 2) (proofHash : List (BitString 2) → BitString 2) :
    let flp : FLP (ZMod 17) 1 1 :=
      { circuit := prio3CountCircuit (ZMod 17)
        pts := Fin.cases 0 (fun _ => 1)
        pts_injective := by decide }
    let qStar : VIDPFQuery 2 := ⟨1, ![true, true]⟩
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    (masticVDAF (n := 1) prg convert nodeHash proofHash flp).IsCorrect
      (fun _ m => flp.circuit.Valid m.weight) masticAggFn ∧
    (masticVDAF (n := 1) prg convert nodeHash proofHash flp).IsSingleReportPrepRobust
      (masticRootConservationValid prg convert flp) flp.soundnessError ∧
    (flp.soundnessError : ℝ) < 1 ∧
    ∃ (pub : MasticPublicShare (ZMod 17) 2 2 1 2)
      (inShares : Fin 2 → MasticInputShare (ZMod 17) 2 1),
      let k₀ : VIDPFKey 2 2 (Fin 1 → ZMod 17) 2 := ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩
      let k₁ : VIDPFKey 2 2 (Fin 1 → ZMod 17) 2 := ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
      ¬ masticRootConservationValid prg convert flp [qStar] () pub inShares ∧
      vidpfEvalLevel prg convert false k₀ qStar.path qStar.level +
        vidpfEvalLevel prg convert true k₁ qStar.path qStar.level = (fun _ => (2 : ZMod 17)) ∧
      Game.succProbability
        ((level0OnlyMasticVDAF (n := 1) prg convert nodeHash proofHash flp).invalidAcceptGame
          [qStar] () pub inShares) = 1 ∧
      Game.succProbability
        ((masticVDAF (n := 1) prg convert nodeHash proofHash flp).invalidAcceptGame
          [qStar] () pub inShares) = 0 := by
  let flp : FLP (ZMod 17) 1 1 :=
    { circuit := prio3CountCircuit (ZMod 17)
      pts := Fin.cases 0 (fun _ => 1)
      pts_injective := by decide }
  have h21 : (2 : ZMod 17) ≠ 1 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hOk : flp.circuit.Valid (fun _ => (1 : ZMod 17)) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inr rfl)
  have hne : (fun _ : Fin 1 => (2 : ZMod 17)) ≠ (fun _ => 1) :=
    fun h => h21 (congrFun h 0)
  have hlt : (flp.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]
    norm_num
  exact ⟨mastic_correct prg convert nodeHash proofHash flp,
    mastic_rootConservation_robustness_le prg convert nodeHash proofHash flp,
    hlt,
    level0OnlyMastic_higherLevel_invalid_accept_prob_one (n := 1) prg convert nodeHash proofHash flp
      [⟨1, ![true, true]⟩] ⟨1, ![true, true]⟩ List.mem_cons_self (le_refl 1)
      (fun _ => 1) (fun _ => 2) hOk hne⟩

end Cslib.Crypto.Protocols.DAP
