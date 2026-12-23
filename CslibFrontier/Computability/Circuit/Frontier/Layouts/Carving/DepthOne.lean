/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.LevelZero
import CslibFrontier.Computability.Circuit.Frontier.Layouts.CappedCompression
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.OffMedian
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Foundations.Probability.WeightedSecondMoment
import CslibFrontier.Tactic.LinarithCast

/-!
# Depth-one `CappedCompression` symmetric bisection

Given a subset `X ⊆ V` of a finite loopless cubic multigraph `G` in which every vertex has at most
one incident edge in `G.edgeCut X`, the induced subgraph `H = G.induce X` has minimum degree at
least `2` and maximum degree at most `3`. Compressing `H` with vertex weights
`w(x) = 1 + |inc_G(x) ∩ ∂X| ≤ 2` and weight cap `M` to saturation yields a loopless subcubic
quotient multigraph `Q` whose degree-`1`/`2` block count is `O(|V| / M)` and whose degree-`3`
block count satisfies `#Q₃ + |∂X| ≤ |X| + #Q_{1,2}`
(`CappedCompression.card_deg_three_add_le_of_two_le_deg`).

Pairing a symmetric (`t = 0`) Gaussian cut on degree-`3` blocks with independent fair Gaussian
signs on low-degree blocks places every block on each side with probability `1 / 2`. Applying
second-moment concentration (`WeightedSecondMoment`) simultaneously to block vertex weights,
block boundary weights, and degree-`3` straddling counts produces a `BoundedBisection`
`X = X₁ ⊔ X₂` with `|Xᵢ| ≤ |X| / 2 + η |V|` and
`|G.edgeCut Xᵢ| ≤ lyap gaussianCoefficient G X + (δ / 2) |V|`.

## Main results

* `Cslib.Circuits.Frontier.Carving.bisect_compressed_zero`: depth-one symmetric bisection of any
  subset `X` with at most one boundary edge per vertex.

## Implementation notes

The paired product measure `pairedGaussian` and quotient degree-filter finsets `lowDegVertices`
and `degThreeVertices` are named private helpers, eliminating repeated `Measure.pi` terms and
`let`-bindings in intermediate lemma statements. All quotient compression machinery stays private
behind the single public bisection endpoint `bisect_compressed_zero`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Carving

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-! ### Paired Gaussian events on a subcubic quotient multigraph -/

section PairedGaussian

variable {β ε : Type*}

/-- Product of independent pairs of standard Gaussian coordinates indexed by `β`. -/
private noncomputable abbrev pairedGaussian (β : Type*) [Fintype β] : Measure (β → ℝ × ℝ) :=
  Measure.pi fun _ : β => (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- First-coordinate projection of a paired Gaussian sample. -/
private abbrev fstProj (ω : β → ℝ × ℝ) : β → ℝ :=
  fun B => (ω B).1

/-- Projecting each block coordinate `(g, h) ↦ g` preserves the product Gaussian law. -/
private theorem measurePreserving_fstProj [Fintype β] :
    MeasurePreserving (fstProj (β := β)) (pairedGaussian β)
      (Measure.pi fun _ : β => gaussianReal 0 1) :=
  ⟨by fun_prop, by
    simpa [fstProj, pairedGaussian, Measure.fst_prod] using
      Measure.pi_map_pi (μ := fun _ : β => (gaussianReal 0 1).prod (gaussianReal 0 1))
        (f := fun _ (z : ℝ × ℝ) => z.1) fun _ => measurable_fst.aemeasurable⟩

/-- Vertices of `Q` having degree `1` or `2`. -/
private noncomputable def lowDegVertices [Fintype β] (Q : Multigraph β ε) : Finset β :=
  open Classical in
  Finset.univ.filter fun B : β => 1 ≤ (Q.incidenceSet B).ncard ∧ (Q.incidenceSet B).ncard ≤ 2

/-- Vertices of `Q` having degree `3`. -/
private noncomputable def degThreeVertices [Fintype β] (Q : Multigraph β ε) : Finset β :=
  open Classical in
  Finset.univ.filter fun B : β => (Q.incidenceSet B).ncard = 3

/-- Symmetric (`t = 0`) side event on a subcubic multigraph `Q`: degree-`3` vertices follow the
Gaussian `lowSide` score using the first coordinate, while lower-degree vertices use an independent
fair sign `(ω B).2 < 0`. -/
private noncomputable def blockSideEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) : Set (β → ℝ × ℝ) :=
  if (Q.incidenceSet B).ncard = 3 then
    fstProj ⁻¹' {ω | B ∈ lowSide Q (edgeScore Q q R ω) 0}
  else
    (Prod.snd ∘ Function.eval B) ⁻¹' Iio 0

/-- Measurability of `blockSideEvent`. -/
private theorem measurableSet_blockSideEvent [Fintype β] [Finite ε]
    (Q : Multigraph β ε) (q : ℝ) (R : ℕ) (B : β) :
    MeasurableSet (blockSideEvent Q q R B) := by
  dsimp only [blockSideEvent]
  split_ifs
  · exact (measurableSet_lowSide Q q R 0 B).preimage (by fun_prop)
  · exact measurableSet_Iio.preimage (by fun_prop)

/-- Locality of `blockSideEvent`: depends only on coordinates inside `closedBall _ B (R + 1)`. -/
private theorem dependsOn_blockSideEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) :
    DependsOn (· ∈ blockSideEvent Q q R B) (closedBall Q.toSimpleGraph B (R + 1)) := by
  intro ω₁ ω₂ hω
  dsimp only [blockSideEvent]
  split_ifs
  · exact dependsOn_lowSide Q q R 0 B fun z hz => congrArg Prod.fst (hω z hz)
  · simp [congrArg Prod.snd (hω B (by simp [closedBall]))]

/-- Every vertex `B` of a loopless subcubic multigraph enters `blockSideEvent` with probability
`1 / 2`. -/
private theorem measureReal_blockSideEvent_eq_half [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (B : β) :
    (pairedGaussian β).real (blockSideEvent Q q R B) = 1 / 2 := by
  dsimp only [blockSideEvent]
  split_ifs with hdegB
  · rw [measurePreserving_fstProj.measureReal_preimage
      (measurableSet_lowSide Q q R 0 B).nullMeasurableSet]
    exact measureReal_lowSide_zero_eq_half hloop hdeg hq (by linarith) hρ hdegB
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [(MeasurePreserving.comp ⟨measurable_snd, Measure.snd_prod⟩
        (measurePreserving_eval _ B)).measureReal_preimage measurableSet_Iio.nullMeasurableSet,
      measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_gaussianReal_zero_zero one_ne_zero]
    norm_num

/-- Straddling event on degree-`3` vertices of a subcubic multigraph under the paired Gaussian
sample (empty on vertices of degree `< 3`). -/
private noncomputable def blockStradEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) : Set (β → ℝ × ℝ) :=
  if (Q.incidenceSet B).ncard = 3 then
    fstProj ⁻¹' straddleEvent Q q R 0 B
  else
    ∅

/-- Measurability of `blockStradEvent`. -/
private theorem measurableSet_blockStradEvent [Fintype β] [Finite ε]
    (Q : Multigraph β ε) (q : ℝ) (R : ℕ) (B : β) :
    MeasurableSet (blockStradEvent Q q R B) := by
  dsimp only [blockStradEvent]
  split_ifs
  · exact (measurableSet_straddleEvent 0 B (q := q) (R := R)).preimage (by fun_prop)
  · exact MeasurableSet.empty

/-- Locality of `blockStradEvent`: depends only on coordinates inside `closedBall _ B (R + 1)`. -/
private theorem dependsOn_blockStradEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) :
    DependsOn (· ∈ blockStradEvent Q q R B) (closedBall Q.toSimpleGraph B (R + 1)) := by
  intro ω₁ ω₂ hω
  dsimp only [blockStradEvent]
  split_ifs
  · exact dependsOn_straddleEvent q R 0 B fun z hz => congrArg Prod.fst (hω z hz)
  · rfl

/-- Cut bound on `blockSideEvent`: cut edges of `S_Q = {B | ω ∈ blockSideEvent Q q R B}` either
touch a block of degree `1` or `2` (at most `2` each) or join two degree-`3` blocks (injected into
`blockStradEvent`). -/
private theorem ncard_edgeCut_blockSideEvent_le [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hdeg : Q.MaxDegreeLE 3) (q : ℝ) (R : ℕ) (ω : β → ℝ × ℝ) :
    (Q.edgeCut {B | ω ∈ blockSideEvent Q q R B}).ncard ≤
      2 * (lowDegVertices Q).card + {B : β | ω ∈ blockStradEvent Q q R B}.ncard := by
  classical
  have := Fintype.ofFinite ε
  set S_Q : Set β := {B | ω ∈ blockSideEvent Q q R B}
  set E_low : Finset ε := (lowDegVertices Q).biUnion fun B => (Q.incidenceSet B).toFinset
  have hcover : Q.edgeCut S_Q ⊆ (E_low : Set ε) ∪
      {e ∈ Q.edgeCut S_Q | (Q.incidenceSet (Q.src e)).ncard = 3 ∧
        (Q.incidenceSet (Q.tgt e)).ncard = 3} := fun e he => by
    have hlow_mem {v : β} (hv : e ∈ Q.incidenceSet v) (hle : (Q.incidenceSet v).ncard ≤ 2) :
        e ∈ (E_low : Set ε) :=
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ncard_pos (toFinite _)).mpr ⟨e, hv⟩, hle⟩,
        Set.mem_toFinset.mpr hv⟩)
    by_cases hsL : (Q.incidenceSet (Q.src e)).ncard ≤ 2
    · exact Or.inl (hlow_mem (Or.inl rfl) hsL)
    by_cases htL : (Q.incidenceSet (Q.tgt e)).ncard ≤ 2
    · exact Or.inl (hlow_mem (Or.inr rfl) htL)
    · exact Or.inr ⟨he, le_antisymm (hdeg _) (by omega), le_antisymm (hdeg _) (by omega)⟩
  refine ((ncard_le_ncard hcover (toFinite _)).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add ?_ ?_)
  · exact ncard_coe_finset E_low ▸ Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ => 2) fun B hB =>
        Set.ncard_eq_toFinset_card' (Q.incidenceSet B) ▸ (Finset.mem_filter.mp hB).2.2).trans_eq
        (by simp [Nat.mul_comm]))
  · exact (ncard_edgeCut_inter_le_straddling (G := Q)
      (D := {B | (Q.incidenceSet B).ncard = 3}) (S := S_Q) (fun _ h => h)
      (edgeScore Q q R (fstProj ω)) 0 fun B hB => by
        simp [S_Q, blockSideEvent, show (Q.incidenceSet B).ncard = 3 from hB]).trans
      (ncard_le_ncard (fun B ⟨hB, hstrad⟩ => by
        simpa [blockStradEvent, show (Q.incidenceSet B).ncard = 3 from hB, straddleEvent]
          using hstrad) (toFinite _))

/-- Simultaneous second-moment concentration on `Q` for two bounded vertex-weight functions `vWt`
and `bWt` on `blockSideEvent` and the unweighted count of `blockStradEvent`. -/
private theorem exists_concentrated_blockSample [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hdeg : Q.MaxDegreeLE 3) (q : ℝ) (R : ℕ)
    {M : ℕ} (hM1 : (1 : ℝ) ≤ M) {h η : ℝ} (hη : 0 < η) (hcard : (Fintype.card β : ℝ) ≤ h)
    (large : 4 * (M : ℝ) ^ 2 * (vertexOverlap 3 R : ℝ) / η ^ 2 < h)
    {vWt bWt : β → ℝ} (hvWt_nonneg : ∀ B, 0 ≤ vWt B) (hvWt_le : ∀ B, vWt B ≤ M)
    (hbWt_nonneg : ∀ B, 0 ≤ bWt B) (hbWt_le : ∀ B, bWt B ≤ M) :
    ∃ ω : β → ℝ × ℝ,
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ vWt (blockSideEvent Q q R) (η * h) ∧
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ bWt (blockSideEvent Q q R) (η * h) ∧
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ 1 (blockStradEvent Q q R) (η * h) := by
  set c : ℝ := η * h
  set D := vertexOverlap 3 R
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  have hdev (w : β → ℝ) {A : β → Set (β → ℝ × ℝ)} (hA : ∀ B, MeasurableSet (A B))
      (hAd : ∀ B, DependsOn (· ∈ A B) (closedBall Q.toSimpleGraph B (R + 1)))
      (hw0 : ∀ B, 0 ≤ w B) (hwM : ∀ B, w B ≤ M) :
      (pairedGaussian β).real (weightedDeviation (pairedGaussian β) Finset.univ w A c) ≤
        h * M ^ 2 * D / c ^ 2 := by
    refine (measureReal_weightedDeviation_le _ (fun B _ => hA B) (fun B _ => hw0 B)
      (fun B _ => hwM B) _ (fun B _ => hAd B)
      (fun B _ => card_not_disjoint_closedBall_le hdeg (by norm_num) R B)
      (by positivity)).trans ?_
    gcongr
    simpa using hcard
  have hlt : 3 * (h * (M : ℝ) ^ 2 * D / c ^ 2) < 1 := by
    have h34 : 3 * (M : ℝ) ^ 2 * D / η ^ 2 < h :=
      (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg η)).trans_lt large
    simpa only [show 3 * (h * (M : ℝ) ^ 2 * D / c ^ 2) = 3 * (M : ℝ) ^ 2 * D * h / c ^ 2 by ring]
      using mul_div_mul_sq_lt_one hη.ne' hh_pos h34
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one (((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add
      (hdev vWt (measurableSet_blockSideEvent Q q R) (dependsOn_blockSideEvent Q q R)
        hvWt_nonneg hvWt_le)
      (hdev bWt (measurableSet_blockSideEvent Q q R) (dependsOn_blockSideEvent Q q R)
        hbWt_nonneg hbWt_le)))
      (hdev 1 (measurableSet_blockStradEvent Q q R) (dependsOn_blockStradEvent Q q R)
        (fun _ => zero_le_one) (fun _ => hM1)))).trans_lt (by linarith))
  simp only [mem_union, not_or] at hω
  exact ⟨ω, hω.1.1, hω.1.2, hω.2⟩

/-- Extract the upper bound on the quotient edge cut from non-membership in the unweighted
`weightedDeviation` bad event on `blockStradEvent`. -/
private theorem ncard_blockStradEvent_le [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {c : ℝ} {ω : β → ℝ × ℝ}
    (hω : ω ∉ weightedDeviation (pairedGaussian β) Finset.univ 1 (blockStradEvent Q q R) c) :
    ((Q.edgeCut {B | ω ∈ blockSideEvent Q q R B}).ncard : ℝ) ≤
      2 * ((lowDegVertices Q).card : ℝ) +
        (((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ + c) := by
  classical
  simp only [weightedDeviation, mem_ofPred_eq, not_le, Pi.one_apply, one_mul,
    ← ncard_eq_sum_indicator] at hω
  have hmean_le : ∑ B : β, (pairedGaussian β).real (blockStradEvent Q q R B) ≤
      ((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ :=
    (Finset.sum_le_sum
      (g := fun B => if (Q.incidenceSet B).ncard = 3 then straddleBound ρ₀ else 0)
      fun B _ => by
        dsimp only [blockStradEvent]
        split_ifs with hdegB
        · rw [measurePreserving_fstProj.measureReal_preimage
            (measurableSet_straddleEvent q R 0 B).nullMeasurableSet]
          simpa using measureReal_straddleEvent_le_of_ncard_eq_three hloop hdeg hq hρ₀ hρ 0 hdegB
        · simp).trans_eq (by simp [degThreeVertices, Finset.sum_ite])
  have hnat := ncard_edgeCut_blockSideEvent_le hdeg q R ω
  cast_linarith only [hnat, (abs_lt.mp hω).2, hmean_le]

end PairedGaussian

/-! ### Saturated compression counts and lifted block weights -/

section SaturatedWeights

variable {V E : Type*}

/-- Pointwise degree split at each vertex `x : X` in a cubic multigraph: induced degree plus
incident boundary-edge count equals `3`. -/
private theorem ncard_induce_incidenceSet_add [Finite E] {G : Multigraph V E}
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (X : Set V) (x : X) :
    ((G.induce X).incidenceSet x).ncard + (G.incidenceSet x.val ∩ G.edgeCut X).ncard = 3 := by
  classical
  have hunion : Subtype.val '' (G.induce X).incidenceSet x ∪
      (G.incidenceSet x.val ∩ G.edgeCut X) = G.incidenceSet x.val := by
    ext e
    refine ⟨fun h => h.elim (fun ⟨⟨_, _, _⟩, hx, heq⟩ => heq ▸ hx.imp (congrArg Subtype.val)
      (congrArg Subtype.val)) And.left, fun hx => ?_⟩
    by_cases hcut : e ∈ G.edgeCut X
    · exact Or.inr ⟨hx, hcut⟩
    · rw [mem_edgeCut, not_not] at hcut
      rcases hx with heq | heq
      · exact Or.inl ⟨⟨e, heq ▸ x.property, hcut.mp (heq ▸ x.property)⟩,
          Or.inl (Subtype.ext heq), rfl⟩
      · exact Or.inl ⟨⟨e, hcut.mpr (heq ▸ x.property), heq ▸ x.property⟩,
          Or.inr (Subtype.ext heq), rfl⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← ncard_union_eq
    (disjoint_left.mpr fun _ ⟨⟨_, hs, ht⟩, _, rfl⟩ ⟨_, hc⟩ => hc (iff_of_true hs ht) :
      Disjoint (Subtype.val '' (G.induce X).incidenceSet x) (G.incidenceSet x.val ∩ G.edgeCut X)),
    hunion, h3 x.val]

/-- Handshaking identity on `G.induce X` inside a loopless cubic multigraph:
`2 |E(G.induce X)| + |G.edgeCut X| = 3 |X|`. -/
private theorem two_mul_card_induce_edges_add_edgeCut [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (X : Set V) [Finite X] :
    2 * Nat.card {e : E // G.src e ∈ X ∧ G.tgt e ∈ X} + (G.edgeCut X).ncard = 3 * Nat.card X := by
  have := Fintype.ofFinite X
  have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl
    fun x _ => ncard_induce_incidenceSet_add h3 X x
  simpa only [Finset.sum_add_distrib,
    (G.induce X).sum_ncard_incidenceSet (fun e h => hloop e.val (congrArg Subtype.val h)),
    sum_ncard_incidence_edgeCut, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card (α := X), mul_comm 3] using htot

/-- Upper bound on the number of degree-`1` and degree-`2` blocks in a saturated weight-capped
compression of `G.induce X`. -/
private theorem card_lowDegVertices_le [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {X : Set V} [Fintype X]
    (hH_cut_sum : ∑ x : X, (G.incidenceSet x.val ∩ G.edgeCut X).ncard = (G.edgeCut X).ncard)
    {M : ℕ} (hM : 0 < M)
    {cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M}
    (hsat : cmp.Saturated) :
    ((lowDegVertices cmp.quotient).card : ℝ) ≤ 32 / (M : ℝ) * (Nat.card V : ℝ) := by
  classical
  have := Fintype.ofFinite E
  have hsum_w_le : ∑ x : X, (1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) ≤ 4 * Nat.card V := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq X, hH_cut_sum]
    grind [two_mul_card_edges_eq_cubic hloop h3,
      (ncard_le_card (G.edgeCut X) : (G.edgeCut X).ncard ≤ Nat.card E),
      (ncard_le_card X : X.ncard ≤ Nat.card V)]
  rw [lowDegVertices, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hM)]
  exact_mod_cast (by linarith [hsat.mul_card_deg_one_two_le] : _ * M ≤ 32 * Nat.card V)

/-- Degree-`3` block count bound for a weight-capped compression of `G.induce X` when every vertex
of `X` has at most one incident edge in `G.edgeCut X`. -/
private theorem card_degThreeVertices_add_edgeCut_le [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {X : Set V} [Finite X]
    (hminX : ∀ v ∈ X, (G.incidenceSet v ∩ G.edgeCut X).ncard ≤ 1)
    {M : ℕ}
    (cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M) :
    ((degThreeVertices cmp.quotient).card : ℝ) + ((G.edgeCut X).ncard : ℝ) ≤
      (X.ncard : ℝ) + ((lowDegVertices cmp.quotient).card : ℝ) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite X
  have hdeg3 := cmp.card_deg_three_add_le_of_two_le_deg
    (fun e he => hloop e.val (congrArg Subtype.val he))
    (fun x => by grind [ncard_induce_incidenceSet_add h3 X x, hminX x.val x.property])
    (two_mul_card_induce_edges_add_edgeCut hloop h3 X)
  have hQ1_sub : (Finset.univ.filter fun B : cmp.blocks =>
      (cmp.quotient.incidenceSet B).ncard = 1).card ≤ (lowDegVertices cmp.quotient).card :=
    Finset.card_le_card fun B hB => by
      simp only [lowDegVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      omega
  rw [Nat.card_coe_set_eq X] at hdeg3
  rw [degThreeVertices]
  exact_mod_cast (by omega : _ + (G.edgeCut X).ncard ≤ X.ncard + (lowDegVertices cmp.quotient).card)

/-- Fiberwise real weight sum of a vertex function `f : X → ℕ` over a compression block `B`. -/
private noncomputable def blockSum {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) (f : X → ℕ)
    (B : cmp.blocks) : ℝ :=
  open Classical in
  ((∑ x ∈ Finset.univ.filter (fun x : X => cmp.blockOf x = B), f x : ℕ) : ℝ)

private theorem blockSum_le {G : Multigraph V E} {X : Set V} [Fintype X] {w : X → ℕ} {d M : ℕ}
    (cmp : CappedCompression (G.induce X) w d M) {f : X → ℕ} (hf : ∀ x, f x ≤ w x)
    (B : cmp.blocks) : blockSum cmp f B ≤ M := by
  classical
  have hfin : B.val.toFinset = Finset.univ.filter (fun x : X => cmp.blockOf x = B) := by
    ext x
    simp [cmp.mem_iff_blockOf_eq]
  refine Nat.cast_le.mpr (le_trans ?_ (cmp.blockWeight_le B))
  rw [CappedCompression.blockWeight, ← List.sum_toFinset _ (cmp.nodup B.val B.property), hfin]
  exact Finset.sum_le_sum fun x _ => hf x

/-- Extract the half-sum concentration bound for any vertex function `f : X → ℕ` from non-membership
in `weightedDeviation` on `blockSideEvent`. -/
private theorem abs_sum_blockSideEvent_sub_half_lt [Finite E] {G : Multigraph V E} {X : Set V}
    [Fintype X] {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) (f : X → ℕ)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (hdeg : cmp.quotient.MaxDegreeLE 3) {c : ℝ} {ω : cmp.blocks → ℝ × ℝ}
    (hω : ω ∉ weightedDeviation (pairedGaussian cmp.blocks) Finset.univ (blockSum cmp f)
      (blockSideEvent cmp.quotient q R) c) :
    (open Classical in
      |((∑ x ∈ Finset.univ.filter (fun x : X =>
          ω ∈ blockSideEvent cmp.quotient q R (cmp.blockOf x)), f x : ℕ) : ℝ) -
        1 / 2 * ((∑ x : X, f x : ℕ) : ℝ)|) < c := by
  classical
  set A := blockSideEvent cmp.quotient q R
  rw [weightedDeviation, mem_ofPred_eq, not_le] at hω
  have hsum : ∑ B : cmp.blocks, blockSum cmp f B * (A B).indicator 1 ω =
      ((∑ x ∈ Finset.univ.filter (fun x : X => ω ∈ A (cmp.blockOf x)), f x : ℕ) : ℝ) := by
    rw [show (Finset.univ.filter fun x : X => ω ∈ A (cmp.blockOf x)) =
        {x ∈ (Finset.univ : Finset X) |
          cmp.blockOf x ∈ Finset.univ.filter (fun B => ω ∈ A B)} by
      ext x
      simp, ← Finset.sum_fiberwise_eq_sum_filter, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun B _ => by by_cases hB : ω ∈ A B <;> simp [blockSum, hB]
  rw [hsum] at hω
  simpa only [A, measureReal_blockSideEvent_eq_half cmp.quotient_loopless hdeg hq hρ₀ hρ,
    mul_comm _ (1 / 2 : ℝ), ← Finset.mul_sum, blockSum, ← Nat.cast_sum, Finset.sum_fiberwise]
    using hω

/-- Boundary-edge count `{e ∈ ∂X | endIn G X e ∈ X₁}` for a lifted block set `X₁` partitioned by
its unique endpoint in `X`. -/
private theorem ncard_endIn_lifted_eq [Finite E] {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) (S : Set cmp.blocks) :
    {e ∈ G.edgeCut X | endIn G X e ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)}.ncard =
      open Classical in
      ∑ x ∈ Finset.univ.filter (fun x : X => cmp.blockOf x ∈ S),
        (G.incidenceSet x.val ∩ G.edgeCut X).ncard := by
  classical
  have := Fintype.ofFinite E
  simp_rw [Set.ncard_eq_toFinset_card']
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Set.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨fun ⟨he, x, hxS, heq⟩ => ⟨x, hxS, heq ▸ mem_incidenceSet_endIn G X e, he⟩,
      fun ⟨x, hxS, hinc, he⟩ => ⟨he, x, hxS, eq_endIn he x.property hinc⟩⟩
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => hne (Subtype.ext ?_)
    simp only [Set.mem_toFinset, Set.mem_inter_iff] at h1 h2
    exact (eq_endIn h1.2 x₁.property h1.1).trans (eq_endIn h1.2 x₂.property h2.1).symm

end SaturatedWeights

/-! ### Depth-one bisection inequality and assembly -/

section Bisection

/-- Algebraic reduction bounding the real quotient cut against `lyap gaussianCoefficient G X` minus
the half-boundary share and slack `η * h`. -/
private theorem quotient_cut_add_slack_le_lyap {qCut lCard q3Card xCard cutX sBound δ M η h : ℝ}
    (hδ : 0 < δ) (hh_pos : 0 < h) (hM_pos : 0 < M) (hM_real : 768 / δ ≤ M) (hηδ : η ≤ δ / 16)
    (hstrad : sBound ≤ gaussianCoefficient + δ / 8)
    (hL_nonneg : 0 ≤ lCard) (hq3_nonneg : 0 ≤ q3Card) (hq3_le_h : q3Card ≤ h)
    (hL_le : lCard ≤ 32 / M * h) (hq3_le : q3Card + cutX ≤ xCard + lCard)
    (hqCut : qCut ≤ 2 * lCard + (q3Card * sBound + η * h)) :
    qCut + (1 / 2 * cutX + η * h) ≤
      gaussianCoefficient * xCard + (1 / 2 - gaussianCoefficient) * cutX + δ / 2 * h := by
  have h32 : 3 * (32 / M) ≤ δ / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hM_pos]
    linarith only [(div_le_iff₀ hδ).mp hM_real]
  linarith only [hqCut, hL_le, mul_le_mul_of_nonneg_left hstrad hq3_nonneg,
    mul_le_mul_of_nonneg_right hq3_le_h (by positivity : (0 : ℝ) ≤ δ / 8),
    mul_le_mul_of_nonneg_right (by linarith only [hq3_le] : q3Card ≤ xCard - cutX + lCard)
      gaussianCoefficient_pos.le,
    mul_le_of_le_one_right hL_nonneg
      (gaussianCoefficient_lt_three_twentieths.le.trans (by norm_num)),
    mul_le_mul_of_nonneg_right
      (by linarith only [h32, hηδ, hδ] : δ / 8 + 3 * (32 / M) + 2 * η ≤ δ / 2) hh_pos.le]

/-- **Depth-one `CappedCompression` bisection.** For a subset `X ⊆ V` of a loopless cubic
multigraph `G` where every vertex in `X` has at most one incident edge in `G.edgeCut X`, a
weight-capped compression of `G.induce X` followed by a symmetric (`t = 0`) Gaussian cut produces
a `BoundedBisection` `X = X₁ ⊔ X₂` with `|Xᵢ| ≤ |X| / 2 + η |V|` and
`|G.edgeCut Xᵢ| ≤ lyap gaussianCoefficient G X + (δ / 2) |V|`. -/
theorem bisect_compressed_zero {V E : Type*} [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    {δ : ℝ} (hδ : 0 < δ) (hstrad : straddleBound ρ₀ ≤ gaussianCoefficient + δ / 8)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_real : 768 / δ ≤ (M : ℝ))
    {η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ / 16)
    (large : 4 * (M : ℝ) ^ 2 * (vertexOverlap 3 R : ℝ) / η ^ 2 < Nat.card V)
    (X : Set V) (hminX : ∀ v ∈ X, (G.incidenceSet v ∩ G.edgeCut X).ncard ≤ 1) :
    ∃ X₁ X₂ : Set V, BoundedBisection G X
      (1 / 2 * (X.ncard : ℝ) + η * Nat.card V)
      (lyap gaussianCoefficient G X + δ / 2 * Nat.card V) X₁ X₂ := by
  classical
  have := Fintype.ofFinite X
  set h : ℝ := (Nat.card V : ℝ)
  obtain ⟨cmp, hsat⟩ := CappedCompression.exists_saturated (d := 3) (M := M)
    (w := fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard)
    (fun x => Nat.le_of_add_right_le (ncard_induce_incidenceSet_add h3 X x).le)
    fun x => (Nat.add_le_add_left (hminX x.val x.property) 1).trans hM2
  have hcards_le_h : (Fintype.card cmp.blocks : ℝ) ≤ h :=
    Fintype.card_coe cmp.blocks ▸
      Nat.cast_le.mpr ((Nat.card_coe_set_eq X ▸ cmp.card_blocks_le).trans (ncard_le_card X))
  obtain ⟨ω, hωV, hωB, hωS⟩ := exists_concentrated_blockSample cmp.quotient_maxDegreeLE q R
    (by exact_mod_cast (by omega : 1 ≤ M)) hη hcards_le_h large
    (fun _ => Nat.cast_nonneg _) (blockSum_le cmp fun _ => Nat.le_add_right _ _)
    (fun _ => Nat.cast_nonneg _) (blockSum_le cmp fun _ => Nat.le_add_left _ _)
  set S_Q : Set cmp.blocks := {B | ω ∈ blockSideEvent cmp.quotient q R B}
  set X₁ : Set V := Subtype.val '' (cmp.blockOf ⁻¹' S_Q)
  set X₂ : Set V := Subtype.val '' (cmp.blockOf ⁻¹' S_Qᶜ)
  have hdisjX : Disjoint X₁ X₂ := Set.disjoint_image_of_injective Subtype.val_injective
    (disjoint_compl_right.preimage cmp.blockOf)
  have hunionX : X₁ ∪ X₂ = X := by
    rw [← Set.image_union, ← Set.preimage_union, Set.union_compl_self, Set.preimage_univ,
      Set.image_univ, Subtype.range_coe]
  have hv_abs : |(X₁.ncard : ℝ) - 1 / 2 * (X.ncard : ℝ)| < η * h := by
    rw [ncard_image_of_injective _ Subtype.val_injective,
      show cmp.blockOf ⁻¹' S_Q = ↑(Finset.univ.filter fun x : X =>
        ω ∈ blockSideEvent cmp.quotient q R (cmp.blockOf x)) by
          ext x
          simp [S_Q], ncard_coe_finset]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      abs_sum_blockSideEvent_sub_half_lt cmp (fun _ => 1) hq hρ₀ hρ cmp.quotient_maxDegreeLE hωV
  have hb_abs : |({e ∈ G.edgeCut X | endIn G X e ∈ X₁}.ncard : ℝ) -
      1 / 2 * ((G.edgeCut X).ncard : ℝ)| < η * h := by
    rw [ncard_endIn_lifted_eq cmp S_Q, ← sum_ncard_incidence_edgeCut (G := G) X]
    exact abs_sum_blockSideEvent_sub_half_lt cmp _ hq hρ₀ hρ cmp.quotient_maxDegreeLE hωB
  obtain ⟨hX₁_sz, hX₂_sz⟩ := le_half_add_of_abs_lt (ncard_eq_sub_of_union hdisjX hunionX) hv_abs
  obtain ⟨hbdry1_le, hbdry2_le⟩ :=
    le_half_add_of_abs_lt (ncard_edgeCut_endIn_eq_sub hdisjX hunionX) hb_abs
  have hlyap_comb := quotient_cut_add_slack_le_lyap (qCut := ((cmp.quotient.edgeCut S_Q).ncard : ℝ))
    (q3Card := ((degThreeVertices cmp.quotient).card : ℝ)) hδ (lt_of_le_of_lt (by positivity) large)
    (by positivity) hM_real hηδ hstrad (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (by simp))).trans hcards_le_h)
    (card_lowDegVertices_le hloop h3 (sum_ncard_incidence_edgeCut X) (by omega) hsat)
    (card_degThreeVertices_add_edgeCut_le hloop h3 hminX cmp)
    (ncard_blockStradEvent_le cmp.quotient_loopless cmp.quotient_maxDegreeLE hq hρ₀ hρ hωS)
  have cut_side {S : Set cmp.blocks}
      (hcut : (cmp.quotient.edgeCut S).ncard = (cmp.quotient.edgeCut S_Q).ncard)
      (hbd : ({e ∈ G.edgeCut X | endIn G X e ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)}.ncard : ℝ) ≤
        1 / 2 * ((G.edgeCut X).ncard : ℝ) + η * h) :
      ((G.edgeCut (Subtype.val '' (cmp.blockOf ⁻¹' S))).ncard : ℝ) ≤
        lyap gaussianCoefficient G X + δ / 2 * h := by
    rw [ncard_edgeCut_sub_cast_eq (Subtype.coe_image_subset X _),
      show {x : X | x.val ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)} = cmp.blockOf ⁻¹' S from
        Set.preimage_image_eq _ Subtype.val_injective, cmp.ncard_edgeCut_preimage, hcut, lyap_def]
    linarith only [hbd, hlyap_comb]
  exact ⟨X₁, X₂, ⟨hdisjX, hunionX, hX₁_sz, hX₂_sz, cut_side rfl hbdry1_le,
    cut_side (by rw [cmp.quotient.edgeCut_compl]) hbdry2_le⟩⟩

end Bisection

end Cslib.Circuits.Frontier.Carving
