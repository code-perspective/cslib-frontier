/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Circuit.Quantum.SearchAmplify
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Tactic.PolyTime

/-!
# Adaptive calls to a quantum search

A polynomial-time procedure that asks `T` questions in a row to a search problem `ok`, each
question computed from the input and the earlier answers, and then decides from the answers, is
carried out by one uniform family of quantum circuits when a uniform family `F` solves `ok`. The
procedure must decide correctly whenever every question that has an answer gets one
(`Cslib.Quantum.AdaptiveSearch.Valid`); answers to questions without one are arbitrary. When `F`
finds an answer with probability at least `1 - δ` on every question that has one, the decision is
right with probability at least `1 - T δ`
(`Cslib.Quantum.UniformCircuitFamily.exists_adaptiveSearch`). With error `δ ≤ 1 / (3 T)` this
puts the problem in `BQP` (`Cslib.Complexity.mem_BQP_of_adaptiveSearch`).

On inputs of length `n` the register holds the input, a zero qubit, `T` blocks of the width `W`
of `F`'s circuit for questions of length `L`, an output qubit and ancillas. For `j < T`, a
stage (`CslibFrontier/Computability/Circuit/Quantum/Staged.lean`) writes question `j`, computed
from the input and the first `L` qubits of the earlier blocks by Bennett's reversible simulation
(`Cslib.Quantum.exists_reversibleXorFamily_param`), on block `j`, and runs `F`'s circuit there.
A last reversible computation and a CNOT gate leave the decision on qubit `0`.

Every outcome of the earlier stages leads to a wrong answer of stage `j` with probability at most
`δ` (`Cslib.Quantum.Circuit.measureProb_stage_le`), so by the union bound some stage answers
wrongly with probability at most `T δ` (`Cslib.Quantum.measureProb_union_le`), and otherwise the
decision is right (`Cslib.Quantum.acceptProb_of_le_measureProb_readBit`).

## Main definitions

* `Cslib.Quantum.AdaptiveSearch.Valid`: every question with an answer gets one.

## Main results

* `Cslib.Quantum.UniformCircuitFamily.exists_adaptiveSearch`: a uniform family that carries out an
  adaptive procedure with error at most `T δ`.
* `Cslib.Complexity.mem_BQP_of_adaptiveSearch`: problems decided by adaptive calls to a quantum
  search with small error are in `BQP`.
-/

public section

namespace Cslib.Quantum

open Finset GateCode

namespace AdaptiveSearch

/-- The answers `ys` to the questions `query (ys.take j)` are **valid** for the search problem
`ok` when every question that has an answer gets one. -/
@[expose] def Valid (ok : List Bool × List Bool → Bool) (query : List (List Bool) → List Bool)
    (ys : List (List Bool)) : Prop :=
  ∀ j (hj : j < ys.length), (∃ y, ok (query (ys.take j), y) = true) →
    ok (query (ys.take j), ys[j]) = true

/-- The answers of the first `j` stages: `L` bits from each block of `W` bits from `o` on. -/
private def outs (o W L j : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.range j).map fun i => (bits.drop (o + i * W)).take L

/-- The codes of the first `j` stages: `R i` writes question `i`, and `gs` runs on block `i`. -/
private def stagesCodes (R : ℕ → List GateCode) (gs : List GateCode) (o W j : ℕ) :
    List GateCode :=
  (List.range j).flatMap fun i => R i ++ gs.map (GateCode.shift (o + i * W))

/-- The answer of stage `i` in the outcome `Y`. -/
private def outAt {V : ℕ} (o W L : ℕ) (Y : Fin V → Bool) (i : ℕ) : List Bool :=
  List.ofFn fun k : Fin L => readBit Y (o + i * W + k)

/-- The answers of the first `j` stages in the outcome `Y`. -/
private def outsAt {V : ℕ} (o W L j : ℕ) (Y : Fin V → Bool) : List (List Bool) :=
  (List.range j).map (outAt o W L Y)

open Classical in
/-- The outcomes in which one of the first `j` stages leaves a question with an answer
unanswered. -/
private noncomputable def bad (ok : List Bool × List Bool → Bool)
    (q : List (List Bool) → List Bool) (o W L j V : ℕ) : Finset (Fin V → Bool) :=
  univ.filter fun Y => ∃ i < j, (∃ y, ok (q (outsAt o W L i Y), y) = true) ∧
    ok (q (outsAt o W L i Y), outAt o W L Y i) = false

private theorem stagesCodes_succ (R : ℕ → List GateCode) (gs : List GateCode) (o W j : ℕ) :
    stagesCodes R gs o W (j + 1) = stagesCodes R gs o W j ++ (R j ++
      gs.map (GateCode.shift (o + j * W))) := by
  simp [stagesCodes, List.range_succ, List.flatMap_append]

/-- Stage `i` only reads the qubits before block `j` when `i < j`. -/
private theorem outAt_glue {V o W L ℓ m i : ℕ} (h : ℓ + m ≤ V) (hi : o + i * W + L ≤ ℓ)
    (z : Fin m → Bool) (X : Fin V → Bool) :
    outAt o W L (glue (blockEmb ℓ h) z X) i = outAt o W L X i :=
  ofFn_readBit_glue_blockEmb_of_le h z X hi

private theorem outsAt_glue {V o W L ℓ m j : ℕ} (h : ℓ + m ≤ V) (hLW : L ≤ W)
    (hj : o + j * W ≤ ℓ) (z : Fin m → Bool) (X : Fin V → Bool) :
    outsAt o W L j (glue (blockEmb ℓ h) z X) = outsAt o W L j X := by
  refine List.map_congr_left fun i hi => outAt_glue h ?_ z X
  have : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right _ (List.mem_range.mp hi)
  rw [Nat.succ_mul] at this
  omega

/-- The bits read by the reversible computations, in terms of the outcome. -/
private theorem take_outs_ofFn {V n o W L j ℓ : ℕ} (ho : n + 1 = o) (hLW : L ≤ W)
    (hj : o + j * W ≤ ℓ) (Y : Fin V → Bool) {x : List Bool} (hx : x.length = n)
    (hY : ∀ i < o, readBit Y i = x.getD i false) :
    (List.ofFn fun i : Fin ℓ => readBit Y i).take n = x ∧
      outs o W L j (List.ofFn fun i : Fin ℓ => readBit Y i) = outsAt o W L j Y := by
  refine ⟨?_, List.map_congr_left fun i hi => ?_⟩
  · rw [← List.drop_zero (l := List.ofFn _), take_drop_ofFn_readBit (by omega)]
    refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
    have hi' : i < n := by simpa using hi
    simp only [List.getElem_ofFn, Nat.zero_add, hY i (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < x.length by omega)]
  · have : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right _ (List.mem_range.mp hi)
    rw [Nat.succ_mul] at this
    exact take_drop_ofFn_readBit (by omega) Y

/-- The hypotheses on the stage codes: on inputs `x` of length `n`, the classical codes `R j`
write question `j`, `Q` of the input and the earlier answers, on block `j`. -/
private structure Setup (Q : List Bool × List (List Bool) → List Bool) (n o W L T V : ℕ)
    (gs : List GateCode) (R : ℕ → List GateCode) : Prop where
  ho : n + 1 = o
  hgs : ∀ g ∈ gs, g.WellFormed W
  hLW : L ≤ W
  hV : o + T * W ≤ V
  hR : ∀ j < T, IsClassical V (R j)
  hRrun : ∀ j < T, ∀ (b : BitString (o + j * W)) (y : BitString W),
    (Circuit.ofCodes V (R j)).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
      ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList W
        (Q ((List.ofFn b).take n, outs o W L j (List.ofFn b))))))

namespace Setup

variable {Q : List Bool × List (List Bool) → List Bool} {n o W L T V : ℕ} {gs : List GateCode}
  {R : ℕ → List GateCode}

private theorem block (S : Setup Q n o W L T V gs R) {j : ℕ} (hj : j < T) :
    o + j * W + W ≤ V := by
  have : (j + 1) * W ≤ T * W := Nat.mul_le_mul_right _ hj
  have := S.hV
  rw [Nat.succ_mul] at *
  omega

/-- Stage `j` writes question `j` on block `j`. -/
private theorem classicalRun_eq (S : Setup Q n o W L T V gs R) {j : ℕ} (hj : j < T)
    (X : Fin V → Bool) (hX : ZeroFrom (o + j * W) X) :
    classicalRun (R j) X = glue (blockEmb (o + j * W) (S.block hj))
      (Cslib.BitString.ofList W (Q ((List.ofFn fun i : Fin (o + j * W) => readBit X i).take n,
        outs o W L j (List.ofFn fun i : Fin (o + j * W) => readBit X i)))) X :=
  classicalRun_eq_glue_of_xor (f := fun bits => Q (bits.take n, outs o W L j bits)) (S.block hj)
    (S.hR j hj) (S.hRrun j hj) X hX

private theorem run_succ (S : Setup Q n o W L T V gs R) {j : ℕ} (hj : j < T)
    (X : Fin V → Bool) :
    Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W (j + 1))) X =
      Circuit.eval (Circuit.mapWires (blockEmb (o + j * W) (S.block hj)) (Circuit.ofCodes W gs))
        (Circuit.eval (Circuit.ofCodes V (R j))
          (Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W j)) X)) := by
  rw [stagesCodes_succ]
  exact Circuit.run_append_shift (S.block hj) _ _ S.hgs _

/-- After `j` stages, the state is supported on strings that hold the input and a zero qubit
and are zero after the first `j` blocks. -/
private theorem support (S : Setup Q n o W L T V gs R) {x : List Bool} (hx : x.length = n)
    {j : ℕ} (hj : j ≤ T) (Y : Fin V → Bool)
    (hY : (Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W j)) (inputState V x)).ofLp Y ≠
      0) :
    ZeroFrom (o + j * W) Y ∧ ∀ i < o, readBit Y i = x.getD i false := by
  induction j generalizing Y with
  | zero =>
    have hxV : x.length ≤ V := by have := S.hV; have := S.ho; omega
    simp only [stagesCodes, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
      Circuit.run, Circuit.eval_nil, ket_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hY
    subst hY
    have := S.ho
    exact ⟨zeroFrom_iff_readBit.mpr fun q hq => readBit_inputState_of_le (by omega),
      fun i _ => readBit_inputState hxV i⟩
  | succ j ih =>
    have hjT : j < T := by omega
    have hψ (X : Fin V → Bool) hX := (ih (by omega) X hX).1
    rw [S.run_succ hjT] at hY
    refine ⟨?_, fun i hi => ?_⟩
    · rw [show o + (j + 1) * W = o + j * W + W by ring]
      exact Circuit.zeroFrom_of_eval_stage _ (S.hR j hjT) (S.classicalRun_eq hjT) _ hψ Y hY
    · have h0 := (ih (by omega) _ (Circuit.ofLp_ne_zero_of_eval_stage _ (S.hR j hjT)
        (S.classicalRun_eq hjT) _ hψ Y hY)).2 i hi
      rwa [readBit_glue_blockEmb, dite_eq_right (by omega)] at h0

/-- The question written by stage `j` on a string of the support. -/
private theorem classicalRun_eq' (S : Setup Q n o W L T V gs R) {x : List Bool}
    (hx : x.length = n) {j : ℕ} (hj : j < T) (X : Fin V → Bool)
    (hX : (Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W j)) (inputState V x)).ofLp X ≠
      0) :
    Cslib.BitString.ofList W (Q ((List.ofFn fun i : Fin (o + j * W) => readBit X i).take n,
        outs o W L j (List.ofFn fun i : Fin (o + j * W) => readBit X i))) =
      inputState W (Q (x, outsAt o W L j X)) := by
  obtain ⟨h1, h2⟩ := take_outs_ofFn S.ho S.hLW le_rfl X hx (S.support hx hj.le X hX).2
  rw [h1, h2]
  rfl

/-- **Union bound over the stages**: one of the first `j` stages leaves a question with an
answer unanswered with probability at most `j δ`. -/
private theorem bad_le (S : Setup Q n o W L T V gs R) {ok : List Bool × List Bool → Bool}
    {x : List Bool} (hx : x.length = n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ ys, (∃ y, ok (Q (x, ys), y) = true) →
      1 - δ ≤ measureProb (Circuit.run (Circuit.ofCodes W gs) (inputState W (Q (x, ys))))
        (univ.filter fun Z => ok (Q (x, ys), List.ofFn fun k : Fin L => readBit Z k) = true))
    {j : ℕ} (hj : j ≤ T) :
    measureProb (Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W j)) (inputState V x))
      (bad ok (fun ys => Q (x, ys)) o W L j V) ≤ j * δ := by
  classical
  induction j with
  | zero => simp [bad, measureProb]
  | succ j ih =>
    have hjT : j < T := by omega
    have hψ (X : Fin V → Bool) hX := (S.support hx (j := j) (by omega) X hX).1
    set E : Finset (Fin V → Bool) := univ.filter fun Y =>
      (∃ y, ok (Q (x, outsAt o W L j Y), y) = true) ∧
        ok (Q (x, outsAt o W L j Y), outAt o W L Y j) = false
    have hsub : bad ok (fun ys => Q (x, ys)) o W L (j + 1) V ⊆
        bad ok (fun ys => Q (x, ys)) o W L j V ∪ E := by
      intro Y hY
      simp only [bad, E, mem_union, mem_filter, mem_univ, true_and] at hY ⊢
      obtain ⟨i, hi, h⟩ := hY
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h
    rw [S.run_succ hjT]
    refine (measureProb_mono _ hsub).trans ((measureProb_union_le _ _ _).trans ?_)
    rw [Circuit.measureProb_stage_of_prefix _ (S.hR j hjT) (S.classicalRun_eq hjT) _ hψ
      (fun X z hX => ?_), Nat.cast_succ, add_mul, one_mul]
    · refine add_le_add (ih (by omega)) ((Circuit.measureProb_stage_le _ (S.hR j hjT)
        (S.classicalRun_eq hjT) _ hψ (A := univ) (c := δ) fun X hX => ?_).trans ?_)
      · rw [ite_eq_left (mem_univ _), S.classicalRun_eq' hx hjT X hX]
        simp only [E, mem_filter, mem_univ, true_and,
          outsAt_glue (S.block hjT) S.hLW le_rfl]
        have hout (z : Fin W → Bool) : outAt o W L (glue (blockEmb (o + j * W) (S.block hjT))
            z X) j = List.ofFn fun k : Fin L => readBit z k :=
          ofFn_readBit_glue_blockEmb_self _ z X S.hLW
        simp only [hout]
        by_cases hsol : ∃ y, ok (Q (x, outsAt o W L j X), y) = true
        · refine le_trans (le_of_eq ?_) (measureProb_compl_le (Circuit.norm_run _ _) (hF _ hsol))
          rw [measureProb, ← sum_filter]
          refine sum_congr (by ext z; simp [hsol]) fun z _ => ?_
          simp [Circuit.run, Circuit.eval_ket_apply]
        · simp [hsol, hδ]
      · rw [measureProb_univ, Circuit.norm_run, one_pow, mul_one]
    · simp only [bad, mem_filter, mem_univ, true_and]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      have : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      have := S.hLW
      rw [outsAt_glue (S.block hjT) S.hLW (by omega), outAt_glue (S.block hjT) (by omega)]

end Setup

/-- The success probability of a search on a question of length `l`. -/
private theorem searchProb_eq (F : UniformCircuitFamily) (ok : List Bool × List Bool → Bool)
    {q : List Bool} {l : ℕ} (hq : q.length = l) :
    F.searchProb ok q = measureProb (Circuit.run (Circuit.ofCodes (F.width l) (F.gates l))
      (inputState (F.width l) q))
        (univ.filter fun Z => ok (q, List.ofFn fun k : Fin l => readBit Z k) = true) := by
  subst hq
  rfl

/-- The decision of the procedure on the first `ℓ` measured bits, added to the first of them. -/
private def post (dec : List Bool × List (List Bool) → Bool) (n o W L T : ℕ)
    (bits : List Bool) : List Bool :=
  List.zipWith xor (bits.take 1) [dec (bits.take n, outs o W L T bits)]

/-- **The procedure decides correctly** with probability at least `1 - T δ`. -/
private theorem le_measureProb {Q : List Bool × List (List Bool) → List Bool}
    {dec : List Bool × List (List Bool) → Bool} {ok : List Bool × List Bool → Bool}
    {n o W L T V : ℕ} {gs : List GateCode} {R : ℕ → List GateCode} {Rd : List GateCode}
    (S : Setup Q n o W L T V gs R) (hV : o + T * W + 1 ≤ V) (hRd : IsClassical V Rd)
    (hRdrun : ∀ (b : BitString (o + T * W)) (y : BitString 1),
      (Circuit.ofCodes V Rd).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList 1
          (post dec n o W L T (List.ofFn b))))))
    {x : List Bool} (hx : x.length = n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ ys, (∃ y, ok (Q (x, ys), y) = true) →
      1 - δ ≤ measureProb (Circuit.run (Circuit.ofCodes W gs) (inputState W (Q (x, ys))))
        (univ.filter fun Z => ok (Q (x, ys), List.ofFn fun k : Fin L => readBit Z k) = true))
    {b : Bool}
    (hdec : ∀ ys : List (List Bool), ys.length = T → (∀ y ∈ ys, y.length = L) →
      Valid ok (fun ys => Q (x, ys)) ys → dec (x, ys) = b) :
    1 - T * δ ≤ measureProb (Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W T ++
      (Rd ++ (List.range 1).map fun i => ⟨false, i, [o + T * W + i]⟩))) (inputState V x))
      (univ.filter fun Y => readBit Y 0 = b) := by
  classical
  have hsupp := S.support hx (j := T) le_rfl
  have hbad := S.bad_le hx hδ hF (j := T) le_rfl
  set ψ := Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W T)) (inputState V x)
  have hT : IsClassical V (Rd ++ (List.range 1).map fun i => ⟨false, i, [o + T * W + i]⟩) :=
    IsClassical.append.mpr ⟨hRd, isClassical_cnotCopy _ _ (fun i hi => by omega)
      (fun i hi => by omega) fun i hi => by have := S.ho; omega⟩
  have hrun : Circuit.run (Circuit.ofCodes V (stagesCodes R gs o W T ++
      (Rd ++ (List.range 1).map fun i => ⟨false, i, [o + T * W + i]⟩))) (inputState V x) =
      Circuit.eval (Circuit.ofCodes V
        (Rd ++ (List.range 1).map fun i => ⟨false, i, [o + T * W + i]⟩)) ψ := by
    simp only [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append, ψ]
  rw [hrun]
  refine le_trans ?_ (Circuit.measureProb_le_eval_ofCodes hT ψ
    (bad ok (fun ys => Q (x, ys)) o W L T V)ᶜ _ fun Y hY hG => ?_)
  · rw [measureProb_compl, Circuit.norm_run, one_pow]
    linarith
  · obtain ⟨hz, hbits⟩ := hsupp Y hY
    have hout := ofFn_readBit_classicalRun_xorCopy (ℓ := o + T * W) (n := 1)
      (F := fun bits => [dec (bits.take n, outs o W L T bits)]) (by have := S.ho; omega) hV hRd
      (fun _ => rfl) hRdrun Y (zeroFrom_iff_readBit.mp hz)
    obtain ⟨h1, h2⟩ := take_outs_ofFn S.ho S.hLW le_rfl Y hx hbits
    rw [h1, h2] at hout
    have h0 := congrArg (fun l => l.getD 0 false) hout
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h0
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [show readBit _ 0 = _ from by simpa using h0]
    refine hdec _ (by simp [outsAt]) (fun y hy => ?_) fun j hj hsol => ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      simp [outAt]
    · have hjT : j < T := by simpa [outsAt] using hj
      have htake : (outsAt o W L T Y).take j = outsAt o W L j Y := by
        simp only [outsAt, ← List.map_take, List.take_range, min_eq_left hjT.le]
      have hget : (outsAt o W L T Y)[j] = outAt o W L Y j := by simp [outsAt]
      rw [htake] at hsol ⊢
      rw [hget]
      simp only [bad, mem_compl, mem_filter, mem_univ, true_and, not_exists, not_and] at hG
      simpa using hG j hjT hsol

/-- The codes of the procedure are well formed. -/
private theorem wellFormed_codes {Q : List Bool × List (List Bool) → List Bool}
    {n o W L T V : ℕ} {gs : List GateCode} {R : ℕ → List GateCode} {Rd : List GateCode}
    (S : Setup Q n o W L T V gs R) (hV : o + T * W + 1 ≤ V) (hRd : IsClassical V Rd) :
    ∀ g ∈ stagesCodes R gs o W T ++ (Rd ++ (List.range 1).map fun i =>
      ⟨false, i, [o + T * W + i]⟩), g.WellFormed V := by
  intro g hg
  simp only [stagesCodes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨j, hj, hg | ⟨g', hg', rfl⟩⟩ | hg | ⟨i, hi, rfl⟩
  · exact (S.hR j hj g hg).2
  · exact GateCode.WellFormed.shift (S.block hj) (S.hgs g' hg')
  · exact (hRd g hg).2
  · have := S.ho
    exact wellFormed_cnot (by omega) (by omega) (by omega)

end AdaptiveSearch

open Turing.MultiTapeTM ComputableInPolyTime AdaptiveSearch in
/-- **Adaptive calls to a quantum search.** A polynomial-time procedure that asks `T` questions
`Q (x, ys)` of length `L` in a row, each from the input `x` and the earlier answers `ys`, and then
decides `dec (x, ys)`, is carried out by a uniform family `G`. When `F` solves every question with
an answer with probability at least `1 - δ`, and the procedure decides `b` on every list of valid
answers, `G` accepts with probability at least `1 - T δ` if `b` holds and at most `T δ` if not. -/
theorem UniformCircuitFamily.exists_adaptiveSearch (F : UniformCircuitFamily)
    {L T : ℕ → ℕ} (hT : ComputableInPolyTime T encUnary encUnary)
    {Q : List Bool × List (List Bool) → List Bool}
    (hQ : ComputableInPolyTime Q (encProd encBits (encList encBits)) encBits)
    (hQlen : ∀ x ys, (Q (x, ys)).length = L x.length)
    {dec : List Bool × List (List Bool) → Bool}
    (hdec : ComputableInPolyTime dec (encProd encBits (encList encBits)) encBool) :
    ∃ G : UniformCircuitFamily, ∀ (ok : List Bool × List Bool → Bool) (x : List Bool) (b : Bool)
      (δ : ℝ), 0 ≤ δ →
      (∀ ys, (∃ y, ok (Q (x, ys), y) = true) → 1 - δ ≤ F.searchProb ok (Q (x, ys))) →
      (∀ ys : List (List Bool), ys.length = T x.length → (∀ y ∈ ys, y.length = L x.length) →
        Valid ok (fun ys => Q (x, ys)) ys → dec (x, ys) = b) →
      (b = true → 1 - T x.length * δ ≤ G.acceptProb x) ∧
        (b = false → G.acceptProb x ≤ T x.length * δ) := by
  have hL : ComputableInPolyTime L encUnary encUnary := by
    have h : L = fun n => (Q (List.replicate n false, [])).length := by
      funext n
      rw [hQlen, List.length_replicate]
    rw [h]
    polytime
  have hW := F.computableInPolyTime_width
  set Wf : ℕ → ℕ := fun n => F.width (L n) with hWf
  have hWfp : ComputableInPolyTime Wf encUnary encUnary := hW.comp hL
  have hstage : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
      Q (p.2.take p.1.1, outs (p.1.1 + 1) (Wf p.1.1) (L p.1.1) p.1.2 p.2))
      (encProd (encProd encUnary encUnary) encBits) encBits := by
    polytime [outs]
  obtain ⟨ws, Rs, -, hws, hRs, -, -, hRscl, hRsrun⟩ :=
    exists_reversibleXorFamily_param (enc := encProd encUnary encUnary)
      (n := fun p => p.1 + 1 + p.2 * Wf p.1) (m := fun p => Wf p.1) (by polytime) (by polytime)
      hstage
  have hpost : ComputableInPolyTime (fun p : ℕ × List Bool =>
      post dec p.1 (p.1 + 1) (Wf p.1) (L p.1) (T p.1) p.2) (encProd encUnary encBits) encBits := by
    polytime [post, outs]
  obtain ⟨wd, Rd, -, hwd, hRd, -, -, hRdcl, hRdrun⟩ :=
    exists_reversibleXorFamily_param (enc := encUnary) (n := fun n => n + 1 + T n * Wf n)
      (m := fun _ => 1) (by polytime) (by polytime) hpost
  set V : ℕ → ℕ := fun n => n + 1 + T n * Wf n + 1 + wd n +
    ((List.range (T n)).map fun j => ws (n, j)).sum with hVdef
  have hwsV (n j : ℕ) (hj : j < T n) : ws (n, j) ≤ V n := by
    have : ws (n, j) ≤ ((List.range (T n)).map fun j => ws (n, j)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    simp only [hVdef]
    omega
  have hVd (n : ℕ) : n + 1 + T n * Wf n + 1 + wd n ≤ V n := by
    simp only [hVdef]
    omega
  have hS (n : ℕ) : Setup Q n (n + 1) (Wf n) (L n) (T n) (V n) (F.gates (L n))
      (fun j => Rs (n, j)) :=
    { ho := rfl
      hgs := F.wellFormed _
      hLW := F.le_width _
      hV := le_trans (by omega) (hVd n)
      hR := fun j hj => (hRscl (n, j)).mono (hwsV n j hj)
      hRrun := fun j hj => hRsrun (n, j) _ (hwsV n j hj) }
  have hG := F.computableInPolyTime_gates
  refine ⟨{ width := V
            gates := fun n => stagesCodes (fun j => Rs (n, j)) (F.gates (L n)) (n + 1) (Wf n)
              (T n) ++ (Rd n ++ (List.range 1).map fun i => ⟨false, i, [n + 1 + T n * Wf n + i]⟩)
            computableInPolyTime_width := by
              have _ := unary_sum
              polytime
            computableInPolyTime_gates := by
              polytime [stagesCodes, GateCode.shift, GateCode.relabel]
            le_width := fun n => le_trans (by omega) (hVd n)
            width_pos := fun n => lt_of_lt_of_le (by omega) (hVd n)
            wellFormed := fun n => wellFormed_codes (hS n) (le_trans (by omega) (hVd n))
              ((hRdcl n).mono (le_trans (by omega) (hVd n))) }, fun ok x b δ hδ hF hb => ?_⟩
  have hVx := hVd x.length
  exact acceptProb_of_le_measureProb_readBit (m := V x.length) _ _
    (le_measureProb (hS x.length) (by omega) ((hRdcl _).mono (by omega)) (hRdrun _ _ (by omega))
      rfl hδ (fun ys hs => by simpa only [searchProb_eq F ok (hQlen x ys)] using hF ys hs) hb)

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM ComputableInPolyTime

/-- **Adaptive calls to a quantum search decide problems in `BQP`.** A problem `A` is in `BQP`
when a polynomial-time procedure decides it from the answers to `T` questions `Q (a, ys)` of
length `L` asked in a row, as long as every question with an answer gets one, and a uniform family
answers each such question with probability at least `1 - δ` for `T δ ≤ 1 / 3`. -/
theorem mem_BQP_of_adaptiveSearch {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (F : UniformCircuitFamily) {ok : List Bool × List Bool → Bool}
    {L T : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    {Q : α × List (List Bool) → List Bool}
    (hQ : ComputableInPolyTime Q (encProd enc (encList encBits)) encBits)
    (hQlen : ∀ a ys, (Q (a, ys)).length = L (enc a).length)
    {dec : α × List (List Bool) → Bool}
    (hdec : ComputableInPolyTime dec (encProd enc (encList encBits)) encBool)
    {δ : ℕ → ℝ} (hTδ : ∀ n, T n * δ n ≤ 1 / 3)
    (hF : ∀ a ys, (∃ y, ok (Q (a, ys), y) = true) →
      1 - δ (enc a).length ≤ F.searchProb ok (Q (a, ys)))
    (hA : ∀ a ys, ys.length = T (enc a).length → (∀ y ∈ ys, y.length = L (enc a).length) →
      AdaptiveSearch.Valid ok (fun ys => Q (a, ys)) ys → (dec (a, ys) = true ↔ a ∈ A)) :
    A ∈ BQP enc := by
  classical
  obtain ⟨gQ, hgQ, hQa⟩ := hQ.exists_bits_extension
  obtain ⟨gd, hgd, hda⟩ := hdec.exists_bool_extension
  set Q' : List Bool × List (List Bool) → List Bool := fun p =>
    (gQ (encProd encBits (encList encBits) p) ++ List.replicate (L p.1.length) false).take
      (L p.1.length)
  have hpair : ComputableInPolyTime (fun p : List Bool × List (List Bool) =>
      encProd encBits (encList encBits) p) (encProd encBits (encList encBits)) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hQ' : ComputableInPolyTime Q' (encProd encBits (encList encBits)) encBits := by
    have := hgQ.comp hpair
    polytime
  have hdec' : ComputableInPolyTime (fun p : List Bool × List (List Bool) =>
      gd (encProd encBits (encList encBits) p)) (encProd encBits (encList encBits)) encBool :=
    hgd.comp hpair
  have hQ'a (a : α) (ys : List (List Bool)) : Q' (enc a, ys) = Q (a, ys) := by
    simp only [Q', ← hQlen a ys]
    rw [show encProd encBits (encList encBits) (enc a, ys) = encProd enc (encList encBits) (a, ys)
      from rfl, hQa, encBits_apply, List.take_left' rfl]
  obtain ⟨G, hG⟩ := F.exists_adaptiveSearch (L := L) hT hQ' (fun x ys => by simp [Q']) hdec'
  refine ⟨G, fun a => ?_⟩
  have h := hG ok (enc a) (decide (a ∈ A)) (max (δ (enc a).length) 0) (le_max_right _ _)
    (fun ys hs => by
      simp only [hQ'a] at hs ⊢
      exact (sub_le_sub_left (le_max_left _ _) 1).trans (hF a ys hs)) (fun ys hl hy hv => by
      simp only [hQ'a] at hv ⊢
      rw [show encProd encBits (encList encBits) (enc a, ys) =
        encProd enc (encList encBits) (a, ys) from rfl, hda]
      exact Bool.eq_iff_iff.mpr ((hA a ys hl hy hv).trans decide_eq_true_iff.symm))
  have : T (enc a).length * max (δ (enc a).length) 0 ≤ 1 / 3 := by
    rcases le_total (δ (enc a).length) 0 with h0 | h0
    · simp only [max_eq_right h0, mul_zero]
      norm_num
    · simpa only [max_eq_left h0] using hTδ (enc a).length
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have := h.1 (decide_eq_true ha)
    linarith
  · exact (h.2 (decide_eq_false ha)).trans (by linarith)

end Cslib.Complexity
