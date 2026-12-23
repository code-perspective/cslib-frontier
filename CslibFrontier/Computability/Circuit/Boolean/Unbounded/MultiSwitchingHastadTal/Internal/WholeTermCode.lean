/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad

/-!
# Whole-term `8k`-alphabet encoding and canonical multi-switching tree

Internal engine for Håstad's whole-term multi-switching lemma (J. Håstad, *On the correlation of
parity and small-depth circuits*, 2014; encoding style after [Razborov1995]).

Builds the `r`-round canonical common decision tree `multiTree` for a family of `M` width-`k`
DNFs with variable-nodup terms, and proves the counting bound
`card_filter_exists_not_shallow_multiTree_le`: under `(32 * k + 1) * ℓ ≤ #ρ₀.free`, at most a
`2 * M ^ a / (2 ^ m) ^ a` fraction of `ρ₀.extensions ℓ` leave some input with a non-`m`-shallow
DNF at its `(a - 1)`-round `multiTree` leaf.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, 2014.
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M k : ℕ}

private structure MultiSymbol where
  pos : ℕ
  yVal : Bool
  xVal : Bool
  endTerm : Bool
  deriving DecidableEq

private structure TraceStep (n : ℕ) where
  term : Term (Fin n)
  vars : List (Fin n)

private def symbolSet (k : ℕ) : Finset MultiSymbol :=
  (range k ×ˢ ((univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ (univ : Finset Bool)))).image
    fun ⟨p, y, x, e⟩ => ⟨p, y, x, e⟩

private theorem mem_symbolSet_of_lt {s : MultiSymbol} (hs : s.pos < k) : s ∈ symbolSet k :=
  mem_image.2 ⟨(s.pos, s.yVal, s.xVal, s.endTerm),
    by simpa only [mem_product, mem_range, mem_univ, and_true] using hs, rfl⟩

private theorem card_symbolSet_le (k : ℕ) : #(symbolSet k) ≤ 8 * k :=
  card_image_le.trans (by
    simp only [card_product, card_range, card_univ, Fintype.card_bool]
    omega)

private theorem assign_comm_of_disjoint (θ : PartialAssignment (Fin n)) {A B : Finset (Fin n)}
    (hd : Disjoint A B) (a b : BitString n) :
    (θ.assign A a).assign B b = (θ.assign B b).assign A a := by
  funext i
  by_cases hA : i ∈ A
  · simp [hA, disjoint_left.1 hd hA]
  · by_cases hB : i ∈ B <;> simp [hA, hB]

private theorem assign_union (θ : PartialAssignment (Fin n)) (A B : Finset (Fin n))
    (z : BitString n) : (θ.assign A z).assign B z = θ.assign (A ∪ B) z := by
  funext i
  by_cases hB : i ∈ B <;> by_cases hA : i ∈ A <;> simp [hA, hB]

private theorem assign_update_cons (θ : PartialAssignment (Fin n)) (v : Fin n) (L : List (Fin n))
    (z : BitString n) :
    PartialAssignment.assign (Function.update θ v (some (z v))) L.toFinset z =
      θ.assign (v :: L).toFinset z := by
  funext i
  by_cases hi : i ∈ L.toFinset <;> rcases eq_or_ne i v with rfl | hne <;> simp_all

private theorem extends_assign_left {θ σ : PartialAssignment (Fin n)} (h : θ.Extends σ)
    (V : Finset (Fin n)) (y : BitString n) : (θ.assign V y).Extends (σ.assign V y) :=
  fun i b hi => by
    by_cases hiV : i ∈ V
    · simp_all
    · simpa [hiV] using h i b (by simpa [hiV] using hi)

private theorem mem_map_fst_of_mem_queried {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)}
    {t : Term (Fin n)} (ht : F.firstTerm σ = some t) {v : Fin n} (hv : v ∈ F.queried σ) :
    v ∈ t.map Prod.fst := by
  simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
  obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
  exact List.mem_map.2 ⟨(v, b), hb, rfl⟩

private theorem term_satisfying_of_mem {t : Term (Fin n)} (ht : (t.map Prod.fst).Nodup)
    {l : Literal (Fin n)} (hl : l ∈ t) : t.satisfying l.1 = l.2 := by
  induction t with
  | nil => simp at hl
  | cons a t ih =>
    obtain ⟨w, c⟩ := a
    obtain ⟨hat, ht'⟩ := List.nodup_cons.1 ht
    rcases List.mem_cons.1 hl with rfl | hl'
    · simp [Term.satisfying]
    · simpa [Term.satisfying, List.lookup_cons, beq_eq_false_iff_ne.2 fun h =>
        hat (List.mem_map.2 ⟨l, hl', h⟩)] using ih ht' hl'

private theorem firstTerm_assign_satisfying_whole {F : DNF (Fin n)}
    {σ θ : PartialAssignment (Fin n)} {t : Term (Fin n)}
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup) (ht : F.firstTerm σ = some t) (hext : θ.Extends σ) :
    F.firstTerm (θ.assign (F.queried σ).toFinset t.satisfying) = some t := by
  have hext' : (θ.assign (F.queried σ).toFinset t.satisfying).Extends σ := fun i b hi => by
    have hiq : i ∉ (F.queried σ).toFinset := fun h => by
      simp [DNF.free_of_mem_queried (List.mem_toFinset.1 h)] at hi
    simpa [hiq] using hext i b hi
  have hnotfal : ¬ t.FalsifiedBy (θ.assign (F.queried σ).toFinset t.satisfying) := by
    rintro ⟨l, hl, hθ⟩
    by_cases hmem : l.1 ∈ (F.queried σ).toFinset
    · simp [hmem, term_satisfying_of_mem (hnd t (List.mem_of_find?_eq_some ht)) hl] at hθ
    · rw [PartialAssignment.assign_of_notMem hmem] at hθ
      cases hσv : σ l.1 with
      | none =>
        exact hmem (List.mem_toFinset.2 (by
          simp only [DNF.queried, ht, Option.map_some, Option.getD_some]
          exact Term.mem_freeVars.2 ⟨l.2, hl, hσv⟩))
      | some c =>
        exact (by simpa using List.find?_some ht : ¬ t.FalsifiedBy σ)
          ⟨l, hl, (hext _ _ hσv ▸ hθ) ▸ hσv⟩
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨-, as, bs, rfl, has⟩ := ht
  refine ⟨by simp [hnotfal], as, bs, rfl, fun a ha => ?_⟩
  simpa using (by simpa using has a ha : a.FalsifiedBy σ).mono hext'

private def stageCode8 (t : Term (Fin n)) (y x : BitString n) : List (Fin n) → List MultiSymbol
  | [] => []
  | v :: W => ⟨(t.map Prod.fst).idxOf v, y v, x v, W.isEmpty⟩ :: stageCode8 t y x W

@[local simp]
private theorem length_stageCode8 (t : Term (Fin n)) (y x : BitString n) (W : List (Fin n)) :
    (stageCode8 t y x W).length = W.length := by
  induction W <;> simp_all [stageCode8]

private theorem pos_lt_of_mem_stageCode8 {t : Term (Fin n)} {y x : BitString n} {W : List (Fin n)}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {e : MultiSymbol} (he : e ∈ stageCode8 t y x W) :
    e.pos < t.length := by
  induction W with
  | nil => simp [stageCode8] at he
  | cons v W ih =>
    rcases List.mem_cons.1 he with rfl | he'
    · simpa using List.idxOf_lt_length_iff.2 (hW v List.mem_cons_self)
    · exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw)) he'

private def roundTrace (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) : List (TraceStep n) :=
  if q = 0 then []
  else if _h : F.queried σ = [] then []
  else
    ⟨(F.firstTerm σ).getD [], F.queried σ⟩ ::
      roundTrace F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt _h y

@[local simp]
private theorem roundTrace_zero (F : DNF (Fin n)) (σ : PartialAssignment (Fin n))
    (y : BitString n) : roundTrace F 0 σ y = [] := by
  rw [roundTrace, ite_eq_left rfl]

private theorem roundTrace_step {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)} {q : ℕ}
    (hq : q ≠ 0) (h : F.queried σ ≠ []) (y : BitString n) :
    roundTrace F q σ y =
      ⟨(F.firstTerm σ).getD [], F.queried σ⟩ ::
        roundTrace F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y := by
  rw [roundTrace, ite_eq_right hq, dite_eq_right h]

private def termList (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) : List (Fin n) :=
  (roundTrace F q σ y).flatMap TraceStep.vars

private def traceAssign :
    List (TraceStep n) → PartialAssignment (Fin n) → PartialAssignment (Fin n)
  | [], θ => θ
  | st :: tr, θ => (traceAssign tr θ).assign st.vars.toFinset st.term.satisfying

private def traceCode (y x : BitString n) : List (TraceStep n) → List MultiSymbol
  | [] => []
  | st :: tr => stageCode8 st.term y x st.vars ++ traceCode y x tr

private theorem length_traceCode (tr : List (TraceStep n)) (y x : BitString n) :
    (traceCode y x tr).length = (tr.flatMap TraceStep.vars).length := by
  induction tr <;> simp_all [traceCode]

private theorem traceAssign_extends (tr : List (TraceStep n)) {σ θ : PartialAssignment (Fin n)}
    (hext : θ.Extends σ) (hsub : (tr.flatMap TraceStep.vars).toFinset ⊆ σ.free) :
    (traceAssign tr θ).Extends σ := by
  induction tr with
  | nil => exact hext
  | cons st tr ih =>
    simp only [List.flatMap_cons, List.toFinset_append, union_subset_iff] at hsub
    exact fun i b hi => by
      have hnf : i ∉ st.vars.toFinset := fun h => by
        simp [PartialAssignment.mem_free.1 (hsub.1 h)] at hi
      simpa [traceAssign, hnf] using ih hsub.2 i b hi

private theorem traceAssign_assign_of_disjoint (tr : List (TraceStep n))
    (θ : PartialAssignment (Fin n)) {V : Finset (Fin n)}
    (hV : Disjoint V (tr.flatMap TraceStep.vars).toFinset) (a : BitString n) :
    traceAssign tr (θ.assign V a) = (traceAssign tr θ).assign V a := by
  induction tr with
  | nil => rfl
  | cons st tr ih =>
    simp only [List.flatMap_cons, List.toFinset_append, disjoint_union_right] at hV
    simp only [traceAssign, ih hV.2, assign_comm_of_disjoint _ hV.1]

private theorem free_traceAssign_of_disjoint (tr : List (TraceStep n))
    {θ : PartialAssignment (Fin n)} (hd : Disjoint (tr.flatMap TraceStep.vars).toFinset θ.free) :
    (traceAssign tr θ).free = θ.free := by
  induction tr with
  | nil => rfl
  | cons st tr ih =>
    simp only [List.flatMap_cons, List.toFinset_append, disjoint_union_left] at hd
    simp only [traceAssign, PartialAssignment.free_assign, ih hd.2,
      sdiff_eq_self_of_disjoint hd.1.symm]

private theorem pos_lt_of_mem_traceCode {tr : List (TraceStep n)} {y x : BitString n}
    (htr : ∀ st ∈ tr, st.term.length ≤ k ∧ ∀ v ∈ st.vars, v ∈ st.term.map Prod.fst)
    {e : MultiSymbol} (he : e ∈ traceCode y x tr) : e.pos < k := by
  induction tr with
  | nil => simp [traceCode] at he
  | cons st tr ih =>
    rcases List.mem_append.1 he with h1 | h2
    · obtain ⟨hlen, hvars⟩ := htr st List.mem_cons_self
      exact (pos_lt_of_mem_stageCode8 hvars h1).trans_le hlen
    · exact ih (fun st' hst' => htr st' (List.mem_cons_of_mem _ hst')) h2

private theorem length_queried_le {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k)
    (σ : PartialAssignment (Fin n)) : (F.queried σ).length ≤ k := by
  cases ht : F.firstTerm σ with
  | none => simp [DNF.queried, ht]
  | some t =>
    simpa only [DNF.queried, ht, Option.map_some, Option.getD_some, Term.freeVars,
      List.length_map] using (List.length_filter_le _ _).trans
        (hlen t (List.mem_of_find?_eq_some ht))

private theorem toFinset_termList_subset_free (F : DNF (Fin n)) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) :
    (termList F q σ y).toFinset ⊆ σ.free := by
  by_cases hq : q = 0
  · subst hq
    simp [termList]
  by_cases h : F.queried σ = []
  · have htr : roundTrace F q σ y = [] := by
      rw [roundTrace, ite_eq_right hq, dite_eq_left h]
    simp [termList, htr]
  rw [termList, roundTrace_step hq h, List.flatMap_cons, List.toFinset_append]
  exact union_subset DNF.toFinset_queried_subset_free
    ((toFinset_termList_subset_free F (q - (F.queried σ).length)
      (σ.assign (F.queried σ).toFinset y) y).trans
        (PartialAssignment.free_assign σ (F.queried σ).toFinset y ▸ sdiff_subset))
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem length_termList_le {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k)
    (q : ℕ) (σ : PartialAssignment (Fin n)) (y : BitString n) :
    (termList F q σ y).length ≤ q + k - 1 := by
  by_cases hq : q = 0
  · subst hq
    simp [termList]
  by_cases h : F.queried σ = []
  · have htr : roundTrace F q σ y = [] := by
      rw [roundTrace, ite_eq_right hq, dite_eq_left h]
    simp [termList, htr]
  have hVk : (F.queried σ).length ≤ k := length_queried_le hlen σ
  have hVpos : 0 < (F.queried σ).length := List.length_pos_of_ne_nil h
  simp only [termList, roundTrace_step hq h, List.flatMap_cons, List.length_append]
  by_cases hle : q ≤ (F.queried σ).length
  · simp only [Nat.sub_eq_zero_of_le hle, roundTrace_zero, List.flatMap_nil,
      List.length_nil, add_zero]
    omega
  · have ih := length_termList_le hlen (q - (F.queried σ).length)
      (σ.assign (F.queried σ).toFinset y) y
    dsimp only [termList] at ih
    omega
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem roundTrace_spec {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k)
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) :
    let W := termList F q σ y
    W.Nodup ∧ (q ≤ F.pathLength σ y → q ≤ W.length) ∧
      ∀ st ∈ roundTrace F q σ y, st.term.length ≤ k ∧ ∀ v ∈ st.vars, v ∈ st.term.map Prod.fst := by
  by_cases hq : q = 0
  · subst hq
    simp [termList]
  by_cases h : F.queried σ = []
  · have htr : roundTrace F q σ y = [] := by
      rw [roundTrace, ite_eq_right hq, dite_eq_left h]
    simp [termList, htr, DNF.pathLength_of_queried_eq_nil h]
  set V := F.queried σ
  set σ' := σ.assign V.toFinset y
  have hWstep : termList F q σ y = V ++ termList F (q - V.length) σ' y := by
    simp only [termList, roundTrace_step hq h, List.flatMap_cons, V, σ']
  have hsub' := toFinset_termList_subset_free F (q - V.length) σ' y
  obtain ⟨hnd', hge', hst'⟩ := roundTrace_spec hlen hnd (q - V.length) σ' y
  refine ⟨by rw [hWstep, List.nodup_append]
             exact ⟨DNF.nodup_queried hnd, hnd', fun v hv₁ _ hw₂ hvw =>
               (mem_sdiff.1 (PartialAssignment.free_assign σ V.toFinset y ▸
                 hsub' (List.mem_toFinset.2 (hvw ▸ hw₂)))).2 (List.mem_toFinset.2 hv₁)⟩,
    fun hpath => by
      rw [hWstep, List.length_append]
      rw [DNF.pathLength_of_queried_ne_nil h] at hpath
      have := hge' (by
        dsimp only [V, σ'] at hpath ⊢
        omega)
      omega,
    fun st hmem => by
      rw [roundTrace_step hq h] at hmem
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · cases ht : F.firstTerm σ with
        | none => exact absurd (by simp [V, DNF.queried, ht]) h
        | some t =>
          exact ⟨hlen t (List.mem_of_find?_eq_some ht),
            fun v hv => mem_map_fst_of_mem_queried ht hv⟩
      · exact hst' st hmem'⟩
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private structure DecodeState (n : ℕ) where
  θx : PartialAssignment (Fin n)
  queried : Finset (Fin n)
  rest : List MultiSymbol

private def roundDecodeAux (F : DNF (Fin n)) (m : ℕ) :
    Option (Term (Fin n)) → ℕ → PartialAssignment (Fin n) → PartialAssignment (Fin n) →
      Finset (Fin n) → List MultiSymbol → DecodeState n
  | _, _, _, θx, Q, [] => ⟨θx, Q, []⟩
  | cur, cnt, θy, θx, Q, sym :: rest =>
    let t := cur.getD ((F.firstTerm θy).getD [])
    match (t.map Prod.fst)[sym.pos]? with
    | none => ⟨θx, Q, rest⟩
    | some v =>
      let θy' := Function.update θy v (some sym.yVal)
      let θx' := Function.update θx v (some sym.xVal)
      if sym.endTerm then
        if m ≤ cnt + 1 then ⟨θx', insert v Q, rest⟩
        else roundDecodeAux F m none (cnt + 1) θy' θx' (insert v Q) rest
      else roundDecodeAux F m (some t) (cnt + 1) θy' θx' (insert v Q) rest

private theorem roundDecodeAux_stageCode8 {F : DNF (Fin n)} {m : ℕ} {t : Term (Fin n)}
    {W : List (Fin n)} (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) (hne : W ≠ []) (y x : BitString n)
    (cnt : ℕ) (θy θx : PartialAssignment (Fin n)) (Q : Finset (Fin n)) (rest : List MultiSymbol) :
    roundDecodeAux F m (some t) cnt θy θx Q (stageCode8 t y x W ++ rest) =
      if m ≤ cnt + W.length then
        ⟨θx.assign W.toFinset x, Q ∪ W.toFinset, rest⟩
      else
        roundDecodeAux F m none (cnt + W.length)
          (θy.assign W.toFinset y) (θx.assign W.toFinset x) (Q ∪ W.toFinset) rest := by
  induction W generalizing cnt θy θx Q with
  | nil => exact absurd rfl hne
  | cons v W ih =>
    have hv := List.getElem?_idxOf (hW v List.mem_cons_self)
    have hset (L : List (Fin n)) : insert v Q ∪ L.toFinset = Q ∪ (v :: L).toFinset := by
      rw [List.toFinset_cons, union_insert, insert_union]
    cases W with
    | nil =>
      rw [stageCode8, stageCode8, List.cons_append, List.nil_append, roundDecodeAux]
      simp only [Option.getD_some, hv, List.isEmpty_nil, ↓reduceIte, List.length_singleton]
      have h1 (θ : PartialAssignment (Fin n)) (z : BitString n) :
          Function.update θ v (some (z v)) = θ.assign [v].toFinset z := by
        funext i
        rcases eq_or_ne i v with rfl | hne <;> simp [hne]
      rw [h1 θx x, h1 θy y, show insert v Q = Q ∪ [v].toFinset by
        simpa only [List.toFinset_nil, union_empty] using hset []]
    | cons w W =>
      rw [stageCode8, List.cons_append, roundDecodeAux]
      simp only [Option.getD_some, hv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil w W) (cnt + 1),
        assign_update_cons θy v (w :: W) y, assign_update_cons θx v (w :: W) x, hset (w :: W),
        show cnt + 1 + (w :: W).length = cnt + (v :: w :: W).length by
          simp only [List.length_cons]
          omega]

private theorem roundDecodeAux_none {F : DNF (Fin n)} {m cnt : ℕ}
    {θy θx : PartialAssignment (Fin n)} {Q : Finset (Fin n)} {code : List MultiSymbol} :
    roundDecodeAux F m none cnt θy θx Q code =
      roundDecodeAux F m (some ((F.firstTerm θy).getD [])) cnt θy θx Q code := by
  cases code <;> simp [roundDecodeAux]

private theorem roundDecodeAux_roundCode {F : DNF (Fin n)}
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup)
    {m q cnt : ℕ} (hq : 1 ≤ q) (hcm : cnt + q = m)
    {σ θy θx : PartialAssignment (Fin n)} {y x : BitString n} (hpath : q ≤ F.pathLength σ y)
    (hext : θy.Extends σ) (Q : Finset (Fin n)) (rest : List MultiSymbol) :
    roundDecodeAux F m none cnt (traceAssign (roundTrace F q σ y) θy)
        (traceAssign (roundTrace F q σ y) θx) Q (traceCode y x (roundTrace F q σ y) ++ rest) =
      ⟨θx.assign (termList F q σ y).toFinset x, Q ∪ (termList F q σ y).toFinset, rest⟩ := by
  have hne : F.queried σ ≠ [] := fun h0 => by
    rw [DNF.pathLength_of_queried_eq_nil h0] at hpath
    omega
  cases ht : F.firstTerm σ with
  | none => exact absurd (by simp [DNF.queried, ht]) hne
  | some t =>
    set V := F.queried σ
    set σ' := σ.assign V.toFinset y
    set tr' := roundTrace F (q - V.length) σ' y
    have hsub' : (tr'.flatMap TraceStep.vars).toFinset ⊆ σ'.free :=
      toFinset_termList_subset_free F (q - V.length) σ' y
    rw [termList, roundTrace_step (by omega) hne, ht, Option.getD_some]
    simp only [traceCode, traceAssign, List.flatMap_cons, List.append_assoc]
    rw [roundDecodeAux_none,
      firstTerm_assign_satisfying_whole hnd ht
        (traceAssign_extends tr' hext
          (hsub'.trans (PartialAssignment.free_assign σ V.toFinset y ▸ sdiff_subset))),
      Option.getD_some,
      roundDecodeAux_stageCode8 (fun v hv => mem_map_fst_of_mem_queried ht hv) hne]
    have hassign (θ : PartialAssignment (Fin n)) (z : BitString n) :
        ((traceAssign tr' θ).assign V.toFinset t.satisfying).assign V.toFinset z =
          traceAssign tr' (θ.assign V.toFinset z) := by
      rw [PartialAssignment.assign_assign, traceAssign_assign_of_disjoint tr' θ
        ((PartialAssignment.free_assign σ V.toFinset y ▸ disjoint_sdiff_self_right).mono_right
          hsub') z]
    have hVlen : (F.queried σ).length = V.length := rfl
    split_ifs with hm
    · rw [hassign θx x]
      simp [traceAssign, traceCode, tr', V, σ',
        Nat.sub_eq_zero_of_le (show q ≤ (F.queried σ).length by omega)]
    · have hpath' : q - V.length ≤ F.pathLength σ' y := by
        rw [DNF.pathLength_of_queried_ne_nil hne] at hpath
        change q - V.length ≤ F.pathLength (σ.assign (F.queried σ).toFinset y) y
        omega
      rw [hassign θy y, hassign θx x,
        roundDecodeAux_roundCode hnd (by omega) (by omega) hpath'
          (extends_assign_left hext V.toFinset y) (Q ∪ V.toFinset) rest,
        assign_union, List.toFinset_append, union_assoc]
      rfl
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt hne y

private def multiDecodeAux (Fs : Fin M → DNF (Fin n)) (m : ℕ) :
    List (Fin M) → PartialAssignment (Fin n) → Finset (Fin n) → List MultiSymbol →
      PartialAssignment (Fin n)
  | [], θ, Q, _ => θ.unassign Q
  | i :: is, θ, Q, code =>
    let st := roundDecodeAux (Fs i) m none 0 θ θ Q code
    multiDecodeAux Fs m is st.θx st.queried st.rest

open scoped Classical in
/-- Canonical `r`-round common decision tree for `Fs` with per-round threshold `m`. -/
noncomputable def multiTree (Fs : Fin M → DNF (Fin n)) (m : ℕ) :
    ℕ → PartialAssignment (Fin n) → DecisionTree (Fin n) (PartialAssignment (Fin n))
  | 0, σ => .leaf σ
  | r + 1, σ =>
    if h : ∃ i : Fin M, ∃ y : BitString n, m ≤ (Fs i).pathLength σ y then
      let W := termList (Fs h.choose) m σ h.choose_spec.choose
      graft W (fun a => multiTree Fs m r (σ.assign W.toFinset a)) (fun _ => false)
    else .leaf σ

/-- Depth bound for `multiTree` on `M` width-`k` DNFs. -/
theorem depth_multiTree_le (Fs : Fin M → DNF (Fin n)) {m : ℕ}
    (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k) (r : ℕ) (σ : PartialAssignment (Fin n)) :
    (multiTree Fs m r σ).depth ≤ r * (m + k - 1) := by
  induction r generalizing σ with
  | zero => simp [multiTree]
  | succ r ih =>
    unfold multiTree
    split_ifs with h
    · refine (depth_graft_le _ _ _ (d := r * (m + k - 1)) fun a => ih _).trans ?_
      rw [Nat.succ_mul, add_comm (r * (m + k - 1))]
      exact Nat.add_le_add_right (length_termList_le (hlen h.choose) m σ h.choose_spec.choose) _
    · simp

private theorem assign_graft_eval_eq {W : List (Fin n)} {σ : PartialAssignment (Fin n)}
    (hWsub : W.toFinset ⊆ σ.free) (x : BitString n) :
    σ.assign W.toFinset (fun j => if j ∈ W then σ.fill x j else false) =
      σ.assign W.toFinset x := by
  funext j
  by_cases hj : j ∈ W.toFinset
  · simp [hj, List.mem_toFinset.1 hj, PartialAssignment.mem_free.1 (hWsub hj)]
  · simp [hj]

/-- Every leaf reached by `multiTree` extends `σ` and preserves `σ.fill x`. -/
theorem eval_multiTree_extends_and_fill (Fs : Fin M → DNF (Fin n)) (m r : ℕ)
    (σ : PartialAssignment (Fin n)) (x : BitString n) :
    ((multiTree Fs m r σ).eval (σ.fill x)).Extends σ ∧
      ((multiTree Fs m r σ).eval (σ.fill x)).fill x = σ.fill x := by
  induction r generalizing σ with
  | zero => exact ⟨PartialAssignment.Extends.refl σ, rfl⟩
  | succ r ih =>
    unfold multiTree
    split_ifs with h
    · have hWsub := toFinset_termList_subset_free (Fs h.choose) m σ h.choose_spec.choose
      rw [eval_graft, assign_graft_eval_eq hWsub x,
        ← PartialAssignment.fill_assign hWsub (a := x) (x := x) fun _ _ => rfl]
      exact ⟨(ih _).1.trans (PartialAssignment.extends_assign hWsub x), (ih _).2⟩
    · exact ⟨PartialAssignment.Extends.refl σ, rfl⟩

private def MultiEnc (Fs : Fin M → DNF (Fin n)) (m k r₀ : ℕ)
    (σ : PartialAssignment (Fin n)) : Prop :=
  ∃ (θ : PartialAssignment (Fin n)) (idxs : List (Fin M)) (code : List MultiSymbol),
    θ.Extends σ ∧ idxs.length = r₀ ∧ r₀ * m ≤ code.length ∧ code.length ≤ r₀ * (m + k - 1) ∧
    #θ.free + code.length = #σ.free ∧ (∀ e ∈ code, e.pos < k) ∧
    ∀ Q, multiDecodeAux Fs m idxs θ Q code = σ.unassign Q

private theorem exists_multiEncoding_of_not_forall_shallow (Fs : Fin M → DNF (Fin n)) {m : ℕ}
    (hm : 1 ≤ m) (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k)
    (hnd : ∀ i c, c ∈ Fs i → (c.map Prod.fst).Nodup) (r : ℕ) (σ : PartialAssignment (Fin n))
    (x : BitString n)
    (hbad : ¬ ∀ i : Fin M,
      Shallow m ((multiTree Fs m r σ).eval (σ.fill x)) (fun z => (Fs i).eval z)) :
    MultiEnc Fs m k (r + 1) σ := by
  have prepend {r₀ σ i y} (hy : m ≤ (Fs i).pathLength σ y)
      (h₁ : MultiEnc Fs m k r₀ (σ.assign (termList (Fs i) m σ y).toFinset x)) :
      MultiEnc Fs m k (r₀ + 1) σ := by
    obtain ⟨θ₁, idxs₁, code₁, hext₁, hlen₁, hge₁, hle₁, hfree₁, hpos₁, hdec₁⟩ := h₁
    set tr := roundTrace (Fs i) m σ y
    set W := termList (Fs i) m σ y
    have hWsub := toFinset_termList_subset_free (Fs i) m σ y
    have hWle := length_termList_le (hlen i) m σ y
    obtain ⟨hWnd, hWge', htr⟩ := roundTrace_spec (hlen i) (hnd i) m σ y
    have hWge := hWge' hy
    have hext_σ := hext₁.trans (PartialAssignment.extends_assign hWsub x)
    have hθW : ∀ v ∈ W.toFinset, θ₁ v = some (x v) :=
      fun v hv => hext₁ v (x v) (PartialAssignment.assign_of_mem hv x)
    have hθfree : #(traceAssign tr θ₁).free = #θ₁.free :=
      congrArg card (free_traceAssign_of_disjoint tr (disjoint_left.2 fun v hv hvf =>
        Option.some_ne_none _ ((hθW v hv).symm.trans (PartialAssignment.mem_free.1 hvf))))
    have hcard_σ₁ : #(σ.assign W.toFinset x).free + W.length = #σ.free :=
      (PartialAssignment.free_assign σ W.toFinset x).symm ▸
        List.toFinset_card_of_nodup hWnd ▸ card_sdiff_add_card_eq_card hWsub
    have hclen : (traceCode y x tr ++ code₁).length = W.length + code₁.length :=
      (List.length_append ..).trans (congrArg (· + _) (length_traceCode tr y x))
    refine ⟨traceAssign tr θ₁, i :: idxs₁, traceCode y x tr ++ code₁,
      traceAssign_extends tr hext_σ hWsub, by simp [hlen₁], by nlinarith, by nlinarith, by omega,
      fun e he => (List.mem_append.1 he).elim (pos_lt_of_mem_traceCode htr) (hpos₁ e), fun Q => ?_⟩
    simp only [multiDecodeAux]
    rw [roundDecodeAux_roundCode (hnd i) hm (zero_add m) hy hext_σ Q code₁,
      PartialAssignment.assign_eq_self hθW, hdec₁ (Q ∪ W.toFinset)]
    exact PartialAssignment.unassign_union_assign hWsub x
  induction r generalizing σ with
  | zero =>
    obtain ⟨i, y, hy⟩ : ∃ i : Fin M, ∃ y : BitString n, m ≤ (Fs i).pathLength σ y :=
      by_contra fun h => hbad fun i =>
        DNF.complexity_lt_of_forall_pathLength_lt fun y => lt_of_not_ge fun hy => h ⟨i, y, hy⟩
    exact prepend hy ⟨_, [], [], .refl _, rfl, by simp, by simp, add_zero _, by simp, fun _ => rfl⟩
  | succ r ih =>
    unfold multiTree at hbad
    split_ifs at hbad with h
    · have hWsub := toFinset_termList_subset_free (Fs h.choose) m σ h.choose_spec.choose
      rw [eval_graft, assign_graft_eval_eq hWsub x,
        ← PartialAssignment.fill_assign hWsub (a := x) (x := x) fun _ _ => rfl] at hbad
      exact prepend h.choose_spec.choose_spec (ih _ hbad)
    · exact absurd (fun i => DNF.complexity_lt_of_forall_pathLength_lt fun y =>
        lt_of_not_ge fun hge => h ⟨i, y, hge⟩) hbad

private theorem sum_two_pow_sub_le (L : ℕ) :
    ∑ j ∈ range (L + 1), 2 ^ (L - j) ≤ 2 * 2 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [sum_range_succ', Nat.sub_zero, pow_succ]
    simp only [Nat.succ_sub_succ_eq_sub]
    omega

private def listPi {α : Type*} [DecidableEq α] (S : Finset α) (L : ℕ) : Finset (List α) :=
  (Fintype.piFinset fun _ : Fin L => S).image List.ofFn

private theorem mem_listPi {α : Type*} [DecidableEq α] {S : Finset α} {L : ℕ}
    {c : List α} (hc : c.length = L) (hmem : ∀ e ∈ c, e ∈ S) : c ∈ listPi S L := by
  subst hc
  exact mem_image.2 ⟨fun i => c[i], Fintype.mem_piFinset.2 fun i => hmem _ (List.getElem_mem _),
    List.ofFn_getElem⟩

private theorem card_listPi_le {α : Type*} [DecidableEq α] (S : Finset α) (L : ℕ) :
    #(listPi S L) ≤ (#S) ^ L :=
  card_image_le.trans_eq (by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin])

private theorem shallow_of_length_zero {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ 0)
    {m : ℕ} (hm : 0 < m) (σ : PartialAssignment (Fin n)) :
    Shallow m σ fun z => F.eval z :=
  DNF.complexity_lt_of_forall_pathLength_lt fun y => by
    have hq : F.queried σ = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (length_queried_le hlen σ))
    rwa [DNF.pathLength_of_queried_eq_nil hq]

open scoped Classical in
/-- Canonical-tree whole-term `8k`-alphabet multi-switching counting bound: among extensions in
`ρ₀.extensions ℓ` under `(32 * k + 1) * ℓ ≤ #ρ₀.free`, at most a `2 * M ^ a / (2 ^ m) ^ a`
fraction leave some input `x` with some `Fs i` not `m`-shallow at the leaf of the `(a - 1)`-round
`multiTree`. -/
theorem card_filter_exists_not_shallow_multiTree_le {m a ℓ : ℕ} (Fs : Fin M → DNF (Fin n))
    (ρ₀ : PartialAssignment (Fin n))
    (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k) (hnd : ∀ i c, c ∈ Fs i → (c.map Prod.fst).Nodup)
    (haℓ : a * (m + k - 1) ≤ ℓ) (hfree : (32 * k + 1) * ℓ ≤ #ρ₀.free) :
    (2 ^ m) ^ a * #((ρ₀.extensions ℓ).filter fun ρ =>
      ∃ x : BitString n, ¬ ∀ i : Fin M,
        Shallow m ((multiTree Fs m (a - 1) ρ).eval (ρ.fill x)) (fun z => (Fs i).eval z)) ≤
      2 * M ^ a * #(ρ₀.extensions ℓ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  rcases Nat.eq_zero_or_pos (a * m) with ham | ham
  · rw [show (2 ^ m) ^ a = 1 by rw [← pow_mul, mul_comm, ham, pow_zero], one_mul]
    exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [shallow_of_length_zero (hlen _) (Nat.pos_of_mul_pos_left ham)]
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_mul_pos_right ham)
  set Bad := (ρ₀.extensions ℓ).filter fun ρ => ∃ x : BitString n, ¬ ∀ i : Fin M,
    Shallow m ((multiTree Fs m (a - 1) ρ).eval (ρ.fill x)) (fun z => (Fs i).eval z)
  set L := a * (k - 1)
  have hSmax : a * m + L = a * (m + k - 1) := (mul_add ..).symm.trans (congrArg _ (by omega))
  set Piece : ℕ → Finset (PartialAssignment (Fin n)) := fun j =>
    (ρ₀.extensions (ℓ - (a * m + j)) ×ˢ (listPi univ a ×ˢ listPi (symbolSet k) (a * m + j))).image
      fun ⟨θ, idxs, code⟩ => multiDecodeAux Fs m idxs θ ∅ code
  have hBad_sub : Bad ⊆ (range (L + 1)).biUnion Piece := fun ρ hρ => by
    obtain ⟨hρext, x, hx⟩ := mem_filter.1 hρ
    obtain ⟨hext₀, hρfree⟩ := PartialAssignment.mem_extensions.1 hρext
    obtain ⟨θ, idxs, code, hextθ, hilen, hcge, hcle, hθfree, hpos, hdec⟩ :=
      exists_multiEncoding_of_not_forall_shallow Fs (Nat.pos_of_mul_pos_left ham) hlen hnd (a - 1)
        ρ x hx
    rw [ha1] at hilen hcge hcle
    exact mem_biUnion.2 ⟨code.length - a * m, mem_range.2 (by omega), mem_image.2 ⟨(θ, idxs, code),
      mem_product.2 ⟨PartialAssignment.mem_extensions.2
        ⟨hextθ.trans hext₀, show #θ.free = _ by omega⟩,
        mem_product.2 ⟨mem_listPi hilen fun _ _ => mem_univ _,
          mem_listPi (show code.length = _ by omega) fun e he => mem_symbolSet_of_lt (hpos e he)⟩⟩,
      by simpa only [PartialAssignment.unassign_empty] using hdec ∅⟩⟩
  have hPiece_bound (j : ℕ) (hj : j ∈ range (L + 1)) :
      2 ^ (a * m + j) * #(Piece j) ≤ M ^ a * #(ρ₀.extensions ℓ) := by
    set S := a * m + j
    have hcard_p : #(Piece j) ≤ #(ρ₀.extensions (ℓ - S)) * (M ^ a * (8 * k) ^ S) :=
      (card_image_le.trans_eq (by rw [card_product, card_product])).trans <|
        Nat.mul_le_mul_left _ (Nat.mul_le_mul
          ((card_listPi_le _ a).trans_eq (by rw [card_univ, Fintype.card_fin]))
          ((card_listPi_le _ S).trans (Nat.pow_le_pow_left (card_symbolSet_le k) S)))
    have h8 := PartialAssignment.two_pow_mul_le_card_extensions (ρ := ρ₀) (k := 2 * k) (s := S)
      (ℓ := ℓ) le_rfl (by have := mem_range.1 hj; omega)
      (by rwa [show 16 * (2 * k) + 1 = 32 * k + 1 by omega])
    rw [show 4 * (2 * k) = 8 * k by omega] at h8
    linarith [Nat.mul_le_mul_left (2 ^ S) hcard_p, Nat.mul_le_mul_left (M ^ a) h8]
  rw [show (2 ^ m) ^ a = 2 ^ (a * m) by rw [← pow_mul, mul_comm]]
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ L) ?_ (by positivity)
  calc 2 ^ L * (2 ^ (a * m) * #Bad)
      ≤ ∑ j ∈ range (L + 1), 2 ^ (L - j) * (2 ^ (a * m + j) * #(Piece j)) :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          ((card_le_card hBad_sub).trans card_biUnion_le))).trans_eq (by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun j hj => by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_left_comm,
                Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hj)), add_comm])
    _ ≤ ∑ j ∈ range (L + 1), 2 ^ (L - j) * (M ^ a * #(ρ₀.extensions ℓ)) :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hPiece_bound j hj)
    _ ≤ 2 ^ L * (2 * M ^ a * #(ρ₀.extensions ℓ)) :=
        (sum_mul (range (L + 1)) (fun j => 2 ^ (L - j)) _).symm ▸
          (Nat.mul_le_mul_right _ (sum_two_pow_sub_le L)).trans_eq (by ring)

end Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

end
