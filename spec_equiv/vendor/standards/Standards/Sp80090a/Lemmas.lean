import Standards.Basic.Lemmas
import Standards.Fips197.Lemmas
import Standards.Sp80038d.Lemmas
import Standards.Sp80090a

/-! What the text says of the functions of section 9, and the loops of section 10 in closed form. -/
namespace Standards.Sp80090a
open Flag

/-! ## 9 DRBG mechanism functions -/

section
variable {M : Mechanism} {k : Nat} {σ : Type} {Get : Source M.unit σ} {D D' : DRBG M k σ}

theorem obtain_eq_some {h : Nat} {i s} : D.obtain h = some (i, s) ↔ h = i.val ∧ D.internal_state[i] = some s := by
  unfold DRBG.obtain
  split
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨_, e, rfl, rfl⟩; exact ⟨rfl, e⟩, by rintro ⟨rfl, e⟩; exact ⟨_, e, rfl, rfl⟩⟩
  · simp; omega

theorem obtain_val (i : Fin k) : D.obtain i = D.internal_state[i].map (i, ·) := by simp [DRBG.obtain]

theorem getElem_set (i j : Fin k) (s) :
    (D.set i s).internal_state[j] = if i = j then s else D.internal_state[j] := by
  simp [DRBG.set, Vector.getElem_set, Fin.ext_iff]

theorem set_set (i : Fin k) (s t) : (D.set i s).set i t = D.set i t := by simp [DRBG.set]

/-- A success fills a state that was empty, at the lowest strength that meets the request. -/
theorem Instantiate_ok {n s p x h i} (e : Instantiate_function Get D n s p x h = (.ok i, D')) :
    ∃ t, ∃ hx : len(x) ≤ M.max_personalization_string_length, ∃ entropy source,
      (t ∈ strengths ∧ s ≤ t ∧ ∀ u ∈ strengths, s ≤ u → t ≤ u) ∧ t ≤ M.highest_supported_security_strength ∧
      (p → M.prediction_resistance_supported) ∧ D.internal_state[i] = none ∧
      Get t (M.min_length t) M.max_length p D.source = (.ok entropy, source) ∧
      D' = DRBG.set {D with source} i (some ⟨M.Instantiate_algorithm t entropy n ⟨x, h, by omega, hx⟩, t, p⟩) := by
  unfold Instantiate_function at e
  split at e; · simp at e
  split at e; · simp at e
  split at e; · simp at e
  rename_i h1 h2 h3
  have ⟨m1, m2⟩ := (List.min_eq_iff (lowest_exists M.toLimits h1)).1 rfl
  dsimp only at e
  simp only [List.mem_filter, ge_iff_le, decide_eq_true_eq, and_imp] at m1 m2
  split at e; · simp at e
  split at e <;> simp only [Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at e
  rename_i entropy he _ _ hi
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨_, by omega, entropy, _, ⟨m1.1, m1.2, m2⟩, m2 _ M.strength (by omega), by simpa using h2, ?_,
    Prod.ext he rfl, rfl⟩
  simpa using Vector.find?_some (Vector.find?_eq_map_findFinIdx?_getElem.trans (congrArg _ hi))

theorem lowest {s : Nat} (h) : (strengths.filter (· ≥ s)).min h =
    if s ≤ 112 then 112 else if s ≤ 128 then 128 else if s ≤ 192 then 192 else 256 := by
  rw [List.min_eq_iff]
  simp [strengths] at *
  grind

/-- Steps 6 to 12 of 9.1. -/
def seeded (Get : Source M.unit σ) (D : DRBG M k σ) (n : Input M.unit 0 M.max_nonce_length) (t : Nat) (p : Bool)
    (x : Input M.unit 0 M.max_personalization_string_length) : Except Flag (Fin k) × DRBG M k σ :=
  match Get t (M.min_length t) M.max_length p D.source with
  | (.error status, source) => (.error status, {D with source})
  | (.ok entropy, source) =>
    match D.internal_state.findFinIdx? (·.isNone) with
    | none => (.error ERROR_FLAG, {D with source})
    | some i => (.ok i, DRBG.set {D with source} i (some ⟨M.Instantiate_algorithm t entropy n x, t, p⟩))

theorem Instantiate_eq {n s p x h} : Instantiate_function Get D n s p x h =
    if s > M.highest_supported_security_strength then (.error ERROR_FLAG, D)
    else if p ∧ ¬M.prediction_resistance_supported then (.error ERROR_FLAG, D)
    else if h3 : len(x) > M.max_personalization_string_length then (.error ERROR_FLAG, D)
    else seeded Get D n (if s ≤ 112 then 112 else if s ≤ 128 then 128 else if s ≤ 192 then 192 else 256) p
      ⟨x, h, by omega, by omega⟩ := by
  unfold Instantiate_function
  split; · rfl
  refine ite_congr rfl (fun _ => rfl) fun _ => dite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [← lowest (lowest_exists M.toLimits ‹_›), seeded]
  dsimp only
  rcases Get _ _ _ p D.source with ⟨_ | _, _⟩ <;> rfl

/-- After an error, no instantiation has been created. -/
theorem Instantiate_error {n s p x h f} (e : Instantiate_function Get D n s p x h = (.error f, D')) :
    D'.internal_state = D.internal_state := by
  unfold Instantiate_function at e
  dsimp only at e
  repeat' split at e
  all_goals simp at e
  all_goals simp [← e.2]

theorem Reseed_ok {i : Nat} {p a h} : Reseed_function Get D i p a h = (.ok (), D') ↔
    ∃ j s, ∃ ha : len(a) ≤ M.max_additional_input_length, ∃ entropy source, D.obtain i = some (j, s) ∧
      (p → s.prediction_resistance_flag) ∧
      Get s.security_strength (M.min_length s.security_strength) M.max_length p D.source = (.ok entropy, source) ∧
      D' = DRBG.set {D with source} j
        (some {s with working_state := M.Reseed_algorithm s.working_state entropy ⟨a, h, by omega, ha⟩}) := by
  unfold Reseed_function
  constructor
  · intro e
    dsimp only at e
    repeat' split at e
    all_goals simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e
    rename_i j s hs h2 h3 _ entropy he
    exact ⟨j, s, by omega, entropy, _, hs, by simpa using h2, Prod.ext he rfl, e.symm⟩
  · rintro ⟨j, s, ha, entropy, source, hs, hp, he, rfl⟩
    simp only [hs, he]
    rw [if_no (by simpa using hp), dif_no (by omega)]

/-- After an error, the instantiation has not been reseeded. -/
theorem Reseed_error {i : Nat} {p a h f} (e : Reseed_function Get D i p a h = (.error f, D')) :
    D'.internal_state = D.internal_state := by
  unfold Reseed_function at e
  dsimp only at e
  repeat' split at e
  all_goals simp at e
  all_goals simp [← e.2]

/-- Steps 8, 10 and 11 of 9.3.1 on the state that the handle indicates, where no reseed is required. -/
def deliver (D : DRBG M k σ) (i : Fin k) (n : Nat) (a : Input M.unit 0 M.max_additional_input_length) :
    Option (Vector Bool n × DRBG M k σ) := do
  let s ← D.internal_state[i]
  let (bits, W) ← M.Generate_algorithm s.working_state n a
  some (bits, D.set i (some {s with working_state := W}))

/-- A reseed with the additional input, and then a request without it. -/
def reseedThenDeliver (Get : Source M.unit σ) (D : DRBG M k σ) (i : Fin k) (n : Nat) (p : Bool)
    (a : Input M.unit 0 M.max_additional_input_length) : Except Flag (Vector Bool n) × DRBG M k σ :=
  match h : Reseed_function Get D i p a a.2.1 with
  | (.error f, D) => (.error f, D)
  | (.ok (), D) =>
    let r := (deliver D i n ⟨[], by simp⟩).get (by
      obtain ⟨s, _, _, _, _, e, e'⟩ := reseeded _ _ h
      obtain ⟨_, e''⟩ := Option.ne_none_iff_exists'.1 (e' ▸ M.fresh _ _ _ _ n ⟨[], by simp⟩)
      simp [deliver, e, e''])
    (.ok r.1, r.2)

theorem deliver_others {i n a r} (e : deliver D i n a = some r) (l : Fin k) (hl : l ≠ i) :
    r.2.internal_state[l] = D.internal_state[l] := by
  simp only [deliver, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨_, _, _, _, rfl⟩ := e
  rw [getElem_set, if_no hl.symm]

theorem elim_get {α β : Type} {o : Option α} {b : β} {f : α → β} (h) : f (o.get h) = o.elim b f := by
  cases o
  · simp at h
  · rfl

theorem reseedThenDeliver_eq {i n p a} : reseedThenDeliver Get D i n p a =
    match Reseed_function Get D i p a a.2.1 with
    | (.error f, D) => (.error f, D)
    | (.ok (), D) => (deliver D i n ⟨[], by simp⟩).elim (.error ERROR_FLAG, D) fun r => (.ok r.1, r.2) := by
  unfold reseedThenDeliver
  split <;> rename_i e <;> simp only [e]
  exact elim_get (f := fun r : Vector Bool n × DRBG M k σ => (Except.ok r.1, r.2)) _

theorem from7_reseed {i s n a} {p flag : Bool} (h : flag ∨ p) :
    Generate_function.from7 Get D i s n p a flag = reseedThenDeliver Get D i n p a := by
  rw [Generate_function.from7, reseedThenDeliver]
  split
  · rename_i e
    simp only [Generate_function.reseed, h, ite_true] at e
    split at e <;> simp only [Prod.mk.injEq, Except.error.injEq, reduceCtorEq, false_and] at e
    split <;> simp_all
  · rename_i e
    simp only [Generate_function.reseed, h, ite_true] at e
    split at e <;> simp only [Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at e
    rename_i hr
    obtain ⟨s, _, _, _, _, e1, e2⟩ := reseeded _ _ hr
    simp only [e1, Option.get_some] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    split
    · rename_i e3; exact absurd (e2 ▸ e3) (M.fresh _ _ _ _ _ _)
    · rename_i e3
      split
      · simp_all
      · rename_i e4
        obtain rfl : _ = _ := (Prod.mk.inj (hr.symm.trans e4)).2
        simp [deliver, e1, e3]

/-- The generate function without the jump: at most one reseed, which asks for prediction resistance whenever
the instantiation has it. -/
theorem Generate_eq {i n t p a h} : Generate_function Get D i n t p a h =
    match Generate_function.check D i n t p a h with
    | none => (.error ERROR_FLAG, D)
    | some (i, s, a) =>
      if p then reseedThenDeliver Get D i n true a else
      match M.Generate_algorithm s.working_state n a with
      | none => reseedThenDeliver Get D i n s.prediction_resistance_flag a
      | some (bits, W) => (.ok bits, D.set i (some {s with working_state := W})) := by
  unfold Generate_function
  rcases Generate_function.check D i n t p a h with _ | ⟨i, s, a⟩; · rfl
  dsimp only
  cases p
  · rw [Generate_function.from7]
    split <;> rename_i e <;> simp [Generate_function.reseed] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    simp only [Bool.false_eq_true, ite_false]
    split <;> rename_i e <;> simp only [e]
    rw [from7_reseed (.inl rfl)]
    simp
  · exact from7_reseed (.inr rfl)

theorem check_eq_some {i n t p a h j s a'} : Generate_function.check D i n t p a h = some (j, s, a') ↔
    D.obtain i = some (j, s) ∧ n ≤ M.max_number_of_bits_per_request ∧ t ≤ s.security_strength ∧
      (p → s.prediction_resistance_flag) ∧ a'.val = a := by
  unfold Generate_function.check
  have := a'.2.2.2
  repeat' split
  all_goals simp_all [Subtype.ext_iff]
  all_goals grind

/-- 9.3.2. -/
theorem Generate_seedlife {i n t p a h j s a'} (ok : Generate_function.check D i n t p a h = some (j, s, a'))
    (due : M.Generate_algorithm s.working_state n a' = none) :
    Generate_function Get D i n t p a h = reseedThenDeliver Get D j n s.prediction_resistance_flag a' := by
  have := (check_eq_some.1 ok).2.2.2.1
  cases p <;> simp_all [Generate_eq]

/-- 9.3.3. -/
theorem Generate_prediction_resistance {i n t a h j s a'}
    (ok : Generate_function.check D i n t true a h = some (j, s, a')) :
    Generate_function Get D i n t true a h = reseedThenDeliver Get D j n true a' := by
  simp [Generate_eq, ok]

/-- The steps that may replace 7 and 8 if prediction resistance is always performed. -/
theorem Generate_always {i n t a h j s a'} (ok : Generate_function.check D i n t true a h = some (j, s, a')) :
    Generate_function Get D i n t true a h = match Reseed_function Get D i true a h with
      | (.error f, D) => (.error f, D)
      | (.ok (), D) => ((deliver D j n ⟨[], by simp⟩).elim (.error ERROR_FLAG, D) fun r => (.ok r.1, r.2)) := by
  obtain ⟨e, -, -, -, rfl⟩ := check_eq_some.1 ok
  obtain rfl := (obtain_eq_some.1 e).1
  rw [Generate_prediction_resistance ok, reseedThenDeliver_eq]

/-- Without reseeding, the function differs only at the end of the seedlife, where it erases the state. -/
theorem Generate_without_reseed {i n t a h j s a'} (ok : Generate_function.check D i n t false a h = some (j, s, a')) :
    Generate_function_without_reseed D i n t false a h =
      if M.Generate_algorithm s.working_state n a' = none then (.ok none, D.set j none) else
      ((Generate_function Get D i n t false a h).1.map some, (Generate_function Get D i n t false a h).2) := by
  simp only [Generate_function_without_reseed, Generate_eq, ok]
  split <;> simp [*, Uninstantiate_function, Except.map]

theorem reseedThenDeliver_cases {j n p a' r} (e : reseedThenDeliver Get D j n p a' = (r, D')) :
    (∃ f, r = .error f ∧ D'.internal_state = D.internal_state) ∨
    (∃ bits, r = .ok bits ∧ ∀ l, l ≠ j → D'.internal_state[l] = D.internal_state[l]) := by
  unfold reseedThenDeliver at e
  split at e <;> rename_i e' <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  · exact .inl ⟨_, rfl, Reseed_error e'⟩
  · refine .inr ⟨_, rfl, fun l hl => ?_⟩
    obtain ⟨_, _, _, _, _, e1, -, -, rfl⟩ := Reseed_ok.1 e'
    obtain rfl := Fin.ext (obtain_eq_some.1 e1).1
    rw [deliver_others (Option.some_get _).symm l hl, getElem_set, if_no hl.symm]

theorem Generate_cases {i n t p a h r} (e : Generate_function Get D i n t p a h = (r, D')) :
    (∃ f, r = .error f ∧ D'.internal_state = D.internal_state) ∨
    (∃ bits, r = .ok bits ∧ ∀ l : Fin k, l.val ≠ i → D'.internal_state[l] = D.internal_state[l]) := by
  rw [Generate_eq] at e
  split at e
  · exact .inl ⟨_, (Prod.mk.inj e).1.symm, by rw [← (Prod.mk.inj e).2]⟩
  obtain rfl := (obtain_eq_some.1 (check_eq_some.1 ‹_›).1).1
  simp only [ne_eq, Fin.val_inj]
  repeat' split at e
  · exact reseedThenDeliver_cases e
  · exact reseedThenDeliver_cases e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr ⟨_, rfl, fun l hl => by rw [getElem_set, if_no (Ne.symm hl)]⟩

/-- After an error, no internal state has changed. -/
theorem Generate_error {i n t p a h f} (e : Generate_function Get D i n t p a h = (.error f, D')) :
    D'.internal_state = D.internal_state := by simpa using Generate_cases e

theorem Generate_without_reseed_error {i n t p a h f}
    (e : Generate_function_without_reseed D i n t p a h = (.error f, D')) : D' = D := by
  unfold Generate_function_without_reseed at e
  repeat' split at e
  all_goals simp_all

/-- A handle without an instantiation is refused, so there is no output before a seed. -/
theorem unseeded {i} (e : D.obtain i = none) {n t p a h} :
    Reseed_function Get D i p a h = (.error ERROR_FLAG, D) ∧
    Generate_function Get D i n t p a h = (.error ERROR_FLAG, D) ∧
    Generate_function_without_reseed D i n t p a h = (.error ERROR_FLAG, D) := by
  simp [Reseed_function, Generate_function, Generate_function_without_reseed, Generate_function.check, e]

/-! Each function leaves the other instantiations as they are. -/

theorem Instantiate_others {n t p x h} (l : Fin k) (hl : D.internal_state[l] ≠ none) :
    (Instantiate_function Get D n t p x h).2.internal_state[l] = D.internal_state[l] := by
  rcases e : Instantiate_function Get D n t p x h with ⟨_ | i, D'⟩
  · simp [Instantiate_error e]
  · obtain ⟨_, _, _, _, -, -, -, hi, -, rfl⟩ := Instantiate_ok e
    rw [getElem_set, if_no (by rintro rfl; exact hl hi)]

theorem Reseed_others {i : Nat} {p a h} (l : Fin k) (hl : l.val ≠ i) :
    (Reseed_function Get D i p a h).2.internal_state[l] = D.internal_state[l] := by
  rcases e : Reseed_function Get D i p a h with ⟨_ | _, D'⟩
  · simp [Reseed_error e]
  · obtain ⟨_, _, _, _, _, e1, -, -, rfl⟩ := Reseed_ok.1 e
    rw [getElem_set, if_no (by rintro rfl; exact hl (obtain_eq_some.1 e1).1.symm)]

theorem Generate_others {i n t p a h} (l : Fin k) (hl : l.val ≠ i) :
    (Generate_function Get D i n t p a h).2.internal_state[l] = D.internal_state[l] := by
  rcases Generate_cases (Prod.eta (Generate_function Get D i n t p a h)).symm with ⟨_, -, e⟩ | ⟨_, -, e⟩
  · simp [e]
  · exact e l hl

theorem Generate_without_reseed_others {i n t p a h} (l : Fin k) (hl : l.val ≠ i) :
    (Generate_function_without_reseed D i n t p a h).2.internal_state[l] = D.internal_state[l] := by
  unfold Generate_function_without_reseed
  split; · rfl
  obtain rfl := (obtain_eq_some.1 (check_eq_some.1 ‹_›).1).1
  split <;> simp only [Uninstantiate_function, Fin.is_lt, not_true, dite_false, getElem_set] <;>
    rw [if_no (by rintro rfl; exact hl rfl)]

theorem Uninstantiate_others {i} (l : Fin k) : (Uninstantiate_function D i).2.internal_state[l] =
    if l.val = i then none else D.internal_state[l] := by
  unfold Uninstantiate_function
  split
  · rw [if_no (by omega)]
  · simp only [getElem_set, Fin.ext_iff, eq_comm]

/-! ## 11.4.2 The error state -/

variable {α : Type} {G : Guarded M k σ} {op : DRBG M k σ → Except Flag α × DRBG M k σ}

theorem perform_error_state (h : G.error_state) : G.perform op = (.error CATASTROPHIC_ERROR_FLAG, G) := by
  simp [Guarded.perform, h]

theorem perform_catastrophic (h : ¬G.error_state) : (G.perform op).1 = (op G.toDRBG).1 ∧
    (G.perform op).2.toDRBG = (op G.toDRBG).2 ∧
    ((G.perform op).2.error_state ↔ (op G.toDRBG).1 = .error CATASTROPHIC_ERROR_FLAG) := by
  simp only [Guarded.perform, h]
  rcases op G.toDRBG with ⟨(_ | _) | _, D⟩ <;> simp

theorem known_answer_test_eq [DecidableEq α] {x y : α} :
    ((G.known_answer_test x y).1 = .ok () ↔ x = y) ∧ (G.known_answer_test x y).2.toDRBG = G.toDRBG ∧
    ((G.known_answer_test x y).2.error_state ↔ G.error_state ∨ x ≠ y) := by
  unfold Guarded.known_answer_test
  split <;> simp_all

theorem intervene_empty {i} : ¬G.intervene.error_state ∧ G.intervene.obtain i = none := by
  simp [Guarded.intervene, DRBG.obtain]

end

/-! ## 8.6.8 The seedlife -/

/-- The working states after `j` requests since the last seeding. -/
inductive Requests (M : Mechanism) : M.WorkingState → Nat → Prop
  | instantiate s e n p : Requests M (M.Instantiate_algorithm s e n p) 0
  | reseed s W e a : Requests M (M.Reseed_algorithm (security_strength := s) W e a) 0
  | generate {W j n a x W'} : Requests M W j → M.Generate_algorithm W n a = some (x, W') → Requests M W' (j + 1)

/-- A seed serves `reseed_interval` requests and no more. -/
def Seedlife (M : Mechanism) : Prop := ∀ W j, Requests M W j →
  j ≤ M.reseed_interval ∧ ∀ n a, M.Generate_algorithm W n a = none ↔ j = M.reseed_interval

theorem Seedlife.of_counter {M : Mechanism} (c : M.WorkingState → Nat)
    (h1 : ∀ s e n p, c (M.Instantiate_algorithm s e n p) = 1)
    (h2 : ∀ s W e a, c (M.Reseed_algorithm (security_strength := s) W e a) = 1)
    (h3 : ∀ W n a, (M.Generate_algorithm W n a).map (c ·.2) =
      if c W > M.reseed_interval then none else some (c W + 1)) : Seedlife M := by
  have none_iff W n a : M.Generate_algorithm W n a = none ↔ c W > M.reseed_interval := by
    rw [← Option.map_eq_none_iff, h3]; simp
  have (W j) (h : Requests M W j) : c W = j + 1 ∧ j ≤ M.reseed_interval := by
    induction h with
    | instantiate => simp [h1]
    | reseed => simp [h2]
    | generate _ e ih => have := e ▸ h3 ..; grind
  intro W j h
  have := this W j h
  exact ⟨this.2, fun n a => by rw [none_iff]; omega⟩

theorem Hash_DRBG_seedlife (H P h) : Seedlife (Hash_DRBG H P h) :=
  .of_counter (·.reseed_counter) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun W n a => by
    simp only [Hash_DRBG, Hash_DRBG_Generate_algorithm]
    repeat' split
    all_goals rfl

theorem HMAC_DRBG_seedlife (H P h) : Seedlife (HMAC_DRBG H P h) :=
  .of_counter (·.reseed_counter) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun W n a => by
    simp only [HMAC_DRBG, HMAC_DRBG_Generate_algorithm]; split <;> rfl

theorem CTR_DRBG_seedlife (E c P h) : Seedlife (CTR_DRBG E c P h) :=
  .of_counter (·.reseed_counter) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun W n a => by
    simp only [CTR_DRBG, CTR_DRBG_Generate_algorithm]; split <;> rfl

theorem CTR_DRBG_df_seedlife (E c P h) : Seedlife (CTR_DRBG_df E c P h) :=
  .of_counter (·.reseed_counter) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun W n a => by
    simp only [CTR_DRBG_df, CTR_DRBG_Generate_algorithm_df]; split <;> rfl

/-! ## 10 The loops in closed form -/

/-- The first `n` bits of `f 0 || f 1 || …`, for blocks of `b` bits. -/
def stream {b : Nat} [NeZero b] (n : Nat) (f : Nat → Vector Bool b) : Bits :=
  ((List.range (ceilDiv n b)).flatMap fun j => f j).take n

theorem repeat_succ {τ : Type} (f : τ → τ) (j : Nat) (s : τ) : (j + 1).repeat f s = j.repeat f (f s) := by
  induction j <;> simp_all [Nat.repeat]

theorem ceilDiv_succ {n b : Nat} [NeZero b] (h : 0 < n) : ceilDiv n b = ceilDiv (n - b) b + 1 := by
  have := Nat.pos_of_neZero b
  unfold ceilDiv
  by_cases hb : b ≤ n
  · rw [← Nat.add_div_right _ this]; congr 1; omega
  · rw [Nat.div_eq_of_lt (show n - b + (b - 1) < b by omega)]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem whileShorter_eq {τ : Type} {b : Nat} [NeZero b] (n : Nat) (s : τ) (temp : Bits) (body : τ → τ × Vector Bool b) :
    let m := ceilDiv (n - len(temp)) b
    (whileShorter n s temp body).1 = m.repeat (body · |>.1) s ∧
    (whileShorter n s temp body).2.val = temp ++ (List.range m).flatMap fun j => (body (j.repeat (body · |>.1) s)).2 := by
  fun_induction whileShorter n s temp body with
  | case1 s temp h s' x e ih =>
    obtain ⟨rfl, rfl⟩ : s' = (body s).1 ∧ x = (body s).2 := by simp [e]
    simp only [List.length_append, Vector.length_toList, Nat.sub_add_eq] at ih
    simp [ih, ceilDiv_succ (show 0 < n - len(temp) by omega), List.range_succ_eq_map, List.flatMap_map, repeat_succ,
      Nat.repeat.eq_1]
  | case2 s temp h =>
    have := Nat.pos_of_neZero b
    simp [show n - len(temp) = 0 by omega, ceilDiv, Nat.div_eq_of_lt (show b - 1 < b by omega), Nat.repeat]

/-- The loops that encrypt or hash a value after each change to it. -/
theorem whileShorter_stream {τ : Type} {b : Nat} [NeZero b] (n : Nat) (s : τ) (f : τ → τ) (g : τ → Vector Bool b) :
    let r := whileShorter n s [] fun s => (f s, g (f s))
    r.1 = (ceilDiv n b).repeat f s ∧ (leftmost r.2 n r.2.2).toList = stream n fun j => g ((j + 1).repeat f s) := by
  have := whileShorter_eq n s [] fun s => (f s, g (f s))
  simp only [List.length_nil, Nat.sub_zero, List.nil_append] at this
  exact ⟨this.1, by simp [leftmost, MSB, this.2, stream, Nat.repeat]⟩

theorem int_bitsMod (x n : Nat) : int (bitsMod x n) = x % 2 ^ n := by
  rw [bitsMod, Integer_to_bitstring, int_binary, val_mod]; norm_cast

theorem bitsMod_int {n : Nat} (V : Vector Bool n) : bitsMod (int V) n = V := by
  have := int_lt V
  have e := binary_int V
  simp only [Vector.length_toList] at this e
  simp only [bitsMod, Integer_to_bitstring, val_mod]
  apply Vector.toList_inj.1 (Eq.trans _ e)
  obtain ⟨⟨V⟩, rfl⟩ := V
  congr 2; norm_cast; exact Nat.mod_eq_of_lt this

theorem bitsMod_mod (x y n : Nat) : bitsMod (x % 2 ^ n + y) n = bitsMod (x + y) n := by
  simp only [bitsMod, val_mod]; congr 2; norm_cast; simp

section
variable (H : ApprovedHash)

theorem Hash_df_eq (X : Bits) (n : Nat) (h : 40 + len(X) < 2 ^ H.B ∧ n ≤ 255 * H.outlen) :
    ceilDiv n H.outlen ≤ 255 ∧ (Hash_df H X n h).toList =
      stream n fun j => H.Hash (bitsMod (j + 1) 8 ++ bitsMod n 32 ++ X) := by
  have (N : Vector Bool 32) (i : Nat) : (Hash_df.for H X N h.1 i).1 = .ofNat 8 (i + 1) ∧
      (Hash_df.for H X N h.1 i).2.toList = (List.range i).flatMap fun j => H.Hash (bitsMod (j + 1) 8 ++ N ++ X) := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have : byte (.ofNat 8 (i + 1)) = bitsMod (i + 1) 8 := congrArg bitsMsb (BitVec.eq_of_toNat_eq (by simp; omega))
      simp [Hash_df.for, ih, List.range_succ, BitVec.ofNat_add (i + 1), this, Vector.toList_append]
  have hs := H.sizes
  have e : Integer_to_bitstring 32 n (by bound) = bitsMod n 32 := by
    simp only [bitsMod, val_mod]; congr; bound
  exact ⟨ceilDiv_le h.2, by simp [Hash_df, leftmost, MSB, this, stream, e]⟩

theorem Hashgen_eq (n : Nat) (V : Vector Bool H.seedlen) : (Hashgen H n V).toList =
    stream n fun j => H.Hash (bitsMod (int V + j) H.seedlen) (by have := H.sizes; bound) := by
  have (i : Nat) : (Hashgen.for H V i).1 = bitsMod (int V + i) H.seedlen ∧ (Hashgen.for H V i).2.toList =
      (List.range i).flatMap fun j => H.Hash (bitsMod (int V + j) H.seedlen) (by have := H.sizes; bound) := by
    induction i with
    | zero => exact ⟨(bitsMod_int V).symm, rfl⟩
    | succ i ih => simp [Hashgen.for, ih, List.range_succ, int_bitsMod, bitsMod_mod, Vector.toList_append, Nat.add_assoc]
  simp [Hashgen, leftmost, MSB, this, stream]

/-- The algorithms take all inputs for which the strings to be hashed are within the limit of the hash function. -/
theorem Hash_DRBG_domain (W : Hash_DRBG.State H) (e n p : Bits) (r k : Nat) :
    (∀ h : 40 + len(e) + len(n) + len(p) < 2 ^ H.B, (Hash_DRBG_Instantiate_algorithm H e n p h).reseed_counter = 1) ∧
    (∀ h : 40 + (8 + H.seedlen + len(e) + len(p)) < 2 ^ H.B,
      (Hash_DRBG_Reseed_algorithm H W e p (by omega)).reseed_counter = 1) ∧
    (∀ h : 8 + H.seedlen + len(p) < 2 ^ H.B,
      Hash_DRBG_Generate_algorithm H r W k p h = none ↔ W.reseed_counter > r) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
  simp only [Hash_DRBG_Generate_algorithm]
  repeat' split
  all_goals simp [*]

theorem HMAC_DRBG_domain (W : HMAC_DRBG.State H) (e n p : Bits) (r k : Nat) :
    let fits (l : Nat) := 8 * H.B + (H.outlen + 8 + l) < 2 ^ H.B
    (∀ h : 8 * H.B + len(p) < 2 ^ H.B, have := H.sizes; HMAC H W.Key p h = Fips198.HMAC bitsMsb (@H.Hash) W.Key p) ∧
    (∀ h : fits len(p), p = [] → (HMAC_DRBG_Update H p W.Key W.V).1 = HMAC H W.Key (W.V ++ byte 0x00 ++ p)) ∧
    (∀ h : fits (len(e) + len(n) + len(p)), (HMAC_DRBG_Instantiate_algorithm H e n p).reseed_counter = 1) ∧
    (∀ h : fits (len(e) + len(p)), (HMAC_DRBG_Reseed_algorithm H W e p).reseed_counter = 1) ∧
    (∀ h : fits len(p), HMAC_DRBG_Generate_algorithm H r W k p = none ↔ W.reseed_counter > r) := by
  refine ⟨fun _ => rfl, fun _ e => by simp only [HMAC_DRBG_Update, if_yes e], fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
  simp only [HMAC_DRBG_Generate_algorithm]
  split <;> simp [*]

/-- A request returns the iterates of `HMAC(Key, ·)` on `V`, with the values after step 2. -/
theorem HMAC_DRBG_Generate_eq (r : Nat) (W : HMAC_DRBG.State H) (n : Nat) (a : Bits)
    (h : 8 * H.B + H.outlen + 8 + len(a) < 2 ^ H.B) (hr : W.reseed_counter ≤ r) :
    let start := if a ≠ [] then HMAC_DRBG_Update H a W.Key W.V else (W.Key, W.V)
    let f (V : Vector Bool H.outlen) := HMAC H start.1 V
    let next := HMAC_DRBG_Update H a start.1 ((ceilDiv n H.outlen).repeat f start.2)
    (HMAC_DRBG_Generate_algorithm H r W n a).map (fun x => (x.1.toList, x.2)) =
      some (stream n fun j => (j + 1).repeat f start.2, ⟨next.2, next.1, W.reseed_counter + 1⟩) := by
  intro start f next
  have := whileShorter_stream n start.2 f id
  simp only [HMAC_DRBG_Generate_algorithm, if_no (Nat.not_lt.2 hr), Option.map]
  exact congrArg some (Prod.ext this.2 (by simp only [next, ← this.1]; rfl))

end

section
variable (E : BlockCipher) (c : CounterLength E)

/-- Both branches of step 2.1 are the incrementing function of SP 800-38D. -/
theorem increment_eq_inc (V : Vector Bool E.blocklen) : increment E c V = Sp80038d.inc c V c.2.2 := by
  unfold increment
  split; · rfl
  obtain ⟨c, _, hc⟩ := c
  obtain rfl : c = E.blocklen := by dsimp only at *; omega
  simp [← Vector.toList_inj, Sp80038d.inc, bitsMod, Integer_to_bitstring, MSB, LSB, Vector.toList_cast,
    Vector.toList_append, List.take_of_length_le]

theorem int_repeat_increment (V : Vector Bool E.blocklen) (j : Nat) :
    int (LSB c (j.repeat (increment E c) V).toList (by simpa using c.2.2)) =
      (int (LSB c V (by simpa using c.2.2)) + j) % 2 ^ c.val := by
  induction j with
  | zero => exact (Nat.mod_eq_of_lt (by simpa [Nat.repeat] using int_lt (LSB c V _))).symm
  | succ j ih => rw [Nat.repeat, increment_eq_inc, Sp80038d.int_LSB_inc, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Within the limit of Table 3, the blocks that a request encrypts under one key are distinct, those of the
update in step 6 included. -/
theorem counters_distinct {d P n} (h : Table3 E c d P) (hn : n ≤ P.max_number_of_bits_per_request)
    (V : Vector Bool E.blocklen) {i j : Nat} (hi : 1 ≤ i ∧ i < j)
    (hj : j ≤ ceilDiv n E.blocklen + ceilDiv E.seedlen E.blocklen) :
    i.repeat (increment E c) V ≠ j.repeat (increment E c) V := fun e => by
  have h1 : ceilDiv n E.blocklen ≤ 2 ^ c.val - 4 := ceilDiv_le (Nat.le_trans hn (Nat.le_min.1 h.2.1).1)
  have h2 : ceilDiv E.seedlen E.blocklen ≤ 4 := ceilDiv_le (by have := E.column; bound)
  have h3 : 2 ^ 4 ≤ 2 ^ c.val := Nat.pow_le_pow_right (by decide) c.2.1
  have := (int_repeat_increment E c V j).symm.trans (e ▸ int_repeat_increment E c V i)
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq this))
  omega

theorem padded_eq (X : Bits) (h : len(X) ≤ E.seedlen) :
    (padded E X h).toList = X ++ zeros (E.seedlen - len(X)) := by
  unfold padded
  dsimp only
  split
  · simp [Vector.toList_cast, Vector.toList_append]
  · simp [List.take_of_length_le h, show E.seedlen - len(X) = 0 by omega]

/-- `Key || V` becomes the provided data, encrypted in the counter mode that starts after `V`. -/
theorem CTR_DRBG_Update_eq (X : Vector Bool E.seedlen) (K : Vector Bool E.keylen) (V : Vector Bool E.blocklen) :
    (CTR_DRBG_Update E c X K V).1.toList ++ (CTR_DRBG_Update E c X K V).2.toList =
      List.zipWith (· ^^ ·) (stream E.seedlen fun j => E.Block_Encrypt K ((j + 1).repeat (increment E c) V)) X := by
  rw [← (whileShorter_stream E.seedlen V (increment E c) (E.Block_Encrypt K)).2]
  simp only [CTR_DRBG_Update, leftmost, rightmost, MSB, LSB, toList_first, Vector.length_toList]
  rw [Nat.add_sub_cancel_left, List.take_of_length_le (l := List.drop ..) (by simp), List.take_append_drop]
  exact Vector.toList_zipWith

/-- A request returns the key stream of the counter mode that starts after `V`, with the values after step 2. -/
theorem CTR_DRBG_Generate_eq (r : Nat) (W : CTR_DRBG.State E) (n : Nat) (a : Bits) (h : len(a) ≤ E.seedlen)
    (hr : W.reseed_counter ≤ r) :
    let start := if a ≠ [] then CTR_DRBG_Update E c (padded E a) W.Key W.V else (W.Key, W.V)
    let next := CTR_DRBG_Update E c (padded E a) start.1 ((ceilDiv n E.blocklen).repeat (increment E c) start.2)
    (CTR_DRBG_Generate_algorithm E c r W n a).map (fun x => (x.1.toList, x.2)) =
      some (stream n fun j => E.Block_Encrypt start.1 ((j + 1).repeat (increment E c) start.2),
        ⟨next.2, next.1, W.reseed_counter + 1⟩) := by
  intro start next
  have := whileShorter_stream n start.2 (increment E c) (E.Block_Encrypt start.1)
  have e : (if a ≠ [] then (padded E a, CTR_DRBG_Update E c (padded E a) W.Key W.V) else (zeros _, W.Key, W.V)) =
      (padded E a, start) := by
    unfold start
    split; · rfl
    obtain rfl : a = [] := by simp_all
    rw [show padded E [] = zeros _ from Vector.toList_inj.1 (padded_eq ..)]
  simp only [CTR_DRBG_Generate_algorithm, if_no (Nat.not_lt.2 hr), Option.map, e]
  exact congrArg some (Prod.ext this.2 (by simp only [next, ← this.1]))

/-- The algorithms with a derivation function are those without, on the derived strings. -/
theorem df_variants (W : CTR_DRBG.State E) (e n p : Bits) (r k : Nat) :
    (∀ h : 8 ∣ len(e) + len(n) + len(p) ∧ len(e) + len(n) + len(p) < 2 ^ 35,
      CTR_DRBG_Instantiate_algorithm_df E c e n p h = CTR_DRBG_Instantiate_algorithm E c (df E (e ++ n ++ p)) []) ∧
    (∀ h : 8 ∣ len(e) + len(p) ∧ len(e) + len(p) < 2 ^ 35,
      CTR_DRBG_Reseed_algorithm_df E c W e p h = CTR_DRBG_Reseed_algorithm E c W (df E (e ++ p)) []) ∧
    (∀ h : 8 ∣ len(p) ∧ len(p) < 2 ^ 35, CTR_DRBG_Generate_algorithm_df E c r W k p h =
      if p = [] then CTR_DRBG_Generate_algorithm E c r W k [] else CTR_DRBG_Generate_algorithm E c r W k (df E p)) := by
  have zero (X : Vector Bool E.seedlen) : X ^^^ padded E [] = X := by
    have : padded E [] = zeros _ := Vector.toList_inj.1 (padded_eq ..)
    ext; simp [this]
  have whole (X : Vector Bool E.seedlen) : padded E X = X ∧ X.toList ≠ [] := by
    have := E.sizes
    exact ⟨Vector.toList_inj.1 (by simp [padded_eq]), List.ne_nil_of_length_pos (by bound)⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [CTR_DRBG_Instantiate_algorithm_df, CTR_DRBG_Instantiate_algorithm, zero]
  · simp only [CTR_DRBG_Reseed_algorithm_df, CTR_DRBG_Reseed_algorithm, zero]
  · split <;> simp only [CTR_DRBG_Generate_algorithm_df, CTR_DRBG_Generate_algorithm, *, ne_eq, not_true, not_false_iff,
      ite_true, ite_false]

theorem pad_eq (S : Bits) (h : 8 ∣ len(S)) : (Block_Cipher_df.pad E S h).val =
    S ++ zeros ((E.blocklen - len(S) % E.blocklen) % E.blocklen) := by
  fun_induction Block_Cipher_df.pad E S h with
  | case1 S h h5 ih =>
    rw [ih, List.append_assoc, show (byte 0x00).toList = .replicate 8 0 by decide +kernel]
    simp only [Vector.toList_replicate, List.replicate_append_replicate]
    congr 2
    rcases E.sizes.1 with e | e <;> simp [e] at h5 ⊢ <;> omega
  | case2 S h h5 =>
    rw [show (E.blocklen - len(S) % E.blocklen) % E.blocklen = 0 by
      rcases E.sizes.1 with e | e <;> simp [e] at h5 ⊢ <;> omega]
    simp

theorem Block_Cipher_df_eq_none (X : Bits) (n : Nat) (h : 8 ∣ len(X) ∧ len(X) / 8 < 2 ^ 32 ∧ 8 ∣ n) :
    Block_Cipher_df E X n h = none ↔ n > 512 := by
  unfold Block_Cipher_df; dsimp only; split <;> simp [*]

private theorem key : (Integer_to_bitstring 256 0x000102030405060708090A0B0C0D0E0F101112131415161718191A1B1C1D1E1F
    (by decide)).toList = (List.range 32).flatMap fun j => bitsMod j 8 := by decide +kernel

/-- The key of step 8 counts bytes, `i` stays below 4, and `K || X` is the first `seedlen` bits of `temp`. -/
theorem Block_Cipher_df_eq (I : Bits) (n : Nat) (h : 8 ∣ len(I) ∧ len(I) / 8 < 2 ^ 32 ∧ 8 ∣ n) (hn : n ≤ 512) :
    let S : Bits := bitsMod (len(I) / 8) 32 ++ bitsMod (n / 8) 32 ++ I ++ byte 0x80 ++
      zeros ((E.blocklen - (72 + len(I)) % E.blocklen) % E.blocklen)
    let IV (i : Nat) : Bits := bitsMod i 32 ++ zeros (E.blocklen - 32)
    ceilDiv E.seedlen E.blocklen ≤ 4 ∧
    ∃ (K₀ K : Vector Bool E.keylen) (X : Vector Bool E.blocklen) (whole : ∀ i, E.blocklen ∣ len(IV i ++ S)),
      K₀.toList = ((List.range 32).flatMap fun j => bitsMod j 8).take E.keylen ∧
      K.toList ++ X.toList = stream E.seedlen (fun i => BCC E K₀ (IV i ++ S) (whole i)) ∧
      (Block_Cipher_df E I n h).map (·.toList) = some (stream n fun j => (j + 1).repeat (E.Block_Encrypt K) X) := by
  intro S IV
  have hs := E.sizes
  have count (j : Nat) : j.repeat (· + 1) 0 = j := by induction j <;> simp_all [Nat.repeat]
  have word (x) (hx : x < 2 ^ 32) : Integer_to_bitstring 32 x hx = bitsMod x 32 := by
    simp only [bitsMod, val_mod]; congr; omega
  refine ⟨ceilDiv_le (by have := E.column; bound), ?_⟩
  have pad (h) :
      (Block_Cipher_df.pad E (bitsMod (len(I) / 8) 32 ++ bitsMod (n / 8) 32 ++ I ++ byte 0x80) h).val = S := by
    rw [pad_eq, show len(bitsMod (len(I) / 8) 32 ++ bitsMod (n / 8) 32 ++ I ++ byte 0x80) = 72 + len(I) by bound]
  have whole (i) : E.blocklen ∣ len(IV i ++ S) := by
    rw [List.length_append, show len(IV i) = E.blocklen by bound, ← pad (by bound)]
    exact Nat.dvd_add (Nat.dvd_refl _) (Block_Cipher_df.pad ..).2
  let K₀ := leftmost (Integer_to_bitstring 256 0x000102030405060708090A0B0C0D0E0F101112131415161718191A1B1C1D1E1F)
    E.keylen
  let T := whileShorter (E.keylen + E.blocklen) 0 [] fun i => (i + 1, BCC E K₀ (IV i ++ S) (whole i))
  have hT := T.2.2
  refine ⟨K₀, leftmost T.2 E.keylen, (select T.2 (E.keylen + 1) (E.keylen + E.blocklen)).cast (by omega), whole,
    congrArg (List.take _) key, ?_, ?_⟩
  · have := (whileShorter_eq (E.keylen + E.blocklen) 0 [] fun i => (i + 1, BCC E K₀ (IV i ++ S) (whole i))).2
    simp only [count, List.length_nil, Nat.sub_zero, List.nil_append] at this
    rw [stream, BlockCipher.seedlen, Nat.add_comm E.blocklen, ← this, List.take_add]
    simp [leftmost, MSB, select, Vector.toList_cast, T]
  · unfold Block_Cipher_df
    simp only [dif_no (Nat.not_lt.2 hn), word, Option.map, pad]
    exact congrArg some (whileShorter_stream n _ (E.Block_Encrypt _) id).2

theorem BCC_eq (K : Vector Bool E.keylen) (X : Bits) (h : E.blocklen ∣ len(X)) : BCC E K X h =
    (List.finRange _).foldl (fun Y i => E.Block_Encrypt K (Y ^^^ block E.blocklen X i)) (zeros _) := by
  simp [BCC]

end

/-- The seed is at least as long as the entropy that is required, except for the highest strength in the first column
of Table 3. -/
theorem seedlen_ge {s : Nat} (hs : s ∈ strengths) (H : ApprovedHash) (E : BlockCipher) :
    s ≤ H.seedlen ∧ (s ≤ E.seedlen ↔ ¬(s = 256 ∧ E.blocklen = 64)) := by
  have := H.column.1; have := E.column
  simp [strengths, BlockCipher.seedlen] at *; omega

theorem AES_injective : (∀ K X Y, AES_128.Block_Encrypt K X = AES_128.Block_Encrypt K Y → X = Y) ∧
    (∀ K X Y, AES_192.Block_Encrypt K X = AES_192.Block_Encrypt K Y → X = Y) ∧
    (∀ K X Y, AES_256.Block_Encrypt K X = AES_256.Block_Encrypt K Y → X = Y) := by
  have {n} (f g : Fips197.Block → Vector Byte n → Fips197.Block) (h : ∀ x k, g (f x k) k = x) (K X Y)
      (e : AES f K X = AES f K Y) : X = Y := by
    have := congrArg Vector.toList e
    simp only [AES, onBits, toList_first, List.take_of_length_le, length_bitsOfBytesMsb, Vector.length_toList,
      Nat.le_refl] at this
    have := congrArg (g · (bytesOfBitsMsb K)) (Vector.toList_inj.1 (bitsOfBytesMsb_inj this))
    simp only [h] at this
    rw [← Vector.toList_inj, ← bitsOfBytesMsb_bytesOfBitsMsb (n := 16), this, bitsOfBytesMsb_bytesOfBitsMsb]
  exact ⟨this _ _ fun x => (Fips197.INVAES_AES x).1, this _ _ fun x => (Fips197.INVAES_AES x).2.1,
    this _ _ fun x => (Fips197.INVAES_AES x).2.2⟩

end Standards.Sp80090a
