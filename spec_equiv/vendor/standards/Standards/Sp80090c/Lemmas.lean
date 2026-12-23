import Standards.Sp80090a.Lemmas
import Standards.Sp80090c

/-! What the text says of the constructions, and the loops in closed form. -/
namespace Standards.Sp80090c
open Sp80090a Sp80090b Flag Method
variable {σ α β : Type} {k : Nat}

/-! ## 2.8 Calls -/

/-- The arrow checks the status. -/
theorem bind_apply (x : Call σ α) (f : α → Call σ β) (s : σ) : (x >>= f) s =
    match x s with
    | (.ok a, s) => f a s
    | (.error status, s) => (.error status, s) := by
  change (match x s with | (r, s) => ExceptT.bindCont f r s) = _
  rcases x s with ⟨_ | _, _⟩ <;> rfl

theorem bind_ok {x : Call σ α} {f : α → Call σ β} {s s' b} :
    (x >>= f) s = (.ok b, s') ↔ ∃ a t, x s = (.ok a, t) ∧ f a t = (.ok b, s') := by
  rw [bind_apply]
  rcases x s with ⟨_ | _, _⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun e => ⟨_, _, rfl, e⟩, fun ⟨_, _, e, e'⟩ => by cases e; exact e'⟩

/-- The strength is 128, 192 or 256, chosen as in step 4 of 4.2.1. -/
theorem Instantiate_strength {M : Mechanism} {Get : Source M.unit σ} {D D' : DRBG M k σ} {s x h i}
    (e : DRBG_Instantiate Get s x h D = (.ok i, D')) : ∃ state, D'.internal_state[i] = some state ∧
      state.security_strength = if s > 192 then 256 else if s ≤ 128 then 128 else 192 := by
  obtain ⟨t, _, _, _, ⟨ht, hle, least⟩, -, -, -, -, rfl⟩ := Instantiate_ok e
  exact ⟨_, by rw [getElem_set, if_yes rfl], by simp [strengths] at ht least ⊢; grind⟩

theorem accept_state (u lo hi X) (s : σ) : (accept u lo hi X s).2 = s := by
  unfold accept; split <;> rfl

theorem seed_bits_exact (M : Design) (h : M.seedlen = none) : ∀ s ∈ strengths, 2 * M.seed_bits s = 3 * s := by
  simp [Design.seed_bits, h, strengths]

/-! ## 3.2 External conditioning -/

/-- The two documents agree on `Block_Cipher_df` for AES-128 only. -/
theorem Block_cipher_df_eq (E : BlockCipher) (h) :
    Block_cipher_df E h = Vetted.Block_Cipher_df E h ↔ E.keylen = 128 := by
  refine ⟨fun e => (congrArg (·.n_out) e).symm.trans h.blocklen, fun e => ?_⟩
  obtain ⟨b, l, _, _⟩ := E
  obtain rfl : b = 128 := h.blocklen
  obtain rfl : l = 128 := e
  rfl

/-- The `v` requests of `w` bits cover the `n` bits, and each fits an output block. -/
theorem conditioned_amounts (n output_len : Nat) [NeZero output_len] [NeZero (ceilDiv n output_len)] :
    let v := ceilDiv n output_len
    n ≤ ceilDiv n v * v ∧ ceilDiv n v ≤ output_len :=
  ⟨le_ceilDiv_mul .., ceilDiv_le (Nat.mul_comm .. ▸ le_ceilDiv_mul ..)⟩

section
variable (C : Conditioning) [NeZero C.n_out] (Get : EntropySources C.takes σ) (m : Method) (id : Option Nat)

omit [NeZero C.n_out] in
theorem for_succ (w i : Nat) : (·.toList) <$> Get_conditioned_input.for C Get w m id (i + 1) = (do
    let e ← Get w m id
    let rest ← Get_conditioned_input.for C Get w m id i
    return (C.function e e.2.2).toList ++ rest.toList) := by
  induction i with
  | zero => simp [Get_conditioned_input.for, Vector.toList_cast]
  | succ i ih =>
    have (g : Bits → Call σ Bits) := congrArg (· >>= g) ih
    rw [Get_conditioned_input.for]
    simp only [bind_map_left, bind_assoc, pure_bind, map_bind, map_pure, Vector.toList_append] at this ⊢
    rw [this fun t => Get w m id >>= fun e => pure (t ++ (C.function e e.2.2).toList)]
    simp [Get_conditioned_input.for]

/-- The procedure makes the `v` requests of `w` bits. -/
theorem conditioned_input_eq (n h) [NeZero (ceilDiv n C.n_out)] :
    let v := ceilDiv n C.n_out
    Get_conditioned_input C Get n m id h = Get_conditioned_input.for C Get (ceilDiv n v) m id v := rfl

theorem while_eq (n : Nat) (temp : Bits) (ctr h) :
    (·.val) <$> Get_conditioned_full_entropy_input.while C Get n m id temp ctr h =
    (temp ++ ·.toList) <$> Get_conditioned_input.for C Get (C.n_out + 64) m id (ceilDiv (n - ctr) C.n_out) := by
  fun_induction Get_conditioned_full_entropy_input.while C Get n m id temp ctr h with
  | case1 temp _ h3 ih =>
    have := congrArg ((temp ++ ·) <$> ·) (for_succ C Get m id (C.n_out + 64) (ceilDiv (n - (len(temp) + C.n_out)) C.n_out))
    simp only [Functor.map_map] at this
    rw [ceilDiv_succ (by omega), Nat.sub_sub, this]
    simp [ih]
  | case2 temp _ h3 =>
    rw [show ceilDiv (n - len(temp)) C.n_out = 0 from Nat.div_eq_of_lt (by omega)]
    simp [Get_conditioned_input.for]

/-- The procedure conditions `⌈n / output_len⌉` strings with `output_len + 64` bits of entropy each. -/
theorem full_entropy_input_eq (n : Nat) : (·.toList) <$> Get_conditioned_full_entropy_input C Get n m id =
    (·.toList.take n) <$> Get_conditioned_input.for C Get (C.n_out + 64) m id (ceilDiv n C.n_out) := by
  simpa [Get_conditioned_full_entropy_input, leftmost, MSB, first] using
    congrArg ((·.take n) <$> ·) (while_eq C Get m id n [] 0 rfl)

end

/-! ## 4 RBG1 -/

/-- A DRBG provides seed material only for strengths that it supports. -/
theorem fromDRBG_strength {M : Mechanism} {Get : Source M.unit σ} {D D' : DRBG M k σ} {reseed i a h n s X}
    (e : fromDRBG Get reseed i a h n s D = (.ok X, D')) :
    ∃ j state, D.obtain i = some (j, state) ∧ s ≤ state.security_strength := by
  have generate {D D' : DRBG M k σ} {X} (e : DRBG_Generate Get i n s a h D = (.ok X, D')) :
      ∃ j state, D.obtain i = some (j, state) ∧ s ≤ state.security_strength := by
    simp only [DRBG_Generate, Generate_eq] at e
    split at e; · cases e
    exact ⟨_, _, (check_eq_some.1 ‹_›).1, (check_eq_some.1 ‹_›).2.2.1⟩
  cases reseed
  · obtain ⟨_, _, e, -⟩ := bind_ok.1 e
    exact generate e
  · obtain ⟨_, _, e1, e⟩ := bind_ok.1 e
    obtain ⟨_, _, e2, -⟩ := bind_ok.1 e
    obtain ⟨j, t, _, _, _, e0, -, -, rfl⟩ := Reseed_ok.1 e1
    obtain ⟨_, _, e3, le⟩ := generate e2
    obtain ⟨e4, e5⟩ := obtain_eq_some.1 e3
    obtain rfl := Fin.ext ((obtain_eq_some.1 e0).1.symm.trans e4)
    rw [getElem_set, if_yes rfl] at e5
    cases e5
    exact ⟨_, _, e0, le⟩

section
variable {M : Design} {G G' : RBG1 M k}

theorem RBG1.Generate_handle {i n s a h} : (RBG1.Generate i n s a h G).2.RBG1_DRBG1_state_handle =
    G.RBG1_DRBG1_state_handle := by
  unfold RBG1.Generate
  split <;> rfl

theorem RBG1.Generate_ok {i n s a h bits} (e : RBG1.Generate i n s a h G = (.ok bits, G')) :
    ∃ j state, G.obtain i = some (j, state) ∧ s ≤ state.security_strength ∧ G'.internal_state[j] ≠ none := by
  unfold RBG1.Generate Generate_function_without_reseed at e
  split at e <;> cases e
  rename_i e
  repeat' split at e
  all_goals cases e
  have := check_eq_some.1 ‹_›
  exact ⟨_, _, this.1, this.2.2.1, by rw [getElem_set]; simp⟩

/-- A sub-DRBG has a state of its own, and a strength that meets the request and does not exceed that of DRBG₁. -/
theorem Instantiate_sub_DRBG_ok {s x h i} (hs : s ≤ 256) (e : Instantiate_sub_DRBG s x h G = (.ok i, G')) :
    i ≠ G.RBG1_DRBG1_state_handle ∧ ∃ sub state, G'.internal_state[i] = some sub ∧
      G.internal_state[G.RBG1_DRBG1_state_handle] = some state ∧ sub.security_strength ∈ [128, 192, 256] ∧
      s ≤ sub.security_strength ∧ sub.security_strength ≤ state.security_strength := by
  obtain ⟨_, _, ⟨⟩, e⟩ := bind_ok.1 e
  rcases e0 : G.internal_state[G.RBG1_DRBG1_state_handle] with _ | state <;> simp only [e0] at e
  · cases e
  split at e; · cases e
  split at e; · cases e
  obtain ⟨_, G₁, e1, e⟩ := bind_ok.1 e
  obtain ⟨_, G₂, e2, e⟩ := bind_ok.1 e
  obtain rfl : G₁ = G₂ := (accept_state ..).symm.trans (congrArg (·.2) e2)
  obtain ⟨_, _, ⟨⟩, e⟩ := bind_ok.1 e
  rcases hi : G₁.internal_state.findFinIdx? (·.isNone) with _ | _ <;> simp only [hi] at e <;> cases e
  obtain ⟨j, _, e3, le, used⟩ := RBG1.Generate_ok e1
  obtain ⟨e4, e5⟩ := obtain_eq_some.1 e3
  obtain rfl := Fin.ext e4
  cases e0.symm.trans e5
  refine ⟨fun e => used (e ▸ ?_), _, _, by rw [getElem_set, if_yes rfl], rfl, by grind, by grind, le⟩
  simpa using Vector.find?_some (Vector.find?_eq_map_findFinIdx?_getElem.trans (congrArg _ hi))

/-- At the end of the seedlife of DRBG₁, all states are erased. -/
theorem RBG1.Generate_seedlife {n s a h j state a'}
    (ok : Generate_function.check G.toDRBG G.RBG1_DRBG1_state_handle n s false a h = some (j, state, a'))
    (due : M.Generate_algorithm state.working_state n a' = none) :
    RBG1.Generate G.RBG1_DRBG1_state_handle n s a h G = (.error ERROR_FLAG, {G with internal_state := .replicate k none}) := by
  simp only [RBG1.Generate, Generate_function_without_reseed, ok, due, ite_true]

/-- From then on, every request fails. -/
theorem RBG1.terminated (h0 : G.internal_state = .replicate k none) (i n s a h x hx) :
    RBG1.Generate i n s a h G = (.error ERROR_FLAG, G) ∧ Instantiate_sub_DRBG s x hx G = (.error ERROR_FLAG, G) := by
  have : G.obtain i = none := by simp [DRBG.obtain, h0]
  refine ⟨by simp only [RBG1.Generate, Generate_function_without_reseed, Generate_function.check, this], ?_⟩
  unfold Instantiate_sub_DRBG
  rw [bind_apply]
  change (_ : Call _ _) G = _
  simp only [h0, Fin.getElem_fin, Vector.getElem_replicate]
  rfl

end

/-! ## 5 RBG2 -/

/-- The limited mechanism gives the output of the mechanism, counts it, and refuses a request once the
count has reached `2^17` bits. -/
theorem limited_Generate (M : Design) (W c n a bits W' c') :
    M.limited.Generate_algorithm (W, c) n a = some (bits, W', c') ↔
      c < 2 ^ 17 ∧ M.Generate_algorithm W n a = some (bits, W') ∧ c' = c + n := by
  change (if c ≥ 2 ^ 17 then none else (M.Generate_algorithm W n a).map fun r => (r.1, r.2, c + n)) = _ ↔ _
  rcases M.Generate_algorithm W n a with _ | _ <;> grind

/-- Once `2^17` bits have been output, a request is served after a reseed. -/
theorem RBG2.Generate_due {S : Sources σ} {M : Design} {m} {D : RBG2 M k σ} {i n s a h j state a'}
    (ok : Generate_function.check D i n s false a h = some (j, state, a')) (due : state.working_state.2 ≥ 2 ^ 17) :
    RBG2.Generate_request S M m i n s a h D =
      reseedThenDeliver (M.limited.reseeding (S.request M m)) D j n state.prediction_resistance_flag a' :=
  Generate_seedlife ok (if_yes due ..)

/-! ## 6 RBG3 -/

theorem RBG3_Instantiate_eq {M : Mechanism} (Get : Source M.unit σ) (x h) :
    RBG3_RS_Instantiate (k := k) Get x h = RBG3_XOR_Instantiate Get x h := rfl

/-- Step 3.1 asks for `s + 64` bits or more, if `s` is at most the strength in Table 3. -/
theorem fresh_entropy (how : Reseeding σ) (s : Nat) :
    (∀ M : Design, M.seedlen = none → how.bits M s + (if how.Method_B.isSome then 64 else 0) = s + 64) ∧
    ∀ E c P h aes, s ≤ Table3.cipher E aes → s + 64 ≤ how.bits (.CTR_DRBG E c P h) s := by
  refine ⟨fun M h => ?_, fun E c P h aes e => ?_⟩
  · cases e : how.Method_B <;> simp [Reseeding.bits, h, e]
  · have := aes.blocklen
    simp [Table3.cipher, Reseeding.bits, Design.CTR_DRBG] at e ⊢; omega

/-- Step 3.1 reseeds the DRBG. With Method B it first obtains the other 64 bits, which precede the additional input. -/
theorem reseed_ok {M : Design} {how : Reseeding σ} {i a h} {D D' : DRBG M.toMechanism k σ} :
    how.reseed i a h D = (.ok (), D') ↔
    (M.seedlen.isSome ∨ how.Method_B = none → DRBG_Reseed (how.Get M) i a h D = (.ok (), D')) ∧
    ∀ Get, M.seedlen = none → how.Method_B = some Get → ∃ extra_bits source h',
      Get 64 Method_1 none D.source = (.ok extra_bits, source) ∧
      DRBG_Reseed (how.Get M) i (extra_bits.val ++ a) h' {D with source} = (.ok (), D') := by
  unfold Reseeding.reseed
  rcases e1 : M.seedlen with _ | _ <;> rcases e2 : how.Method_B with _ | Get <;> dsimp only
  case none.some =>
    refine ⟨fun e => ⟨by simp, fun _ _ e2 => ?_⟩, fun ⟨_, e⟩ => ?_⟩
    · cases e2
      obtain ⟨x, _, e3, e⟩ := bind_ok.1 e
      split at e
      · cases congrArg (·.2) e3
        exact ⟨x, _, ‹_›, Prod.ext (congrArg (·.1) e3) rfl, e⟩
      · cases e
    · obtain ⟨x, source, h', e3, e⟩ := e Get rfl rfl
      exact bind_ok.2 ⟨x, {D with source}, by simp only [atSource, e3], by simpa only [h', dite_true] using e⟩
  all_goals simp
/-- In every construction that meets 6.3, item 4, `s` is 128, 192 or 256 and step 3.1 asks for `s + 64` bits or more. -/
theorem Design.Highest.fresh {M : Design} (top : M.Highest) (how : Reseeding σ) :
    let s := M.highest_supported_security_strength
    s ∈ [128, 192, 256] ∧ s + 64 ≤ how.bits M s + if M.seedlen = none ∧ how.Method_B.isSome then 64 else 0 := by
  have hash {H s} (e : Table3.hash H = some s) : s ∈ [128, 192, 256] := by grind [Table3.hash]
  have cipher {E aes s} (e : Table3.cipher E aes = s) : s ∈ [128, 192, 256] := by
    have := E.column; have := aes.blocklen; grind [Table3.cipher]
  have other {M : Design} (e : M.seedlen = none) (s) :
      s + 64 ≤ how.bits M s + if M.seedlen = none ∧ how.Method_B.isSome then 64 else 0 := by
    rw [← (fresh_entropy how s).1 M e]; simp [e]
  cases top with
  | CTR_DRBG e => exact ⟨cipher e, Nat.le_add_right_of_le ((fresh_entropy how _).2 _ _ _ _ _ (Nat.le_of_eq e.symm))⟩
  | CTR_DRBG_df e => exact ⟨cipher e, other rfl _⟩
  | Hash_DRBG e => exact ⟨hash e, other rfl _⟩
  | HMAC_DRBG e => exact ⟨hash e, other rfl _⟩

theorem Method_A_eq {M : Design} (request : Request σ) (i a h) : Reseeding.reseed (M := M) (k := k) ⟨request, none⟩ i a h =
    DRBG_Reseed (Reseeding.Get ⟨request, none⟩ M) i a h := by
  unfold Reseeding.reseed; split
  · contradiction
  · rfl

/-- A.2: extra bits before the additional input enter the state as if they ended the seed material. -/
theorem Method_B_eq (H E c) (e x a : Bits) :
    (∀ W h h', Hash_DRBG_Reseed_algorithm H W e (x ++ a) h = Hash_DRBG_Reseed_algorithm H W (e ++ x) a h') ∧
    (∀ W h h', HMAC_DRBG_Reseed_algorithm H W e (x ++ a) h = HMAC_DRBG_Reseed_algorithm H W (e ++ x) a h') ∧
    ∀ W h h', CTR_DRBG_Reseed_algorithm_df E c W e (x ++ a) h = CTR_DRBG_Reseed_algorithm_df E c W (e ++ x) a h' := by
  simp [Hash_DRBG_Reseed_algorithm, HMAC_DRBG_Reseed_algorithm, CTR_DRBG_Reseed_algorithm_df]

/-- Step 3.2 follows a reseed, so it does not call the source again. -/
theorem Generate_after_Reseed {M : Mechanism} {Get : Source M.unit σ} {D D' : DRBG M k σ} {i a h}
    (e : DRBG_Reseed Get i a h D = (.ok (), D')) (n s a' h') : (DRBG_Generate Get i n s a' h' D').2.source = D'.source := by
  obtain ⟨j, t, _, _, _, e1, -, -, rfl⟩ := Reseed_ok.1 e
  obtain rfl := (obtain_eq_some.1 e1).1
  simp only [DRBG_Generate, Generate_eq, Bool.false_eq_true, ite_false]
  split; · rfl
  obtain ⟨e2, e3⟩ := obtain_eq_some.1 (check_eq_some.1 ‹_›).1
  obtain rfl := Fin.ext e2
  rw [getElem_set, if_yes rfl] at e3
  cases e3
  split
  · exact absurd ‹_› (M.fresh _ _ _ _ _ _)
  · rfl

section
variable {M : Design} (how : Reseeding σ) (i : Nat)

/-- `j` passes through step 3. -/
def passes (a : Bits) (h : M.unit ∣ len(a)) : (j : Nat) → Call (DRBG M.toMechanism k σ) Bits
  | 0 => pure []
  | j + 1 => do
    let s := M.highest_supported_security_strength
    how.reseed i a h
    let bits ← DRBG_Generate (how.Get M) i s s a h
    let rest ← passes [] (Nat.dvd_zero _) j
    return bits ++ rest

instance : NeZero M.highest_supported_security_strength := ⟨by have := M.strength; simp [strengths] at this; omega⟩

theorem RS_while_eq (n : Nat) (a temp : Bits) (sum h) :
    (·.val) <$> RBG3_RS_Generate.while (M := M) (k := k) how i n a temp sum h =
    (temp ++ ·) <$> passes how i a h.1 (ceilDiv (n - sum) M.highest_supported_security_strength) := by
  have := NeZero.ne M.highest_supported_security_strength
  fun_induction RBG3_RS_Generate.while (M := M) (k := k) how i n a temp sum h with
  | case1 a temp sum h s h3 ih => rw [ceilDiv_succ (by omega)]; simp [passes, ih, Nat.sub_add_eq, s]
  | case2 a temp sum h h3 =>
    rw [show ceilDiv (n - sum) _ = 0 from Nat.div_eq_of_lt (by omega)]
    simp [passes]

/-- The function makes `⌈n / s⌉` passes, each a reseed and a request for `s` bits. -/
theorem RBG3_RS_Generate_eq (n a h) : (·.toList) <$> RBG3_RS_Generate (M := M) (k := k) how i n a h =
    (·.take n) <$> passes how i a h (ceilDiv n M.highest_supported_security_strength) := by
  simpa [RBG3_RS_Generate, leftmost, MSB, first] using congrArg ((·.take n) <$> ·) (RS_while_eq how i n a [] 0 ⟨h, rfl⟩)

theorem atDRBG_eq {call : Call (DRBG M.toMechanism k σ) α} {G G' : RS M k σ} {r} (e : RS.atDRBG call G = (r, G')) :
    call G.toDRBG = (r, G'.toDRBG) := by
  cases e; rfl

/-- Any request to the construction is recorded, and the record stays through direct requests on other handles. -/
theorem recorded (G : RS M k σ) (n a h) : i ∈ (RS.RBG3_Generate_request how i n a h G).2.last_call ∧
    ∀ j s, j ≠ i → i ∈ G.last_call → i ∈ (RS.DRBG_Generate_request how j n s a h G).2.last_call := by
  refine ⟨List.mem_cons_self, fun j s hj hi => ?_⟩
  have rest (G : RS M k σ) (hi : i ∈ G.last_call) : i ∈ ((RS.atDRBG (DRBG_Generate (how.Get M) j n s a h) >>= fun bits =>
      modify (fun G => {G with last_call := G.last_call.filter (· ≠ j)}) >>= fun _ => pure bits) G).2.last_call := by
    rw [bind_apply]
    split <;> rename_i e <;> cases congrArg (·.2) e
    · exact List.mem_filter.2 ⟨hi, by simpa using hj.symm⟩
    · exact hi
  rw [RS.DRBG_Generate_request, bind_apply]
  change i ∈ ((if j ∈ G.last_call then _ else _ : Call _ _) G).2.last_call
  split
  · rw [bind_apply]
    split <;> rename_i e <;> cases congrArg (·.2) e
    · exact rest _ hi
    · exact hi
  · exact rest _ hi

/-- On a recorded handle, a direct request succeeds only through a reseed as in step 3.1. -/
theorem direct_reseeds {G G' : RS M k σ} {n s a h bits} (hi : i ∈ G.last_call)
    (e : RS.DRBG_Generate_request how i n s a h G = (.ok bits, G')) :
    ∃ D, how.reseed i a h G.toDRBG = (.ok (), D) ∧
      DRBG_Generate (how.Get M) i n s a h D = (.ok bits, G'.toDRBG) ∧ i ∉ G'.last_call := by
  obtain ⟨_, _, ⟨⟩, e⟩ := bind_ok.1 e
  rw [if_yes hi] at e
  obtain ⟨_, _, e1, e⟩ := bind_ok.1 e
  obtain ⟨_, _, e2, ⟨⟩⟩ := bind_ok.1 e
  exact ⟨_, atDRBG_eq e1, (atDRBG_eq e2 :), by simp⟩

end

/-! ## 7 RBGC -/

theorem mayReseed_parent (target : Node) : mayReseed target.parent target := by
  cases target <;> simp [mayReseed, Node.parent]

/-- An available parent is the only source. -/
theorem PermittedReseed_available {source : Option Node} {target : Node} :
    PermittedReseed true source target ↔ source = target.parent :=
  ⟨fun h => h.2 rfl, fun e => ⟨e ▸ mayReseed_parent target, fun _ => e⟩⟩

/-- Seed material flows away from the root, so there are no seed loops. -/
theorem mayReseed_depth {source target : Node} (h : mayReseed (some source) target) : source.length < target.length := by
  rcases target with _ | ⟨i, p⟩ <;> simp only [mayReseed, Node.parent, Bool.or_eq_true, reduceCtorEq] at h
  rcases h with h | h
  · exact Nat.lt_succ_of_le (List.isSuffixOf_iff_suffix.1 h).length_le
  · cases source <;> cases p <;> simp_all [Node.siblings]

theorem no_seed_loop {source target : Node} (h : Relation.TransGen (fun s t => mayReseed (some s) t) source target) :
    source.length < target.length := by
  induction h with
  | single h => exact mayReseed_depth h
  | tail _ h ih => exact Nat.lt_trans ih (mayReseed_depth h)

end Standards.Sp80090c
