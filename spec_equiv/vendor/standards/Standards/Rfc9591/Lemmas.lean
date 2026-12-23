import Standards.Rfc9591

/-! The loops over lists in closed form. -/
namespace Standards.Rfc9591
variable {G : Ciphersuite} {α β γ : Type}

/-- A loop that computes a value from each member, which can fail, and folds the values. -/
theorem forIn_eq (f : α → Option γ) (g : β → γ → β) {body : α → β → Option (ForInStep β)}
    (h : ∀ a s, body a s = (f a).map fun c => .yield (g s c)) (L : List α) (init : β) :
    forIn L init body = (L.mapM f).map (·.foldl g init) := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => cases e : f a <;> simp [h, e, ih]; cases L.mapM f <;> rfl

private theorem foldl_push (L init : List α) : L.foldl (fun s c => s ++ [c]) init = init ++ L := by
  induction L generalizing init <;> simp [*]

theorem encode_group_commitment_list_eq (L : CommitmentList G) : encode_group_commitment_list G L =
    (L.val.mapM fun (c : Commitment G) => do
      pure (G.SerializeScalar c.1 ++ (← G.SerializeElement c.2.1) ++ (← G.SerializeElement c.2.2)).toList).map
      List.flatten := by
  simp only [encode_group_commitment_list, bind_pure]
  rw [forIn_eq _ (· ++ ·)]
  · congr; funext x; exact List.foldl_append_eq_append.trans (by simp)
  · rintro ⟨i, D, E⟩ s; dsimp only; cases G.SerializeElement D <;> cases G.SerializeElement E <;> rfl

theorem participants_from_commitment_list_eq (L : CommitmentList G) :
    participants_from_commitment_list G L = L.val.map (·.1) := by
  simp [participants_from_commitment_list, ← List.flatMap_def, ← List.map_eq_flatMap]

theorem binding_factor_for_participant_eq (L : BindingFactorList G) (i) :
    binding_factor_for_participant G L i = L.lookup i := by
  unfold binding_factor_for_participant
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : i = a.1
    · simp_all [List.lookup]
    · rw [List.lookup, beq_false_of_ne h]; simp_all

theorem compute_binding_factors_eq (PK) (L : CommitmentList G) (msg) : compute_binding_factors G PK L msg = (do
    let group_public_key_enc ← G.SerializeElement PK
    let rho_input_prefix := group_public_key_enc ++ (← G.H4 msg) ++ (← G.H5 (← encode_group_commitment_list G L))
    L.val.mapM fun c => (G.H1 (rho_input_prefix ++ G.SerializeScalar c.1).toList).map (c.1, ·)) := by
  simp only [compute_binding_factors, bind_pure]
  congr; funext _; congr; funext _; congr; funext _; congr; funext _
  rw [forIn_eq _ fun s c => s ++ [c]]
  · simp only [foldl_push, List.nil_append, Option.map_id']; rfl
  · rintro ⟨i, D, E⟩ s; dsimp only; cases G.H1 _ <;> rfl

theorem compute_group_commitment_eq (L : CommitmentList G) (factors) : compute_group_commitment G L factors =
    (L.val.mapM fun c => (factors.lookup c.1).map (c, ·)).map
      (·.foldl (fun R (c, ρ) => R + c.2.1 + G.ScalarMult c.2.2 ρ) G.Identity) := by
  simp only [compute_group_commitment, bind_pure, binding_factor_for_participant_eq]
  exact forIn_eq _ _ (by rintro ⟨i, D, E⟩ s; dsimp only; cases factors.lookup i <;> rfl) ..

theorem aggregate_eq (L : CommitmentList G) (msg PK) {n} (shares : Vector G.Scalar n) : aggregate G L msg PK shares = (do
    let R ← compute_group_commitment G L (← compute_binding_factors G PK L msg)
    pure (R, shares.toList.foldl (· + ·) 0)) := by
  simp [aggregate, -Option.pure_def]

theorem polynomial_evaluate_eq_foldr (x : G.Scalar) (coeffs) :
    polynomial_evaluate G x coeffs = coeffs.foldr (fun coeff value => value * x + coeff) 0 := by
  simp [polynomial_evaluate]

theorem polynomial_interpolate_constant_eq (points : List (Share G)) : polynomial_interpolate_constant G points =
    (points.mapM fun (p : Share G) => (derive_interpolating_value G (points.map (·.1)) p.1).map (p.2 * ·)).map
      (·.foldl (· + ·) 0) := by
  have : points.foldl (fun s p => s ++ [p.1]) [] = points.map (·.1) := by
    simp [← List.flatMap_def, ← List.map_eq_flatMap]
  simp only [polynomial_interpolate_constant, bind_pure, List.forIn_pure_yield_eq_foldl, pure_bind, this]
  exact forIn_eq _ _ (by rintro ⟨x, y⟩ s; dsimp only; cases derive_interpolating_value .. <;> rfl) ..

/-- The result is the first draw that deserializes. -/
theorem rejectionSampling_eq_some {random : Nat → RBG G.Ns} {i result} : rejectionSampling G random i = some result ↔
    ∃ n, (random (i + n)).map G.DeserializeScalar = result.map some ∧
      ∀ j < n, (random (i + j)).map G.DeserializeScalar = some none := by
  constructor
  · refine rejectionSampling.partial_correctness G random (fun i result => ∃ n,
      (random (i + n)).map G.DeserializeScalar = result.map some ∧
      ∀ j < n, (random (i + j)).map G.DeserializeScalar = some none) ?_ i result
    intro next ih i result h
    split at h
    · cases h; exact ⟨0, by simp [*], by simp⟩
    split at h
    · cases h; exact ⟨0, by simp [*], by simp⟩
    obtain ⟨n, e, hn⟩ := ih _ _ h
    refine ⟨n + 1, by rw [← e]; congr 2; omega, fun j hj => ?_⟩
    cases j with
    | zero => simp [*]
    | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact hn j (by omega)
  · rintro ⟨n, e, hn⟩
    induction n generalizing i with
    | zero => rw [rejectionSampling]; cases result <;> split <;> simp_all
    | succ n ih =>
      obtain ⟨buf, e₁, e₂⟩ := Option.map_eq_some_iff.1 (hn 0 (by omega))
      rw [rejectionSampling, show random i = some buf from e₁]; simp only [e₂]
      exact ih (by rw [← e]; congr 2; omega) fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega]; exact hn _ (by omega)

theorem contextStrings : let L := [Ed25519.contextString, ristretto255.contextString, Ed448.contextString,
    P256.contextString, secp256k1.contextString]
    (∀ s ∈ L, PermittedContextString s) ∧ L.Nodup := by
  unfold PermittedContextString; decide +kernel

end Standards.Rfc9591
