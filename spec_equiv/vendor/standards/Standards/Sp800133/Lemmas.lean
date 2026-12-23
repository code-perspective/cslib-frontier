import Standards.Basic.Lemmas
import Standards.Sp800133

/-! What the notes of section 4 and 6.3 assert about the formulas. -/
namespace Standards.Sp800133
variable {k : Nat}

theorem xor_table : (#v[0, 0, 1, 1] ^^^ #v[0, 1, 0, 1] : Vector Bool 4) = #v[0, 1, 1, 0] := by decide +kernel

theorem min_eq (x y : Nat) : min x y = if x < y then x else y := by split <;> omega

theorem B_zeros (U : Option (Vector Bool k)) : B U (zeros k) = U := by
  cases U <;> simp only [B, Option.map]
  congr; ext; simp

/-- A bit of the result is 1 if an odd number of the strings have 1 in that place. -/
theorem getElem_xorAll (X : List (Vector Bool k)) (i : Nat) (h : i < k) :
    (xorAll X)[i] = decide (X.countP (·[i]) % 2 = 1) := by
  have (S : Vector Bool k) : (X.foldl (· ^^^ ·) S)[i] = (S[i] ^^ decide (X.countP (·[i]) % 2 = 1)) := by
    induction X generalizing S with
    | nil => simp
    | cons x X ih => rw [List.foldl_cons, ih, List.countP_cons, getElem_xor]; cases x[i] <;> grind
  simp [xorAll, this]

theorem xorAll_nil : xorAll [] = zeros k := rfl

theorem xorAll_singleton (X : Vector Bool k) : xorAll [X] = X := by ext; simp [xorAll]

theorem xorAll_append (X Y : List (Vector Bool k)) : xorAll (X ++ Y) = xorAll X ^^^ xorAll Y := by
  ext; simp only [getElem_xorAll, getElem_xor, List.countP_append]; grind

variable (K D : List (Vector Bool k))

theorem exclusiveOr_eq (h) : exclusiveOr K D h = xorAll (K ++ D) := (xorAll_append K D).symm

/-- The order of the keys and the data has no effect. -/
theorem exclusiveOr_perm {K' D'} (p : (K ++ D).Perm (K' ++ D')) (h h') : exclusiveOr K D h = exclusiveOr K' D' h' := by
  ext; simp only [exclusiveOr_eq, getElem_xorAll, p.countP_eq]

/-- If `n = 1`, the condition on the data gives `m ≥ 1`. -/
theorem data_needed (h : xorAll D ≠ zeros k) : D.length ≥ 1 := by
  cases D
  · exact absurd rfl h
  · simp

/-- If `n = 1`, the key differs from `K₁`. -/
theorem exclusiveOr_ne (K₁ : Vector Bool k) (h) : exclusiveOr [K₁] D h ≠ K₁ := fun e => h.2.2 rfl <| by
  ext i hi
  have := congrArg (·[i]) e
  simp only [exclusiveOr, xorAll_singleton, getElem_xor] at this
  cases h : K₁[i] <;> simpa [h] using this

variable {b L : Nat} (bits : Fips198.BitOrder) (hash : Fips198.HashFunction b L) (salt : Bytes) (kLen : Nat)

theorem HMAC_hash_congr {x y : Bits} (e : x = y) (h) :
    HMAC_hash bits (@hash) salt x h = HMAC_hash bits (@hash) salt y (e ▸ h) := by subst e; rfl

/-- One key with no data, and one key with one item of data. -/
theorem extraction_one (K₁ D₁ : Bits) :
    (∀ h h', extraction bits (@hash) salt [K₁] [] kLen h h' = T (HMAC_hash bits (@hash) salt K₁) kLen) ∧
    ∀ h h', extraction bits (@hash) salt [K₁] [D₁] kLen h h' = T (HMAC_hash bits (@hash) salt (K₁ ++ D₁)) kLen := by
  constructor <;> intros <;> simp only [extraction] <;> congr <;> simp

theorem extraction_eq_inOrder (K D : List Bits) (h h') : extraction bits (@hash) salt K D kLen h h' =
    extractionInOrder bits (@hash) salt K D (K ++ D) kLen ⟨h.1, h.2, .rfl⟩ (by simpa using h') := by
  simp only [extraction, extractionInOrder]; congr; simp

end Standards.Sp800133
