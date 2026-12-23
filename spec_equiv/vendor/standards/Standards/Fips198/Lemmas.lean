import Standards.Rfc2104.Lemmas
import Standards.Fips198

/-! FIPS 198-1 and RFC 2104 define one function on bytes. -/
namespace Standards.Fips198
variable {B L : Nat}

theorem hash_congr (H : HashFunction B L) {M M' : Bits} (e : M = M') (h) : H M h = H M' (e ▸ h) := by subst e; rfl

/-- The equation of section 4. -/
theorem HMAC_eq (bits : BitOrder) (H : HashFunction B L) (K text : Bits) (hK h) : HMAC bits (@H) K text hK h =
    H ((K0 (@H) K ^^^ opad bits B) ++ H ((K0 (@H) K ^^^ ipad bits B).toList ++ text)).toList := rfl

/-- The bits of a string of bytes. -/
def string (bits : BitOrder) (X : Bytes) : Bits := X.flatMap fun b => bits b

variable {bits : BitOrder}

@[simp] theorem length_string (X : Bytes) : (string bits X).length = 8 * X.length := by
  induction X <;> simp_all [string] <;> omega

@[simp] theorem string_append (X Y : Bytes) : string bits (X ++ Y) = string bits X ++ string bits Y :=
  List.flatMap_append

theorem toList_xor {n : Nat} (X Y : Vector Bool n) : (X ^^^ Y).toList = List.zipWith (· ^^ ·) X.toList Y.toList :=
  Vector.toList_zipWith

variable (lin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y)
include lin

theorem string_zeros (n : Nat) : string bits (.replicate n 0#8) = .replicate (8 * n) 0 := by
  have : bits 0#8 = zeros 8 := by
    ext i hi; simpa using congrArg (·[i]) (lin 0 0)
  simp only [string, List.flatMap_replicate, this, Vector.toList_replicate, List.flatten_replicate_replicate,
    Nat.mul_comm]

theorem string_map_xor (X : Bytes) (c : Byte) : string bits (X.map (· ^^^ c)) =
    List.zipWith (· ^^ ·) (string bits X) (List.replicate X.length (bits c).toList).flatten := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [string, List.map_cons, List.flatMap_cons, List.length_cons, List.replicate_succ,
      List.flatten_cons, lin, toList_xor] at *
    rw [ih, List.zipWith_append (by simp)]

/-- If `G` is `H` on whole bytes, then HMAC over `G` as RFC 2104 defines it is HMAC over `H` on whole bytes. -/
theorem HMAC_eq_Rfc2104 (G : Hash) (H : HashFunction G.B G.L)
    (hH : ∀ M h h', (H (string bits M) h).toList = string bits (G M h')) (K text : Bytes) (hK h h') :
    (HMAC bits (@H) (string bits K) (string bits text) hK h).toList = string bits (Rfc2104.HMAC G K text h') := by
  have := G.sizes
  obtain ⟨K', hK', e, e'⟩ : ∃ (K' : Bytes) (hK' : K'.length ≤ G.B),
      Rfc2104.HMAC G K text h' = Rfc2104.HMAC.short G K' text ∧
      (K0 (@H) (string bits K)).toList = string bits (K' ++ .replicate (G.B - K'.length) 0) := by
    by_cases hl : K.length > G.B
    · refine ⟨G K, by bound, by simp [Rfc2104.HMAC, hl], ?_⟩
      simp [K0, show ¬ 8 * K.length = 8 * G.B by omega, hl, hH K _ h'.1, string_zeros lin, Vector.toList_cast,
        Vector.toList_append]
    · refine ⟨K, by omega, by simp [Rfc2104.HMAC, hl], ?_⟩
      by_cases he : K.length = G.B
      · simp [K0, he, List.take_of_length_le]
      · simp [K0, show ¬ 8 * K.length = 8 * G.B by omega, hl, string_zeros lin, Nat.mul_sub, List.take_of_length_le,
          Vector.toList_cast, Vector.toList_append]
  have pad (c : Byte) : (K0 (@H) (string bits K) ^^^ (Vector.replicate G.B (bits c)).flatten.cast (by omega)).toList =
      string bits (Rfc2104.padded G.B K' c) := by
    rw [toList_xor, e', Rfc2104.padded, string_map_xor lin]
    simp [Vector.flatten, show K'.length + (G.B - K'.length) = G.B by omega]
    rfl
  rw [e, Rfc2104.HMAC.short_eq, ← hH _ (by simp [Rfc2104.length_padded hK']; omega), HMAC_eq]
  refine congrArg _ (hash_congr _ ?_ _)
  rw [Vector.toList_append, string_append, opad, pad, ← hH _ (by simp [Rfc2104.length_padded hK'] at *; omega)]
  refine congrArg _ (congrArg _ (hash_congr _ ?_ _))
  rw [string_append, ipad, pad]

end Standards.Fips198
