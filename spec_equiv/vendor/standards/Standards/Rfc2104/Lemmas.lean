import Standards.Basic.Lemmas
import Standards.Rfc2104

/-! HMAC as one formula, and keys that give the same function. -/
namespace Standards.Rfc2104
variable (H : Hash) (K text : Bytes)

theorem hash_congr {M M' : Bytes} (e : M = M') (h) : H M h = H M' (e ▸ h) := by subst e; rfl

/-- `K` with zeros up to `B` bytes, and each byte XORed with `c`. -/
def padded (B : Nat) (K : Bytes) (c : Byte) : Bytes := (K ++ List.replicate (B - K.length) 0).map (· ^^^ c)

theorem length_padded {B : Nat} {K : Bytes} (h : K.length ≤ B) (c) : (padded B K c).length = B := by
  simp [padded]; omega

theorem toList_xor_replicate {n : Nat} (X : Vector Byte n) (c : Byte) :
    (X ^^^ Vector.replicate n c).toList = X.toList.map (· ^^^ c) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [Vector.getElem_toList, List.getElem_map]
  exact (Vector.getElem_zipWith ..).trans (by simp)

/-- `H(K XOR opad, H(K XOR ipad, text))`. -/
theorem HMAC.short_eq (h) : short H K text h =
    H (padded H.B K 0x5C ++ (H (padded H.B K 0x36 ++ text) (by simp [length_padded h.1, h.2])).toList)
      (by simp [length_padded h.1, H.sizes]) := by
  refine hash_congr H ?_ _
  rw [Vector.toList_append, hash_congr H (M' := padded H.B K 0x36 ++ text)] <;>
    simp [ipad, opad, toList_xor_replicate, padded, Vector.toList_cast, Vector.toList_append]

/-- A key longer than `B` bytes and its hash give the same function. -/
theorem HMAC_hash (hK : K.length > H.B) (h) :
    HMAC H (H K h.1) text (by have := H.sizes; bound) = HMAC H K text h := by
  have := H.sizes
  simp [HMAC, hK, show ¬ H.L > H.B by omega]

/-- Zeros appended to a key, up to `B` bytes, do not change the function. -/
theorem HMAC_append_zeros (n : Nat) (hK : K.length + n ≤ H.B) (h) :
    HMAC H (K ++ .replicate n 0) text (by have := H.sizes; bound) = HMAC H K text h := by
  have (c : Byte) : padded H.B (K ++ .replicate n 0) c = padded H.B K c := by
    simp [padded, show n + (H.B - (K.length + n)) = H.B - K.length by omega]
  simp only [HMAC, List.length_append, List.length_replicate, show ¬ K.length + n > H.B by omega,
    show ¬ K.length > H.B by omega, ↓reduceDIte, HMAC.short_eq, this]

/-- Without truncation all the bits are output. -/
theorem HMAC_t_all (h) : (HMAC_t H (8 * H.L) K text h).toList = bitsOfBytesMsb (HMAC H K text h) := by
  simp [HMAC_t, List.take_of_length_le]

end Standards.Rfc2104
