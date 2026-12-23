import Standards.Rfc2104.Lemmas
import Standards.Rfc5869

/-! The recurrence for `T`, and what follows from the definitions. -/
namespace Standards.Rfc5869
open Rfc2104
variable (Hash : Hash) (PRK info : Bytes)

theorem getElem_T_of_lt (h) {n i : Nat} (hn) (hi : i < n) :
    (T Hash PRK info h n hn)[i] = (T Hash PRK info h (i + 1) (by omega))[i] := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst e; rfl
    · rw [T, Vector.getElem_push_lt (by omega), ih (by omega) (by omega)]

/-- `T(1) = HMAC-Hash(PRK, info | 0x01)`. -/
theorem getElem_T_zero (h) {n : Nat} (hn) (hi : 0 < n) :
    (T Hash PRK info h n hn)[0] = HMAC Hash PRK (info ++ [0x01]) := by
  rw [getElem_T_of_lt, T, Vector.getElem_push_eq]; rfl

/-- `T(i + 2) = HMAC-Hash(PRK, T(i + 1) | info | i + 2)`. -/
theorem getElem_T_succ (h) {n i : Nat} (hn) (hi : i + 1 < n) : (T Hash PRK info h n hn)[i + 1] =
    HMAC Hash PRK ((T Hash PRK info h n hn)[i].toList ++ info ++ [BitVec.ofNat 8 (i + 2)]) := by
  rw [getElem_T_of_lt, T, Vector.getElem_push_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_one_sub_one, getElem_T_of_lt _ _ _ h hn,
    BitVec.ofNatLT_eq_ofNat]

/-- Octet `k` of the output is octet `k mod HashLen` of `T(⌊k / HashLen⌋ + 1)`. -/
theorem getElem_HKDF_Expand (L : Nat) (hL h) (k : Nat) (hk : k < L) : (HKDF_Expand Hash PRK info L hL h)[k] =
    (T Hash PRK info h (k / Hash.L + 1) (Nat.div_lt_of_lt_mul (by omega)))[k / Hash.L][k % Hash.L]'(
      Nat.mod_lt _ Hash.sizes.1) := by
  simp only [HKDF_Expand, getElem_first, Vector.getElem_toList, Vector.getElem_flatten]
  rw [getElem_T_of_lt]

/-- A shorter output is the start of a longer one. -/
theorem HKDF_Expand_first (L L' : Nat) (hL' h) (hL : L ≤ L') :
    HKDF_Expand Hash PRK info L (by omega) h = first L (HKDF_Expand Hash PRK info L' hL' h) := by
  ext k hk : 1
  simp only [getElem_first, Vector.getElem_toList, getElem_HKDF_Expand]

/-- No salt and the empty salt give the same key. -/
theorem HKDF_Extract_default (IKM : Bytes) (h) :
    HKDF_Extract Hash (IKM := IKM) (h := h) = HKDF_Extract Hash [] IKM (by have := Hash.sizes; bound) :=
  HMAC_append_zeros Hash [] IKM Hash.L (by have := Hash.sizes; bound) _

end Standards.Rfc5869
