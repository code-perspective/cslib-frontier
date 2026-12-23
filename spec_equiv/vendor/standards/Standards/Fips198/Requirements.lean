import Standards.Fips198

/-! # FIPS 198-1: requirements that no algorithm states -/
namespace Standards.Fips198
variable {B L : Nat}

/-- 1, and item 3 of the announcement: the receiver computes the MAC of `n` bits on the received `text` with the same
key and function, and compares it with the received `MAC`. -/
def verify (bits : BitOrder) (H : HashFunction B L) (n : Nat) (K text MAC : Bits)
    (hK : L ≤ B ∧ K.length < 2 ^ B := by bound)
    (h : text.length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B := by bound) (hn : n ≤ 8 * L := by bound) : Bool :=
  (truncate n (HMAC bits (@H) K text)).toList = MAC

end Standards.Fips198
