import Standards.Basic

/-!
# FIPS 198-1, The Keyed-Hash Message Authentication Code (July 2008)

Strings are strings of bits, since `text` has any number of bits, and a length of `B` bytes is `8 * B` bits.
-/
namespace Standards.Fips198

/-- 2.3: a hash function `H` with blocks of `B` bytes and outputs of `L` bytes. It takes fewer than `2^B` bits. -/
abbrev HashFunction (B L : Nat) := (M : Bits) → (h : M.length < 2 ^ B := by bound) → Vector Bool (8 * L)

/-- 2.3: the bits of a byte in the order of the standard that defines `H`, which is `bitsMsb` for FIPS 180-4
and `bitsLsb` for FIPS 202. -/
abbrev BitOrder := Byte → Vector Bool 8

/-- 2.3. -/
def ipad (bits : BitOrder) (B : Nat) : Vector Bool (8 * B) := (Vector.replicate B (bits 0x36)).flatten.cast (by omega)
def opad (bits : BitOrder) (B : Nat) : Vector Bool (8 * B) := (Vector.replicate B (bits 0x5c)).flatten.cast (by omega)

variable {B L : Nat}

/-- Table 1: `K0`. -/
def K0 (H : HashFunction B L) (K : Bits) (h : L ≤ B ∧ K.length < 2 ^ B := by bound) : Vector Bool (8 * B) :=
  -- 1.
  if h1 : K.length = 8 * B then first (8 * B) K
  -- 2.
  else if h2 : K.length > 8 * B then (H K ++ zeros (8 * (B - L))).cast (by omega)
  -- 3.
  else (first K.length K ++ zeros (8 * B - K.length)).cast (by omega)

/-- Table 1: `HMAC(K, text)`. -/
def HMAC (bits : BitOrder) (H : HashFunction B L) (K text : Bits) (hK : L ≤ B ∧ K.length < 2 ^ B := by bound)
    (h : text.length < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B := by bound) : Vector Bool (8 * L) :=
  let K0 := K0 (@H) K
  -- 4.
  let S4 := K0 ^^^ ipad bits B
  -- 5.
  let S5 := S4.toList ++ text
  -- 6.
  let S6 := H S5
  -- 7.
  let S7 := K0 ^^^ opad bits B
  -- 8.
  let S8 := S7 ++ S6
  -- 9.
  H S8

/-- 5: the `n` leftmost bits, where the text has `λ`. -/
def truncate (n : Nat) (MAC : Vector Bool (8 * L)) (h : n ≤ 8 * L := by bound) : Vector Bool n := first n MAC

end Standards.Fips198
