import Standards.Basic

/-!
# RFC 2104, HMAC: Keyed-Hashing for Message Authentication (February 1997)

`H` is a `Hash`, which has the lengths `B` and `L` of section 2.
-/
namespace Standards.Rfc2104

/-- 2. -/
def ipad (B : Nat) : Vector Byte B := .replicate B 0x36
def opad (B : Nat) : Vector Byte B := .replicate B 0x5C

/-- 2: the computation for a key of at most `B` bytes. -/
def HMAC.short (H : Hash) (K text : Bytes) (h : K.length ≤ H.B ∧ H.B + text.length < H.max := by bound) :
    Vector Byte H.L :=
  have := H.sizes
  -- 1.
  let S1 : Vector Byte H.B := (first K.length K ++ Vector.replicate (H.B - K.length) (0x00 : Byte)).cast (by omega)
  -- 2.
  let S2 := S1 ^^^ ipad H.B
  -- 3.
  let S3 := S2.toList ++ text
  -- 4.
  let S4 := H S3
  -- 5.
  let S5 := S1 ^^^ opad H.B
  -- 6.
  let S6 := S5 ++ S4
  -- 7.
  H S6

/-- 2: a key longer than `B` bytes is hashed first. -/
def HMAC (H : Hash) (K text : Bytes) (h : K.length < H.max ∧ H.B + text.length < H.max := by bound) :
    Vector Byte H.L :=
  have := H.sizes
  if hK : K.length > H.B then HMAC.short H (H K) text else HMAC.short H K text

/-- 5: `HMAC-H-t`. -/
def HMAC_t (H : Hash) (t : Nat) (K text : Bytes)
    (h : K.length < H.max ∧ H.B + text.length < H.max := by bound) (ht : t ≤ 8 * H.L := by bound) :
    Vector Bool t :=
  first t (bitsOfBytesMsb (HMAC H K text))

end Standards.Rfc2104
