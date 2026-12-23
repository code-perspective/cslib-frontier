import Standards.Fips180.Fast
import Standards.Rfc2104

/-! # RFC 2104: requirements that no algorithm states -/
namespace Standards.Rfc2104

/-- 1: `HMAC-SHA1`. -/
def HMAC_SHA1 (K text : Bytes) (h : K.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61 := by bound) : Vector Byte 20 :=
  HMAC Fips180.SHA1.bytes K text h

/-- 3: a key of fewer than `L` bytes is discouraged. -/
def RecommendedKey (H : Hash) (K : Bytes) : Prop := ¬K.length < H.L

/-- 5: the output length in bits is not less than half that of `H`, and not less than 80. -/
def RecommendedLength (H : Hash) (t : Nat) : Prop := ¬2 * t < 8 * H.L ∧ ¬t < 80

/-- 5: `HMAC-SHA1-80`. -/
def HMAC_SHA1_80 (K text : Bytes) (h : K.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61 := by bound) : Vector Bool 80 :=
  HMAC_t Fips180.SHA1.bytes 80 K text h (by decide)

end Standards.Rfc2104
