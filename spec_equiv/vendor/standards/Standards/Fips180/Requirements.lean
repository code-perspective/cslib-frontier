import Standards.Fips180

/-! # FIPS 180-4: requirements that no algorithm states -/
namespace Standards.Fips180

/-- 2.1: a word has 32 or 64 bits. -/
def PermittedWordSize (w : Nat) : Prop := w = 32 ∨ w = 64

/-- 5.3.6: the values of `t` for which SHA-512/t is approved. -/
def SHA512_t.PermittedLength (t : Nat) : Prop := t = 224 ∨ t = 256

/-- 7: the leftmost `s` bits of the digest by a hash function `H` with a larger digest length `d`. -/
def truncatedDigest {max d : Nat} (H : (M : Bits) → M.length < max → Vector Bool d) (s : Nat) (M : Bits)
    (h : M.length < max ∧ s < d := by bound) : Vector Bool s :=
  first s (H M h.1)

end Standards.Fips180
