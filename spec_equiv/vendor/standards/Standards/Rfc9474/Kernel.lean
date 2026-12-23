import Standards.Rfc9474

/-! Encodings that the kernel evaluates: the argument `emBits` in 4.2 against a vector, and a message that `Blind`
accepts. -/
namespace Standards.Rfc9474.Kernel
open Fips180 Rfc8017

/-- The first byte of the encoding of `prepared_msg` in A.2. -/
private def firstByte (H : Hash) (emBits : Nat) (h : 8 + H.L + 0 < H.max := by decide) : Option Byte := do
  let msg := bytesBE (n := 80) (.ofNat _ 0x84ea86c8cf3beedfed73beceabd792027c609d1100bf041fdd60d826a718130d8f3dc6fb8c4a02f4d6352edf0907822c1210a9b32f9bdda4c45a698c80023aa6b59f8cfec5fdbb36331372ebefedae7d)
  (← EMSA_PSS_ENCODE H (MGF1 H) 0 msg emBits (some #v[]) h).toList.head?

/-- The modulus has 4096 bits and begins with 0xae, and `encoded_msg` begins with 0x37. -/
theorem printed_emBits : firstByte SHA384.bytes 4095 = some 0x37 ∧ firstByte SHA384.bytes 4096 = some 0xb7 := by
  have : firstByte Fast.SHA384.bytes 4095 = some 0x37 ∧ firstByte Fast.SHA384.bytes 4096 = some 0xb7 := by
    decide +kernel
  simpa only [← Fast.SHA384.bytes_eq] using this

/-- The factors of a modulus of 956 bits. -/
def primes : List Nat := [Rfc7748.p25519, Rfc7748.p448, Rfc7748.curve25519.order]

/-- The greatest common divisor of that modulus and the encoding of 32 zero bytes with a salt of zeros. -/
abbrev common (H : Hash) (sLen : Nat) (h : 8 + H.L + sLen < H.max := by decide) : Option Nat :=
  (EMSA_PSS_ENCODE H (MGF1 H) sLen (.replicate 32 0) (modBits primes.prod - 1) (some (.replicate _ 0)) h).map
    fun EM => (OS2IP EM.toList).gcd primes.prod

theorem coprime : common SHA384.bytes 48 = some 1 ∧ common SHA384.bytes 0 = some 1 := by
  have : common Fast.SHA384.bytes 48 = some 1 ∧ common Fast.SHA384.bytes 0 = some 1 := by decide +kernel
  simpa only [← Fast.SHA384.bytes_eq] using this

end Standards.Rfc9474.Kernel
