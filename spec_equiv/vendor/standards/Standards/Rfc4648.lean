import Standards.Basic

/-!
# RFC 4648, The Base16, Base32, and Base64 Data Encodings (October 2006)

The five encodings follow one process, which is written once. A rejection is `none`.
-/
namespace Standards.Rfc4648

/-- 4, 6 and 8: groups of `w` bits index the alphabet, and a full encoding quantum has `quantum` characters. -/
structure Encoding where
  (w quantum : Nat)
  alphabet : Vector Char (2 ^ w)
  positive : 0 < w ∧ 0 < quantum := by decide

namespace Encoding
variable (E : Encoding)

instance : NeZero E.w := ⟨Nat.ne_of_gt E.positive.1⟩
instance : NeZero E.quantum := ⟨Nat.ne_of_gt E.positive.2⟩

/-- 4: the pad characters that complete the last quantum after `n` characters. -/
def padding (n : Nat) : List Char := .replicate (ceilDiv n E.quantum * E.quantum - n) '='

/-- 4: the encoding process. -/
def encode (X : Bytes) : String :=
  let input := bitsOfBytesMsb X
  let bits := input ++ zeros (ceilDiv input.length E.w * E.w - input.length)
  let characters := (List.finRange (bits.length / E.w)).map fun i =>
    E.alphabet[(BitVec.ofNat E.w (natOfBitsMsb (block E.w bits i))).toFin]
  .ofList (characters ++ E.padding characters.length)

/-- 3.3 and 3.5: the reverse process. With `canonical`, the pad bits have to be zero. -/
def decode (canonical : Bool) (s : String) : Option Bytes := do
  let characters := s.toList.takeWhile (· ≠ '=')
  let groups ← characters.mapM E.alphabet.finIdxOf?
  let bits : Bits := groups.flatMap fun g => bitsMsb (.ofFin g)
  let n := bits.length / 8
  guard (characters.length = ceilDiv (8 * n) E.w ∧ s.toList = characters ++ E.padding characters.length)
  guard (canonical → ∀ b ∈ bits.drop (8 * n), b = 0)
  return bytesOfBitsMsb (first (8 * n) bits)

end Encoding

/-- Table 1. -/
def base64 : Encoding where
  w := 6
  quantum := 4
  alphabet := first 64 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList (by decide +kernel)

/-- Table 2. -/
def base64url : Encoding where
  w := 6
  quantum := 4
  alphabet := first 64 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList (by decide +kernel)

/-- Table 3. -/
def base32 : Encoding where
  w := 5
  quantum := 8
  alphabet := first 32 "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList (by decide +kernel)

/-- Table 4. -/
def base32hex : Encoding where
  w := 5
  quantum := 8
  alphabet := first 32 "0123456789ABCDEFGHIJKLMNOPQRSTUV".toList (by decide +kernel)

/-- Table 5. -/
def base16 : Encoding where
  w := 4
  quantum := 2
  alphabet := first 16 "0123456789ABCDEF".toList (by decide +kernel)

end Standards.Rfc4648
