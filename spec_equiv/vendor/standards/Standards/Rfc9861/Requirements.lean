import Standards.Rfc9861

/-! # RFC 9861: requirements that no algorithm states -/
namespace Standards.Rfc9861

/-- 2.1, 3.1: the requested number of output bytes is positive. -/
def PermittedLength (L : Nat) : Prop := 0 < L

/-- 4: the MAC on short messages, with the key as the customization string. -/
def MAC (Key M : Bytes) (L : Nat) (h : Short M ∧ Short Key := by bound) : Vector Byte L := KT128 M Key L

/-- Table 4: the security strength in bits that each function aims at. -/
def TurboSHAKE128.strength : Nat := 128
def KT128.strength : Nat := 128
def TurboSHAKE256.strength : Nat := 256
def KT256.strength : Nat := 256

/-- 7: the generic attacks that bound the output length. `preimage` covers second preimages, and `T` is the number
of targets. -/
inductive Attack
  | preimage | multiTarget (T : Nat) | collision

/-- 7: the output lengths `L`, in bytes, for `s` bits of security, where `s` is 128 or 256. -/
def RecommendedLength (s L : Nat) : Attack → Prop
  | .preimage => s ≤ 8 * L
  | .multiTarget T => 2 ^ s * T ≤ 2 ^ (8 * L)
  | .collision => 2 * s ≤ 8 * L

/-- 7: the post-quantum security level claimed for an output of `L` bytes from a function of strength `s`,
and `none` where the text claims no level. -/
def postQuantumLevel : (s L : Nat) → Option Nat
  | 128, L => if 256 ≤ 8 * L then some 2 else none
  | 256, L => if 512 ≤ 8 * L then some 5 else none
  | _, _ => none

/-- 7: the values of `D` for a protocol that also uses KT128 or KT256 over the same TurboSHAKE. -/
def RecommendedSeparator (D : Byte) : Prop := D ∉ [0x06, 0x07, 0x0B]

end Standards.Rfc9861
