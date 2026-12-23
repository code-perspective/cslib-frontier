import Standards.Fips202

/-! # FIPS 202: requirements that no algorithm states -/
namespace Standards.Fips202

/-- 1: the digest lengths of approved hash functions, in bits. -/
def digestLengths : List Nat := [160, 224, 256, 384, 512]

/-- 2.1: an extendable-output function, whose output has any desired length. -/
abbrev XOF := Bits → (d : Nat) → Vector Bool d

/-- 7: the approved hash functions, each with its digest length. -/
def approvedHashes : List ((d : Nat) × (Bits → Vector Bool d)) :=
  [⟨224, SHA3_224⟩, ⟨256, SHA3_256⟩, ⟨384, SHA3_384⟩, ⟨512, SHA3_512⟩]

/-- 7: the approved XOFs, which are not approved as hash functions. -/
def approvedXOFs : List XOF := [SHAKE128, SHAKE256]

/-- 7: `KECCAK-p[b, nr]` is the approved permutation. -/
def PermittedPermutation (b nr : Nat) : Prop := b = 1600 ∧ nr = 24

/-- B: the character of each digit. -/
def Digit.char (d : Digit) : Char :=
  #v['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F'][d]

end Standards.Fips202
