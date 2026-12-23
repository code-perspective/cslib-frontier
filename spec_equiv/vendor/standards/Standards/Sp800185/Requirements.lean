import Standards.Sp800185

/-! # SP 800-185: requirements that no algorithm states -/
namespace Standards.Sp800185
set_option exponentiation.threshold 2040

/-- 3.2: the input strings and output lengths that an implementation for whole bytes takes. The others are an error. -/
def WholeBytes (inputs : List Bits) (L : Nat) : Prop := (∀ X ∈ inputs, X.length % 8 = 0) ∧ L % 8 = 0

/-- 3.4: the function names that the text defines, and the empty name of 3.5. -/
def RecommendedName (N : Bits) : Prop := N ∈ [[], ascii "KMAC", ascii "TupleHash", ascii "ParallelHash"]

/-- 7.2: an implementation `g` of `f` may limit its inputs, and refuses those that it cannot process. -/
def PermittedImplementation {α β : Type} (f : α → β) (g : α → Option β) : Prop :=
  ∀ x, g x = some (f x) ∨ g x = none

/-- Table 1: the settings of KMAC that are equivalent to other MAC algorithms. -/
def Equivalent.AES_CMAC (K text S : Bits) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :=
  KMAC128 K text 128 S
def Equivalent.HMAC_SHA256 (K text S : Bits) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :=
  KMAC256 K text 256 S
def Equivalent.HMAC_SHA512 (K text S : Bits) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :=
  KMAC256 K text 512 S

end Standards.Sp800185
