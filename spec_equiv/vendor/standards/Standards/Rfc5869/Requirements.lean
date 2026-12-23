import Standards.Rfc5869

/-! # RFC 5869: requirements that no algorithm states -/
namespace Standards.Rfc5869

/-- 2: HKDF, step 1 and then step 2. -/
def HKDF (Hash : Hash) (salt : Bytes := .replicate Hash.L 0) (IKM : Bytes) (info : Bytes := []) (L : Nat)
    (hL : L ≤ 255 * Hash.L := by bound)
    (h : salt.length < Hash.max ∧ Hash.B + IKM.length < Hash.max ∧ Hash.B + Hash.L + info.length + 1 < Hash.max :=
      by bound) : Vector Byte L :=
  HKDF_Expand Hash (HKDF_Extract Hash salt IKM) info L

/-- 3.1: the ideal length of a salt. -/
def RecommendedSaltLength (Hash : Hash) (salt : Bytes) : Prop := salt.length = Hash.L

/-- 3.1: a salt is provided if the application can obtain one. -/
def RecommendedSalt (obtainable : Bool) (salt : Option Bytes) : Prop := obtainable → salt ≠ none

/-- 3.3: the steps that an application runs. Step 1 is not skipped where `IKM` is a Diffie-Hellman value, and step 2
is not skipped. -/
def RecommendedSteps (diffieHellman extract expand : Bool) : Prop := (diffieHellman → extract) ∧ expand

end Standards.Rfc5869
