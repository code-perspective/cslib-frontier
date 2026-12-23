import Standards.Fips197

/-! # FIPS 197: requirements that no algorithm states -/
namespace Standards.Fips197

/-- 6.1: the values of `Nk` that an implementation supports. -/
def PermittedSupport (supported : List Nat) : Prop := ∃ Nk ∈ [4, 6, 8], Nk ∈ supported

end Standards.Fips197
