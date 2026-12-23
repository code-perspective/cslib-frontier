import Standards.Fips203

/-! # FIPS 203: requirements that no algorithm states -/
namespace Standards.Fips203

/-- 3.3: the strength that the random bit generator supports, against the strength that Table 2 requires. -/
def PermittedGenerator (supported strength : Nat) : Prop := supported ≥ strength

/-- 7: the parameter sets with which the three algorithms are invoked. -/
def PermittedParameterSet (P : ParameterSet) : Prop := P = ML_KEM_512 ∨ P = ML_KEM_768 ∨ P = ML_KEM_1024

/-- 8: the security category that is claimed. -/
def ML_KEM_512.category : Nat := 1
def ML_KEM_768.category : Nat := 3
def ML_KEM_1024.category : Nat := 5

/-- 8: the parameter set that is recommended as the default. -/
@[reducible] def recommendedDefault : ParameterSet := ML_KEM_768

/-- B: no limit is set on the iterations of SampleNTT. -/
def RecommendedLimit (iterations : Option Nat) : Prop := iterations = none

/-- B, Table 4: the limits that an implementation may set on the iterations of SampleNTT. -/
def PermittedLimit (iterations : Nat) : Prop := ¬iterations < 280

end Standards.Fips203
