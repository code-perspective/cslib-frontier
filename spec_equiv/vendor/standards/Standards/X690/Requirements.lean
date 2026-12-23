import Standards.X690

/-! # X.690: requirements that no algorithm states

The characters are those of ISO 646: `0x30` to `0x39` are the digits, `0x2e` is "." and `0x5a` is "Z". -/
namespace Standards.X690

/-- 11.7.2, 11.7.5, 11.8.2, 11.8.3: a date of `ℓ` digits and a time of six, where midnight is not 240000. -/
def PermittedSeconds (ℓ : Nat) (x : Bytes) : Prop :=
  x.length = ℓ + 6 ∧ (∀ c ∈ x, 0x30 ≤ c ∧ c ≤ 0x39) ∧ x.drop ℓ ≠ [0x32, 0x34, 0x30, 0x30, 0x30, 0x30]

/-- 11.7.3, 11.7.4: nothing, or the point and digits that do not end with a zero. -/
def PermittedFraction : Bytes → Prop
  | [] => True
  | point :: digits => point = 0x2e ∧ (∀ c ∈ digits, 0x30 ≤ c ∧ c ≤ 0x39) ∧ digits.getLast? ∉ [none, some 0x30]

/-- 11.7.1: the contents octets of a GeneralizedTime. -/
def PermittedGeneralizedTime (x : Bytes) : Prop :=
  x.getLast? = some 0x5a ∧ PermittedSeconds 8 (x.dropLast.take 14) ∧ PermittedFraction (x.dropLast.drop 14)

/-- 11.8.1: the contents octets of a UTCTime. -/
def PermittedUTCTime (x : Bytes) : Prop := x.getLast? = some 0x5a ∧ PermittedSeconds 6 x.dropLast

end Standards.X690
