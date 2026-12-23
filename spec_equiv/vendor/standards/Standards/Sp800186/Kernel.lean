import Standards.Sp800186

/-! Cases that the kernel evaluates, so that they do not rest on the compiler. -/
namespace Standards.Sp800186.Kernel

example : partialValidation P256.toCurve (Point.val (some P256.G)) ∧
    partialValidation B233.toCurve (Point.val (some B233.G)) := by decide +kernel
example : decompressPrime P256.weierstrass (compressPrime P256.G) = some (some P256.G) := by decide +kernel
example : Curve448.toE448 Curve448.G = E448.G ∧ Edwards448.toE448 Edwards448.G = E448.G := by decide +kernel
example : (P256.reduce ⟨P256.p ^ 2 - 1, by decide +kernel⟩).val = P256.p - 1 := by decide +kernel
example : Koblitz.V 1 163 = -4845466632539410776804317 := by decide +kernel
/-- The example of G.3.1. -/
example : (NormalBasis.mk (m := 7) 4 12).mul #v[1, 0, 1, 0, 1, 1, 1] #v[1, 1, 0, 0, 0, 0, 1] = #v[1, 0, 1, 1, 0, 0, 1] := by
  decide +kernel

end Standards.Sp800186.Kernel
