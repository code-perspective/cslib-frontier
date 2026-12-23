import Standards.Sec1

/-! Cases that the kernel evaluates, so that they do not rest on the compiler. -/
namespace Standards.Sec1.Kernel

/-- `y² = x³ + x + 3` over GF(17) has 17 points, and `y² + x y = x³ + x² + 1` over GF(2^5) has 22. -/
def E : Domain (.prime 17) := { a := 1, b := 3, G := (2, 8), n := 17, h := 1 }
def B : Domain (.binary 5 5) := { a := 1, b := 1, G := (8#5, 23#5), n := 11, h := 2 }
def H : Hash := ⟨2, 1, 12, fun M _ => #v[.ofNat 8 (natOfBytesBE (1 :: M) % 251)], by decide⟩

example : E.mul 17 E.G = none ∧ B.mul 11 B.G = none := by decide +kernel
example : pointToOctets true (K := .prime 17) E.G = [2, 2] ∧ pointToOctets false (K := .binary 5 5) B.G = [4, 8, 23] := by
  decide +kernel
example : (List.range 17).all fun k => [true, false].all fun c =>
    octetsToPoint E.toCurve (pointToOctets c (E.mul k E.G)) = some (E.mul k E.G) := by decide +kernel
example : (List.range 11).all fun k => [true, false].all fun c =>
    octetsToPoint B.toCurve (pointToOctets c (B.mul k B.G)) = some (B.mul k B.G) := by decide +kernel
example : (bitsToOctets #v[1, 0, 0, 0, 0, 0, 0, 0, 1, 1]).toList = [2, 3] := by decide +kernel
example : (ANSI_X9_63_KDF H [1, 2, 3, 4] 2 [5, 6, 7]).map (·.toList) = some [0xf4, 0x76] := by decide +kernel
example : validatePublicKey B (B.mul 3 B.G).val ∧ ¬validatePublicKey B (some (0, 1)) ∧
    partiallyValidatePublicKey B (some (0, 1)) := by decide +kernel

end Standards.Sec1.Kernel
