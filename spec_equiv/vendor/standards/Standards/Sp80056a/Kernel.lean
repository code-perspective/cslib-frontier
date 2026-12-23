import Standards.Sp80056a

/-! Cases that the kernel evaluates, so that they do not rest on the compiler. -/
namespace Standards.Sp80056a.Kernel

/-- The examples of 3.2. -/
theorem T_examples : [2, 3, 4, 5].map (fun n => (T n [1, 0, 1, 1]).toList) =
    [[1, 0], [1, 0, 1], [1, 0, 1, 1], [1, 0, 1, 1]] := by decide

/-- 2 has order 131 modulo 263, and `(8, 23)` has order 11 on `y² + x y = x³ + x² + 1` over GF(2^5). -/
def F : FFC := .safe 263
def B : Domain (.binary 5 5) := { a := 1, b := 1, G := (8#5, 23#5), n := 11, h := 2 }

example : (F.DH ⟨9, by decide⟩ 2).map (·.toList) = some [0, 249] ∧ F.DH ⟨9, by decide⟩ 262 = none := by decide +kernel
example : (F.MQV ⟨3, by decide⟩ 32 ⟨7, by decide⟩ 128 4).map (·.toList) = some [0, 46] := by decide +kernel
example : (List.range 263).countP (F.fullValidation · |>.isSome) = 130 := by decide +kernel
example : (ECC.CDH B ⟨6, by decide⟩ B.G).map (·.toList) = some [8] ∧ ECC.CDH B ⟨6, by decide⟩ (0#5, 1#5) = none := by
  decide +kernel
example : ECC.avf B B.G = 4 ∧ ECC.EphemPubKey (K := .binary 5 5) B.G = [8, 23] := by decide +kernel
example : ((FFC.safe Rfc7919.ffdhe2048.p.toNat).extraRandomBits 224 112 (some (zeros _))).map (·.y.val) = some 2 := by
  decide +kernel

end Standards.Sp80056a.Kernel
