import Standards.Sp80038g.Lemmas

/-! Vectors that the kernel evaluates: the examples of 4.2, and parameters that meet the requirements. -/
namespace Standards.Sp80038g

theorem examples : 21 / 10 = 2 ∧ 4 / 1 = 4 ∧ ceilDiv 21 10 = 3 ∧ ceilDiv 4 1 = 4 ∧
    (between 2 5).map (·.val) = [2, 3, 4, 5] ∧ -3 mod 7 = 4 ∧ 13 mod 7 = 6 ∧ zeros 8 = #v[0, 0, 0, 0, 0, 0, 0, 0] ∧
    ([0, 0, 1] ++ [1, 0, 1, 1] : Bits) = [0, 0, 1, 1, 0, 1, 1] ∧
    #v[3, 1] ++ #v[31, 8, 10] = #v[3, 1, 31, 8, 10] ∧
    #v[1, 0, 0, 1, 1] ^^^ #v[1, 0, 1, 0, 1] = (#v[0, 0, 1, 1, 0] : Vector Bool 5) ∧ len([0, 1, 0]) = 3 ∧
    BYTELEN #v[1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0] = 2 ∧
    Sp80038a.term #v[7, 9, 8, 1, 3, 7] 2 = 9 ∧ #v[7, 9, 8, 1, 3, 7]⟦3‥5⟧ = #v[8, 1, 3] ∧
    @STR 12 ⟨by decide⟩ 4 559 (by decide) = #v[0, 3, 10, 7] ∧ [1]^1 = #v[0, 0, 0, 0, 0, 0, 0, 1] ∧
    NUM_radix (radix := 5) #v[0, 0, 0, 1, 1, 0, 1, 0] = 755 ∧ NUM #v[1, 0, 0, 0, 0, 0, 0, 0] = 128 ∧
    REV (radix := 10) #v[1, 3, 5, 7, 9] = #v[9, 7, 5, 3, 1] ∧
    REVB ([1]^1 ++ [2]^1 ++ [3]^1) = [3]^1 ++ [2]^1 ++ [1]^1 := by decide +kernel

theorem FF1.widest : Parameters 2 7 (2 ^ 32 - 1) := ⟨by decide, by decide, by decide⟩

theorem FF3.widest : Parameters 2 7 192 := ⟨by decide, by decide, by decide +kernel⟩

end Standards.Sp80038g
