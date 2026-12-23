import Standards.Fips197.Lemmas

/-! Vectors that the kernel evaluates: Appendix B, and the first of the files ECBMMT192 and ECBMMT256. -/
namespace Standards.Fips197

/-- Replaces the S-box and the product by their tables and shifts, and evaluates. -/
scoped macro "evaluate_aes" : tactic => `(tactic| (
  delta AES_128 AES_192 AES_256 CIPHER KEYEXPANSION SUBBYTES SUBWORD MIXCOLUMNS mulWord
  simp only [SBOX_eq, mul_eq_multiple]
  decide +kernel))

theorem appendixB : AES_128 (bytesBE 0x3243f6a8885a308d313198a2e0370734) (bytesBE 0x2b7e151628aed2a6abf7158809cf4f3c)
    = bytesBE 0x3925841d02dc09fbdc118597196a0b32 := by evaluate_aes

theorem mmt192 : AES_192 (bytesBE 0x60bcdb9416bac08d7fd0d780353740a5)
    (bytesBE 0x61396c530cc1749a5bab6fbcf906fe672d0c4ab201af4554) = bytesBE 0x24f40c4eecd9c49825000fcb4972647a := by
  evaluate_aes

theorem mmt256 : AES_256 (bytesBE 0xccc62c6b0a09a671d64456818db29a4d)
    (bytesBE 0xcc22da787f375711c76302bef0979d8eddf842829c2b99ef3dd04e23e54cc24b)
    = bytesBE 0xdf8634ca02b13a125b786e1dce90658b := by evaluate_aes

end Standards.Fips197
