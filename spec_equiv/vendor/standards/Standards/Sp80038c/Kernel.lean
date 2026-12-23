import Standards.Fips197.Kernel
import Standards.Sp80038c.Lemmas

/-! A vector that the kernel evaluates: Example 1. -/
namespace Standards.Sp80038c
open Fips197

instance : Parameters 4 8 := ⟨by decide, by decide⟩

theorem example1 : generationEncryption (onBits (AES_128 · (bytesBE 0x404142434445464748494a4b4c4d4e4f)))
    (appendixA 4 8) (bitsMsb 0x10111213141516#56) (bitsMsb 0x20212223#32) (bitsMsb 0x0001020304050607#64)
    (by decide +kernel) = (bitsMsb 0x7162015b4dac255d#64).toList := by
  evaluate_aes

end Standards.Sp80038c
