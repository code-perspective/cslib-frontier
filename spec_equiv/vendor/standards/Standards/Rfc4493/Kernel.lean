import Standards.Fips197.Kernel
import Standards.Rfc4493

/-! Vectors that the kernel evaluates: Examples 1 and 3 of section 4. -/
namespace Standards.Rfc4493
open Fips197

theorem example1 : AES_CMAC (bytesBE 0x2b7e151628aed2a6abf7158809cf4f3c) #v[] =
    bytesBE 0xbb1d6929e95937287fa37d129b756746 := by
  delta AES_CMAC Generate_Subkey Rfc4493.AES_128
  evaluate_aes

theorem example3 : AES_CMAC (bytesBE 0x2b7e151628aed2a6abf7158809cf4f3c) (bytesBE (n := 40)
    0x6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411) =
    bytesBE 0xdfa66747de9ae63030ca32611497c827 := by
  delta AES_CMAC Generate_Subkey Rfc4493.AES_128
  evaluate_aes

end Standards.Rfc4493
