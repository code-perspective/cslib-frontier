import Standards.Fips197.Kernel
import Standards.Sp80038b

/-! Vectors that the kernel evaluates: NIST's first two examples. -/
namespace Standards.Sp80038b
open Fips197

private def AES : Sp80038a.Block 128 → Sp80038a.Block 128 :=
  onBits (n := 16) (AES_128 · (bytesBE 0x2b7e151628aed2a6abf7158809cf4f3c))

theorem example1 : CMAC AES [] 128 = bitsMsb 0xbb1d6929e95937287fa37d129b756746 := by delta AES; evaluate_aes

theorem example2 : CMAC AES (bitsMsb 0x6bc1bee22e409f96e93d7e117393172a#128) 128 =
    bitsMsb 0x070a16b46b4d4144f79bdd9dd04a287c := by delta AES; evaluate_aes

end Standards.Sp80038b
