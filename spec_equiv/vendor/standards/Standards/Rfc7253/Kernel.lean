import Standards.Fips197.Kernel
import Standards.Rfc7253.Lemmas

/-! A vector that the kernel evaluates: the second sample result. -/
namespace Standards.Rfc7253
open Fips197

theorem sample : (OCB_ENCRYPT (AES 4 128) (bitsMsb 0x000102030405060708090A0B0C0D0E0F#128)
    (bitsMsb 0xBBAA99887766554433221101#96) (bitsMsb 0x0001020304050607#64) (bitsMsb 0x0001020304050607#64)
    (by simp)).toList = bitsMsb 0x6820B3657B6F615A5725BDA0D3B4EB3A257C9AF1F8F03009#192 := by
  delta OCB_ENCRYPT HASH Offset_0 Ktop keyDependent; dsimp only; evaluate_aes

end Standards.Rfc7253
