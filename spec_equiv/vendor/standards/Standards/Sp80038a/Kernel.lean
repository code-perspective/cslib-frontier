import Standards.Fips197.Kernel
import Standards.Sp80038a

/-! Vectors that the kernel evaluates: the first two blocks or segments of examples in Appendix F. -/
namespace Standards.Sp80038a
open Fips197

/-- AES-128 under the key of the examples. -/
private def AES : Block 128 → Block 128 := onBits (n := 16) (AES_128 · (bytesBE 0x2b7e151628aed2a6abf7158809cf4f3c))

private def IV : Block 128 := bitsMsb 0x000102030405060708090a0b0c0d0e0f

private def P₁ : Block 128 := bitsMsb 0x6bc1bee22e409f96e93d7e117393172a

private def P₂ : Block 128 := bitsMsb 0xae2d8a571e03ac9c9eb76fac45af8e51

theorem f11 : ECB_Encryption AES #v[P₁, P₂] =
    #v[bitsMsb 0x3ad77bb40d7a3660a89ecaf32466ef97, bitsMsb 0xf5d3d58503b9699de785895a96fdbaaf] := by
  delta AES; evaluate_aes

theorem f21 : CBC_Encryption AES IV #v[P₁, P₂] =
    #v[bitsMsb 0x7649abac8119b246cee98e9b12e9197d, bitsMsb 0x5086cb9b507219ee95db113a917678b2] := by
  delta AES; evaluate_aes

theorem f37 : CFB_Encryption AES IV #v[bitsMsb 0x6b#8, bitsMsb 0xc1#8] = #v[bitsMsb 0x3b#8, bitsMsb 0x79#8] := by
  delta AES; evaluate_aes

theorem f41 : (OFB_Encryption (n := 2) AES IV ⟨#v[P₁], P₂, by decide⟩).toBits =
    bitsMsb 0x3b3fd92eb72dad20333449f8e83cfb4a7789508d16918f03f53c52dac54ed825 := by
  delta AES; evaluate_aes

theorem f51 : (CTR_Encryption AES (counters (incrementLSB 128 ·) (bitsMsb 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff) 2)
    ⟨#v[P₁], P₂, by decide⟩).toBits = bitsMsb 0x874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff := by
  delta AES; evaluate_aes

end Standards.Sp80038a
