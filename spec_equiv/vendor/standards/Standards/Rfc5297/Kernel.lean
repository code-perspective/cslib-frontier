import Standards.Fips197.Kernel
import Standards.Rfc5297.Lemmas

/-! A vector that the kernel evaluates: A.1. -/
namespace Standards.Rfc5297
open Fips197 Figures

private abbrev K : Key 4 := bitsMsb 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff#256
private abbrev AD : Bits := bitsMsb 0x101112131415161718191a1b1c1d1e1f2021222324252627#192
private abbrev P : Bits := bitsMsb 0x112233445566778899aabbccddee#112

private theorem CMAC_zero : AES_CMAC (K1 K) zero = bitsMsb 0x0e04dfafc1efbf040140582859bf073a := by
  delta AES_CMAC E; evaluate_aes

private theorem CMAC_ad : AES_CMAC (K1 K) AD = bitsMsb 0xf1f922b7f5193ce64ff80cb47d93f23b := by
  delta AES_CMAC E; evaluate_aes

private theorem CMAC_final : S2V (K1 K) (#v[AD].push P) = bitsMsb 0x85632d07c6e8f37f950acd320a2ecc93 := by
  rw [S2V_push, dif_no (by simp), S2V_short,
    show chain (K1 K) _ = dbl (AES_CMAC (K1 K) zero) ^^^ AES_CMAC (K1 K) AD from rfl, CMAC_zero, CMAC_ad]
  delta AES_CMAC E; evaluate_aes

theorem A_1 : (SIV_ENCRYPT (Nk := 4) (bitsMsb 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff#256)
    (bitsMsb 0x112233445566778899aabbccddee#112) #v[bitsMsb 0x101112131415161718191a1b1c1d1e1f2021222324252627#192]).toList
    = bitsMsb 0x85632d07c6e8f37f950acd320a2ecc9340c02b9690c4dc04daef7f6afe5c#240 := by
  rw [SIV_ENCRYPT_eq, SIV_encrypt, CMAC_final, Vector.toList_append, ← xor_stream (m := 1) (h := by simp)]
  delta E; evaluate_aes

end Standards.Rfc5297
