import Standards.Fips197.Kernel
import Standards.Sp800227

/-! A vector that the kernel evaluates: the first tag in NIST's ACVP file on key confirmation. -/
namespace Standards.Sp800227
open Fips197

theorem Kernel.tag : (Tagging.MacTag ⟨AES_256_CMAC, 64, by decide⟩
    (bitsMsb 0xb8d32986be1bc69fc31a7c882f4df12db488e1072ec8b93f84e8964e5ff5bc02)
    (bitsMsb 0x4b435f325f55f61fb01f0871feb0c6a45ab2457165f0b82b8640e63feba6ad4a73ca679d0116#304)).run =
    some (some (bitsMsb 0x220c5390568feae9)) := by
  delta Tagging.MacTag AES_256_CMAC CMAC CIPH
  evaluate_aes

end Standards.Sp800227
