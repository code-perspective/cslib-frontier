import Standards.Fips197.Kernel
import Standards.Rfc8645.Lemmas
import Standards.Sp80038d.Kernel

/-! From the example of GCM-ACPKM with AES-128 in A.2.1, evaluated by the kernel: `K^2` and `S`. Also examples that meet
the conditions of the modes. -/
namespace Standards.Rfc8645.Kernel
open Fips197

instance : KeySize 128 := ⟨by decide⟩

def AES : Cipher 128 128 := fun K => onBits (n := 16) (AES_128 · (bytesOfBitsMsb K))

theorem acpkm : ACPKM AES (zeros 128) = bitsMsb 0x151a9fb0b6acc5976afb5031d1dec841#128 := by
  delta AES; evaluate_aes

theorem ghash : GHASH ((bitsMsb 0x112233000000000000000000000000000388dace60b6a392f328c2b971b2fe78#256).toList ++
      bitsMsb 0xf795aaab494b5923f7fd89ff948bc1e0d6b31246e9ce9ff13ab3427ee89196ad#256 ++
      bitsMsb 0x00000000000000180000000000000180#128) (bitsMsb 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128) (by simp) =
    bitsMsb 0xe8ede9949add5530b0f44ef500fc3e3c#128 := by
  rw [GHASH_eq _ _ (by simp), ← Sp80038d.bitsLsb_value (Sp80038d.GHASH ..), Sp80038d.value_GHASH]
  decide +kernel

/-- The parameters and lengths of A.2.1 and A.2.2 meet the conditions of their modes. -/
theorem parameters : CTR_ACPKM.Valid 128 64 256 896 ∧ GCM_ACPKM.Valid 128 32 128 256 384 24 ∧
    CTR_ACPKM_Master.Valid 128 256 64 256 512 896 ∧ GCM_ACPKM_Master.Valid 128 192 32 128 256 384 640 24 ∧
    CBC_ACPKM_Master.Valid 128 256 256 512 7 ∧ CFB_ACPKM_Master.Valid 128 256 256 512 832 ∧
    OMAC_ACPKM_Master.Valid 128 256 256 768 640 := by decide +kernel

/-- The inverse cipher of AES is a decryption function, as the theorem on CBC assumes. -/
theorem inverse (K X) : onBits (n := 16) (INVAES_128 · (bytesOfBitsMsb K)) (AES K X) = X := by
  unfold AES; exact onBits_onBits (n := 16) (by exact fun x => (INVAES_AES x).1 _) X

/-- A cipher for which `K^1_1` is the first subkey of CMAC, as the theorem on OMAC assumes. -/
theorem subkey :
    let E : Cipher 128 128 := fun _ _ => zeros 128
    let key := masterKeys E (zeros 128) 256 (128 + 128) 0
    LSB 128 key = (Sp80038b.SUBK (E (MSB 128 key))).1 := by
  have : OMAC.BlockSize 128 := ⟨by decide⟩
  decide +kernel

end Standards.Rfc8645.Kernel
