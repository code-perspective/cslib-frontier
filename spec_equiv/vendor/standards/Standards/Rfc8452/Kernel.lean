import Standards.Fips197.Kernel
import Standards.Rfc8452.Lemmas

/-! Vectors that the kernel evaluates: the examples of 7 and 8. -/
namespace Standards.Rfc8452
open Fips197

theorem field_examples :
    let a := element (bytesBE 0x66e94bd4ef8a2c3b884cfa59ca342b2e)
    let b := element (bytesBE 0xff000000000000000000000000000000)
    string x_128 = bytesBE 0x01000000000000000000000000000492 ∧
    string (a ^^^ b) = bytesBE 0x99e94bd4ef8a2c3b884cfa59ca342b2e ∧
    string (mul a b) = bytesBE 0x37856175e9dc9df26ebc6d6171aa0ae9 ∧
    string (dot a b) = bytesBE 0xebe563401e7e91ea3ad6426b8140c394 := by decide +kernel

theorem worked_example : (encrypt (bytesBE (n := 16) 0xee8e1ed9ff2540ae8f2ba9f50bc2f27c) (bytesBE 0x752abad3e0afb5f434dc4310)
    (bytesBE (n := 11) 0x48656c6c6f20776f726c64) (bytesBE (n := 7) 0x6578616d706c65)).toList =
    (bytesBE (n := 27) 0x5d349ead175ef6b1def6fd4fbcdeb7e4793f4a1d7e4faa70100af1).toList := by
  simp only [encrypt, ← AES_CTR_eq, ← derive_keys_eq, Vector.toList_append, toList_AES_CTR]
  delta tag Pseudocode.derive_keys AES; evaluate_aes

end Standards.Rfc8452
