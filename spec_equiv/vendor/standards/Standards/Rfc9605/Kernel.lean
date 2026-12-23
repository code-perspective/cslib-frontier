import Standards.Fips197.Kernel
import Standards.Rfc9605

/-! Vectors that the kernel evaluates: the first of C.2, and the key and salt of the fourth of C.3. -/
namespace Standards.Rfc9605.Kernel
open Fips197

theorem aead : Compound.Decrypt AES_128 Fips180.SHA256.bytes 10 (.ofFn fun i => .ofNat 8 i)
    (.ofFn fun i => .ofNat 8 (16 + i)) (Rfc8032.ascii "IETF SFrame WG")
    (bytesBE (n := 31) 0x6339af04ada1d064688a442b8dc69d5b6bfa40f4bef0583e8081069cc60705) =
    some (Rfc8032.ascii "draft-ietf-sframe-enc") := by evaluate_aes

theorem derived :
    derive_key_salt AES_128_GCM_SHA256_128 0x123 ⟨bytesBE (n := 16) 0x000102030405060708090a0b0c0d0e0f, by simp⟩ =
    (bytesBE 0xd34f547f4ca4f9a7447006fe7fcbf768, bytesBE 0x75234edefe07819026751816) := by decide +kernel

end Standards.Rfc9605.Kernel
