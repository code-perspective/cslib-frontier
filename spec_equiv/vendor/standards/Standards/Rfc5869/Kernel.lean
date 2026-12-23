import Standards.Fips180.Fast
import Standards.Rfc5869

/-! Two test cases of appendix A, evaluated by the kernel through the twins of SHA-256 and SHA-1. -/
namespace Standards.Rfc5869.Kernel
open Fips180

theorem case1 :
    let PRK : Bytes := bytesBE (n := 32) 0x077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5
    (∃ h, (HKDF_Extract SHA256.bytes (bytesBE (n := 13) 0x000102030405060708090a0b0c) (.replicate 22 0x0b) h).toList = PRK) ∧
    ∃ hL h, HKDF_Expand SHA256.bytes PRK (bytesBE (n := 10) 0xf0f1f2f3f4f5f6f7f8f9) 42 hL h =
      bytesBE 0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865 := by
  rw [Fast.SHA256.bytes_eq]; decide +kernel

theorem case7 :
    let PRK : Bytes := bytesBE (n := 20) 0x2adccada18779e7c2077ad2eb19d3f3e731385dd
    (∃ h, (HKDF_Extract SHA1.bytes (IKM := .replicate 22 0x0c) (h := h)).toList = PRK) ∧
    ∃ hL h, HKDF_Expand SHA1.bytes PRK [] 42 hL h =
      bytesBE 0x2c91117204d745f3500d636a62f64f0ab3bae548aa53d423b0d1f27ebba6f5e5673a081d70cce7acfc48 := by
  rw [Fast.SHA1.bytes_eq]; decide +kernel

end Standards.Rfc5869.Kernel
