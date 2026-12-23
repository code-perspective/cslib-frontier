import Standards.Fips203.Kernel
import Standards.Rfc10024

/-! A run of ML-KEM-768, evaluated by the kernel. -/
namespace Standards.Rfc10024
open Fips203 Fips203.Kernel

/-- The first known answer for ML-KEM-768 in `vectors/Fips203/kat`. -/
theorem mlkem768 : @Known ML_KEM_768
    (hex 0x6dbbc4375136df3b07f7c70e639e223e177e7fd53b161b3f4d57791794f12624)
    (hex 0xf696484048ec21f96cf50a56d0759c448f3779752f0383d37449690694cf7a68)
    (hex 0x20a7b7e10f70496cc38220b944def699bf14d14e55cf4c90a12c1b33fc80ffff)
    (hex 0xb408d5d115713f0a93047dbbea832e4340787686d59a9a2d106bd662ba0aa035)
    (hex 0x6ff694a73b6701f2a7408773f9909118ef52e1c89285b2cde465a0b04980120a)
    (hex 0x8ba9d8e8e0ecf99c9ef71573644f18dfb56029a6bce2de62252ea430912919de) :=
  @known ML_KEM_768 _ _ _ _ _ _ (by decide +kernel)

end Standards.Rfc10024
