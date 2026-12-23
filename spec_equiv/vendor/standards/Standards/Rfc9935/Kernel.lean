import Standards.Rfc9935

/-! Examples, evaluated by the kernel. -/
namespace Standards.Rfc9935
open X690 Pkix

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- C.1.1.1. -/
theorem example_seed :
    (KeyPackage.mk Algorithm.ml_kem_512 (SeedOrExpanded.seed (.ofFn fun i => .ofNat 8 i))
      none none).oneAsymmetricKey >>= encode =
    some (octetsOf 86 0x3054020100300b060960864801650304040104428040000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f) := by
  decide +kernel

end Standards.Rfc9935
