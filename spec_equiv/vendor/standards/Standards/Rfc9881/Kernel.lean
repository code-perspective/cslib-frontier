import Standards.Rfc9881

/-! Examples, evaluated by the kernel. -/
namespace Standards.Rfc9881
open X690 Pkix

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- C.1.1.1. -/
theorem example_seed :
    (KeyPackage.mk Algorithm.ml_dsa_44 (SeedOrExpanded.seed (.ofFn fun i => .ofNat 8 i))
      none none).oneAsymmetricKey >>= encode =
    some (octetsOf 54 0x3034020100300b060960864801650304031104228020000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) := by
  decide +kernel

end Standards.Rfc9881
