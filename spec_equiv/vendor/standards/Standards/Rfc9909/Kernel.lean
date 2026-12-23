import Standards.Rfc9909

/-! Examples, evaluated by the kernel. -/
namespace Standards.Rfc9909
open X690 Pkix

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- C.1. -/
theorem example_key : encode (PublicKey.mk (Algorithm.pure .sha2_128s)
      (octetsOf 32 0x2b8109ec777caa4e1f024ccfcf9497d99180509280f4256af2b07af80289b494)).subjectPublicKeyInfo =
    some (octetsOf 50 0x3030300b06096086480165030403140321002b8109ec777caa4e1f024ccfcf9497d99180509280f4256af2b07af80289b494) := by
  decide +kernel

end Standards.Rfc9909
