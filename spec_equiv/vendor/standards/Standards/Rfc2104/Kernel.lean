import Standards.Fips180.Fast
import Standards.Rfc2104

/-! Test cases 2 and 6 of RFC 4231, evaluated by the kernel through the twin of SHA-256. -/
namespace Standards.Rfc2104.Kernel
open Fips180

theorem short_key : ∃ h, natOfBytesBE (HMAC SHA256.bytes (bytesBE (n := 4) 0x4a656665)
    (bytesBE (n := 28) 0x7768617420646f2079612077616e7420666f72206e6f7468696e673f) h) =
    0x5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843 := by
  rw [Fast.SHA256.bytes_eq]; decide +kernel

theorem long_key : ∃ h, natOfBytesBE (HMAC SHA256.bytes (.replicate 131 0xaa) (bytesBE (n := 54)
    0x54657374205573696e67204c6172676572205468616e20426c6f636b2d53697a65204b6579202d2048617368204b6579204669727374) h) =
    0x60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54 := by
  rw [Fast.SHA256.bytes_eq]; decide +kernel

end Standards.Rfc2104.Kernel
