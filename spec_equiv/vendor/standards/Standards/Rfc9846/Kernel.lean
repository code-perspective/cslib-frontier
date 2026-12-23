import Standards.Rfc9846

/-! Constants and examples of the text, evaluated by the kernel. -/
namespace Standards.Rfc9846

theorem HelloRetryRequest.random_eq : random = Fips180.SHA256.bytes (Rfc8032.ascii "HelloRetryRequest") (by decide) := by
  decide +kernel

theorem covered_example : natOfBytesBE (covered Fips180.SHA256.bytes .server (.replicate 32 0x01)) = (
    0x2020202020202020202020202020202020202020202020202020202020202020#256 ++
    0x2020202020202020202020202020202020202020202020202020202020202020#256 ++
    0x544c5320312e332c207365727665722043657274696669636174655665726966#256 ++
    0x79#8 ++
    0x00#8 ++
    0x0101010101010101010101010101010101010101010101010101010101010101#256).toNat := by
  decide +kernel

open Sp800186 in
theorem coordinate_lengths : coordinate_length (.prime P256.p) = 32 ∧ coordinate_length (.prime P384.p) = 48 ∧
    coordinate_length (.prime P521.p) = 66 := by
  decide +kernel

/-- The code points are those of RFC 7919, and the shares have the size of `p`. -/
theorem ffdhe_values : [ffdhe2048, ffdhe3072, ffdhe4096, ffdhe6144, ffdhe8192].map
    (fun G => (G.value.toNat, 8 * G.shareLength)) = Rfc7919.groups.map fun G => (G.value, G.b) := by
  decide +kernel

end Standards.Rfc9846
