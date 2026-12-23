import Standards.Rfc8018

/-! The first vector of RFC 6070, evaluated by the kernel. -/
namespace Standards.Rfc8018
open Fips180

private def ascii (s : String) : Bytes := s.toList.map (.ofNat 8 ·.toNat)

theorem example_SHA1 : PBKDF2 (HMAC.PRF SHA1.bytes) (ascii "password") (ascii "salt") ⟨1, by decide⟩ ⟨20, by decide⟩ =
    some (bytesBE 0x0c60c80f961f0e71f3a9b524af6012062fe037a6) := by
  decide +kernel

end Standards.Rfc8018
