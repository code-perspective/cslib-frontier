import Standards.Fips180

/-! Two digests of “abc” from RFC 6234, evaluated by the kernel. The theorems on the initial values of SHA-512/224 and
SHA-512/256 evaluate SHA-512 in the same way. -/
namespace Standards.Fips180

theorem SHA1_abc : natOfBytesBE (SHA1.bytes [0x61, 0x62, 0x63]) =
    0xa9993e364706816aba3e25717850c26c9cd0d89d := by
  decide +kernel

theorem SHA256_abc : natOfBytesBE (SHA256.bytes [0x61, 0x62, 0x63]) =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

end Standards.Fips180
