import Standards.Rfc9496

/-! The encodings of the generators and the first vectors of A.3 and B.3, checked by the kernel. -/
namespace Standards.Rfc9496.Kernel

theorem ristretto255_generator : ristretto255.Encode ristretto255.generator =
    bytesBE 0xe2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76 := by decide +kernel

theorem decaf448_generator : decaf448.Encode decaf448.generator =
    bytesBE 0x6666666666666666666666666666666666666666666666666666666633333333333333333333333333333333333333333333333333333333 := by
  decide +kernel

theorem ristretto255_derive : ristretto255.Encode (ristretto255.Derive (bytesBE (n := 64)
      0x5d1be09e3d0c82fc538112490e35701979d99e06ca3e2b5b54bffe8b4dc772c14d98b696a1bbfb5ca32c436cc61c16563790306c79eaca7705668b47dffe5bb6)) =
    bytesBE 0x3066f82a1a747d45120d1740f14358531a8f04bbffe6a819f86dfe50f44a0a46 := by decide +kernel

theorem decaf448_derive : decaf448.Encode (decaf448.Derive (bytesBE (n := 112)
      0xcbb8c991fd2f0b7e1913462d6463e4fd2ce4ccdd28274dc2ca1f4165d5ee6cdccea57be3416e166fd06718a31af45a2f8e987e301be59ae6673e963001dbbda80df47014a21a26d6c7eb4ebe0312aa6fffb8d1b26bc62ca40ed51f8057a635a02c2b8c83f48fa6a2d70f58a1185902c0)) =
    bytesBE 0x0c709c9607dbb01c94513358745b7c23953d03b33e39c7234e268d1d6e24f34014ccbc2216b965dd231d5327e591dc3c0e8844ccfd568848 := by
  decide +kernel

end Standards.Rfc9496.Kernel
