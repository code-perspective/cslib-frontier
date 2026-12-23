import Standards.Rfc9497

/-! The evaluation in A.1.1.1, by the kernel. -/
namespace Standards.Rfc9497.Kernel
open ristretto255 (suite)

private def bytes (x : Nat) : Vector Byte 32 := bytesBE (.ofNat _ x)

theorem example_A111 : (do
    let skS ← suite.DeserializeScalar (bytes 0x5ebcea5ee37023ccb9fc2d2019f9d7737be85591ae8652ffa9ef0f4d37063b0e)
    let A ← suite.DeserializeElement (bytes 0x609a0ae68c15a3cf6903766461307e5c8bb2f95e7e6550e1ffa2dc99e412803c)
    return natOfBytesBE (← suite.SerializeElement (OPRF.BlindEvaluate suite skS A))) =
    some 0x7ec6578ae5120958eb2db1745758ff379e77cb64fe77b0b2d8cc917ea0869c7e := by
  decide +kernel

end Standards.Rfc9497.Kernel
