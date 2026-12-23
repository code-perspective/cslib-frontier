import Standards.Rfc9001

/-! Values of the text, checked by the kernel. -/
namespace Standards.Rfc9001.Kernel

/-- 5.8: the key and the nonce are derived from the secret. -/
theorem retry_derived : (key initialSuite retrySecret).toList = retryKey ∧
    (iv initialSuite retrySecret).toList = retryNonce := by decide +kernel

open Rfc9846 in
/-- A.1: the printed values. The first byte of each is zero. -/
theorem labels : [hkdfLabel (label "client in") empty 32, hkdfLabel (label "server in") empty 32,
    hkdfLabel (label "quic key") empty 16, hkdfLabel (label "quic iv") empty 12, hkdfLabel (label "quic hp") empty 16].map
      (fun l => (l.encode.length, natOfBytesBE l.encode)) =
    [(19, 0x00200f746c73313320636c69656e7420696e00), (19, 0x00200f746c7331332073657276657220696e00),
      (18, 0x00100e746c7331332071756963206b657900), (17, 0x000c0d746c733133207175696320697600),
      (17, 0x00100d746c733133207175696320687000)] := by decide +kernel

/-- A.1. -/
theorem initial : initial_secret ⟨bytesBE (n := 8) 0x8394c8f03e515708, by simp⟩ =
    bytesBE (n := 32) 0x7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44 := by decide +kernel

/-- A.3 of RFC 9000. -/
theorem decode : DecodePacketNumber (0xa82f30ea + 1) 0x9b32 16 = 0xa82f9b32 := by decide +kernel

end Standards.Rfc9001.Kernel
