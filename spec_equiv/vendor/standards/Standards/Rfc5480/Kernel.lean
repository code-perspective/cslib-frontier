import Standards.Rfc5480

/-! Examples, evaluated by the kernel. -/
namespace Standards.Rfc5480

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- The base point of secp256r1 as a key, in both forms. -/
theorem example_point : ∀ key ∈ [0x03 :: (octetsOf 32 Sp800186.P256.G.1.val).toList,
      0x04 :: (octetsOf 32 Sp800186.P256.G.1.val ++ octetsOf 32 Sp800186.P256.G.2.val).toList],
    ((publicKey ⟨⟨id_ecPublicKey, some (.oid secp256r1)⟩, bitsOfBytesMsb key⟩ >>= PublicKey.point).bind (·.2.2.val)) =
      some (Sp800186.P256.G.1.val, Sp800186.P256.G.2.val) := by
  decide +kernel

end Standards.Rfc5480
