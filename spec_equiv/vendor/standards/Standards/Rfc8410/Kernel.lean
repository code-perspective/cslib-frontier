import Standards.Rfc8410

/-! Examples, evaluated by the kernel. -/
namespace Standards.Rfc8410
open X690 Pkix

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- The second private key in 10.3. -/
theorem example_key : (KeyPackage.mk Algorithm.Ed25519
      (octetsOf 32 0xD4EE72DBF913584AD5B6D8F1F769F8AD3AFE7C28CBF1D4FBE097A88F44755842)
      (some ⟨[⟨[1, 2, 840, 113549, 1, 9, 9, 20],
        ⟨[.string ⟨12, by decide⟩ (Rfc8032.ascii "Curdle Chairs")], by decide +kernel⟩⟩], by decide +kernel⟩)
      (some (octetsOf 32 0x19BF44096984CDFE8541BAC167DC3B96C85086AA30B6B6CB0C5C38AD703166E1))).oneAsymmetricKey >>= encode =
    some (octetsOf 116 0x3072020101300506032b657004220420d4ee72dbf913584ad5b6d8f1f769f8ad3afe7c28cbf1d4fbe097a88f44755842a01f301d060a2a864886f70d01090914310f0c0d437572646c652043686169727381210019bf44096984cdfe8541bac167dc3b96c85086aa30b6b6cb0c5c38ad703166e1) := by
  decide +kernel

end Standards.Rfc8410
