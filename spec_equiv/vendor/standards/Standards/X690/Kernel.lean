import Standards.X690

/-! Examples, evaluated by the kernel. -/
namespace Standards.X690

private def octetsOf (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)

/-- The examples in 8.1.3.4, 8.1.3.5, 8.2.2, 8.6.4.2, 8.8.2, 8.9.3, 8.14.4 and 8.19.5. -/
theorem examples : lengthOctets 38 = some [0b00100110] ∧ lengthOctets 201 = some [0b10000001, 0b11001001] ∧
    [Value.boolean true, .bitString (bitsMsb 0x0A3B5F291CD#44), .null,
      .sequence [.string ⟨22, by decide⟩ (octetsOf 5 0x536D697468), .boolean true],
      .string ⟨26, by decide⟩ (octetsOf 5 0x4A6F6E6573), .implicit 2 (.string ⟨26, by decide⟩ (octetsOf 5 0x4A6F6E6573)),
      .oid [2, 999, 3]].map Value.encode =
    [(octetsOf 3 0x0101FF).toList, octetsOf 9 0x0307040A3B5F291CD0, octetsOf 2 0x0500,
      octetsOf 12 0x300A1605536D6974680101FF, octetsOf 7 0x1A054A6F6E6573, octetsOf 7 0x82054A6F6E6573,
      octetsOf 5 0x0603883703].map some := by
  decide +kernel

end Standards.X690
