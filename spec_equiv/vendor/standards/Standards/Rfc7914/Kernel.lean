import Standards.Rfc7914.Lemmas

/-! The vectors in 8 and 9, and a collision, evaluated by the kernel. -/
namespace Standards.Rfc7914

private def B : Vector Byte (128 * 1) := bytesBE 0xf7ce0b653d2d72a4108cf5abe912ffdd777616dbbb27a70e8204f3ae2d0f6fad89f68f4811d1e87bcc3bd7400a9ffd29094f0184639574f39ae5a1315217bcd7894991447213bb226c25b54da86370fbcd984380374666bb8ffcb5bf40c254b067d27c51ce4ad5fed829c90b505a571b7f4d1cad6a523cda770e67bceaaf7e89

/-- 8, whose input is the first value of `T` in 9. -/
theorem example_Salsa : (blocks 1 B)[1] ^^^ (blocks 1 B)[0] = bytesBE 0x7e879a214f3ec9867ca940e641718f26baee555b8c61c1b50df846116dcd3b1dee24f319df9b3d8514121e4b5ac5aa3276021d2909c74829edebc68db8b8c25e ∧
    Salsa (bytesBE 0x7e879a214f3ec9867ca940e641718f26baee555b8c61c1b50df846116dcd3b1dee24f319df9b3d8514121e4b5ac5aa3276021d2909c74829edebc68db8b8c25e) = bytesBE 0xa41f859c6608cc993b81cacb020cef05044b2181a2fd337dfd7b1c6396682f29b4393168e3c9e6bcfe6bc5b7a06d96bae424cc102c91745c24ad673dc7618f81 := by
  decide +kernel

/-- 9. -/
theorem example_scryptBlockMix : scryptBlockMix 1 B = bytesBE 0xa41f859c6608cc993b81cacb020cef05044b2181a2fd337dfd7b1c6396682f29b4393168e3c9e6bcfe6bc5b7a06d96bae424cc102c91745c24ad673dc7618f8120edc975323881a80540f64c162dcd3c21077cfe5f8d5fe2b1a4168f953678b77d3b3d803b60e4ab920996e59b4d53b65d2a225877d5edf5842cb9f14eefe425 := by
  decide +kernel

/-- 3: the function is not collision resistant. -/
theorem Salsa_collision : ∃ T T', T ≠ T' ∧ Salsa T = Salsa T' :=
  ⟨.replicate 64 0, (Vector.replicate 16 #v[0, 0, 0, 0x80]).flatten, by decide +kernel,
    .trans (b := .replicate 64 0) (by decide +kernel) (by decide +kernel)⟩

end Standards.Rfc7914
