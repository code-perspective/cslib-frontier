import Standards.Fips202.Fast

/-! Published vectors, checked by the kernel. The statements are about the definitions of FIPS 202. -/
namespace Standards.Fips202.Kernel

/-- The bit string of `n` bytes written in hexadecimal (B.1). -/
def hex (n : Nat) (x : BitVec (8 * n)) : Bits := bitsOfBytesLsb (bytesBE x)

/-! From NIST's test vectors for byte-oriented implementations. -/

theorem sha3_256 : (SHA3_256 []).toList =
    hex 32 0xa7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a := by
  rw [SHA3_256, Fast.KECCAK_eq]; decide +kernel

theorem sha3_224 : (SHA3_224 (hex 1 0x01)).toList =
    hex 28 0x488286d9d32716e5881ea1ee51f36d3660d70f0db03b3f612ce9eda4 := by
  rw [SHA3_224, Fast.KECCAK_eq]; decide +kernel

theorem sha3_384 : (SHA3_384 (hex 3 0x6ab7d6)).toList =
    (hex 32 0xea12d6d32d69ad2154a57e0e1be481a45add739ee7dd6e2a27e544b6c8b5ad12 ++
      hex 16 0x2654bbf95134d567987156295d5e57db) := by
  rw [SHA3_384, Fast.KECCAK_eq]; decide +kernel

/-- Two blocks are absorbed. -/
theorem sha3_512 : (SHA3_512 (hex 32 0x0ce9f8c3a990c268f34efd9befdb0f7c4ef8466cfdb01171f8de70dc5fefa92a ++
      hex 32 0xcbe93d29e2ac1a5c2979129f1ab08c0e77de7924ddf68a209cdfa0adc62f85c1 ++
      hex 8 0x8637d9c6b33f4ff8)).toList =
    (hex 32 0xb018a20fcf831dde290e4fb18c56342efe138472cbe142da6b77eea4fce52588 ++
      hex 32 0xc04c808eb32912faa345245a850346faec46c3a16d39bd2e1ddb1816bc57d2da) := by
  rw [SHA3_512, Fast.KECCAK_eq]; decide +kernel

theorem shake128 : (SHAKE128 (hex 2 0xd9e8) 128).toList =
    hex 16 0xc7211512340734235bb8d3c4651495aa := by
  rw [SHAKE128, Fast.KECCAK_eq]; decide +kernel

/-- Two blocks are squeezed. -/
theorem shake256 : (SHAKE256 (hex 32 0x3e20cf32669fa3fd6e94e519b52a1dba33cd1f3a6947975e9829e4db326d2a18) 1096).toList =
    (hex 32 0x3389aea66244b91428f0896be26a9c3cfc5c1be2f07514f5d4718a1ed31855e1 ++
      hex 32 0x48c4aa19b9f50f7619b04a1338b58fcb9b953d214f8218faa0e4b2daf4673002 ++
      hex 32 0x83c96192d32d48b5e6801cf1560b72b5e8a418ee534e2e9ede69071403782ae0 ++
      hex 32 0x8b128f236040d64f926db52af6aa532543ec211e90fdb72c9ed0efac1c8cd723 ++
      hex 9 0x57ba08310887c32618) := by
  rw [SHAKE256, Fast.KECCAK_eq]; decide +kernel

/-- NIST's example on a message of 30 bits. -/
theorem sha3_256_bits : (SHA3_256 ((hex 4 0x53587b19).take 30)).toList =
    hex 32 0xc8242fef409e5ae9d1f1c857ae4dc624b92b19809f62aa8c07411c54a078b1d0 := by
  rw [SHA3_256, Fast.KECCAK_eq]; decide +kernel

/-- A small width, on the definitions themselves. The value is that of the Rust crate `keccak`. -/
theorem keccak_f_200 : (KECCAK_f 200 (zeros 200)).toList =
    hex 25 0x3c2826841cb35c171eaae9b811134ceaa3852c69d2c5abafea := by
  decide +kernel

end Standards.Fips202.Kernel
