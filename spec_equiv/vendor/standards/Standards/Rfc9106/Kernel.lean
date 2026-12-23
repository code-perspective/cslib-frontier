import Standards.Rfc9106

/-! The pre-hashing digests of section 5, evaluated by the kernel. -/
namespace Standards.Rfc9106
open Rfc7693 (BLAKE2 BLAKE2b blocks dd_pos)

/-- The inputs of the three examples. -/
abbrev example_inputs (y : Fin 3) : Inputs := {
  P := .replicate 32 1, S := .replicate 16 2, p := 4, T := 32, m := 32, t := 3,
  K := .replicate 8 3, X := .replicate 12 4, y}

theorem H0_Argon2d : natOfBytesBE (@H0 (example_inputs Argon2d)) =
    0xb8819791a0359660bb7709c85fa48f04d5d82c05c5f215ccdb885491717cf757 * 2 ^ 256 +
    0x082c28b951be381410b5fc2eb7274033b9fdc7ae672bcaac5d179097a4af3109 := by
  decide +kernel

theorem H0_Argon2i : natOfBytesBE (@H0 (example_inputs Argon2i)) =
    0xc46065815276a0b3e731731c902f1fd80cf776907fbb7b6a5ca72e7b56011fee * 2 ^ 256 +
    0xca446c86dd75b9469a5e6879dec4b72d0863fb939b982e5f397cc7d164fddaa9 := by
  decide +kernel

theorem H0_Argon2id : natOfBytesBE (@H0 (example_inputs Argon2id)) =
    0x2889de487eb42ae500c0007ed9252f1069eadec40d5765b485de6dc2437a67b8 * 2 ^ 256 +
    0x546a2f0acc1a0882db8fcf74714b472e94df421a5da1112ffa11434370a1e997 := by
  decide +kernel

/-- With the length 128 of the padded string for `ll`, BLAKE2b does not give the digest of 5.3. -/
theorem H0_padded_length :
    let I := example_inputs Argon2id
    let d := @blocks BLAKE2b [] (LE32 4 ++ LE32 32 ++ LE32 32 ++ LE32 3 ++ LE32 0x13 ++ LE32 2 ++
      LE32 32 ++ I.P ++ LE32 16 ++ I.S ++ LE32 8 ++ I.K ++ LE32 12 ++ I.X)
    d.flatten.size = 128 ∧ @H0 I = @BLAKE2 BLAKE2b _ d 108 0 64 ⟨@dd_pos BLAKE2b .., by decide⟩ ∧
      @H0 I ≠ @BLAKE2 BLAKE2b _ d 128 0 64 ⟨@dd_pos BLAKE2b .., by decide⟩ := by
  decide +kernel

end Standards.Rfc9106
