import CslibFrontier.Crypto.Primitives.Hash.SHA2
import SpecEquiv.Basic
import Standards.Fips180

/-!
# Smoke Test for Standalone `SpecEquiv` Harness

Imports both `CslibFrontier.Crypto.Primitives.Hash.SHA2` and `Standards.Fips180` together with
`SpecEquiv.Basic` to verify that both libraries compile side by side under Lean `v4.38.0-rc2`
without namespace collisions or linter failures, and establishes the byte-domain bridge between
`Cslib.Crypto.SHA2` and `Standards.Fips180`.
-/

namespace SpecEquiv.Smoke

/-- `Cslib.Crypto.SHA2.ValidSHA256Input` matches the FIPS 180-4 SHA-256 bit-length domain
`len(bits) < 2 ^ 64` for byte-aligned messages. -/
theorem sha256_input_domain_iff (msg : List Cslib.Crypto.Byte) :
    Cslib.Crypto.SHA2.ValidSHA256Input msg ↔
      (Standards.bitsOfBytesMsb (cslibBytesToStd msg)).length < 2 ^ 64 := by
  simp [Cslib.Crypto.SHA2.ValidSHA256Input]
  omega

/-- `Cslib.Crypto.SHA2.ValidSHA512Input` matches the FIPS 180-4 SHA-512 bit-length domain
`len(bits) < 2 ^ 128` for byte-aligned messages. -/
theorem sha512_input_domain_iff (msg : List Cslib.Crypto.Byte) :
    Cslib.Crypto.SHA2.ValidSHA512Input msg ↔
      (Standards.bitsOfBytesMsb (cslibBytesToStd msg)).length < 2 ^ 128 := by
  simp [Cslib.Crypto.SHA2.ValidSHA512Input]
  omega

/-- Type-level connection: both `Cslib.Crypto.SHA2.sha256` (converted via `fixedBytesToStdVec`)
and `Standards.Fips180.SHA256.bytes` map valid byte messages to `Vector Standards.Byte 32`. -/
def sha256_output_pair (msg : List Cslib.Crypto.Byte)
    (h : Cslib.Crypto.SHA2.ValidSHA256Input msg) :
    Vector Standards.Byte 32 × Vector Standards.Byte 32 :=
  (fixedBytesToStdVec (Cslib.Crypto.SHA2.sha256 msg),
    Standards.Fips180.SHA256.bytes (cslibBytesToStd msg)
      (by simpa [Cslib.Crypto.SHA2.ValidSHA256Input] using h))

/-- Non-vacuity witness for `sha256_input_domain_iff` and `sha256_output_pair`. -/
example : ∃ msg : List Cslib.Crypto.Byte, Cslib.Crypto.SHA2.ValidSHA256Input msg :=
  ⟨[], by decide⟩

/-- Non-vacuity witness for `sha512_input_domain_iff`. -/
example : ∃ msg : List Cslib.Crypto.Byte, Cslib.Crypto.SHA2.ValidSHA512Input msg :=
  ⟨[], by decide⟩

end SpecEquiv.Smoke
