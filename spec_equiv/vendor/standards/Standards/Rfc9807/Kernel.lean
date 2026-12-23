import Standards.Rfc9497.Lemmas
import Standards.Rfc9807

/-! Values from C.1.3 and C.1.5, evaluated by the kernel through the twins of SHA-512 and SHA-256. -/
namespace Standards.Rfc9807.Kernel
open Fips180 Rfc9380
open Rfc8032 (ascii)
open Rfc9497.ristretto255 (suite)

/-- The inputs of the OPRF in C.1.3. -/
def password : Rfc9497.PrivateInput := ⟨ascii "CorrectHorseBatteryStaple", by decide⟩
def credential_identifier : Bytes := ascii "1234"
def oprf_seed : Vector Byte 64 := bytesBE
  0xa78342ab84d3d30f08d5a9630c79bf311c31ed7f85d9d4959bf492ec67a0eec8a67dfbf4497248eebd49e878aab173e5e4ff76354288fdd53e949a5f7c9f7f1b

/-- The password does not map to the identity, and `oprf_key` is as printed. -/
theorem example_C13 : (suite.HashToGroup (contextString suite) password).map (· == suite.Identity) = some false ∧ (do
    let seed ← (HKDF SHA512.bytes).Expand oprf_seed (credential_identifier ++ ascii "OprfKey") 32
    let (oprf_key, _) ← Rfc9497.deriveKeyPair suite (contextString suite) seed (info "OPAQUE-DeriveKeyPair")
    return natOfBytesBE (suite.SerializeScalar oprf_key)) =
    some 0x62ef7f7d9506a14600c34f642aaf6ef8019cc82a6755db4fded5248ea146030a := by
  constructor
  · change (hash_to_ristretto255 _ (expand_message_xmd SHA512.bytes) _).map _ = _
    rw [Fast.SHA512.bytes_eq]; decide +kernel
  have : suite.hashToScalar = fun x DST =>
      (expand_message_xmd Fast.SHA512.bytes x DST 64).bind fun y => some (.ofNat _ (natOfBytesLE y)) := by
    rw [← Fast.SHA512.bytes_eq]; rfl
  simp only [Rfc9497.deriveKeyPair, Rfc9497.deriveScalar_eq, Rfc9497.Group.HashToScalar, this]
  rw [show (HKDF SHA512.bytes).Expand = (HKDF Fast.SHA512.bytes).Expand by rw [Fast.SHA512.bytes_eq]]
  decide +kernel

private def keys (H : Standards.Hash) (handshake_secret : Bytes) : Option (List Nat) :=
  if sizes : _ then
    let _ : Configuration := ⟨Rfc9497.P256.suite, HKDF H, HMAC H, hashFunction H, identity, P256, [], sizes⟩
    [label "ServerMAC", label "ClientMAC"].mapM fun l => do
      return natOfBytesBE (← Derive_Secret handshake_secret l empty)
  else none

/-- The keys of the two MACs. -/
theorem example_C15 :
    keys SHA256.bytes (bytesBE (n := 32) 0x83a932431a8f25bad042f008efa2b07c6cd0faa8285f335b6363546a9f9b235f) =
      some [0x13e928581febfad28855e3e7f03306d61bd69489686f621535d44a1365b73b0d,
        0xafdc53910c25183b08b930e6953c35b3466276736d9de2e9c5efaf150f4082c5] := by
  rw [Fast.SHA256.bytes_eq]; decide +kernel

end Standards.Rfc9807.Kernel
