import Standards.Rfc9180

/-! Values of A.1.1 and A.3.1, evaluated by the kernel through the twin of SHA-256. -/
namespace Standards.Rfc9180.Kernel
open Rfc8032 (ascii)

def ikmE := bytesBE (n := 32) 0x7268600d403fce431561aef583ee1613527cff655c1343f29812e66706df3234
def pkEm := bytesBE (n := 32) 0x37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431
def skEm := bytesBE (n := 32) 0x52c4a758a802cd8b936eceea314432798d5baf2d7e9235dc084ab1b9cfa2f736
def pkRm := bytesBE (n := 32) 0x3948cfe0ad1ddb695d780e59077195da6c56506b027329794ab02bca80815c4d
def shared_secret := bytesBE (n := 32) 0xfe0e18c9f024ce43799ae393c7e8fe8fce9d218875e8227b0187c04e7d2ea1fc

theorem twin : HKDF_SHA256 = HKDF 0x0001 Fips180.Fast.SHA256.bytes :=
  have e {H} (e : H = Fips180.Fast.SHA256.bytes) (h) : HKDF 0x0001 H h = HKDF 0x0001 Fips180.Fast.SHA256.bytes := by
    subst e; rfl
  e Fips180.Fast.SHA256.bytes_eq _

theorem derived : DHKEM_X25519.DeriveKeyPair ikmE (by decide +kernel) = some (skEm, pkEm) := by
  obtain ⟨_, _, e⟩ : ∃ h sizes, XDH.DeriveKeyPair Rfc7748.publicKey25519 HKDF_SHA256 (KEM.suite_id 0x0020) ikmE h sizes =
    (skEm, pkEm) := by rw [twin]; decide +kernel
  exact congrArg some e

/-- The printed private key is not what `SerializePrivateKey` gives. -/
theorem unclamped : DHKEM_X25519.SerializePrivateKey skEm ≠ skEm := by decide +kernel

theorem encapsulated : DHKEM_X25519.Encap pkRm (some ikmE) = some (shared_secret, pkEm) := by
  let dh := bytesBE (n := 32) 0xb3b5c19eab3f088ac18f23f774ff6414ba4fde45404d10085efc3e4dc9c72e35
  have generated : DHKEM_X25519.GenerateKeyPair (some ikmE) = some (skEm, pkEm) := derived
  have exchanged : Rfc7748.sharedSecret25519 skEm pkRm = some dh := by decide +kernel
  obtain ⟨_, _, e⟩ : ∃ h h', LabeledExpand HKDF_SHA256 (KEM.suite_id 0x0020)
      (LabeledExtract HKDF_SHA256 (KEM.suite_id 0x0020) [] (ascii "eae_prk") dh h) (ascii "shared_secret")
      (pkEm ++ pkRm).toList 32 h' = shared_secret := by rw [twin]; decide +kernel
  rw [DHKEM.Encap, generated]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [exchanged, ← e]
  rfl

/-- The ephemeral private key of A.3.1. -/
theorem sampled : ∃ h sizes, NIST.rejectionSampling HKDF_SHA256 (KEM.suite_id 0x0010) Sp800186.P256.n 32 0xFF
    (LabeledExtract HKDF_SHA256 (KEM.suite_id 0x0010) [] (ascii "dkp_prk")
      (bytesBE (n := 32) 0x4270e54ffd08d79d5928020af4686d8f6b7d35dbe470265f1f5aa22816ce860e) h) 0 0 sizes =
    some 0x4995788ef4b9d6132b249ce59a77281493eb39af373d236a1fe415cb0c2d7beb := by
  rw [twin]; decide +kernel

end Standards.Rfc9180.Kernel
