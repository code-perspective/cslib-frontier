import Standards.Rfc9591

/-! The vector in E.1, from the inputs of the dealer to the signature, evaluated by the kernel. -/
namespace Standards.Rfc9591.Kernel
open Ed25519 Rfc8032

/-- The ciphersuite of 6.1 with `H` as an argument. -/
def suiteWith (H : Bytes → Option (Vector Byte 64)) : Ciphersuite :=
  { suite with
    H1 m := (H (contextString ++ ascii "rho" ++ m)).map reduce
    H2 m := (H m).map reduce
    H3 m := (H (contextString ++ ascii "nonce" ++ m)).map reduce
    H4 m := H (contextString ++ ascii "msg" ++ m)
    H5 m := H (contextString ++ ascii "com" ++ m) }

def bytes (x : Nat) : Vector Byte 32 := bytesBE (.ofNat _ x)

/-- The group public key, the three key shares, the signature shares of participants 1 and 3, and the signature. -/
def E1 (H : Bytes → Option (Vector Byte 64)) : Option (List Nat) := do
  let G := suiteWith H
  let s ← G.DeserializeScalar (bytes 0x7b1c33d3f5291d85de664833beb1ad469f7fb6025a0ec78b3a790c6e13a98304)
  let a ← G.DeserializeScalar (bytes 0x178199860edd8c62f5212ee91eff1295d0d670ab4ed4506866bae57e7030b204)
  let (shares, PK, _) := trusted_dealer_keygen G 3 2 s #v[a] (show Threshold suite 2 3 by decide +kernel)
  let (nonce₁, comm₁) ← commit G shares[0].2
    (bytes 0x0fd2e39e111cdc266f6c0f4d0fd45c947761f1f5d3cb583dfcb9bbaf8d4c9fec)
    (bytes 0x69cd85f631d5f7f2721ed5e40519b1366f340a87c2f6856363dbdcda348a7501)
  let (nonce₃, comm₃) ← commit G shares[2].2
    (bytes 0x86d64a260059e495d0fb4fcc17ea3da7452391baa494d4b00321098ed2a0062f)
    (bytes 0x13e6b25afb2eba51716a9a7d44130c0dbae0004a9ef8d7b5550c8a0e07c61775)
  let L := [(shares[0].1, comm₁), (shares[2].1, comm₃)]
  if h : ¬Ascending G L then none else
  let L := ⟨L, Decidable.of_not_not h⟩
  let z₁ ← sign G shares[0].1 shares[0].2 PK nonce₁ (ascii "test") L
  let z₃ ← sign G shares[2].1 shares[2].2 PK nonce₃ (ascii "test") L
  let signature ← encodeSignature G (← aggregate G L (ascii "test") PK #v[z₁, z₃])
  return natOfBytesBE (← G.SerializeElement PK) ::
    ((shares.toList.map (·.2) ++ [z₁, z₃]).map fun x => natOfBytesBE (G.SerializeScalar x)) ++ [natOfBytesBE signature]

theorem example_E1 : suiteWith H = suite ∧ E1 H = some [
    0x15d21ccd7ee42959562fc8aa63224c8851fb3ec85a3faf66040d380fb9738673,
    0x929dcc590407aae7d388761cddb0c0db6f5627aea8e217f4a033f2ec83d93509,
    0xa91e66e012e4364ac9aaa405fcafd370402d9859f7b6685c07eed76bf409e80d,
    0xd3cb090a075eb154e82fdb4b3cb507f110040905468bb9c46da8bdea643a9a02,
    0x001719ab5a53ee1a12095cd088fd149702c0720ce5fd2f29dbecf24b7281b603,
    0xbd86125de990acc5e1f13781d8e32c03a9bbd4c53539bbc106058bfd14326007,
    0x36282629c383bb820a88b71cae937d41f2f2adfcc3d02e55507e2fb9e2dd3cbebd9d2b0844e49ae0f3fa935161e1419aab7b47d21a37ebeae1f17d4987b3160b] := by
  have fast (X : Hash) (e : Fips180.SHA512.bytes = X) : H ≍ Sec1.hash X := e ▸ .rfl
  rw [show E1 H = E1 (Sec1.hash Fips180.Fast.SHA512.bytes) from
    congrArg E1 (eq_of_heq (fast _ Fips180.Fast.SHA512.bytes_eq))]
  exact ⟨rfl, by decide +kernel⟩

end Standards.Rfc9591.Kernel
