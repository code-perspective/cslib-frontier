import Standards.X690.Lemmas
import Standards.Rfc8017

/-! The ASN.1 types: each value is read back from its encoding, and the encodings that the text prints. -/
namespace Standards.Rfc8017
open X690

instance Positive.lawful : Lawful Positive := ⟨fun ⟨_ + 1, _⟩ => rfl⟩
instance AlgorithmIdentifier.lawful : Lawful AlgorithmIdentifier := ⟨fun ⟨_, p⟩ => by cases p <;> rfl⟩
instance DigestInfo.lawful : Lawful DigestInfo := ⟨fun _ => by unfold DigestInfo.syntax; simp⟩
instance RSAPublicKey.lawful : Lawful PublicKey := ⟨fun _ => by unfold RSAPublicKey; simp⟩
instance OtherPrimeInfo.lawful : Lawful Triplet := ⟨fun _ => by unfold OtherPrimeInfo; simp⟩
instance RSAES_OAEP_params.lawful : Lawful RSAES_OAEP_params := ⟨fun _ => by unfold RSAES_OAEP_params.syntax; simp⟩
instance RSASSA_PSS_params.lawful : Lawful RSASSA_PSS_params := ⟨fun _ => by unfold RSASSA_PSS_params.syntax; simp⟩

instance RSAPrivateKey.lawful : Lawful RSAPrivateKey where
  guess_value K := by
    have (l : List Triplet) : (l.map value).mapM ofValue = some l := by induction l <;> simp [*]
    unfold RSAPrivateKey.syntax
    obtain ⟨_, _, _, _, _, _, _, _, _ | _⟩ := K <;> simp [this, -List.map_cons]

theorem encode_DigestInfo {id : OID} {C H : Bytes} (hC : oidContents id = some C) (h : C.length + H.length + 8 ≤ 127) :
    encode (DigestInfo.mk ⟨id, some .null⟩ H) = some ([0x30, .ofNat 8 (C.length + H.length + 8), 0x30,
      .ofNat 8 (C.length + 4), 0x06, .ofNat 8 C.length] ++ C ++ [0x05, 0x00, 0x04, .ofNat 8 H.length] ++ H) := by
  have short {L} (h : L ≤ 127) : lengthOctets L = some [.ofNat 8 L] := by simp [lengthOctets, h]
  simp (disch := bound) [encode, value, Value.encode, Value.contents,
    encodeAll, encoding, Value.identifier, hC, short]
  congr 1

/-- 9.2, note 1: each identifier with the octets that precede a hash value. The last octet is its length. -/
def prefixes : List (OID × Nat × Bytes) := [
  (id_md2, 16, [0x30, 0x20, 0x30, 0x0c, 0x06, 0x08, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x02, 0x02, 0x05, 0x00, 0x04, 0x10]),
  (id_md5, 16, [0x30, 0x20, 0x30, 0x0c, 0x06, 0x08, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x02, 0x05, 0x05, 0x00, 0x04, 0x10]),
  (id_sha1, 20, [0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b, 0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00, 0x04, 0x14]),
  (id_sha224, 28,
    [0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x04, 0x05, 0x00, 0x04, 0x1c]),
  (id_sha256, 32,
    [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]),
  (id_sha384, 48,
    [0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0x04, 0x30]),
  (id_sha512, 64,
    [0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x40]),
  (id_sha512_224, 28,
    [0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x05, 0x05, 0x00, 0x04, 0x1c]),
  (id_sha512_256, 32,
    [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x06, 0x05, 0x00, 0x04, 0x20])]

theorem encode_prefixes : ∀ p ∈ prefixes, ∀ H : Bytes, H.length = p.2.1 →
    encode (DigestInfo.mk ⟨p.1, some .null⟩ H) = some (p.2.2 ++ H) := by
  have : ∀ p ∈ prefixes, ∃ C ∈ oidContents p.1, C.length + p.2.1 + 8 ≤ 127 ∧ p.2.2 = [0x30, .ofNat 8 (C.length + p.2.1 + 8),
      0x30, .ofNat 8 (C.length + 4), 0x06, .ofNat 8 C.length] ++ C ++ [0x05, 0x00, 0x04, .ofNat 8 p.2.1] := by
    decide +kernel
  intro p hp H hH
  obtain ⟨C, hC, h, e⟩ := this p hp
  rw [encode_DigestInfo hC (hH ▸ h), hH, e]

/-- The lengths in the table are those of the hash functions. -/
theorem prefixes_lengths : ∀ p ∈ OAEP_PSSDigestAlgorithms, (p.1, p.2.L) ∈ prefixes.map fun q => (q.1, q.2.1) := by
  decide +kernel

/-- A.2.4: the identifier that 9.2 encodes is a `DigestAlgorithm` for these nine functions, and for no other. -/
theorem DigestAlgorithm_null {id : OID} : DigestAlgorithm ⟨id, some .null⟩ ↔ id ∈ prefixes.map (·.1) := by
  simp [DigestAlgorithm, PKCS1_v1_5DigestAlgorithms, prefixes]

/-- 7.1.1, step 1.a: the input limitation of SHA-1. -/
theorem SHA1_limit {n : Nat} : n < Fips180.SHA1.bytes.max ↔ n ≤ 2 ^ 61 - 1 := Nat.lt_succ_iff

/-- C: the encodings in the comments of the module. -/
theorem encode_module :
    (Value.oid pkcs_1).encode = some [0x06, 0x08, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01] ∧
    encode rSAES_OAEP_Default_Identifier =
      some [0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x07, 0x30, 0x00] ∧
    encode rSASSA_PSS_Default_Identifier =
      some [0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0A, 0x30, 0x00] := by
  decide +kernel

/-- A.2.1 and A.2.3: the defaults are SHA-1, MGF1 with SHA-1, and the empty label or a salt of 20 octets. -/
theorem options_default :
    RSAES_OAEP_params.options {} = some (Fips180.SHA1.bytes, MGF1 Fips180.SHA1.bytes, []) ∧
    RSASSA_PSS_params.options {} = some (Fips180.SHA1.bytes, MGF1 Fips180.SHA1.bytes, 20) := by
  have : HashAlgorithm sha1 = some Fips180.SHA1.bytes := rfl
  simp [RSAES_OAEP_params.options, RSASSA_PSS_params.options, MaskGenAlgorithm, mgf1SHA1, PSourceAlgorithm,
    pSpecifiedEmpty, emptyString, trailerFieldBC, this]

end Standards.Rfc8017
