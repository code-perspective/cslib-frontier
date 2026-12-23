import Standards.Rfc9381.Lemmas

/-! Examples that the kernel evaluates, through the twins of the hash functions. -/
namespace Standards.Rfc9381.Kernel
open Fips180

set_option Elab.async false

private def octetsOf (n x : Nat) : Bytes := bytesBE (n := n) (.ofNat _ x)

private abbrev Function (L max : Nat) := (M : Bytes) → M.length < max → Vector Byte L

private theorem twin {H H' : Hash} (e : H = H') (P : Function H.L H.max → Prop)
    (p : P fun M h => (H' M (e ▸ h)).cast (e ▸ rfl)) : P (@H.hash) := by subst e; exact p

/-! ## RSA -/

/-- The proofs 0 and 3 have different outputs. -/
theorem outputs_ne : ∀ S ∈ [RSA_FDH_VRF_SHA256, RSA_FDH_VRF_SHA384, RSA_FDH_VRF_SHA512],
    RSAFDHVRF_proof_to_hash S #v[0] ≠ RSAFDHVRF_proof_to_hash S #v[3] := by
  let P (S) := RSAFDHVRF_proof_to_hash S #v[0] ≠ RSAFDHVRF_proof_to_hash S #v[3]
  have twin (S : RSAFDHVRF) {H} (e : S.Hash = H) (p : P { S with Hash := H, sizes := e ▸ S.sizes }) : P S := by
    subst e; exact p
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨twin _ Fast.SHA256.bytes_eq (by decide +kernel), twin _ Fast.SHA384.bytes_eq (by decide +kernel),
    twin _ Fast.SHA512.bytes_eq (by decide +kernel)⟩

/-! ## edwards25519 -/

private def edwards (f : Function 64 (2 ^ 125)) : Options := { EDWARDS25519_SHA512 with
  Hash := ⟨128, 64, 2 ^ 125, f, by decide⟩, sizes := (by decide : 16 ≤ 64 ∧ 1 + 5 * 32 + 2 < 2 ^ 125) }

/-- The ciphersuite with the hash function as an argument. -/
private def edwardsTAI (f : Function 64 (2 ^ 125)) : ECVRF :=
  { edwards f with
    SK := Vector Byte 32
    x SK :=
      let b := first 32 (f SK (by bound)).toList
      let b := b.set 0 (b[0] &&& 0xF8)
      let b := b.set 31 (b[31] &&& 0x7F)
      natOfBytesLE (b.set 31 (b[31] ||| 0x40))
    encode_to_curve_salt PK_string _ := PK_string
    ECVRF_nonce_generation SK h_string h := ECVRF_nonce_generation_RFC8032 (edwards f) SK h_string
      ⟨Nat.le_refl 64, by rw [SK.length_toList]; exact (by decide : 32 < 2 ^ 125),
        Nat.lt_of_le_of_lt (Nat.add_le_add_left h _) (by decide : 32 + 32 < 2 ^ 125)⟩
    ECVRF_encode_to_curve := (ECVRF_encode_to_curve_try_and_increment (edwards f)
      EDWARDS25519_SHA512.interpret_hash_value_as_a_point · · (by decide : 32 ≤ 64)) }

attribute [local irreducible] SHA256 SHA512 Rfc8032.Ed25519.encode natOfBytesLE bytesOfBitsMsb

private def proof (S : ECVRF) (SK alpha) := (ECVRF_prove S SK alpha).map (·.map (·.toList))

private theorem proof_eq (SK : Vector Byte 32) (alpha) :
    proof ECVRF_EDWARDS25519_SHA512_TAI SK alpha = proof (edwardsTAI (@SHA512.bytes.hash)) SK alpha := rfl

theorem example_17 :
    let SK : Vector Byte 32 := bytesBE 0x4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb
    (ECVRF_prove ECVRF_EDWARDS25519_SHA512_TAI SK [0x72]).map (·.map (·.toList)) = some (some (octetsOf 80
      0xf3141cd382dc42909d19ec5110469e4feae18300e94f304590abdced48aed5933bf0864a62558b3ed7f2fea45c92a465301b3bbf5e3e54ddf2d935be3b67926da3ef39226bbc355bdc9850112c8f4b02)) := by
  intro SK
  exact (proof_eq SK _).trans
    (twin Fast.SHA512.bytes_eq (fun f => proof (edwardsTAI f) SK [0x72] = _) (by decide +kernel))

/-! ## P-256 -/

private def p256 (f : Function 32 (2 ^ 61)) : Options := { P256_SHA256 with
  Hash := ⟨64, 32, 2 ^ 61, f, by decide⟩, sizes := (by decide : 16 ≤ 32 ∧ 1 + 5 * 33 + 2 < 2 ^ 61) }

private def point (f : Function 32 (2 ^ 61)) (salt alpha : Bytes) :=
  (ECVRF_encode_to_curve_try_and_increment (p256 f) P256_SHA256.interpret_hash_value_as_a_point salt alpha
    (Nat.le_refl 32)).map P256_SHA256.point_to_string

private theorem point_eq (salt alpha) : (ECVRF_P256_SHA256_TAI.ECVRF_encode_to_curve salt alpha).map
    ECVRF_P256_SHA256_TAI.point_to_string = point (@SHA256.bytes.hash) salt alpha := rfl

open Rfc6979 in
private def firstTry (f : Function 32 (2 ^ 61)) (x : Range P256_SHA256.q) (H : Vector Byte 33) : Nat :=
  let q := P256_SHA256.q
  candidate (p256 f).Hash q (seed (p256 f).Hash
    (int2octets q x (by have := x.2; omega) ++ bits2octets q (bitsOfBytesMsb (f H (by bound))))
    (by simp [p256]; decide +kernel))

private theorem nonce_eq {x k} {H : Vector Byte 33} (e : firstTry (@SHA256.bytes.hash) x H = k)
    (hk : 1 ≤ k ∧ k ≤ P256_SHA256.q - 1) :
    (ECVRF_P256_SHA256_TAI.ECVRF_nonce_generation x H (Nat.le_of_eq H.length_toList)).map (·.val) = some k := by
  have := (nonce_generation_RFC6979_eq_some P256_SHA256 (k := ⟨k, hk⟩)
    (h := ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq H.length_toList) (by decide), by decide +kernel⟩)).2 ⟨0, e, nofun⟩
  simp only [ECVRF_P256_SHA256_TAI, this, Option.map_some]

/-- Example 11. -/
def SK : Rfc6979.Range P256_SHA256.q :=
  ⟨0xc9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721, by decide +kernel⟩
def PK : Bytes := octetsOf 33 0x0360fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6
def alpha : Bytes := [0x74, 0x65, 0x73, 0x74]
def H : Vector Byte 33 := bytesBE 0x02173119b4fff5e6f8afed4868a29fe8920f1b54c2cf89cc7b301d0d473de6b974

def k : Nat := 0x5852353a868bdce26938cde1826723e58bf8cb06dd2fed475213ea6f3b12e961

attribute [local irreducible] SK PK alpha H

private theorem try_11 : firstTry (@SHA256.bytes.hash) SK H = k :=
  twin Fast.SHA256.bytes_eq (firstTry · SK H = _) (by decide +kernel)

/-- The public key, the point and the nonce. -/
theorem example_11 : let S := ECVRF_P256_SHA256_TAI
    S.PK_string SK = PK ∧ (S.ECVRF_encode_to_curve PK alpha).map S.point_to_string = some H ∧
    (S.ECVRF_nonce_generation SK H (Nat.le_of_eq H.length_toList)).map (·.val) = some k :=
  ⟨by decide +kernel, (point_eq ..).trans (twin Fast.SHA256.bytes_eq (point · PK alpha = _) (by decide +kernel)),
    nonce_eq try_11 (by decide +kernel)⟩

end Standards.Rfc9381.Kernel
