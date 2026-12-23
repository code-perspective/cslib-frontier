/-
Equivalence proofs between `Cslib.Crypto.MLDSA.FIPS204` and the normative reference
specification `Standards.Fips204` for FIPS 204 (ML-DSA-44, ML-DSA-65, ML-DSA-87).

Reference specification attribution:
  Copyright (c) 2026 Anthropic PBC (MIT OR CC0-1.0, commit a9d52cd52f439085d5bcb306a8c318cd258878e9)
-/

import SpecEquiv.Basic
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204NTT
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing
import Standards.Fips204
import Standards.Fips204.Lemmas.Bits
import Standards.Fips204.Lemmas.Packing
import Standards.Fips204.Lemmas.Rounding
import Standards.Fips204.Lemmas.Norm
import Standards.Fips204.Lemmas.NTT
import Standards.Fips204.Lemmas.Sampling
import Standards.Fips204.Lemmas.Ball
import Standards.Fips204.Lemmas.External

namespace SpecEquiv.Fips204Mldsa

open Cslib (negacyclicMul rotMatrix dft)
open Cslib.Crypto (Byte FixedBytes ExtendableOutput moduleSISMap)
open Cslib.Crypto.MLDSA
  (Params power2Round power2RoundVec decompose highBits lowBits makeHint useHint
   makeHintVec useHintVec highBitsVec ResponseShort LowBitsShort LowProductShort
   hintWeight compressedResponse)
open Cslib.Crypto.MLDSA.FIPS204
  (Level Xofs Poly PublicMatrix digestBytes hintLimit signatureBytes maskPolyBytes
   packCoeffs unpackCoeff packSigned unpackSigned encodePublic decodeRounded publicKey
   KeyPair PrivateKey decodePrivate hintEnd hintRow hintRows encodeHint unpackHint
   sigDecode encodeSignature formatMessage representativeInput commitmentInput
   hintedCommitment nttCandidate rejNTTCoefficients asPoly rejNTTPoly bitRev8 fromNTT
   toNTT nttNode boundedCoeff nonceSuffix nonceInput rejBoundedPoly keySeedInput
   signedTail sampleInBallBytes expandMaskFrom decodeMaskRow
   AttemptCommitment finishSigningAttempt firstAccepted signingRetryLoop maskSeedInput)

set_option linter.concreteInstances false

/-! ## Section 1: Parameter and Representation Bridges -/

/-- Map a `Cslib` ML-DSA security level to the corresponding `Standards.Fips204.ParameterSet`. -/
@[reducible] def toParamSet : Level → Standards.Fips204.ParameterSet
  | .mlDSA44 => Standards.Fips204.ML_DSA_44
  | .mlDSA65 => Standards.Fips204.ML_DSA_65
  | .mlDSA87 => Standards.Fips204.ML_DSA_87

private theorem log2_131072 : Nat.log2 131072 = 17 :=
  (Nat.log2_eq_iff (by decide)).mpr (by decide)

private theorem log2_524288 : Nat.log2 524288 = 19 :=
  (Nat.log2_eq_iff (by decide)).mpr (by decide)

private theorem bitlen_q_sub_one : Standards.Fips204.bitlen (Standards.Fips204.q - 1) = 23 := by
  have h : Nat.log2 (Standards.Fips204.q - 1) = 22 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
  rw [Standards.Fips204.bitlen, h]

private theorem bitlen_q_sub_d : Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d = 10 := by
  rw [bitlen_q_sub_one]; rfl

private theorem bitlen_d_t0 :
    Standards.Fips204.bitlen (2 ^ (Standards.Fips204.d - 1) - 1 + 2 ^ (Standards.Fips204.d - 1)) = 13 := by
  have h : Nat.log2 (2 ^ (Standards.Fips204.d - 1) - 1 + 2 ^ (Standards.Fips204.d - 1)) = 12 :=
    (Nat.log2_eq_iff (by decide)).mpr (by decide)
  rw [Standards.Fips204.bitlen, h]

private structure ParamFacts (s : Level) (P : Standards.Fips204.ParameterSet) : Prop where
  hk : P.k = s.params.k
  hℓ : P.ℓ = s.params.ℓ
  hη : P.η = s.params.η
  hτ : P.τ = s.params.τ
  hβ : @Standards.Fips204.β P = s.params.β
  hγ₁ : P.γ₁ = s.params.γ₁
  hγ₂ : P.γ₂ = s.params.γ₂
  hω : P.ω = hintLimit s
  hlam : P.lam / 4 = digestBytes s
  hbitlen_two_η : Standards.Fips204.bitlen (2 * P.η) = (2 * s.params.η).log2 + 1
  hbitlen_η_add : Standards.Fips204.bitlen (P.η + P.η) = (2 * s.params.η).log2 + 1
  hbitlen_γ₁_sub : Standards.Fips204.bitlen (P.γ₁ - 1) = s.params.γ₁.log2
  hbitlen_γ₁_add : Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁) = s.params.γ₁.log2 + 1
  hbitlen_w1 : Standards.Fips204.bitlen ((Standards.Fips204.q - 1) / (2 * P.γ₂) - 1) =
    (8380416 / (2 * s.params.γ₂) - 1).log2 + 1
  hmask_len : 32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)) = maskPolyBytes s
  hpk_len : 32 + 32 * P.k * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) =
    32 + 320 * s.params.k
  hsk_len : 32 + 32 + 64 + 32 * ((P.ℓ + P.k) * Standards.Fips204.bitlen (2 * P.η) + Standards.Fips204.d * P.k) =
    128 + 32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ +
      32 * ((2 * s.params.η).log2 + 1) * s.params.k + 32 * 13 * s.params.k
  hsig_len : P.lam / 4 + P.ℓ * 32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)) + P.ω + P.k = signatureBytes s
  hγ₁_pow : ∃ e, (P.γ₁ - 1) + P.γ₁ + 1 = 2 ^ e
  hγ₁_le : P.γ₁ ≤ 524288
  hη_le : P.η ≤ 4
  hγ₁_sub_β_pos : 0 < P.γ₁ - @Standards.Fips204.β P
  hγ₂_sub_β_pos : 0 < P.γ₂ - @Standards.Fips204.β P
  hγ₂_pos : 0 < P.γ₂
  hτ_le : P.τ ≤ 64
  hk_pos : 0 < P.k
  hω_lt_256 : P.ω < 256

private theorem paramFacts_of_eq {s : Level} {P : Standards.Fips204.ParameterSet} (hP : P = toParamSet s) :
    ParamFacts s P := by
  subst hP
  have h131071 : Standards.Fips204.bitlen (131072 - 1) = 17 := by
    have h : Nat.log2 (131072 - 1) = 16 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
    rw [Standards.Fips204.bitlen, h]
  have h262143 : Standards.Fips204.bitlen (131072 - 1 + 131072) = 18 := by
    have h : Nat.log2 (131072 - 1 + 131072) = 17 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
    rw [Standards.Fips204.bitlen, h]
  have h524287 : Standards.Fips204.bitlen (524288 - 1) = 19 := by
    have h : Nat.log2 (524288 - 1) = 18 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
    rw [Standards.Fips204.bitlen, h]
  have h1048575 : Standards.Fips204.bitlen (524288 - 1 + 524288) = 20 := by
    have h : Nat.log2 (524288 - 1 + 524288) = 19 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
    rw [Standards.Fips204.bitlen, h]
  cases s with
  | mlDSA44 =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by change Standards.Fips204.bitlen (131072 - 1) = Nat.log2 131072; rw [h131071, log2_131072],
      by change Standards.Fips204.bitlen (131072 - 1 + 131072) = Nat.log2 131072 + 1; rw [h262143, log2_131072],
      by change Standards.Fips204.bitlen 43 = Nat.log2 43 + 1; rfl,
      by change 32 * (1 + Standards.Fips204.bitlen (131072 - 1)) = 32 * (Nat.log2 131072 + 1); rw [h131071, log2_131072],
      by rw [bitlen_q_sub_d]; rfl,
      by change 32 + 32 + 64 + 32 * ((4 + 4) * Standards.Fips204.bitlen 4 + 13 * 4) =
          128 + 32 * (Nat.log2 4 + 1) * 4 + 32 * (Nat.log2 4 + 1) * 4 + 32 * 13 * 4; rw [Standards.Fips204.bitlen]; rfl,
      by change 32 + 4 * 32 * (1 + Standards.Fips204.bitlen (131072 - 1)) + 80 + 4 =
          32 + 32 * (Nat.log2 131072 + 1) * 4 + 80 + 4; rw [h131071, log2_131072],
      ⟨18, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | mlDSA65 =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by change Standards.Fips204.bitlen (524288 - 1) = Nat.log2 524288; rw [h524287, log2_524288],
      by change Standards.Fips204.bitlen (524288 - 1 + 524288) = Nat.log2 524288 + 1; rw [h1048575, log2_524288],
      by change Standards.Fips204.bitlen 15 = Nat.log2 15 + 1; rfl,
      by change 32 * (1 + Standards.Fips204.bitlen (524288 - 1)) = 32 * (Nat.log2 524288 + 1); rw [h524287, log2_524288],
      by rw [bitlen_q_sub_d]; rfl,
      by change 32 + 32 + 64 + 32 * ((5 + 6) * Standards.Fips204.bitlen 8 + 13 * 6) =
          128 + 32 * (Nat.log2 8 + 1) * 5 + 32 * (Nat.log2 8 + 1) * 6 + 32 * 13 * 6; rw [Standards.Fips204.bitlen]; rfl,
      by change 48 + 5 * 32 * (1 + Standards.Fips204.bitlen (524288 - 1)) + 55 + 6 =
          48 + 32 * (Nat.log2 524288 + 1) * 5 + 55 + 6; rw [h524287, log2_524288],
      ⟨20, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | mlDSA87 =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by rw [Standards.Fips204.bitlen]; rfl,
      by change Standards.Fips204.bitlen (524288 - 1) = Nat.log2 524288; rw [h524287, log2_524288],
      by change Standards.Fips204.bitlen (524288 - 1 + 524288) = Nat.log2 524288 + 1; rw [h1048575, log2_524288],
      by change Standards.Fips204.bitlen 15 = Nat.log2 15 + 1; rfl,
      by change 32 * (1 + Standards.Fips204.bitlen (524288 - 1)) = 32 * (Nat.log2 524288 + 1); rw [h524287, log2_524288],
      by rw [bitlen_q_sub_d]; rfl,
      by change 32 + 32 + 64 + 32 * ((7 + 8) * Standards.Fips204.bitlen 4 + 13 * 8) =
          128 + 32 * (Nat.log2 4 + 1) * 7 + 32 * (Nat.log2 4 + 1) * 8 + 32 * 13 * 8; rw [Standards.Fips204.bitlen]; rfl,
      by change 64 + 7 * 32 * (1 + Standards.Fips204.bitlen (524288 - 1)) + 75 + 8 =
          64 + 32 * (Nat.log2 524288 + 1) * 7 + 75 + 8; rw [h524287, log2_524288],
      ⟨20, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem vector_flatten_toList_congr {n m b₁ b₂ : ℕ} (hnm : n = m) (hb : b₁ = b₂)
    (u : Vector (Standards.Fips204.𝔹 b₁) n) (v : Vector (Standards.Fips204.𝔹 b₂) m)
    (h : ∀ (i : ℕ) (hn : i < n) (hm : i < m), u[i].toList = v[i].toList) :
    u.flatten.toList = v.flatten.toList := by
  subst hnm; subst hb
  congr 1; congr 1
  ext1 i hi
  exact Vector.toList_inj.mp (h i hi hi)

private theorem unpackSigned_rows_congr {r₁ r₂ : ℕ} (hr : r₁ = r₂) (w₁ w₂ u₁ u₂ : ℕ)
    (hw : w₁ = w₂) (hu : u₁ = u₂) (bytes : List Byte) (i : Fin r₁) (j : Fin 256) :
    ((unpackSigned r₁ w₁ u₁ bytes).get i).get j =
      ((unpackSigned r₂ w₂ u₂ bytes).get (i.cast hr)).get j := by
  subst hr; subst hw; subst hu; rfl

private theorem sigDecode_range_local [P : Standards.Fips204.ParameterSet]
    (hpow : ∃ e, (P.γ₁ - 1) + P.γ₁ + 1 = 2 ^ e) (σ : Standards.Fips204.Signature)
    (i : Fin P.ℓ) :
    Standards.Fips204.Within (-(P.γ₁ - 1 : ℕ)) P.γ₁ (Standards.Fips204.sigDecode σ).2.1[i] := by
  obtain ⟨e, he⟩ := hpow
  simp only [Standards.Fips204.sigDecode, Vector.getElem_ofFn, Fin.getElem_fin]
  have hpos : 0 < P.γ₁ - 1 + P.γ₁ := by have := P.range; omega
  exact Standards.Fips204.BitUnpack_range_of_pow hpos he _

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToRef (b : Byte) : Standards.Byte := BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def byteOfRef (b : Standards.Byte) : Byte := b.toFin

@[simp] theorem byteOfRef_byteToRef (b : Byte) : byteOfRef (byteToRef b) = b := by
  simp [byteOfRef, byteToRef]

@[simp] theorem byteToRef_byteOfRef (b : Standards.Byte) : byteToRef (byteOfRef b) = b := by
  simp [byteOfRef, byteToRef]

@[simp] theorem toNat_byteToRef (b : Byte) : (byteToRef b).toNat = b.val := by
  simp [byteToRef]

@[simp] theorem val_byteOfRef (b : Standards.Byte) : (byteOfRef b).val = b.toNat := by
  simp [byteOfRef]

theorem byteToRef_injective : Function.Injective byteToRef :=
  Function.LeftInverse.injective byteOfRef_byteToRef

theorem byteOfRef_injective : Function.Injective byteOfRef :=
  Function.LeftInverse.injective byteToRef_byteOfRef

/-- Convert a `Cslib` byte list to a `Standards.Bytes` list. -/
def bytesToRef (xs : List Byte) : Standards.Bytes := xs.map byteToRef

/-- Convert a `Standards.Bytes` list to a `Cslib` byte list. -/
def bytesOfRef (xs : Standards.Bytes) : List Byte := xs.map byteOfRef

@[simp] theorem bytesOfRef_bytesToRef (xs : List Byte) : bytesOfRef (bytesToRef xs) = xs := by
  simp [bytesOfRef, bytesToRef, Function.comp_def]

@[simp] theorem bytesToRef_bytesOfRef (xs : Standards.Bytes) : bytesToRef (bytesOfRef xs) = xs := by
  simp [bytesOfRef, bytesToRef, Function.comp_def]

@[simp] theorem length_bytesToRef (xs : List Byte) : (bytesToRef xs).length = xs.length := by
  simp [bytesToRef]

@[simp] theorem length_bytesOfRef (xs : Standards.Bytes) : (bytesOfRef xs).length = xs.length := by
  simp [bytesOfRef]

@[simp] theorem bytesToRef_append (xs ys : List Byte) :
    bytesToRef (xs ++ ys) = bytesToRef xs ++ bytesToRef ys := by
  simp [bytesToRef]

@[simp] theorem bytesOfRef_append (xs ys : Standards.Bytes) :
    bytesOfRef (xs ++ ys) = bytesOfRef xs ++ bytesOfRef ys := by
  simp [bytesOfRef]

@[simp] theorem bytesToRef_take (n : ℕ) (xs : List Byte) :
    bytesToRef (xs.take n) = (bytesToRef xs).take n := by
  simp [bytesToRef]

@[simp] theorem bytesToRef_drop (n : ℕ) (xs : List Byte) :
    bytesToRef (xs.drop n) = (bytesToRef xs).drop n := by
  simp [bytesToRef]

@[simp] theorem bytesOfRef_take (n : ℕ) (xs : Standards.Bytes) :
    bytesOfRef (xs.take n) = (bytesOfRef xs).take n := by
  simp [bytesOfRef]

@[simp] theorem bytesOfRef_drop (n : ℕ) (xs : Standards.Bytes) :
    bytesOfRef (xs.drop n) = (bytesOfRef xs).drop n := by
  simp [bytesOfRef]

theorem bytesToRef_injective : Function.Injective bytesToRef :=
  Function.LeftInverse.injective bytesOfRef_bytesToRef

theorem bytesOfRef_injective : Function.Injective bytesOfRef :=
  Function.LeftInverse.injective bytesToRef_bytesOfRef

/-- Convert `FixedBytes n` to `Standards.Fips204.𝔹 n`. -/
def fixedBytesToRef {n : ℕ} (x : FixedBytes n) : Standards.Fips204.𝔹 n :=
  Vector.ofFn fun i => byteToRef (x i)

/-- Convert `Standards.Fips204.𝔹 n` to `FixedBytes n`. -/
def fixedBytesOfRef {n : ℕ} (x : Standards.Fips204.𝔹 n) : FixedBytes n :=
  fun i => byteOfRef x[i]

@[simp] theorem toList_fixedBytesToRef {n : ℕ} (x : FixedBytes n) :
    (fixedBytesToRef x).toList = bytesToRef x.toList := by
  apply List.ext_getElem (by simp [fixedBytesToRef])
  intro i hi _
  simp [fixedBytesToRef, bytesToRef, FixedBytes.toList]

@[simp] theorem fixedBytesToRef_ofRef {n : ℕ} (x : Standards.Fips204.𝔹 n) :
    fixedBytesToRef (fixedBytesOfRef x) = x := by
  ext1 i hi
  simp [fixedBytesToRef, fixedBytesOfRef]

@[simp] theorem fixedBytesOfRef_toRef {n : ℕ} (x : FixedBytes n) :
    fixedBytesOfRef (fixedBytesToRef x) = x := by
  funext i
  simp [fixedBytesToRef, fixedBytesOfRef]

@[simp] theorem toList_fixedBytesOfRef {n : ℕ} (x : Standards.Fips204.𝔹 n) :
    (fixedBytesOfRef x).toList = bytesOfRef x.toList := by
  apply List.ext_getElem (by simp [FixedBytes.toList])
  intro i hi _
  simp [fixedBytesOfRef, bytesOfRef, FixedBytes.toList]

/-- Convert a `Standards.Fips204.Z q` (`Fin 8380417`) to `ZMod 8380417`. -/
def zOfRef (r : Standards.Fips204.Z Standards.Fips204.q) : ZMod 8380417 := (r.val : ZMod 8380417)

/-- Convert `ZMod 8380417` to `Standards.Fips204.Z q` (`Fin 8380417`). -/
def zToRef (r : ZMod 8380417) : Standards.Fips204.Z Standards.Fips204.q := ⟨r.val, r.val_lt⟩

@[simp] theorem val_zOfRef (r : Standards.Fips204.Z Standards.Fips204.q) : (zOfRef r).val = r.val := by
  rw [zOfRef, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]

@[simp] theorem val_zToRef (r : ZMod 8380417) : (zToRef r).val = r.val := rfl

@[simp] theorem zToRef_zOfRef (r : Standards.Fips204.Z Standards.Fips204.q) : zToRef (zOfRef r) = r := by
  apply Fin.ext
  simp

@[simp] theorem zOfRef_zToRef (r : ZMod 8380417) : zOfRef (zToRef r) = r := by
  rw [zOfRef, val_zToRef, ZMod.natCast_zmod_val]

theorem zOfRef_injective : Function.Injective zOfRef :=
  Function.LeftInverse.injective zToRef_zOfRef

theorem zToRef_injective : Function.Injective zToRef :=
  Function.LeftInverse.injective zOfRef_zToRef

@[simp] theorem zOfRef_zero : zOfRef (0 : Standards.Fips204.Z Standards.Fips204.q) = 0 := rfl

@[simp] theorem zOfRef_add (a b : Standards.Fips204.Z Standards.Fips204.q) : zOfRef (a + b) = zOfRef a + zOfRef b := by
  rw [zOfRef, zOfRef, zOfRef, Fin.val_add, ← Nat.cast_add, ZMod.natCast_mod]

@[simp] theorem zOfRef_sub (a b : Standards.Fips204.Z Standards.Fips204.q) : zOfRef (a - b) = zOfRef a - zOfRef b := by
  apply zToRef_injective
  apply Fin.ext
  simp only [val_zToRef, val_zOfRef, Fin.val_sub, ZMod.val_sub_eq_mod]
  have hb : b.val < 8380417 := b.isLt
  have ha : a.val < 8380417 := a.isLt
  change (8380417 - b.val + a.val) % 8380417 = (a.val + 8380417 - b.val) % 8380417
  congr 1; omega

@[simp] theorem zOfRef_neg (a : Standards.Fips204.Z Standards.Fips204.q) : zOfRef (-a) = -zOfRef a := by
  have h : (-a : Standards.Fips204.Z Standards.Fips204.q) = 0 - a := by
    apply Fin.ext; simp [Fin.val_neg]
  rw [h, zOfRef_sub, zOfRef_zero, zero_sub]

@[simp] theorem zOfRef_mul (a b : Standards.Fips204.Z Standards.Fips204.q) : zOfRef (a * b) = zOfRef a * zOfRef b := by
  rw [zOfRef, zOfRef, zOfRef, Fin.val_mul, ← Nat.cast_mul, ZMod.natCast_mod]

@[simp] theorem zOfRef_mod_int (x : ℤ) :
    zOfRef (Standards.mod x Standards.Fips204.q) = (x : ZMod 8380417) := by
  rw [zOfRef, Standards.val_mod, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (Standards.Fips204.q : ℤ) ≠ 0))]
  exact ZMod.intCast_mod x 8380417

@[simp] theorem zOfRef_one : zOfRef (1 : Standards.Fips204.Z Standards.Fips204.q) = 1 := rfl

@[simp] theorem zOfRef_two : zOfRef (2 : Standards.Fips204.Z Standards.Fips204.q) = 2 := rfl

@[simp] theorem zOfRef_ofNat (n : ℕ) [n.AtLeastTwo] :
    zOfRef (OfNat.ofNat n : Standards.Fips204.Z Standards.Fips204.q) = OfNat.ofNat n := by
  rw [zOfRef]
  change ((n % 8380417 : ℕ) : ZMod 8380417) = (n : ZMod 8380417)
  exact ZMod.natCast_mod n 8380417

/-- Centered remainder `m mod± α` matches `ZMod.valMinAbs` for every positive modulus `α`. -/
theorem modPM_eq_valMinAbs (m : ℤ) (α : ℕ) [NeZero α] :
    Standards.Fips204.modPM m α = (m : ZMod α).valMinAbs := by
  refine Standards.Fips204.modPM_unique (α := α) ?_ ?_
  · obtain ⟨hlo, hhi⟩ := Set.mem_Ioc.mp (ZMod.valMinAbs_mem_Ioc (m : ZMod α))
    have hpos : 0 < α := Nat.pos_of_neZero α
    omega
  · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (ZMod.coe_valMinAbs _)

theorem valMinAbs_zOfRef (r : Standards.Fips204.Z Standards.Fips204.q) :
    (zOfRef r).valMinAbs = Standards.Fips204.modPM r.val Standards.Fips204.q := by
  rw [modPM_eq_valMinAbs, Int.cast_natCast, zOfRef]

/-- Convert a reference polynomial in `Rq`/`Tq` to a `Cslib` `Poly`. -/
def polyOfRef (p : Standards.Fips204.Rq) : Poly := fun j => zOfRef p[j]

/-- Convert a `Cslib` `Poly` to a reference polynomial in `Rq`/`Tq`. -/
def polyToRef (p : Poly) : Standards.Fips204.Rq := Vector.ofFn fun j => zToRef (p j)

@[simp] theorem polyToRef_polyOfRef (p : Standards.Fips204.Rq) : polyToRef (polyOfRef p) = p := by
  ext1 j hj
  simp [polyToRef, polyOfRef]

@[simp] theorem polyOfRef_polyToRef (p : Poly) : polyOfRef (polyToRef p) = p := by
  funext j
  simp [polyToRef, polyOfRef]

@[simp] theorem polyOfRef_zero : polyOfRef (0 : Standards.Fips204.Rq) = 0 := by
  funext j
  change zOfRef (Vector.replicate 256 (0 : Standards.Fips204.Z Standards.Fips204.q))[j] = 0
  simp

@[simp] theorem polyOfRef_add (a b : Standards.Fips204.Rq) : polyOfRef (a + b) = polyOfRef a + polyOfRef b := by
  funext j
  change zOfRef (Vector.zipWith (· + ·) a b)[j] = zOfRef a[j] + zOfRef b[j]
  simp

@[simp] theorem polyOfRef_sub (a b : Standards.Fips204.Rq) : polyOfRef (a - b) = polyOfRef a - polyOfRef b := by
  funext j
  change zOfRef (Vector.zipWith (· - ·) a b)[j] = zOfRef a[j] - zOfRef b[j]
  simp

@[simp] theorem polyOfRef_neg (a : Standards.Fips204.Rq) : polyOfRef (-a) = -polyOfRef a := by
  funext j
  change zOfRef (a.map (-·))[j] = -zOfRef a[j]
  simp

@[simp] theorem polyOfRef_cast (w : Standards.Fips204.R) :
    polyOfRef (Standards.Fips204.R.cast w) = fun j => ((w[j] : ℤ) : ZMod 8380417) := by
  funext j
  simp [polyOfRef, Standards.Fips204.R.cast]

/-- Convert a reference `Vector Rq m` to `Fin m → Poly`. -/
def vecPolyOfRef {m : ℕ} (v : Vector Standards.Fips204.Rq m) : Fin m → Poly :=
  fun i => polyOfRef v[i]

/-- Convert a reference `Vector R m` to `Fin m → Fin 256 → ℤ`. -/
def vecIntOfRef {m : ℕ} (v : Vector Standards.Fips204.R m) : Fin m → Fin 256 → ℤ :=
  fun i j => v[i][j]

/-- Convert a reference `Vector R₂ m` to `Fin m → Fin 256 → Bool`. -/
def vecBoolOfRef {m : ℕ} (v : Vector Standards.Fips204.R₂ m) : Fin m → Fin 256 → Bool :=
  fun i j => v[i][j]

/-- Bit serialization bridge: `Keccak.bytesToBitsLE` equals `Standards.bitsOfBytesLsb ∘ bytesToRef`. -/
theorem bytesToBitsLE_eq_bitsOfBytesLsb (xs : List Byte) :
    Cslib.Crypto.Keccak.bytesToBitsLE xs = Standards.bitsOfBytesLsb (bytesToRef xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change Cslib.Crypto.Keccak.byteBitsLE b ++ Cslib.Crypto.Keccak.bytesToBitsLE xs =
      (Standards.bitsLsb (byteToRef b)).toList ++ Standards.bitsOfBytesLsb (bytesToRef xs)
    rw [ih]
    congr 1

theorem bytesToBitsLE_eq_BytesToBits (xs : List Byte) :
    Cslib.Crypto.Keccak.bytesToBitsLE xs = (Standards.Fips204.BytesToBits (bytesToRef xs)).toList := by
  rw [bytesToBitsLE_eq_bitsOfBytesLsb, Standards.Fips204.BytesToBits_eq]

/-- Parameterized FIPS 202 XOF equivalence bridge between `Cslib`'s `Xofs` and
`Standards.Fips202.Functions`. -/
structure ShakeEquiv (H : Xofs) [F : Standards.Fips202.Functions] : Prop where
  /-- SHAKE128 agrees on all bit-string inputs and all byte-aligned output lengths. -/
  h128 : ∀ (bits : List Bool) (n : ℕ),
    bytesToRef (H.h128.read bits n) = (Standards.Fips204.SHAKE128 bits (8 * n) (ℓ := n) rfl).toList
  /-- SHAKE256 agrees on all bit-string inputs and all byte-aligned output lengths. -/
  h256 : ∀ (bits : List Bool) (n : ℕ),
    bytesToRef (H.h256.read bits n) = (Standards.Fips204.SHAKE256 bits (8 * n) (ℓ := n) rfl).toList

theorem ShakeEquiv.readBytes_h128 {H : Xofs} [F : Standards.Fips202.Functions]
    (h : ShakeEquiv H) (xs : List Byte) (n : ℕ) :
    bytesToRef (H.h128.readBytes xs n) = (Standards.Fips204.G (bytesToRef xs) n).toList := by
  rw [ExtendableOutput.readBytes, h.h128, bytesToBitsLE_eq_bitsOfBytesLsb]; rfl

theorem ShakeEquiv.readBytes_h256 {H : Xofs} [F : Standards.Fips202.Functions]
    (h : ShakeEquiv H) (xs : List Byte) (n : ℕ) :
    bytesToRef (H.h256.readBytes xs n) = (Standards.Fips204.H (bytesToRef xs) n).toList := by
  rw [ExtendableOutput.readBytes, h.h256, bytesToBitsLE_eq_bitsOfBytesLsb]; rfl

/-! ## Section 2: Rounding and Hints (Algorithms 35-40) -/

/-- Algorithm 35 (`Power2Round`): exact equivalence on every `r : Z q`. -/
theorem power2Round_equiv (r : Standards.Fips204.Z Standards.Fips204.q) :
    power2Round 8380417 13 (zOfRef r) = Standards.Fips204.Power2Round r := by
  simp only [power2Round, Standards.Fips204.Power2Round, Standards.Fips204.mod_val, val_zOfRef, modPM_eq_valMinAbs]
  rfl

/-- Algorithm 36 (`Decompose`): exact equivalence on every parameter set and `r : Z q`. -/
theorem decompose_equiv (s : Level) (r : Standards.Fips204.Z Standards.Fips204.q) :
    letI := toParamSet s
    decompose 8380417 s.params.γ₂ (zOfRef r) = Standards.Fips204.Decompose r := by
  cases s <;>
    (simp only [decompose, Standards.Fips204.Decompose, Standards.Fips204.mod_val, val_zOfRef,
      modPM_eq_valMinAbs, Level.params, Params.mldsa44, Params.mldsa65, Params.mldsa87,
      Standards.Fips204.q]; rfl)

/-- Algorithm 37 (`HighBits`): exact equivalence. -/
theorem highBits_equiv (s : Level) (r : Standards.Fips204.Z Standards.Fips204.q) :
    letI := toParamSet s
    highBits 8380417 s.params.γ₂ (zOfRef r) = Standards.Fips204.HighBits r := by
  have h := decompose_equiv s r
  cases s <;> exact congrArg Prod.fst h

/-- Algorithm 38 (`LowBits`): exact equivalence. -/
theorem lowBits_equiv (s : Level) (r : Standards.Fips204.Z Standards.Fips204.q) :
    letI := toParamSet s
    lowBits 8380417 s.params.γ₂ (zOfRef r) = Standards.Fips204.LowBits r := by
  have h := decompose_equiv s r
  cases s <;> exact congrArg Prod.snd h

/-- Algorithm 39 (`MakeHint`): exact equivalence. -/
theorem makeHint_equiv (s : Level) (z r : Standards.Fips204.Z Standards.Fips204.q) :
    letI := toParamSet s
    makeHint 8380417 s.params.γ₂ (zOfRef z) (zOfRef r) = Standards.Fips204.MakeHint z r := by
  have h1 := highBits_equiv s r
  have h2 := highBits_equiv s (r + z)
  rw [zOfRef_add] at h2
  cases s <;> simp only [makeHint, Standards.Fips204.MakeHint, h1, h2]

/-- Algorithm 40 (`UseHint`): exact equivalence. -/
theorem useHint_equiv (s : Level) (h : Bool) (r : Standards.Fips204.Z Standards.Fips204.q) :
    letI := toParamSet s
    useHint 8380417 s.params.γ₂ h (zOfRef r) = Standards.Fips204.UseHint h r := by
  let : Standards.Fips204.ParameterSet := toParamSet s
  have hh := highBits_equiv s r
  have hl := lowBits_equiv s r
  cases s <;> cases h
  all_goals first
    | (simpa [useHint, Standards.Fips204.UseHint, Standards.Fips204.Decompose_eq] using hh)
    | (simp only [useHint, Standards.Fips204.UseHint, Standards.Fips204.Decompose_eq]
       rw [hh, hl]
       simp only [Params.mldsa44, Params.mldsa65, Params.mldsa87, Standards.Fips204.q]
       by_cases hpos : 0 < Standards.Fips204.LowBits r
       · simp only [hpos, ↓reduceIte, Standards.bit_one, true_and, Standards.val_mod]
         rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl
       · have hle : Standards.Fips204.LowBits r ≤ 0 := by omega
         simp only [hpos, hle, ↓reduceIte, Standards.bit_one, true_and, Standards.val_mod]
         rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl)

/-! ## Section 3: BitRev8, NTT, InvNTT, and Negacyclic Ring Arithmetic (Algorithms 41-48) -/

/-- Algorithm 43 (`BitRev8`): exact equivalence on all `m : Fin 256`. -/
theorem bitRev8_equiv (m : Fin 256) : (bitRev8 m).val = Standards.Fips204.BitRev8 m := by
  revert m
  decide +kernel

private theorem two_pow_le_128 (t : Fin 8) : 2 ^ t.val ≤ 128 := by
  revert t; decide

private theorem two_pow_mul_len (t : Fin 9) : 2 ^ t.val * 2 ^ (8 - t.val) = 256 := by
  revert t; decide

private theorem div128_two_pow (t : Fin 8) : 128 / 2 ^ (7 - t.val) = 2 ^ t.val := by
  revert t; decide

private theorem mul_two_pow_sub7 (t : Fin 8) : 2 ^ t.val * (2 * 2 ^ (7 - t.val)) = 256 := by
  revert t; decide

/-- Auxiliary bit-reversal identities for the 8 Cooley-Tukey layers (`t = 0..7`). -/
private theorem bitRev8_layer_spec :
    ∀ t : Fin 8, ∀ b : Fin (2 ^ t.val),
      let len := 2 ^ (7 - t.val)
      Standards.Fips204.BitRev8 ⟨2 ^ t.val + b.val, by
        have := b.isLt; have := two_pow_le_128 t; omega⟩ =
        (2 * (Standards.Fips204.BitRev8 ⟨b.val, by
          have := b.isLt; have := two_pow_le_128 t; omega⟩ / (2 * len)) + 1) * len ∧
      Standards.Fips204.BitRev8 ⟨2 * b.val, by
        have := b.isLt; have := two_pow_le_128 t; omega⟩ / len =
        Standards.Fips204.BitRev8 ⟨b.val, by
          have := b.isLt; have := two_pow_le_128 t; omega⟩ / (2 * len) ∧
      Standards.Fips204.BitRev8 ⟨2 * b.val + 1, by
        have := b.isLt; have := two_pow_le_128 t; omega⟩ / len =
        Standards.Fips204.BitRev8 ⟨b.val, by
          have := b.isLt; have := two_pow_le_128 t; omega⟩ / (2 * len) + 2 ^ t.val := by
  decide +kernel

private theorem zeta_pow_256 : ((1753 : ZMod 8380417) ^ 256) = -1 := by decide +kernel

private theorem zOfRef_zeta (m : Fin 256) :
    zOfRef (Standards.Fips204.zeta m.val) = (1753 : ZMod 8380417) ^ Standards.Fips204.BitRev8 m := by
  simp [Standards.Fips204.zeta, Standards.Fips204.zetas, Standards.Fips204.ζ]

/-- Closed-form invariant after `t` Cooley-Tukey `forward` layers (`0 ≤ t ≤ 8`). -/
private def nttLayerSpec (f : Poly) (t : Fin 9) : Poly :=
  fun x =>
    let len := 2 ^ (8 - t.val)
    let b := x.val / len
    let r := x.val % len
    let exp := (2 * (Standards.Fips204.BitRev8 ⟨b,
      lt_of_le_of_lt (Nat.div_le_self x.val len) x.isLt⟩ / len) + 1) * len
    ∑ u : Fin (2 ^ t.val),
      f ⟨u.val * len + r, by
        have hu := u.isLt
        have hr : r < len := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hmul : 2 ^ t.val * len = 256 := two_pow_mul_len t
        nlinarith⟩ * ((1753 : ZMod 8380417) ^ exp) ^ u.val

private theorem nttLayerSpec_zero (f : Poly) : nttLayerSpec f ⟨0, by decide⟩ = f := by
  funext x
  dsimp only [nttLayerSpec]
  change (∑ u : Fin 1, _) = f x
  rw [Fin.sum_univ_one]
  simp only [Nat.sub_zero, Fin.val_zero, zero_mul, zero_add, pow_zero, mul_one]
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt x.isLt))

private theorem nttLayerSpec_eight (f : Poly) : nttLayerSpec f ⟨8, by decide⟩ = toNTT f := by
  funext i
  dsimp only [nttLayerSpec, toNTT, dft]
  refine Fintype.sum_equiv (finCongr (by decide : 2 ^ 8 = 256)) _ _ fun j => ?_
  have h1 : (⟨j.val * 2 ^ (8 - 8) + i.val % 2 ^ (8 - 8), by
      have hj := j.isLt; simp [Nat.mod_one] at hj ⊢⟩ : Fin 256) =
      finCongr (by decide : 2 ^ 8 = 256) j := by
    apply Fin.ext; simp [Nat.mod_one]
  rw [h1]
  have hi_eq : (⟨i.val / 2 ^ (8 - 8),
      lt_of_le_of_lt (Nat.div_le_self i.val (2 ^ (8 - 8))) i.isLt⟩ : Fin 256) = i := by
    apply Fin.ext; simp
  rw [hi_eq, show 8 - 8 = 0 from rfl, pow_zero, Nat.div_one, mul_one,
    ← bitRev8_equiv i, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  exact congrArg (f (finCongr (by decide) j) * ·) (congrArg ((1753 : ZMod 8380417) ^ ·) (by simp; ring))

private theorem forward_nttLayerSpec (f : Standards.Fips204.Rq) (t : Fin 8) (g : Standards.Fips204.Rq)
    (hg : polyOfRef g = nttLayerSpec (polyOfRef f) ⟨t.val, by omega⟩) :
    polyOfRef (Standards.Fips204.forward g (2 ^ (7 - t.val))) =
      nttLayerSpec (polyOfRef f) ⟨t.val + 1, by omega⟩ := by
  have hlen_pos : 0 < 2 ^ (7 - t.val) := Nat.two_pow_pos _
  have h2len : 2 * 2 ^ (7 - t.val) = 2 ^ (8 - t.val) := by
    rw [← pow_succ', show 7 - t.val + 1 = 8 - t.val by omega]
  have hdiv128 : 128 / 2 ^ (7 - t.val) = 2 ^ t.val := div128_two_pow t
  have hlen_succ : 8 - (t.val + 1) = 7 - t.val := by omega
  have h2t_le : 2 ^ t.val ≤ 128 := two_pow_le_128 t
  have hmul2 : 2 ^ t.val * (2 * 2 ^ (7 - t.val)) = 256 := mul_two_pow_sub7 t
  have hmul1 : 2 ^ (t.val + 1) * 2 ^ (7 - t.val) = 256 := by
    rw [← hlen_succ]; exact two_pow_mul_len ⟨t.val + 1, by omega⟩
  funext x
  set len := 2 ^ (7 - t.val) with hlen_def
  have h2len_pos : 0 < 2 * len := by omega
  set b0 := x.val / (2 * len)
  have hb0_lt : b0 < 2 ^ t.val :=
    (Nat.div_lt_iff_lt_mul h2len_pos).mpr (by have := x.isLt; linarith)
  have hbr := bitRev8_layer_spec t ⟨b0, hb0_lt⟩
  rw [← hlen_def] at hbr
  have hm_lt : 2 ^ t.val + b0 < 256 := by omega
  have hzeta : zOfRef (Standards.Fips204.zeta (128 / len + b0)) =
      (1753 : ZMod 8380417) ^ ((2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len)) + 1) * len) := by
    rw [hdiv128]
    have hz := zOfRef_zeta ⟨2 ^ t.val + b0, hm_lt⟩
    simpa only [hbr.1] using hz
  set z : ZMod 8380417 := (1753 : ZMod 8380417) ^
    ((2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len)) + 1) * len)
  have hz_sq : z ^ 2 = (1753 : ZMod 8380417) ^
      ((2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len)) + 1) * (2 * len)) := by
    rw [← pow_mul]; exact congrArg ((1753 : ZMod 8380417) ^ ·) (by ring)
  have hsplit : ∀ (c : ZMod 8380417) (r : ℕ) (hr : r < len),
      ∑ u : Fin (2 ^ (t.val + 1)),
        polyOfRef f ⟨u.val * len + r, by have := u.isLt; nlinarith⟩ * c ^ u.val =
      (∑ u : Fin (2 ^ t.val),
        polyOfRef f ⟨u.val * (2 * len) + r, by have := u.isLt; nlinarith⟩ * (c ^ 2) ^ u.val) +
      c * (∑ u : Fin (2 ^ t.val),
        polyOfRef f ⟨u.val * (2 * len) + (r + len), by have := u.isLt; nlinarith⟩ * (c ^ 2) ^ u.val) := by
    intro c r hr
    let e : Fin (2 ^ t.val) × Fin 2 ≃ Fin (2 ^ (t.val + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hval : (e (u, 0)).val = 2 * u.val := by
        simp [e, finProdFinEquiv_apply_val, mul_comm]
      simp only [hval, pow_mul]
      exact congrArg (· * (c ^ 2) ^ u.val) (congrArg (polyOfRef f) (Fin.ext (by dsimp; ring)))
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hval : (e (u, 1)).val = 2 * u.val + 1 := by
        simp [e, finProdFinEquiv_apply_val]; omega
      simp only [hval, pow_succ, pow_mul]
      have hidx : (2 * u.val + 1) * len + r = u.val * (2 * len) + (r + len) := by ring
      have hlt2 : u.val * (2 * len) + (r + len) < 256 := by have := u.isLt; nlinarith
      rw [show (⟨(2 * u.val + 1) * len + r, by omega⟩ : Fin 256) =
        ⟨u.val * (2 * len) + (r + len), hlt2⟩ from Fin.ext hidx]
      ring
  simp only [polyOfRef, Standards.Fips204.forward, Standards.Fips204.layer, Vector.getElem_ofFn, Fin.getElem_fin]
  split_ifs with hrem
  · -- Lower half: `x % (2 * len) < len`, block `2 * b0`
    have hx_lt : x.val + len < 256 := by
      have : x.val = b0 * (2 * len) + x.val % (2 * len) := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod x.val (2 * len)).symm
      nlinarith
    rw [Standards.Fips204.entry_eq _ _ x.isLt, Standards.Fips204.entry_eq _ _ hx_lt, zOfRef_add, zOfRef_mul, hzeta]
    have hg1 := congrFun hg x
    have hg2 := congrFun hg ⟨x.val + len, hx_lt⟩
    simp only [polyOfRef, Fin.getElem_fin] at hg1 hg2
    rw [hg1, hg2]
    have hdiv1 : x.val / 2 ^ (8 - t.val) = b0 := by rw [← h2len]
    have hdiv2 : (x.val + len) / 2 ^ (8 - t.val) = b0 := by
      rw [← h2len]
      have hx_eq : x.val = 2 * len * b0 + x.val % (2 * len) := (Nat.div_add_mod x.val (2 * len)).symm
      rw [show x.val + len = 2 * len * b0 + (x.val % (2 * len) + len) by omega,
        Nat.mul_add_div h2len_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hx_eq_len : x.val = len * (2 * b0) + x.val % (2 * len) := by
      have hdm : x.val = 2 * len * b0 + x.val % (2 * len) := (Nat.div_add_mod x.val (2 * len)).symm
      have : 2 * len * b0 = len * (2 * b0) := by ring
      omega
    have hmod1 : x.val % 2 ^ (8 - t.val) = x.val % len := by
      rw [← h2len]
      conv_rhs => rw [hx_eq_len]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hmod2 : (x.val + len) % 2 ^ (8 - t.val) = x.val % len + len := by
      rw [← h2len]
      have hx_eq : x.val = 2 * len * b0 + x.val % (2 * len) := (Nat.div_add_mod x.val (2 * len)).symm
      rw [show x.val + len = 2 * len * b0 + (x.val % (2 * len) + len) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have : x.val % (2 * len) = x.val % len := by rw [← hmod1, h2len]
      omega
    have hx_div_len : x.val / len = 2 * b0 := by
      rw [hx_eq_len, Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt hrem, add_zero]
    simp only [nttLayerSpec, hlen_succ, ← hlen_def, hx_div_len, hbr.2.1]
    rw [hsplit z (x.val % len) (Nat.mod_lt _ hlen_pos), hz_sq]
    simp only [hdiv1, hdiv2, hmod1, hmod2]
    simp only [← h2len]
  · -- Upper half: `len ≤ x % (2 * len) < 2 * len`, block `2 * b0 + 1`
    have hge : len ≤ x.val % (2 * len) := Nat.le_of_not_lt hrem
    have hsub_lt : x.val - len < 256 := by omega
    rw [Standards.Fips204.entry_eq _ _ hsub_lt, Standards.Fips204.entry_eq _ _ x.isLt, zOfRef_sub, zOfRef_mul, hzeta]
    have hg1 := congrFun hg ⟨x.val - len, hsub_lt⟩
    have hg2 := congrFun hg x
    simp only [polyOfRef, Fin.getElem_fin] at hg1 hg2
    rw [hg1, hg2]
    have hx_eq : x.val = 2 * len * b0 + x.val % (2 * len) := (Nat.div_add_mod x.val (2 * len)).symm
    have hx_mod_lt : x.val % (2 * len) < 2 * len := Nat.mod_lt _ h2len_pos
    have hmul_eq : len * (2 * b0 + 1) = 2 * len * b0 + len := by ring
    have hdiv1 : (x.val - len) / 2 ^ (8 - t.val) = b0 := by
      rw [← h2len, show x.val - len = 2 * len * b0 + (x.val % (2 * len) - len) by omega,
        Nat.mul_add_div h2len_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv2 : x.val / 2 ^ (8 - t.val) = b0 := by rw [← h2len]
    have hmod_len : x.val % len = x.val % (2 * len) - len := by
      conv_lhs => rw [show x.val = len * (2 * b0 + 1) + (x.val % (2 * len) - len) by omega]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod1 : (x.val - len) % 2 ^ (8 - t.val) = x.val % len := by
      rw [← h2len, show x.val - len = 2 * len * b0 + (x.val % (2 * len) - len) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), hmod_len]
    have hmod2 : x.val % 2 ^ (8 - t.val) = x.val % len + len := by
      rw [← h2len]; omega
    have hx_div_len : x.val / len = 2 * b0 + 1 := by
      rw [show x.val = len * (2 * b0 + 1) + (x.val % (2 * len) - len) by omega,
        Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hneg_z : ((1753 : ZMod 8380417) ^
        ((2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len) + 2 ^ t.val) + 1) * len)) = -z := by
      have hexp : (2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len) + 2 ^ t.val) + 1) * len =
          (2 * (Standards.Fips204.BitRev8 ⟨b0, by omega⟩ / (2 * len)) + 1) * len + 256 := by
        linarith
      rw [hexp, pow_add, zeta_pow_256, mul_neg_one]
    simp only [nttLayerSpec, hlen_succ, ← hlen_def, hx_div_len, hbr.2.2, hneg_z]
    rw [hsplit (-z) (x.val % len) (Nat.mod_lt _ hlen_pos), neg_sq, hz_sq, neg_mul, ← sub_eq_add_neg]
    simp only [hdiv1, hdiv2, hmod1, hmod2]
    simp only [← h2len]

/-- Algorithm 41 (`NTT`): exact equivalence between iterative Cooley-Tukey `Standards.Fips204.NTT`
and the direct evaluation transform `Cslib.Crypto.MLDSA.FIPS204.toNTT`. -/
theorem ntt_equiv (w : Standards.Fips204.Rq) :
    polyOfRef (Standards.Fips204.NTT w) = toNTT (polyOfRef w) := by
  rw [Standards.Fips204.NTT_eq, ← nttLayerSpec_eight]
  have step (k : Fin 8) (g : Standards.Fips204.Rq)
      (hg : polyOfRef g = nttLayerSpec (polyOfRef w) ⟨k.val, by omega⟩) :=
    forward_nttLayerSpec w k g hg
  have h0 : polyOfRef w = nttLayerSpec (polyOfRef w) ⟨0, by decide⟩ := (nttLayerSpec_zero _).symm
  have h1 := step ⟨0, by decide⟩ _ h0
  have h2 := step ⟨1, by decide⟩ _ h1
  have h3 := step ⟨2, by decide⟩ _ h2
  have h4 := step ⟨3, by decide⟩ _ h3
  have h5 := step ⟨4, by decide⟩ _ h4
  have h6 := step ⟨5, by decide⟩ _ h5
  have h7 := step ⟨6, by decide⟩ _ h6
  have h8 := step ⟨7, by decide⟩ _ h7
  exact h8

/-- Each Gentleman-Sande `backward` layer cancels the matching Cooley-Tukey `forward` layer up
to a factor of 2. -/
private theorem zeta_backward_cancel :
    ∀ k : Fin 8, ∀ b : Fin (2 ^ k.val),
      let len := 2 ^ (7 - k.val)
      Standards.Fips204.zeta (128 / len + b.val) * (-Standards.Fips204.zeta (256 / len - (b.val + 1))) = (1 : Standards.Fips204.Z Standards.Fips204.q) := by
  decide +kernel

private theorem backward_forward (k : Fin 8) (f : Standards.Fips204.Rq) :
    let len := 2 ^ (7 - k.val)
    Standards.Fips204.backward (Standards.Fips204.forward f len) len = f.map ((2 : Standards.Fips204.Z Standards.Fips204.q) * ·) := by
  intro len
  have hmul : 2 ^ k.val * (2 * len) = 256 := mul_two_pow_sub7 k
  have hlen_pos : 0 < len := Nat.two_pow_pos _
  have h2len_pos : 0 < 2 * len := by omega
  ext1 x hx
  simp only [Standards.Fips204.backward, Standards.Fips204.forward, Standards.Fips204.layer, Vector.getElem_ofFn, Vector.getElem_map]
  set b := x / (2 * len)
  have hb : b < 2 ^ k.val := (Nat.div_lt_iff_lt_mul h2len_pos).mpr (by rw [hmul]; exact hx)
  split_ifs with hrem
  · have hx_lt : x + len < 256 := by
      have hdm : x = 2 * len * b + x % (2 * len) := (Nat.div_add_mod x (2 * len)).symm
      have hble : (b + 1) * (2 * len) ≤ 2 ^ k.val * (2 * len) := Nat.mul_le_mul_right _ hb
      rw [hmul] at hble
      have : (b + 1) * (2 * len) = 2 * len * b + 2 * len := by ring
      omega
    have hdiv2 : (x + len) / (2 * len) = b := by
      have : x = 2 * len * b + x % (2 * len) := (Nat.div_add_mod x (2 * len)).symm
      rw [show x + len = 2 * len * b + (x % (2 * len) + len) by omega,
        Nat.mul_add_div h2len_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hrem2 : ¬ (x + len) % (2 * len) < len := by
      have : x = 2 * len * b + x % (2 * len) := (Nat.div_add_mod x (2 * len)).symm
      rw [show x + len = 2 * len * b + (x % (2 * len) + len) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    rw [Standards.Fips204.entry_eq _ _ hx, Standards.Fips204.entry_eq _ _ hx_lt]
    simp only [Vector.getElem_ofFn, hrem, hrem2, ↓reduceIte, hdiv2, Nat.add_sub_cancel,
      Standards.Fips204.entry_eq _ _ hx, Standards.Fips204.entry_eq _ _ hx_lt]
    apply zOfRef_injective
    simp only [zOfRef_add, zOfRef_sub, zOfRef_mul, zOfRef_two]
    ring
  · have hsub_lt : x - len < 256 := by omega
    have hge : len ≤ x % (2 * len) := Nat.le_of_not_lt hrem
    have hdm : x = 2 * len * b + x % (2 * len) := (Nat.div_add_mod x (2 * len)).symm
    have hdiv1 : (x - len) / (2 * len) = b := by
      have : x % (2 * len) < 2 * len := Nat.mod_lt _ h2len_pos
      rw [show x - len = 2 * len * b + (x % (2 * len) - len) by omega,
        Nat.mul_add_div h2len_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hrem1 : (x - len) % (2 * len) < len := by
      have : x % (2 * len) < 2 * len := Nat.mod_lt _ h2len_pos
      rw [show x - len = 2 * len * b + (x % (2 * len) - len) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have hadd_sub : x - len + len = x := by omega
    rw [Standards.Fips204.entry_eq _ _ hsub_lt, Standards.Fips204.entry_eq _ _ hx]
    simp only [Vector.getElem_ofFn, hrem, hrem1, ↓reduceIte, hdiv1, hadd_sub,
      Standards.Fips204.entry_eq _ _ hsub_lt, Standards.Fips204.entry_eq _ _ hx]
    have hcan := congrArg zOfRef (zeta_backward_cancel k ⟨b, hb⟩)
    simp only [zOfRef_mul, zOfRef_neg, zOfRef_one] at hcan
    apply zOfRef_injective
    simp only [zOfRef_add, zOfRef_sub, zOfRef_mul, zOfRef_neg, zOfRef_two]
    linear_combination 2 * zOfRef f[x] * hcan

private theorem backward_map_mul (c : Standards.Fips204.Z Standards.Fips204.q) (len : ℕ) (f : Standards.Fips204.Rq) :
    Standards.Fips204.backward (f.map (c * ·)) len = (Standards.Fips204.backward f len).map (c * ·) := by
  ext1 x hx
  simp only [Standards.Fips204.backward, Standards.Fips204.layer, Vector.getElem_ofFn, Vector.getElem_map]
  have hentry (k : ℕ) : Standards.Fips204.entry (f.map (c * ·)) k = c * Standards.Fips204.entry f k := by
    by_cases hk : k < 256
    · simp [Standards.Fips204.entry_eq, hk]
    · simp [Standards.Fips204.entry, hk]
  split_ifs <;> (rw [hentry, hentry]; apply zOfRef_injective; simp; ring)

theorem ref_NTTinv_NTT (f : Standards.Fips204.Rq) : Standards.Fips204.NTTinv (Standards.Fips204.NTT f) = f := by
  rw [Standards.Fips204.NTT_eq, Standards.Fips204.NTTinv_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  have h7 := backward_forward ⟨7, by decide⟩
  have h6 := backward_forward ⟨6, by decide⟩
  have h5 := backward_forward ⟨5, by decide⟩
  have h4 := backward_forward ⟨4, by decide⟩
  have h3 := backward_forward ⟨3, by decide⟩
  have h2 := backward_forward ⟨2, by decide⟩
  have h1 := backward_forward ⟨1, by decide⟩
  have h0 := backward_forward ⟨0, by decide⟩
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [h7, h6, h5, h4, h3, h2, h1, h0, backward_map_mul]
  ext1 x hx
  simp only [Vector.getElem_map]
  apply zOfRef_injective
  simp only [zOfRef_mul, zOfRef_two]
  have h8 : zOfRef (8347681 : Standards.Fips204.Z Standards.Fips204.q) = 8347681 := rfl
  rw [h8]
  have hinv : (8347681 : ZMod 8380417) * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 2))))))) = 1 := by
    decide +kernel
  linear_combination zOfRef f[x] * hinv

/-- Algorithm 42 (`NTTinv`): exact equivalence between iterative Gentleman-Sande
`Standards.Fips204.NTTinv` and `Cslib.Crypto.MLDSA.FIPS204.fromNTT`. -/
theorem nttInv_equiv (ŵ : Standards.Fips204.Tq) :
    (fromNTT (polyOfRef ŵ)).get = polyOfRef (Standards.Fips204.NTTinv ŵ) := by
  have h1 : Standards.Fips204.NTT (polyToRef (fromNTT (polyOfRef ŵ)).get) = ŵ := by
    have h2 := ntt_equiv (polyToRef (fromNTT (polyOfRef ŵ)).get)
    rw [polyOfRef_polyToRef, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT] at h2
    have h2' := congrArg polyToRef h2
    rw [polyToRef_polyOfRef, polyToRef_polyOfRef] at h2'
    exact h2'
  have h3 := congrArg (fun v => polyOfRef (Standards.Fips204.NTTinv v)) h1
  rw [ref_NTTinv_NTT, polyOfRef_polyToRef] at h3
  exact h3

/-- `toNTT` maps negacyclic polynomial multiplication to pointwise multiplication. -/
theorem toNTT_negacyclicMul (a b : Poly) (i : Fin 256) :
    toNTT (negacyclicMul a b) i = toNTT a i * toNTT b i := by
  have hto (p : Poly) : toNTT p i = ∑ k : Fin 256, p k * (nttNode (bitRev8 i)) ^ k.val := by
    simp only [toNTT, dft, nttNode]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
    exact congrArg (p k * ·) (congrArg ((1753 : ZMod 8380417) ^ ·) (by ring))
  rw [hto, hto, hto, Finset.sum_mul_sum]
  set r : ZMod 8380417 := nttNode (bitRev8 i)
  have hr256 : r ^ 256 = -1 := Cslib.Crypto.MLDSA.FIPS204.nttNode_pow (bitRev8 i)
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let e : Fin 256 ≃ Fin 256 := Equiv.addRight j
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [e, Equiv.coe_addRight]
  by_cases hkj : k.val + j.val < 256
  · have hval : (k + j : Fin 256).val = k.val + j.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hkj]
    have hle : j.val ≤ k.val + j.val := by omega
    simp only [hval, hle, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rw [pow_add]; ring
  · have hval : (k + j : Fin 256).val = k.val + j.val - 256 := by
      rw [Fin.val_add]
      have hk := k.isLt; have hj := j.isLt
      have hsum : k.val + j.val = (k.val + j.val - 256) + 256 := by omega
      conv_lhs => rw [hsum]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : ¬ j.val ≤ (k + j : Fin 256).val := by have := k.isLt; omega
    have hsub : 256 + (k + j : Fin 256).val - j.val = k.val := by omega
    simp only [hlt, ↓reduceDIte, hsub, Fin.eta]
    have hpow : r ^ k.val * r ^ j.val = -(r ^ (k.val + j.val - 256)) := by
      rw [← pow_add]
      have hsum : k.val + j.val = 256 + (k.val + j.val - 256) := by omega
      conv_lhs => rw [hsum]
      rw [pow_add, hr256, neg_one_mul]
    rw [hval]
    linear_combination -(a k * b j * hpow)

/-- Algorithm 45 (`MultiplyNTT`): inverse-NTT of pointwise product equals `negacyclicMul`. -/
theorem multiplyNTT_equiv (â bh : Standards.Fips204.Tq) :
    polyOfRef (Standards.Fips204.NTTinv (Standards.Fips204.MultiplyNTT â bh)) =
      negacyclicMul (polyOfRef (Standards.Fips204.NTTinv â)) (polyOfRef (Standards.Fips204.NTTinv bh)) := by
  have hinv (x : Standards.Fips204.Tq) : toNTT (polyOfRef (Standards.Fips204.NTTinv x)) = polyOfRef x := by
    rw [← nttInv_equiv, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT]
  have hprod : toNTT (negacyclicMul (polyOfRef (Standards.Fips204.NTTinv â)) (polyOfRef (Standards.Fips204.NTTinv bh))) =
      polyOfRef (Standards.Fips204.MultiplyNTT â bh) := by
    funext i
    rw [toNTT_negacyclicMul, hinv, hinv]
    simp [polyOfRef, Standards.Fips204.MultiplyNTT]
  rw [← nttInv_equiv, ← hprod]
  exact Cslib.Crypto.MLDSA.FIPS204.fromNTT_toNTT _

/-- Algorithm 47 (`ScalarVectorNTT`) followed by `NTTinv` equals coefficientwise `negacyclicMul`. -/
theorem scalarVectorNTT_equiv {m : ℕ} (c : Standards.Fips204.Rq) (v : Vector Standards.Fips204.Rq m) (i : Fin m) :
    polyOfRef (Standards.Fips204.NTTinv (Standards.Fips204.ScalarVectorNTT (Standards.Fips204.NTT c) (v.map Standards.Fips204.NTT))[i]) =
      negacyclicMul (polyOfRef c) (polyOfRef v[i]) := by
  simp only [Standards.Fips204.getElem_ScalarVectorNTT, Vector.getElem_map, Fin.getElem_fin,
    multiplyNTT_equiv, ref_NTTinv_NTT]

/-- Algorithm 48 (`MatrixVectorNTT`) followed by `NTTinv` equals `moduleSISMap` on the
inverse-NTT matrix `NTTinv Â`. -/
theorem matrixVectorNTT_equiv {k ℓ : ℕ} (Â : Vector (Vector Standards.Fips204.Tq ℓ) k) (v : Vector Standards.Fips204.Rq ℓ)
    (i : Fin k) :
    polyOfRef (Standards.Fips204.NTTinv (Standards.Fips204.MatrixVectorNTT Â (v.map Standards.Fips204.NTT))[i]) =
      moduleSISMap (Matrix.of fun r c => polyOfRef (Standards.Fips204.NTTinv Â[r][c])) (vecPolyOfRef v) i := by
  have hlin_add (x y : Standards.Fips204.Tq) :
      polyOfRef (Standards.Fips204.NTTinv (x + y)) = polyOfRef (Standards.Fips204.NTTinv x) + polyOfRef (Standards.Fips204.NTTinv y) := by
    have h : toNTT (polyOfRef (Standards.Fips204.NTTinv x) + polyOfRef (Standards.Fips204.NTTinv y)) = polyOfRef (x + y) := by
      funext j
      simp only [toNTT, dft, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hx : toNTT (polyOfRef (Standards.Fips204.NTTinv x)) j = polyOfRef x j := by
        rw [← nttInv_equiv, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT]
      have hy : toNTT (polyOfRef (Standards.Fips204.NTTinv y)) j = polyOfRef y j := by
        rw [← nttInv_equiv, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT]
      simpa only [toNTT, dft, polyOfRef_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy
    rw [← nttInv_equiv, ← h]
    exact Cslib.Crypto.MLDSA.FIPS204.fromNTT_toNTT _
  have hlin_zero : polyOfRef (Standards.Fips204.NTTinv 0) = 0 := by
    have h : toNTT (0 : Poly) = polyOfRef 0 := by
      funext j; simp [toNTT, dft]
    rw [← nttInv_equiv, ← h]
    exact Cslib.Crypto.MLDSA.FIPS204.fromNTT_toNTT _
  have hfold (l : List (Fin ℓ)) (acc : Standards.Fips204.Tq) :
      polyOfRef (Standards.Fips204.NTTinv (l.foldl (fun w j => w + Standards.Fips204.MultiplyNTT Â[i.val][j] (v.map Standards.Fips204.NTT)[j]) acc)) =
        polyOfRef (Standards.Fips204.NTTinv acc) +
          (l.map fun j => negacyclicMul (polyOfRef (Standards.Fips204.NTTinv Â[i.val][j])) (polyOfRef v[j])).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons, ih, hlin_add, List.map_cons, List.sum_cons]
      simp only [Vector.getElem_map, Fin.getElem_fin, multiplyNTT_equiv, ref_NTTinv_NTT]
      abel
  rw [Fin.getElem_fin, Standards.Fips204.getElem_MatrixVectorNTT, hfold, hlin_zero, zero_add]
  simp only [moduleSISMap, Matrix.of_apply, vecPolyOfRef, Fin.getElem_fin]
  rw [← List.sum_ofFn, List.ofFn_eq_map]

/-! ## Section 4: Bit Packing, Key & Signature Codecs, and Pure-Mode Framing (Algorithms 9-28) -/

/-- `BitString.lowBits` agrees with `Standards.Fips204.IntegerToBits`. -/
theorem lowBits_eq_IntegerToBits (width x : ℕ) :
    Cslib.BitString.lowBits width x = (Standards.Fips204.IntegerToBits x width).toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Cslib.BitString.lowBits]

/-- `BitString.lsbValue` agrees with `Standards.natOfBitsLsb` and `BitsToInteger`. -/
theorem lsbValue_eq_natOfBitsLsb (w : List Bool) :
    Cslib.BitString.lsbValue w = Standards.natOfBitsLsb w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [Cslib.BitString.lsbValue, Standards.natOfBitsLsb, ih]

theorem lsbValue_eq_BitsToInteger {α : ℕ} (y : Vector Bool α) :
    Cslib.BitString.lsbValue y.toList = Standards.Fips204.BitsToInteger y := by
  rw [lsbValue_eq_natOfBitsLsb, Standards.Fips204.BitsToInteger_eq]

/-- `packCoeffs` on a single polynomial matches `Standards.Fips204.pack` (Algorithms 16 & 17 core). -/
theorem packCoeffs_one_eq_pack (width : ℕ) (coeff : Fin 256 → ℕ) :
    bytesToRef (packCoeffs width (fun (_ : Fin 1) j => coeff j)) =
      (Standards.Fips204.pack width (Vector.ofFn coeff)).toList := by
  apply Standards.bitsOfBytesLsb_inj
  rw [← bytesToBitsLE_eq_bitsOfBytesLsb]
  have hbits_len :
      (((List.finRange 1).flatMap fun _ : Fin 1 =>
        (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff j)).length) =
        256 * width := by
    have hinner : ((List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff j)).length =
        256 * width := by
      rw [List.length_flatMap]
      simp only [Cslib.BitString.length_lowBits, List.map_const', List.length_finRange,
        List.sum_replicate, smul_eq_mul]
    rw [List.length_flatMap]
    simp only [hinner, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, one_mul]
  have hdiv8 : 8 ∣ ((List.finRange 1).flatMap fun _ : Fin 1 =>
      (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff j)).length := by
    rw [hbits_len]; exact ⟨32 * width, by ring⟩
  rw [packCoeffs, Cslib.Crypto.Keccak.bytesToBitsLE_toChunks hdiv8]
  rw [← Standards.Fips204.BytesToBits_eq]
  apply List.ext_getElem (by simp [hbits_len]; omega)
  intro t ht _
  have ht' : t < 256 * width := by omega
  have hwidth_pos : 0 < width := by
    by_contra h0
    have : width = 0 := by omega
    subst this; omega
  have hdiv_lt : t / width < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hrhs : (Standards.Fips204.BytesToBits (Standards.Fips204.pack width (Vector.ofFn coeff)).toList).toList[t] =
      (coeff ⟨t / width, hdiv_lt⟩).testBit (t % width) := by
    simp only [Vector.getElem_toList, Standards.Fips204.getElem_BytesToBits]
    have hpack : (Standards.Fips204.pack width (Vector.ofFn coeff))[t / 8][t % 8] =
        ((Vector.ofFn coeff)[t / width]'hdiv_lt).testBit (t % width) := by
      simp [Standards.Fips204.pack, Standards.Fips204.getElem_BitsToBytes, Nat.div_add_mod, ht', Vector.getElem_flatMap]
    simpa [Vector.getElem_ofFn] using hpack
  rw [hrhs]
  have hflat : ((List.finRange 1).flatMap fun _ : Fin 1 =>
      (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff j)) =
      (List.ofFn fun j : Fin 256 => Cslib.BitString.lowBits width (coeff j)).flatten := by
    rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_def, List.ofFn_eq_map]
  simp only [hflat]
  have hrow := Cslib.BitString.listRow_flatten_ofFn
    (fun j : Fin 256 => Cslib.BitString.lowBits width (coeff j))
    (fun _ => Cslib.BitString.length_lowBits _ _)
    ⟨t / width, hdiv_lt⟩
  have hget := congrArg (·[t % width]?) hrow
  have hdrop : (List.ofFn fun j : Fin 256 => Cslib.BitString.lowBits width (coeff j)).flatten.length =
      256 * width := by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def,
      Cslib.BitString.length_lowBits, List.ofFn_const, List.sum_replicate, smul_eq_mul]
  have hrem_le : width ≤
      ((List.ofFn fun j : Fin 256 => Cslib.BitString.lowBits width (coeff j)).flatten.drop
        (t / width * width)).length := by
    rw [List.length_drop, hdrop]
    have h1 : (t / width + 1) * width ≤ 256 * width := Nat.mul_le_mul_right width hdiv_lt
    have h2 : (t / width + 1) * width = t / width * width + width := by ring
    omega
  rw [Cslib.BitString.listRow, List.take_append_of_le_length hrem_le] at hget
  have hidx_eq : t / width * width + t % width = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t width
  simp only [List.getElem?_take, Nat.mod_lt t hwidth_pos, ↓reduceIte, List.getElem?_drop, hidx_eq] at hget
  rw [List.getElem?_eq_getElem (show t < _ by rw [hdrop]; exact ht')] at hget
  simp only [Cslib.BitString.lowBits, List.getElem?_map, List.getElem?_range,
    Nat.mod_lt t hwidth_pos, Option.map_some] at hget
  exact Option.some.inj hget

/-- Multi-row `packCoeffs` equals flattening per-row `Standards.Fips204.pack`. -/
theorem packCoeffs_eq_flatten_pack {rows : ℕ} (width : ℕ) (coeff : Fin rows → Fin 256 → ℕ) :
    bytesToRef (packCoeffs width coeff) =
      (Vector.ofFn fun i : Fin rows => Standards.Fips204.pack width (Vector.ofFn (coeff i))).flatten.toList := by
  apply Standards.bitsOfBytesLsb_inj
  rw [← bytesToBitsLE_eq_bitsOfBytesLsb]
  have hinner (i : Fin rows) :
      ((List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff i j)).length =
        256 * width := by
    rw [List.length_flatMap]
    simp only [Cslib.BitString.length_lowBits, List.map_const', List.length_finRange,
      List.sum_replicate, smul_eq_mul]
  have hlen : ((List.finRange rows).flatMap fun i : Fin rows =>
      (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff i j)).length =
      rows * (256 * width) := by
    rw [List.length_flatMap]
    simp only [hinner, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  have hdiv8 : 8 ∣ ((List.finRange rows).flatMap fun i : Fin rows =>
      (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff i j)).length := by
    rw [hlen]; exact ⟨rows * (32 * width), by ring⟩
  rw [packCoeffs, Cslib.Crypto.Keccak.bytesToBitsLE_toChunks hdiv8]
  have hflat_toList {m n : ℕ} {α : Type} (v : Vector (Vector α n) m) :
      v.flatten.toList = (v.toList.map Vector.toList).flatten := by
    cases v with | mk a ha =>
      simp only [Vector.flatten, Vector.toList_mk, Array.toList_flatten, Array.toList_map,
        List.map_map]; rfl
  have hflatMap_flatten {α β : Type} (f : α → List β) (ls : List (List α)) :
      ls.flatten.flatMap f = (ls.map (List.flatMap f)).flatten := by
    induction ls with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hflat_toList, Standards.bitsOfBytesLsb, hflatMap_flatten]
  have hrow_bits (i : Fin rows) :
      ((List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff i j)) =
        Standards.bitsOfBytesLsb (Standards.Fips204.pack width (Vector.ofFn (coeff i))).toList := by
    have h1 := congrArg Standards.bitsOfBytesLsb (packCoeffs_one_eq_pack width (coeff i))
    rw [← bytesToBitsLE_eq_bitsOfBytesLsb, packCoeffs] at h1
    have hd : 8 ∣ ((List.finRange 1).flatMap fun _ : Fin 1 =>
        (List.finRange 256).flatMap fun j => Cslib.BitString.lowBits width (coeff i j)).length := by
      rw [List.length_flatMap]
      simp only [hinner i, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, one_mul]
      exact ⟨32 * width, by ring⟩
    rw [Cslib.Crypto.Keccak.bytesToBitsLE_toChunks hd] at h1
    simpa [show List.finRange 1 = [0] from rfl] using h1
  rw [Vector.toList_ofFn, List.map_ofFn, List.map_ofFn, List.flatMap_def, ← List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, Function.comp_apply]
  exact hrow_bits ⟨i, by simpa using hi⟩

/-- `unpackCoeff` on a multi-row packed byte list matches `Standards.Fips204.unpack`. -/
theorem unpackCoeff_eq_unpack {rows : ℕ} (width : ℕ)
    (v : Vector (Standards.Fips204.𝔹 (32 * width)) rows) (i : Fin rows) (j : Fin 256) :
    unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef v.flatten.toList))
      width (256 * i.val + j.val) = (Standards.Fips204.unpack width v[i])[j] := by
  rw [unpackCoeff, bytesToBitsLE_eq_BytesToBits, bytesToRef_bytesOfRef,
    Standards.Fips204.unpack, Fin.getElem_fin, Vector.getElem_ofFn, ← lsbValue_eq_BitsToInteger]
  congr 1
  have hbits_len : (Standards.Fips204.BytesToBits v.flatten.toList).toList.length = 8 * (rows * (32 * width)) := by
    simp
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hbits_len, Vector.length_toList]
    have hi := i.isLt; have hj := j.isLt
    have h1 : 256 * i.val + j.val + 1 ≤ 256 * rows := by omega
    have h2 : (256 * i.val + j.val + 1) * width ≤ 256 * rows * width := Nat.mul_le_mul_right width h1
    have h3 : 8 * (rows * (32 * width)) = 256 * rows * width := by ring
    have h4 : (256 * i.val + j.val + 1) * width = width * (256 * i.val + j.val) + width := by ring
    exact Nat.min_eq_left (by omega)
  · intro t ht _
    have ht' : t < width := by simp only [List.length_take] at ht; omega
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_ofFn,
      Standards.Fips204.getElem_BytesToBits]
    have hidx : width * (256 * i.val + j.val) + t = i.val * (256 * width) + (j.val * width + t) := by
      ring
    have hdiv : (width * (256 * i.val + j.val) + t) / 8 =
        i.val * (32 * width) + (j.val * width + t) / 8 := by
      rw [hidx, show i.val * (256 * width) = 8 * (i.val * (32 * width)) by ring,
        Nat.mul_add_div (by decide : 0 < 8)]
    have hmod : (width * (256 * i.val + j.val) + t) % 8 = (j.val * width + t) % 8 := by
      rw [hidx, show i.val * (256 * width) = 8 * (i.val * (32 * width)) by ring,
        Nat.mul_add_mod]
    simp only [hdiv, hmod, Vector.getElem_flatten]
    have hdiv_lt : (j.val * width + t) / 8 < 32 * width := by
      have hj := j.isLt
      have : j.val * width + t < 256 * width := by nlinarith
      omega
    have hpos : 0 < 32 * width := by omega
    simp only [Nat.mul_comm i.val (32 * width), Nat.mul_add_div hpos, Nat.mul_add_mod,
      Nat.div_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hdiv_lt, add_zero, Fin.getElem_fin]

/-- Algorithm 16 (`SimpleBitPack`): exact equivalence. -/
theorem simpleBitPack_equiv (w : Standards.Fips204.R) (b : ℕ) (hw : Standards.Fips204.Within 0 b w) :
    bytesToRef (packCoeffs (Standards.Fips204.bitlen b) (fun (_ : Fin 1) j => (w[j]).toNat)) =
      (Standards.Fips204.SimpleBitPack w b hw).toList := by
  rw [Standards.Fips204.SimpleBitPack_eq, packCoeffs_one_eq_pack]
  refine congrArg Vector.toList (congrArg (Standards.Fips204.pack _) ?_)
  ext1 j hj; simp

/-- Algorithm 17 (`BitPack`): exact equivalence for `packSigned` on a single polynomial. -/
theorem bitPack_equiv (w : Standards.Fips204.R) (a b : ℕ) (hw : Standards.Fips204.Within (-a) b w)
    (hsmall : ∀ j : Fin 256, 2 * |w[j]| < 8380417) :
    bytesToRef (packSigned (Standards.Fips204.bitlen (a + b)) b (fun (_ : Fin 1) j => (w[j] : ZMod 8380417))) =
      (Standards.Fips204.BitPack w a b hw).toList := by
  rw [Standards.Fips204.BitPack_eq, packSigned, packCoeffs_one_eq_pack]
  refine congrArg Vector.toList (congrArg (Standards.Fips204.pack _) ?_)
  ext1 j hj
  have hsm := hsmall ⟨j, hj⟩
  simp only [Fin.getElem_fin] at hsm
  simp only [Vector.getElem_ofFn, Vector.getElem_map, Fin.getElem_fin]
  rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt hsm]

/-- Algorithm 19 (`BitUnpack`): `unpackSigned` agrees with `cast ∘ BitUnpack` for all inputs
(including out-of-range private-key byte strings). -/
theorem unpackSigned_eq_bitUnpack {rows : ℕ} (a b : ℕ)
    (v : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (a + b))) rows) (tail : List Byte)
    (i : Fin rows) (j : Fin 256) :
    ((unpackSigned rows (Standards.Fips204.bitlen (a + b)) b
      (bytesOfRef v.flatten.toList ++ tail)).get i).get j =
      ((Standards.Fips204.BitUnpack a b v[i])[j] : ZMod 8380417) := by
  have hlen : (bytesOfRef v.flatten.toList).length = 32 * Standards.Fips204.bitlen (a + b) * rows := by
    simp; ring
  unfold unpackSigned
  rw [Vector.get_ofFn, Vector.get_ofFn, ← hlen, List.take_left]
  simp only [Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]
  change (b : ZMod 8380417) -
    ↑(unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef v.flatten.toList))
      (Standards.Fips204.bitlen (a + b)) (256 * i.val + j.val)) = _
  rw [unpackCoeff_eq_unpack, Standards.Fips204.BitUnpack_eq]
  simp only [Fin.getElem_fin, Vector.getElem_map, Int.cast_sub, Int.cast_natCast]


/-! ### Self-contained HintBitPack / HintBitUnpack lemmas (Algorithms 20-21) -/

private def hintPlaces (f : Standards.Fips204.R₂) : List ℕ :=
  ((List.finRange 256).filter (f[·])).map (·.val)

private def hintMarks {k : ℕ} (h : Vector Standards.Fips204.R₂ k) (i : ℕ) : List ℕ :=
  (h.toList.take i).flatMap hintPlaces

private theorem hintMarks_succ {k : ℕ} (h : Vector Standards.Fips204.R₂ k) (i : Fin k) :
    hintMarks h (i + 1) = hintMarks h i ++ hintPlaces h[i] := by
  simp [hintMarks, List.take_succ_eq_append_getElem (show i < h.toList.length by simp)]

private theorem hintMarks_prefix {k : ℕ} (h : Vector Standards.Fips204.R₂ k) (i : ℕ) :
    hintMarks h i <+: hintMarks h k := by
  refine ⟨(h.toList.drop i).flatMap hintPlaces, ?_⟩
  rw [hintMarks, ← List.flatMap_append, List.take_append_drop, hintMarks, List.take_of_length_le (by simp)]

private theorem length_hintMarks {k : ℕ} (h : Vector Standards.Fips204.R₂ k) :
    (hintMarks h k).length = Standards.Fips204.ones h := by
  have hrow (f : Standards.Fips204.R₂) : (hintPlaces f).length = f.count 1 := by
    rw [← Vector.count_toList,
      show f.toList = (List.finRange 256).map (f[·]) from List.ext_getElem (by simp) (by simp),
      List.count_eq_length_filter, List.filter_map]
    simp [hintPlaces, Function.comp_def, Standards.bit_one]
  simp [hintMarks, List.take_of_length_le, Standards.Fips204.ones, ← Vector.sum_toList, hrow, Vector.toList_map]

private def hintByteAt {n : ℕ} (y : Standards.Fips204.𝔹 n) (t : ℕ) : ℕ :=
  (y[t]?.getD 0).toNat

private theorem hintByteAt_eq {n : ℕ} (y : Standards.Fips204.𝔹 n) (t : ℕ) (h : t < n) :
    y[t].toNat = hintByteAt y t := by
  simp [hintByteAt, h]

private structure HintEncodes [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (h : Vector Standards.Fips204.R₂ P.k) : Prop where
  le : Standards.Fips204.ones h ≤ P.ω
  places : ∀ t < P.ω, hintByteAt y t = (hintMarks h P.k)[t]?.getD 0
  counts : ∀ i < P.k, hintByteAt y (P.ω + i) = (hintMarks h (i + 1)).length

private theorem HintEncodes.unique [P : Standards.Fips204.ParameterSet]
    {y y' : Standards.Fips204.𝔹 (P.ω + P.k)} {h : Vector Standards.Fips204.R₂ P.k}
    (e : HintEncodes y h) (e' : HintEncodes y' h) : y = y' := by
  ext1 t ht
  rw [← BitVec.toNat_inj, hintByteAt_eq, hintByteAt_eq]
  by_cases c : t < P.ω
  · rw [e.places t c, e'.places t c]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    rw [e.counts i (by omega), e'.counts i (by omega)]

private theorem hintFoldl_write {n : ℕ} (l : List (Fin 256)) (y : Standards.Fips204.𝔹 n) (a : ℕ) :
    let s := l.foldl (fun (s : Standards.Fips204.𝔹 n × ℕ) j => (s.1.setIfInBounds s.2 (.ofFin j), s.2 + 1)) (y, a)
    s.2 = a + l.length ∧ ∀ t < n, hintByteAt s.1 t =
      if a ≤ t ∧ t < a + l.length then (l.map (·.val))[t - a]?.getD 0 else hintByteAt y t := by
  induction l generalizing y a with
  | nil => simp
  | cons j l ih =>
    refine ⟨by rw [List.foldl_cons, (ih ..).1]; simp; omega, fun t ht => ?_⟩
    rw [List.foldl_cons, (ih ..).2 t ht]
    by_cases e : t = a
    · rw [Standards.if_no (by omega)]; simp [e, hintByteAt, e ▸ ht]
    · by_cases c : a + 1 ≤ t
      · rw [show t - a = t - (a + 1) + 1 by omega]
        by_cases hlt : t < a + 1 + l.length
        · simp [c, hlt, show a ≤ t by omega, show t < a + (l.length + 1) by omega]
        · simp [hintByteAt, c, hlt, show ¬ (a ≤ t ∧ t < a + (l.length + 1)) by omega, Ne.symm e]
      · simp [hintByteAt, c, show ¬ (a ≤ t ∧ t < a + (l.length + 1)) by omega, Ne.symm e]

private theorem hintBitPack_encodes_local [P : Standards.Fips204.ParameterSet]
    (h : Vector Standards.Fips204.R₂ P.k) (hh : Standards.Fips204.ones h ≤ P.ω) :
    HintEncodes (Standards.Fips204.HintBitPack h hh) h := by
  have := P.range
  have le (i) : (hintMarks h i).length ≤ P.ω :=
    Nat.le_trans (hintMarks_prefix h i).length_le (length_hintMarks h ▸ hh)
  simp only [Standards.Fips204.HintBitPack, Standards.ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  refine (fun x => ⟨hh, x.2.1, fun i hi => x.2.2 i hi⟩)
    (Standards.foldl_finRange (fun i (s : Standards.Fips204.𝔹 (P.ω + P.k) × ℕ) =>
      s.2 = (hintMarks h i).length ∧ (∀ t < P.ω, hintByteAt s.1 t = (hintMarks h i)[t]?.getD 0) ∧
        ∀ i' < i, hintByteAt s.1 (P.ω + i') = (hintMarks h (i' + 1)).length)
      ⟨rfl, fun t _ => by simp [hintByteAt, hintMarks, show t < P.ω + P.k by omega], by simp⟩
      fun i s ⟨h₁, h₂, h₃⟩ => ?_)
  have w := hintFoldl_write ((List.finRange 256).filter (h[i][·])) s.1 s.2
  simp only [List.foldl_filter] at w
  simp only [ne_eq, Standards.bit_zero, Bool.not_eq_false]
  generalize List.foldl _ (s.1, s.2) _ = s' at w ⊢
  have len := le (i + 1)
  have e : s'.2 = (hintMarks h (i + 1)).length := by simp [w.1, hintMarks_succ, h₁, hintPlaces]
  refine ⟨e, fun t ht => ?_, fun i' hi => ?_⟩
  · rw [← hintByteAt_eq _ _ (by omega), Vector.getElem_set_ne _ _ (by omega), hintByteAt_eq,
      w.2 t (by omega), hintMarks_succ, List.getElem?_append, h₁, h₂ t ht]
    by_cases hlt1 : t < (hintMarks h i).length
    · rw [Standards.if_no (by omega), Standards.if_yes hlt1]
    · by_cases hlt2 : t < (hintMarks h i).length + (hintPlaces h[i]).length
      · have hcond : (hintMarks h i).length ≤ t ∧
            t < (hintMarks h i).length + ((List.finRange 256).filter (h[i][·])).length := by
          simp only [hintPlaces, List.length_map] at hlt2; omega
        rw [Standards.if_yes hcond, Standards.if_no hlt1]; rfl
      · have hcond : ¬ ((hintMarks h i).length ≤ t ∧
            t < (hintMarks h i).length + ((List.finRange 256).filter (h[i][·])).length) := by
          simp only [hintPlaces, List.length_map] at hlt2; omega
        rw [Standards.if_no hcond, Standards.if_no hlt1,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [← hintByteAt_eq _ _ (by omega), Vector.getElem_set]
    split
    next c => rw [← Nat.add_left_cancel c, BitVec.toNat_ofNat, e]; omega
    next => rw [hintByteAt_eq, w.2 _ (by omega), Standards.if_no (by omega), h₃ i' (by omega)]

private def hintSegment [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (a b : ℕ) : List ℕ :=
  (List.range' a (b - a)).map (hintByteAt y)

private def hintRowRef (l : List ℕ) : Standards.Fips204.R₂ :=
  Vector.ofFn fun j => j.val ∈ l

private theorem hintSegment_append [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) {a b c : ℕ} (h : a ≤ b ∧ b ≤ c) :
    hintSegment y a c = hintSegment y a b ++ hintSegment y b c := by
  rw [hintSegment, hintSegment, hintSegment, ← List.map_append,
    show c - a = b - a + (c - b) by omega, ← List.range'_append_1,
    show a + (b - a) = b by omega]

private theorem hintUnpack_while_eq_some [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (i : Fin P.k) (hy) (First : ℕ)
    (H : Vector Standards.Fips204.R₂ P.k) (Index : ℕ) (r)
    (hI : First ≤ Index ∧ Index ≤ hintByteAt y (P.ω + i))
    (rising : (hintSegment y First Index).Pairwise (· < ·)) :
    Standards.Fips204.HintBitUnpack.while y i hy First (H.set i (hintRowRef (hintSegment y First Index))) Index = some r ↔
      (hintSegment y First (hintByteAt y (P.ω + i))).Pairwise (· < ·) ∧
        r = (H.set i (hintRowRef (hintSegment y First (hintByteAt y (P.ω + i)))), hintByteAt y (P.ω + i)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hI.2
  have e := hintByteAt_eq y (P.ω + i) (by omega)
  induction n generalizing Index with
  | zero => rw [Standards.Fips204.HintBitUnpack.while, Standards.dif_no (by omega), hn]; simp [rising, eq_comm]
  | succ n ih =>
    have next : hintSegment y First (Index + 1) = hintSegment y First Index ++ [hintByteAt y Index] := by
      rw [hintSegment_append y ⟨hI.1, Nat.le_succ _⟩]; simp [hintSegment]
    have last (c : First < Index) : hintSegment y First Index = hintSegment y First (Index - 1) ++ [hintByteAt y (Index - 1)] := by
      rw [hintSegment_append y (b := Index - 1) (by omega)]; simp [hintSegment, show Index - (Index - 1) = 1 by omega]
    rw [Standards.Fips204.HintBitUnpack.while, Standards.dif_yes (by omega)]
    simp only [hintByteAt_eq]
    split
    next c =>
      rw [hintSegment_append y (b := Index + 1) (c := hintByteAt y (P.ω + i)) (by omega), next, last c.1]
      simp [List.pairwise_append]; omega
    next c =>
      refine .trans (Iff.of_eq ?_) (ih (Index + 1) (by omega) ?_ (by omega) e)
      · congr 2; ext1 j hj; simp only [Vector.set_set, Vector.getElem_set]; split
        · ext1 t ht
          simp only [hintRowRef, next, Vector.getElem_set, Vector.getElem_ofFn, List.mem_append,
            List.mem_singleton]
          split_ifs with hte
          · simp [hte, Standards.bit_one]
          · simp [show t ≠ hintByteAt y Index from fun h => hte h.symm]
        · rfl
      · rw [next]
        by_cases c' : First < Index
        · rw [last c'] at rising ⊢
          simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
            forall_eq, List.mem_append] at rising ⊢
          have hlt_idx : hintByteAt y (Index - 1) < hintByteAt y Index := by omega
          exact ⟨rising, trivial, fun a ha => by
            rcases ha with ha | rfl
            · exact Nat.lt_trans (rising.2.2 a ha) hlt_idx
            · exact hlt_idx⟩
        · simp [hintSegment, show Index - First = 0 by omega]

private theorem hintForIn_eq_some {σ : Type} {n : ℕ} (S : ℕ → σ) (V : ℕ → Prop)
    (f : Fin n → σ → Option (ForInStep σ))
    (hf : ∀ i r, f i (S i) = some r ↔ V i ∧ r = .yield (S (i + 1))) (r) :
    forIn (List.finRange n) (S 0) f = some r ↔ (∀ i < n, V i) ∧ r = S n := by
  induction n generalizing S V with
  | zero => simp [eq_comm]
  | succ n ih =>
    have := ih (fun i => S (i + 1)) (fun i => V (i + 1)) (fun i => f i.succ) fun i => hf i.succ
    simp only [List.finRange_succ, List.forIn_cons, List.forIn_map, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Nat.forall_lt_succ_left']
    refine ⟨fun ⟨a, h₁, h₂⟩ => ?_, fun h => ⟨_, (hf 0 _).2 ⟨h.1.1, rfl⟩, this.2 ⟨h.1.2, h.2⟩⟩⟩
    obtain ⟨v, rfl⟩ := (hf 0 a).1 h₁
    exact ⟨⟨v, (this.1 h₂).1⟩, (this.1 h₂).2⟩

private theorem hintForIn_check {ι : Type} (l : List ι) (c : ι → Prop) [DecidablePred c] (r) :
    (forIn l () fun x _ => if c x then some (ForInStep.yield ()) else none) = some r ↔ ∀ x ∈ l, c x := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : c a <;> simp [h, ih]

private def hintCut [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) : ℕ → ℕ
  | 0 => 0
  | i + 1 => hintByteAt y (P.ω + i)

private def hintRowsRef [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (i : ℕ) : Vector Standards.Fips204.R₂ P.k :=
  Vector.ofFn fun r => if r < i then hintRowRef (hintSegment y (hintCut y r) (hintCut y (r + 1))) else 0

private def HintChecks [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (i : ℕ) : Prop :=
  (hintCut y i ≤ hintCut y (i + 1) ∧ hintCut y (i + 1) ≤ P.ω) ∧
    (hintSegment y (hintCut y i) (hintCut y (i + 1))).Pairwise (· < ·)

private theorem hintUnpack_eq_some_local [P : Standards.Fips204.ParameterSet]
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (h : Vector Standards.Fips204.R₂ P.k) :
    Standards.Fips204.HintBitUnpack y = some h ↔
      (∀ i < P.k, HintChecks y i) ∧
      (∀ t, hintCut y P.k ≤ t → t < P.ω → hintByteAt y t = 0) ∧
      h = hintRowsRef y P.k := by
  have := P.range
  have zero : ((0, 0) : Vector Standards.Fips204.R₂ P.k × ℕ) = (hintRowsRef y 0, hintCut y 0) :=
    Prod.ext (by ext1; simp [hintRowsRef]) rfl
  simp only [Standards.Fips204.HintBitUnpack, Option.bind_eq_bind, Option.bind_none, Option.pure_def,
    Option.bind_eq_some_iff, zero, ne_eq, ite_not, hintForIn_check]
  refine .trans (exists_congr fun r => and_congr_left'
    (hintForIn_eq_some (fun i => (hintRowsRef y i, hintCut y i)) (HintChecks y) _ (fun i r => ?_) r)) ?_
  rotate_left
  · simp only [Standards.between, List.mem_map, List.mem_finRange, ← BitVec.toNat_inj, hintByteAt_eq]
    refine ⟨?_, fun ⟨h₁, h₂, h₃⟩ => ⟨_, ⟨h₁, rfl⟩, (), ?_, by rw [h₃]⟩⟩
    · rintro ⟨_, ⟨h₁, rfl⟩, _, h₂, h₃⟩
      refine ⟨h₁, fun t _ _ => h₂ ⟨t, by omega⟩ ⟨⟨t - hintCut y P.k, by omega⟩, trivial, by simp; omega⟩, ?_⟩
      exact (Option.some.inj h₃).symm
    · rintro ⟨t, ht⟩ -; exact h₂ t ht.1 (by omega)
  · have old : hintRowsRef y i = (hintRowsRef y i).set i (hintRowRef (hintSegment y (hintCut y i) (hintCut y i))) := by
      ext1 j hj; simp only [Vector.getElem_set]; split
      next c => subst c; ext1; simp [hintRowsRef, hintRowRef, hintSegment, Standards.bit_zero]
      · rfl
    have new : (hintRowsRef y i).set i (hintRowRef (hintSegment y (hintCut y i) (hintByteAt y (P.ω + i)))) =
        hintRowsRef y (i + 1) := by
      ext1 j hj
      simp only [Vector.getElem_set, hintRowsRef, Vector.getElem_ofFn]
      by_cases hji : j = i.val
      · subst hji; simp [hintCut]
      · by_cases hlt : j < i.val
        · simp [Ne.symm hji, hlt, show j < i.val + 1 by omega]
        · simp [Ne.symm hji, hlt, show ¬ j < i.val + 1 by omega]
    have e := hintByteAt_eq y (P.ω + i) (by omega)
    rw [HintChecks, show hintCut y (i + 1) = hintByteAt y (P.ω + i) from rfl]
    dsimp only
    split
    · simp; omega
    · have w (r) := hintUnpack_while_eq_some y i (by omega) (hintCut y i) (hintRowsRef y i)
        (hintCut y i) r (by omega) (by simp [hintSegment])
      simp only [← old, new] at w
      simp only [Option.bind_eq_some_iff, w]
      exact ⟨by rintro ⟨_, ⟨c, rfl⟩, ⟨⟩⟩; exact ⟨⟨by omega, c⟩, rfl⟩, fun c => ⟨_, ⟨c.1.2, rfl⟩, c.2 ▸ rfl⟩⟩

private theorem encodeHint_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (h : Vector Standards.Fips204.R₂ P.k)
    (hh : Standards.Fips204.ones h ≤ P.ω) :
    bytesToRef (encodeHint (s := s) (fun i j => (h[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))[j])) =
      (Standards.Fips204.HintBitPack h hh).toList := by
  have hf := paramFacts_of_eq hP
  have hk := hf.hk
  have hω := hf.hω
  have hspec := hintBitPack_encodes_local h hh
  let hf_fn : Fin s.params.k → Fin 256 → Bool := fun a b => (h[a.val]'(by omega))[b]
  have hmarks_len (m : ℕ) (hm : m ≤ P.k) :
      ((hintRows (s := s) hf_fn).take m).flatten.length = (hintMarks h m).length := by
    simp only [hintMarks, List.length_flatten, List.length_flatMap, List.map_take, hintRows, hf_fn]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_ofFn, Vector.length_toList, hk]
    · intro idx hidx _
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Vector.getElem_toList,
        hintPlaces, List.length_map]
  have hflat_val :
      (hintRows (s := s) hf_fn).flatten.map (·.val) = hintMarks h P.k := by
    simp only [hintMarks, hintRows, hf_fn, List.map_flatten, List.map_ofFn, Function.comp_def]
    rw [List.take_of_length_le (by simp)]
    have hl : h.toList = List.ofFn (fun i : Fin s.params.k => h[i.val]'(by omega)) :=
      List.ext_getElem (by simp [hk]) (by simp)
    rw [hl, List.flatMap_def, List.map_ofFn]
    rfl
  have hflat_len : (hintRows (s := s) hf_fn).flatten.length = Standards.Fips204.ones h := by
    rw [← List.length_map (f := Fin.val), hflat_val, length_hintMarks]
  have hlen : (encodeHint (s := s) hf_fn).length = P.ω + P.k := by
    rw [encodeHint, List.length_append, List.length_append, List.length_replicate,
      List.length_ofFn, hflat_len, ← hk, ← hω]
    omega
  let y : Standards.Fips204.𝔹 (P.ω + P.k) :=
    ⟨(bytesToRef (encodeHint (s := s) hf_fn)).toArray, by simp [hlen]⟩
  suffices hy : HintEncodes y h by
    exact congrArg Vector.toList (hy.unique hspec)
  refine ⟨hh, fun t ht => ?_, fun i hi => ?_⟩
  · rw [← hintByteAt_eq y t (by omega)]
    change ((bytesToRef (encodeHint (s := s) hf_fn))[t]'(by simp [hlen]; omega)).toNat = _
    simp only [bytesToRef, List.getElem_map, toNat_byteToRef, encodeHint]
    by_cases hlt : t < (hintRows (s := s) hf_fn).flatten.length
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate, hflat_len, ← hω]; omega),
        List.getElem_append_left hlt]
      have hm := List.getElem_of_eq hflat_val (i := t) (by rw [List.length_map]; exact hlt)
      simp only [List.getElem_map] at hm
      rw [hm, List.getElem?_eq_getElem (by rw [← hflat_val, List.length_map]; exact hlt), Option.getD_some]
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate, hflat_len, ← hω]; omega),
        List.getElem_append_right (by omega)]
      simp only [List.getElem_replicate, Fin.val_zero]
      rw [List.getElem?_eq_none (by rw [length_hintMarks, ← hflat_len]; omega), Option.getD_none]
  · rw [← hintByteAt_eq y (P.ω + i) (by omega)]
    change ((bytesToRef (encodeHint (s := s) hf_fn))[P.ω + i]'(by simp [hlen]; omega)).toNat = _
    simp only [bytesToRef, List.getElem_map, toNat_byteToRef, encodeHint]
    have hpre : ((hintRows (s := s) hf_fn).flatten ++
        List.replicate (hintLimit s - (hintRows (s := s) hf_fn).flatten.length) 0).length = P.ω := by
      simp only [List.length_append, List.length_replicate, hflat_len, ← hω]; omega
    rw [List.getElem_append_right (by omega)]
    simp only [hpre, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.val_ofNat, hmarks_len (i + 1) hi]
    have hle : (hintMarks h (i + 1)).length ≤ P.ω :=
      Nat.le_trans (hintMarks_prefix h (i + 1)).length_le (length_hintMarks h ▸ hh)
    have hω256 := hf.hω_lt_256
    exact Nat.mod_eq_of_lt (by omega)

/-- Algorithm 20 (`HintBitPack`): exact equivalence under the weight bound `ones h ≤ ω`. -/
theorem encodeHint_equiv (s : Level) :
    letI := toParamSet s
    ∀ (h : Vector Standards.Fips204.R₂ Standards.Fips204.k) (hh : Standards.Fips204.ones h ≤ Standards.Fips204.ω),
      bytesToRef (encodeHint (s := s) (fun i j => (h[i.val]'(by cases s <;> exact i.isLt))[j])) =
        (Standards.Fips204.HintBitPack h hh).toList :=
  fun h hh => @encodeHint_equiv_aux s (toParamSet s) rfl h hh

private theorem unpackHint_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (y : Standards.Fips204.𝔹 (P.ω + P.k)) :
    (unpackHint s (bytesOfRef y.toList)).map (fun h => Vector.ofFn fun i : Fin P.k =>
      Vector.ofFn fun j : Fin 256 => h (i.cast (paramFacts_of_eq hP).hk) j) =
    Standards.Fips204.HintBitUnpack y := by
  have hf := paramFacts_of_eq hP
  have hend (i : ℕ) : hintEnd (hintLimit s) (bytesOfRef y.toList) i = hintCut y i := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [hintEnd, hintCut, hintByteAt, ← hf.hω, List.getElem?_drop, bytesOfRef,
        List.getElem?_map, Vector.getElem?_toList]
      cases hq : y[P.ω + i]? with
      | none => simp
      | some b => simp
  have hrow_map (i : ℕ) (h1 : hintCut y i ≤ hintCut y (i + 1)) (h2 : hintCut y (i + 1) ≤ P.ω) :
      (hintRow (hintLimit s) (bytesOfRef y.toList) i).map Fin.val =
        hintSegment y (hintCut y i) (hintCut y (i + 1)) := by
    simp only [hintRow, hend, hintSegment]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop, length_bytesOfRef,
        Vector.length_toList, List.length_range']; omega
    · intro t ht _
      have ht' : t < hintCut y (i + 1) - hintCut y i := by simp at ht; omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, bytesOfRef,
        Vector.getElem_toList, val_byteOfRef, List.getElem_range', one_mul]
      rw [hintByteAt_eq y (hintCut y i + t) (by omega)]
  have hrow_pw (i : ℕ) (h1 : hintCut y i ≤ hintCut y (i + 1)) (h2 : hintCut y (i + 1) ≤ P.ω) :
      (hintRow (hintLimit s) (bytesOfRef y.toList) i).Pairwise (· < ·) ↔
        (hintSegment y (hintCut y i) (hintCut y (i + 1))).Pairwise (· < ·) := by
    rw [← hrow_map i h1 h2, List.pairwise_map]; rfl
  have hrow_mem (i : ℕ) (h1 : hintCut y i ≤ hintCut y (i + 1)) (h2 : hintCut y (i + 1) ≤ P.ω)
      (j : Fin 256) :
      (hintRow (hintLimit s) (bytesOfRef y.toList) i).contains j =
        decide (j.val ∈ hintSegment y (hintCut y i) (hintCut y (i + 1))) := by
    rw [← hrow_map i h1 h2, List.contains_eq_mem, decide_eq_decide]
    simp only [List.mem_map]
    exact ⟨fun hm => ⟨j, hm, rfl⟩, fun ⟨a, ha, hval⟩ => Fin.ext hval ▸ ha⟩
  have hpad :
      (∀ u ∈ ((bytesOfRef y.toList).take (hintLimit s)).drop (hintEnd (hintLimit s) (bytesOfRef y.toList) s.params.k), u = 0) ↔
        (∀ t, hintCut y P.k ≤ t → t < P.ω → hintByteAt y t = 0) := by
    rw [hend, ← hf.hω, ← hf.hk]
    constructor
    · intro hp t ht1 ht2
      have hmem : byteOfRef (y[t]'(by omega)) ∈ ((bytesOfRef y.toList).take P.ω).drop (hintCut y P.k) := by
        rw [List.mem_iff_getElem]
        refine ⟨t - hintCut y P.k, by simp; omega, ?_⟩
        simp only [List.getElem_drop, List.getElem_take, bytesOfRef, List.getElem_map,
          Vector.getElem_toList, show hintCut y P.k + (t - hintCut y P.k) = t by omega]
      have h0 := congrArg Fin.val (hp _ hmem)
      rw [val_byteOfRef, hintByteAt_eq y t (by omega)] at h0
      exact h0
    · intro hp u hu
      rw [List.mem_iff_getElem] at hu
      obtain ⟨idx, hidx, rfl⟩ := hu
      have hlt : hintCut y P.k + idx < P.ω := by simp at hidx; omega
      simp only [List.getElem_drop, List.getElem_take, bytesOfRef, List.getElem_map, Vector.getElem_toList]
      apply Fin.ext
      rw [val_byteOfRef, hintByteAt_eq y _ (by omega), hp _ (by omega) hlt]; rfl
  have hcond_iff :
      ((bytesOfRef y.toList).length = hintLimit s + s.params.k ∧
        (∀ i < s.params.k,
          hintEnd (hintLimit s) (bytesOfRef y.toList) i ≤ hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) ∧
          hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) ≤ hintLimit s ∧
          (hintRow (hintLimit s) (bytesOfRef y.toList) i).Pairwise (· < ·)) ∧
        (∀ u ∈ ((bytesOfRef y.toList).take (hintLimit s)).drop (hintEnd (hintLimit s) (bytesOfRef y.toList) s.params.k), u = 0)) ↔
      ((∀ i < P.k, HintChecks y i) ∧ ∀ t, hintCut y P.k ≤ t → t < P.ω → hintByteAt y t = 0) := by
    rw [hpad]
    have hl : (bytesOfRef y.toList).length = hintLimit s + s.params.k := by
      simp only [length_bytesOfRef, Vector.length_toList, hf.hω, hf.hk]
    rw [eq_true hl, true_and]
    refine and_congr_left' ?_
    rw [← hf.hk]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [HintChecks]
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
    · rw [hend, hend] at h1; rw [hend, ← hf.hω] at h2
      exact ⟨⟨h1, h2⟩, (hrow_pw i h1 h2).mp h3⟩
    · have h1' : hintEnd (hintLimit s) (bytesOfRef y.toList) i ≤
          hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) := by
        rw [hend, hend]; exact h1
      have h2' : hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) ≤ hintLimit s := by
        rw [hend, ← hf.hω]; exact h2
      exact ⟨h1', h2', (hrow_pw i h1 h2).mpr h3⟩
  cases hu : unpackHint s (bytesOfRef y.toList) with
  | some h' =>
    simp only [unpackHint, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hu
    obtain ⟨⟨⟨hl, hr⟩, hp⟩, rfl⟩ := hu
    have ⟨hchk, hzero⟩ := hcond_iff.mp ⟨hl, hr, hp⟩
    rw [Option.map_some, eq_comm, hintUnpack_eq_some_local]
    refine ⟨hchk, hzero, ?_⟩
    ext1 i hi; ext1 j hj
    simp only [hintRowsRef, hintRowRef, Vector.getElem_ofFn, hi, ↓reduceIte, Fin.val_cast]
    exact hrow_mem i (hchk i hi).1.1 (hchk i hi).1.2 ⟨j, hj⟩
  | none =>
    rw [Option.map_none]
    cases href : Standards.Fips204.HintBitUnpack y with
    | none => rfl
    | some h_ref =>
      exfalso
      obtain ⟨hchk, hzero, _⟩ := (hintUnpack_eq_some_local y h_ref).mp href
      obtain ⟨hl, hr, hp⟩ := hcond_iff.mpr ⟨hchk, hzero⟩
      have hall1 : ((List.range s.params.k).all fun i =>
          decide (hintEnd (hintLimit s) (bytesOfRef y.toList) i ≤ hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) ∧
            hintEnd (hintLimit s) (bytesOfRef y.toList) (i + 1) ≤ hintLimit s ∧
            (hintRow (hintLimit s) (bytesOfRef y.toList) i).Pairwise (· < ·))) = true :=
        List.all_eq_true.mpr fun i hi => decide_eq_true (hr i (List.mem_range.mp hi))
      have hall2 : (((bytesOfRef y.toList).take (hintLimit s)).drop
          (hintEnd (hintLimit s) (bytesOfRef y.toList) s.params.k)).all (· == 0) = true :=
        List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hp u hu)
      simp only [unpackHint, hl, BEq.rfl, hall1, hall2, Bool.and_self, ↓reduceIte, reduceCtorEq] at hu

/-- Algorithm 21 (`HintBitUnpack`): exact equivalence on every `y : 𝔹 (ω + k)`. -/
theorem unpackHint_equiv (s : Level) :
    letI := toParamSet s
    ∀ (y : Standards.Fips204.𝔹 (Standards.Fips204.ω + Standards.Fips204.k)),
      (unpackHint s (bytesOfRef y.toList)).map (fun h => Vector.ofFn fun i : Fin Standards.Fips204.k =>
        Vector.ofFn fun j : Fin 256 => h (i.cast (by cases s <;> rfl)) j) =
      Standards.Fips204.HintBitUnpack y :=
  fun y => @unpackHint_equiv_aux s (toParamSet s) rfl y

private theorem pkEncode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (ρ : Standards.Fips204.𝔹 32) (t : Vector Standards.Fips204.Rq P.k) :
    bytesToRef (encodePublic s (bytesOfRef ρ.toList) (fun i => polyOfRef (t[i.val]'(by have := (paramFacts_of_eq hP).hk; omega)))) =
      (Standards.Fips204.pkEncode ρ (Standards.Fips204.Power2Round.vec t).1 (fun i j => by
        simp only [Standards.Fips204.Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Standards.Fips204.Power2Round_range _).1)).toList := by
  have hf := paramFacts_of_eq hP
  simp only [encodePublic, bytesToRef_append, bytesToRef_bytesOfRef, Standards.Fips204.pkEncode,
    Vector.toList_cast, Vector.toList_append]
  apply congrArg (ρ.toList ++ ·)
  rw [packCoeffs_eq_flatten_pack]
  refine vector_flatten_toList_congr hf.hk.symm (by rw [bitlen_q_sub_d]; rfl) _ _ fun i hi1 hi2 => ?_
  simp only [Vector.getElem_ofFn, Standards.Fips204.SimpleBitPack_eq, Standards.Fips204.Power2Round.vec]
  have h10 : 10 = Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d := bitlen_q_sub_d.symm
  have hbw : Standards.Fips204.bitlen (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1) = 10 := by
    rw [bitlen_q_sub_d]; rfl
  have hpack_cast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (w₁ w₂ : Vector ℕ 256), w₁ = w₂ →
      (Standards.Fips204.pack c₁ w₁).toList = (Standards.Fips204.pack c₂ w₂).toList := by
    intro c₁ c₂ hc w₁ w₂ hw; subst hc; subst hw; rfl
  refine hpack_cast hbw.symm _ _ ?_
  ext1 j hj
  simp only [Vector.getElem_ofFn, Vector.getElem_map, polyOfRef, power2Round_equiv, Fin.getElem_fin]

/-- Algorithm 22 (`pkEncode`): exact equivalence. -/
theorem pkEncode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 32) (t : Vector Standards.Fips204.Rq Standards.Fips204.k),
      bytesToRef (encodePublic s (bytesOfRef ρ.toList) (fun i => polyOfRef (t[i.val]'(by cases s <;> exact i.isLt)))) =
        (Standards.Fips204.pkEncode ρ (Standards.Fips204.Power2Round.vec t).1 (fun i j => by
          simp only [Standards.Fips204.Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]
          exact (Standards.Fips204.Power2Round_range _).1)).toList :=
  fun ρ t => @pkEncode_equiv_aux s (toParamSet s) rfl ρ t

private theorem pk_length_local [P : Standards.Fips204.ParameterSet] :
    32 + 32 * P.k * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) =
      32 + P.k * (32 * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d)) := by
  ring

private theorem pkDecode_append_local [P : Standards.Fips204.ParameterSet]
    (ρ : Standards.Fips204.𝔹 32)
    (z : Vector (Standards.Fips204.𝔹 (32 * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d))) P.k) (h) :
    Standards.Fips204.pkDecode ((ρ ++ z.flatten).cast h) =
      (ρ, Vector.ofFn fun i => Standards.Fips204.SimpleBitUnpack (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1) z[i]) := by
  simp only [Standards.Fips204.pkDecode, Standards.Fips204.split_append, Standards.Fips204.parts_flatten]

private theorem pk_parts_local [P : Standards.Fips204.ParameterSet] (pk : Standards.Fips204.PublicKey) :
    ∃ (ρ : Standards.Fips204.𝔹 32)
      (z : Vector (Standards.Fips204.𝔹 (32 * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d))) P.k),
      pk = (ρ ++ z.flatten).cast pk_length_local.symm := by
  let p := Standards.Fips204.split 32 (P.k * (32 * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d))) pk pk_length_local
  refine ⟨p.1, Standards.Fips204.parts P.k _ p.2, ?_⟩
  rw [Standards.Fips204.flatten_parts]
  have e := Standards.Fips204.append_split 32 (P.k * (32 * (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d))) pk pk_length_local
  apply Vector.toList_inj.mp
  simpa only [Vector.toList_cast] using (congrArg Vector.toList e).symm

private theorem pkDecode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (pk : Standards.Fips204.PublicKey)
    (i : Fin s.params.k) (j : Fin 256) :
    ((decodeRounded s (bytesOfRef pk.toList) i j).val : ℤ) =
      ((Standards.Fips204.pkDecode pk).2[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))[j] := by
  have hf := paramFacts_of_eq hP
  obtain ⟨ρ, z, rfl⟩ := pk_parts_local pk
  rw [pkDecode_append_local]
  simp only [decodeRounded, Fin.getElem_fin, Vector.getElem_ofFn, Vector.toList_cast,
    Vector.toList_append, bytesOfRef_append]
  have hdrop : (bytesOfRef ρ.toList ++ bytesOfRef z.flatten.toList).drop 32 = bytesOfRef z.flatten.toList :=
    List.drop_left' (by simp)
  rw [hdrop]
  have hz_cast : ∀ {c : ℕ} (hc : c = 10) (v : Vector (Standards.Fips204.𝔹 (32 * c)) P.k),
      unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef v.flatten.toList)) 10 (256 * i.val + j.val) =
        (Standards.Fips204.unpack c (v[i.val]'(by have := hf.hk; omega)))[j] := by
    intro c hc v; subst hc
    exact unpackCoeff_eq_unpack 10 v (i.cast hf.hk.symm) j
  have hu := hz_cast bitlen_q_sub_d z
  have hlt : unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef z.flatten.toList)) 10
      (256 * i.val + j.val) < 1024 := by
    rw [hu]
    have hlt' := Standards.Fips204.unpack_lt (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d)
      (z[i.val]'(by have := hf.hk; omega)) j j.isLt
    have h2 : 2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) = 1024 := by
      rw [bitlen_q_sub_d]; rfl
    exact h2 ▸ hlt'
  have hbw : Standards.Fips204.bitlen (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1) =
      Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d := by
    rw [bitlen_q_sub_d]; rfl
  let zi' : Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1)) :=
    (z[i.val]'(by have := hf.hk; omega)).cast (by rw [hbw])
  have hsu_cast : (Standards.Fips204.SimpleBitUnpack
        (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1)
        (z[i.val]'(by have := hf.hk; omega)))[j.val] =
      (Standards.Fips204.SimpleBitUnpack
        (2 ^ (Standards.Fips204.bitlen (Standards.Fips204.q - 1) - Standards.Fips204.d) - 1) zi')[j.val] := rfl
  rw [hsu_cast, Standards.Fips204.SimpleBitUnpack_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, hu]
  simp only [Vector.getElem_map]
  have hunp_congr : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (v : Standards.Fips204.𝔹 (32 * c₂)),
      (Standards.Fips204.unpack c₁ (v.cast (by rw [hc])))[j.val] = (Standards.Fips204.unpack c₂ v)[j.val] := by
    intro c₁ c₂ hc v; subst hc; rfl
  exact congrArg Int.ofNat (hunp_congr hbw (z[i.val]'(by have := hf.hk; omega))).symm

/-- Algorithm 23 (`pkDecode`): exact equivalence for `decodeRounded` and `publicKey`. -/
theorem pkDecode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (pk : Standards.Fips204.PublicKey) (i : Fin s.params.k) (j : Fin 256),
      ((decodeRounded s (bytesOfRef pk.toList) i j).val : ℤ) =
        ((Standards.Fips204.pkDecode pk).2[i.val]'(by cases s <;> exact i.isLt))[j] :=
  fun pk i j => @pkDecode_equiv_aux s (toParamSet s) rfl pk i j

private theorem skEncode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (ρ K : Standards.Fips204.𝔹 32) (tr : Standards.Fips204.𝔹 64)
    (s₁ : Vector Standards.Fips204.R P.ℓ) (s₂ t₀ : Vector Standards.Fips204.R P.k)
    (h : (∀ i : Fin P.ℓ, Standards.Fips204.Within (-P.η) P.η s₁[i]) ∧
         (∀ i : Fin P.k, Standards.Fips204.Within (-P.η) P.η s₂[i]) ∧
         (∀ i : Fin P.k, Standards.Fips204.Within (-2 ^ (Standards.Fips204.d - 1) + 1) (2 ^ (Standards.Fips204.d - 1)) t₀[i])) :
    let hf := paramFacts_of_eq hP
    let sk : PrivateKey s :=
      ⟨bytesOfRef ρ.toList, bytesOfRef K.toList, bytesOfRef tr.toList,
       fun i => polyOfRef (Standards.Fips204.R.cast (s₁[i.val]'(by have := hf.hℓ; omega))),
       fun i => polyOfRef (Standards.Fips204.R.cast (s₂[i.val]'(by have := hf.hk; omega))),
       fun i => polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by have := hf.hk; omega)))⟩
    bytesToRef sk.encode = (Standards.Fips204.skEncode ρ K tr s₁ s₂ t₀ h).toList := by
  have hsk_list : (Standards.Fips204.skEncode ρ K tr s₁ s₂ t₀ h).toList =
      (ρ ++ K ++ tr ++
        (Vector.ofFn fun i : Fin P.ℓ => Standards.Fips204.BitPack s₁[i] P.η P.η (h.1 i)).flatten ++
        (Vector.ofFn fun i : Fin P.k => Standards.Fips204.BitPack s₂[i] P.η P.η (h.2.1 i)).flatten ++
        (Vector.ofFn fun i : Fin P.k =>
          Standards.Fips204.BitPack t₀[i] (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1)) (h.2.2 i)).flatten).toList := rfl
  dsimp only
  rw [hsk_list]
  have hf := paramFacts_of_eq hP
  have hℓ := hf.hℓ
  have hk := hf.hk
  simp only [PrivateKey.encode, bytesToRef_append, bytesToRef_bytesOfRef,
    Vector.toList_append, List.append_assoc]
  have hpack_cast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (w₁ w₂ : Vector ℕ 256), w₁ = w₂ →
      (Standards.Fips204.pack c₁ w₁).toList = (Standards.Fips204.pack c₂ w₂).toList := by
    intro c₁ c₂ hc w₁ w₂ hw; subst hc; subst hw; rfl
  have hpack_s1 :
      bytesToRef (packSigned ((2 * s.params.η).log2 + 1) s.params.η
        (fun i : Fin s.params.ℓ => polyOfRef (Standards.Fips204.R.cast (s₁[i.val]'(by omega))))) =
      (Vector.ofFn fun i : Fin P.ℓ => Standards.Fips204.BitPack s₁[i] P.η P.η (h.1 i)).flatten.toList := by
    rw [packSigned, packCoeffs_eq_flatten_pack]
    refine vector_flatten_toList_congr hℓ.symm (congrArg (32 * ·) hf.hbitlen_η_add.symm) _ _ fun i hi1 hi2 => ?_
    simp only [Vector.getElem_ofFn, Standards.Fips204.BitPack_eq, Fin.getElem_fin]
    refine hpack_cast hf.hbitlen_η_add.symm _ _ ?_
    ext1 j hj
    have hb := h.1 ⟨i, hi2⟩ ⟨j, hj⟩
    simp only [Vector.getElem_ofFn, Vector.getElem_map, polyOfRef_cast, Fin.getElem_fin]
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      simp only [Fin.getElem_fin] at hb
      have : |s₁[i][j]| ≤ (P.η : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have := hf.hη_le; omega)]
    change ((s.params.η : ℤ) - s₁[i][j]).toNat = _
    rw [← hf.hη]
  have hpack_s2 :
      bytesToRef (packSigned ((2 * s.params.η).log2 + 1) s.params.η
        (fun i : Fin s.params.k => polyOfRef (Standards.Fips204.R.cast (s₂[i.val]'(by omega))))) =
      (Vector.ofFn fun i : Fin P.k => Standards.Fips204.BitPack s₂[i] P.η P.η (h.2.1 i)).flatten.toList := by
    rw [packSigned, packCoeffs_eq_flatten_pack]
    refine vector_flatten_toList_congr hk.symm (congrArg (32 * ·) hf.hbitlen_η_add.symm) _ _ fun i hi1 hi2 => ?_
    simp only [Vector.getElem_ofFn, Standards.Fips204.BitPack_eq, Fin.getElem_fin]
    refine hpack_cast hf.hbitlen_η_add.symm _ _ ?_
    ext1 j hj
    have hb := h.2.1 ⟨i, hi2⟩ ⟨j, hj⟩
    simp only [Vector.getElem_ofFn, Vector.getElem_map, polyOfRef_cast, Fin.getElem_fin]
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      simp only [Fin.getElem_fin] at hb
      have : |s₂[i][j]| ≤ (P.η : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have := hf.hη_le; omega)]
    change ((s.params.η : ℤ) - s₂[i][j]).toNat = _
    rw [← hf.hη]
  have hpack_t0 :
      bytesToRef (packSigned 13 4096
        (fun i : Fin s.params.k => polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by omega))))) =
      (Vector.ofFn fun i : Fin P.k =>
        Standards.Fips204.BitPack t₀[i] (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1)) (h.2.2 i)).flatten.toList := by
    rw [packSigned, packCoeffs_eq_flatten_pack]
    refine vector_flatten_toList_congr hk.symm (congrArg (32 * ·) bitlen_d_t0.symm) _ _ fun i hi1 hi2 => ?_
    simp only [Vector.getElem_ofFn, Standards.Fips204.BitPack_eq, Fin.getElem_fin]
    refine hpack_cast bitlen_d_t0.symm _ _ ?_
    ext1 j hj
    have hb := h.2.2 ⟨i, hi2⟩ ⟨j, hj⟩
    simp only [Vector.getElem_ofFn, Vector.getElem_map, polyOfRef_cast, Fin.getElem_fin]
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      simp only [Fin.getElem_fin, Standards.Fips204.d] at hb
      have : |t₀[i][j]| ≤ 4096 := abs_le.mpr ⟨by omega, by omega⟩; omega)]
    rfl
  rw [hpack_s1, hpack_s2, hpack_t0]

/-- Algorithm 24 (`skEncode`): exact equivalence. -/
theorem skEncode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (ρ K : Standards.Fips204.𝔹 32) (tr : Standards.Fips204.𝔹 64)
      (s₁ : Vector Standards.Fips204.R Standards.Fips204.ℓ) (s₂ t₀ : Vector Standards.Fips204.R Standards.Fips204.k)
      (h : (∀ i : Fin Standards.Fips204.ℓ, Standards.Fips204.Within (-Standards.Fips204.η) Standards.Fips204.η s₁[i]) ∧
           (∀ i : Fin Standards.Fips204.k, Standards.Fips204.Within (-Standards.Fips204.η) Standards.Fips204.η s₂[i]) ∧
           (∀ i : Fin Standards.Fips204.k, Standards.Fips204.Within (-2 ^ (Standards.Fips204.d - 1) + 1) (2 ^ (Standards.Fips204.d - 1)) t₀[i])),
      let sk : PrivateKey s :=
        ⟨bytesOfRef ρ.toList, bytesOfRef K.toList, bytesOfRef tr.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (s₁[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (s₂[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by cases s <;> exact i.isLt)))⟩
      bytesToRef sk.encode = (Standards.Fips204.skEncode ρ K tr s₁ s₂ t₀ h).toList :=
  fun ρ K tr s₁ s₂ t₀ h => @skEncode_equiv_aux s (toParamSet s) rfl ρ K tr s₁ s₂ t₀ h

private theorem skDecode_append_local [P : Standards.Fips204.ParameterSet]
    (ρ K : Standards.Fips204.𝔹 32) (tr : Standards.Fips204.𝔹 64)
    (y : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.η + P.η))) P.ℓ)
    (z : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.η + P.η))) P.k)
    (w : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.d)) P.k) (h) :
    Standards.Fips204.skDecode ((ρ ++ K ++ tr ++ y.flatten ++ z.flatten ++ w.flatten).cast h) =
      (ρ, K, tr,
       Vector.ofFn fun i => Standards.Fips204.BitUnpack P.η P.η y[i],
       Vector.ofFn fun i => Standards.Fips204.BitUnpack P.η P.η z[i],
       Vector.ofFn fun i => Standards.Fips204.BitUnpack (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1)) w[i]) := by
  simp only [Standards.Fips204.skDecode, Standards.Fips204.split_append,
    Standards.Fips204.split_append', Standards.Fips204.parts_flatten]

private theorem sk_parts_local [P : Standards.Fips204.ParameterSet] (sk : Standards.Fips204.PrivateKey) :
    ∃ (ρ K : Standards.Fips204.𝔹 32) (tr : Standards.Fips204.𝔹 64)
      (y : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.η + P.η))) P.ℓ)
      (z : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.η + P.η))) P.k)
      (w : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.d)) P.k),
      sk = (ρ ++ K ++ tr ++ y.flatten ++ z.flatten ++ w.flatten).cast Standards.Fips204.sk_length.symm := by
  let p1 := Standards.Fips204.split _ (P.k * (32 * Standards.Fips204.d)) sk Standards.Fips204.sk_length
  let p2 := Standards.Fips204.split _ (P.k * (32 * Standards.Fips204.bitlen (P.η + P.η))) p1.1 rfl
  let p3 := Standards.Fips204.split _ (P.ℓ * (32 * Standards.Fips204.bitlen (P.η + P.η))) p2.1 rfl
  let p4 := Standards.Fips204.split (32 + 32) 64 p3.1
  let p5 := Standards.Fips204.split 32 32 p4.1
  refine ⟨p5.1, p5.2, p4.2, Standards.Fips204.parts P.ℓ _ p3.2,
    Standards.Fips204.parts P.k _ p2.2, Standards.Fips204.parts P.k _ p1.2, ?_⟩
  rw [Standards.Fips204.flatten_parts, Standards.Fips204.flatten_parts, Standards.Fips204.flatten_parts]
  have e5 := Standards.Fips204.append_split 32 32 p4.1 rfl
  have e4 := Standards.Fips204.append_split (32 + 32) 64 p3.1 rfl
  have e3 := Standards.Fips204.append_split _ (P.ℓ * (32 * Standards.Fips204.bitlen (P.η + P.η))) p2.1 rfl
  have e2 := Standards.Fips204.append_split _ (P.k * (32 * Standards.Fips204.bitlen (P.η + P.η))) p1.1 rfl
  have e1 := Standards.Fips204.append_split _ (P.k * (32 * Standards.Fips204.d)) sk Standards.Fips204.sk_length
  simp only [Vector.cast_rfl] at e5 e4 e3 e2
  rw [e5, e4, e3, e2]
  apply Vector.toList_inj.mp
  simpa only [Vector.toList_cast] using (congrArg Vector.toList e1).symm

private theorem skDecode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (sk : Standards.Fips204.PrivateKey) :
    let dec := Standards.Fips204.skDecode sk
    decodePrivate s (bytesOfRef sk.toList) = some
      ⟨bytesOfRef dec.1.toList, bytesOfRef dec.2.1.toList, bytesOfRef dec.2.2.1.toList,
       fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.1[i.val]'(by have := (paramFacts_of_eq hP).hℓ; omega))),
       fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.1[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))),
       fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.2[i.val]'(by have := (paramFacts_of_eq hP).hk; omega)))⟩ := by
  have hf := paramFacts_of_eq hP
  obtain ⟨ρ, K, tr, y, z, w, rfl⟩ := sk_parts_local sk
  dsimp only
  rw [skDecode_append_local]
  have hlen : (bytesOfRef ((ρ ++ K ++ tr ++ y.flatten ++ z.flatten ++ w.flatten).cast Standards.Fips204.sk_length.symm).toList).length =
      128 + 32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ +
        32 * ((2 * s.params.η).log2 + 1) * s.params.k + 32 * 13 * s.params.k := by
    simp only [length_bytesOfRef, Vector.length_toList, hf.hsk_len]
  simp only [decodePrivate, hlen, ↓reduceIte, guard, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.some.injEq]
  simp only [Vector.toList_cast, Vector.toList_append, bytesOfRef_append, List.append_assoc]
  have ht1 : (bytesOfRef ρ.toList).length = 32 := by simp
  have ht2 : (bytesOfRef K.toList).length = 32 := by simp
  have ht3 : (bytesOfRef tr.toList).length = 64 := by simp
  have ht4 : (bytesOfRef y.flatten.toList).length =
      32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ := by
    simp only [length_bytesOfRef, Vector.length_toList, hf.hbitlen_η_add, hf.hℓ]; ring
  have ht5 : (bytesOfRef z.flatten.toList).length =
      32 * ((2 * s.params.η).log2 + 1) * s.params.k := by
    simp only [length_bytesOfRef, Vector.length_toList, hf.hbitlen_η_add, hf.hk]; ring
  rw [List.take_left' ht1, List.drop_left' ht1, List.take_left' ht2, List.drop_left' ht2,
    List.take_left' ht3, List.drop_left' ht3, List.drop_left' ht4, List.drop_left' ht5]
  congr 1
  · funext i j
    have hcongr := unpackSigned_rows_congr hf.hℓ.symm _ _ _ _ hf.hbitlen_η_add.symm hf.hη.symm
      (bytesOfRef y.flatten.toList ++ (bytesOfRef z.flatten.toList ++ bytesOfRef w.flatten.toList)) i j
    have hbu := unpackSigned_eq_bitUnpack P.η P.η y
      (bytesOfRef z.flatten.toList ++ bytesOfRef w.flatten.toList) (i.cast hf.hℓ.symm) j
    simpa [Cslib.Crypto.MLDSA.ringVectorCoeffs, polyOfRef_cast, hcongr, Fin.getElem_fin] using hbu
  · funext i j
    have hcongr := unpackSigned_rows_congr hf.hk.symm _ _ _ _ hf.hbitlen_η_add.symm hf.hη.symm
      (bytesOfRef z.flatten.toList ++ bytesOfRef w.flatten.toList) i j
    have hbu := unpackSigned_eq_bitUnpack P.η P.η z
      (bytesOfRef w.flatten.toList) (i.cast hf.hk.symm) j
    simpa [Cslib.Crypto.MLDSA.ringVectorCoeffs, polyOfRef_cast, hcongr, Fin.getElem_fin] using hbu
  · funext i j
    have hcongr := unpackSigned_rows_congr hf.hk.symm _ _ _ _ bitlen_d_t0.symm
      (show (4096 : ℕ) = 2 ^ (Standards.Fips204.d - 1) from rfl) (bytesOfRef w.flatten.toList) i j
    let w' : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (2 ^ (Standards.Fips204.d - 1) - 1 + 2 ^ (Standards.Fips204.d - 1)))) P.k :=
      w.map fun b => b.cast (by rw [bitlen_d_t0])
    have hw_eq : w.flatten.toList = w'.flatten.toList :=
      vector_flatten_toList_congr rfl (by rw [bitlen_d_t0]) w w' fun idx _ _ => by simp [w', Vector.toList_cast]
    have hbu := unpackSigned_eq_bitUnpack (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1))
      w' [] (i.cast hf.hk.symm) j
    rw [List.append_nil, ← hw_eq] at hbu
    have hw'_elem : w'[i.cast hf.hk.symm] = w[i.cast hf.hk.symm].cast (by rw [bitlen_d_t0]) := by
      simp [w']
    have hw'_cast : (Standards.Fips204.BitUnpack (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1))
        (w[i.cast hf.hk.symm].cast (by rw [bitlen_d_t0])))[j.val] =
        (Standards.Fips204.BitUnpack (2 ^ (Standards.Fips204.d - 1) - 1) (2 ^ (Standards.Fips204.d - 1))
          w[i.cast hf.hk.symm])[j.val] := rfl
    rw [hw'_elem, Fin.getElem_fin, hw'_cast] at hbu
    simpa [Cslib.Crypto.MLDSA.ringVectorCoeffs, polyOfRef_cast, hcongr, Fin.getElem_fin] using hbu

/-- Algorithm 25 (`skDecode`): exact equivalence for all byte strings of the prescribed length
(including out-of-range `s₁` and `s₂`). -/
theorem skDecode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (sk : Standards.Fips204.PrivateKey),
      let dec := Standards.Fips204.skDecode sk
      decodePrivate s (bytesOfRef sk.toList) = some
        ⟨bytesOfRef dec.1.toList, bytesOfRef dec.2.1.toList, bytesOfRef dec.2.2.1.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.1[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.1[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.2[i.val]'(by cases s <;> exact i.isLt)))⟩ :=
  fun sk => @skDecode_equiv_aux s (toParamSet s) rfl sk

private theorem sigEncode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (ctilde : Standards.Fips204.𝔹 (P.lam / 4))
    (z : Vector Standards.Fips204.R P.ℓ) (h : Vector Standards.Fips204.R₂ P.k)
    (hz : (∀ i : Fin P.ℓ, Standards.Fips204.Within (-(P.γ₁ - 1 : ℕ)) P.γ₁ z[i]) ∧ Standards.Fips204.ones h ≤ P.ω) :
    let hf := paramFacts_of_eq hP
    bytesToRef (encodeSignature s
      ⟨bytesOfRef ctilde.toList,
       fun i => polyOfRef (Standards.Fips204.R.cast (z[i.val]'(by have := hf.hℓ; omega))),
       fun i j => (h[i.val]'(by have := hf.hk; omega))[j]⟩) =
      (Standards.Fips204.sigEncode ctilde z h hz).toList := by
  have hf := paramFacts_of_eq hP
  simp only [encodeSignature, bytesToRef_append, bytesToRef_bytesOfRef, Standards.Fips204.sigEncode,
    Vector.toList_cast, Vector.toList_append]
  apply congrArg₂ (· ++ ·)
  · apply congrArg (ctilde.toList ++ ·)
    rw [packSigned, packCoeffs_eq_flatten_pack]
    refine vector_flatten_toList_congr hf.hℓ.symm (by rw [hf.hbitlen_γ₁_add]) _ _ fun i hi1 hi2 => ?_
    simp only [Vector.getElem_ofFn, Standards.Fips204.BitPack_eq, Fin.getElem_fin]
    have hpack_cast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (w₁ w₂ : Vector ℕ 256), w₁ = w₂ →
        (Standards.Fips204.pack c₁ w₁).toList = (Standards.Fips204.pack c₂ w₂).toList := by
      intro c₁ c₂ hc w₁ w₂ hw; subst hc; subst hw; rfl
    refine hpack_cast hf.hbitlen_γ₁_add.symm _ _ ?_
    ext1 j hj
    have hb := hz.1 ⟨i, hi2⟩ ⟨j, hj⟩
    simp only [Vector.getElem_ofFn, Vector.getElem_map, polyOfRef_cast, Fin.getElem_fin]
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      simp only [Fin.getElem_fin] at hb
      have : |z[i][j]| ≤ (P.γ₁ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have := hf.hγ₁_le; omega)]
    change ((s.params.γ₁ : ℤ) - z[i][j]).toNat = _
    rw [← hf.hγ₁]
  · exact encodeHint_equiv_aux s hP h hz.2

/-- Algorithm 26 (`sigEncode`): exact equivalence. -/
theorem sigEncode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (ctilde : Standards.Fips204.𝔹 (Standards.Fips204.lam / 4))
      (z : Vector Standards.Fips204.R Standards.Fips204.ℓ) (h : Vector Standards.Fips204.R₂ Standards.Fips204.k)
      (hz : (∀ i : Fin Standards.Fips204.ℓ, Standards.Fips204.Within (-(Standards.Fips204.γ₁ - 1 : ℕ)) Standards.Fips204.γ₁ z[i]) ∧ Standards.Fips204.ones h ≤ Standards.Fips204.ω),
      bytesToRef (encodeSignature s
        ⟨bytesOfRef ctilde.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (z[i.val]'(by cases s <;> exact i.isLt))),
         fun i j => (h[i.val]'(by cases s <;> exact i.isLt))[j]⟩) =
        (Standards.Fips204.sigEncode ctilde z h hz).toList :=
  fun ctilde z h hz => @sigEncode_equiv_aux s (toParamSet s) rfl ctilde z h hz

private theorem sigDecode_append_local [P : Standards.Fips204.ParameterSet]
    (ctilde : Standards.Fips204.𝔹 (P.lam / 4))
    (x : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁))) P.ℓ)
    (y : Standards.Fips204.𝔹 (P.ω + P.k)) (h) :
    Standards.Fips204.sigDecode ((ctilde ++ x.flatten ++ y).cast h) =
      (ctilde, Vector.ofFn fun i => Standards.Fips204.BitUnpack (P.γ₁ - 1) P.γ₁ x[i],
       Standards.Fips204.HintBitUnpack y) := by
  simp only [Standards.Fips204.sigDecode, Standards.Fips204.split_append,
    Standards.Fips204.split_append', Standards.Fips204.parts_flatten]

private theorem sig_parts_local [P : Standards.Fips204.ParameterSet] (σ : Standards.Fips204.Signature) :
    ∃ (ctilde : Standards.Fips204.𝔹 (P.lam / 4))
      (x : Vector (Standards.Fips204.𝔹 (32 * Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁))) P.ℓ)
      (y : Standards.Fips204.𝔹 (P.ω + P.k)),
      σ = (ctilde ++ x.flatten ++ y).cast Standards.Fips204.σ_length.symm := by
  let p1 := Standards.Fips204.split _ (P.ω + P.k) σ Standards.Fips204.σ_length
  let p2 := Standards.Fips204.split (P.lam / 4) (P.ℓ * (32 * Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁))) p1.1
  refine ⟨p2.1, Standards.Fips204.parts P.ℓ _ p2.2, p1.2, ?_⟩
  rw [Standards.Fips204.flatten_parts]
  have e2 := Standards.Fips204.append_split (P.lam / 4) (P.ℓ * (32 * Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁))) p1.1 rfl
  have e1 := Standards.Fips204.append_split _ (P.ω + P.k) σ Standards.Fips204.σ_length
  simp only [Vector.cast_rfl] at e2
  rw [e2]
  apply Vector.toList_inj.mp
  simpa only [Vector.toList_cast] using (congrArg Vector.toList e1).symm

private theorem sigDecode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (σ : Standards.Fips204.Signature) :
    let hf := paramFacts_of_eq hP
    let (ctilde, z, h) := Standards.Fips204.sigDecode σ
    sigDecode s (bytesOfRef σ.toList) = h.map fun h' =>
      ⟨bytesOfRef ctilde.toList,
       fun i => polyOfRef (Standards.Fips204.R.cast (z[i.val]'(by have := hf.hℓ; omega))),
       fun i j => (h'[i.val]'(by have := hf.hk; omega))[j]⟩ := by
  have hf := paramFacts_of_eq hP
  obtain ⟨ctilde, x, y, rfl⟩ := sig_parts_local σ
  rw [sigDecode_append_local]
  have hbytes : bytesOfRef ((ctilde ++ x.flatten ++ y).cast Standards.Fips204.σ_length.symm).toList =
      bytesOfRef ctilde.toList ++ (bytesOfRef x.flatten.toList ++ bytesOfRef y.toList) := by
    simp only [Vector.toList_cast, Vector.toList_append, bytesOfRef_append, List.append_assoc]
  have hsig_len : (bytesOfRef ctilde.toList ++ (bytesOfRef x.flatten.toList ++ bytesOfRef y.toList)).length =
      digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k := by
    rw [← hbytes]
    have h := hf.hsig_len
    simp only [signatureBytes] at h
    simp only [length_bytesOfRef, Vector.length_toList, h]
  rw [hbytes]
  simp only [sigDecode, hsig_len, BEq.rfl, guard, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  have hd1 : (bytesOfRef ctilde.toList).length = digestBytes s := by simp [hf.hlam]
  have hd2 : (bytesOfRef x.flatten.toList).length = 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ := by
    simp only [length_bytesOfRef, Vector.length_toList, hf.hbitlen_γ₁_add, hf.hℓ]; ring
  rw [List.take_left' hd1, List.drop_left' hd1,
    show bytesOfRef ctilde.toList ++ (bytesOfRef x.flatten.toList ++ bytesOfRef y.toList) =
      (bytesOfRef ctilde.toList ++ bytesOfRef x.flatten.toList) ++ bytesOfRef y.toList by
        simp [List.append_assoc],
    List.drop_left' (by simp [hd1, hd2])]
  have hu := unpackHint_equiv_aux s hP y
  cases h_unp : unpackHint s (bytesOfRef y.toList) with
  | none =>
    rw [h_unp] at hu; simp only [Option.map_none] at hu; rw [← hu]; rfl
  | some h'' =>
    rw [h_unp] at hu; simp only [Option.map_some] at hu; rw [← hu]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq,
      Cslib.Crypto.MLDSA.FIPS204.Signature.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext i j
      simp only [Vector.getElem_ofFn, polyOfRef_cast]
      have hbu := unpackCoeff_eq_unpack (Standards.Fips204.bitlen (P.γ₁ - 1 + P.γ₁)) x (i.cast hf.hℓ.symm) j
      simp only [Fin.val_cast] at hbu
      have happ : unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE
          (bytesOfRef x.flatten.toList ++ bytesOfRef y.toList))
          (s.params.γ₁.log2 + 1) (256 * i.val + j.val) =
          unpackCoeff (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef x.flatten.toList))
            (s.params.γ₁.log2 + 1) (256 * i.val + j.val) := by
        simp only [unpackCoeff, Cslib.Crypto.Keccak.bytesToBitsLE, List.flatMap_append]
        have hi : i.val < s.params.ℓ := i.isLt
        have hj : j.val < 256 := j.isLt
        have hidx : 256 * i.val + j.val + 1 ≤ 256 * s.params.ℓ := by omega
        have h1 : (s.params.γ₁.log2 + 1) * (256 * i.val + j.val) ≤
            (bytesOfRef x.flatten.toList |>.flatMap Cslib.Crypto.Keccak.byteBitsLE).length := by
          rw [← Cslib.Crypto.Keccak.bytesToBitsLE, Cslib.Crypto.Keccak.length_bytesToBitsLE, hd2]
          nlinarith
        have h2 : (s.params.γ₁.log2 + 1) ≤
            ((bytesOfRef x.flatten.toList |>.flatMap Cslib.Crypto.Keccak.byteBitsLE).drop
              ((s.params.γ₁.log2 + 1) * (256 * i.val + j.val))).length := by
          rw [List.length_drop, ← Cslib.Crypto.Keccak.bytesToBitsLE,
            Cslib.Crypto.Keccak.length_bytesToBitsLE, hd2]
          have hmul : (s.params.γ₁.log2 + 1) * (256 * i.val + j.val) + (s.params.γ₁.log2 + 1) ≤
              8 * (32 * (s.params.γ₁.log2 + 1) * s.params.ℓ) := by nlinarith
          omega
        rw [List.drop_append_of_le_length h1, List.take_append_of_le_length h2]
      rw [happ, ← hf.hbitlen_γ₁_add, hbu, Standards.Fips204.BitUnpack_eq]
      simp only [Fin.getElem_fin, Vector.getElem_map, Int.cast_sub, Int.cast_natCast]
      change (s.params.γ₁ : ZMod 8380417) - _ = _
      rw [← hf.hγ₁]; rfl
    · funext i j; simp

/-- Algorithm 27 (`sigDecode`): exact equivalence on every `σ : Standards.Fips204.Signature`. -/
theorem sigDecode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (σ : Standards.Fips204.Signature),
      let (ctilde, z, h) := Standards.Fips204.sigDecode σ
      sigDecode s (bytesOfRef σ.toList) = h.map fun h' =>
        ⟨bytesOfRef ctilde.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (z[i.val]'(by cases s <;> exact i.isLt))),
         fun i j => (h'[i.val]'(by cases s <;> exact i.isLt))[j]⟩ :=
  fun σ => @sigDecode_equiv_aux s (toParamSet s) rfl σ

private theorem w1Encode_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (w₁ : Vector Standards.Fips204.R P.k)
    (hw : ∀ i : Fin P.k, Standards.Fips204.Within 0 ((Standards.Fips204.q - 1) / (2 * P.γ₂) - 1 : ℕ) w₁[i])
    (μ : Standards.Fips204.𝔹 64) :
    commitmentInput s (fun i j => (w₁[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))[j])
      (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μ.toList)) =
      Standards.bitsOfBytesLsb (μ.toList ++ (Standards.Fips204.w1Encode w₁ hw).toList) := by
  have hf := paramFacts_of_eq hP
  simp only [commitmentInput, Standards.bitsOfBytesLsb_append, bytesToBitsLE_eq_bitsOfBytesLsb,
    bytesToRef_bytesOfRef]
  apply congrArg (Standards.bitsOfBytesLsb μ.toList ++ ·)
  rw [packCoeffs_eq_flatten_pack]
  apply congrArg Standards.bitsOfBytesLsb
  simp only [Standards.Fips204.w1Encode, Vector.toList_cast]
  refine vector_flatten_toList_congr hf.hk.symm (by rw [hf.hbitlen_w1]) _ _ fun i hi1 hi2 => ?_
  simp only [Vector.getElem_ofFn, Standards.Fips204.SimpleBitPack_eq, Fin.getElem_fin]
  have hpack_cast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (w₁ w₂ : Vector ℕ 256), w₁ = w₂ →
      (Standards.Fips204.pack c₁ w₁).toList = (Standards.Fips204.pack c₂ w₂).toList := by
    intro c₁ c₂ hc w₁ w₂ hw; subst hc; subst hw; rfl
  refine hpack_cast hf.hbitlen_w1.symm _ _ ?_
  ext1 j hj; simp

/-- Algorithm 28 (`w1Encode`) and commitment-hash input equivalence. -/
theorem w1Encode_equiv (s : Level) :
    letI := toParamSet s
    ∀ (w₁ : Vector Standards.Fips204.R Standards.Fips204.k)
      (hw : ∀ i : Fin Standards.Fips204.k, Standards.Fips204.Within 0 ((Standards.Fips204.q - 1) / (2 * Standards.Fips204.γ₂) - 1 : ℕ) w₁[i])
      (μ : Standards.Fips204.𝔹 64),
      commitmentInput s (fun i j => (w₁[i.val]'(by cases s <;> exact i.isLt))[j])
        (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μ.toList)) =
        Standards.bitsOfBytesLsb (μ.toList ++ (Standards.Fips204.w1Encode w₁ hw).toList) :=
  fun w₁ hw μ => @w1Encode_equiv_aux s (toParamSet s) rfl w₁ hw μ

/-- Pure-mode context framing (Algorithms 2 & 3): `formatMessage` matches `Standards.Fips204.formatted 0`. -/
theorem formatMessage_equiv (M : List Bool) (ctx : List Byte) (_hctx : ctx.length ≤ 255) :
    formatMessage M ctx = Standards.Fips204.formatted 0 (bytesToRef ctx) M := by
  rw [formatMessage, Standards.Fips204.formatted, Standards.Fips204.BytesToBits_eq, bytesToBitsLE_eq_bitsOfBytesLsb]
  congr 1; congr 1
  simp only [bytesToRef, List.map_cons]
  have h0 : (Standards.Fips204.IntegerToBytes 0 1).toList = [byteToRef 0] := by decide
  have h1 : (Standards.Fips204.IntegerToBytes (ctx.map byteToRef).length 1).toList =
      [byteToRef (Fin.ofNat 256 ctx.length)] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    apply BitVec.eq_of_toNat_eq
    simp only [Vector.getElem_toList, Standards.Fips204.toNat_IntegerToBytes, pow_zero, Nat.div_one,
      List.length_map, List.getElem_singleton, toNat_byteToRef, Fin.val_ofNat]
  rw [h0, h1]; rfl

/-! ## Section 5: Pseudorandom Sampling and Expansion (Algorithms 14-15, 29-34) -/

/-- Algorithm 14 (`CoeffFromThreeBytes`): exact equivalence. -/
theorem coeffFromThreeBytes_equiv (b₀ b₁ b₂ : Standards.Byte) :
    (let x := nttCandidate (byteOfRef b₀) (byteOfRef b₁) (byteOfRef b₂)
     if x < 8380417 then some (x : ZMod 8380417) else none) =
      (Standards.Fips204.CoeffFromThreeBytes b₀ b₁ b₂).map zOfRef := by
  simp only [nttCandidate, Standards.Fips204.CoeffFromThreeBytes, val_byteOfRef, Id.run, pure]
  have hb₀ := b₀.isLt; have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
  have hmod : (if b₂.toNat > 127 then b₂.toNat - 128 else b₂.toNat) = b₂.toNat % 128 := by
    split_ifs <;> omega
  have hcalc : b₀.toNat + 256 * b₁.toNat + 65536 * (b₂.toNat % 128) =
      2 ^ 16 * (b₂.toNat % 128) + 2 ^ 8 * b₁.toNat + b₀.toNat := by omega
  dsimp only [Standards.Fips204.q]
  rw [hcalc]
  by_cases hgt : b₂.toNat > 127
  · have hsub : b₂.toNat - 128 = b₂.toNat % 128 := by omega
    simp only [hgt, ↓reduceIte, hsub]
    split_ifs with h1
    · apply congrArg some; apply ZMod.val_injective
      simp only [val_zOfRef, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
    · rfl
  · have hsub : b₂.toNat = b₂.toNat % 128 := by omega
    simp only [hgt, ↓reduceIte, ← hsub]
    split_ifs with h1
    · apply congrArg some; apply ZMod.val_injective
      simp only [val_zOfRef, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
    · rfl

/-- Algorithm 15 (`CoeffFromHalfByte`): exact equivalence for all standard parameter sets. -/
theorem coeffFromHalfByte_equiv (s : Level) :
    letI := toParamSet s
    ∀ (b : Fin 16),
      boundedCoeff s.params.η b.val = (Standards.Fips204.CoeffFromHalfByte b).map (fun x => (x.val : ZMod 8380417)) := by
  cases s <;> decide

private theorem coeffFromHalfByte_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (b : Fin 16) :
    boundedCoeff s.params.η b.val = (Standards.Fips204.CoeffFromHalfByte b).map (fun x => (x.val : ZMod 8380417)) := by
  subst hP; exact coeffFromHalfByte_equiv s b

/-- `rejNTTCoefficients` on `3 * t` stream bytes matches `Standards.Fips204.accepted`. -/
private theorem rejNTTCoefficients_eq_accepted [F : Standards.Fips202.Functions]
    (ρ : Standards.Bytes) (t : ℕ) :
    rejNTTCoefficients (bytesOfRef (Standards.Fips204.G ρ (3 * t)).toList) =
      (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ) t).map zOfRef := by
  induction t with
  | zero =>
    have h0 : (Standards.Fips204.G ρ 0).toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    simp [h0, bytesOfRef, rejNTTCoefficients, Standards.Fips204.accepted]
  | succ t ih =>
    have hsplit : bytesOfRef (Standards.Fips204.G ρ (3 * (t + 1))).toList =
        bytesOfRef (Standards.Fips204.G ρ (3 * t)).toList ++
        [byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t)),
         byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 1)),
         byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 2))] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      simp only [List.getElem_append, length_bytesOfRef, Vector.length_toList]
      split_ifs with hlt
      · simp [bytesOfRef, Standards.Fips204.Extendable.getElem]
      · have hidx : i = 3 * t ∨ i = 3 * t + 1 ∨ i = 3 * t + 2 := by simp at hi; omega
        rcases hidx with rfl | rfl | rfl <;>
          simp [bytesOfRef, Standards.Fips204.Extendable.getElem]
    have h3 : ∀ (xs ys : List Byte), 3 ∣ xs.length →
        rejNTTCoefficients (xs ++ ys) = rejNTTCoefficients xs ++ rejNTTCoefficients ys := by
      intro xs ys hdiv
      obtain ⟨m, hm⟩ := hdiv
      induction m generalizing xs with
      | zero =>
        obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        rfl
      | succ m ihm =>
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · simp at hm
        · simp at hm; omega
        · simp at hm; omega
        · simp only [List.length_cons] at hm
          simp only [List.cons_append, rejNTTCoefficients]
          split_ifs <;> simp [ihm rest (by omega)]
    rw [hsplit, h3 _ _ ⟨t, by simp⟩, ih]
    simp only [Standards.Fips204.accepted, List.range_succ, List.flatMap_append,
      List.filterMap_append, List.map_append, List.flatMap_singleton, Standards.Fips204.RejNTTPoly.candidates]
    congr 1
    simp only [rejNTTCoefficients, List.filterMap_cons, List.filterMap_nil, id_eq]
    have hc := coeffFromThreeBytes_equiv
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t))
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 1))
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 2))
    cases href : Standards.Fips204.CoeffFromThreeBytes
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t))
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 1))
      (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 2)) with
    | none =>
      rw [href] at hc; simp only [Option.map_none] at hc
      by_cases hlt : nttCandidate (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t)))
          (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 1)))
          (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 2))) < 8380417
      · simp [hlt] at hc
      · simp [hlt]
    | some z =>
      rw [href] at hc; simp only [Option.map_some] at hc
      by_cases hlt : nttCandidate (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t)))
          (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 1)))
          (byteOfRef (Standards.Fips204.stream Standards.Fips204.G ρ (3 * t + 2))) < 8380417
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc; simp [hlt, hc]
      · simp [hlt] at hc

/-- Algorithm 30 (`RejNTTPoly`): exact characterization against normative `Standards.Fips204.RejNTTPoly`
and the 298-triple (894-byte) Appendix C rejection cutoff. -/
theorem rejNTTPoly_equiv_bounded {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) (ρ : Standards.Fips204.𝔹 34) :
    rejNTTPoly (H.h128.readBytes (bytesOfRef ρ.toList) 894) =
      if (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298).length < 256 then
        none
      else
        (Standards.Fips204.RejNTTPoly ρ).map polyOfRef := by
  have hread : H.h128.readBytes (bytesOfRef ρ.toList) 894 =
      bytesOfRef (Standards.Fips204.G ρ.toList (3 * 298)).toList := by
    apply bytesToRef_injective
    rw [h_shake.readBytes_h128, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
  rw [hread, rejNTTPoly, rejNTTCoefficients_eq_accepted ρ.toList 298]
  by_cases hlt : (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298).length < 256
  · simp [asPoly, hlt]
  · simp only [hlt, ↓reduceIte]
    have hsome : ∃ â, Standards.Fips204.RejNTTPoly ρ = some â := by
      let l := Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298
      have hl_len : 256 ≤ l.length := by simpa [l] using Nat.le_of_not_lt hlt
      let â : Standards.Fips204.Tq := Standards.first 256 l hl_len
      refine ⟨â, (Standards.Fips204.RejNTTPoly_eq_some ρ â).2 ⟨298, ?_⟩⟩
      have hâ_list : â.toList = l.take 256 := by simp [â, Standards.first]
      rw [hâ_list]
      exact List.take_prefix 256 l
    obtain ⟨â, hâ⟩ := hsome
    rw [hâ, Option.map_some]
    obtain ⟨t, ht⟩ := (Standards.Fips204.RejNTTPoly_eq_some ρ â).1 hâ
    have hpre : â.toList <+: Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298 := by
      have h1 := ht.trans (Standards.Fips204.accepted_prefix (Standards.Fips204.RejNTTPoly.candidates ρ.toList) (Nat.le_max_left t 298))
      have h2 := (List.take_prefix 256 (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298)).trans
        (Standards.Fips204.accepted_prefix (Standards.Fips204.RejNTTPoly.candidates ρ.toList) (Nat.le_max_right t 298))
      have heq := (List.prefix_of_prefix_length_le h1 h2 (by simp; omega)).eq_of_length
        (by simp; omega)
      rw [heq]; exact List.take_prefix ..
    have htake : (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298).take 256 = â.toList := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.take_left' (by simp)]
    simp only [asPoly, List.size_toArray, List.length_map, hlt, ↓reduceIte, Option.some.injEq]
    funext j
    rw [getElem!_pos _ j.val (by simp; have := j.isLt; omega), List.getElem_toArray, List.getElem_map]
    have hget := List.getElem_of_eq htake (i := j.val) (by simp only [List.length_take]; have := j.isLt; omega)
    simp only [List.getElem_take, Vector.getElem_toList] at hget
    rw [hget]; rfl

/-- Algorithm 30 (`RejNTTPoly`) soundness against unbounded `Standards.Fips204.RejNTTPoly`:
every accepted output of `Cslib`'s bounded sampler equals the unbounded FIPS 204 output. -/
theorem rejNTTPoly_sound {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) (ρ : Standards.Fips204.𝔹 34) {v : Poly}
    (hv : rejNTTPoly (H.h128.readBytes (bytesOfRef ρ.toList) 894) = some v) :
    ∃ â, Standards.Fips204.RejNTTPoly ρ = some â ∧ polyOfRef â = v := by
  rw [rejNTTPoly_equiv_bounded h_shake] at hv
  by_cases hlt : (Standards.Fips204.accepted (Standards.Fips204.RejNTTPoly.candidates ρ.toList) 298).length < 256
  · simp [hlt] at hv
  · simp only [hlt, ↓reduceIte] at hv
    obtain ⟨â, hâ, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨â, hâ, rfl⟩

/-- `rejBoundedPoly` stream candidates match `Standards.Fips204.accepted`. -/
private theorem rejBounded_eq_accepted_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (ρ : Standards.Bytes) (t : ℕ) :
    ((bytesOfRef (Standards.Fips204.H ρ t).toList).flatMap fun b =>
      ([b.val % 16, b.val / 16].filterMap (boundedCoeff s.params.η))) =
      (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ) t).map (fun x => (x.val : ZMod 8380417)) := by
  induction t with
  | zero =>
    have h0 : (Standards.Fips204.H ρ 0).toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    simp [h0, bytesOfRef, Standards.Fips204.accepted]
  | succ t ih =>
    have hsplit : bytesOfRef (Standards.Fips204.H ρ (t + 1)).toList =
        bytesOfRef (Standards.Fips204.H ρ t).toList ++ [byteOfRef (Standards.Fips204.stream Standards.Fips204.H ρ t)] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_append, length_bytesOfRef, Vector.length_toList]
      split_ifs with hlt
      · simp [bytesOfRef, Standards.Fips204.Extendable.getElem]
      · have : i = t := by simp at hi; omega
        subst this; simp [bytesOfRef, Standards.Fips204.Extendable.getElem]
    rw [hsplit, List.flatMap_append, ih]
    simp only [Standards.Fips204.accepted, List.range_succ, List.flatMap_append,
      List.filterMap_append, List.map_append, List.flatMap_singleton,
      Standards.Fips204.RejBoundedPoly.candidates]
    congr 1
    simp only [val_byteOfRef]
    set b := Standards.Fips204.stream Standards.Fips204.H ρ t
    have hlo := coeffFromHalfByte_equiv_aux s hP (Standards.mod b.toNat 16)
    have hhi := coeffFromHalfByte_equiv_aux s hP ⟨b.toNat / 16, by have := b.isLt; omega⟩
    have hmod16 : (Standards.mod (b.toNat : ℤ) 16).val = b.toNat % 16 := by
      simp only [Standards.val_mod]; omega
    rw [hmod16] at hlo
    simp only [List.filterMap_cons, List.filterMap_nil, id_eq]
    cases hc0 : Standards.Fips204.CoeffFromHalfByte (Standards.mod b.toNat 16) <;>
      cases hc1 : Standards.Fips204.CoeffFromHalfByte ⟨b.toNat / 16, by have := b.isLt; omega⟩ <;>
      simp only [hc0, hc1, Option.map_none, Option.map_some] at hlo hhi <;>
      (dsimp only [b] at hlo hhi; simp only [hlo, hhi]; rfl)

private theorem rejBoundedPoly_equiv_bounded_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 66) :
    rejBoundedPoly s (H.h256.readBytes (bytesOfRef ρ.toList) 481) =
      if (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481).length < 256 then
        none
      else
        (Standards.Fips204.RejBoundedPoly ρ).map (fun a => fun j => (a[j].val : ZMod 8380417)) := by
  have hread : H.h256.readBytes (bytesOfRef ρ.toList) 481 =
      bytesOfRef (Standards.Fips204.H ρ.toList 481).toList := by
    apply bytesToRef_injective
    rw [h_shake.readBytes_h256, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
  rw [hread, rejBoundedPoly, rejBounded_eq_accepted_aux s hP ρ.toList 481]
  by_cases hlt : (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481).length < 256
  · simp [asPoly, hlt]
  · simp only [hlt, ↓reduceIte]
    have hsome : ∃ a, Standards.Fips204.RejBoundedPoly ρ = some a := by
      let l := Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481
      have hl_len : 256 ≤ l.length := by simpa [l] using Nat.le_of_not_lt hlt
      let a := Standards.first 256 l hl_len
      refine ⟨a, (Standards.Fips204.RejBoundedPoly_eq_some ρ a).2 ⟨481, ?_⟩⟩
      have ha_list : a.toList = l.take 256 := by simp [a, Standards.first]
      rw [ha_list]
      exact List.take_prefix 256 l
    obtain ⟨a, ha⟩ := hsome
    rw [ha, Option.map_some]
    obtain ⟨t, ht⟩ := (Standards.Fips204.RejBoundedPoly_eq_some ρ a).1 ha
    have hpre : a.toList <+: Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481 := by
      have h1 := ht.trans (Standards.Fips204.accepted_prefix (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) (Nat.le_max_left t 481))
      have h2 := (List.take_prefix 256 (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481)).trans
        (Standards.Fips204.accepted_prefix (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) (Nat.le_max_right t 481))
      have heq := (List.prefix_of_prefix_length_le h1 h2 (by simp; omega)).eq_of_length
        (by simp; omega)
      rw [heq]; exact List.take_prefix ..
    have htake : (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481).take 256 = a.toList := by
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.take_left' (by simp)]
    simp only [asPoly, List.size_toArray, List.length_map, hlt, ↓reduceIte, Option.some.injEq]
    funext j
    rw [getElem!_pos _ j.val (by simp; have := j.isLt; omega), List.getElem_toArray, List.getElem_map]
    have hget := List.getElem_of_eq htake (i := j.val) (by simp only [List.length_take]; have := j.isLt; omega)
    simp only [List.getElem_take, Vector.getElem_toList] at hget
    rw [hget]; rfl

/-- Algorithm 31 (`RejBoundedPoly`): exact characterization against normative `Standards.Fips204.RejBoundedPoly`
and the 481-byte Appendix C rejection cutoff. -/
theorem rejBoundedPoly_equiv_bounded (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 66),
      rejBoundedPoly s (H.h256.readBytes (bytesOfRef ρ.toList) 481) =
        if (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481).length < 256 then
          none
        else
          (Standards.Fips204.RejBoundedPoly ρ).map (fun a => fun j => (a[j].val : ZMod 8380417)) :=
  fun ρ => @rejBoundedPoly_equiv_bounded_aux s (toParamSet s) H F rfl h_shake ρ

private theorem rejBoundedPoly_sound_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 66) {p : Poly}
    (hp : rejBoundedPoly s (H.h256.readBytes (bytesOfRef ρ.toList) 481) = some p) :
    ∃ b, Standards.Fips204.RejBoundedPoly ρ = some b ∧ p = fun j => (b[j].val : ZMod 8380417) := by
  rw [rejBoundedPoly_equiv_bounded_aux s hP h_shake] at hp
  by_cases hlt : (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates ρ.toList) 481).length < 256
  · simp [hlt] at hp
  · simp only [hlt, ↓reduceIte] at hp
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨b, hb, rfl⟩

/-- Algorithm 31 (`RejBoundedPoly`) soundness against unbounded `Standards.Fips204.RejBoundedPoly`. -/
theorem rejBoundedPoly_sound (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 66) {p : Poly},
      rejBoundedPoly s (H.h256.readBytes (bytesOfRef ρ.toList) 481) = some p →
      ∃ b, Standards.Fips204.RejBoundedPoly ρ = some b ∧ p = fun j => (b[j].val : ZMod 8380417) :=
  fun ρ _ hp => @rejBoundedPoly_sound_aux s (toParamSet s) H F rfl h_shake ρ _ hp

/-- Fisher-Yates bridge invariant relating `Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse` + `signedTail ∘ t.perm.symm`
to `Standards.Fips204.place`. -/
private theorem sampleInBall_loop_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (signs : List Bool) (hsigns : signs.length = 64)
    (bytes : List Byte) (i n : ℕ) (hi_lo : 256 - P.τ ≤ i) (hin : i + n = 256)
    (c : Standards.Fips204.R) (e : Equiv.Perm Byte)
    (hinv : ∀ k : Fin 256,
      (k.val < i → (c[k] : ZMod 8380417) = signedTail s signs (e.symm k)) ∧
      (i ≤ k.val → c[k] = 0 ∧ e.symm k = k)) :
    (Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse i n bytes).map (fun t => signedTail s signs ∘ (e.trans t.perm).symm) =
      (let r := (bytesToRef bytes).foldl (Standards.Fips204.place signs) (c, i)
       if r.2 < 256 then none else some (polyOfRef (Standards.Fips204.R.cast r.1))) := by
  have hf := paramFacts_of_eq hP
  induction bytes generalizing i n c e with
  | nil =>
    cases n with
    | zero =>
      have hi256 : i = 256 := by omega
      subst hi256
      simp only [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_zero,
        Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace.perm, Equiv.trans_refl,
        Option.map_some, bytesToRef, List.map_nil, List.foldl_nil, lt_self_iff_false,
        ↓reduceIte, Option.some.injEq]
      funext k
      simp only [Function.comp_apply, polyOfRef_cast]
      exact (hinv k).1 k.isLt |>.symm
    | succ k =>
      have hilt : i < 256 := by omega
      simp [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_nil, bytesToRef, hilt]
  | cons b rest ih =>
    cases n with
    | zero =>
      have hi256 : i = 256 := by omega
      subst hi256
      have hnoop : ∀ (l : Standards.Bytes), l.foldl (Standards.Fips204.place signs) (c, 256) = (c, 256) := by
        intro l
        induction l with
        | nil => rfl
        | cons x l ihl => simp [Standards.Fips204.place, ihl]
      simp only [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_zero,
        Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace.perm, Equiv.trans_refl,
        Option.map_some, bytesToRef, List.map_cons, hnoop, lt_self_iff_false,
        ↓reduceIte, Option.some.injEq]
      funext k
      simp only [Function.comp_apply, polyOfRef_cast]
      exact (hinv k).1 k.isLt |>.symm
    | succ k =>
      have hilt : i < 256 := by omega
      simp only [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_cons, bytesToRef, List.map_cons, List.foldl_cons]
      by_cases hgt : i < b.val
      · have hnot : ¬ (i < 256 ∧ (byteToRef b).toNat ≤ i) := by simp; omega
        simp only [hgt, ↓reduceDIte, Option.map_map, Standards.Fips204.place, hnot]
        have hfn : ((fun t : Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace i (k + 1) =>
              signedTail s signs ∘ (e.trans t.perm).symm) ∘
            Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace.reject b hgt) =
            fun t => signedTail s signs ∘ (e.trans t.perm).symm := rfl
        rw [hfn]
        exact ih i (k + 1) hi_lo hin c e hinv
      · have hle : b.val ≤ i := Nat.le_of_not_gt hgt
        have hcond : i < 256 ∧ (byteToRef b).toNat ≤ i := ⟨hilt, by simpa using hle⟩
        simp only [hgt, ↓reduceDIte, Option.map_map]
        let e' := e.trans (Equiv.swap (Fin.ofNat 256 i) b)
        have hfn : ((fun t : Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace i (k + 1) =>
              signedTail s signs ∘ (e.trans t.perm).symm) ∘
            Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace.accept b hle) =
            fun t : Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace (i + 1) k =>
              signedTail s signs ∘ (e'.trans t.perm).symm := by
          funext t x; simp [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.Trace.perm, e']
        rw [hfn]
        let c' := (c.set i c[b.val]).set b.val ((-1 : ℤ) ^ (signs.getD (i + P.τ - 256) false).toNat)
        have hplace : Standards.Fips204.place signs (c, i) (byteToRef b) = (c', i + 1) := by
          unfold Standards.Fips204.place
          split_ifs with h
          · simp only [toNat_byteToRef, c']
          · exact False.elim (h hcond)
        have hsign_eq : (((-1 : ℤ) ^ (signs.getD (i + P.τ - 256) false).toNat : ℤ) : ZMod 8380417) =
            signedTail s signs ⟨i, hilt⟩ := by
          have hτle := hf.hτ_le
          have hidx_lt : i - (256 - P.τ) < signs.length := by rw [hsigns]; omega
          have hidx_eq : i + P.τ - 256 = i - (256 - P.τ) := by omega
          have hτs : s.params.τ = P.τ := hf.hτ.symm
          unfold signedTail
          rw [hτs]
          simp only [show ¬ i < 256 - P.τ by omega, ↓reduceIte, hidx_eq,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          cases hbit : signs[i - (256 - P.τ)] <;>
            simp [List.getElem?_eq_getElem hidx_lt, hbit]
        have hofNat_i : (Fin.ofNat 256 i : Byte) = ⟨i, hilt⟩ := Fin.ext (Nat.mod_eq_of_lt hilt)
        have hinv' : ∀ x : Fin 256,
            (x.val < i + 1 → (c'[x] : ZMod 8380417) = signedTail s signs (e'.symm x)) ∧
            (i + 1 ≤ x.val → c'[x] = 0 ∧ e'.symm x = x) := by
          intro x
          have he' : e'.symm x = e.symm (Equiv.swap ⟨i, hilt⟩ b x) := by
            simp only [e', Equiv.symm_trans_apply, Equiv.symm_swap, hofNat_i]
          constructor
          · intro hx
            rw [he']
            by_cases hxb : x = b
            · subst hxb
              simp only [c', Fin.getElem_fin, Vector.getElem_set_self, Equiv.swap_apply_right,
                (hinv ⟨i, hilt⟩).2 (le_refl i)]
              exact hsign_eq
            · have hne_val : x.val ≠ b.val := fun h => hxb (Fin.ext h)
              simp only [c', Fin.getElem_fin, Vector.getElem_set_ne _ _ (Ne.symm hne_val)]
              by_cases hxi : x.val = i
              · have hxi' : x = ⟨i, hilt⟩ := Fin.ext hxi
                subst hxi'
                have hb_lt : b.val < i := by omega
                simp only [Vector.getElem_set_self, Equiv.swap_apply_left]
                simpa only [Fin.getElem_fin] using (hinv b).1 hb_lt
              · have hx_lt : x.val < i := by omega
                have hne_i : x ≠ ⟨i, hilt⟩ := fun h => hxi (congrArg Fin.val h)
                simp only [Vector.getElem_set_ne _ _ (Ne.symm hxi),
                  Equiv.swap_apply_of_ne_of_ne hne_i hxb]
                simpa only [Fin.getElem_fin] using (hinv x).1 hx_lt
          · intro hx
            have hne_i : x ≠ ⟨i, hilt⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
            have hne_b : x ≠ b := fun h => by have hv := congrArg Fin.val h; omega
            have hne_iv : x.val ≠ i := by omega
            have hne_bv : x.val ≠ b.val := by omega
            rw [he', Equiv.swap_apply_of_ne_of_ne hne_i hne_b]
            simp only [c', Fin.getElem_fin, Vector.getElem_set_ne _ _ (Ne.symm hne_bv),
              Vector.getElem_set_ne _ _ (Ne.symm hne_iv)]
            simpa only [Fin.getElem_fin] using (hinv x).2 (by omega)
        rw [hplace]
        exact ih (i + 1) k (by omega) (by omega) c' e' hinv'

private theorem sampleInBall_equiv_bounded_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 (P.lam / 4)) :
    H.sampleInBall s (bytesOfRef ρ.toList) =
      (let r := ((Standards.Fips204.H ρ.toList 221).toList.drop 8).foldl
        (Standards.Fips204.place (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList)
        (0, 256 - P.τ)
       if r.2 < 256 then none else some (polyOfRef (Standards.Fips204.R.cast r.1))) := by
  have hf := paramFacts_of_eq hP
  have hread : H.h256.readBytes (bytesOfRef ρ.toList) 221 =
      bytesOfRef (Standards.Fips204.H ρ.toList 221).toList := by
    apply bytesToRef_injective
    rw [h_shake.readBytes_h256, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
  have htake8 : (Standards.Fips204.H ρ.toList 221).toList.take 8 = (Standards.Fips204.H ρ.toList 8).toList := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [Standards.Fips204.Extendable.getElem]
  have hsigns : Cslib.Crypto.Keccak.bytesToBitsLE
      ((H.h256.readBytes (bytesOfRef ρ.toList) 221).take 8) =
      (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList := by
    rw [hread, ← bytesOfRef_take, htake8, bytesToBitsLE_eq_BytesToBits, bytesToRef_bytesOfRef]
  simp only [Xofs.sampleInBall, sampleInBallBytes, Option.bind_eq_bind, Option.pure_def]
  rw [hsigns, hread, ← bytesOfRef_drop, ← hf.hτ]
  have hτ_le := hf.hτ_le
  have hloop := sampleInBall_loop_equiv_aux s hP
    (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList
    (by simp) (bytesOfRef ((Standards.Fips204.H ρ.toList 221).toList.drop 8))
    (256 - P.τ) P.τ le_rfl (by omega) 0 (Equiv.refl _) (fun k => by
      constructor
      · intro hk
        rw [hf.hτ] at hk
        simp only [Equiv.refl_symm, Equiv.refl_apply, signedTail, hk, ↓reduceIte]
        change ((Vector.replicate 256 (0 : ℤ))[k] : ZMod 8380417) = 0; simp
      · intro _; exact ⟨by change (Vector.replicate 256 (0 : ℤ))[k] = 0; simp, rfl⟩)
  rw [bytesToRef_bytesOfRef] at hloop
  simpa only [Option.map_eq_bind, Function.comp_def, Equiv.refl_trans] using hloop

/-- Algorithm 29 (`SampleInBall`): exact characterization on the 221-byte Appendix C cutoff. -/
theorem sampleInBall_equiv_bounded (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 (Standards.Fips204.lam / 4)),
      H.sampleInBall s (bytesOfRef ρ.toList) =
        (let r := ((Standards.Fips204.H ρ.toList 221).toList.drop 8).foldl
          (Standards.Fips204.place (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList)
          (0, 256 - Standards.Fips204.τ)
         if r.2 < 256 then none else some (polyOfRef (Standards.Fips204.R.cast r.1))) :=
  fun ρ => @sampleInBall_equiv_bounded_aux s (toParamSet s) H F rfl h_shake ρ

private theorem sampleInBall_sound_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 (P.lam / 4)) {c : Poly}
    (hc : H.sampleInBall s (bytesOfRef ρ.toList) = some c) :
    ∃ c_ref, Standards.Fips204.SampleInBall ρ = some c_ref ∧ polyOfRef (Standards.Fips204.R.cast c_ref) = c := by
  rw [sampleInBall_equiv_bounded_aux s hP h_shake] at hc
  dsimp only at hc
  generalize hr : ((Standards.Fips204.H ρ.toList 221).toList.drop 8).foldl
    (Standards.Fips204.place (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList)
    (0, 256 - P.τ) = r at hc
  by_cases hlt : r.2 < 256
  · simp [hlt] at hc
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
    have hle : ∀ (l : Standards.Bytes) (st : Standards.Fips204.R × ℕ),
        st.2 ≤ 256 → (l.foldl (Standards.Fips204.place (Standards.Fips204.BytesToBits (Standards.Fips204.H ρ.toList 8).toList).toList) st).2 ≤ 256 := by
      intro l
      induction l with
      | nil => intro st hst; exact hst
      | cons x l ih =>
        intro st hst
        simp only [List.foldl_cons]
        apply ih
        simp only [Standards.Fips204.place]
        split_ifs with h <;> omega
    have hr_le : r.2 ≤ 256 := by rw [← hr]; exact hle _ _ (Nat.sub_le 256 P.τ)
    have hr2 : r.2 = 256 := by omega
    have hdrop_eq : (Standards.Fips204.H ρ.toList 221).toList.drop 8 =
        (List.range 213).map (fun t => Standards.Fips204.stream Standards.Fips204.H ρ.toList (8 + t)) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [Standards.Fips204.Extendable.getElem]
    refine ⟨r.1, (Standards.Fips204.SampleInBall_eq_some ρ r.1).2 ⟨213, ?_⟩, hc⟩
    rw [← hdrop_eq, hr]
    exact Prod.ext rfl hr2

/-- Algorithm 29 (`SampleInBall`) soundness against unbounded `Standards.Fips204.SampleInBall`. -/
theorem sampleInBall_sound (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 (Standards.Fips204.lam / 4)) {c : Poly},
      H.sampleInBall s (bytesOfRef ρ.toList) = some c →
      ∃ c_ref, Standards.Fips204.SampleInBall ρ = some c_ref ∧ polyOfRef (Standards.Fips204.R.cast c_ref) = c :=
  fun ρ _ hc => @sampleInBall_sound_aux s (toParamSet s) H F rfl h_shake ρ _ hc

private theorem ofFnM_get {m : ℕ} {α : Type} {f : Fin m → Option α} {v : Vector α m}
    (hv : Vector.ofFnM f = some v) (i : Fin m) : f i = some (v.get i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [Vector.ofFnM_succ] at hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨_, hp, _, hl, rfl⟩ := hv
    exact Fin.lastCases (by simpa using hl) (fun j => by simpa using ih hp j) i

private theorem expandA_sound_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 32) {A : PublicMatrix s}
    (hA : H.expandA s (bytesOfRef ρ.toList) = some A) :
    let hf := paramFacts_of_eq hP
    ∃ Â, Standards.Fips204.ExpandA ρ = some Â ∧
      ∀ (i : Fin s.params.k) (j : Fin s.params.ℓ),
        A i j = polyOfRef (Standards.Fips204.NTTinv ((Â[i.val]'(by have := hf.hk; omega))[j.val]'(by have := hf.hℓ; omega))) := by
  have hf := paramFacts_of_eq hP
  obtain ⟨mat, hmat, rfl⟩ : ∃ mat,
      (Vector.ofFnM fun row : Fin s.params.k =>
        Vector.ofFnM fun col : Fin s.params.ℓ =>
          fromNTT <$> rejNTTPoly (H.h128.readBytes
            (bytesOfRef ρ.toList ++ [Fin.ofNat 256 col.val, Fin.ofNat 256 row.val]) 894)) = some mat ∧
      A = fun i j => ((mat.get i).get j).get := by
    rw [Xofs.expandA] at hA
    cases hmat : (Vector.ofFnM fun row : Fin s.params.k =>
        Vector.ofFnM fun col : Fin s.params.ℓ =>
          fromNTT <$> rejNTTPoly (H.h128.readBytes
            (bytesOfRef ρ.toList ++ [Fin.ofNat 256 col.val, Fin.ofNat 256 row.val]) 894)) with
    | none =>
      rw [hmat] at hA
      cases hA
    | some mat =>
      rw [hmat] at hA
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hA
      exact ⟨mat, rfl, (Option.some.inj hA).symm⟩
  have hentry (i : Fin P.k) (j : Fin P.ℓ) :
      ∃ â, Standards.Fips204.RejNTTPoly (ρ ++ Standards.Fips204.IntegerToBytes j 1 ++ Standards.Fips204.IntegerToBytes i 1) = some â ∧
        ((mat.get (i.cast hf.hk)).get (j.cast hf.hℓ)).get = polyOfRef (Standards.Fips204.NTTinv â) := by
    have hrow := ofFnM_get hmat (i.cast hf.hk)
    have hcell := ofFnM_get hrow (j.cast hf.hℓ)
    obtain ⟨v, hv, hfrom⟩ := Option.map_eq_some_iff.mp hcell
    have harg : bytesOfRef ρ.toList ++ [Fin.ofNat 256 j.val, Fin.ofNat 256 i.val] =
        bytesOfRef (ρ ++ Standards.Fips204.IntegerToBytes j 1 ++ Standards.Fips204.IntegerToBytes i 1).toList := by
      apply bytesToRef_injective
      rw [bytesToRef_bytesOfRef, bytesToRef_append, bytesToRef_bytesOfRef]
      simp only [Vector.toList_append, List.append_assoc]
      apply congrArg (ρ.toList ++ ·)
      have hj1 : (Standards.Fips204.IntegerToBytes j.val 1).toList = [byteToRef (Fin.ofNat 256 j.val)] := by
        apply List.ext_getElem (by simp)
        intro t ht _
        have : t = 0 := by simp at ht; omega
        subst this; apply BitVec.eq_of_toNat_eq
        simp [Standards.Fips204.toNat_IntegerToBytes]
      have hi1 : (Standards.Fips204.IntegerToBytes i.val 1).toList = [byteToRef (Fin.ofNat 256 i.val)] := by
        apply List.ext_getElem (by simp)
        intro t ht _
        have : t = 0 := by simp at ht; omega
        subst this; apply BitVec.eq_of_toNat_eq
        simp [Standards.Fips204.toNat_IntegerToBytes]
      rw [hj1, hi1]; rfl
    simp only [Fin.val_cast] at hv
    rw [harg] at hv
    obtain ⟨â, hâ, rfl⟩ := rejNTTPoly_sound h_shake _ hv
    refine ⟨â, hâ, ?_⟩
    rw [← hfrom, nttInv_equiv]
  choose Âf hÂf hÂeq using hentry
  refine ⟨Vector.ofFn fun i => Vector.ofFn fun j => Âf i j, ?_, fun i j => ?_⟩
  · rw [Standards.Fips204.ExpandA_eq_some]
    intro i j; simpa using hÂf i j
  · have h := hÂeq (i.cast hf.hk.symm) (j.cast hf.hℓ.symm)
    have hci : (i.cast hf.hk.symm).cast hf.hk = i := Fin.ext rfl
    have hcj : (j.cast hf.hℓ.symm).cast hf.hℓ = j := Fin.ext rfl
    rw [hci, hcj] at h
    simpa [Fin.getElem_fin, Fin.cast] using h

/-- Algorithm 32 (`ExpandA`) soundness: every matrix returned by `H.expandA` is the inverse NTT
of the normative `Standards.Fips204.ExpandA` matrix. -/
theorem expandA_sound (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 32) {A : PublicMatrix s},
      H.expandA s (bytesOfRef ρ.toList) = some A →
      ∃ Â, Standards.Fips204.ExpandA ρ = some Â ∧
        ∀ (i : Fin s.params.k) (j : Fin s.params.ℓ),
          A i j = polyOfRef (Standards.Fips204.NTTinv ((Â[i.val]'(by cases s <;> exact i.isLt))[j.val]'(by cases s <;> exact j.isLt))) :=
  fun ρ _ hA => @expandA_sound_aux s (toParamSet s) H F rfl h_shake ρ _ hA

private theorem expandS_sound_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ' : Standards.Fips204.𝔹 64) {s₁ : Fin s.params.ℓ → Poly} {s₂ : Fin s.params.k → Poly}
    (hS : H.expandS s (bytesOfRef ρ'.toList) = some (s₁, s₂)) :
    let hf := paramFacts_of_eq hP
    ∃ sb₁ sb₂, Standards.Fips204.ExpandS ρ' = some (sb₁, sb₂) ∧
      (∀ i : Fin s.params.ℓ,
        s₁ i = polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.Bounded.val sb₁)[i.val]'(by have := hf.hℓ; omega)))) ∧
      (∀ i : Fin s.params.k,
        s₂ i = polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.Bounded.val sb₂)[i.val]'(by have := hf.hk; omega)))) := by
  have hf := paramFacts_of_eq hP
  rw [Xofs.expandS] at hS
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl, rfl⟩ := hS
  have hlookup {m : ℕ} {α : Type} {f : Fin m → Option α} {v : Fin m → α}
      (hv : Vector.get <$> Vector.ofFnM f = some v) (i : Fin m) : f i = some (v i) := by
    obtain ⟨arr, harr, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ofFnM_get harr i
  have hnonce (n : ℕ) :
      nonceInput (bytesOfRef ρ'.toList) n = bytesOfRef (ρ' ++ Standards.Fips204.IntegerToBytes n 2).toList := by
    apply bytesToRef_injective
    rw [bytesToRef_bytesOfRef, nonceInput, bytesToRef_append, bytesToRef_bytesOfRef,
      Vector.toList_append]
    apply congrArg (ρ'.toList ++ ·)
    apply List.ext_getElem (by simp)
    intro t ht _
    have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases ht2 with rfl | rfl <;>
      (apply BitVec.eq_of_toNat_eq; simp [bytesToRef, nonceSuffix, Standards.Fips204.toNat_IntegerToBytes])
  have hsec (n : ℕ) (p : Poly) (hp : H.secretPoly s (bytesOfRef ρ'.toList) n = some p) :
      ∃ b, Standards.Fips204.RejBoundedPoly (ρ' ++ Standards.Fips204.IntegerToBytes n 2) = some b ∧
        p = fun j => (b[j].val : ZMod 8380417) := by
    rw [Xofs.secretPoly, hnonce, rejBoundedPoly_equiv_bounded_aux s hP h_shake] at hp
    by_cases hlt : (Standards.Fips204.accepted (Standards.Fips204.RejBoundedPoly.candidates (ρ' ++ Standards.Fips204.IntegerToBytes n 2).toList) 481).length < 256
    · simp [hlt] at hp
    · simp only [hlt, ↓reduceIte] at hp
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨b, hb, rfl⟩
  have h1 (i : Fin P.ℓ) := hsec i.val (v₁ (i.cast hf.hℓ)) (by simpa using hlookup hv₁ (i.cast hf.hℓ))
  have h2 (i : Fin P.k) := hsec (P.ℓ + i.val) (v₂ (i.cast hf.hk)) (by simpa [hf.hℓ] using hlookup hv₂ (i.cast hf.hk))
  choose b₁ hb₁ heq₁ using h1
  choose b₂ hb₂ heq₂ using h2
  refine ⟨Vector.ofFn b₁, Vector.ofFn b₂, ?_, fun i => ?_, fun i => ?_⟩
  · rw [Standards.Fips204.ExpandS_eq_some]
    refine ⟨fun r => by simpa using hb₁ r, fun r => by simpa [Nat.add_comm] using hb₂ r⟩
  · funext j
    have h := congrFun (heq₁ (i.cast hf.hℓ.symm)) j
    have hc : (i.cast hf.hℓ.symm).cast hf.hℓ = i := Fin.ext rfl
    rw [hc] at h
    simpa [polyOfRef_cast, Standards.Fips204.Bounded.val, Fin.getElem_fin, Fin.cast] using h
  · funext j
    have h := congrFun (heq₂ (i.cast hf.hk.symm)) j
    have hc : (i.cast hf.hk.symm).cast hf.hk = i := Fin.ext rfl
    rw [hc] at h
    simpa [polyOfRef_cast, Standards.Fips204.Bounded.val, Fin.getElem_fin, Fin.cast] using h

/-- Algorithm 33 (`ExpandS`) soundness: every secret pair returned by `H.expandS` equals
`Standards.Fips204.ExpandS`. -/
theorem expandS_sound (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ' : Standards.Fips204.𝔹 64) {s₁ : Fin s.params.ℓ → Poly} {s₂ : Fin s.params.k → Poly},
      H.expandS s (bytesOfRef ρ'.toList) = some (s₁, s₂) →
      ∃ sb₁ sb₂, Standards.Fips204.ExpandS ρ' = some (sb₁, sb₂) ∧
        (∀ i : Fin s.params.ℓ,
          s₁ i = polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.Bounded.val sb₁)[i.val]'(by cases s <;> exact i.isLt)))) ∧
        (∀ i : Fin s.params.k,
          s₂ i = polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.Bounded.val sb₂)[i.val]'(by cases s <;> exact i.isLt)))) :=
  fun ρ' _ _ hS => @expandS_sound_aux s (toParamSet s) H F rfl h_shake ρ' _ _ hS

private theorem expandMask_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ : Standards.Fips204.𝔹 64) (μ : ℕ) (i : Fin s.params.ℓ) :
    ((H.expandMask s (bytesOfRef ρ.toList) μ).get i).get =
      polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.ExpandMask ρ μ)[i.val]'(by have := (paramFacts_of_eq hP).hℓ; omega))) := by
  have hf := paramFacts_of_eq hP
  have hnonce : nonceInput (bytesOfRef ρ.toList) (μ + i.val) =
      bytesOfRef (ρ ++ Standards.Fips204.IntegerToBytes (μ + i.val) 2).toList := by
    apply bytesToRef_injective
    rw [bytesToRef_bytesOfRef, nonceInput, bytesToRef_append, bytesToRef_bytesOfRef,
      Vector.toList_append]
    apply congrArg (ρ.toList ++ ·)
    apply List.ext_getElem (by simp)
    intro t ht _
    have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases ht2 with rfl | rfl <;>
      (apply BitVec.eq_of_toNat_eq; simp [bytesToRef, nonceSuffix, Standards.Fips204.toNat_IntegerToBytes])
  have hread : H.h256.readBytes (nonceInput (bytesOfRef ρ.toList) (μ + i.val)) (maskPolyBytes s) =
      bytesOfRef (Standards.Fips204.H (ρ ++ Standards.Fips204.IntegerToBytes (μ + i.val) 2).toList
        (32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)))).toList := by
    apply bytesToRef_injective
    rw [hnonce, ← hf.hmask_len, h_shake.readBytes_h256, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
  funext j
  simp only [Xofs.expandMask, expandMaskFrom, decodeMaskRow, Vector.get_ofFn, hread]
  have hcongr := unpackSigned_rows_congr (r₁ := 1) (r₂ := 1) rfl _ _ _ _ hf.hbitlen_γ₁_add.symm hf.hγ₁.symm
    (bytesOfRef (Standards.Fips204.H (ρ ++ Standards.Fips204.IntegerToBytes (μ + i.val) 2).toList
      (32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)))).toList) 0 j
  have hv := unpackSigned_eq_bitUnpack (P.γ₁ - 1) P.γ₁
    #v[(Standards.Fips204.H (ρ ++ Standards.Fips204.IntegerToBytes (μ + i.val) 2).toList
      (32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)))).cast (by rw [Standards.Fips204.bitlen_γ₁])] [] 0 j
  simp only [Vector.flatten_singleton, Vector.toList_cast, List.append_nil] at hv
  rw [hcongr]
  simpa only [Standards.Fips204.ExpandMask, polyOfRef_cast, Fin.getElem_fin, Vector.getElem_ofFn,
    Fin.cast_refl, id_eq, Fin.val_zero, Vector.getElem_singleton] using hv

/-- Algorithm 34 (`ExpandMask`): unconditional exact equivalence (no rejection loop). -/
theorem expandMask_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ρ : Standards.Fips204.𝔹 64) (μ : ℕ) (i : Fin s.params.ℓ),
      ((H.expandMask s (bytesOfRef ρ.toList) μ).get i).get =
        polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.ExpandMask ρ μ)[i.val]'(by cases s <;> exact i.isLt))) :=
  fun ρ μ i => @expandMask_equiv_aux s (toParamSet s) H F rfl h_shake ρ μ i

/-! ## Section 6: Top-Level Algorithms (Algorithms 1-3, 6-8) -/

private theorem keyGen_internal_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ξ : FixedBytes 32) {keys : KeyPair} (hg : H.keyGen s ξ = some keys) :
    ∃ pk sk, Standards.Fips204.ML_DSA.KeyGen_internal (fixedBytesToRef ξ) = some (pk, sk) ∧
      bytesToRef keys.publicKey = pk.toList ∧
      bytesToRef keys.secretKey = sk.toList := by
  have hf := paramFacts_of_eq hP
  simp only [Xofs.keyGen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.exists] at hg
  obtain ⟨A, hA, s₁, s₂, hS, rfl⟩ := hg
  let seedBytes : Standards.Bytes :=
    (fixedBytesToRef ξ).toList ++ (Standards.Fips204.IntegerToBytes P.k 1).toList ++
      (Standards.Fips204.IntegerToBytes P.ℓ 1).toList
  have hseed : keySeedInput s ξ = Standards.bitsOfBytesLsb seedBytes := by
    rw [keySeedInput, bytesToBitsLE_eq_bitsOfBytesLsb]
    apply congrArg Standards.bitsOfBytesLsb
    rw [bytesToRef_append]
    simp only [seedBytes, toList_fixedBytesToRef, List.append_assoc]
    apply congrArg (bytesToRef ξ.toList ++ ·)
    have hbyte1 (n : ℕ) : (Standards.Fips204.IntegerToBytes n 1).toList = [byteToRef (Fin.ofNat 256 n)] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; apply BitVec.eq_of_toNat_eq
      simp [Standards.Fips204.toNat_IntegerToBytes]
    rw [hbyte1, hbyte1, hf.hk, hf.hℓ]; rfl
  let expRef := Standards.Fips204.H seedBytes 128
  have hexp : H.expandKeySeed s ξ = bytesOfRef expRef.toList := by
    apply bytesToRef_injective
    rw [Xofs.expandKeySeed, h_shake.h256, hseed, bytesToRef_bytesOfRef]; rfl
  let p1 := Standards.Fips204.split 32 96 expRef
  let p2 := Standards.Fips204.split 64 32 p1.2
  have hcat : expRef.toList = p1.1.toList ++ p2.1.toList ++ p2.2.toList := by
    have e1 := congrArg Vector.toList (Standards.Fips204.append_split 32 96 expRef rfl)
    have e2 := congrArg Vector.toList (Standards.Fips204.append_split 64 32 p1.2 rfl)
    simp only [Vector.toList_append, Vector.toList_cast] at e1 e2
    rw [← e1, ← e2, List.append_assoc]
  have hρ : (H.expandKeySeed s ξ).take 32 = bytesOfRef p1.1.toList := by
    rw [hexp, hcat, bytesOfRef_append, bytesOfRef_append, List.append_assoc,
      List.take_left' (by simp)]
  have hρ' : ((H.expandKeySeed s ξ).drop 32).take 64 = bytesOfRef p2.1.toList := by
    rw [hexp, hcat, bytesOfRef_append, bytesOfRef_append, List.append_assoc,
      List.drop_left' (by simp), List.take_left' (by simp)]
  have hK : (H.expandKeySeed s ξ).drop 96 = bytesOfRef p2.2.toList := by
    rw [hexp, hcat, bytesOfRef_append, bytesOfRef_append,
      List.drop_left' (by simp)]
  rw [hρ] at hA
  rw [hρ'] at hS
  obtain ⟨Â, hÂ, hAeq⟩ := expandA_sound_aux s hP h_shake p1.1 hA
  obtain ⟨sb₁, sb₂, hSb, hs₁eq, hs₂eq⟩ := expandS_sound_aux s hP h_shake p2.1 hS
  let tRef := (Standards.Fips204.MatrixVectorNTT Â ((Standards.Fips204.cast (Standards.Fips204.Bounded.val sb₁)).map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv +
    Standards.Fips204.cast (Standards.Fips204.Bounded.val sb₂)
  have ht_eq (i : Fin s.params.k) :
      (fun j => ((Vector.ofFn fun a => Vector.ofFn ((moduleSISMap A s₁ + s₂) a)).get i).get j) =
        polyOfRef (tRef[i.val]'(by have := hf.hk; omega)) := by
    funext j
    simp only [Vector.get_ofFn, Pi.add_apply]
    let i' : Fin P.k := i.cast hf.hk.symm
    have hvec_add : tRef[i'] =
        Standards.Fips204.NTTinv (Standards.Fips204.MatrixVectorNTT Â ((Standards.Fips204.cast (Standards.Fips204.Bounded.val sb₁)).map Standards.Fips204.NTT))[i'] +
        (Standards.Fips204.cast (Standards.Fips204.Bounded.val sb₂))[i'] := by
      change (Vector.zipWith (· + ·) _ _)[i'] = _; simp
    change (moduleSISMap A s₁ i + s₂ i) j = polyOfRef tRef[i'] j
    rw [hvec_add, polyOfRef_add, Pi.add_apply, Pi.add_apply, matrixVectorNTT_equiv]
    apply congrArg₂ (· + ·)
    · simp only [moduleSISMap, Matrix.of_apply, vecPolyOfRef]
      have hsum : (∑ c : Fin s.params.ℓ, negacyclicMul (A i c) (s₁ c)) =
          ∑ c : Fin P.ℓ, negacyclicMul (polyOfRef (Standards.Fips204.NTTinv Â[i'][c]))
            (polyOfRef (Standards.Fips204.cast (Standards.Fips204.Bounded.val sb₁))[c]) := by
        refine Fintype.sum_equiv (finCongr hf.hℓ.symm) _ _ fun c => ?_
        rw [hAeq i c, hs₁eq c]
        simp only [Standards.Fips204.cast, Vector.getElem_map, Fin.getElem_fin,
          finCongr_apply, Fin.val_cast, i']
      exact congrFun hsum j
    · simpa [Standards.Fips204.cast, i'] using congrFun (hs₂eq i) j
  have hpk := pkEncode_equiv_aux s hP p1.1 tRef
  have hpk_eq : bytesToRef (encodePublic s ((H.expandKeySeed s ξ).take 32)
      (fun i => ((Vector.ofFn fun a => Vector.ofFn ((moduleSISMap A s₁ + s₂) a)).get i).get)) =
      (Standards.Fips204.pkEncode p1.1 (Standards.Fips204.Power2Round.vec tRef).1 (fun i j => by
        simp only [Standards.Fips204.Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Standards.Fips204.Power2Round_range _).1)).toList := by
    rw [hρ, ← hpk]
    apply congrArg bytesToRef
    apply congrArg (encodePublic s (bytesOfRef p1.1.toList))
    funext i; exact ht_eq i
  let pkRef := Standards.Fips204.pkEncode p1.1 (Standards.Fips204.Power2Round.vec tRef).1 (fun i j => by
    simp only [Standards.Fips204.Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]
    exact (Standards.Fips204.Power2Round_range _).1)
  have htr : H.h256.readBytes (encodePublic s ((H.expandKeySeed s ξ).take 32)
      (fun i => ((Vector.ofFn fun a => Vector.ofFn ((moduleSISMap A s₁ + s₂) a)).get i).get)) 64 =
      bytesOfRef (Standards.Fips204.H pkRef.toList 64).toList := by
    apply bytesToRef_injective
    rw [h_shake.readBytes_h256, hpk_eq, bytesToRef_bytesOfRef]
  have hsk := skEncode_equiv_aux s hP p1.1 p2.2 (Standards.Fips204.H pkRef.toList 64)
    (Standards.Fips204.Bounded.val sb₁) (Standards.Fips204.Bounded.val sb₂) (Standards.Fips204.Power2Round.vec tRef).2
    ⟨fun i j => by simpa [Standards.Fips204.Bounded.val] using sb₁[i][j].2,
     fun i j => by simpa [Standards.Fips204.Bounded.val] using sb₂[i][j].2,
     fun i j => by simpa [Standards.Fips204.Power2Round.vec] using (Standards.Fips204.Power2Round_range _).2⟩
  have hsk_eq : bytesToRef (PrivateKey.encode
      ⟨(H.expandKeySeed s ξ).take 32, (H.expandKeySeed s ξ).drop 96,
       H.h256.readBytes (encodePublic s ((H.expandKeySeed s ξ).take 32)
         (fun i => ((Vector.ofFn fun a => Vector.ofFn ((moduleSISMap A s₁ + s₂) a)).get i).get)) 64,
       s₁, s₂, fun i j => ((power2Round 8380417 13
         (((Vector.ofFn fun a => Vector.ofFn ((moduleSISMap A s₁ + s₂) a)).get i).get j)).2 : ZMod 8380417)⟩) =
      (Standards.Fips204.skEncode p1.1 p2.2 (Standards.Fips204.H pkRef.toList 64)
        (Standards.Fips204.Bounded.val sb₁) (Standards.Fips204.Bounded.val sb₂) (Standards.Fips204.Power2Round.vec tRef).2
        ⟨fun i j => by simpa [Standards.Fips204.Bounded.val] using sb₁[i][j].2,
         fun i j => by simpa [Standards.Fips204.Bounded.val] using sb₂[i][j].2,
         fun i j => by simpa [Standards.Fips204.Power2Round.vec] using (Standards.Fips204.Power2Round_range _).2⟩).toList := by
    rw [htr, hρ, hK, ← hsk]
    apply congrArg bytesToRef
    apply congrArg PrivateKey.encode
    simp only [Cslib.Crypto.MLDSA.FIPS204.PrivateKey.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · funext i; exact hs₁eq i
    · funext i; exact hs₂eq i
    · funext i j
      have hti := congrFun (ht_eq i) j
      rw [hti, polyOfRef_cast]
      simp only [polyOfRef, power2Round_equiv, Standards.Fips204.Power2Round.vec,
        Vector.getElem_ofFn, Fin.getElem_fin]
  refine ⟨pkRef, _, ?_, hpk_eq, hsk_eq⟩
  simp only [Standards.Fips204.ML_DSA.KeyGen_internal, Option.bind_eq_bind, Option.pure_def]
  change (Standards.Fips204.ExpandA p1.1).bind (fun Â' =>
    (Standards.Fips204.ExpandS p2.1).bind fun s' => some _) = some _
  rw [hÂ, Option.bind_some, hSb, Option.bind_some]

/-- Algorithm 6 (`ML-DSA.KeyGen_internal`): soundness against normative `Standards.Fips204.ML_DSA.KeyGen_internal`.
Whenever `Cslib`'s Appendix-C-bounded `Xofs.keyGen` succeeds on seed `ξ`, `Standards.Fips204.ML_DSA.KeyGen_internal`
produces the byte-for-byte identical public and private keys. -/
theorem keyGen_internal_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (ξ : FixedBytes 32) {keys : KeyPair},
      H.keyGen s ξ = some keys →
      ∃ pk sk, Standards.Fips204.ML_DSA.KeyGen_internal (fixedBytesToRef ξ) = some (pk, sk) ∧
        bytesToRef keys.publicKey = pk.toList ∧
        bytesToRef keys.secretKey = sk.toList :=
  fun ξ _ hg => @keyGen_internal_equiv_aux s (toParamSet s) H F rfl h_shake ξ _ hg

/-- Norm check bridge for `ResponseShort`: `‖z‖∞ < γ₁ - β` matches `ResponseShort`. -/
private theorem responseShort_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (z : Vector Standards.Fips204.Rq P.ℓ) :
    ResponseShort s.params (fun i => polyOfRef (z[i.val]'(by have := (paramFacts_of_eq hP).hℓ; omega))) ↔
      Standards.Fips204.InfinityNorm.norm z < P.γ₁ - Standards.Fips204.β := by
  have hf := paramFacts_of_eq hP
  rw [Standards.Fips204.norm_lt_iff z hf.hγ₁_sub_β_pos]
  simp only [ResponseShort, polyOfRef, valMinAbs_zOfRef]
  constructor
  · intro hz i
    rw [Standards.Fips204.norm_lt_iff z[i] hf.hγ₁_sub_β_pos]
    intro j
    have h := hz (i.cast hf.hℓ) j
    rw [Int.abs_eq_natAbs, ← hf.hγ₁, ← hf.hβ] at h
    simp only [Fin.val_cast, Fin.getElem_fin] at h
    show (Standards.Fips204.modPM z[i][j].val Standards.Fips204.q).natAbs < P.γ₁ - Standards.Fips204.β
    simp only [Fin.getElem_fin]
    omega
  · intro hz i j
    have h : (Standards.Fips204.modPM z[i.cast hf.hℓ.symm][j].val Standards.Fips204.q).natAbs <
        P.γ₁ - Standards.Fips204.β :=
      (Standards.Fips204.norm_lt_iff z[i.cast hf.hℓ.symm] hf.hγ₁_sub_β_pos).1 (hz (i.cast hf.hℓ.symm)) j
    simp only [Fin.getElem_fin, Fin.val_cast] at h
    rw [Int.abs_eq_natAbs, ← hf.hγ₁, ← hf.hβ]
    simp only [Fin.getElem_fin]
    omega

/-- Norm check bridge for `ResponseShort` on decoded integer vectors `z : Vector R ℓ`
with coefficients in `[1 - γ₁, γ₁]`. -/
private theorem responseShort_int_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (z : Vector Standards.Fips204.R P.ℓ)
    (hz : ∀ i : Fin P.ℓ, Standards.Fips204.Within (-(P.γ₁ - 1 : ℕ)) P.γ₁ z[i]) :
    ResponseShort s.params (fun i => polyOfRef (Standards.Fips204.R.cast (z[i.val]'(by have := (paramFacts_of_eq hP).hℓ; omega)))) ↔
      Standards.Fips204.InfinityNorm.norm z < P.γ₁ - Standards.Fips204.β := by
  have hf := paramFacts_of_eq hP
  rw [Standards.Fips204.norm_lt_iff z hf.hγ₁_sub_β_pos]
  simp only [ResponseShort, polyOfRef_cast]
  constructor
  · intro hr i
    rw [Standards.Fips204.norm_lt_iff z[i] hf.hγ₁_sub_β_pos]
    intro j
    have hb := hz i j
    have h := hr (i.cast hf.hℓ) j
    simp only [Fin.val_cast, Fin.getElem_fin] at hb h
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      have : |z[i.val][j.val]| ≤ (P.γ₁ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have := hf.hγ₁_le; omega), Int.abs_eq_natAbs, ← hf.hγ₁, ← hf.hβ] at h
    show z[i][j].natAbs < P.γ₁ - Standards.Fips204.β
    simp only [Fin.getElem_fin]
    omega
  · intro hr i j
    have hb := hz (i.cast hf.hℓ.symm) j
    have h : z[i.cast hf.hℓ.symm][j].natAbs < P.γ₁ - Standards.Fips204.β :=
      (Standards.Fips204.norm_lt_iff z[i.cast hf.hℓ.symm] hf.hγ₁_sub_β_pos).1 (hr (i.cast hf.hℓ.symm)) j
    simp only [Fin.getElem_fin, Fin.val_cast] at hb h
    simp only [Fin.getElem_fin]
    have hi : i.val < P.ℓ := (i.cast hf.hℓ.symm).isLt
    rw [Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      have : |z[i.val][j.val]| ≤ (P.γ₁ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have := hf.hγ₁_le; omega), Int.abs_eq_natAbs, ← hf.hγ₁, ← hf.hβ]
    omega

private theorem useHint_equiv_param {s : Level} {P : Standards.Fips204.ParameterSet} (hP : P = toParamSet s)
    (h : Bool) (r : Standards.Fips204.Z Standards.Fips204.q) :
    useHint s.params.q s.params.γ₂ h (zOfRef r) = Standards.Fips204.UseHint h r := by
  subst hP; cases s <;> exact useHint_equiv _ h r

private theorem highBits_equiv_param {s : Level} {P : Standards.Fips204.ParameterSet} (hP : P = toParamSet s)
    (r : Standards.Fips204.Z Standards.Fips204.q) :
    highBits s.params.q s.params.γ₂ (zOfRef r) = Standards.Fips204.HighBits r := by
  subst hP; cases s <;> exact highBits_equiv _ r

private theorem lowBits_equiv_param {s : Level} {P : Standards.Fips204.ParameterSet} (hP : P = toParamSet s)
    (r : Standards.Fips204.Z Standards.Fips204.q) :
    lowBits s.params.q s.params.γ₂ (zOfRef r) = Standards.Fips204.LowBits r := by
  subst hP; cases s <;> exact lowBits_equiv _ r

private theorem makeHint_equiv_param {s : Level} {P : Standards.Fips204.ParameterSet} (hP : P = toParamSet s)
    (z r : Standards.Fips204.Z Standards.Fips204.q) :
    makeHint s.params.q s.params.γ₂ (zOfRef z) (zOfRef r) = Standards.Fips204.MakeHint z r := by
  subst hP; cases s <;> exact makeHint_equiv _ z r

private theorem lowBitsShort_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (v : Vector Standards.Fips204.Rq P.k) :
    LowBitsShort s.params (fun i => polyOfRef (v[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))) ↔
      Standards.Fips204.InfinityNorm.norm (Standards.Fips204.LowBits.vec v) < P.γ₂ - Standards.Fips204.β := by
  have hf := paramFacts_of_eq hP
  rw [Standards.Fips204.norm_lt_iff _ hf.hγ₂_sub_β_pos]
  simp only [LowBitsShort, polyOfRef]
  have hvec (i : Fin P.k) (j : Fin 256) :
      (Standards.Fips204.LowBits.vec v)[i][j] = Standards.Fips204.LowBits v[i][j] := by
    simp only [Standards.Fips204.LowBits.vec, Vector.getElem_ofFn, Fin.getElem_fin]
  have hβle : Standards.Fips204.β ≤ P.γ₂ := by have := hf.hγ₂_sub_β_pos; omega
  constructor
  · intro hl i
    rw [Standards.Fips204.norm_lt_iff _ hf.hγ₂_sub_β_pos]
    intro j
    have h := hl (i.cast hf.hk) j
    simp only [Fin.val_cast] at h
    rw [lowBits_equiv_param hP, Int.abs_eq_natAbs, ← hf.hγ₂, ← hf.hβ] at h
    rw [hvec i j]
    show (Standards.Fips204.LowBits v[i][j]).natAbs < P.γ₂ - Standards.Fips204.β
    simp only [Fin.getElem_fin] at h ⊢
    omega
  · intro hl i j
    have h : (Standards.Fips204.LowBits v[i.cast hf.hk.symm][j]).natAbs <
        P.γ₂ - Standards.Fips204.β := by
      have h' := (Standards.Fips204.norm_lt_iff _ hf.hγ₂_sub_β_pos).1 (hl (i.cast hf.hk.symm)) j
      rw [hvec (i.cast hf.hk.symm) j] at h'
      exact h'
    rw [lowBits_equiv_param hP, Int.abs_eq_natAbs, ← hf.hγ₂, ← hf.hβ]
    simp only [Fin.getElem_fin, Fin.val_cast] at h ⊢
    omega

private theorem lowProductShort_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (v : Vector Standards.Fips204.Rq P.k) :
    LowProductShort s.params (fun i => polyOfRef (v[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))) ↔
      Standards.Fips204.InfinityNorm.norm v < P.γ₂ := by
  have hf := paramFacts_of_eq hP
  rw [Standards.Fips204.norm_lt_iff _ hf.hγ₂_pos]
  simp only [LowProductShort, polyOfRef, valMinAbs_zOfRef]
  constructor
  · intro hl i
    rw [Standards.Fips204.norm_lt_iff _ hf.hγ₂_pos]
    intro j
    have h := hl (i.cast hf.hk) j
    simp only [Fin.val_cast, Fin.getElem_fin] at h
    rw [Int.abs_eq_natAbs, ← hf.hγ₂] at h
    show (Standards.Fips204.modPM v[i][j].val Standards.Fips204.q).natAbs < P.γ₂
    simp only [Fin.getElem_fin]
    omega
  · intro hl i j
    have h : (Standards.Fips204.modPM v[i.cast hf.hk.symm][j].val Standards.Fips204.q).natAbs < P.γ₂ :=
      (Standards.Fips204.norm_lt_iff _ hf.hγ₂_pos).1 (hl (i.cast hf.hk.symm)) j
    simp only [Fin.getElem_fin, Fin.val_cast] at h
    rw [Int.abs_eq_natAbs, ← hf.hγ₂]
    simp only [Fin.getElem_fin]
    omega

private theorem verify_internal_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (pk : Standards.Fips204.PublicKey) (M' : List Bool) (σ : Standards.Fips204.Signature) {b : Bool}
    (hv : H.verifyInternalWith s (H.expandA s) (bytesOfRef pk.toList) M' (bytesOfRef σ.toList) = some b) :
    Standards.Fips204.ML_DSA.Verify_internal pk M' σ = some b := by
  have hf := paramFacts_of_eq hP
  have hpk_len : (bytesOfRef pk.toList).length = 32 + 320 * s.params.k := by
    simp only [length_bytesOfRef, Vector.length_toList, hf.hpk_len]
  simp only [Xofs.verifyInternalWith, hpk_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Standards.Fips204.ML_DSA.Verify_internal, Standards.Fips204.ML_DSA.Verify_μ] at hv ⊢
  have hsd : sigDecode s (bytesOfRef σ.toList) =
      (Standards.Fips204.sigDecode σ).2.2.map fun h' =>
        ⟨bytesOfRef (Standards.Fips204.sigDecode σ).1.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.sigDecode σ).2.1[i.val]'(by have := hf.hℓ; omega))),
         fun i j => (h'[i.val]'(by have := hf.hk; omega))[j]⟩ :=
    sigDecode_equiv_aux s hP σ
  rw [hsd] at hv
  cases h_sig : (Standards.Fips204.sigDecode σ).2.2 with
  | none =>
    simp only [h_sig, Option.map_none, Option.pure_def, Option.some.injEq] at hv
    subst hv
    simp
  | some h_ref =>
    simp only [h_sig, Option.map_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hv
    obtain ⟨A, hA, c, hc, rfl⟩ := hv
    have hρ : (bytesOfRef pk.toList).take 32 = bytesOfRef (Standards.Fips204.pkDecode pk).1.toList := by
      obtain ⟨ρ, z, rfl⟩ := pk_parts_local pk
      rw [pkDecode_append_local]
      simp only [Vector.toList_cast, Vector.toList_append, bytesOfRef_append,
        List.take_left' (by simp : (bytesOfRef ρ.toList).length = 32)]
    rw [hρ] at hA
    obtain ⟨Â, hÂ, hAeq⟩ := expandA_sound_aux s hP h_shake (Standards.Fips204.pkDecode pk).1 hA
    obtain ⟨c_ref, hc_ref, hc_eq⟩ := sampleInBall_sound_aux s hP h_shake (Standards.Fips204.sigDecode σ).1 hc
    simp only [hÂ, hc_ref, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq]
    have htr : H.h256.readBytes (bytesOfRef pk.toList) 64 =
        bytesOfRef (Standards.Fips204.H pk.toList 64).toList := by
      apply bytesToRef_injective
      rw [h_shake.readBytes_h256, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
    have hμ : H.messageRepresentative (bytesOfRef pk.toList) M' =
        Cslib.Crypto.Keccak.bytesToBitsLE
          (bytesOfRef (Standards.Fips204.H.bits ((Standards.Fips204.BytesToBits (Standards.Fips204.H pk.toList 64).toList).toList ++ M') 64).toList) := by
      simp only [Xofs.messageRepresentative, Xofs.representativeFromTr, htr, representativeInput]
      apply congrArg Cslib.Crypto.Keccak.bytesToBitsLE
      apply bytesToRef_injective
      rw [h_shake.h256, bytesToBitsLE_eq_BytesToBits, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
      rfl
    let wApproxRef := (Standards.Fips204.MatrixVectorNTT Â ((Standards.Fips204.cast (Standards.Fips204.sigDecode σ).2.1).map Standards.Fips204.NTT) -
      Standards.Fips204.ScalarVectorNTT (Standards.Fips204.NTT (Standards.Fips204.R.cast c_ref))
        ((Standards.Fips204.cast ((Standards.Fips204.pkDecode pk).2.map (·.map (· * 2 ^ Standards.Fips204.d)))).map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv
    have hwApprox (i : Fin s.params.k) :
        moduleSISMap A (fun r => polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.sigDecode σ).2.1[r.val]'(by have := hf.hℓ; omega)))) i -
          negacyclicMul c ((publicKey s (bytesOfRef pk.toList) A).t i) =
          polyOfRef (wApproxRef[i.val]'(by have := hf.hk; omega)) := by
      let i' : Fin P.k := i.cast hf.hk.symm
      have hsub : wApproxRef[i'] =
          Standards.Fips204.NTTinv (Standards.Fips204.MatrixVectorNTT Â ((Standards.Fips204.cast (Standards.Fips204.sigDecode σ).2.1).map Standards.Fips204.NTT))[i'] -
          Standards.Fips204.NTTinv (Standards.Fips204.ScalarVectorNTT (Standards.Fips204.NTT (Standards.Fips204.R.cast c_ref))
            ((Standards.Fips204.cast ((Standards.Fips204.pkDecode pk).2.map (·.map (· * 2 ^ Standards.Fips204.d)))).map Standards.Fips204.NTT))[i'] := by
        have hlin_sub (x y : Standards.Fips204.Tq) : Standards.Fips204.NTTinv (x - y) = Standards.Fips204.NTTinv x - Standards.Fips204.NTTinv y := by
          have hx : toNTT (polyOfRef (Standards.Fips204.NTTinv x) - polyOfRef (Standards.Fips204.NTTinv y)) = polyOfRef (x - y) := by
            funext j
            simp only [toNTT, dft, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            have h1 : toNTT (polyOfRef (Standards.Fips204.NTTinv x)) j = polyOfRef x j := by
              rw [← nttInv_equiv, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT]
            have h2 : toNTT (polyOfRef (Standards.Fips204.NTTinv y)) j = polyOfRef y j := by
              rw [← nttInv_equiv, Cslib.Crypto.MLDSA.FIPS204.toNTT_fromNTT]
            simpa only [toNTT, dft, polyOfRef_sub, Pi.sub_apply] using congrArg₂ (· - ·) h1 h2
          have heq : polyOfRef (Standards.Fips204.NTTinv (x - y)) = polyOfRef (Standards.Fips204.NTTinv x - Standards.Fips204.NTTinv y) := by
            rw [polyOfRef_sub, ← nttInv_equiv, ← hx]
            exact Cslib.Crypto.MLDSA.FIPS204.fromNTT_toNTT _
          have heq' := congrArg polyToRef heq
          rw [polyToRef_polyOfRef, polyToRef_polyOfRef] at heq'
          exact heq'
        dsimp only [wApproxRef]
        simp only [Fin.getElem_fin, Vector.getElem_map]
        change Standards.Fips204.NTTinv (Vector.zipWith (· - ·) _ _)[i'.val] = _
        simp only [Vector.getElem_zipWith, hlin_sub]
      change _ = polyOfRef wApproxRef[i']
      rw [hsub, polyOfRef_sub, matrixVectorNTT_equiv, scalarVectorNTT_equiv, ← hc_eq]
      apply congrArg₂ (· - ·)
      · simp only [moduleSISMap, Matrix.of_apply, vecPolyOfRef]
        refine Fintype.sum_equiv (finCongr hf.hℓ.symm) _ _ fun r => ?_
        rw [hAeq i r]
        simp only [Standards.Fips204.cast, Vector.getElem_map, Fin.getElem_fin, finCongr_apply,
          Fin.val_cast, i']
      · have harg : (publicKey s (bytesOfRef pk.toList) A).t i =
            polyOfRef (Standards.Fips204.cast ((Standards.Fips204.pkDecode pk).2.map (·.map (· * 2 ^ Standards.Fips204.d))))[i'] := by
          funext j
          simp only [publicKey, Vector.getElem_ofFn, polyOfRef_cast, Standards.Fips204.cast, Vector.getElem_map,
            Fin.getElem_fin, Fin.val_cast, Fin.eta, i']
          have hdec := pkDecode_equiv_aux s hP pk i j
          simp only [Fin.getElem_fin] at hdec
          rw [← hdec, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
          norm_num [Standards.Fips204.d]
        rw [harg]
    have hw1 : hintedCommitment s (publicKey s (bytesOfRef pk.toList) A)
        ⟨bytesOfRef (Standards.Fips204.sigDecode σ).1.toList,
         fun r => polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.sigDecode σ).2.1[r.val]'(by have := hf.hℓ; omega))),
         fun r j => (h_ref[r.val]'(by have := hf.hk; omega))[j]⟩ c =
        fun i j => ((Standards.Fips204.UseHint.vec h_ref wApproxRef)[i.val]'(by have := hf.hk; omega))[j] := by
      funext i j
      simp only [hintedCommitment, useHintVec, Cslib.Crypto.MLDSA.FIPS204.publicKey_matrix, hwApprox,
        polyOfRef, Standards.Fips204.UseHint.vec, Vector.getElem_ofFn, Fin.getElem_fin]
      exact useHint_equiv_param (hP := hP) _ _
    let μRef := Standards.Fips204.H.bits ((Standards.Fips204.BytesToBits (Standards.Fips204.H pk.toList 64).toList).toList ++ M') 64
    have hdig : bytesToRef (H.commitmentDigest s
        (hintedCommitment s (publicKey s (bytesOfRef pk.toList) A)
          ⟨bytesOfRef (Standards.Fips204.sigDecode σ).1.toList,
           fun r => polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.sigDecode σ).2.1[r.val]'(by have := hf.hℓ; omega))),
           fun r j => (h_ref[r.val]'(by have := hf.hk; omega))[j]⟩ c)
        (H.messageRepresentative (bytesOfRef pk.toList) M')) =
        (Standards.Fips204.H (μRef.toList ++ (Standards.Fips204.w1Encode (Standards.Fips204.UseHint.vec h_ref wApproxRef) (fun i j => by
          simpa [Standards.Fips204.UseHint.vec] using Standards.Fips204.UseHint_range ..)).toList) (P.lam / 4)).toList := by
      rw [Xofs.commitmentDigest, ← hf.hlam, h_shake.h256, hw1, hμ, w1Encode_equiv_aux s hP]; rfl
    have hdig_iff :
        (H.commitmentDigest s
          (hintedCommitment s (publicKey s (bytesOfRef pk.toList) A)
            ⟨bytesOfRef (Standards.Fips204.sigDecode σ).1.toList,
             fun r => polyOfRef (Standards.Fips204.R.cast ((Standards.Fips204.sigDecode σ).2.1[r.val]'(by have := hf.hℓ; omega))),
             fun r j => (h_ref[r.val]'(by have := hf.hk; omega))[j]⟩ c)
          (H.messageRepresentative (bytesOfRef pk.toList) M') =
          bytesOfRef (Standards.Fips204.sigDecode σ).1.toList) ↔
        (Standards.Fips204.sigDecode σ).1 =
          Standards.Fips204.H (μRef.toList ++ (Standards.Fips204.w1Encode (Standards.Fips204.UseHint.vec h_ref wApproxRef) (fun i j => by
            simpa [Standards.Fips204.UseHint.vec] using Standards.Fips204.UseHint_range ..)).toList) (P.lam / 4) := by
      rw [← bytesToRef_injective.eq_iff, hdig, bytesToRef_bytesOfRef, eq_comm]
      exact Vector.toList_inj
    have hz_iff := responseShort_int_equiv_aux s hP (Standards.Fips204.sigDecode σ).2.1
      (sigDecode_range_local hf.hγ₁_pow σ)
    have hda (p q : Prop) [Decidable p] [Decidable q] : decide (p ∧ q) = (decide p && decide q) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    simp only [Xofs.check, decide_eq_decide.mpr hz_iff, decide_eq_decide.mpr hdig_iff]
    exact hda _ _

/-- Algorithm 8 (`ML-DSA.Verify_internal`): exact equivalence whenever `Cslib`'s verifier
returns a Boolean (i.e. whenever `ExpandA` and `SampleInBall` stay within Appendix C bounds,
or the signature fails `sigDecode`). -/
theorem verify_internal_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (pk : Standards.Fips204.PublicKey) (M' : List Bool) (σ : Standards.Fips204.Signature) {b : Bool},
      H.verifyInternalWith s (H.expandA s) (bytesOfRef pk.toList) M' (bytesOfRef σ.toList) = some b →
      Standards.Fips204.ML_DSA.Verify_internal pk M' σ = some b :=
  fun pk M' σ _ hv => @verify_internal_equiv_aux s (toParamSet s) H F rfl h_shake pk M' σ _ hv

private theorem verify_external_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (pk : Standards.Fips204.PublicKey) (M : List Bool) (ctx : List Byte) (σ : Standards.Fips204.Signature) {b : Bool}
    (hctx : ctx.length ≤ 255)
    (hv : H.verify s (bytesOfRef pk.toList) M ctx (bytesOfRef σ.toList) = some b) :
    Standards.Fips204.ML_DSA.Verify pk M σ (bytesToRef ctx) = some b := by
  simp only [Xofs.verify, Xofs.verifyWithExpansion, guard, hctx, ↓reduceIte,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hv
  rw [Standards.Fips204.Verify_eq]
  simp only [show ¬ (bytesToRef ctx).length > 255 by simp; omega, ↓reduceIte,
    ← formatMessage_equiv M ctx hctx]
  exact verify_internal_equiv_aux s hP h_shake pk _ σ hv

/-- Algorithm 3 (`ML-DSA.Verify`): exact equivalence for all valid contexts `ctx.length ≤ 255`. -/
theorem verify_external_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (pk : Standards.Fips204.PublicKey) (M : List Bool) (ctx : List Byte) (σ : Standards.Fips204.Signature) {b : Bool},
      ctx.length ≤ 255 →
      H.verify s (bytesOfRef pk.toList) M ctx (bytesOfRef σ.toList) = some b →
      Standards.Fips204.ML_DSA.Verify pk M σ (bytesToRef ctx) = some b :=
  fun pk M ctx σ _ hctx hv => @verify_external_equiv_aux s (toParamSet s) H F rfl h_shake pk M ctx σ _ hctx hv

private theorem verify_ctx_gt_255_diverge_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (_hP : P = toParamSet s) (H : Xofs) [F : Standards.Fips202.Functions]
    (pk : Standards.Fips204.PublicKey) (M : List Bool) (σ : Standards.Fips204.Signature) :
    let ctx : List Byte := List.replicate 256 0
    H.verify s (bytesOfRef pk.toList) M ctx (bytesOfRef σ.toList) = none ∧
    Standards.Fips204.ML_DSA.Verify pk M σ (bytesToRef ctx) = some false := by
  dsimp only
  constructor
  · simp only [Xofs.verify, Xofs.verifyWithExpansion, guard, List.length_replicate,
      show ¬ (256 ≤ 255) by decide, ↓reduceIte, show (failure : Option Unit) = none from rfl,
      Option.bind_eq_bind, Option.bind_none]
  · rw [Standards.Fips204.Verify_eq]
    simp only [length_bytesToRef, List.length_replicate, show 256 > 255 by decide, ↓reduceIte]

/-- Concrete divergence witness on `ML-DSA.Verify` when `ctx.length > 255`:
`Cslib`'s `Xofs.verify` follows published FIPS 204 Algorithm 3 line 2 (`return ⊥` -> `none`),
while `Standards.Fips204.ML_DSA.Verify` follows NIST's potential update (`return false` -> `some false`). -/
theorem verify_ctx_gt_255_diverge (s : Level) (H : Xofs) [F : Standards.Fips202.Functions] :
    letI := toParamSet s
    let ctx : List Byte := List.replicate 256 0
    ∀ (pk : Standards.Fips204.PublicKey) (M : List Bool) (σ : Standards.Fips204.Signature),
      H.verify s (bytesOfRef pk.toList) M ctx (bytesOfRef σ.toList) = none ∧
      Standards.Fips204.ML_DSA.Verify pk M σ (bytesToRef ctx) = some false :=
  fun pk M σ => @verify_ctx_gt_255_diverge_aux s (toParamSet s) rfl H F pk M σ

private theorem verify_length_checked_invalid_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    (hP : P = toParamSet s) (H : Xofs) [F : Standards.Fips202.Functions]
    (pk σ ctx : List Byte) (M : List Bool) (hctx : ctx.length ≤ 255)
    (hbad : pk.length ≠ 32 + 320 * s.params.k ∨ σ.length ≠ signatureBytes s) :
    H.verify s pk M ctx σ = some false ∧
    Standards.Fips204.LengthChecked (fun pk' σ' => Standards.Fips204.ML_DSA.Verify pk' M σ' (bytesToRef ctx))
      (bytesToRef pk) (bytesToRef σ) = some false := by
  have hf := paramFacts_of_eq hP
  constructor
  · simp only [Xofs.verify, Xofs.verifyWithExpansion, guard, hctx, ↓reduceIte,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Xofs.verifyInternalWith]
    rcases hbad with hpk | hsig
    · simp [hpk]
    · by_cases hpk : pk.length = 32 + 320 * s.params.k
      · simp only [hpk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hnone : sigDecode s σ = none := by
          simp only [sigDecode]
          have hne : (σ.length == digestBytes s + 32 * (s.params.γ₁.log2 + 1) *
              s.params.ℓ + hintLimit s + s.params.k) = false := by
            rw [beq_eq_false_iff_ne]; exact hsig
          simp [hne, guard]
        simp [hnone]
      · simp [hpk]
  · rw [Standards.Fips204.LengthChecked]
    split_ifs with h
    · exfalso
      simp only [length_bytesToRef] at h
      rcases hbad with hpk | hsig
      · exact hpk (h.1.trans hf.hpk_len)
      · exact hsig (h.2.trans hf.hsig_len)
    · rfl

/-- Section 3.6.2 (`LengthChecked`): on `ctx.length ≤ 255`, invalid public-key or signature lengths
return `some false` on both sides. -/
theorem verify_length_checked_invalid (s : Level) (H : Xofs) [F : Standards.Fips202.Functions] :
    letI := toParamSet s
    ∀ (pk σ ctx : List Byte) (M : List Bool),
      ctx.length ≤ 255 →
      (pk.length ≠ 32 + 320 * s.params.k ∨ σ.length ≠ signatureBytes s) →
      H.verify s pk M ctx σ = some false ∧
      Standards.Fips204.LengthChecked (fun pk' σ' => Standards.Fips204.ML_DSA.Verify pk' M σ' (bytesToRef ctx))
        (bytesToRef pk) (bytesToRef σ) = some false :=
  fun pk σ ctx M hctx hbad => @verify_length_checked_invalid_aux s (toParamSet s) rfl H F pk σ ctx M hctx hbad

private def attemptResRel [P : Standards.Fips204.ParameterSet]
    (res : Option (List Byte)) (resRef : Option Standards.Fips204.Accepted) : Prop :=
  match res, resRef with
  | none, none => True
  | some sig, some acc =>
    bytesToRef sig = (Standards.Fips204.sigEncode acc.ctilde
      (acc.z.map (fun p : Standards.Fips204.Rq => p.map (fun x : Standards.Fips204.Z Standards.Fips204.q => Standards.Fips204.modPM x.val Standards.Fips204.q)))
      acc.h ⟨fun i j => by
        have hle : (Standards.Fips204.modPM acc.z[i][j].val Standards.Fips204.q).natAbs ≤ Standards.Fips204.InfinityNorm.norm acc.z :=
          Nat.le_trans (Standards.Fips204.le_norm acc.z[i] j) (Standards.Fips204.le_norm acc.z i)
        have hv := acc.valid.1
        simp only [Vector.getElem_map, Fin.getElem_fin] at hle hv ⊢; omega, acc.valid.2⟩).toList
  | _, _ => False

private theorem sign_attempt_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (ρ K : Standards.Fips204.𝔹 32) (tr : Standards.Fips204.𝔹 64)
    (s₁ : Vector Standards.Fips204.R P.ℓ) (s₂ t₀ : Vector Standards.Fips204.R P.k)
    (Â : Vector (Vector Standards.Fips204.Tq P.ℓ) P.k) (A : PublicMatrix s)
    (hA : ∀ (i : Fin s.params.k) (j : Fin s.params.ℓ),
      A i j = polyOfRef (Standards.Fips204.NTTinv ((Â[i.val]'(by have := (paramFacts_of_eq hP).hk; omega))[j.val]'(by have := (paramFacts_of_eq hP).hℓ; omega))))
    (μRef ρ''Ref : Standards.Fips204.𝔹 64) (κ : ℕ) {res : Option (List Byte)}
    (hatt :
      let hf := paramFacts_of_eq hP
      let skOurs : PrivateKey s :=
        ⟨bytesOfRef ρ.toList, bytesOfRef K.toList, bytesOfRef tr.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (s₁[i.val]'(by have := hf.hℓ; omega))),
         fun i => polyOfRef (Standards.Fips204.R.cast (s₂[i.val]'(by have := hf.hk; omega))),
         fun i => polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by have := hf.hk; omega)))⟩
      H.attempt s skOurs A (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList))
        (bytesOfRef ρ''Ref.toList) κ = some res) :
    ∃ resRef,
      Standards.Fips204.ML_DSA.Sign_internal.attempt
        ((Standards.Fips204.cast s₁).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast s₂).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast t₀).map Standards.Fips204.NTT)
        Â μRef ρ''Ref κ = some resRef ∧
      attemptResRel res resRef := by
  have hf := paramFacts_of_eq hP
  simp only [Xofs.attempt, Xofs.attemptWithMask, AttemptCommitment.ofMask, finishSigningAttempt,
    Cslib.Crypto.MLDSA.tabulateRingVector_eq, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hatt
  obtain ⟨c, hc, rfl⟩ := hatt
  set yRef := Standards.Fips204.cast (Standards.Fips204.ExpandMask ρ''Ref κ)
  have hy_eq (r : Fin s.params.ℓ) :
      Cslib.Crypto.MLDSA.ringVectorCoeffs (H.expandMask s (bytesOfRef ρ''Ref.toList) κ) r =
        polyOfRef (yRef[r.val]'(by have := hf.hℓ; omega)) := by
    simpa [Cslib.Crypto.MLDSA.ringVectorCoeffs, yRef, Standards.Fips204.cast] using
      expandMask_equiv_aux s hP h_shake ρ''Ref κ r
  set wRef := (Standards.Fips204.MatrixVectorNTT Â (yRef.map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv
  have hw_eq (i : Fin s.params.k) :
      moduleSISMap A (Cslib.Crypto.MLDSA.ringVectorCoeffs
        (H.expandMask s (bytesOfRef ρ''Ref.toList) κ)) i =
        polyOfRef (wRef[i.val]'(by have := hf.hk; omega)) := by
    let i' : Fin P.k := i.cast hf.hk.symm
    change moduleSISMap A _ i = polyOfRef wRef[i']
    have hw_i : wRef[i'] = Standards.Fips204.NTTinv (Standards.Fips204.MatrixVectorNTT Â (yRef.map Standards.Fips204.NTT))[i'] := by
      simp only [wRef, Vector.getElem_map, Fin.getElem_fin]
    rw [hw_i, matrixVectorNTT_equiv]
    simp only [moduleSISMap, Matrix.of_apply, vecPolyOfRef]
    refine Fintype.sum_equiv (finCongr hf.hℓ.symm) _ _ fun r => ?_
    rw [hA i r, hy_eq r]; rfl
  set w₁Ref := Standards.Fips204.HighBits.vec wRef
  have hw₁_eq : highBitsVec s.params
      (moduleSISMap A (Cslib.Crypto.MLDSA.ringVectorCoeffs
        (H.expandMask s (bytesOfRef ρ''Ref.toList) κ))) =
      fun i j => (w₁Ref[i.val]'(by have := hf.hk; omega))[j] := by
    funext i j
    simp only [highBitsVec, hw_eq, polyOfRef, w₁Ref, Standards.Fips204.HighBits.vec,
      Vector.getElem_ofFn, Fin.getElem_fin]
    exact highBits_equiv_param hP _
  set ctildeRef := Standards.Fips204.H (μRef.toList ++ (Standards.Fips204.w1Encode w₁Ref (fun i j => by
    simpa [w₁Ref, Standards.Fips204.HighBits.vec] using Standards.Fips204.HighBits_range _)).toList) (P.lam / 4)
  have hctilde : H.commitmentDigest s (highBitsVec s.params
      (moduleSISMap A (Cslib.Crypto.MLDSA.ringVectorCoeffs
        (H.expandMask s (bytesOfRef ρ''Ref.toList) κ))))
      (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList)) =
      bytesOfRef ctildeRef.toList := by
    apply bytesToRef_injective
    rw [Xofs.commitmentDigest, ← hf.hlam, h_shake.h256, hw₁_eq, w1Encode_equiv_aux s hP,
      bytesToRef_bytesOfRef]; rfl
  rw [hctilde] at hc
  obtain ⟨cRef, hcRef, hc_eq⟩ := sampleInBall_sound_aux s hP h_shake ctildeRef hc
  let ĉ := Standards.Fips204.NTT (Standards.Fips204.R.cast cRef)
  let cs₁ := (Standards.Fips204.ScalarVectorNTT ĉ ((Standards.Fips204.cast s₁).map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv
  let cs₂ := (Standards.Fips204.ScalarVectorNTT ĉ ((Standards.Fips204.cast s₂).map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv
  let zRef := yRef + cs₁
  let r₀VecRef := wRef - cs₂
  let ct₀Ref := (Standards.Fips204.ScalarVectorNTT ĉ ((Standards.Fips204.cast t₀).map Standards.Fips204.NTT)).map Standards.Fips204.NTTinv
  let hRef := Standards.Fips204.MakeHint.vec (-ct₀Ref) (wRef - cs₂ + ct₀Ref)
  have hat_unfold :
      Standards.Fips204.ML_DSA.Sign_internal.attempt
        ((Standards.Fips204.cast s₁).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast s₂).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast t₀).map Standards.Fips204.NTT)
        Â μRef ρ''Ref κ =
      (if h₁ : Standards.Fips204.InfinityNorm.norm zRef ≥ P.γ₁ - Standards.Fips204.β ∨
          Standards.Fips204.InfinityNorm.norm (Standards.Fips204.LowBits.vec r₀VecRef) ≥ P.γ₂ - Standards.Fips204.β then
         some none
       else if h₂ : Standards.Fips204.InfinityNorm.norm ct₀Ref ≥ P.γ₂ ∨ Standards.Fips204.ones hRef > P.ω then
         some none
       else some (some ⟨ctildeRef, zRef, hRef, by omega⟩)) := by
    simp only [Standards.Fips204.ML_DSA.Sign_internal.attempt, yRef, wRef, w₁Ref, ctildeRef, hcRef,
      ĉ, cs₁, cs₂, zRef, r₀VecRef, ct₀Ref, hRef, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [hat_unfold]
  have hget_c : (Vector.ofFn c).get = c := funext (Vector.get_ofFn c)
  have hz_eq (r : Fin s.params.ℓ) :
      (Cslib.Crypto.MLDSA.ringVectorCoeffs (H.expandMask s (bytesOfRef ρ''Ref.toList) κ) +
        fun j : Fin s.params.ℓ => negacyclicMul c (polyOfRef (Standards.Fips204.R.cast (s₁[j.val]'(by have := hf.hℓ; omega))))) r =
        polyOfRef (zRef[r.val]'(by have := hf.hℓ; omega)) := by
    let r' : Fin P.ℓ := r.cast hf.hℓ.symm
    have hz_i : zRef[r'] = yRef[r'] + cs₁[r'] := by
      change (Vector.zipWith (· + ·) yRef cs₁)[r'] = _; simp
    rw [Pi.add_apply, show zRef[r.val]'(by have := hf.hℓ; omega) = zRef[r'] from rfl,
      hz_i, polyOfRef_add, hy_eq r, ← hc_eq]
    apply congrArg (polyOfRef yRef[r'] + ·)
    simpa [cs₁, ĉ, Standards.Fips204.cast, r'] using
      (scalarVectorNTT_equiv (Standards.Fips204.R.cast cRef) (Standards.Fips204.cast s₁) r').symm
  have hr₀_eq (i : Fin s.params.k) :
      (moduleSISMap A (Cslib.Crypto.MLDSA.ringVectorCoeffs
        (H.expandMask s (bytesOfRef ρ''Ref.toList) κ)) -
        fun a : Fin s.params.k => negacyclicMul c (polyOfRef (Standards.Fips204.R.cast (s₂[a.val]'(by have := hf.hk; omega))))) i =
        polyOfRef (r₀VecRef[i.val]'(by have := hf.hk; omega)) := by
    let i' : Fin P.k := i.cast hf.hk.symm
    have hr_i : r₀VecRef[i'] = wRef[i'] - cs₂[i'] := by
      change (Vector.zipWith (· - ·) wRef cs₂)[i'] = _; simp
    rw [Pi.sub_apply, show r₀VecRef[i.val]'(by have := hf.hk; omega) = r₀VecRef[i'] from rfl,
      hr_i, polyOfRef_sub, hw_eq i, ← hc_eq]
    apply congrArg (polyOfRef wRef[i'] - ·)
    simpa [cs₂, ĉ, Standards.Fips204.cast, i'] using
      (scalarVectorNTT_equiv (Standards.Fips204.R.cast cRef) (Standards.Fips204.cast s₂) i').symm
  have hct₀_eq (i : Fin s.params.k) :
      negacyclicMul c (polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by have := hf.hk; omega)))) =
        polyOfRef (ct₀Ref[i.val]'(by have := hf.hk; omega)) := by
    let i' : Fin P.k := i.cast hf.hk.symm
    rw [← hc_eq]
    simpa [ct₀Ref, ĉ, Standards.Fips204.cast, i'] using
      (scalarVectorNTT_equiv (Standards.Fips204.R.cast cRef) (Standards.Fips204.cast t₀) i').symm
  have hlow_iff := lowBitsShort_equiv_aux s hP r₀VecRef
  have hct₀_iff := lowProductShort_equiv_aux s hP ct₀Ref
  have hh_eq :
      (fun i : Fin s.params.k => makeHintVec s.params.q s.params.γ₂
        (-(fun a : Fin s.params.k => polyOfRef (ct₀Ref[a.val]'(by have := hf.hk; omega))) i)
        ((fun a : Fin s.params.k => polyOfRef (r₀VecRef[a.val]'(by have := hf.hk; omega))) i +
          (fun a : Fin s.params.k => polyOfRef (ct₀Ref[a.val]'(by have := hf.hk; omega))) i)) =
        fun i : Fin s.params.k => fun j => (hRef[i.val]'(by have := hf.hk; omega))[j] := by
    funext i j
    let i' : Fin P.k := i.cast hf.hk.symm
    simp only [makeHintVec, Pi.neg_apply, Pi.add_apply, hRef, Standards.Fips204.MakeHint.vec,
      Vector.getElem_ofFn, Fin.getElem_fin]
    have hneg : (-ct₀Ref)[i'][j] = -ct₀Ref[i'][j] := by
      change (ct₀Ref.map (-·))[i'][j] = _
      simp only [Fin.getElem_fin, Vector.getElem_map]
      change (ct₀Ref[i'].map (-·))[j] = _; simp [Fin.getElem_fin]
    have hadd : (r₀VecRef + ct₀Ref)[i'][j] = r₀VecRef[i'][j] + ct₀Ref[i'][j] := by
      change (Vector.zipWith (· + ·) r₀VecRef ct₀Ref)[i'][j] = _
      simp only [Fin.getElem_fin, Vector.getElem_zipWith]
      change (Vector.zipWith (· + ·) r₀VecRef[i'] ct₀Ref[i'])[j] = _; simp [Fin.getElem_fin]
    change makeHint s.params.q s.params.γ₂ (-zOfRef ct₀Ref[i'][j]) (zOfRef r₀VecRef[i'][j] + zOfRef ct₀Ref[i'][j]) =
      Standards.Fips204.MakeHint (-ct₀Ref)[i'][j] (r₀VecRef + ct₀Ref)[i'][j]
    rw [hneg, hadd, ← zOfRef_neg, ← zOfRef_add]
    exact makeHint_equiv_param hP _ _
  have hhw_eq : hintWeight s.params (fun i j => (hRef[i.val]'(by have := hf.hk; omega))[j]) =
      Standards.Fips204.ones hRef := by
    have hcnt (i : Fin P.k) : Fin.countP (fun j : Fin 256 => hRef[i.val][j]) = hRef[i.val].count 1 := by
      rw [Fin.countP_eq_countP_map_finRange, ← Vector.count_toList]
      have heq : hRef[i.val].toList = (List.finRange 256).map (fun j : Fin 256 => hRef[i.val][j]) :=
        List.ext_getElem (by simp) (by simp)
      rw [heq, List.count_eq_length_filter, List.countP_eq_length_filter, List.filter_map]
      simp [Function.comp_def, Standards.bit_one]
    rw [hintWeight, Standards.Fips204.ones, ← Vector.sum_toList, Vector.toList_map, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [hf.hk])
    intro idx hidx _
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
    simp only [List.length_ofFn] at hidx
    exact hcnt ⟨idx, hf.hk.symm ▸ hidx⟩
  simp only [compressedResponse, Cslib.Crypto.MLDSA.tabulateRingVector_eq, hget_c,
    funext hz_eq, funext hr₀_eq, funext hct₀_eq, hh_eq, hhw_eq,
    responseShort_equiv_aux s hP zRef, hlow_iff, hct₀_iff, ← hf.hω]
  by_cases h1 : Standards.Fips204.InfinityNorm.norm zRef ≥ P.γ₁ - Standards.Fips204.β ∨
      Standards.Fips204.InfinityNorm.norm (Standards.Fips204.LowBits.vec r₀VecRef) ≥ P.γ₂ - Standards.Fips204.β
  · have hn1 : ¬ (Standards.Fips204.InfinityNorm.norm zRef < P.γ₁ - Standards.Fips204.β ∧
        Standards.Fips204.InfinityNorm.norm (Standards.Fips204.LowBits.vec r₀VecRef) < P.γ₂ - Standards.Fips204.β) := by omega
    simp only [h1, ↓reduceDIte, hn1, ↓reduceIte, Option.map_none, Option.some.injEq,
      exists_eq_left', attemptResRel]
  · have hp1 : Standards.Fips204.InfinityNorm.norm zRef < P.γ₁ - Standards.Fips204.β ∧
        Standards.Fips204.InfinityNorm.norm (Standards.Fips204.LowBits.vec r₀VecRef) < P.γ₂ - Standards.Fips204.β := by omega
    by_cases h2 : Standards.Fips204.InfinityNorm.norm ct₀Ref ≥ P.γ₂ ∨ Standards.Fips204.ones hRef > P.ω
    · have hn2 : ¬ (Standards.Fips204.InfinityNorm.norm ct₀Ref < P.γ₂ ∧ Standards.Fips204.ones hRef ≤ P.ω) := by omega
      simp only [h1, h2, ↓reduceDIte, hp1, hn2, and_self, ↓reduceIte, Option.map_none,
        Option.some.injEq, exists_eq_left', attemptResRel]
    · have hp2 : Standards.Fips204.InfinityNorm.norm ct₀Ref < P.γ₂ ∧ Standards.Fips204.ones hRef ≤ P.ω := by omega
      simp only [h1, h2, ↓reduceDIte, hp1, hp2, and_self, ↓reduceIte, Option.map_some,
        Option.some.injEq, exists_eq_left', hctilde, attemptResRel]
      have hsig := sigEncode_equiv_aux s hP ctildeRef
        (zRef.map (fun p : Standards.Fips204.Rq => p.map (fun x : Standards.Fips204.Z Standards.Fips204.q => Standards.Fips204.modPM x.val Standards.Fips204.q))) hRef
        ⟨fun i j => by
          have hle : (Standards.Fips204.modPM zRef[i][j].val Standards.Fips204.q).natAbs ≤ Standards.Fips204.InfinityNorm.norm zRef :=
            Nat.le_trans (Standards.Fips204.le_norm zRef[i] j) (Standards.Fips204.le_norm zRef i)
          have hv := hp1.1
          simp only [Vector.getElem_map, Fin.getElem_fin] at hle hv ⊢; omega, hp2.2⟩
      dsimp only at hsig
      rw [← hsig]
      apply congrArg bytesToRef
      apply congrArg (encodeSignature s)
      simp only [Cslib.Crypto.MLDSA.FIPS204.Signature.mk.injEq, true_and, and_true]
      funext i j
      rw [Vector.getElem_map, polyOfRef_cast]
      simp only [Vector.getElem_map, Fin.getElem_fin, polyOfRef, zOfRef,
        modPM_eq_valMinAbs, ZMod.coe_valMinAbs, Int.cast_natCast]

/-- Single signing attempt equivalence (Algorithm 7, steps 11-30):
whenever `H.attempt` does not exhaust `SampleInBall` (returns `some r`), it matches
`Standards.Fips204.ML_DSA.Sign_internal.attempt` on both acceptance (`some (some sig)`) and
rejection (`some none`). -/
theorem sign_attempt_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (skRef : Standards.Fips204.PrivateKey)
      (Â : Vector (Vector Standards.Fips204.Tq Standards.Fips204.ℓ) Standards.Fips204.k) (A : PublicMatrix s)
      (hA : ∀ (i : Fin s.params.k) (j : Fin s.params.ℓ),
        A i j = polyOfRef (Standards.Fips204.NTTinv ((Â[i.val]'(by cases s <;> exact i.isLt))[j.val]'(by cases s <;> exact j.isLt))))
      (μRef ρ''Ref : Standards.Fips204.𝔹 64) (κ : ℕ) {res : Option (List Byte)},
      let dec := Standards.Fips204.skDecode skRef
      let skOurs : PrivateKey s :=
        ⟨bytesOfRef dec.1.toList, bytesOfRef dec.2.1.toList, bytesOfRef dec.2.2.1.toList,
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.1[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.1[i.val]'(by cases s <;> exact i.isLt))),
         fun i => polyOfRef (Standards.Fips204.R.cast (dec.2.2.2.2.2[i.val]'(by cases s <;> exact i.isLt)))⟩
      H.attempt s skOurs A (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList))
        (bytesOfRef ρ''Ref.toList) κ = some res →
      ∃ resRef,
        Standards.Fips204.ML_DSA.Sign_internal.attempt
          ((Standards.Fips204.cast dec.2.2.2.1).map Standards.Fips204.NTT)
          ((Standards.Fips204.cast dec.2.2.2.2.1).map Standards.Fips204.NTT)
          ((Standards.Fips204.cast dec.2.2.2.2.2).map Standards.Fips204.NTT)
          Â μRef ρ''Ref κ = some resRef ∧
        match res, resRef with
        | none, none => True
        | some sig, some acc =>
          bytesToRef sig = (Standards.Fips204.sigEncode acc.ctilde
            (acc.z.map (fun p : Standards.Fips204.Rq => p.map (fun x : Standards.Fips204.Z Standards.Fips204.q => Standards.Fips204.modPM x.val Standards.Fips204.q)))
            acc.h ⟨fun i j => by
              have hle : (Standards.Fips204.modPM acc.z[i][j].val Standards.Fips204.q).natAbs ≤ Standards.Fips204.InfinityNorm.norm acc.z :=
                Nat.le_trans (Standards.Fips204.le_norm acc.z[i] j) (Standards.Fips204.le_norm acc.z i)
              have hv := acc.valid.1
              simp only [Vector.getElem_map, Fin.getElem_fin] at hle hv ⊢; omega, acc.valid.2⟩).toList
        | _, _ => False := by
  let : Standards.Fips204.ParameterSet := toParamSet s
  intro skRef Â A hA μRef ρ''Ref κ res dec skOurs hatt
  simpa only [attemptResRel] using
    @sign_attempt_equiv_aux s (toParamSet s) H F rfl h_shake
      dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.1 dec.2.2.2.2.1 dec.2.2.2.2.2 Â A hA μRef ρ''Ref κ res hatt

private theorem sign_internal_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (sk : Standards.Fips204.PrivateKey) (M' : List Bool) (rnd : FixedBytes 32) {sig : List Byte}
    (hsign : H.signInternal s (bytesOfRef sk.toList) M' rnd = some sig) :
    ∃ σ, Standards.Fips204.ML_DSA.Sign_internal sk M' (fixedBytesToRef rnd) = some σ ∧
      bytesToRef sig = σ.toList := by
  have hf := paramFacts_of_eq hP
  have hsk_dec := skDecode_equiv_aux s hP sk
  rw [Xofs.signInternal_eq, hsk_dec] at hsign
  generalize hdec : Standards.Fips204.skDecode sk = dec at hsign
  obtain ⟨ρ, K, tr, s₁, s₂, t₀⟩ := dec
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsign
  obtain ⟨A, hA, hloop⟩ := hsign
  obtain ⟨Â, hÂ, hAeq⟩ := expandA_sound_aux s hP h_shake ρ hA
  set μRef := Standards.Fips204.H.bits ((Standards.Fips204.BytesToBits tr.toList).toList ++ M') 64
  have hμ : H.representativeFromTr (bytesOfRef tr.toList) M' =
      Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList) := by
    simp only [Xofs.representativeFromTr, representativeInput]
    apply congrArg Cslib.Crypto.Keccak.bytesToBitsLE
    apply bytesToRef_injective
    rw [h_shake.h256, bytesToBitsLE_eq_BytesToBits, bytesToRef_bytesOfRef, bytesToRef_bytesOfRef]
    rfl
  set ρ''Ref := Standards.Fips204.H (K.toList ++ (fixedBytesToRef rnd).toList ++ μRef.toList) 64
  have hρ'' : H.h256.read (maskSeedInput (bytesOfRef K.toList) rnd
      (H.representativeFromTr (bytesOfRef tr.toList) M')) 64 =
      bytesOfRef ρ''Ref.toList := by
    apply bytesToRef_injective
    rw [h_shake.h256, hμ, maskSeedInput, bytesToBitsLE_eq_bitsOfBytesLsb,
      bytesToBitsLE_eq_bitsOfBytesLsb, bytesToRef_append, bytesToRef_bytesOfRef,
      bytesToRef_bytesOfRef, ← toList_fixedBytesToRef, ← Standards.bitsOfBytesLsb_append,
      bytesToRef_bytesOfRef]; rfl
  rw [Xofs.signingRetries, hρ'', hμ] at hloop
  let skOurs : PrivateKey s :=
    ⟨bytesOfRef ρ.toList, bytesOfRef K.toList, bytesOfRef tr.toList,
      fun i => polyOfRef (Standards.Fips204.R.cast (s₁[i.val]'(by have := hf.hℓ; omega))),
      fun i => polyOfRef (Standards.Fips204.R.cast (s₂[i.val]'(by have := hf.hk; omega))),
      fun i => polyOfRef (Standards.Fips204.R.cast (t₀[i.val]'(by have := hf.hk; omega)))⟩
  have hwhile (fuel κ : ℕ) :
      firstAccepted s.params.ℓ (fun nonce =>
        H.attempt s skOurs A (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList))
        (bytesOfRef ρ''Ref.toList) nonce) fuel κ = some sig →
      ∃ acc, Standards.Fips204.ML_DSA.Sign_internal.while
        ((Standards.Fips204.cast s₁).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast s₂).map Standards.Fips204.NTT)
        ((Standards.Fips204.cast t₀).map Standards.Fips204.NTT)
        Â μRef ρ''Ref κ none = some acc ∧
        bytesToRef sig = (Standards.Fips204.sigEncode acc.ctilde
          (acc.z.map (fun p : Standards.Fips204.Rq => p.map (fun x : Standards.Fips204.Z Standards.Fips204.q => Standards.Fips204.modPM x.val Standards.Fips204.q))) acc.h
          ⟨fun i j => by
            have hle : (Standards.Fips204.modPM acc.z[i][j].val Standards.Fips204.q).natAbs ≤ Standards.Fips204.InfinityNorm.norm acc.z :=
              Nat.le_trans (Standards.Fips204.le_norm acc.z[i] j) (Standards.Fips204.le_norm acc.z i)
            have hv := acc.valid.1
            simp only [Vector.getElem_map, Fin.getElem_fin] at hle hv ⊢; omega, acc.valid.2⟩).toList := by
    induction fuel generalizing κ with
    | zero => intro h; cases h
    | succ fuel ih =>
      intro h
      rw [Cslib.Crypto.MLDSA.FIPS204.firstAccepted_succ] at h
      cases hat : H.attempt s skOurs A (Cslib.Crypto.Keccak.bytesToBitsLE (bytesOfRef μRef.toList))
          (bytesOfRef ρ''Ref.toList) κ with
      | none => simp only [hat] at h; cases h
      | some r =>
        obtain ⟨rRef, hrRef, hmatch⟩ := sign_attempt_equiv_aux s hP h_shake ρ K tr s₁ s₂ t₀ Â A hAeq μRef ρ''Ref κ hat
        rw [Standards.Fips204.ML_DSA.Sign_internal.while]
        simp only [Option.bind_eq_bind, hrRef, Option.bind_some]
        cases r with
        | none =>
          cases rRef with
          | none =>
            simp only [hat] at h
            have hstep : κ + P.ℓ = κ + s.params.ℓ := congrArg (κ + ·) hf.hℓ
            rw [hstep]
            exact ih (κ + s.params.ℓ) h
          | some _ => exact False.elim hmatch
        | some sig' =>
          cases rRef with
          | none => exact False.elim hmatch
          | some acc =>
            simp only [hat, Option.some.injEq] at h
            subst h
            rw [Standards.Fips204.ML_DSA.Sign_internal.while]
            exact ⟨acc, rfl, hmatch⟩
  obtain ⟨acc, hacc, hsig_eq⟩ := hwhile 814 0 hloop
  refine ⟨_, ?_, hsig_eq⟩
  simp only [Standards.Fips204.ML_DSA.Sign_internal, Standards.Fips204.ML_DSA.Sign_μ, hdec, hÂ,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [show (Standards.Fips204.skDecode sk).2.2.1 = tr by rw [hdec]]
  change (Standards.Fips204.ML_DSA.Sign_internal.while _ _ _ Â μRef ρ''Ref 0 none).bind _ = _
  rw [hacc]; rfl

/-- Algorithm 7 (`ML-DSA.Sign_internal`): soundness against normative `Standards.Fips204.ML_DSA.Sign_internal`.
Whenever `Cslib`'s Appendix-C-bounded `Xofs.signInternal` returns a signature `sig`,
`Standards.Fips204.ML_DSA.Sign_internal` terminates at the same attempt and produces the exact
same signature bytes. -/
theorem sign_internal_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (sk : Standards.Fips204.PrivateKey) (M' : List Bool) (rnd : FixedBytes 32) {sig : List Byte},
      H.signInternal s (bytesOfRef sk.toList) M' rnd = some sig →
      ∃ σ, Standards.Fips204.ML_DSA.Sign_internal sk M' (fixedBytesToRef rnd) = some σ ∧
        bytesToRef sig = σ.toList :=
  fun sk M' rnd _ hsign => @sign_internal_equiv_aux s (toParamSet s) H F rfl h_shake sk M' rnd _ hsign

private theorem sign_external_equiv_aux (s : Level) [P : Standards.Fips204.ParameterSet]
    {H : Xofs} [F : Standards.Fips202.Functions] (hP : P = toParamSet s) (h_shake : ShakeEquiv H)
    (sk : Standards.Fips204.PrivateKey) (M : List Bool) (ctx : List Byte) (rnd : FixedBytes 32) {sig : List Byte}
    (hs : H.sign s (bytesOfRef sk.toList) M ctx rnd = some sig) :
    ∃ σ, Standards.Fips204.ML_DSA.Sign sk M (bytesToRef ctx) (some (fixedBytesToRef rnd)) = some (some σ) ∧
      bytesToRef sig = σ.toList := by
  by_cases hctx : ctx.length ≤ 255
  · simp only [Xofs.sign, guard, hctx, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some] at hs
    obtain ⟨σ, hσ, hbytes⟩ := sign_internal_equiv_aux s hP h_shake sk _ rnd hs
    refine ⟨σ, ?_, hbytes⟩
    rw [Standards.Fips204.Sign_eq]
    simp only [show ¬ (bytesToRef ctx).length > 255 by simp; omega, ↓reduceIte,
      Option.elim_some, ← formatMessage_equiv M ctx hctx, hσ]
    rfl
  · simp [Xofs.sign, guard, hctx] at hs

/-- Algorithm 2 (`ML-DSA.Sign`): exact soundness against `Standards.Fips204.ML_DSA.Sign`
whenever `Xofs.sign` succeeds (which forces `ctx.length ≤ 255`). -/
theorem sign_external_equiv (s : Level) {H : Xofs} [F : Standards.Fips202.Functions]
    (h_shake : ShakeEquiv H) :
    letI := toParamSet s
    ∀ (sk : Standards.Fips204.PrivateKey) (M : List Bool) (ctx : List Byte) (rnd : FixedBytes 32) {sig : List Byte},
      H.sign s (bytesOfRef sk.toList) M ctx rnd = some sig →
      ∃ σ, Standards.Fips204.ML_DSA.Sign sk M (bytesToRef ctx) (some (fixedBytesToRef rnd)) = some (some σ) ∧
        bytesToRef sig = σ.toList :=
  fun sk M ctx rnd _ hs => @sign_external_equiv_aux s (toParamSet s) H F rfl h_shake sk M ctx rnd _ hs

/-! ## Section 7: Non-Vacuity Witnesses (Standard Axioms Only) -/

/-- Build a `Cslib.Crypto.MLDSA.FIPS204.Xofs` directly from any `Standards.Fips202.Functions`
instance, proving `ShakeEquiv` is always satisfiable (including for `Functions.text`). -/
def xofsOfFips202 (F : Standards.Fips202.Functions) : Xofs where
  h128 :=
    { read := fun bits n => bytesOfRef (@Standards.Fips204.SHAKE128 F bits (8 * n) n rfl).toList
      length_read := fun _ _ => by simp
      take_read := fun bits m n hmn => by
        apply List.ext_getElem (by simp [Nat.min_eq_left hmn])
        intro i hi _
        have hi_m : i < m := by simp [Nat.min_eq_left hmn] at hi; exact hi
        simp only [List.getElem_take, bytesOfRef, List.getElem_map, Vector.getElem_toList]
        congr 1
        apply BitVec.eq_of_getElem_eq
        intro j hj
        simp only [Standards.Fips204.SHAKE128, Standards.Fips204.getElem_bytesOfBitsLsb, Vector.getElem_cast]
        exact (F.extend bits (8 * n) (8 * m) (8 * i + j) (by omega) (by omega)).1 }
  h256 :=
    { read := fun bits n => bytesOfRef (@Standards.Fips204.SHAKE256 F bits (8 * n) n rfl).toList
      length_read := fun _ _ => by simp
      take_read := fun bits m n hmn => by
        apply List.ext_getElem (by simp [Nat.min_eq_left hmn])
        intro i hi _
        have hi_m : i < m := by simp [Nat.min_eq_left hmn] at hi; exact hi
        simp only [List.getElem_take, bytesOfRef, List.getElem_map, Vector.getElem_toList]
        congr 1
        apply BitVec.eq_of_getElem_eq
        intro j hj
        simp only [Standards.Fips204.SHAKE256, Standards.Fips204.getElem_bytesOfBitsLsb, Vector.getElem_cast]
        exact (F.extend bits (8 * n) (8 * m) (8 * i + j) (by omega) (by omega)).2 }

theorem shakeEquiv_xofsOfFips202 (F : Standards.Fips202.Functions) :
    @ShakeEquiv (xofsOfFips202 F) F :=
  ⟨fun _ _ => bytesToRef_bytesOfRef _, fun _ _ => bytesToRef_bytesOfRef _⟩

/-- Non-vacuity witness 1: `ShakeEquiv` is satisfied by the concrete FIPS 202 text instance. -/
example : ∃ H : Xofs, @ShakeEquiv H Standards.Fips202.Functions.text :=
  ⟨xofsOfFips202 Standards.Fips202.Functions.text,
   shakeEquiv_xofsOfFips202 Standards.Fips202.Functions.text⟩

private theorem ofFnM_const_some {m : ℕ} {α : Type} (v : α) :
    Vector.ofFnM (fun _ : Fin m => some v) = some (Vector.replicate m v) := by
  induction m with
  | zero =>
    rw [Vector.ofFnM_zero]
    simp only [Option.pure_def, Option.some.injEq]
    ext1 i hi; omega
  | succ m ih =>
    rw [Vector.ofFnM_succ, ih]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
    ext1 i hi
    simp only [Vector.getElem_push, Vector.getElem_replicate]
    split_ifs <;> rfl

/-- Constant-zero XOF instance for checking non-vacuity of the bounded-stream hypotheses
in `keyGen_internal_equiv`, `verify_internal_equiv`, and `sign_internal_equiv`. -/
@[instance_reducible]
private def zeroFips202 : Standards.Fips202.Functions where
  SHA3_256 _ := Vector.replicate 256 false
  SHA3_512 _ := Vector.replicate 512 false
  SHAKE128 _ d := Vector.replicate d false
  SHAKE256 _ d := Vector.replicate d false
  extend _ _ _ _ _ _ := by simp

/-- Non-vacuity witness 2: under `zeroFips202`, `Xofs.keyGen` succeeds on ML-DSA-44
(satisfying all preconditions of `keyGen_internal_equiv`). -/
example :
    ∃ (F : Standards.Fips202.Functions) (H : Xofs),
      @ShakeEquiv H F ∧
      (H.keyGen .mlDSA44 (fun _ => 0)).isSome = true := by
  refine ⟨zeroFips202, xofsOfFips202 zeroFips202, shakeEquiv_xofsOfFips202 zeroFips202, ?_⟩
  have hread128 (x : List Byte) (n : ℕ) :
      (xofsOfFips202 zeroFips202).h128.readBytes x n = List.replicate n 0 := by
    apply List.ext_getElem (by simp [ExtendableOutput.readBytes, xofsOfFips202])
    intro i hi _
    simp only [ExtendableOutput.readBytes, xofsOfFips202, bytesOfRef, List.getElem_map,
      Vector.getElem_toList, List.getElem_replicate]
    apply Fin.ext; simp only [val_byteOfRef, Fin.val_zero]
    dsimp only [Standards.Fips204.SHAKE128, Standards.bytesOfBitsLsb]
    rw [Vector.getElem_ofFn]
    have : zeroFips202.SHAKE128 (Cslib.Crypto.Keccak.bytesToBitsLE x) (8 * n) =
        Vector.replicate (8 * n) false := rfl
    simp [this, Standards.natOfBitsLsb]
    decide
  have hread256 (x : List Bool) (n : ℕ) :
      (xofsOfFips202 zeroFips202).h256.read x n = List.replicate n 0 := by
    apply List.ext_getElem (by simp [xofsOfFips202])
    intro i hi _
    simp only [xofsOfFips202, bytesOfRef, List.getElem_map, Vector.getElem_toList,
      List.getElem_replicate]
    apply Fin.ext; simp only [val_byteOfRef, Fin.val_zero]
    dsimp only [Standards.Fips204.SHAKE256, Standards.bytesOfBitsLsb]
    rw [Vector.getElem_ofFn]
    have : zeroFips202.SHAKE256 x (8 * n) = Vector.replicate (8 * n) false := rfl
    simp [this, Standards.natOfBitsLsb]
    decide
  have hrejN : (rejNTTPoly (List.replicate 894 (0 : Byte))).isSome = true := by
    have hrep (k : ℕ) : (rejNTTCoefficients (List.replicate (3 * k) (0 : Byte))).length = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hcons : List.replicate (3 * (k + 1)) (0 : Byte) =
            0 :: 0 :: 0 :: List.replicate (3 * k) (0 : Byte) := by
          rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.replicate_succ, List.replicate_succ,
            List.replicate_succ]
        rw [hcons]; simp [rejNTTCoefficients, nttCandidate, ih]
    have hlen : (rejNTTCoefficients (List.replicate 894 (0 : Byte))).length = 298 := hrep 298
    simp only [rejNTTPoly, asPoly, List.size_toArray, hlen, show ¬ 298 < 256 by decide,
      ↓reduceIte, Option.isSome_some]
  have hrejB : (rejBoundedPoly .mlDSA44 (List.replicate 481 (0 : Byte))).isSome = true := by
    have hlen : ((List.replicate 481 (0 : Byte)).flatMap fun b =>
        ([b.val % 16, b.val / 16].filterMap (boundedCoeff (Level.params .mlDSA44).η))).length = 962 := by
      rw [List.length_flatMap, List.map_replicate, List.sum_replicate]
      rfl
    simp only [rejBoundedPoly, asPoly, List.size_toArray, hlen, show ¬ 962 < 256 by decide,
      ↓reduceIte, Option.isSome_some]
  obtain ⟨pA, hpA⟩ := Option.isSome_iff_exists.mp hrejN
  obtain ⟨pB, hpB⟩ := Option.isSome_iff_exists.mp hrejB
  have hEA : (xofsOfFips202 zeroFips202).expandA .mlDSA44 (List.replicate 32 0) =
      some (fun _ _ => (fromNTT pA).get) := by
    simp only [Xofs.expandA, hread128, hpA,
      show fromNTT <$> some pA = some (fromNTT pA) from rfl,
      ofFnM_const_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    apply congrArg Option.some; funext i j; simp
  have hES : (xofsOfFips202 zeroFips202).expandS .mlDSA44 (List.replicate 64 0) =
      some (fun _ => pB, fun _ => pB) := by
    simp only [Xofs.expandS, Xofs.secretPoly, ExtendableOutput.readBytes, hread256, hpB,
      ofFnM_const_some,
      show Vector.get <$> some (Vector.replicate (Level.params .mlDSA44).ℓ pB) =
        some (Vector.replicate (Level.params .mlDSA44).ℓ pB).get from rfl,
      show Vector.get <$> some (Vector.replicate (Level.params .mlDSA44).k pB) =
        some (Vector.replicate (Level.params .mlDSA44).k pB).get from rfl,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    constructor <;> funext i <;> simp
  simp only [Xofs.keyGen, Xofs.expandKeySeed, hread256, List.take_replicate, List.drop_replicate,
    show min 32 128 = 32 by decide, show min 64 (128 - 32) = 64 by decide,
    hEA, hES, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

/-- Constant-mask-zero XOF instance where `ExpandA` yields `0`, `ExpandMask` yields `0`,
and `SampleInBall` accepts on the first `τ` bytes, so `Xofs.sign` accepts on attempt `κ = 0`
and `Xofs.verify` accepts the resulting signature (`some true`) for ML-DSA-44. -/
@[instance_reducible]
private def zeroSignFips202 : Standards.Fips202.Functions where
  SHA3_256 _ := Vector.replicate 256 false
  SHA3_512 _ := Vector.replicate 512 false
  SHAKE128 _ d := Vector.replicate d false
  SHAKE256 bits d :=
    if bits.length = 528 then
      Vector.ofFn fun i => i.val % 18 == 17
    else
      Vector.replicate d false
  extend M d e i hd he := by
    simp only [Vector.getElem_replicate, true_and]
    split_ifs <;> simp

private theorem zeroSign_read128 (x : List Byte) (n : ℕ) :
    (xofsOfFips202 zeroSignFips202).h128.readBytes x n = List.replicate n 0 := by
  apply List.ext_getElem (by simp [ExtendableOutput.readBytes, xofsOfFips202])
  intro i hi _
  simp only [ExtendableOutput.readBytes, xofsOfFips202, bytesOfRef, List.getElem_map,
    Vector.getElem_toList, List.getElem_replicate]
  apply Fin.ext; simp only [val_byteOfRef, Fin.val_zero]
  dsimp only [Standards.Fips204.SHAKE128, Standards.bytesOfBitsLsb]
  rw [Vector.getElem_ofFn]
  have : zeroSignFips202.SHAKE128 (Cslib.Crypto.Keccak.bytesToBitsLE x) (8 * n) =
      Vector.replicate (8 * n) false := rfl
  simp [this, Standards.natOfBitsLsb]; decide

private theorem zeroSign_read256_ne (x : List Bool) (hx : x.length ≠ 528) (n : ℕ) :
    (xofsOfFips202 zeroSignFips202).h256.read x n = List.replicate n 0 := by
  apply List.ext_getElem (by simp [xofsOfFips202])
  intro i hi _
  simp only [xofsOfFips202, bytesOfRef, List.getElem_map, Vector.getElem_toList,
    List.getElem_replicate]
  apply Fin.ext; simp only [val_byteOfRef, Fin.val_zero]
  dsimp only [Standards.Fips204.SHAKE256, Standards.bytesOfBitsLsb]
  rw [Vector.getElem_ofFn]
  have : zeroSignFips202.SHAKE256 x (8 * n) = Vector.replicate (8 * n) false := by
    change (if x.length = 528 then _ else _) = _
    simp only [hx, ↓reduceIte]
  simp [this, Standards.natOfBitsLsb]; decide

private theorem zeroSign_expandA (rho : List Byte) :
    (xofsOfFips202 zeroSignFips202).expandA .mlDSA44 rho = some 0 := by
  have hrej0 : rejNTTPoly (List.replicate 894 (0 : Byte)) = some 0 := by
    rw [Cslib.Crypto.MLDSA.FIPS204.rejNTTPoly_eq_some_iff]
    have hrep (k : ℕ) : rejNTTCoefficients (List.replicate (3 * k) (0 : Byte)) = List.replicate k 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hcons : List.replicate (3 * (k + 1)) (0 : Byte) =
            0 :: 0 :: 0 :: List.replicate (3 * k) (0 : Byte) := by
          rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.replicate_succ, List.replicate_succ,
            List.replicate_succ]
        rw [hcons]; simp [rejNTTCoefficients, nttCandidate, ih, List.replicate_succ]
    rw [hrep 298, List.take_replicate, Nat.min_eq_left (by decide)]
    apply List.ext_getElem (by simp only [List.length_replicate, List.length_ofFn])
    intro i hi _
    simp only [List.getElem_replicate, List.getElem_ofFn, Pi.zero_apply]
  have hfrom0 : (fromNTT (0 : Poly)).get = 0 := by
    funext j; simp [fromNTT]
  simp only [Xofs.expandA, zeroSign_read128, hrej0,
    show fromNTT <$> some (0 : Poly) = some (fromNTT 0) from rfl,
    ofFnM_const_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  apply congrArg Option.some; funext i j; simp [hfrom0]

private theorem zeroSign_expandMask (seed : List Byte) (hs : seed.length = 64) (κ : ℕ) :
    Cslib.Crypto.MLDSA.ringVectorCoeffs
      ((xofsOfFips202 zeroSignFips202).expandMask .mlDSA44 seed κ) = 0 := by
  funext i j
  have hmpb : maskPolyBytes .mlDSA44 = 576 := by
    change 32 * (Nat.log2 131072 + 1) = 576; rw [log2_131072]
  have hγ1log : (Level.params .mlDSA44).γ₁.log2 + 1 = 18 := by
    change Nat.log2 131072 + 1 = 18; rw [log2_131072]
  simp only [Cslib.Crypto.MLDSA.ringVectorCoeffs, Xofs.expandMask, expandMaskFrom,
    decodeMaskRow, hmpb, hγ1log, unpackSigned, Vector.get_ofFn, Pi.zero_apply]
  have hlen528 : (Cslib.Crypto.Keccak.bytesToBitsLE (nonceInput seed (κ + i.val))).length = 528 := by
    rw [Cslib.Crypto.Keccak.length_bytesToBitsLE, nonceInput, List.length_append, hs]; rfl
  have hbits_all : Cslib.Crypto.Keccak.bytesToBitsLE
      (((xofsOfFips202 zeroSignFips202).h256.readBytes (nonceInput seed (κ + i.val)) 576).take 576) =
      (Vector.ofFn fun t : Fin (8 * 576) => t.val % 18 == 17).toList := by
    rw [ExtendableOutput.readBytes,
      List.take_of_length_le (Nat.le_of_eq ((xofsOfFips202 zeroSignFips202).h256.length_read _ 576))]
    rw [bytesToBitsLE_eq_bitsOfBytesLsb]
    dsimp only [xofsOfFips202]
    rw [bytesToRef_bytesOfRef]
    dsimp only [Standards.Fips204.SHAKE256]
    rw [Standards.bitsOfBytesLsb_bytesOfBitsLsb]
    change (Vector.cast _ (if (Cslib.Crypto.Keccak.bytesToBitsLE (nonceInput seed (κ + i.val))).length = 528 then
      Vector.ofFn fun t : Fin (8 * 576) => t.val % 18 == 17 else Vector.replicate (8 * 576) false)).toList = _
    simp only [hlen528, ↓reduceIte, Vector.toList_cast]
  simp only [Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, Fin.val_zero, mul_zero, zero_add]
  rw [hbits_all]
  have hchunk : ((Vector.ofFn fun t : Fin (8 * 576) => t.val % 18 == 17).toList.drop
      (18 * j.val)).take 18 = List.replicate 17 false ++ [true] := by
    apply List.ext_getElem (by simp only [List.length_take, List.length_drop, Vector.length_toList,
      List.length_append, List.length_replicate, List.length_singleton]; omega)
    intro t ht _
    have ht18 : t < 18 := by simp only [List.length_take] at ht; omega
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_ofFn,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ht18]
    by_cases h17 : t < 17
    · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact h17)]
      simp only [List.getElem_replicate, beq_eq_false_iff_ne, ne_eq, show t ≠ 17 by omega, not_false_eq_true]
    · have ht_eq : t = 17 := by omega
      subst ht_eq
      rw [List.getElem_append_right (by simp only [List.length_replicate]; exact le_rfl)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton, beq_self_eq_true]
  rw [hchunk, Cslib.BitString.lsbValue_append, Cslib.BitString.lsbValue_replicate_false,
    List.length_replicate, Cslib.BitString.lsbValue_singleton]
  decide

private theorem zeroSign_sampleInBall :
    ((xofsOfFips202 zeroSignFips202).sampleInBall .mlDSA44 (List.replicate 32 0)).isSome = true := by
  have hread : (xofsOfFips202 zeroSignFips202).h256.readBytes (List.replicate 32 0) 221 =
      List.replicate 221 0 :=
    zeroSign_read256_ne _ (by rw [Cslib.Crypto.Keccak.length_bytesToBitsLE, List.length_replicate]; decide) 221
  have hparse (i n m : ℕ) (hnm : n ≤ m) :
      (Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse i n (List.replicate m 0)).isSome = true := by
    induction n generalizing i m with
    | zero => simp [Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_zero]
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ, Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse_cons]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, Option.isSome_map]
        exact ih (i + 1) m (by omega)
  simp only [Xofs.sampleInBall, sampleInBallBytes, hread, List.drop_replicate,
    Option.bind_eq_bind, Option.pure_def]
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hparse (256 - 39) 39 (221 - 8) (by decide))
  change ((Cslib.Crypto.MLDSA.FIPS204.ChallengeRow.parse (256 - 39) 39 (List.replicate (221 - 8) 0)).bind _).isSome = true
  rw [ht]; rfl

private def zeroSign_pk : @Standards.Fips204.PublicKey Standards.Fips204.ML_DSA_44 := 0

private def zeroSign_sk : @Standards.Fips204.PrivateKey Standards.Fips204.ML_DSA_44 :=
  @Standards.Fips204.skEncode Standards.Fips204.ML_DSA_44 0 0 0 0 0 0
    ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp [Standards.Fips204.d]⟩

private theorem zeroSign_hw0 : hintWeight (Level.params .mlDSA44) (fun _ _ => false) = 0 := by
  have hcp : List.countP (fun _ : Fin 256 => false) (List.finRange 256) = 0 :=
    List.countP_eq_zero.mpr (fun _ _ => Bool.false_ne_true)
  simp only [hintWeight, Fin.countP_eq_countP_map_finRange, hcp, Finset.sum_const_zero]

private theorem zeroSign_commit_ne528 {μ : List Bool} (hμ : μ.length = 512)
    (w : Fin (Level.params .mlDSA44).k → Fin 256 → ℤ) :
    (commitmentInput .mlDSA44 w μ).length ≠ 528 := by
  rw [Cslib.Crypto.MLDSA.FIPS204.commitmentInput_length _ _ hμ,
    Cslib.Crypto.MLDSA.FIPS204.Level.commitmentInputBits]
  dsimp only [Level.params, Params.mldsa44]
  omega

private theorem zeroSign_decSk :
    decodePrivate .mlDSA44 (bytesOfRef zeroSign_sk.toList) = some
      ⟨List.replicate 32 0, List.replicate 32 0, List.replicate 64 0, 0, 0, 0⟩ := by
  let sk0 : PrivateKey .mlDSA44 := ⟨List.replicate 32 0, List.replicate 32 0, List.replicate 64 0, 0, 0, 0⟩
  have henc := @skEncode_equiv_aux .mlDSA44 Standards.Fips204.ML_DSA_44 rfl 0 0 0 0 0 0
    ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp [Standards.Fips204.d]⟩
  dsimp only at henc
  have hzero_vec (n : ℕ) : bytesOfRef (0 : Standards.Fips204.𝔹 n).toList = List.replicate n 0 := by
    change bytesOfRef (Vector.replicate n (0 : Standards.Byte)).toList = List.replicate n 0
    rw [Vector.toList_replicate, bytesOfRef, List.map_replicate]
    rfl
  have hsk_eq : bytesOfRef zeroSign_sk.toList = sk0.encode := by
    apply bytesToRef_injective
    rw [bytesToRef_bytesOfRef]
    change (Standards.Fips204.skEncode (P := Standards.Fips204.ML_DSA_44) 0 0 0 0 0 0 _).toList = _
    rw [← henc]
    apply congrArg bytesToRef
    apply congrArg PrivateKey.encode
    simp only [sk0, Cslib.Crypto.MLDSA.FIPS204.PrivateKey.mk.injEq]
    refine ⟨hzero_vec 32, hzero_vec 32, hzero_vec 64, ?_, ?_, ?_⟩
    · funext i j; simp only [polyOfRef_cast, Pi.zero_apply, Fin.getElem_fin, Vector.getElem_zero, Int.cast_zero]
    · funext i j; simp only [polyOfRef_cast, Pi.zero_apply, Fin.getElem_fin, Vector.getElem_zero, Int.cast_zero]
    · funext i j; simp only [polyOfRef_cast, Pi.zero_apply, Fin.getElem_fin, Vector.getElem_zero, Int.cast_zero]
  rw [hsk_eq]
  have hlog4 : (2 * 2).log2 = 2 := (Nat.log2_eq_iff (by decide)).mpr (by decide)
  exact Cslib.Crypto.MLDSA.FIPS204.decodePrivate_encode sk0
    List.length_replicate List.length_replicate List.length_replicate
    (fun _ _ => by simp only [sk0, Pi.zero_apply, ZMod.valMinAbs_zero, Params.mldsa44, hlog4]; norm_num)
    (fun _ _ => by simp only [sk0, Pi.zero_apply, ZMod.valMinAbs_zero, Params.mldsa44, hlog4]; norm_num)
    (fun _ _ => by simp only [sk0, Pi.zero_apply, ZMod.valMinAbs_zero]; norm_num)

private theorem firstAccepted_of_pos_some {stride fuel start : ℕ} (hfuel : 0 < fuel)
    {f : ℕ → Option (Option (List Byte))} {sig : List Byte}
    (h : f start = some (some sig)) :
    firstAccepted stride f fuel start = some sig := by
  cases fuel with
  | zero => omega
  | succ k => rw [Cslib.Crypto.MLDSA.FIPS204.firstAccepted_succ, h]

private theorem zeroSign_hresp (c : Poly) :
    compressedResponse (Level.params .mlDSA44) (hintLimit .mlDSA44) 0 0 0 0 0
      (Vector.ofFn c).get = some ⟨0, fun _ _ => false, (Vector.ofFn c).get⟩ := by
  have hmul0 : ∀ x : Poly, negacyclicMul x (0 : Poly) = 0 := fun x => by
    funext j; simp only [negacyclicMul, Matrix.mulVec_zero, Pi.zero_apply]
  have hfn0 : (fun (_ : Fin (Level.params .mlDSA44).ℓ) => (0 : Poly)) = 0 := rfl
  have hfn0k : (fun (_ : Fin (Level.params .mlDSA44).k) => (0 : Poly)) = 0 := rfl
  simp only [compressedResponse, Cslib.Crypto.MLDSA.tabulateRingVector_eq, Pi.zero_apply,
    hmul0, add_zero, neg_zero, hfn0, hfn0k, sub_zero]
  have h1 : ResponseShort (Level.params .mlDSA44) 0 := by
    intro i j; simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Level.params, Params.mldsa44]; norm_num
  have h2 : LowBitsShort (Level.params .mlDSA44) 0 := by
    intro i j
    have h0 : ((0 : ℤ) : ZMod (2 * (Level.params .mlDSA44).γ₂)).valMinAbs = 0 := by
      rw [Int.cast_zero, ZMod.valMinAbs_zero]
    simp only [Pi.zero_apply, lowBits, decompose, ZMod.val_zero, Nat.cast_zero]
    rw [h0]
    simp only [sub_zero, Params.mldsa44]
    norm_num
  have h3 : LowProductShort (Level.params .mlDSA44) 0 := by
    intro i j; simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Level.params, Params.mldsa44]; norm_num
  have hmh : (fun (_ : Fin (Level.params .mlDSA44).k) =>
      makeHintVec 8380417 Params.mldsa44.γ₂ (0 : Poly) (0 : Poly)) =
      fun _ _ => false := by
    funext i j
    simp only [makeHintVec, makeHint, Pi.zero_apply, add_zero, ne_eq, not_true_eq_false, decide_false]
  have h4 : hintWeight (Level.params .mlDSA44) (fun _ _ => false) ≤ hintLimit .mlDSA44 := by
    rw [zeroSign_hw0]; decide
  simp only [h1, h2, h3, hmh, h4, and_self, ↓reduceIte]

private theorem zeroSign_attempt0 (μ : List Bool) (hμ : μ.length = 512)
    (seed : List Byte) (hseed : seed.length = 64) :
    (xofsOfFips202 zeroSignFips202).attemptWithMask .mlDSA44
      ⟨List.replicate 32 0, List.replicate 32 0, List.replicate 64 0, 0, 0, 0⟩ 0 μ
      (Cslib.Crypto.MLDSA.ringVectorCoeffs
        ((xofsOfFips202 zeroSignFips202).expandMask .mlDSA44 seed 0)) =
      some (some (encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp zeroSign_sampleInBall
  simp only [Xofs.attemptWithMask, AttemptCommitment.ofMask, finishSigningAttempt,
    Cslib.Crypto.MLDSA.tabulateRingVector_eq, zeroSign_expandMask seed hseed 0,
    Cslib.Crypto.moduleSISMap_zero]
  have hdig : (xofsOfFips202 zeroSignFips202).commitmentDigest .mlDSA44
      (highBitsVec (Level.params .mlDSA44) 0) μ = List.replicate 32 0 := by
    rw [Xofs.commitmentDigest]
    exact zeroSign_read256_ne _ (zeroSign_commit_ne528 hμ _) 32
  generalize encodeSignature .mlDSA44 = enc
  rw [hdig, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, zeroSign_hresp c, Option.map_some]

private theorem zeroSign_sign_step1 (H : Xofs) (skBytes : List Byte) (sk0 : PrivateKey .mlDSA44)
    (hdec : decodePrivate .mlDSA44 skBytes = some sk0)
    (hA : H.expandA .mlDSA44 sk0.rho = some 0) :
    H.sign .mlDSA44 skBytes [] [] (fun _ => 0) =
      H.signingRetries .mlDSA44 sk0 0 (H.representativeFromTr sk0.tr (formatMessage [] []))
        (H.expandMask .mlDSA44 (H.h256.read (maskSeedInput sk0.key (fun _ => 0)
          (H.representativeFromTr sk0.tr (formatMessage [] []))) 64)) := by
  simp only [Xofs.sign, guard, List.length_nil, Nat.zero_le, ↓reduceIte, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Xofs.signInternal_eq, hdec, hA]

private theorem zeroSign_sign_step2 (μ : List Bool) (hμ : μ.length = 512)
    (seed : List Byte) (hseed : seed.length = 64) :
    (xofsOfFips202 zeroSignFips202).signingRetries .mlDSA44
      ⟨List.replicate 32 0, List.replicate 32 0, List.replicate 64 0, 0, 0, 0⟩ 0 μ
      ((xofsOfFips202 zeroSignFips202).expandMask .mlDSA44 seed) =
      some (encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩) := by
  rw [Xofs.signingRetries]
  exact firstAccepted_of_pos_some (by decide : 0 < 814) (zeroSign_attempt0 μ hμ seed hseed)

private theorem zeroSign_sign :
    (xofsOfFips202 zeroSignFips202).sign .mlDSA44 (bytesOfRef zeroSign_sk.toList) [] [] (fun _ => 0) =
      some (encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩) :=
  (zeroSign_sign_step1 _ _ _ zeroSign_decSk (zeroSign_expandA _)).trans
    (zeroSign_sign_step2 _ (Cslib.Crypto.MLDSA.FIPS204.length_representativeFromTr ..)
      _ ((xofsOfFips202 zeroSignFips202).h256.length_read ..))

private theorem zeroSign_verify :
    (xofsOfFips202 zeroSignFips202).verify .mlDSA44 (bytesOfRef zeroSign_pk.toList) [] []
      (encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩) = some true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp zeroSign_sampleInBall
  have hpk_len : (bytesOfRef zeroSign_pk.toList).length = 32 + 320 * (Level.params .mlDSA44).k := by
    simp only [length_bytesOfRef, Vector.length_toList, (paramFacts_of_eq (s := .mlDSA44) rfl).hpk_len]
  have hsig_dec : sigDecode .mlDSA44 (encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩) =
      some ⟨List.replicate 32 0, 0, fun _ _ => false⟩ :=
    Cslib.Crypto.MLDSA.FIPS204.sigDecode_encodeSignature .mlDSA44
      ⟨List.replicate 32 0, 0, fun _ _ => false⟩
      (by rw [List.length_replicate]; rfl)
      (by intro i j; simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Level.params, Params.mldsa44]; norm_num)
      (by rw [zeroSign_hw0]; decide)
  have hdig : (xofsOfFips202 zeroSignFips202).commitmentDigest .mlDSA44
      (hintedCommitment .mlDSA44 (publicKey .mlDSA44 (bytesOfRef zeroSign_pk.toList) 0)
        ⟨List.replicate 32 0, 0, fun _ _ => false⟩ c)
      ((xofsOfFips202 zeroSignFips202).messageRepresentative (bytesOfRef zeroSign_pk.toList) (formatMessage [] [])) =
      List.replicate 32 0 := by
    rw [Xofs.commitmentDigest]
    exact zeroSign_read256_ne _
      (zeroSign_commit_ne528 (Cslib.Crypto.MLDSA.FIPS204.length_messageRepresentative ..) _) 32
  simp only [Xofs.verify, Xofs.verifyWithExpansion, guard, List.length_nil, Nat.zero_le,
    ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Xofs.verifyInternalWith,
    hpk_len, bne_self_eq_false, Bool.false_eq_true, hsig_dec, zeroSign_expandA, hc,
    Xofs.check, hdig, decide_true, Bool.and_true, Option.some.injEq]
  exact decide_eq_true (by intro i j; simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Level.params, Params.mldsa44]; norm_num)

/-- Non-vacuity witness 3: `sign_external_equiv`, `sign_internal_equiv`, `verify_external_equiv`,
and `verify_internal_equiv` (with `b = true`) are all simultaneously non-vacuous. -/
example :
    ∃ (F : Standards.Fips202.Functions) (H : Xofs)
      (pk : @Standards.Fips204.PublicKey Standards.Fips204.ML_DSA_44)
      (sk : @Standards.Fips204.PrivateKey Standards.Fips204.ML_DSA_44) (sig : List Byte),
      @ShakeEquiv H F ∧
      H.sign .mlDSA44 (bytesOfRef sk.toList) [] [] (fun _ => 0) = some sig ∧
      H.verify .mlDSA44 (bytesOfRef pk.toList) [] [] sig = some true :=
  ⟨zeroSignFips202, xofsOfFips202 zeroSignFips202, zeroSign_pk, zeroSign_sk,
   encodeSignature .mlDSA44 ⟨List.replicate 32 0, 0, fun _ _ => false⟩,
   shakeEquiv_xofsOfFips202 zeroSignFips202, zeroSign_sign, zeroSign_verify⟩

end SpecEquiv.Fips204Mldsa
