/-
Copyright (c) 2026 CslibFrontier Contributors.
Reference specifications in `Standards.*`:
  Copyright (c) 2026 Anthropic PBC (MIT OR CC0-1.0, commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import Standards.Fips203
import Standards.Fips203.Lemmas
import Standards.Fips203.Requirements
import SpecEquiv.Fips203Mlkem.Expose
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
import CslibFrontier.Crypto.Computational.SIS.MLKEM.SeedExpansion
import CslibFrontier.Crypto.Protocols.KEM.MLKEM
import CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding
import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMAdapter
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Specification Equivalence: FIPS 203 (ML-KEM)

This module proves formal equivalence between `CslibFrontier`'s ML-KEM specifications
(`Cslib.Crypto.MLKEM.*`, `Cslib.Crypto.Protocols.MLKEMTransform.*`,
`Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.*`) and the normative reference
specification `Standards.Fips203` (NIST FIPS 203, August 2024).

It also proves a concrete counterexample witnessing the wire-level NTT-domain omission
in `EncapsKey.toPublicKey` (`ByteEncoding.lean`) and `mlkemKeyGenInternal`
(`MLKEMAdapter.lean`).
-/

namespace SpecEquiv.Fips203Mlkem

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
open Standards Standards.Fips203 Polynomial
open scoped Polynomial

/-! ## Representation Bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToStd (b : Cslib.Crypto.Byte) : Standards.Byte := BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def byteFromStd (b : Standards.Byte) : Cslib.Crypto.Byte := b.toFin

@[simp] theorem byteFromStd_byteToStd (b : Cslib.Crypto.Byte) :
    byteFromStd (byteToStd b) = b := by
  simp [byteFromStd, byteToStd]

@[simp] theorem byteToStd_byteFromStd (b : Standards.Byte) :
    byteToStd (byteFromStd b) = b := by
  simp [byteFromStd, byteToStd]

@[simp] theorem toNat_byteToStd (b : Cslib.Crypto.Byte) : (byteToStd b).toNat = b.val := by
  simp [byteToStd]

@[simp] theorem val_byteFromStd (b : Standards.Byte) : (byteFromStd b).val = b.toNat := by
  simp [byteFromStd]

/-- Convert `Cslib.Crypto.FixedBytes ℓ` to `Standards.Fips203.𝔹 ℓ`. -/
def fixedBytesToVec {ℓ : ℕ} (B : FixedBytes ℓ) : 𝔹 ℓ :=
  Vector.ofFn fun i => byteToStd (B i)

/-- Convert `Standards.Fips203.𝔹 ℓ` to `Cslib.Crypto.FixedBytes ℓ`. -/
def vecToFixedBytes {ℓ : ℕ} (B : 𝔹 ℓ) : FixedBytes ℓ :=
  fun i => byteFromStd B[i]

@[simp] theorem vecToFixedBytes_fixedBytesToVec {ℓ : ℕ} (B : FixedBytes ℓ) :
    vecToFixedBytes (fixedBytesToVec B) = B := by
  funext i
  simp [vecToFixedBytes, fixedBytesToVec]

@[simp] theorem fixedBytesToVec_vecToFixedBytes {ℓ : ℕ} (B : 𝔹 ℓ) :
    fixedBytesToVec (vecToFixedBytes B) = B := by
  ext1 i hi
  simp [vecToFixedBytes, fixedBytesToVec]

@[simp] theorem getElem_fixedBytesToVec {ℓ : ℕ} (B : FixedBytes ℓ) (i : ℕ) (hi : i < ℓ) :
    (fixedBytesToVec B)[i] = byteToStd (B ⟨i, hi⟩) := by
  simp [fixedBytesToVec]

/-- Convert a wire `List Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def bytesToStd (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map byteToStd

/-- Convert `Standards.Bytes` to a wire `List Cslib.Crypto.Byte`. -/
def bytesFromStd (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map byteFromStd

@[simp] theorem bytesFromStd_bytesToStd (bs : List Cslib.Crypto.Byte) :
    bytesFromStd (bytesToStd bs) = bs := by
  simp [bytesFromStd, bytesToStd, Function.comp_def]

@[simp] theorem bytesToStd_bytesFromStd (bs : Standards.Bytes) :
    bytesToStd (bytesFromStd bs) = bs := by
  simp [bytesFromStd, bytesToStd, Function.comp_def]

@[simp] theorem length_bytesToStd (bs : List Cslib.Crypto.Byte) :
    (bytesToStd bs).length = bs.length := by
  simp [bytesToStd]

@[simp] theorem bytesToStd_toList {ℓ : ℕ} (B : FixedBytes ℓ) :
    bytesToStd B.toList = (fixedBytesToVec B).toList := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [bytesToStd, FixedBytes.toList, fixedBytesToVec]

/-- Convert `ZMod m` (`NeZero m`) to `Standards.Fips203.Z m` (`Fin m`). -/
def zmodToZ {m : ℕ} [NeZero m] (x : ZMod m) : Z m :=
  ⟨x.val, ZMod.val_lt x⟩

/-- Convert `Standards.Fips203.Z m` (`Fin m`) to `ZMod m`. -/
def zToZMod {m : ℕ} (x : Z m) : ZMod m := (x.val : ZMod m)

@[simp] theorem val_zmodToZ {m : ℕ} [NeZero m] (x : ZMod m) : (zmodToZ x).val = x.val := rfl

@[simp] theorem zToZMod_zmodToZ {m : ℕ} [NeZero m] (x : ZMod m) :
    zToZMod (zmodToZ x) = x :=
  ZMod.natCast_zmod_val x

@[simp] theorem zmodToZ_zToZMod {m : ℕ} [NeZero m] (x : Z m) :
    zmodToZ (zToZMod x) = x := by
  ext
  simp [zmodToZ, zToZMod, ZMod.val_natCast_of_lt x.isLt]

/-- Convert a coefficient-form polynomial `Fin 256 → ZMod 3329` to `Standards.Fips203.Rq`. -/
def polyToRq (f : Fin 256 → ZMod 3329) : Rq :=
  Vector.ofFn fun i => zmodToZ (f i)

/-- Convert `Standards.Fips203.Rq` to a coefficient-form polynomial `Fin 256 → ZMod 3329`. -/
def rqToPoly (f : Rq) : Fin 256 → ZMod 3329 :=
  fun i => zToZMod f[i]

@[simp] theorem rqToPoly_polyToRq (f : Fin 256 → ZMod 3329) :
    rqToPoly (polyToRq f) = f := by
  funext i
  simp [rqToPoly, polyToRq]

@[simp] theorem polyToRq_rqToPoly (f : Rq) :
    polyToRq (rqToPoly f) = f := by
  ext1 i hi
  simp [rqToPoly, polyToRq]

private theorem zToZMod_q_add (x y : Z q) : zToZMod (x + y) = zToZMod x + zToZMod y := by
  simp only [zToZMod, Fin.val_add]
  rw [ZMod.natCast_mod, Nat.cast_add]

private theorem zToZMod_q_sub (x y : Z q) : zToZMod (x - y) = zToZMod x - zToZMod y := by
  have hx : x.val < q := x.isLt
  have hy : y.val < q := y.isLt
  simp only [zToZMod, Fin.val_sub]
  rw [ZMod.natCast_mod]
  have h1 : ((q - y.val + x.val : ℕ) : ZMod q) = ((q : ZMod q) - (y.val : ZMod q)) + (x.val : ZMod q) := by
    rw [Nat.cast_add, Nat.cast_sub hy.le]
  rw [h1, ZMod.natCast_self, zero_sub]
  ring

private theorem zToZMod_q_mul (x y : Z q) : zToZMod (x * y) = zToZMod x * zToZMod y := by
  simp only [zToZMod, Fin.val_mul]
  rw [ZMod.natCast_mod, Nat.cast_mul]

private theorem zToZMod_q_mod (a : ℤ) : zToZMod (a mod q) = (a : ZMod q) := by
  rw [zToZMod, val_mod, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ZMod.intCast_mod]

@[simp] theorem rqToPoly_add (f g : Rq) : rqToPoly (f + g) = rqToPoly f + rqToPoly g := by
  funext i
  simp only [rqToPoly, Pi.add_apply, Fin.getElem_fin, Vector.getElem_add]
  exact zToZMod_q_add f[i] g[i]

@[simp] theorem rqToPoly_sub (f g : Rq) : rqToPoly (f - g) = rqToPoly f - rqToPoly g := by
  funext i
  simp only [rqToPoly, Pi.sub_apply, Fin.getElem_fin, Vector.getElem_sub]
  exact zToZMod_q_sub f[i] g[i]

@[simp] theorem rqToPoly_zero : rqToPoly 0 = 0 := by
  funext i
  simp [rqToPoly, zToZMod]

/-! ## Section 0: Parameter Sets (FIPS 203 Section 8, Table 2) -/

/-- Map a standard `Cslib.Crypto.MLKEM.Params` to the corresponding `Standards.Fips203.ParameterSet`. -/
@[instance_reducible]
def stdParam (P : Params) (_h : P.IsStandard) : ParameterSet :=
  if P = mlkem512 then ML_KEM_512
  else if P = mlkem768 then ML_KEM_768
  else ML_KEM_1024

/-- Every standard parameter record in `CslibFrontier` matches the corresponding FIPS 203 Table 2
parameter set in every field (`n = 256`, `q = 3329`, `k`, `η₁`, `η₂`, `du`, `dv`) and satisfies
`Standards.Fips203.PermittedParameterSet`. -/
theorem params_standard_equiv (P : Params) (h : P.IsStandard) :
    let sp := stdParam P h
    P.n = Standards.Fips203.n ∧
    P.q = Standards.Fips203.q ∧
    P.k = sp.k ∧
    P.η₁ = sp.η₁ ∧
    P.η₂ = sp.η₂ ∧
    P.du = sp.du ∧
    P.dv = sp.dv ∧
    PermittedParameterSet sp := by
  rcases h with rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr rfl)⟩

/-- Converse correspondence: every `Standards.Fips203.PermittedParameterSet` arises from a unique
standard `Cslib.Crypto.MLKEM.Params`. -/
theorem permittedParameterSet_equiv (sp : ParameterSet) (h : PermittedParameterSet sp) :
    ∃ (P : Params) (hP : P.IsStandard), stdParam P hP = sp := by
  rcases h with rfl | rfl | rfl
  · exact ⟨mlkem512, Or.inl rfl, rfl⟩
  · exact ⟨mlkem768, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨mlkem1024, Or.inr (Or.inr rfl), rfl⟩

/-! ## Section 1: Compression & Decompression (FIPS 203 Section 4.2.1, Eqs. 4.7–4.8) -/

private theorem stdRound_div (a b : ℕ) (hb : 0 < b) :
    Standards.Fips203.round ((a : ℚ) / b) = ((2 * a + b) / (2 * b) : ℕ) := by
  have h : ((a : ℚ) / b + 1 / 2) = ((2 * a + b : ℕ) : ℚ) / ((2 * b : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [Standards.Fips203.round, h]
  exact Rat.floor_natCast_div_natCast ..

private theorem val_stdCompress (d : ℕ) (x : Z q) :
    (Standards.Fips203.Compress d x).val = (2 * (2 ^ d * x.val) + q) / (2 * q) % 2 ^ d := by
  have h : ((2 ^ d : ℚ) / q * x.val) = ((2 ^ d * x.val : ℕ) : ℚ) / (q : ℕ) := by
    push_cast
    ring
  rw [Standards.Fips203.Compress, val_mod, h, stdRound_div _ _ (by decide),
    ← Int.natCast_emod, Int.toNat_natCast]

private theorem val_stdDecompress (d : ℕ) (y : Z (2 ^ d)) :
    (Standards.Fips203.Decompress d y).val = (2 * (q * y.val) + 2 ^ d) / (2 * 2 ^ d) % q := by
  have h : ((q : ℚ) / 2 ^ d * y.val) = ((q * y.val : ℕ) : ℚ) / (2 ^ d : ℕ) := by
    push_cast
    ring
  rw [Standards.Fips203.Decompress, val_mod, h, stdRound_div _ _ (Nat.two_pow_pos d),
    ← Int.natCast_emod, Int.toNat_natCast]

/-- Exact unconditional equivalence of `Compress_d` (FIPS 203 Equation 4.7) for every width `d`
and every residue `x ∈ ℤ_q`. -/
theorem compress_equiv (d : ℕ) (x : ZMod 3329) :
    zmodToZ (Cslib.Crypto.MLKEM.compress 3329 d x) =
      Standards.Fips203.Compress d (zmodToZ x) := by
  ext
  rw [val_zmodToZ, val_stdCompress, Cslib.Crypto.MLKEM.compress, ZMod.val_natCast, roundDiv]
  rfl

/-- Exact unconditional equivalence of `Decompress_d` (FIPS 203 Equation 4.8) for every width `d`
and every `d`-bit residue `y ∈ ℤ_{2^d}`. -/
theorem decompress_equiv (d : ℕ) (y : ZMod (2 ^ d)) :
    zmodToZ (Cslib.Crypto.MLKEM.decompress 3329 d y) =
      Standards.Fips203.Decompress d (zmodToZ y) := by
  ext
  rw [val_zmodToZ, val_stdDecompress, Cslib.Crypto.MLKEM.decompress, ZMod.val_natCast, roundDiv]
  rfl

/-- Polynomial-level equivalence of `compressPoly` and `Vector.map (Compress d)`. -/
theorem compressPoly_equiv (d : ℕ) (f : Fin 256 → ZMod 3329) :
    Vector.ofFn (fun i => zmodToZ (compressPoly 3329 d f i)) =
      (polyToRq f).map (Standards.Fips203.Compress d) := by
  ext1 i hi
  simp [polyToRq, compress_equiv]

/-- Polynomial-level equivalence of `decompressPoly` and `Vector.map (Decompress d)`. -/
theorem decompressPoly_equiv (d : ℕ) (f : Fin 256 → ZMod (2 ^ d)) :
    polyToRq (decompressPoly 3329 d f) =
      (Vector.ofFn fun i => zmodToZ (f i)).map (Standards.Fips203.Decompress d) := by
  ext1 i hi
  simp [polyToRq, decompress_equiv]

/-- Native residue-list `compressResidues` agrees with `Standards.Fips203.Compress`. -/
theorem compressResidues_equiv (d : ℕ) (f : Fin 256 → ZMod 3329) :
    compressResidues 3329 d (polyResidues f) =
      ((polyToRq f).map (Standards.Fips203.Compress d)).toList.map Fin.val := by
  rw [compressResidues_polyResidues, ← compressPoly_equiv]
  refine List.ext_getElem (by simp only [polyResidues, List.length_ofFn, List.length_map,
    Vector.length_toList]) fun i h1 h2 => ?_
  simp only [polyResidues, List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
    Vector.getElem_ofFn, val_zmodToZ]

/-- Native residue-list `decompressResidues` agrees with `Standards.Fips203.Decompress`. -/
theorem decompressResidues_equiv (d : ℕ) (f : Fin 256 → ZMod (2 ^ d)) :
    decompressResidues 3329 d (polyResidues f) =
      ((Vector.ofFn fun i => zmodToZ (f i)).map (Standards.Fips203.Decompress d)).toList.map Fin.val := by
  rw [decompressResidues_polyResidues, ← decompressPoly_equiv]
  refine List.ext_getElem (by simp only [polyResidues, List.length_ofFn, List.length_map,
    Vector.length_toList]) fun i h1 h2 => ?_
  simp only [polyResidues, polyToRq, List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
    Vector.getElem_ofFn, val_zmodToZ]

/-! ## Section 2: Bit/Byte Conversion & `ByteEncode` / `ByteDecode` (Algorithms 3–6) -/

/-- Exact equivalence between `Keccak.bytesToBitsLE` and `Standards.Fips203.BytesToBits`
(FIPS 203 Algorithm 4). -/
theorem bytesToBits_equiv {ℓ : ℕ} (B : 𝔹 ℓ) :
    Keccak.bytesToBitsLE (vecToFixedBytes B).toList = (BytesToBits B).toList := by
  refine List.ext_getElem (by rw [Keccak.length_bytesToBitsLE, FixedBytes.length_toList]; simp)
    fun t h1 h2 => ?_
  have ht : t < 8 * ℓ := by simpa using h2
  have hdiv : t / 8 < ℓ := by omega
  have hmod : t % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Vector.getElem_toList, getElem_BytesToBits]
  have hrow := BitString.listRow_flatMap_append (width := 8) Keccak.byteBitsLE
    (vecToFixedBytes B).toList
    (fun _ _ => by simp [Keccak.byteBitsLE]) [] (t / 8)
    (by rw [FixedBytes.length_toList]; exact hdiv)
  have hget := congrArg (fun l => l.getD (t % 8) false) hrow
  rw [List.append_nil, BitString.getD_listRow hmod] at hget
  have hidx : t / 8 * 8 + t % 8 = t := by omega
  have h1' : t < (List.flatMap Keccak.byteBitsLE (vecToFixedBytes B).toList).length := h1
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1', Option.getD_some] at hget
  change (List.flatMap Keccak.byteBitsLE (vecToFixedBytes B).toList)[t]'h1' = _
  rw [hget]
  simp only [FixedBytes.toList, List.getElem_ofFn, Keccak.byteBitsLE, vecToFixedBytes,
    Fin.getElem_fin, BitString.lowBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmod]
  simp only [Option.map_some, Option.getD_some, val_byteFromStd, BitVec.testBit_toNat]
  exact BitVec.getLsbD_eq_getElem hmod

/-- Exact equivalence between `CodecWidth`/`codecModulus` and `Standards.Fips203.Modulus`. -/
theorem codecWidth_modulus (d : CodecWidth) : Modulus d.val (codecModulus d) := by
  refine ⟨?_⟩
  have hpos := d.pos
  have hle := d.le_twelve
  by_cases h12 : d.val = 12
  · exact Or.inr ⟨h12, by simp [codecModulus, h12, q]⟩
  · exact Or.inl ⟨hpos, by omega, by simp [codecModulus, h12]⟩

/-- Exact equivalence between `Cslib.Crypto.MLKEM.rawCoefficient` and
`Standards.Fips203.segment` for every width `1 ≤ d ≤ 12`. -/
theorem rawCoefficient_equiv (d : CodecWidth) (B : EncodedBytes d) (i : Fin 256) :
    rawCoefficient d B i = Standards.Fips203.segment d.val (fixedBytesToVec B) i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [rawCoefficient, BitString.readPackedField, Standards.Fips203.segment, testBit_sum]
  by_cases hj : j < d.val
  · have ha : i.val * d.val + j < (32 * d.val) * 8 := by
      have := Nat.mul_le_mul_right d.val (show i.val + 1 ≤ 256 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [Nat.testBit_ofBits_lt _ _ hj]
    simp only [hj, ↓reduceDIte]
    rw [BitString.readPackedBit_eq_word _ ha,
      getElem_BytesToBits, getElem_fixedBytesToVec, ← BitVec.getLsbD_eq_getElem,
      ← BitVec.testBit_toNat, toNat_byteToStd]
  · rw [Nat.testBit_ofBits_ge _ _ (by omega)]
    simp only [hj, ↓reduceDIte]

/-- Exact coefficient-by-coefficient equivalence of `ByteDecode_d` (FIPS 203 Algorithm 6) for all
widths `1 ≤ d ≤ 12`, including non-canonical width-12 modular reduction modulo `q = 3329`. -/
theorem byteDecode_equiv (d : CodecWidth) (B : EncodedBytes d) :
    haveI : Modulus d.val (codecModulus d) := codecWidth_modulus d
    Vector.ofFn (fun i => zmodToZ (byteDecode d B i)) =
      ByteDecode d.val (fixedBytesToVec B) := by
  have : Modulus d.val (codecModulus d) := codecWidth_modulus d
  ext1 i hi
  ext
  rw [Vector.getElem_ofFn, val_zmodToZ, byteDecode, ZMod.val_natCast,
    val_ByteDecode, rawCoefficient_equiv]

/-- Exact byte-by-byte equivalence of `ByteEncode_d` (FIPS 203 Algorithm 5) for all widths
`1 ≤ d ≤ 12`. -/
theorem byteEncode_equiv (d : CodecWidth) (F : Coefficients d) :
    haveI : Modulus d.val (codecModulus d) := codecWidth_modulus d
    fixedBytesToVec (byteEncode d F) =
      ByteEncode d.val (Vector.ofFn fun i => zmodToZ (F i)) := by
  have : Modulus d.val (codecModulus d) := codecWidth_modulus d
  have hbits : BytesToBits (fixedBytesToVec (byteEncode d F)) =
      BytesToBits (ByteEncode d.val (Vector.ofFn fun i => zmodToZ (F i))) := by
    ext t ht
    have hd : 0 < d.val := d.pos
    have hdiv : t / d.val < 256 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have hmod : t % d.val < d.val := Nat.mod_lt _ hd
    have hrecon : t / d.val * d.val + t % d.val = t := by
      simpa [Nat.mul_comm] using Nat.div_add_mod t d.val
    have hrhs := getElem_ByteEncode (d := d.val) (m := codecModulus d)
      (Vector.ofFn fun i => zmodToZ (F i)) (t / d.val) (t % d.val) hdiv hmod
    rw [getElem_BytesToBits, getElem_fixedBytesToVec, ← BitVec.getLsbD_eq_getElem,
      ← BitVec.testBit_toNat, toNat_byteToStd]
    have h8 : t % 8 < 8 := Nat.mod_lt _ (by decide)
    have ht8 : t / 8 * 8 + t % 8 = t := by omega
    simp only [byteEncode, BitString.packWords, Nat.testBit_ofBits_lt _ _ h8, ht8,
      Nat.mod_eq_of_lt hdiv]
    have hgetEq : (BytesToBits (ByteEncode d.val (Vector.ofFn fun i => zmodToZ (F i))))[t] =
        (BytesToBits (ByteEncode d.val (Vector.ofFn fun i => zmodToZ (F i))))[t / d.val * d.val + t % d.val]'(by
          omega) := by
      congr 1; exact hrecon.symm
    rw [hgetEq, hrhs]
    simp only [Vector.getElem_ofFn, val_zmodToZ]
  have := congrArg BitsToBytes hbits
  rwa [BitsToBytes_BytesToBits, BitsToBytes_BytesToBits] at this

/-- Exact byte-by-byte equivalence of `byteEncodeVector` and `Standards.Fips203.ByteEncode.vec`
(FIPS 203 Section 2.4.8). -/
theorem byteEncodeVector_equiv (d : CodecWidth) (k : ℕ) (F : Fin k → Coefficients d) :
    haveI : Modulus d.val (codecModulus d) := codecWidth_modulus d
    (fixedBytesToVec (byteEncodeVector d k F)).cast (Nat.mul_comm k (32 * d.val)) =
      ByteEncode.vec d.val (Vector.ofFn fun j => Vector.ofFn fun i => zmodToZ (F j i)) := by
  have : Modulus d.val (codecModulus d) := codecWidth_modulus d
  have hpos : 0 < 32 * d.val := by have := d.pos; omega
  ext1 r hr
  have hr' : r < k * (32 * d.val) := by rw [Nat.mul_comm]; exact hr
  have hj : r / (32 * d.val) < k := (Nat.div_lt_iff_lt_mul hpos).mpr hr'
  have hmod : r % (32 * d.val) < 32 * d.val := Nat.mod_lt _ hpos
  have hslice := slice_ByteEncode_vec (d := d.val) (m := codecModulus d)
    (Vector.ofFn fun j : Fin k => Vector.ofFn fun i : Fin 256 => zmodToZ (F j i))
    (r / (32 * d.val)) hj ⟨rfl, Nat.mul_le_mul_left _ hj⟩
  have hget := congrArg (fun v => v[r % (32 * d.val)]'hmod) hslice
  simp only [getElem_slice, Nat.div_add_mod, Vector.getElem_ofFn] at hget
  have hbe := congrArg (fun v => v[r % (32 * d.val)]'hmod)
    (byteEncode_equiv d (F ⟨r / (32 * d.val), hj⟩))
  rw [hget, ← hbe, getElem_fixedBytesToVec]
  simp only [Vector.getElem_cast, getElem_fixedBytesToVec, byteEncodeVector,
    finProdFinEquiv_symm_apply]
  congr 1

private theorem val_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = j.val + n * i.val := rfl

/-- Exact equivalence of `byteDecodeVector` and `Standards.Fips203.ByteDecode.vec`
(FIPS 203 Section 2.4.8). -/
theorem byteDecodeVector_equiv (d : CodecWidth) (k : ℕ) (B : FixedBytes (k * (32 * d.val))) :
    haveI : Modulus d.val (codecModulus d) := codecWidth_modulus d
    Vector.ofFn (fun j => Vector.ofFn fun i => zmodToZ (byteDecodeVector d k B j i)) =
      ByteDecode.vec d.val ((fixedBytesToVec B).cast (Nat.mul_comm k (32 * d.val))) := by
  have : Modulus d.val (codecModulus d) := codecWidth_modulus d
  ext1 j hj
  simp only [Vector.getElem_ofFn, ByteDecode.vec, byteDecodeVector]
  rw [byteDecode_equiv]
  congr 1
  ext1 r hr
  simp only [getElem_fixedBytesToVec, getElem_slice, Vector.getElem_cast]
  refine congrArg byteToStd (congrArg B (Fin.ext ?_))
  rw [val_finProdFinEquiv]
  dsimp only
  ring

/-- Equivalence of `IsCanonical width12` with FIPS 203 Equation 7.1 (`ByteEncode_12 ∘ ByteDecode_12 = id`). -/
theorem isCanonical_width12_equiv (B : EncodedBytes width12) :
    IsCanonical width12 B ↔
      ByteEncode 12 (ByteDecode 12 (fixedBytesToVec B)) = fixedBytesToVec B := by
  rw [isCanonical_width12_iff]
  have hiff := ByteEncode_ByteDecode_iff (d := 12) (m := q) (fixedBytesToVec (B : FixedBytes (32 * 12)))
  refine Iff.trans (forall_congr' fun i => ?_) hiff.symm
  rw [rawCoefficient_equiv]
  rfl

/-- Equivalence of `seed32ToMsgBits` with FIPS 203 `ByteDecode 1` (Algorithm 14, step 20). -/
theorem seed32ToMsgBits_equiv {P : Params} (h : P.IsStandard) (m : 𝔹 32) (i : Fin 256) :
    seed32ToMsgBits h (vecToFixedBytes m) (i.cast h.bounds.1.symm) =
      decide ((ByteDecode 1 m)[i].val = 1) := by
  have h1 := bytesToBits_equiv m
  simp only [seed32ToMsgBits, Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
    id_eq, Keccak.fixedBytesEquivBitsLE, Equiv.coe_fn_mk, BitString.ofList, h1]
  have hi : i.val < (BytesToBits m).toList.length := by simp [i.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    Vector.getElem_toList, getElem_BytesToBits]
  rw [Fin.getElem_fin, val_ByteDecode (d := 1) (m := 2 ^ 1) m i.val i.isLt]
  have hseg : Standards.Fips203.segment 1 m i = (m[i.val / 8]'(by omega))[i.val % 8].toNat := by
    rw [Standards.Fips203.segment, sum_succ, Standards.sum]
    simp only [List.finRange_zero, List.map_nil, List.sum_nil, add_zero, Fin.val_zero,
      Nat.mul_one, pow_zero]
    rw [getElem_BytesToBits]
  rw [hseg]
  cases (m[i.val / 8]'(by omega))[i.val % 8] <;> rfl

/-- Equivalence of `messagePoly P (seed32ToMsgBits h m)` with FIPS 203 Algorithm 14 step 20
`μ = (ByteDecode 1 m).map (Decompress 1)`. -/
theorem messagePoly_equiv {P : Params} (h : P.IsStandard) (m : 𝔹 32) :
    Vector.ofFn (fun i : Fin 256 =>
        ⟨(messagePoly P (seed32ToMsgBits h (vecToFixedBytes m)) (i.cast h.bounds.1.symm)).val,
          by have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
             exact lt_of_lt_of_eq (ZMod.val_lt _) h.bounds.2.1⟩) =
      (ByteDecode 1 m).map (Decompress 1) := by
  have hbit := seed32ToMsgBits_equiv h m
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl <;>
  · ext1 i hi
    simp only [Vector.getElem_ofFn, Vector.getElem_map, messagePoly, decompressPoly_apply]
    apply Fin.ext
    dsimp only
    have hbi := hbit ⟨i, hi⟩
    have hcomp := congrArg Fin.val (decompress_equiv 1
      (if seed32ToMsgBits h (vecToFixedBytes m) ((⟨i, hi⟩ : Fin 256).cast h.bounds.1.symm) then
        (1 : ZMod (2 ^ 1)) else 0))
    rw [val_zmodToZ] at hcomp
    have harg : zmodToZ (if seed32ToMsgBits h (vecToFixedBytes m) ((⟨i, hi⟩ : Fin 256).cast h.bounds.1.symm)
          then (1 : ZMod (2 ^ 1)) else 0) = (ByteDecode 1 m)[i] := by
      apply Fin.ext
      rw [val_zmodToZ, hbi, Fin.getElem_fin]
      set x : ℕ := (ByteDecode 1 m)[i].val
      have hx : x < 2 := (ByteDecode 1 m)[i].isLt
      interval_cases x <;> decide
    rw [harg] at hcomp
    exact hcomp

/-- Equivalence of `msgBitsToSeed32` with FIPS 203 `ByteEncode 1` (Algorithm 15, step 7). -/
theorem msgBitsToSeed32_equiv {P : Params} (h : P.IsStandard) (m : Fin P.n → Bool) :
    fixedBytesToVec (msgBitsToSeed32 h m) =
      ByteEncode 1 (Vector.ofFn fun i : Fin 256 =>
        if m (i.cast h.bounds.1.symm) then (1 : Z (2 ^ 1)) else 0) := by
  have hbits : BytesToBits (fixedBytesToVec (msgBitsToSeed32 h m)) =
      BytesToBits (ByteEncode 1 (Vector.ofFn fun i : Fin 256 =>
        if m (i.cast h.bounds.1.symm) then (1 : Z (2 ^ 1)) else 0)) := by
    ext t ht
    have h1 := bytesToBits_equiv (fixedBytesToVec (msgBitsToSeed32 h m))
    rw [vecToFixedBytes_fixedBytesToVec] at h1
    have h4 : (BytesToBits (fixedBytesToVec (msgBitsToSeed32 h m))).toList =
        List.ofFn (Keccak.fixedBytesEquivBitsLE 32 (msgBitsToSeed32 h m)) :=
      h1.symm.trans (Keccak.ofFn_fixedBytesEquivBitsLE _).symm
    have h2 : (BytesToBits (fixedBytesToVec (msgBitsToSeed32 h m)))[t] =
        (List.ofFn (Keccak.fixedBytesEquivBitsLE 32 (msgBitsToSeed32 h m)))[t]'(by
          rw [List.length_ofFn]; exact ht) := by
      have h3 : (BytesToBits (fixedBytesToVec (msgBitsToSeed32 h m)))[t] =
          (BytesToBits (fixedBytesToVec (msgBitsToSeed32 h m))).toList[t]'(by
            rw [Vector.length_toList]; exact ht) := (Vector.getElem_toList _).symm
      rw [h3]
      simp only [h4]
    rw [h2, List.getElem_ofFn]
    simp only [msgBitsToSeed32, Equiv.apply_symm_apply, Function.comp_apply, finCongr_symm,
      finCongr_apply]
    have hrhs := getElem_ByteEncode (d := 1) (m := 2 ^ 1)
      (Vector.ofFn fun i : Fin 256 =>
        if m (i.cast h.bounds.1.symm) then (1 : Z (2 ^ 1)) else 0) t 0 (by omega) (by decide)
    simp only [Nat.mul_one, Nat.add_zero] at hrhs
    rw [hrhs, Vector.getElem_ofFn]
    change m (Fin.cast h.bounds.1.symm ⟨t, ht⟩) = _
    cases m (Fin.cast h.bounds.1.symm ⟨t, ht⟩) <;> simp
  have := congrArg BitsToBytes hbits
  rwa [BitsToBytes_BytesToBits, BitsToBytes_BytesToBits] at this

/-! ## Section 3: Encapsulation-Key & Ciphertext Validation Checks (Sections 7.2–7.3) -/

/-- Exact equivalence of `checkEncapsKeyBytes` (`ByteEncoding.lean`) with FIPS 203 Section 7.2
`EncapsulationKeyCheck` (type check + Equation 7.1 modulus check) for ML-KEM-512, 768, and 1024. -/
theorem encapsulationKeyCheck_equiv {P : Params} (h : P.IsStandard)
    (bytes : List Cslib.Crypto.Byte) :
    letI : ParameterSet := stdParam P h
    checkEncapsKeyBytes h bytes = true ↔
      (EncapsulationKeyCheck (bytesToStd bytes)).isSome := by
  let _ : ParameterSet := stdParam P h
  have hp := params_standard_equiv P h
  have hlenEq : ekByteLength P h = 384 * k + 32 := by
    rw [ekByteLength_eq_fips, hp.2.2.1]
  rw [checkEncapsKeyBytes_eq_true_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨ek, rfl⟩
    set B : EncapsKeyBytes P h := byteEncodeEncapsKeyFixed h ek
    let stdEk : 𝔹 (384 * k + 32) := (fixedBytesToVec B).cast hlenEq
    refine ⟨stdEk, (EncapsulationKeyCheck_eq_some _ stdEk).mpr ⟨?_, ?_⟩⟩
    · simp only [encodeEncapsKeyBytes, bytesToStd_toList, stdEk, Vector.toList_cast, B]
    · intro j i
      have hval := (isValidEncapsKeyFixed_iff_raw_lt h B).mp
        (byteEncodeEncapsKeyFixed_isValid h ek) ⟨j.val, by rw [hp.2.2.1]; exact j.isLt⟩ i
      rw [rawCoefficient_equiv] at hval
      have hsegEq : ∀ (B' : EncapsKeyBytes P h),
          Standards.Fips203.segment 12 (slice ((fixedBytesToVec B').cast hlenEq)
              (384 * j.val) (384 * (j.val + 1)) (piece_le j)) i =
            Standards.Fips203.segment width12.val (fixedBytesToVec (ekPolySlice h B'
              ⟨j.val, by rw [hp.2.2.1]; exact j.isLt⟩)) i := by
        intro B'
        simp only [Standards.Fips203.segment, Standards.sum]
        refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
        rw [getElem_BytesToBits, getElem_BytesToBits, getElem_slice, Vector.getElem_cast,
          getElem_fixedBytesToVec, getElem_fixedBytesToVec]
        have hi := i.isLt
        have hb := b.isLt
        have hfin : (⟨384 * j.val + (i.val * 12 + b.val) / 8, by omega⟩ : Fin (ekByteLength P h)) =
            Fin.castAdd 32 (finProdFinEquiv (⟨j.val, by rw [hp.2.2.1]; exact j.isLt⟩,
              ⟨(i.val * 12 + b.val) / 8, by change _ < 32 * 12; omega⟩)) := by
          apply Fin.ext
          rw [Fin.val_castAdd, val_finProdFinEquiv]
          change 384 * j.val + (i.val * 12 + b.val) / 8 = (i.val * 12 + b.val) / 8 + 32 * 12 * j.val
          ring
        dsimp only [ekPolySlice]
        exact congrArg (fun idx =>
          ((byteToStd (B' idx))[(i.val * 12 + b.val) % 8]'(Nat.mod_lt _ (by decide))).toNat * 2 ^ b.val)
          hfin
      rw [hsegEq B]
      exact hval
  · rintro ⟨stdEk, hchk⟩
    obtain ⟨hbytes, hseg⟩ := (EncapsulationKeyCheck_eq_some _ stdEk).mp hchk
    have hlen : bytes.length = ekByteLength P h := by
      have := congrArg List.length hbytes
      simp only [length_bytesToStd, Vector.length_toList] at this
      omega
    have hw12 : width12.val = 12 := rfl
    have hkP : P.k = k := hp.2.2.1
    have hraw : ∀ (i : Fin P.k) (j : Fin 256),
        rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bytes hlen) i) j < 3329 := by
      intro i j
      rw [rawCoefficient_equiv]
      have hsi := hseg ⟨i.val, by rw [← hkP]; exact i.isLt⟩ j
      refine Eq.trans_lt ?_ hsi
      refine congrArg (fun v => Standards.Fips203.segment 12 v j) ?_
      ext1 r hr
      have hr384 : r < 384 := by omega
      have hiK : i.val < k := by have := i.isLt; omega
      simp only [getElem_fixedBytesToVec, ekPolySlice]
      have hidx : (Fin.castAdd 32 (finProdFinEquiv (i, ⟨r, hr⟩))).val = 384 * i.val + r := by
        rw [Fin.val_castAdd, val_finProdFinEquiv]
        dsimp only
        rw [hw12]
        ring
      have hget : bytes[384 * i.val + r]'(by omega) = byteFromStd (stdEk[384 * i.val + r]'(by omega)) := by
        have hg := congrArg (fun l => l[384 * i.val + r]?) hbytes
        simp only [bytesToStd, List.getElem?_map, Vector.getElem?_toList,
          List.getElem?_eq_getElem (by omega : 384 * i.val + r < bytes.length),
          Vector.getElem?_eq_getElem (by omega : 384 * i.val + r < 384 * k + 32),
          Option.map_some, Option.some.injEq] at hg
        simpa only [byteFromStd_byteToStd] using congrArg byteFromStd hg
      have hof : FixedBytes.ofListExact bytes hlen (Fin.castAdd 32 (finProdFinEquiv (i, ⟨r, hr⟩))) =
          bytes[384 * i.val + r]'(by omega) := by
        have htl := congrArg (fun l => l[384 * i.val + r]?) (FixedBytes.toList_ofListExact bytes hlen)
        simp only [FixedBytes.toList, List.getElem?_ofFn,
          show 384 * i.val + r < ekByteLength P h by omega, ↓reduceDIte,
          List.getElem?_eq_getElem (by omega : 384 * i.val + r < bytes.length),
          Option.some.injEq] at htl
        have hfin : Fin.castAdd 32 (finProdFinEquiv (i, ⟨r, hr⟩)) =
            (⟨384 * i.val + r, by omega⟩ : Fin (ekByteLength P h)) := Fin.ext hidx
        rw [hfin]
        exact htl
      rw [hof, hget, byteToStd_byteFromStd]
      exact (getElem_slice stdEk (384 * i.val) (384 * (i.val + 1)) (32 * 12)
        (piece_le ⟨i.val, hiK⟩) r hr384).symm
    have hval : IsValidEncapsKeyFixed h (FixedBytes.ofListExact bytes hlen) :=
      (isValidEncapsKeyFixed_iff_raw_lt h _).mpr hraw
    have hdec : (decodeEncapsKeyBytes h bytes).isSome = true := by
      simp only [decodeEncapsKeyBytes, hlen, ↓reduceDIte, byteDecodeEncapsKeyFixed, hval,
        ↓reduceIte, Option.isSome_some]
    obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.mp hdec
    exact ⟨ek, encodeEncapsKeyBytes_of_decode hek⟩

private theorem val_ringEquivCongr {a b : ℕ} (h : a = b) (x : ZMod a) :
    (ZMod.ringEquivCongr h x).val = x.val := by
  subst h; simp

private theorem vector_ofFn_eq_ofFn {n : ℕ} {α : Type*} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : Vector.ofFn f = Vector.ofFn g :=
  congrArg Vector.ofFn (funext h)

private theorem zmodToZ_arrowCongr_ringEquiv {n₁ n₂ m₁ m₂ : ℕ} [NeZero m₂]
    (hn : n₁ = n₂) (hm : m₁ = m₂) (f : Fin n₁ → ZMod m₁) (x : Fin n₂)
    (hlt : (f (x.cast hn.symm)).val < m₂) :
    zmodToZ ((finCongr hn).arrowCongr (ZMod.ringEquivCongr hm).toEquiv f x) =
      (⟨(f (x.cast hn.symm)).val, hlt⟩ : Z m₂) := by
  subst hn; subst hm; apply Fin.ext; simp [zmodToZ, Equiv.arrowCongr]

private theorem ringEquivCongr_self {a : ℕ} (h : a = a) (x : ZMod a) :
    ZMod.ringEquivCongr h x = x := by
  simp

private theorem finCongr_self {a : ℕ} (h : a = a) (x : Fin a) :
    finCongr h x = x := by
  simp

private theorem finCongr_symm_self {a : ℕ} (h : a = a) (x : Fin a) :
    (finCongr h).symm x = x := by
  simp

private theorem append_byteEncode_rho_equiv (k : ℕ) (u : Fin k → Coefficients width12)
    (rho : Seed32) (hlen : k * (32 * width12.val) + 32 = 384 * k + 32) :
    (fixedBytesToVec (Fin.append (byteEncodeVector width12 k u) rho)).cast hlen =
      ByteEncode.vec 12 (Vector.ofFn fun i => Vector.ofFn fun j => zmodToZ (u i j)) ++
        fixedBytesToVec rho := by
  have hw12 : width12.val = 12 := rfl
  have heq1 : k * (32 * width12.val) = 384 * k := by rw [hw12]; ring
  ext1 r hr
  simp only [Vector.getElem_cast, getElem_fixedBytesToVec, Vector.getElem_append]
  by_cases hlt : r < 384 * k
  · have hlt' : r < k * (32 * width12.val) := by omega
    simp only [hlt, ↓reduceDIte]
    have hfl : (⟨r, by omega⟩ : Fin (k * (32 * width12.val) + 32)) =
        Fin.castAdd 32 ⟨r, hlt'⟩ := rfl
    rw [hfl, Fin.append_left]
    have hlt'' : r < 32 * width12.val * k := by rw [hw12]; omega
    have hg := congrArg (fun w => w[r]'hlt'') (byteEncodeVector_equiv width12 k u)
    rw [Vector.getElem_cast, getElem_fixedBytesToVec] at hg
    exact hg
  · simp only [hlt, ↓reduceDIte]
    have hfl : (⟨r, by omega⟩ : Fin (k * (32 * width12.val) + 32)) =
        Fin.natAdd (k * (32 * width12.val)) ⟨r - k * (32 * width12.val), by omega⟩ := by
      apply Fin.ext; dsimp only [Fin.natAdd]; omega
    rw [hfl, Fin.append_right]
    refine congrArg byteToStd (congrArg rho (Fin.ext ?_))
    dsimp only
    omega

/-- Exact equivalence of `encodeEncapsKeyBytes` (`ByteEncoding.lean`) with FIPS 203
`ByteEncode.vec 12 th ++ ρ` when `ek.t` holds the encoded polynomial vector `th`. -/
theorem encodeEncapsKeyBytes_equiv {P : Params} (h : P.IsStandard) (ek : EncapsKey P) :
    letI : ParameterSet := stdParam P h
    bytesToStd (encodeEncapsKeyBytes h ek) =
      (ByteEncode.vec 12 (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin 256 =>
        ⟨(ek.t (i.cast (params_standard_equiv P h).2.2.1.symm) (j.cast h.bounds.1.symm)).val, by
          have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
          exact lt_of_lt_of_eq (ZMod.val_lt _) h.bounds.2.1⟩) ++ fixedBytesToVec ek.rho).toList := by
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl
  · rw [encodeEncapsKeyBytes, bytesToStd_toList, byteEncodeEncapsKeyFixed_mlkem512_eq h]
    refine (Vector.toList_cast (h := (rfl : 2 * (32 * width12.val) + 32 = 384 * 2 + 32))).symm.trans
      (congrArg Vector.toList ?_)
    refine (append_byteEncode_rho_equiv 2 _ ek.rho rfl).trans ?_
    refine congrArg (· ++ _) (congrArg (ByteEncode.vec 12 (m := q)) ?_)
    exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
      zmodToZ_arrowCongr_ringEquiv _ _ _ j _
  · rw [encodeEncapsKeyBytes, bytesToStd_toList, byteEncodeEncapsKeyFixed_mlkem768_eq h]
    refine (Vector.toList_cast (h := (rfl : 3 * (32 * width12.val) + 32 = 384 * 3 + 32))).symm.trans
      (congrArg Vector.toList ?_)
    refine (append_byteEncode_rho_equiv 3 _ ek.rho rfl).trans ?_
    refine congrArg (· ++ _) (congrArg (ByteEncode.vec 12 (m := q)) ?_)
    exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
      zmodToZ_arrowCongr_ringEquiv _ _ _ j _
  · rw [encodeEncapsKeyBytes, bytesToStd_toList, byteEncodeEncapsKeyFixed_mlkem1024_eq h]
    refine (Vector.toList_cast (h := (rfl : 4 * (32 * width12.val) + 32 = 384 * 4 + 32))).symm.trans
      (congrArg Vector.toList ?_)
    refine (append_byteEncode_rho_equiv 4 _ ek.rho rfl).trans ?_
    refine congrArg (· ++ _) (congrArg (ByteEncode.vec 12 (m := q)) ?_)
    exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
      zmodToZ_arrowCongr_ringEquiv _ _ _ j _

private theorem ctLen_eq {P : Params} (h : P.IsStandard) :
    letI : ParameterSet := stdParam P h
    ciphertextByteLength P h = 32 * (du * k + dv) := by
  let _ : ParameterSet := stdParam P h
  have hp := params_standard_equiv P h
  rw [ciphertextByteLength_eq_fips, hp.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]

/-- Exact equivalence of `decodeCiphertextBytes` length check (`ByteEncoding.lean`) with FIPS 203
Section 7.3 `CiphertextCheck` for ML-KEM-512, 768, and 1024. -/
theorem ciphertextCheck_equiv {P : Params} (h : P.IsStandard)
    (bytes : List Cslib.Crypto.Byte) :
    letI : ParameterSet := stdParam P h
    (decodeCiphertextBytes h bytes).isSome ↔
      (CiphertextCheck (bytesToStd bytes)).isSome := by
  let _ : ParameterSet := stdParam P h
  have hlenEq : ciphertextByteLength P h = 32 * (du * k + dv) := ctLen_eq h
  rw [Option.isSome_iff_ne_none, ne_eq, decodeCiphertextBytes_eq_none_iff, not_not,
    Option.isSome_iff_exists]
  constructor
  · intro hlen
    refine ⟨first (32 * (du * k + dv)) (bytesToStd bytes) (by simp [hlen, hlenEq]), ?_⟩
    rw [CiphertextCheck_eq_some]
    simp [List.take_of_length_le (show (bytesToStd bytes).length ≤ 32 * (du * k + dv) by simp [hlen, hlenEq])]
  · rintro ⟨c, hc⟩
    have hbytes := (CiphertextCheck_eq_some _ c).mp hc
    have := congrArg List.length hbytes
    simp only [length_bytesToStd, Vector.length_toList] at this
    omega

private theorem append_byteEncode_equiv (du dv : CodecWidth) (k : ℕ)
    (u : Fin k → Coefficients du) (v : Coefficients dv)
    (hlen : k * (32 * du.val) + 32 * dv.val = 32 * (du.val * k + dv.val)) :
    haveI : Modulus du.val (codecModulus du) := codecWidth_modulus du
    haveI : Modulus dv.val (codecModulus dv) := codecWidth_modulus dv
    (fixedBytesToVec (Fin.append (byteEncodeVector du k u) (byteEncode dv v))).cast hlen =
      (ByteEncode.vec du.val (Vector.ofFn fun i => Vector.ofFn fun j => zmodToZ (u i j)) ++
        ByteEncode dv.val (Vector.ofFn fun j => zmodToZ (v j))).cast (by ring) := by
  have : Modulus du.val (codecModulus du) := codecWidth_modulus du
  have : Modulus dv.val (codecModulus dv) := codecWidth_modulus dv
  ext1 r hr
  simp only [Vector.getElem_cast, getElem_fixedBytesToVec, Vector.getElem_append]
  have heq1 : k * (32 * du.val) = 32 * du.val * k := by ring
  by_cases hlt : r < 32 * du.val * k
  · have hlt' : r < k * (32 * du.val) := by omega
    simp only [hlt, ↓reduceDIte]
    have hfl : (⟨r, by omega⟩ : Fin (k * (32 * du.val) + 32 * dv.val)) =
        Fin.castAdd (32 * dv.val) ⟨r, hlt'⟩ := rfl
    rw [hfl, Fin.append_left]
    have hg := congrArg (fun w => w[r]'hlt) (byteEncodeVector_equiv du k u)
    simpa only [Vector.getElem_cast, getElem_fixedBytesToVec] using hg
  · simp only [hlt, ↓reduceDIte]
    have hfl : (⟨r, by omega⟩ : Fin (k * (32 * du.val) + 32 * dv.val)) =
        Fin.natAdd (k * (32 * du.val)) ⟨r - k * (32 * du.val), by omega⟩ := by
      apply Fin.ext; dsimp only [Fin.natAdd]; omega
    rw [hfl, Fin.append_right]
    have hg := congrArg (fun w => w[r - 32 * du.val * k]'(by omega)) (byteEncode_equiv dv v)
    rw [← hg, getElem_fixedBytesToVec]
    refine congrArg byteToStd (congrArg (byteEncode dv v) (Fin.ext ?_))
    dsimp only
    omega

/-- Exact byte-by-byte equivalence of `byteEncodeCiphertext` (`CiphertextEncoding.lean`) with FIPS 203
Algorithm 14 steps 22–24 (`ByteEncode.vec du c₁ ++ ByteEncode dv c₂`). -/
theorem byteEncodeCiphertext_equiv {P : Params} (h : P.IsStandard) (ct : Ciphertext P) :
    letI : ParameterSet := stdParam P h
    (fixedBytesToVec (byteEncodeCiphertext h ct)).cast (ctLen_eq h) =
      (ByteEncode.vec du (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin 256 =>
          ⟨(ct.1 (i.cast (params_standard_equiv P h).2.2.1.symm) (j.cast h.bounds.1.symm)).val,
            lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.1)⟩) ++
        ByteEncode dv (Vector.ofFn fun j : Fin 256 =>
          ⟨(ct.2 (j.cast h.bounds.1.symm)).val,
            lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.2.1)⟩)).cast
        (by bound) := by
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl
  · have : Modulus 10 (2 ^ 10) := ⟨by decide⟩
    have : Modulus 4 (2 ^ 4) := ⟨by decide⟩
    rw [byteEncodeCiphertext_mlkem512_eq h]
    refine (append_byteEncode_equiv ⟨10, by decide, by decide⟩ ⟨4, by decide, by decide⟩ 2
      (fun i => (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
      ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2) rfl).trans ?_
    refine congrArg (fun v => Vector.cast _ v) (congrArg₂ (· ++ ·)
      (congrArg (ByteEncode.vec 10 (m := 2 ^ 10)) ?_) (congrArg (ByteEncode 4 (m := 2 ^ 4)) ?_))
    · exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
        zmodToZ_arrowCongr_ringEquiv _ _ _ j _
    · exact vector_ofFn_eq_ofFn fun j => zmodToZ_arrowCongr_ringEquiv _ _ _ j _
  · have : Modulus 10 (2 ^ 10) := ⟨by decide⟩
    have : Modulus 4 (2 ^ 4) := ⟨by decide⟩
    rw [byteEncodeCiphertext_mlkem768_eq h]
    refine (append_byteEncode_equiv ⟨10, by decide, by decide⟩ ⟨4, by decide, by decide⟩ 3
      (fun i => (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
      ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2) rfl).trans ?_
    refine congrArg (fun v => Vector.cast _ v) (congrArg₂ (· ++ ·)
      (congrArg (ByteEncode.vec 10 (m := 2 ^ 10)) ?_) (congrArg (ByteEncode 4 (m := 2 ^ 4)) ?_))
    · exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
        zmodToZ_arrowCongr_ringEquiv _ _ _ j _
    · exact vector_ofFn_eq_ofFn fun j => zmodToZ_arrowCongr_ringEquiv _ _ _ j _
  · have : Modulus 11 (2 ^ 11) := ⟨by decide⟩
    have : Modulus 5 (2 ^ 5) := ⟨by decide⟩
    rw [byteEncodeCiphertext_mlkem1024_eq h]
    refine (append_byteEncode_equiv ⟨11, by decide, by decide⟩ ⟨5, by decide, by decide⟩ 4
      (fun i => (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
      ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2) rfl).trans ?_
    refine congrArg (fun v => Vector.cast _ v) (congrArg₂ (· ++ ·)
      (congrArg (ByteEncode.vec 11 (m := 2 ^ 11)) ?_) (congrArg (ByteEncode 5 (m := 2 ^ 5)) ?_))
    · exact vector_ofFn_eq_ofFn fun i => vector_ofFn_eq_ofFn fun j =>
        zmodToZ_arrowCongr_ringEquiv _ _ _ j _
    · exact vector_ofFn_eq_ofFn fun j => zmodToZ_arrowCongr_ringEquiv _ _ _ j _

/-- Exact inverse equivalence for `byteDecodeCiphertext` (`CiphertextEncoding.lean`) against
FIPS 203 Algorithm 15 steps 1–4. -/
theorem byteDecodeCiphertext_equiv {P : Params} (h : P.IsStandard)
    (c : 𝔹 (32 * ((stdParam P h).du * (stdParam P h).k + (stdParam P h).dv))) :
    letI : ParameterSet := stdParam P h
    let ct := byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))
    (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin 256 =>
        ⟨(ct.1 (i.cast (params_standard_equiv P h).2.2.1.symm) (j.cast h.bounds.1.symm)).val,
          lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.1)⟩) =
      ByteDecode.vec du (slice c 0 (32 * du * k)) ∧
    (Vector.ofFn fun j : Fin 256 =>
        ⟨(ct.2 (j.cast h.bounds.1.symm)).val,
          lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.2.1)⟩) =
      ByteDecode dv (slice c (32 * du * k) (32 * (du * k + dv))) := by
  let _ : ParameterSet := stdParam P h
  have henc := byteEncodeCiphertext_equiv h (byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm)))
  rw [byteEncodeCiphertext_byteDecodeCiphertext, fixedBytesToVec_vecToFixedBytes,
    Vector.cast_cast, Vector.cast_rfl] at henc
  have hc1 : slice c 0 (32 * du * k) =
      ByteEncode.vec du (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin 256 =>
        ⟨((byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))).1
          (i.cast (params_standard_equiv P h).2.2.1.symm) (j.cast h.bounds.1.symm)).val,
          lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.1)⟩) := by
    conv_lhs => rw [henc]
    ext1 r hr
    simp only [getElem_slice, Vector.getElem_cast, Vector.getElem_append, Nat.zero_add, hr, ↓reduceDIte]
  have hc2 : slice c (32 * du * k) (32 * (du * k + dv)) =
      ByteEncode dv (Vector.ofFn fun j : Fin 256 =>
        ⟨((byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))).2
          (j.cast h.bounds.1.symm)).val,
          lt_of_lt_of_eq (ZMod.val_lt _) (congrArg (2 ^ ·) (params_standard_equiv P h).2.2.2.2.2.2.1)⟩) := by
    conv_lhs => rw [henc]
    ext1 r hr
    simp only [getElem_slice, Vector.getElem_cast, Vector.getElem_append,
      show ¬ (32 * du * k + r < 32 * du * k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  exact ⟨by rw [hc1, ByteDecode_ByteEncode_vec], by rw [hc2, ByteDecode_ByteEncode]⟩

/-! ## Section 4: `SamplePolyCBD_η` (Algorithm 8) and `SampleNTT` Prefix Parser (Algorithm 7) -/

private theorem count_true_ofFn (ℓ : ℕ) (f : Fin ℓ → Bool) :
    (List.ofFn f).count true = Standards.sum ℓ fun j => (f j).toNat := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [List.ofFn_succ, List.count_cons, sum_succ, ih]
    cases f 0 <;> simp [Nat.add_comm]

/-- Exact equivalence of `Cslib.Crypto.MLKEM.cbdResidues` (`Native.lean`) on LSB-first bytes
with `Standards.Fips203.SamplePolyCBD` (FIPS 203 Algorithm 8) for every width `η`. -/
theorem samplePolyCBD_equiv (η : ℕ) (B : 𝔹 (64 * η)) :
    cbdResidues 256 3329 η (Keccak.bytesToBitsLE (vecToFixedBytes B).toList) =
      (SamplePolyCBD η B).toList.map Fin.val := by
  rw [bytesToBits_equiv]
  refine List.ext_getElem (by simp [cbdResidues]) fun i h1 h2 => ?_
  have hi : i < 256 := by simpa [cbdResidues] using h1
  simp only [cbdResidues, BitString.listRows, List.getElem_map, List.getElem_range,
    Vector.getElem_toList, SamplePolyCBD, Vector.getElem_ofFn, val_mod, cbdValue]
  have htake : (BitString.listRow (2 * η) i (BytesToBits B).toList).take η =
      List.ofFn (fun j : Fin η => (BytesToBits B)[2 * i * η + j.val]'(by
        have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega); omega)) := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    have hj : j < η := by simpa using hj2
    rw [List.getElem_take, BitString.getElem_listRow (by omega), List.getElem_ofFn]
    have hlt : i * (2 * η) + j < (BytesToBits B).toList.length := by
      have h1 := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega)
      have h2 : i * (2 * η) = 2 * i * η := by ring
      rw [Vector.length_toList]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Vector.getElem_toList]
    congr 1; ring
  have hdrop : (BitString.listRow (2 * η) i (BytesToBits B).toList).drop η =
      List.ofFn (fun j : Fin η => (BytesToBits B)[2 * i * η + η + j.val]'(by
        have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega); omega)) := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    have hj : j < η := by simpa using hj2
    rw [List.getElem_drop, BitString.getElem_listRow (by omega), List.getElem_ofFn]
    have hlt : i * (2 * η) + (η + j) < (BytesToBits B).toList.length := by
      have h1 := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega)
      have h2 : i * (2 * η) = 2 * i * η := by ring
      rw [Vector.length_toList]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Vector.getElem_toList]
    congr 1; ring
  rw [htake, hdrop, count_true_ofFn, count_true_ofFn]

/-- Exact equivalence of `matrixXofInput` (`SeedExpansion.lean`) with FIPS 203 Algorithm 13 step 5
`ρ ‖ j ‖ i` (column byte before row byte). -/
theorem matrixXofInput_equiv (rho : Seed32) (row col : Cslib.Crypto.Byte) :
    fixedBytesToVec (matrixXofInput rho row col) =
      fixedBytesToVec rho ++ #v[byteToStd col, byteToStd row] := by
  ext1 idx hidx
  simp only [getElem_fixedBytesToVec, matrixXofInput]
  by_cases h32 : idx < 32
  · rw [Vector.getElem_append_left (by omega)]
    have hfl : (⟨idx, hidx⟩ : Fin 34) = Fin.castAdd 2 ⟨idx, h32⟩ := rfl
    rw [hfl, Fin.append_left, getElem_fixedBytesToVec]
  · rw [Vector.getElem_append_right (show idx < 32 + 2 by omega) (show 32 ≤ idx by omega)]
    have hfl : (⟨idx, hidx⟩ : Fin 34) = Fin.natAdd 32 (⟨idx - 32, by omega⟩ : Fin 2) := by
      ext; simp; omega
    rw [hfl, Fin.append_right]
    have hsub : idx - 32 = 0 ∨ idx - 32 = 1 := by omega
    rcases hsub with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Exact equivalence of `prfInput` (`SeedExpansion.lean`) with FIPS 203 Equation 4.3 `s ‖ b`. -/
theorem prfInput_equiv (seed : Seed32) (counter : Cslib.Crypto.Byte) :
    (fixedBytesToVec (prfInput seed counter)).toList =
      (fixedBytesToVec seed).toList ++ [byteToStd counter] := by
  refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
  have hidx : idx < 33 := by simpa using h1
  simp only [Vector.getElem_toList, getElem_fixedBytesToVec, prfInput, List.getElem_append,
    Vector.length_toList]
  by_cases h32 : idx < 32
  · simp only [h32, ↓reduceDIte]
    have hfl : (⟨idx, hidx⟩ : Fin 33) = Fin.castAdd 1 ⟨idx, h32⟩ := rfl
    rw [hfl, Fin.append_left]
  · simp only [h32, ↓reduceDIte]
    have h32eq : idx = 32 := by omega
    subst h32eq
    have hfl : (⟨32, hidx⟩ : Fin 33) = Fin.natAdd 32 (⟨0, by decide⟩ : Fin 1) := rfl
    rw [hfl, Fin.append_right]
    simp

/-- Exact equivalence of the 3-byte `SampleNTT` rejection parser `sampleNTTPrefix`
(`SeedExpansion.lean`) with `Standards.Fips203.accepted` (Algorithm 7), parameterized over any
`Standards.Fips202.Functions` XOF instance. -/
theorem sampleNTTPrefix_equiv (F : Standards.Fips202.Functions) (M : Standards.Bytes) (t : ℕ)
    (buf : List Cslib.Crypto.Byte)
    (hbuf : bytesToStd buf = (@SHAKE128 F M (8 * (3 * t)) (3 * t) rfl).toList) :
    sampleNTTPrefix buf = (@accepted F M t).map Fin.val := by
  let _ : Standards.Fips202.Functions := F
  have hlen : buf.length = 3 * t := by
    have := congrArg List.length hbuf
    simp only [length_bytesToStd, Vector.length_toList] at this
    exact this
  have hget (k : ℕ) (hk : k < 3 * t) : (buf[k]'(by omega)).val = (stream M k).toNat := by
    have hg := congrArg (fun l => l[k]?) hbuf
    simp only [bytesToStd, List.getElem?_map, Vector.getElem?_toList,
      List.getElem?_eq_getElem (by omega : k < buf.length),
      Vector.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hg
    rw [← getElem_SHAKE128 M (8 * (3 * t)) (3 * t) rfl k hk, ← hg, toNat_byteToStd]
  have hgen : ∀ (n offset : ℕ) (l : List Cslib.Crypto.Byte) (hl : l.length = 3 * n),
      (∀ k (hk : k < 3 * n), (l[k]'(by rw [hl]; exact hk)).val = (stream M (3 * offset + k)).toNat) →
      sampleNTTPrefix l =
        (((List.range n).flatMap fun u => candidates M (offset + u)).filterMap accept).map Fin.val := by
    intro n
    induction n with
    | zero =>
      intro offset l hl _
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
      rfl
    | succ n ih =>
      intro offset l hl hgl
      rcases l with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
      · simp at hl
      · simp only [List.length_cons, List.length_nil] at hl; omega
      · simp only [List.length_cons, List.length_nil] at hl; omega
      · simp only [List.length_cons] at hl
        have hrest_len : rest.length = 3 * n := by omega
        have hc0 : c0.val = (stream M (3 * offset + 0)).toNat := hgl 0 (by omega)
        have hc1 : c1.val = (stream M (3 * offset + 1)).toNat := hgl 1 (by omega)
        have hc2 : c2.val = (stream M (3 * offset + 2)).toNat := hgl 2 (by omega)
        have hih := ih (offset + 1) rest hrest_len fun k hk => by
          have := hgl (k + 3) (by omega)
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm 3 k] using this
        rw [sampleNTTPrefix, hih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.filterMap_append, List.map_append]
        congr 1
        · simp only [sampleNTTChunk, sampleNTTCandidates, candidates, hc0, hc1, hc2,
            Nat.add_zero]
          by_cases h1 : (stream M (3 * offset)).toNat + 256 * ((stream M (3 * offset + 1)).toNat % 16) < 3329 <;>
          by_cases h2 : (stream M (3 * offset + 1)).toNat / 16 + 16 * (stream M (3 * offset + 2)).toNat < 3329 <;>
          simp [h1, h2, accept, q]
        · congr 2
          rw [List.flatMap_def, List.flatMap_def]
          congr 1
          refine List.map_congr_left fun u _ => ?_
          exact congrArg (candidates M) (by omega)
  simpa [accepted] using hgen t 0 buf hlen (by simpa using hget)

/-- Whenever a finite `3 * t`-byte SHAKE128 prefix accepts at least `256` candidates,
`sampleNTTPrefix` produces the exact 256-coefficient vector of `Standards.Fips203.SampleNTT`. -/
theorem sampleNTT_of_sampleNTTPrefix (F : Standards.Fips202.Functions) (B : 𝔹 34) (t : ℕ)
    (buf : List Cslib.Crypto.Byte)
    (hbuf : bytesToStd buf = (@SHAKE128 F B (8 * (3 * t)) (3 * t) rfl).toList)
    (hlen : 256 ≤ (sampleNTTPrefix buf).length) :
    ∃ â : Tq, @SampleNTT F B = some â ∧
      â.toList.map Fin.val = (sampleNTTPrefix buf).take 256 := by
  let _ : Standards.Fips202.Functions := F
  have heq := sampleNTTPrefix_equiv F B.toList t buf hbuf
  have hlen' : 256 ≤ (accepted B.toList t).length := by
    have := congrArg List.length heq
    simp at this
    omega
  refine ⟨first 256 (accepted B.toList t) hlen', ?_, ?_⟩
  · exact (SampleNTT_eq_some B _).mpr ⟨t, by rw [toList_first]; exact List.take_prefix _ _⟩
  · rw [toList_first, heq, List.map_take]

/-! ## Section 5: Algebraic NTT Ring Isomorphism & K-PKE Equivalence (Algorithms 9–15) -/

section NTTIsomorphism

private noncomputable def stdPoly (f : Vector (Z q) 256) : (ZMod q)[X] :=
  ∑ j : Fin 256, Polynomial.C (zToZMod f[j]) * X ^ j.val

private def stdGamma (i : Fin 128) : ZMod q := (ζ : ZMod q) ^ (2 * BitRev7 i + 1)

private noncomputable def stdComponent (g : Tq) (i : Fin 128) : (ZMod q)[X] :=
  Polynomial.C (zToZMod g[2 * i.val]) + Polynomial.C (zToZMod g[2 * i.val + 1]) * X

private theorem zToZMod_gamma (i : Fin 128) : zToZMod (gamma i) = stdGamma i := by
  simp [gamma, stdGamma, zToZMod_q_mod]

private theorem q_prime : Nat.Prime q := by norm_num [q]

private local instance : Fact (Nat.Prime q) := ⟨q_prime⟩

private theorem factorization_q :
    (X ^ 256 + 1 : (ZMod q)[X]) = ∏ i : Fin 128, (X ^ 2 - Polynomial.C (stdGamma i)) := by
  have h17 : (17 : ZMod q) ^ 128 = -1 := by decide +kernel
  have hbr_inv : ∀ i : Fin 128, ∃ h : BitRev7 i < 128, BitRev7 ⟨BitRev7 i, h⟩ = i.val := by
    decide +kernel
  have hpow_ne : ∀ d : Fin 128, d.val ≠ 0 → (17 : ZMod q) ^ (2 * d.val) ≠ 1 := by decide +kernel
  have hinj : Function.Injective stdGamma := by
    intro i j hij
    have hbr_inj : BitRev7 i = BitRev7 j := by
      have h17_ne : (17 : ZMod q) ≠ 0 := by decide
      suffices ∀ a b : Fin 128,
          (17 : ZMod q) ^ (2 * a.val + 1) = (17 : ZMod q) ^ (2 * b.val + 1) → a.val = b.val by
        exact this ⟨BitRev7 i, (hbr_inv i).1⟩ ⟨BitRev7 j, (hbr_inv j).1⟩ hij
      intro a b hab
      wlog hle : a.val ≤ b.val generalizing a b
      · exact (this b a hab.symm (by omega)).symm
      by_contra hne
      have hd : (⟨b.val - a.val, by omega⟩ : Fin 128).val ≠ 0 := by dsimp; omega
      have hmul : (17 : ZMod q) ^ (2 * a.val + 1) * (17 : ZMod q) ^ (2 * (b.val - a.val)) =
          (17 : ZMod q) ^ (2 * a.val + 1) * 1 := by
        rw [mul_one, ← pow_add, show 2 * a.val + 1 + 2 * (b.val - a.val) = 2 * b.val + 1 by omega]
        exact hab.symm
      exact hpow_ne ⟨b.val - a.val, by omega⟩ hd (mul_left_cancel₀ (pow_ne_zero _ h17_ne) hmul)
    apply Fin.ext
    rw [← (hbr_inv i).2, ← (hbr_inv j).2]
    exact congrArg BitRev7 (Fin.ext hbr_inj)
  have hroot : ∀ i : Fin 128, stdGamma i ^ 128 = -1 := fun i => by
    rw [stdGamma, ← pow_mul, mul_comm, pow_mul]
    change ((17 : ZMod q) ^ 128) ^ (2 * BitRev7 i + 1) = -1
    rw [h17, Odd.neg_one_pow ⟨BitRev7 i, rfl⟩]
  have hmonic : (X ^ 128 + 1 : (ZMod q)[X]).Monic := by monicity!
  have h128 : (X ^ 128 + 1 : (ZMod q)[X]) = ∏ i : Fin 128, (X - Polynomial.C (stdGamma i)) := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _) hmonic
      (Finset.prod_dvd_of_coprime (fun i _ j _ h => Polynomial.pairwise_coprime_X_sub_C hinj h)
        fun i _ => ?_) ?_
    · simp [Polynomial.dvd_iff_isRoot, hroot]
    · rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]; simp
  have h256 := congrArg (·.comp (X ^ 2)) h128
  simp only [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, ← pow_mul, Nat.reduceMul] at h256
  exact h256

private noncomputable def evalSlice {A : Type} [CommRing A] [Algebra (ZMod q) A] (x : A)
    (f : Vector (Z q) 256) (start len : ℕ) : A :=
  ∑ j ∈ Finset.range len, algebraMap (ZMod q) A (zToZMod (entry f (start + j))) * x ^ j

private theorem entry_layer_eq {len : ℕ} {lo hi : ℕ → Z q → Z q → Z q} {f : Vector (Z q) 256}
    (b r : ℕ) (hr : r < 2 * len) (h : 2 * len * b + r < 256) :
    entry (layer len lo hi f) (2 * len * b + r) =
      if r < len then lo b (entry f (2 * len * b + r)) (entry f (2 * len * b + r + len))
      else hi b (entry f (2 * len * b + r - len)) (entry f (2 * len * b + r)) := by
  rw [entry_eq _ _ h, layer, Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (show 0 < 2 * len by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]

private theorem evalSlice_forward {A : Type} [CommRing A] [Algebra (ZMod q) A] (x : A)
    (f : Vector (Z q) 256) (len b e : ℕ) (he : e < 2) (h : 2 * len * b + 2 * len ≤ 256)
    (hx : x ^ len = algebraMap (ZMod q) A ((-1) ^ e * zToZMod (zeta (128 / len + b)))) :
    evalSlice x (forward f len) (len * (2 * b + e)) len = evalSlice x f (2 * len * b) (2 * len) := by
  rw [evalSlice, evalSlice, two_mul len, Finset.sum_range_add, ← Finset.sum_add_distrib, ← two_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [forward, show len * (2 * b + e) + j = 2 * len * b + (len * e + j) by ring,
    entry_layer_eq _ _ (by interval_cases e <;> omega) (by interval_cases e <;> omega),
    pow_add, hx]
  interval_cases e
  · simp [hj, zToZMod_q_add, zToZMod_q_mul, add_assoc, add_comm j]; ring
  · simp [show ¬ len + j < len by omega,
      show 2 * len * b + (len + j) - len = 2 * len * b + j by omega,
      zToZMod_q_sub, zToZMod_q_mul]; ring

private theorem aeval_stdComponent_NTT {A : Type} [CommRing A] [Algebra (ZMod q) A] (x : A)
    (f : Rq) (i : Fin 128) (hx : x ^ 2 = algebraMap (ZMod q) A (stdGamma i)) :
    Polynomial.aeval x (stdComponent (NTT f) i) = Polynomial.aeval x (stdPoly f) := by
  have htable : ∀ s ∈ [0, 1, 2, 3, 4, 5, 6], ∀ i : Fin 128,
      stdGamma i ^ 2 ^ s =
        (-1) ^ (i.val / 2 ^ s % 2) * zToZMod (zeta (128 / (2 * 2 ^ s) + i / 2 ^ s / 2)) := by
    decide +kernel
  have hstep (s : ℕ) (hs : s ∈ [0, 1, 2, 3, 4, 5, 6]) (g : Rq) :
      evalSlice x (forward g (2 * 2 ^ s)) (2 * 2 ^ s * (i.val / 2 ^ s)) (2 * 2 ^ s) =
        evalSlice x g (2 * 2 ^ (s + 1) * (i.val / 2 ^ (s + 1))) (2 * 2 ^ (s + 1)) := by
    have := evalSlice_forward x g (2 * 2 ^ s) (i.val / 2 ^ s / 2) (i.val / 2 ^ s % 2) (by omega)
      (by have := i.isLt; fin_cases hs <;> omega)
      (by rw [pow_mul, hx, ← map_pow, htable s hs])
    rw [Nat.div_add_mod] at this
    rw [this, Nat.div_div_eq_div_mul, ← pow_succ, ← pow_succ']
  have hfirst : Polynomial.aeval x (stdComponent (NTT f) i) =
      evalSlice x (NTT f) (2 * 2 ^ 0 * (i.val / 2 ^ 0)) (2 * 2 ^ 0) := by
    simp [stdComponent, evalSlice, Finset.sum_range_succ,
      entry_eq _ _ (show 2 * i.val < 256 by omega),
      entry_eq _ _ (show 2 * i.val + 1 < 256 by omega)]
  have hlast : evalSlice x f (2 * 2 ^ 7 * (i.val / 2 ^ 7)) (2 * 2 ^ 7) =
      Polynomial.aeval x (stdPoly f) := by
    simp [evalSlice, stdPoly, Finset.sum_range, entry_eq, Nat.div_eq_of_lt i.isLt]
  rw [hfirst, ← hlast, NTT_eq]
  exact (hstep 0 (by decide) _).trans <| (hstep 1 (by decide) _).trans <|
    (hstep 2 (by decide) _).trans <| (hstep 3 (by decide) _).trans <|
    (hstep 4 (by decide) _).trans <| (hstep 5 (by decide) _).trans (hstep 6 (by decide) _)

private abbrev StdRqRing := AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])
private abbrev StdTqRing := (i : Fin 128) → AdjoinRoot (X ^ 2 - Polynomial.C (stdGamma i))

private noncomputable def rqElem (f : Rq) : StdRqRing := AdjoinRoot.mk _ (stdPoly f)
private noncomputable def tqElem (g : Tq) : StdTqRing := fun i => AdjoinRoot.mk _ (stdComponent g i)

private theorem root_sq_gamma (i : Fin 128) :
    AdjoinRoot.root (X ^ 2 - Polynomial.C (stdGamma i)) ^ 2 = algebraMap (ZMod q) _ (stdGamma i) := by
  have := AdjoinRoot.mk_self (f := X ^ 2 - Polynomial.C (stdGamma i))
  rwa [map_sub, map_pow, sub_eq_zero] at this

private theorem tqElem_NTT (f : Rq) (i : Fin 128) :
    tqElem (NTT f) i = AdjoinRoot.mk _ (stdPoly f) := by
  simpa only [AdjoinRoot.aeval_eq, tqElem] using
    aeval_stdComponent_NTT (AdjoinRoot.root _) f i (root_sq_gamma i)

private theorem tqElem_mul (f g : Tq) : tqElem (f ×T g) = tqElem f * tqElem g := by
  funext i
  have h := getElem_MultiplyNTTs f g i
  simp only [BaseCaseMultiply, Prod.mk.injEq] at h
  have hsq := root_sq_gamma i
  simp only [tqElem, stdComponent, h, Pi.mul_apply, zToZMod_q_add, zToZMod_q_mul, zToZMod_gamma,
    map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq] at hsq ⊢
  rw [← hsq]
  ring

private theorem tqElem_injective : Function.Injective tqElem := by
  intro f g h
  have hmod (p : (ZMod q)[X]) (v : Tq) (i : Fin 128) (heq : tqElem v i = AdjoinRoot.mk _ p) :
      p %ₘ (X ^ 2 - Polynomial.C (stdGamma i)) = stdComponent v i := by
    have hmon : (X ^ 2 - Polynomial.C (stdGamma i)).Monic :=
      Polynomial.monic_X_pow_sub_C _ (by decide)
    have hdeg : (stdComponent v i).degree < (X ^ 2 - Polynomial.C (stdGamma i)).degree := by
      rw [Polynomial.degree_X_pow_sub_C (by decide), stdComponent]; compute_degree!
    rw [← (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg]
    exact Polynomial.modByMonic_eq_of_dvd_sub hmon (AdjoinRoot.mk_eq_mk.mp heq.symm)
  have hcomp (i : Fin 128) : stdComponent f i = stdComponent g i :=
    (hmod _ f i rfl).symm.trans (hmod _ g i (congrFun h i).symm)
  have hpair (i : Fin 128) : f[2 * i.val] = g[2 * i.val] ∧ f[2 * i.val + 1] = g[2 * i.val + 1] := by
    have h0 := congrArg (fun p => p.coeff 0) (hcomp i)
    have h1 := congrArg (fun p => p.coeff 1) (hcomp i)
    simp only [stdComponent, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_mul_X, zero_add, Polynomial.coeff_C_succ, ↓reduceIte] at h0 h1
    exact ⟨by simpa [zmodToZ_zToZMod] using congrArg zmodToZ h0,
      by simpa [zmodToZ_zToZMod] using congrArg zmodToZ h1⟩
  ext1 x hx
  have hp := hpair ⟨x / 2, by omega⟩
  by_cases hev : x % 2 = 0
  · simpa [show 2 * (x / 2) = x by omega] using hp.1
  · simpa [show 2 * (x / 2) + 1 = x by omega] using hp.2

private theorem backward_forward_q (len : ℕ) (hl : len ∈ [2, 4, 8, 16, 32, 64, 128])
    (c : Z q) (f : Rq) :
    backward (c • forward f len) len = (2 * c) • f := by
  have htable : ∀ len ∈ [2, 4, 8, 16, 32, 64, 128], ∀ b < 128 / len,
      zToZMod (zeta (256 / len - 1 - b)) * zToZMod (zeta (128 / len + b)) = -1 := by
    decide +kernel
  have hsmul (c : Z q) (f : Rq) (x : ℕ) : entry (c • f) x = c * entry f x := by
    by_cases h : x < 256 <;> simp [entry, h]
  ext1 x hx
  have hpos : 0 < 2 * len := by fin_cases hl <;> decide
  have hr := Nat.mod_lt x hpos
  have hb : 2 * len * (x / (2 * len)) + 2 * len ≤ 256 := by fin_cases hl <;> omega
  have hzeta := htable len hl (x / (2 * len)) (by fin_cases hl <;> omega)
  rw [← entry_eq, ← entry_eq, ← Nat.div_add_mod x (2 * len)]
  generalize x / (2 * len) = b at *
  generalize x % (2 * len) = r at *
  rw [backward, entry_layer_eq _ _ hr (by omega)]
  have hinj : Function.Injective (zToZMod (m := q)) :=
    Function.LeftInverse.injective zmodToZ_zToZMod
  refine hinj ?_
  have htwo : zToZMod (2 : Z q) = 2 := rfl
  split
  · rw [hsmul, hsmul, forward, add_assoc, entry_layer_eq _ _ hr (by omega),
      entry_layer_eq _ _ (by omega) (by omega)]
    simp only [*, ↓reduceIte, show ¬ r + len < len by omega,
      show 2 * len * b + (r + len) - len = 2 * len * b + r by omega,
      add_assoc, zToZMod_q_add, zToZMod_q_sub, zToZMod_q_mul]
    ring
  · rw [hsmul, hsmul, forward, Nat.add_sub_assoc (by omega), entry_layer_eq _ _ hr (by omega),
      entry_layer_eq _ (r - len) (by omega) (by omega)]
    simp only [show r - len < len by omega,
      show 2 * len * b + (r - len) + len = 2 * len * b + r by omega,
      Nat.add_sub_assoc (show len ≤ r by omega), *, ↓reduceIte,
      zToZMod_q_add, zToZMod_q_sub, zToZMod_q_mul]
    linear_combination (-2 * zToZMod c * zToZMod (entry f (2 * len * b + r))) * hzeta

/-- Left inverse of FIPS 203 NTT (`NTTinv (NTT f) = f`). -/
theorem nttinv_ntt (f : Rq) : NTTinv (NTT f) = f := by
  have hone (c : Z q) (h : c = 1) (g : Rq) : c • g = g := by subst h; ext1; simp
  rw [NTTinv_eq, NTT_eq]
  simp only [List.foldl]
  rw [← hone 1 rfl (forward _ 2)]
  iterate 7 rw [backward_forward_q _ (by decide)]
  ext1 i hi
  simp only [Vector.getElem_smul, smul_eq_mul, ← mul_assoc]
  exact (congrArg (· * _) (by decide +kernel)).trans (one_mul _)

private local instance {α n} [Finite α] : Finite (Vector α n) :=
  Finite.of_injective (fun v (i : Fin n) => v[i]) fun _ _ h =>
    Vector.ext fun i hi => congrFun h ⟨i, hi⟩

/-- Right inverse of FIPS 203 NTT (`NTT (NTTinv g) = g`). -/
theorem ntt_nttinv (g : Tq) : NTT (NTTinv g) = g :=
  Function.LeftInverse.rightInverse_of_surjective nttinv_ntt
    (Finite.surjective_of_injective (Function.LeftInverse.injective nttinv_ntt)) g

private noncomputable def stdReduce : StdRqRing →+* StdTqRing :=
  RingHom.pi fun i => AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _) (by
    rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_eq_zero, factorization_q]
    exact Finset.dvd_prod_of_mem (fun i => X ^ 2 - Polynomial.C (stdGamma i)) (Finset.mem_univ i))

private theorem stdReduce_rqElem (f : Rq) : stdReduce (rqElem f) = tqElem (NTT f) := by
  funext i
  rw [tqElem_NTT, stdReduce, RingHom.pi_apply, rqElem, AdjoinRoot.lift_mk,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

private theorem rqElem_add (f g : Rq) : rqElem (f + g) = rqElem f + rqElem g := by
  simp only [rqElem, stdPoly, ← map_add, ← Finset.sum_add_distrib]
  refine congrArg (AdjoinRoot.mk _) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.getElem_fin, Vector.getElem_add, zToZMod_q_add, map_add, add_mul]

private theorem rqElem_polyToRq_negacyclicMul (f g : Fin 256 → ZMod 3329) :
    rqElem (polyToRq (Cslib.negacyclicMul f g)) =
      rqElem (polyToRq f) * rqElem (polyToRq g) := by
  set α : StdRqRing := AdjoinRoot.root (X ^ 256 + 1 : (ZMod q)[X])
  have hα256 : α ^ 256 = -1 := by
    have h := AdjoinRoot.mk_self (f := (X ^ 256 + 1 : (ZMod q)[X]))
    simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
    exact eq_neg_of_add_eq_zero_left h
  have hform (u : Fin 256 → ZMod 3329) :
      rqElem (polyToRq u) = ∑ k : Fin 256, algebraMap (ZMod q) StdRqRing (u k) * α ^ k.val := by
    simp only [rqElem, stdPoly, polyToRq, Fin.getElem_fin, Vector.getElem_ofFn, zToZMod_zmodToZ,
      map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
    rfl
  rw [hform, hform, hform, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Cslib.negacyclicMul, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Reindex `k` by `(i + j) mod 256` via an explicit equivalence on `Fin 256`.
  let shift (j : Fin 256) : Fin 256 ≃ Fin 256 :=
    { toFun := fun i => if h : i.val + j.val < 256 then ⟨i.val + j.val, h⟩
        else ⟨i.val + j.val - 256, by omega⟩
      invFun := fun k => if h : j.val ≤ k.val then ⟨k.val - j.val, by omega⟩
        else ⟨256 + k.val - j.val, by omega⟩
      left_inv := fun i => by
        by_cases h1 : i.val + j.val < 256
        · simp only [h1, ↓reduceDIte, show j.val ≤ i.val + j.val by omega]
          apply Fin.ext; dsimp only; omega
        · simp only [h1, ↓reduceDIte, show ¬ j.val ≤ i.val + j.val - 256 by omega]
          apply Fin.ext; dsimp only; omega
      right_inv := fun k => by
        by_cases h1 : j.val ≤ k.val
        · simp only [h1, ↓reduceDIte, show k.val - j.val + j.val < 256 by omega]
          apply Fin.ext; dsimp only; omega
        · simp only [h1, ↓reduceDIte, show ¬ 256 + k.val - j.val + j.val < 256 by omega]
          apply Fin.ext; dsimp only; omega }
  rw [← (shift j).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [shift, Equiv.coe_fn_mk, Cslib.rotMatrix, Matrix.of_apply]
  by_cases hij : i.val + j.val < 256
  · have hge : j.val ≤ i.val + j.val := by omega
    have hidx : (⟨i.val + j.val - j.val, by omega⟩ : Fin 256) = i := by
      apply Fin.ext; dsimp only; omega
    simp only [hij, ↓reduceDIte, hge, hidx, map_mul, pow_add]
    ring
  · have hlt : ¬ j.val ≤ i.val + j.val - 256 := by omega
    have hidx : (⟨256 + (i.val + j.val - 256) - j.val, by omega⟩ : Fin 256) = i := by
      apply Fin.ext; dsimp only; omega
    simp only [hij, ↓reduceDIte, hlt, hidx, neg_mul, map_neg, map_mul]
    have hpow : α ^ i.val * α ^ j.val = - α ^ (i.val + j.val - 256) := by
      conv_lhs =>
        rw [← pow_add, show i.val + j.val = 256 + (i.val + j.val - 256) by omega,
          pow_add, hα256, neg_one_mul]
    calc -((algebraMap (ZMod q) StdRqRing (f i) * algebraMap (ZMod q) StdRqRing (g j)) *
            α ^ (i.val + j.val - 256))
        = algebraMap (ZMod q) StdRqRing (f i) * algebraMap (ZMod q) StdRqRing (g j) *
            (-α ^ (i.val + j.val - 256)) := by ring
      _ = algebraMap (ZMod q) StdRqRing (f i) * algebraMap (ZMod q) StdRqRing (g j) *
            (α ^ i.val * α ^ j.val) := by rw [← hpow]
      _ = algebraMap (ZMod q) StdRqRing (f i) * α ^ i.val *
            (algebraMap (ZMod q) StdRqRing (g j) * α ^ j.val) := by ring

/-- **Core NTT-to-Negacyclic Equivalence (FIPS 203 Section 4.3, Algorithms 9–12, Eq. 4.9):**
multiplying in the FIPS 203 NTT domain via `NTTinv (NTT f ×T NTT g)` equals `Cslib.negacyclicMul`
in `R_q = ℤ_3329[X] / (X^256 + 1)`. -/
theorem ntt_mul_equiv_negacyclicMul (f g : Fin 256 → ZMod 3329) :
    rqToPoly (NTTinv (NTT (polyToRq f) ×T NTT (polyToRq g))) = Cslib.negacyclicMul f g := by
  have hntt : NTT (polyToRq (Cslib.negacyclicMul f g)) =
      NTT (polyToRq f) ×T NTT (polyToRq g) := by
    refine tqElem_injective ?_
    rw [← stdReduce_rqElem, rqElem_polyToRq_negacyclicMul, map_mul, stdReduce_rqElem,
      stdReduce_rqElem, tqElem_mul]
  rw [← hntt, nttinv_ntt, rqToPoly_polyToRq]

/-- Equivalence of `NTTinv (f ×T g)` with `negacyclicMul (rqToPoly (NTTinv f)) (rqToPoly (NTTinv g))`. -/
theorem nttinv_mul_equiv_negacyclicMul (f g : Tq) :
    rqToPoly (NTTinv (f ×T g)) =
      Cslib.negacyclicMul (rqToPoly (NTTinv f)) (rqToPoly (NTTinv g)) := by
  rw [← ntt_mul_equiv_negacyclicMul, polyToRq_rqToPoly, polyToRq_rqToPoly, ntt_nttinv, ntt_nttinv]

/-- `NTTinv` preserves addition of NTT-domain vectors. -/
theorem nttinv_add (f g : Tq) : NTTinv (f + g) = NTTinv f + NTTinv g := by
  refine Function.LeftInverse.injective nttinv_ntt ?_
  rw [ntt_nttinv]
  refine tqElem_injective ?_
  rw [← stdReduce_rqElem, rqElem_add, map_add, stdReduce_rqElem, stdReduce_rqElem,
    ntt_nttinv, ntt_nttinv]
  funext i
  simp [tqElem, stdComponent, zToZMod_q_add, map_add, add_mul]
  ring

/-- `NTTinv` preserves zero. -/
theorem nttinv_zero : NTTinv 0 = 0 := by
  have h := nttinv_add 0 0
  have h0 : (0 : Tq) + 0 = 0 := by ext1 i hi; simp
  rw [h0] at h
  ext1 i hi
  have hi' := congrArg (fun v => v[i]) h
  simp only [Vector.getElem_add] at hi'
  have hzz : zToZMod (NTTinv 0)[i] = zToZMod (NTTinv 0)[i] + zToZMod (NTTinv 0)[i] := by
    rw [← zToZMod_q_add, ← hi']
  have hz : zToZMod (NTTinv 0)[i] = 0 := by
    have := sub_eq_zero.mpr hzz.symm
    simpa using this
  have hres := congrArg zmodToZ hz
  rw [zmodToZ_zToZMod] at hres
  exact hres.trans (by simp [zmodToZ])

/-- `NTTinv` commutes with finite `Standards.sum`. -/
theorem rqToPoly_nttinv_sum {k : ℕ} (u : Fin k → Tq) :
    rqToPoly (NTTinv (Standards.sum k u)) = ∑ j : Fin k, rqToPoly (NTTinv (u j)) := by
  induction k with
  | zero =>
    simp [Standards.sum, nttinv_zero]
  | succ k ih =>
    rw [sum_succ, nttinv_add, rqToPoly_add, ih, Fin.sum_univ_succ]

/-- `NTTinv` turns FIPS 203 `dot` (Eq. 2.14) into `Cslib.innerPoly`. -/
theorem dot_equiv_innerPoly {k : ℕ} (u v : Vector Tq k) :
    rqToPoly (NTTinv (dot u v)) =
      Cslib.innerPoly (fun j : Fin k => rqToPoly (NTTinv u[j]))
        (fun j : Fin k => rqToPoly (NTTinv v[j])) := by
  rw [dot, rqToPoly_nttinv_sum]
  simp only [Cslib.innerPoly, nttinv_mul_equiv_negacyclicMul]

/-- `NTTinv` turns FIPS 203 `mulVec` (Eq. 2.12) into `Cslib.Crypto.moduleSISMap`. -/
theorem mulVec_equiv_moduleSISMap {k : ℕ} (Â : Vector (Vector Tq k) k) (u : Vector Tq k)
    (i : Fin k) :
    rqToPoly (NTTinv (mulVec Â u)[i]) =
      Cslib.Crypto.moduleSISMap
        (Matrix.of fun r c : Fin k => rqToPoly (NTTinv Â[r][c]))
        (fun j : Fin k => rqToPoly (NTTinv u[j])) i := by
  simp only [mulVec, Fin.getElem_fin, Vector.getElem_ofFn, rqToPoly_nttinv_sum,
    Cslib.Crypto.moduleSISMap, Matrix.of_apply, nttinv_mul_equiv_negacyclicMul]

/-- `NTTinv` turns FIPS 203 `transposeMulVec` (Eq. 2.13) into `Cslib.Crypto.moduleSISMap Aᵀ`. -/
theorem transposeMulVec_equiv_moduleSISMap {k : ℕ} (Â : Vector (Vector Tq k) k) (u : Vector Tq k)
    (i : Fin k) :
    rqToPoly (NTTinv (transposeMulVec Â u)[i]) =
      Cslib.Crypto.moduleSISMap
        (Matrix.of fun r c : Fin k => rqToPoly (NTTinv Â[r][c])).transpose
        (fun j : Fin k => rqToPoly (NTTinv u[j])) i := by
  simp only [transposeMulVec, Fin.getElem_fin, Vector.getElem_ofFn, rqToPoly_nttinv_sum,
    Cslib.Crypto.moduleSISMap, Matrix.transpose_apply, Matrix.of_apply,
    nttinv_mul_equiv_negacyclicMul]

end NTTIsomorphism

/-! ### K-PKE Equivalence (Algorithms 13, 14, 15) -/

/-- Lift an NTT-domain matrix `Â : Vector (Vector Tq k) k` into coefficient-domain
`Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)` via `NTTinv`. -/
def nttMatrixToCoeff {P : Params} (h : P.IsStandard)
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k) :
    Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
  Matrix.of fun i j =>
    (ZMod.ringEquivCongr h.bounds.2.1.symm) ∘
      rqToPoly (NTTinv (Â[i.cast (params_standard_equiv P h).2.2.1][j.cast (params_standard_equiv P h).2.2.1])) ∘
      (finCongr h.bounds.1)

/-- Lift an NTT-domain polynomial vector `v : Vector Tq k` into coefficient-domain
`Fin P.k → Fin P.n → ZMod P.q` via `NTTinv`. -/
def nttVecToCoeff {P : Params} (h : P.IsStandard)
    (v : Vector Tq (stdParam P h).k) : Fin P.k → Fin P.n → ZMod P.q :=
  fun i =>
    (ZMod.ringEquivCongr h.bounds.2.1.symm) ∘
      rqToPoly (NTTinv v[i.cast (params_standard_equiv P h).2.2.1]) ∘
      (finCongr h.bounds.1)

/-- Lift a coefficient-domain polynomial `f : Rq` to `Fin P.n → ZMod P.q`. -/
def rqToParamPoly {P : Params} (h : P.IsStandard) (f : Rq) : Fin P.n → ZMod P.q :=
  (ZMod.ringEquivCongr h.bounds.2.1.symm) ∘ rqToPoly f ∘ (finCongr h.bounds.1)

/-- Convert a coefficient-domain `Fin P.n → ZMod P.q` back to `Standards.Fips203.Rq`. -/
def paramPolyToRq {P : Params} (h : P.IsStandard) (f : Fin P.n → ZMod P.q) : Rq :=
  polyToRq ((ZMod.ringEquivCongr h.bounds.2.1) ∘ f ∘ (finCongr h.bounds.1).symm)

private theorem rqToParamPoly_512 (h : mlkem512.IsStandard) (f : Rq) :
    rqToParamPoly h f = rqToPoly f := by
  funext x
  simp only [rqToParamPoly, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem rqToParamPoly_768 (h : mlkem768.IsStandard) (f : Rq) :
    rqToParamPoly h f = rqToPoly f := by
  funext x
  simp only [rqToParamPoly, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem rqToParamPoly_1024 (h : mlkem1024.IsStandard) (f : Rq) :
    rqToParamPoly h f = rqToPoly f := by
  funext x
  simp only [rqToParamPoly, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _

private theorem paramPolyToRq_512 (h : mlkem512.IsStandard) (f : Fin mlkem512.n → ZMod mlkem512.q) :
    paramPolyToRq h f = polyToRq f := by
  congr 1
private theorem paramPolyToRq_768 (h : mlkem768.IsStandard) (f : Fin mlkem768.n → ZMod mlkem768.q) :
    paramPolyToRq h f = polyToRq f := by
  congr 1
private theorem paramPolyToRq_1024 (h : mlkem1024.IsStandard) (f : Fin mlkem1024.n → ZMod mlkem1024.q) :
    paramPolyToRq h f = polyToRq f := by
  congr 1

private theorem nttVecToCoeff_512 (h : mlkem512.IsStandard) (v : Vector Tq (stdParam mlkem512 h).k) :
    nttVecToCoeff h v = fun i : Fin 2 => rqToPoly (NTTinv v[i]) := by
  funext i x
  simp only [nttVecToCoeff, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem nttVecToCoeff_768 (h : mlkem768.IsStandard) (v : Vector Tq (stdParam mlkem768 h).k) :
    nttVecToCoeff h v = fun i : Fin 3 => rqToPoly (NTTinv v[i]) := by
  funext i x
  simp only [nttVecToCoeff, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem nttVecToCoeff_1024 (h : mlkem1024.IsStandard) (v : Vector Tq (stdParam mlkem1024 h).k) :
    nttVecToCoeff h v = fun i : Fin 4 => rqToPoly (NTTinv v[i]) := by
  funext i x
  simp only [nttVecToCoeff, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _

private theorem nttMatrixToCoeff_512 (h : mlkem512.IsStandard)
    (Â : Vector (Vector Tq (stdParam mlkem512 h).k) (stdParam mlkem512 h).k) :
    nttMatrixToCoeff h Â = Matrix.of fun r c : Fin 2 => rqToPoly (NTTinv Â[r][c]) := by
  ext r c x
  simp only [nttMatrixToCoeff, Matrix.of_apply, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem nttMatrixToCoeff_768 (h : mlkem768.IsStandard)
    (Â : Vector (Vector Tq (stdParam mlkem768 h).k) (stdParam mlkem768 h).k) :
    nttMatrixToCoeff h Â = Matrix.of fun r c : Fin 3 => rqToPoly (NTTinv Â[r][c]) := by
  ext r c x
  simp only [nttMatrixToCoeff, Matrix.of_apply, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _
private theorem nttMatrixToCoeff_1024 (h : mlkem1024.IsStandard)
    (Â : Vector (Vector Tq (stdParam mlkem1024 h).k) (stdParam mlkem1024 h).k) :
    nttMatrixToCoeff h Â = Matrix.of fun r c : Fin 4 => rqToPoly (NTTinv Â[r][c]) := by
  ext r c x
  simp only [nttMatrixToCoeff, Matrix.of_apply, Function.comp_apply, finCongr_apply]
  exact ringEquivCongr_self _ _

/-- **K-PKE.KeyGen Equivalence (FIPS 203 Algorithm 13):**
For any standard parameter set (`ML-KEM-512/768/1024`), any FIPS 202 oracle `F`, and any seed `d`
whose matrix expansion `Expands ρ Â` terminates, the coefficient-domain `moduleLWEKeyGen A s e`
computed on `A = NTTinv(Â)` and `s, e = SamplePolyCBD_{η₁}(PRF_{η₁}(σ, ·))` produces the exact
`NTTinv` image of `K_PKE.KeyGen d`'s serialized `t̂` and `ŝ`. -/
theorem kpke_keyGen_equiv (F : Standards.Fips202.Functions) {P : Params} (h : P.IsStandard)
    (d : 𝔹 32) (ekPKE : 𝔹 (384 * (stdParam P h).k + 32)) (dkPKE : 𝔹 (384 * (stdParam P h).k))
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k)
    (hA : @Expands (stdParam P h) F (@G F (d ++ [BitVec.ofNat 8 (stdParam P h).k])).1 Â)
    (hkg : @K_PKE.KeyGen (stdParam P h) F d = some (ekPKE, dkPKE)) :
    letI : ParameterSet := stdParam P h
    letI : Standards.Fips202.Functions := F
    let (ρ, σ) := G (d ++ [BitVec.ofNat 8 k])
    let A := nttMatrixToCoeff h Â
    let s : SecretKey P := fun i => rqToParamPoly h (noise η₁ σ i.val)
    let e : SecretKey P := fun i => rqToParamPoly h (noise η₁ σ (k + i.val))
    let pk := moduleLWEKeyGen A s e
    ekPKE = ByteEncode.vec 12 (Vector.ofFn fun i : Fin k =>
        NTT (paramPolyToRq h (pk.2 (i.cast (params_standard_equiv P h).2.2.1.symm)))) ++ ρ ∧
    dkPKE = ByteEncode.vec 12 (Vector.ofFn fun i : Fin k =>
        NTT (paramPolyToRq h (s (i.cast (params_standard_equiv P h).2.2.1.symm)))) := by
  let _ : ParameterSet := stdParam P h
  let _ : Standards.Fips202.Functions := F
  rw [KeyGen_eq] at hkg
  have hexp : expand (G (d ++ [BitVec.ofNat 8 k])).1 = some Â := (expand_eq_some ..).mpr hA
  simp only [hexp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkg
  obtain ⟨rfl, rfl⟩ := hkg
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl <;>
  · refine ⟨congrArg (· ++ _) (congrArg (ByteEncode.vec 12) ?_),
      congrArg (ByteEncode.vec 12) ?_⟩
    · ext1 i hi
      set σ := (G (d ++ [BitVec.ofNat 8 k])).2
      have hmv := mulVec_equiv_moduleSISMap Â (Vector.ofFn fun j => NTT (noise η₁ σ j.val)) ⟨i, hi⟩
      rw [Fin.getElem_fin] at hmv
      have hadd : rqToPoly (NTTinv (mulVec Â (Vector.ofFn fun j => NTT (noise η₁ σ j.val)))[i]) +
          rqToPoly (noise η₁ σ (k + i)) =
          rqToPoly (NTTinv ((mulVec Â (Vector.ofFn fun j => NTT (noise η₁ σ j.val)))[i] +
            NTT (noise η₁ σ (k + i)))) := by
        rw [nttinv_add, rqToPoly_add, nttinv_ntt]
      have hgoal : (moduleSISMap (Matrix.of fun r c => rqToPoly (NTTinv Â[r][c]))
            (fun j => rqToPoly (noise η₁ σ j.val)) ⟨i, hi⟩ + rqToPoly (noise η₁ σ (k + i))) =
          rqToPoly (NTTinv ((mulVec Â (Vector.ofFn fun j => NTT (noise η₁ σ j.val)))[i] +
            NTT (noise η₁ σ (k + i)))) := by
        rw [← hadd, hmv]
        refine congrArg (· + _) (congrArg (fun v => moduleSISMap _ v ⟨i, hi⟩) ?_)
        funext j
        simp [nttinv_ntt]
      have hgoal' := congrArg polyToRq hgoal
      rw [polyToRq_rqToPoly] at hgoal'
      have harg := congrArg NTT hgoal'
      rw [ntt_nttinv] at harg
      simp only [Vector.getElem_add, Vector.getElem_ofFn]
      rw [← harg]
      refine congrArg NTT ?_
      simp only [moduleLWEKeyGen]
      try rw [paramPolyToRq_512]
      try rw [paramPolyToRq_768]
      try rw [paramPolyToRq_1024]
      try rw [nttMatrixToCoeff_512]
      try rw [nttMatrixToCoeff_768]
      try rw [nttMatrixToCoeff_1024]
      simp only [rqToParamPoly_512, rqToParamPoly_768, rqToParamPoly_1024]
      rfl
    · ext1 i hi
      simp only [Vector.getElem_ofFn]
      try rw [paramPolyToRq_512]
      try rw [paramPolyToRq_768]
      try rw [paramPolyToRq_1024]
      try rw [rqToParamPoly_512]
      try rw [rqToParamPoly_768]
      try rw [rqToParamPoly_1024]
      refine congrArg NTT ?_
      exact (polyToRq_rqToPoly _).symm

/-- **K-PKE.Encrypt Equivalence (FIPS 203 Algorithm 14):**
For any standard parameter set (`ML-KEM-512/768/1024`), any FIPS 202 oracle `F`, any `ekPKE`,
message `m`, and coins seed `r` with `Expands ρ Â`, `Cslib.Crypto.MLKEM.encrypt` followed by
`byteEncodeCiphertext` equals `Standards.Fips203.K_PKE.Encrypt ekPKE m r` byte-for-byte. -/
theorem kpke_encrypt_equiv (F : Standards.Fips202.Functions) {P : Params} (h : P.IsStandard)
    (ekPKE : 𝔹 (384 * (stdParam P h).k + 32)) (m r : 𝔹 32)
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k)
    (hA : @Expands (stdParam P h) F (slice ekPKE (384 * (stdParam P h).k) (384 * (stdParam P h).k + 32)) Â) :
    letI : ParameterSet := stdParam P h
    letI : Standards.Fips202.Functions := F
    let pk : PublicKey P :=
      (nttMatrixToCoeff h Â, nttVecToCoeff h (ByteDecode.vec 12 (slice ekPKE 0 (384 * k))))
    let coins : Coins P :=
      (fun i => rqToParamPoly h (noise η₁ r i.val),
       fun i => rqToParamPoly h (noise η₂ r (k + i.val)),
       rqToParamPoly h (noise η₂ r (2 * k)))
    K_PKE.Encrypt ekPKE m r =
      some ((fixedBytesToVec (byteEncodeCiphertext h
        (encrypt P pk (seed32ToMsgBits h (vecToFixedBytes m)) coins))).cast (ctLen_eq h)) := by
  let _ : ParameterSet := stdParam P h
  let _ : Standards.Fips202.Functions := F
  have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
  have hmsg := messagePoly_equiv h m
  set th : Vector Tq k := ByteDecode.vec 12 (slice ekPKE 0 (384 * k))
  rw [Encrypt_eq, (expand_eq_some ..).mpr hA, Option.map_some, Option.some.injEq,
    byteEncodeCiphertext_equiv]
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl <;>
  · refine congrArg (fun v => Vector.cast _ v) ?_
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine congrArg (ByteEncode.vec du) ?_
      ext1 i hi
      ext1 j hj
      simp only [Vector.getElem_ofFn, Vector.getElem_map, encrypt, compressCiphertext, encryptRaw,
        compressPoly_apply, nttMatrixToCoeff_512, nttMatrixToCoeff_768, nttMatrixToCoeff_1024,
        rqToParamPoly_512, rqToParamPoly_768, rqToParamPoly_1024]
      have hu : rqToPoly ((transposeMulVec Â (Vector.ofFn fun l : Fin k => NTT (noise η₁ r l.val))).map NTTinv +
            Vector.ofFn fun l : Fin k => noise η₂ r (k + l.val))[i] =
          moduleSISMap (Matrix.of fun r c : Fin k => rqToPoly (NTTinv Â[r][c])).transpose
            (fun l : Fin k => rqToPoly (noise η₁ r l.val)) ⟨i, hi⟩ +
            rqToPoly (noise η₂ r (k + i)) := by
        have htr := transposeMulVec_equiv_moduleSISMap Â
          (Vector.ofFn fun l : Fin k => NTT (noise η₁ r l.val)) ⟨i, hi⟩
        rw [Fin.getElem_fin] at htr
        rw [Vector.getElem_add, rqToPoly_add, Vector.getElem_map, Vector.getElem_ofFn, htr]
        refine congrArg (· + _) (congrArg (fun v => moduleSISMap _ v ⟨i, hi⟩) ?_)
        funext l
        simp only [Fin.getElem_fin, Vector.getElem_ofFn, nttinv_ntt]
      have hju := congrFun hu ⟨j, hj⟩
      have hcomp := compress_equiv du
        ((moduleSISMap (Matrix.of fun r c : Fin k => rqToPoly (NTTinv Â[r][c])).transpose
          (fun l : Fin k => rqToPoly (noise η₁ r l.val)) ⟨i, hi⟩ +
          rqToPoly (noise η₂ r (k + i))) ⟨j, hj⟩)
      have hz := (congrArg zmodToZ hju).symm
      rw [rqToPoly, Fin.getElem_fin, zmodToZ_zToZMod] at hz
      rw [hz] at hcomp
      apply Fin.ext
      exact (congrArg Fin.val hcomp).symm
    · refine congrArg (ByteEncode dv) ?_
      ext1 j hj
      simp only [Vector.getElem_ofFn, Vector.getElem_map, encrypt, compressCiphertext, encryptRaw,
        compressPoly_apply, rqToParamPoly_512, rqToParamPoly_768, rqToParamPoly_1024, Pi.add_apply]
      try simp only [nttVecToCoeff_512]
      try simp only [nttVecToCoeff_768]
      try simp only [nttVecToCoeff_1024]
      let msgP : Fin 256 → ZMod 3329 := fun x => messagePoly _ (seed32ToMsgBits h (vecToFixedBytes m)) x
      have hv : rqToPoly (NTTinv (dot th (Vector.ofFn fun l : Fin k => NTT (noise η₁ r l.val))) +
            noise η₂ r (2 * k) + (ByteDecode 1 m).map (Decompress 1)) =
          innerPoly (fun l : Fin k => rqToPoly (NTTinv th[l]))
            (fun l : Fin k => rqToPoly (noise η₁ r l.val)) +
            rqToPoly (noise η₂ r (2 * k)) + msgP := by
        rw [rqToPoly_add, rqToPoly_add, dot_equiv_innerPoly]
        refine congrArg₂ (· + ·) (congrArg (· + _) (congrArg (innerPoly _) ?_)) ?_
        · funext l
          simp only [Fin.getElem_fin, Vector.getElem_ofFn, nttinv_ntt]
        · funext x
          have hx := congrArg (fun v => v[x.val]) hmsg
          simp only [Vector.getElem_ofFn] at hx
          have hx' := congrArg zToZMod hx.symm
          simp only [rqToPoly, Fin.getElem_fin, zToZMod] at hx' ⊢
          exact hx'.trans (ZMod.natCast_zmod_val (msgP x))
      have hjv := congrFun hv ⟨j, hj⟩
      have hcomp := compress_equiv dv
        ((innerPoly (fun l : Fin k => rqToPoly (NTTinv th[l]))
          (fun l : Fin k => rqToPoly (noise η₁ r l.val)) +
          rqToPoly (noise η₂ r (2 * k)) + msgP) ⟨j, hj⟩)
      have hz := (congrArg zmodToZ hjv).symm
      rw [rqToPoly, Fin.getElem_fin, zmodToZ_zToZMod] at hz
      rw [hz] at hcomp
      apply Fin.ext
      exact (congrArg Fin.val hcomp).symm

/-- **K-PKE.Decrypt Equivalence (FIPS 203 Algorithm 15):**
For any standard parameter set (`ML-KEM-512/768/1024`), any `dkPKE` and ciphertext `c`,
`Cslib.Crypto.MLKEM.decrypt` on `s = NTTinv(ByteDecode_12(dkPKE))` and `byteDecodeCiphertext c`
equals `Standards.Fips203.K_PKE.Decrypt dkPKE c` byte-for-byte (unconditionally, with zero
termination or hash preconditions!). -/
theorem kpke_decrypt_equiv {P : Params} (h : P.IsStandard)
    (dkPKE : 𝔹 (384 * (stdParam P h).k))
    (c : 𝔹 (32 * ((stdParam P h).du * (stdParam P h).k + (stdParam P h).dv))) :
    letI : ParameterSet := stdParam P h
    let s : SecretKey P := nttVecToCoeff h (ByteDecode.vec 12 dkPKE)
    K_PKE.Decrypt dkPKE c =
      fixedBytesToVec (msgBitsToSeed32 h
        (decrypt P s (byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))))) := by
  let _ : ParameterSet := stdParam P h
  have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
  have hdec := byteDecodeCiphertext_equiv h c
  dsimp only
  rw [K_PKE.Decrypt, msgBitsToSeed32_equiv]
  refine congrArg (ByteEncode 1) ?_
  rcases show P = mlkem512 ∨ P = mlkem768 ∨ P = mlkem1024 from h with rfl | rfl | rfl <;>
  · ext1 j hj
    set ct := byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))
    simp only [Vector.getElem_map, Vector.getElem_ofFn, decrypt]
    try simp only [nttVecToCoeff_512]
    try simp only [nttVecToCoeff_768]
    try simp only [nttVecToCoeff_1024]
    have hw : rqToPoly ((ByteDecode dv (slice c (32 * du * k) (32 * (du * k + dv)))).map (Decompress dv) -
          NTTinv (dot (ByteDecode.vec 12 dkPKE)
            (((ByteDecode.vec du (slice c 0 (32 * du * k))).map (·.map (Decompress du))).map NTT))) =
        (decompressCiphertext _ ct).2 -
          innerPoly (decompressCiphertext _ ct).1 (fun l : Fin k => rqToPoly (NTTinv (ByteDecode.vec 12 dkPKE)[l])) := by
      rw [rqToPoly_sub, dot_equiv_innerPoly, innerPoly_comm]
      refine congrArg₂ (· - ·) ?_ ?_
      · rw [← hdec.2]
        funext x
        simp only [decompressCiphertext, rqToPoly, Fin.getElem_fin,
          Vector.getElem_map, Vector.getElem_ofFn]
        have hd := decompress_equiv dv (ct.2 x)
        exact (congrArg zToZMod hd).symm.trans (zToZMod_zmodToZ _)
      · rw [← hdec.1]
        refine congrArg (fun u => innerPoly u _) ?_
        funext l x
        simp only [decompressCiphertext, Fin.getElem_fin,
          Vector.getElem_map, Vector.getElem_ofFn, nttinv_ntt, rqToPoly]
        have hd := decompress_equiv du (ct.1 l x)
        exact (congrArg zToZMod hd).symm.trans (zToZMod_zmodToZ _)
    have hcomp := compress_equiv 1
      (rqToPoly ((ByteDecode dv (slice c (32 * du * k) (32 * (du * k + dv)))).map (Decompress dv) -
        NTTinv (dot (ByteDecode.vec 12 dkPKE)
          (((ByteDecode.vec du (slice c 0 (32 * du * k))).map (·.map (Decompress du))).map NTT))) ⟨j, hj⟩)
    rw [rqToPoly, Fin.getElem_fin, zmodToZ_zToZMod] at hcomp
    have hcomp' : zmodToZ (compress 3329 1 (((decompressCiphertext _ ct).2 -
        innerPoly (decompressCiphertext _ ct).1 (fun l : Fin k => rqToPoly (NTTinv (ByteDecode.vec 12 dkPKE)[l]))) ⟨j, hj⟩)) =
      Compress 1 ((ByteDecode dv (slice c (32 * du * k) (32 * (du * k + dv)))).map (Decompress dv) -
        NTTinv (dot (ByteDecode.vec 12 dkPKE)
          (((ByteDecode.vec du (slice c 0 (32 * du * k))).map (·.map (Decompress du))).map NTT)))[j] :=
      (congrArg (fun x => zmodToZ (compress 3329 1 x)) (congrFun hw ⟨j, hj⟩)).symm.trans hcomp
    rw [← hcomp']
    set z : ZMod (2 ^ 1) := compress 3329 1 (((decompressCiphertext _ ct).2 -
      innerPoly (decompressCiphertext _ ct).1 (fun l : Fin k => rqToPoly (NTTinv (ByteDecode.vec 12 dkPKE)[l]))) ⟨j, hj⟩)
    have hlt := ZMod.val_lt z
    have hval1 : (1 : ZMod (2 ^ 1)).val = 1 := rfl
    have hcases : z.val = 0 ∨ z.val = 1 := by omega
    rcases hcases with h0 | h1
    · have hne : z ≠ 1 := fun heq => by rw [heq, hval1] at h0; exact Nat.zero_ne_one h0.symm
      change zmodToZ z = if decide (z = 1) = true then (1 : Z (2 ^ 1)) else 0
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Fin.ext h0
    · have heq : z = 1 := ZMod.val_injective (2 ^ 1) (h1.trans hval1.symm)
      change zmodToZ z = if decide (z = 1) = true then (1 : Z (2 ^ 1)) else 0
      simp only [heq, decide_true, ↓reduceIte]
      rfl

/-! ## Section 6: ML-KEM Transform Equivalence (Algorithms 16–18) -/

/-- Concrete FIPS 203 coin-and-key derivation oracle `G` lifted to `Cslib.Crypto.MLKEM.kemDecaps`'s
type signature `(Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P`, parameterized
over any `Standards.Fips202.Functions` instance `F`. -/
def fips203G (F : Standards.Fips202.Functions) {P : Params} (h : P.IsStandard) :
    (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P :=
  letI : ParameterSet := stdParam P h
  letI : Standards.Fips202.Functions := F
  fun (mBits, hBits) =>
    let mBytes : 𝔹 32 := fixedBytesToVec (msgBitsToSeed32 h mBits)
    let hBytes : 𝔹 32 := fixedBytesToVec ((Keccak.fixedBytesEquivBitsLE 32).symm hBits)
    let (K, r) := G (mBytes ++ hBytes)
    (Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes K),
     (fun i => rqToParamPoly h (noise η₁ r i.val),
      fun i => rqToParamPoly h (noise η₂ r (k + i.val)),
      rqToParamPoly h (noise η₂ r (2 * k))))

/-- Concrete FIPS 203 implicit-rejection oracle `J` lifted to `Cslib.Crypto.MLKEM.kemDecaps`'s
type signature `(Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool`, parameterized over `F`. -/
def fips203J (F : Standards.Fips202.Functions) {P : Params} (h : P.IsStandard) :
    (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool :=
  letI : Standards.Fips202.Functions := F
  fun (zBits, ct) =>
    let zBytes : 𝔹 32 := fixedBytesToVec ((Keccak.fixedBytesEquivBitsLE 32).symm zBits)
    let cBytes : Bytes := bytesToStd (encodeCiphertextBytes h ct)
    Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes (J (zBytes.toList ++ cBytes)))

/-- **ML-KEM.KeyGen_internal Equivalence (FIPS 203 Algorithm 16):**
For any standard parameter set (`ML-KEM-512/768/1024`), any FIPS 202 oracle `F`, and any seeds
`d, z` with `Expands ρ Â` and `ML_KEM.KeyGen_internal d z = some (ek, dk)`:
1. `ek` equals `ByteEncode_12(NTT(pk.2)) ++ ρ` where `pk = moduleLWEKeyGen A s e`;
2. `dk = dkPKE ++ ek ++ H(ek) ++ z` where `dkPKE = ByteEncode_12(NTT(s))`;
3. `ek` and `dk` pass FIPS 203 Section 7.2 `EncapsulationKeyCheck` and Section 7.3
   `DecapsulationKeyCheck` (`H(ek) = dk[768k+32 : 768k+64]`). -/
theorem mlkem_keyGen_internal_equiv (F : Standards.Fips202.Functions) {P : Params}
    (h : P.IsStandard) (d z : 𝔹 32) (ek : 𝔹 (384 * (stdParam P h).k + 32))
    (dk : 𝔹 (768 * (stdParam P h).k + 96))
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k)
    (hA : @Expands (stdParam P h) F (@G F (d ++ [BitVec.ofNat 8 (stdParam P h).k])).1 Â)
    (hkg : @ML_KEM.KeyGen_internal (stdParam P h) F d z = some (ek, dk)) :
    letI : ParameterSet := stdParam P h
    letI : Standards.Fips202.Functions := F
    let (ρ, σ) := G (d ++ [BitVec.ofNat 8 k])
    let A := nttMatrixToCoeff h Â
    let s : SecretKey P := fun i => rqToParamPoly h (noise η₁ σ i.val)
    let e : SecretKey P := fun i => rqToParamPoly h (noise η₁ σ (k + i.val))
    let pk := moduleLWEKeyGen A s e
    let dkPKE := ByteEncode.vec 12 (Vector.ofFn fun i : Fin k =>
      NTT (paramPolyToRq h (s (i.cast (params_standard_equiv P h).2.2.1.symm))))
    ek = ByteEncode.vec 12 (Vector.ofFn fun i : Fin k =>
        NTT (paramPolyToRq h (pk.2 (i.cast (params_standard_equiv P h).2.2.1.symm)))) ++ ρ ∧
    dk = (dkPKE ++ ek ++ H ek ++ z).cast (by omega) ∧
    EncapsulationKeyCheck ek = some ek ∧
    DecapsulationKeyCheck dk = some dk := by
  let _ : ParameterSet := stdParam P h
  let _ : Standards.Fips202.Functions := F
  have hchk := KeyGen_checks hkg
  simp only [ML_KEM.KeyGen_internal, bind_pure_comp, Option.map_eq_map, Option.map_eq_some_iff,
    Prod.mk.injEq] at hkg
  obtain ⟨⟨ekPKE, dkPKE⟩, hkpke, rfl, rfl⟩ := hkg
  obtain ⟨hek, hdk⟩ := kpke_keyGen_equiv F h d ekPKE dkPKE Â hA hkpke
  exact ⟨hek, by rw [hdk], hchk.1, hchk.2⟩

/-- **ML-KEM.Encaps_internal Equivalence (FIPS 203 Algorithm 17):**
For any standard parameter set (`ML-KEM-512/768/1024`), any FIPS 202 oracle `F`, any encapsulation
key `ek` whose matrix expansion `Expands ρ Â` terminates, and any 32-byte randomness `m`, the
deterministic encapsulation core of `MLKEMTransform.encapsWith` / `kemEncaps` instantiated with
`fips203G` and `H` matches `Standards.Fips203.ML_KEM.Encaps_internal ek m` bit-for-bit (up to the
output pair ordering `(ct, K)` vs `(K, c)`). -/
theorem mlkem_encaps_internal_equiv (F : Standards.Fips202.Functions) {P : Params}
    (h : P.IsStandard) (ek : 𝔹 (384 * (stdParam P h).k + 32)) (m : 𝔹 32)
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k)
    (hA : @Expands (stdParam P h) F (slice ek (384 * (stdParam P h).k) (384 * (stdParam P h).k + 32)) Â) :
    letI : ParameterSet := stdParam P h
    letI : Standards.Fips202.Functions := F
    let pk : PublicKey P :=
      (nttMatrixToCoeff h Â, nttVecToCoeff h (ByteDecode.vec 12 (slice ek 0 (384 * k))))
    let mBits := seed32ToMsgBits h (vecToFixedBytes m)
    let hBits := Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes (H ek))
    let derived := fips203G F h (mBits, hBits)
    let ct := encrypt P pk mBits derived.2
    ML_KEM.Encaps_internal ek m =
      some (fixedBytesToVec ((Keccak.fixedBytesEquivBitsLE 32).symm derived.1),
        (fixedBytesToVec (byteEncodeCiphertext h ct)).cast (ctLen_eq h)) := by
  let _ : ParameterSet := stdParam P h
  let _ : Standards.Fips202.Functions := F
  simp only [ML_KEM.Encaps_internal, fips203G, msgBitsToSeed32_seed32ToMsgBits,
    fixedBytesToVec_vecToFixedBytes, Equiv.symm_apply_apply]
  have henc := kpke_encrypt_equiv F h ek m (G (m ++ H ek)).2 Â hA
  rw [henc]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **ML-KEM.Decaps_internal Equivalence (FIPS 203 Algorithm 18):**
For any standard parameter set (`ML-KEM-512/768/1024`), any FIPS 202 oracle `F`, any decapsulation
key `dk` whose embedded `ekPKE` satisfies `Expands ρ Â`, and any ciphertext `c`,
`Cslib.Crypto.MLKEM.kemDecaps` (`MLKEMTransform.decapsWith`) instantiated with `fips203G` and
`fips203J` matches `Standards.Fips203.ML_KEM.Decaps_internal dk c` bit-for-bit across both the
acceptance branch and the implicit-rejection (`J(z ‖ c)`) branch. -/
theorem mlkem_decaps_internal_equiv (F : Standards.Fips202.Functions) {P : Params}
    (h : P.IsStandard) (dk : 𝔹 (768 * (stdParam P h).k + 96))
    (c : 𝔹 (32 * ((stdParam P h).du * (stdParam P h).k + (stdParam P h).dv)))
    (Â : Vector (Vector Tq (stdParam P h).k) (stdParam P h).k)
    (hA : @Expands (stdParam P h) F
      (slice (slice dk (384 * (stdParam P h).k) (768 * (stdParam P h).k + 32) : 𝔹 (384 * (stdParam P h).k + 32))
        (384 * (stdParam P h).k) (384 * (stdParam P h).k + 32)) Â) :
    letI : ParameterSet := stdParam P h
    letI : Standards.Fips202.Functions := F
    haveI : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
    let dkPKE : 𝔹 (384 * k) := slice dk 0 (384 * k)
    let ekPKE : 𝔹 (384 * k + 32) := slice dk (384 * k) (768 * k + 32)
    let hEK : 𝔹 32 := slice dk (768 * k + 32) (768 * k + 64)
    let z : 𝔹 32 := slice dk (768 * k + 64) (768 * k + 96)
    let dkCslib : Cslib.Crypto.MLKEM.DecapsKey P :=
      { sk := nttVecToCoeff h (ByteDecode.vec 12 dkPKE)
        pk := (nttMatrixToCoeff h Â, nttVecToCoeff h (ByteDecode.vec 12 (slice ekPKE 0 (384 * k))))
        pkHash := Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes hEK)
        seed := Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes z) }
    ML_KEM.Decaps_internal dk c =
      some (fixedBytesToVec ((Keccak.fixedBytesEquivBitsLE 32).symm
        (kemDecaps P (fips203G F h) (fips203J F h) dkCslib
          (byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm)))))) := by
  let _ : ParameterSet := stdParam P h
  let _ : Standards.Fips202.Functions := F
  have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
  set dkPKE : 𝔹 (384 * k) := slice dk 0 (384 * k)
  set ekPKE : 𝔹 (384 * k + 32) := slice dk (384 * k) (768 * k + 32)
  set hEK : 𝔹 32 := slice dk (768 * k + 32) (768 * k + 64)
  set z : 𝔹 32 := slice dk (768 * k + 64) (768 * k + 96)
  set ct := byteDecodeCiphertext h (vecToFixedBytes (c.cast (ctLen_eq h).symm))
  set dkCslib : Cslib.Crypto.MLKEM.DecapsKey P :=
    { sk := nttVecToCoeff h (ByteDecode.vec 12 dkPKE)
      pk := (nttMatrixToCoeff h Â, nttVecToCoeff h (ByteDecode.vec 12 (slice ekPKE 0 (384 * k))))
      pkHash := Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes hEK)
      seed := Keccak.fixedBytesEquivBitsLE 32 (vecToFixedBytes z) }
  have hdecEq : K_PKE.Decrypt dkPKE c =
      fixedBytesToVec (msgBitsToSeed32 h (decrypt P dkCslib.sk ct)) :=
    kpke_decrypt_equiv h dkPKE c
  have hkem := MLKEMTransform.decapsWith_eq (toExplicitCoinPKE P) (fips203G F h) (fips203J F h)
    dkCslib ct (m' := decrypt P dkCslib.sk ct) rfl
  change ML_KEM.Decaps_internal dk c =
    some (fixedBytesToVec ((Keccak.fixedBytesEquivBitsLE 32).symm
      (MLKEMTransform.decapsWith (toExplicitCoinPKE P) (fips203G F h) (fips203J F h) dkCslib ct)))
  rw [hkem]
  simp only [ML_KEM.Decaps_internal, toExplicitCoinPKE, fips203G, fips203J, dkCslib,
    Equiv.symm_apply_apply, fixedBytesToVec_vecToFixedBytes]
  have hm' : K_PKE.Decrypt dkPKE c = fixedBytesToVec (msgBitsToSeed32 h (decrypt P (nttVecToCoeff h (ByteDecode.vec 12 dkPKE)) ct)) :=
    hdecEq
  set mStd : 𝔹 32 := fixedBytesToVec (msgBitsToSeed32 h (decrypt P (nttVecToCoeff h (ByteDecode.vec 12 dkPKE)) ct))
  have henc := kpke_encrypt_equiv F h ekPKE mStd (G (mStd ++ hEK)).2 Â hA
  have hms : seed32ToMsgBits h (vecToFixedBytes mStd) = decrypt P (nttVecToCoeff h (ByteDecode.vec 12 dkPKE)) ct := by
    simp [mStd, seed32ToMsgBits_msgBitsToSeed32]
  rw [hms] at henc
  rw [hm', henc]
  simp only [Option.bind_eq_bind, Option.bind_some]
  set ct' := encrypt P (nttMatrixToCoeff h Â, nttVecToCoeff h (ByteDecode.vec 12 (slice ekPKE 0 (384 * k))))
    (decrypt P (nttVecToCoeff h (ByteDecode.vec 12 dkPKE)) ct)
    (fun i => rqToParamPoly h (noise η₁ (G (mStd ++ hEK)).2 i.val),
     fun i => rqToParamPoly h (noise η₂ (G (mStd ++ hEK)).2 (k + i.val)),
     rqToParamPoly h (noise η₂ (G (mStd ++ hEK)).2 (2 * k)))
  have hctIff : ct' = ct ↔ c = (fixedBytesToVec (byteEncodeCiphertext h ct')).cast (ctLen_eq h) := by
    constructor
    · intro heq
      rw [heq]
      simp [ct, byteEncodeCiphertext_byteDecodeCiphertext]
    · intro hceq
      have hfb : byteEncodeCiphertext h ct' = vecToFixedBytes (c.cast (ctLen_eq h).symm) := by
        rw [hceq]
        simp
      have := congrArg (byteDecodeCiphertext h) hfb
      simpa [ct, byteDecodeCiphertext_byteEncodeCiphertext] using this
  by_cases hre : ct' = ct
  · have hcEq : c = (fixedBytesToVec (byteEncodeCiphertext h ct')).cast (ctLen_eq h) := hctIff.mp hre
    simp [hre, hcEq]
    rfl
  · have hcNe : c ≠ (fixedBytesToVec (byteEncodeCiphertext h ct')).cast (ctLen_eq h) :=
      fun heq => hre (hctIff.mpr heq)
    have hcBytes : bytesToStd (encodeCiphertextBytes h ct) = c.toList := by
      simp [encodeCiphertextBytes, ct, byteEncodeCiphertext_byteDecodeCiphertext, Vector.toList_cast]
    simp [hre, hcNe, hcBytes]
    rfl

/-! ## Section 7: Concrete Wire-Level Divergence Counterexample (Missing NTT in `ByteEncoding` / `MLKEMAdapter`) -/

/-- The constant polynomial `1 ∈ R_q` (`1` at degree 0, `0` elsewhere). -/
def oneRq : Rq := Vector.ofFn fun i : Fin 256 => if i.val = 0 then (1 : Z q) else 0

/-- **Concrete Counterexample 1:** `NTT(1) ≠ 1` in `ℤ_3329^{256}`, because `1 mod (X^2 - γ_i) = 1`
in all 128 quadratic CRT slots, so `(NTT oneRq)[2] = 1 ≠ 0 = oneRq[2]`. -/
theorem ntt_one_ne_one :
    (NTT oneRq)[2] = 1 ∧ oneRq[2] = 0 ∧ NTT oneRq ≠ oneRq := by
  have h1 : (NTT oneRq)[2] = 1 := by
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by decide)
    have helem := tqElem_NTT oneRq ⟨1, by decide⟩
    have hpoly : stdPoly oneRq = 1 := by
      rw [stdPoly, Finset.sum_eq_single (0 : Fin 256)]
      · simp [oneRq, zToZMod]
      · intro j _ hj
        simp [oneRq, hj, zToZMod]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hpoly, map_one] at helem
    have hcomp : stdComponent (NTT oneRq) ⟨1, by decide⟩ = 1 := by
      have hmon : (X ^ 2 - Polynomial.C (stdGamma ⟨1, by decide⟩)).Monic :=
        Polynomial.monic_X_pow_sub_C _ (by decide)
      have hdeg : (stdComponent (NTT oneRq) ⟨1, by decide⟩).degree <
          (X ^ 2 - Polynomial.C (stdGamma ⟨1, by decide⟩)).degree := by
        rw [Polynomial.degree_X_pow_sub_C (by decide), stdComponent]; compute_degree!
      have hdeg1 : (1 : (ZMod q)[X]).degree <
          (X ^ 2 - Polynomial.C (stdGamma ⟨1, by decide⟩)).degree := by
        rw [Polynomial.degree_X_pow_sub_C (by decide)]; compute_degree!
      rw [← (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg,
        ← (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg1]
      exact Polynomial.modByMonic_eq_of_dvd_sub hmon (AdjoinRoot.mk_eq_mk.mp helem)
    have hc0 := congrArg (fun p => p.coeff 0) hcomp
    simp only [stdComponent, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_mul_X, Nat.zero_ne_one, ↓reduceIte, add_zero,
      AddMonoidAlgebra.coeff_one_zero] at hc0
    have hres := congrArg zmodToZ hc0
    rw [zmodToZ_zToZMod] at hres
    exact hres
  have h0 : oneRq[2] = 0 := by simp [oneRq]
  refine ⟨h1, h0, fun heq => ?_⟩
  have h2 := congrArg (fun v : Vector (Z q) 256 => v[2]) heq
  rw [h1, h0] at h2
  exact absurd h2 (by decide)

/-- **Concrete Counterexample 2 (Wire-Format Divergence of `ByteEncoding.EncapsKey.toPublicKey`):**
Given the genuine FIPS 203 ML-KEM-512 wire encapsulation key `ekBytes = ByteEncode_12(NTT(1), 0) ‖ 0^32`
(corresponding to coefficient-domain public polynomial vector `t = (1, 0)`), `ekBytes` passes BOTH
`Standards.Fips203.EncapsulationKeyCheck` and `Cslib.Crypto.MLKEM.checkEncapsKeyBytes`, yet
`decodeEncapsKeyBytes` followed by `EncapsKey.toPublicKey` yields `pk.2 0 ⟨2, _⟩ = 1 ≠ 0` instead
of `t 0 ⟨2, _⟩ = 0` because `EncapsKey.toPublicKey` omits `NTT^{-1}`. -/
theorem byteEncoding_toPublicKey_wire_divergence :
    let h512 : mlkem512.IsStandard := Or.inl rfl
    letI : ParameterSet := ML_KEM_512
    let th : Vector Tq 2 := #v[NTT oneRq, 0]
    let ekStd : 𝔹 (384 * 2 + 32) := ByteEncode.vec 12 th ++ Vector.replicate 32 (0 : Standards.Byte)
    let ekBytes : List Cslib.Crypto.Byte := bytesFromStd ekStd.toList
    EncapsulationKeyCheck (bytesToStd ekBytes) = some ekStd ∧
    checkEncapsKeyBytes h512 ekBytes = true ∧
    ∃ ek : EncapsKey mlkem512,
      decodeEncapsKeyBytes h512 ekBytes = some ek ∧
      (ek.toPublicKey (fun _ _ _ _ => 0)).2 ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 ∧
      rqToPoly oneRq ⟨2, by decide⟩ = 0 := by
  let h512 : mlkem512.IsStandard := Or.inl rfl
  let _ : ParameterSet := ML_KEM_512
  dsimp only
  set th : Vector Tq 2 := #v[NTT oneRq, 0]
  set ekStd : 𝔹 (384 * 2 + 32) := ByteEncode.vec 12 th ++ Vector.replicate 32 (0 : Standards.Byte)
  set ekBytes : List Cslib.Crypto.Byte := bytesFromStd ekStd.toList
  have hchkStd : EncapsulationKeyCheck (bytesToStd ekBytes) = some ekStd := by
    rw [bytesToStd_bytesFromStd, EncapsulationKeyCheck_eq_some]
    refine ⟨rfl, fun j i => ?_⟩
    have hj2 : j.val < 2 := j.isLt
    have h1 := (ByteEncode_ByteDecode_vec_iff (d := 12) (m := q) (ByteEncode.vec 12 th)).mp
      (by rw [ByteDecode_ByteEncode_vec]) j i
    have hslice : slice ekStd (384 * j.val) (384 * (j.val + 1)) (piece_le j) =
        slice (ByteEncode.vec 12 th) (32 * 12 * j.val) (32 * 12 * (j.val + 1))
          ⟨rfl, Nat.mul_le_mul_left _ hj2⟩ := by
      ext1 r hr
      simp only [getElem_slice, ekStd]
      rw [Vector.getElem_append_left (by omega)]
    rw [hslice]
    exact h1
  have hchkOurs : checkEncapsKeyBytes h512 ekBytes = true :=
    (encapsulationKeyCheck_equiv h512 ekBytes).mpr (by
      change (@EncapsulationKeyCheck ML_KEM_512 (bytesToStd ekBytes)).isSome = true
      rw [hchkStd]; rfl)
  obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.mp (by simpa [checkEncapsKeyBytes] using hchkOurs)
  have hzero : rqToPoly oneRq ⟨2, by decide⟩ = 0 := by
    simp [rqToPoly, oneRq, zToZMod]
  refine ⟨hchkStd, hchkOurs, ek, hek, ?_, hzero⟩
  have hre : encodeEncapsKeyBytes h512 ek = ekBytes := encodeEncapsKeyBytes_of_decode hek
  have heqStd : bytesToStd (encodeEncapsKeyBytes h512 ek) = ekStd.toList := by
    rw [hre, bytesToStd_bytesFromStd]
  rw [encodeEncapsKeyBytes_equiv h512 ek] at heqStd
  have : NeZero mlkem512.q := ⟨by decide⟩
  have heqVec : ByteEncode.vec 12
        (Vector.ofFn fun i : Fin 2 => Vector.ofFn fun j : Fin 256 =>
          (⟨(ek.t i j).val, ZMod.val_lt (ek.t i j)⟩ : Z q)) ++ fixedBytesToVec ek.rho = ekStd :=
    Vector.toList_inj.mp heqStd
  have hpref : ByteEncode.vec 12
      (Vector.ofFn fun i : Fin 2 => Vector.ofFn fun j : Fin 256 =>
        (⟨(ek.t i j).val, ZMod.val_lt (ek.t i j)⟩ : Z q)) = ByteEncode.vec 12 th := by
    have hs := congrArg (fun v : 𝔹 (384 * 2 + 32) => (slice v 0 (384 * 2) : 𝔹 (32 * 12 * 2))) heqVec
    exact ((slice_append _ _).1.symm.trans hs).trans (slice_append _ _).1
  have hdecV := congrArg (ByteDecode.vec 12) hpref
  rw [ByteDecode_ByteEncode_vec, ByteDecode_ByteEncode_vec] at hdecV
  have h0 := congrArg (fun v : Vector Tq 2 => v[(0 : ℕ)]) hdecV
  rw [Vector.getElem_ofFn] at h0
  have h02 := congrArg (fun u : Tq => u[(2 : ℕ)]) h0
  rw [Vector.getElem_ofFn] at h02
  have hth0 : th[(0 : ℕ)] = NTT oneRq := rfl
  have hntt2 : (NTT oneRq)[(2 : ℕ)] = 1 := ntt_one_ne_one.1
  have hval1 : (ek.t ⟨0, by decide⟩ ⟨2, by decide⟩).val = 1 := by
    rw [hth0, hntt2] at h02
    exact congrArg Fin.val h02
  have : Fact (1 < mlkem512.q) := ⟨by decide⟩
  apply ZMod.val_injective mlkem512.q
  simpa only [EncapsKey.toPublicKey, ZMod.val_one] using hval1

/-! ## Section 8: Concrete Non-Vacuity Witnesses (Standard Axioms Only) -/

/-- A trivial all-zero `Standards.Fips202.Functions` instance witnessing satisfiability of
`Expands ρ Â` and all preconditions of `kpke_keyGen_equiv`, `kpke_encrypt_equiv`,
`mlkem_encaps_internal_equiv`, and `mlkem_decaps_internal_equiv`. -/
@[instance_reducible]
def zeroFips202 : Standards.Fips202.Functions where
  SHA3_256 _ := Vector.replicate 256 false
  SHA3_512 _ := Vector.replicate 512 false
  SHAKE128 _ d := Vector.replicate d false
  SHAKE256 _ d := Vector.replicate d false
  extend _ _ _ _ _ _ := by simp

private theorem stream_zeroFips202 (M : Standards.Bytes) (i : ℕ) :
    @stream zeroFips202 M i = 0 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  change (@bytesOfBitsLsb (i + 1)
      ((zeroFips202.SHAKE128 (bitsOfBytesLsb M) (8 * (i + 1))).cast rfl))[i][j] = (0#8)[j]
  rw [getElem_bytesOfBitsLsb, Vector.getElem_cast, BitVec.getElem_zero]
  change (Vector.replicate (8 * (i + 1)) false)[8 * i + j] = false
  exact Vector.getElem_replicate ..

private theorem accepted_zeroFips202 (M : Standards.Bytes) :
    @accepted zeroFips202 M 128 = List.replicate 256 0 := by
  have hcand (t : ℕ) : @candidates zeroFips202 M t = [0, 0] := by
    simp [candidates, stream_zeroFips202]
  have hgen (n : ℕ) : (List.range n).flatMap (fun _ => [0, 0]) = List.replicate (2 * n) 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_add]
      rfl
  have hflat : (List.range 128).flatMap (@candidates zeroFips202 M) = List.replicate 256 0 := by
    rw [List.flatMap_def, List.map_congr_left (g := fun _ => [0, 0]) (fun t _ => hcand t),
      ← List.flatMap_def]
    exact hgen 128
  change ((List.range 128).flatMap (@candidates zeroFips202 M)).filterMap accept = _
  rw [hflat]
  have hfm (n : ℕ) : (List.replicate n 0).filterMap accept = List.replicate n (0 : Z q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.filterMap_cons, ih]
      simp [accept, q, List.replicate_succ]
  exact hfm 256

private theorem sampleNTT_zeroFips202 (B : 𝔹 34) :
    @SampleNTT zeroFips202 B = some 0 := by
  rw [@SampleNTT_eq_some zeroFips202]
  refine ⟨128, ?_⟩
  rw [accepted_zeroFips202]
  exact List.prefix_rfl

/-- Concrete non-vacuity example: the preconditions of `kpke_keyGen_equiv`, `kpke_encrypt_equiv`,
`mlkem_keyGen_internal_equiv`, `mlkem_encaps_internal_equiv`, `mlkem_decaps_internal_equiv`, and
`sampleNTT_of_sampleNTTPrefix` are simultaneously satisfiable for `ML-KEM-512` (and analogously
`ML-KEM-768` and `ML-KEM-1024`). -/
example :
    let h512 : mlkem512.IsStandard := Or.inl rfl
    letI : ParameterSet := stdParam mlkem512 h512
    letI : Standards.Fips202.Functions := zeroFips202
    ∃ (d z m : 𝔹 32) (ek : 𝔹 (384 * k + 32)) (dk : 𝔹 (768 * k + 96))
      (Â : Vector (Vector Tq k) k) (buf : List Cslib.Crypto.Byte),
      Expands (G (d ++ [BitVec.ofNat 8 k])).1 Â ∧
      K_PKE.KeyGen d = some (ek, slice dk 0 (384 * k)) ∧
      ML_KEM.KeyGen_internal d z = some (ek, dk) ∧
      Expands (slice ek (384 * k) (384 * k + 32)) Â ∧
      Expands (slice (slice dk (384 * k) (768 * k + 32) : 𝔹 (384 * k + 32))
        (384 * k) (384 * k + 32)) Â ∧
      bytesToStd buf =
        (@SHAKE128 zeroFips202 (Vector.replicate 34 (0 : Standards.Byte)).toList
          (8 * (3 * 128)) (3 * 128) rfl).toList ∧
      256 ≤ (sampleNTTPrefix buf).length := by
  let h512 : mlkem512.IsStandard := Or.inl rfl
  let _ : ParameterSet := stdParam mlkem512 h512
  let _ : Standards.Fips202.Functions := zeroFips202
  have hExp (ρ : 𝔹 32) : @Expands (stdParam mlkem512 h512) zeroFips202 ρ 0 := fun i j => by
    simpa using sampleNTT_zeroFips202 (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i])
  have hkg : ∃ ek dkPKE, @K_PKE.KeyGen (stdParam mlkem512 h512) zeroFips202 0 = some (ek, dkPKE) := by
    rw [@KeyGen_eq (stdParam mlkem512 h512) zeroFips202]
    simp only [(@expand_eq_some (stdParam mlkem512 h512) zeroFips202 _ _).mpr (hExp _),
      Option.map_some]
    exact ⟨_, _, rfl⟩
  obtain ⟨ek, dkPKE, hkgEq⟩ := hkg
  let dk : 𝔹 (768 * k + 96) := (dkPKE ++ ek ++ @H zeroFips202 ek ++ (0 : 𝔹 32)).cast (by omega)
  have hmlkg : @ML_KEM.KeyGen_internal (stdParam mlkem512 h512) zeroFips202 0 0 = some (ek, dk) := by
    simp only [ML_KEM.KeyGen_internal, hkgEq, bind_pure_comp, Option.map_eq_map, Option.map_some, dk]
  have hdkSlice0 : slice dk 0 (384 * k) = dkPKE := by
    ext1 i hi
    simp only [getElem_slice, dk, Vector.getElem_cast, Nat.zero_add]
    rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega),
      Vector.getElem_append_left hi]
  let buf : List Cslib.Crypto.Byte := List.replicate (3 * 128) 0
  have hbuf : bytesToStd buf =
      (@SHAKE128 zeroFips202 (Vector.replicate 34 (0 : Standards.Byte)).toList
        (8 * (3 * 128)) (3 * 128) rfl).toList := by
    refine List.ext_getElem (by simp only [length_bytesToStd, buf, List.length_replicate,
      Vector.length_toList]) fun i h1 h2 => ?_
    have hi : i < 3 * 128 := by
      simp only [length_bytesToStd, buf, List.length_replicate] at h1; exact h1
    simp only [bytesToStd, buf, List.getElem_map, List.getElem_replicate, Vector.getElem_toList,
      @getElem_SHAKE128 zeroFips202 _ _ _ rfl i hi, stream_zeroFips202]
    rfl
  have hpre : 256 ≤ (sampleNTTPrefix buf).length := by
    have hlen := sampleNTTPrefix_equiv zeroFips202 (Vector.replicate 34 (0 : Standards.Byte)).toList 128 buf hbuf
    rw [hlen, accepted_zeroFips202, List.length_map, List.length_replicate]
  exact ⟨0, 0, 0, ek, dk, 0, buf, hExp _, hdkSlice0 ▸ hkgEq, hmlkg, hExp _, hExp _, hbuf, hpre⟩

end SpecEquiv.Fips203Mlkem
