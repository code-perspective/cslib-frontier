/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.UOV.BlockKey
public import CslibFrontier.Crypto.Protocols.UOV.Field
public import CslibFrontier.Foundations.FieldTheory.Finite.GF2Pow128
public import CslibFrontier.Probability.LinearCombination
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete `GF(256) ↪ GF(2^128)` Embedding, `UOV OV(256, 119, 45)` Circuit, and RLC Soundness

This module formalizes the exact finite-field embedding, lookup-table linear combiner, and
row-factored QuickSilver quadratic-map evaluator used across `VOLE-ACT`, `VOLE-IHAT`, and
`PoMFRIT` in `vole-mole-rs` ([VoleMoleRs2026], `src/voleith/gf128.rs`, `src/circuit/uov.rs`,
`src/uov/mod.rs`):

1. **Kernel-certified `GF(256) ↪ GF(2^128)` ring embedding (`embedBasisCodes`, `embedBasis`,
   `embedF256`, `embedByte`)**: Certifies the exact seven `128`-bit basis constants
   `GF8_IN_GF128` of `vole-mole-rs/src/voleith/gf128.rs` inside `Cslib.BinaryField 128`
   (`𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)`, certified in `Cslib.GF2Pow128`), proving
   `embedBasis j = (embedBasis 1) ^ j` for all `j : Fin 8` and
   `(embedBasis 1) ^ 8 + (embedBasis 1) ^ 4 + (embedBasis 1) ^ 3 + (embedBasis 1) + 1 = 0`.
   Lifting via `AdjoinRoot.lift` yields an exact injective ring homomorphism
   `embedF256 : UOV.F256 →+* BinaryField 128` agreeing bit-for-bit with the byte-level
   basis expansion `embedByte` (`embed8` in Rust).
2. **Lookup-table random linear combination (`combine`, `combineTableEntry`, `combineBytes`)**:
   Proves that `Combination::combine` evaluates `∑ k, l k * embedF256 (a k)` in `BinaryField 128`
   and that the `256`-entry XOR lookup tables satisfy `tables[k][a] = l k * embedByte a`.
3. **Row-factored UOV public-map QuickSilver circuit (`qsEvalCombinedPublicMap`)**:
   Formalizes `OV(256, 119, 45)` (`uovN = 119`, `uovM = 45`, `uovV = 74`, `uovO = 45`,
   `uovPublicKeyBytes = 46591`, `uovExpandedPublicKeyBytes = 321300`) and proves that for any
   upper-triangular quadratic map `P : Fin m → Matrix (Fin n) (Fin n) UOV.F256` (including every
   `Cslib.Crypto.UOV.BlockKeyMaterial.publicMap`), the row-factored evaluation
   `∑ i, s i * (∑ j with i ≤ j, combine l (P · i j) * s j)` equals
   `combine l (fun k => (P k).toQuadraticForm' s)` identically, has `MvPolynomial` total degree
   `≤ 2` (`≤ 3` when gated by a one-hot Anchor selector in `VOLE-IHAT`), and achieves exact
   `2^-128` random-linear-combination soundness error over uniform `l : Fin m → BinaryField 128`.

## Main definitions

* `GF128`, `gf128EquivFin`, `embedBasisBytes`, `embedBasisCodes`, `embedBasis`, `embedF256`,
  `embedByte`: the `GF(256) ↪ GF(2^128)` embedding and its byte-level expansion.
* `uovN`, `uovM`, `uovV`, `uovO`, `uovP1Bytes`, `uovP2Bytes`, `uovP3Bytes`, `uovPublicKeyBytes`,
  `uovExpandedPublicKeyBytes`: `OV(256, 119, 45)` parameter constants.
* `combine`, `combineBytes`, `combineTableEntry`, `bytesToF256Vec`, `f256VecToBytes`:
  `GF(2^128)` random linear combiner and byte-vector conversions.
* `qsEvalCombinedPublicMap`, `qsEvalSelectedPublicMap`: degree-`2` row-factored UOV RLC circuit
  and degree-`3` one-hot-selected multi-Anchor UOV RLC circuit.

## Main results

* `embedBasis_pow`, `embedBasis_aes_poly`: kernel-checked verification of `GF8_IN_GF128`.
* `embedF256_injective`, `embedF256_f256EquivByte_symm`: exact homomorphism and byte-expansion
  agreement with `embedByte`.
* `qsEvalCombinedPublicMap_eq_combine`, `qsEvalCombinedPublicMap_blockKey_eq`,
  `qsEvalSelectedPublicMap_eq_combine`: exact circuit-to-UOV algebraic equivalences.
* `qsEvalCombinedPublicMap_totalDegree_le_two`,
  `qsEvalSelectedPublicMap_totalDegree_le_three`: `MvPolynomial` total-degree bounds.
* `toOuterMeasure_uniform_combine_eq_zero`, `toOuterMeasure_uniform_combine_eq`: exact `2^-128`
  random linear combination soundness error for distinct UOV targets.

## References

* [W. Beullens et al., *UOV* v3.0][UOV2026], Sections 3.1 and 3.3.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/voleith/gf128.rs`, `src/circuit/uov.rs`, `src/uov/mod.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Circuits.UovRlc

open Cslib Cslib.GF2Pow128 Cslib.Crypto Cslib.Crypto.UOV Cslib.Probability
open MvPolynomial Polynomial
open scoped BigOperators ENNReal

/-! ### `GF(2^128)` alias and `GF8_IN_GF128` basis certification -/

/-- Canonical degree-`128` binary field `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)`. -/
abbrev GF128 : Type := BinaryField 128

/-- Canonical polynomial-basis numbering `GF128 ≃ Fin (2^128)`. -/
@[expose] noncomputable def gf128EquivFin : GF128 ≃ Fin (2 ^ 128) :=
  BinaryField.equivFin (w := 128) (by decide)

/-- Exact `u128` polynomial codes of `EMBED_BASIS[0..7]` in `GF(2^128)`. -/
@[expose] def embedBasisCodes : Fin 8 → ℕ
  | 0 => 0x00000000000000000000000000000001
  | 1 => 0x053d8555a9979a1ca13fe8ac5560ce0d
  | 2 => 0x4cf4b7439cbfbb84ec7759ca3488aee1
  | 3 => 0x35ad604f7d51d2c6bfcf02ae363946a8
  | 4 => 0x0dcb364640a222fe6b8330483c2e9849
  | 5 => 0x549810e11a88dea5252b49277b1b82b4
  | 6 => 0xd681a5686c0c1f75c72bf2ef2521ff22
  | 7 => 0x0950311a4fb78fe07a7a8e94e136f9bc

/-- Exact `16`-byte little-endian basis encodings `EMBED_BASIS[0..7]` from
`vole-mole-rs/src/voleith/gf128.rs` (`EMBED_BASIS[0] = 1`, `EMBED_BASIS[j] = GF8_IN_GF128[j - 1]`).
-/
@[expose] def embedBasisBytes (j : Fin 8) : FixedBytes 16 :=
  natToFixedBytesLE 16 (embedBasisCodes j)

/-- Exact `16`-byte literal vectors of `EMBED_BASIS[0..7]` in `vole-mole-rs/src/voleith/gf128.rs`.
-/
@[expose] def embedBasisByteList : Fin 8 → List Byte
  | 0 => [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 1 => [0x0d, 0xce, 0x60, 0x55, 0xac, 0xe8, 0x3f, 0xa1,
          0x1c, 0x9a, 0x97, 0xa9, 0x55, 0x85, 0x3d, 0x05]
  | 2 => [0xe1, 0xae, 0x88, 0x34, 0xca, 0x59, 0x77, 0xec,
          0x84, 0xbb, 0xbf, 0x9c, 0x43, 0xb7, 0xf4, 0x4c]
  | 3 => [0xa8, 0x46, 0x39, 0x36, 0xae, 0x02, 0xcf, 0xbf,
          0xc6, 0xd2, 0x51, 0x7d, 0x4f, 0x60, 0xad, 0x35]
  | 4 => [0x49, 0x98, 0x2e, 0x3c, 0x48, 0x30, 0x83, 0x6b,
          0xfe, 0x22, 0xa2, 0x40, 0x46, 0x36, 0xcb, 0x0d]
  | 5 => [0xb4, 0x82, 0x1b, 0x7b, 0x27, 0x49, 0x2b, 0x25,
          0xa5, 0xde, 0x88, 0x1a, 0xe1, 0x10, 0x98, 0x54]
  | 6 => [0x22, 0xff, 0x21, 0x25, 0xef, 0xf2, 0x2b, 0xc7,
          0x75, 0x1f, 0x0c, 0x6c, 0x68, 0xa5, 0x81, 0xd6]
  | 7 => [0xbc, 0xf9, 0x36, 0xe1, 0x94, 0x8e, 0x7a, 0x7a,
          0xe0, 0x8f, 0xb7, 0x4f, 0x1a, 0x31, 0x50, 0x09]

/-- Every `embedBasisCodes j` fits in `128` bits (`< 2 ^ 128`). -/
theorem embedBasisCodes_lt (j : Fin 8) : embedBasisCodes j < 2 ^ 128 := by
  fin_cases j <;> decide

/-- `embedBasisBytes j` matches the exact little-endian byte arrays in `src/voleith/gf128.rs`. -/
theorem toList_embedBasisBytes (j : Fin 8) :
    (embedBasisBytes j).toList = embedBasisByteList j := by
  fin_cases j <;> decide +kernel

/-- `embedBasisCodes` agrees byte-for-byte with `fixedBytesToNatLE (embedBasisBytes j)`. -/
theorem fixedBytesToNatLE_embedBasisBytes (j : Fin 8) :
    fixedBytesToNatLE (embedBasisBytes j) = embedBasisCodes j :=
  fixedBytesToNatLE_natToFixedBytesLE (by simpa only [Nat.reduceMul] using embedBasisCodes_lt j)

/-- Basis elements `EMBED_BASIS[0..7]` inside `GF128 = BinaryField 128`. -/
@[expose] noncomputable def embedBasis (j : Fin 8) : GF128 :=
  gf128EquivFin.symm ⟨embedBasisCodes j, embedBasisCodes_lt j⟩

private def gf128MulCode (a b : ℕ) : ℕ := reduceGf128Code (clmul a b)

private theorem gf128_mul_eq_of_code {x y z : GF128}
    (h : gf128MulCode (gf128EquivFin x).val (gf128EquivFin y).val = (gf128EquivFin z).val) :
    x * y = z := by
  apply gf128EquivFin.injective
  apply Fin.ext
  exact (val_equivFin_mul_128 x y).trans h

@[simp]
private theorem val_gf128EquivFin_embedBasis (j : Fin 8) :
    (gf128EquivFin (embedBasis j)).val = embedBasisCodes j := by
  simp only [embedBasis, Equiv.apply_symm_apply]

private theorem gf128EquivFin_one : (gf128EquivFin (1 : GF128)).val = 1 := by
  simpa only [gf128EquivFin, polyOfCode_one, map_one] using
    BinaryField.val_equivFin_mk_polyOfCode (w := 128) (c := 1) (by decide) (by decide)

private theorem embedBasis_zero_eq_one : embedBasis 0 = 1 := by
  apply gf128EquivFin.injective
  apply Fin.ext
  rw [val_gf128EquivFin_embedBasis, gf128EquivFin_one]
  rfl

private theorem embedBasis_mul_step_codes :
    gf128MulCode (embedBasisCodes 1) (embedBasisCodes 1) = embedBasisCodes 2 ∧
    gf128MulCode (embedBasisCodes 2) (embedBasisCodes 1) = embedBasisCodes 3 ∧
    gf128MulCode (embedBasisCodes 3) (embedBasisCodes 1) = embedBasisCodes 4 ∧
    gf128MulCode (embedBasisCodes 4) (embedBasisCodes 1) = embedBasisCodes 5 ∧
    gf128MulCode (embedBasisCodes 5) (embedBasisCodes 1) = embedBasisCodes 6 ∧
    gf128MulCode (embedBasisCodes 6) (embedBasisCodes 1) = embedBasisCodes 7 ∧
    gf128MulCode (embedBasisCodes 7) (embedBasisCodes 1) =
      (((embedBasisCodes 4 ^^^ embedBasisCodes 3) ^^^ embedBasisCodes 1) ^^^ 1) := by
  decide +kernel

/-- **Kernel-checked power-basis property**: `embedBasis j = (embedBasis 1) ^ j.val` for all
`j : Fin 8`. -/
theorem embedBasis_pow (j : Fin 8) : embedBasis j = embedBasis 1 ^ j.val := by
  have h12 : embedBasis 1 * embedBasis 1 = embedBasis 2 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.1)
  have h23 : embedBasis 2 * embedBasis 1 = embedBasis 3 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.2.1)
  have h34 : embedBasis 3 * embedBasis 1 = embedBasis 4 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.2.2.1)
  have h45 : embedBasis 4 * embedBasis 1 = embedBasis 5 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.2.2.2.1)
  have h56 : embedBasis 5 * embedBasis 1 = embedBasis 6 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.2.2.2.2.1)
  have h67 : embedBasis 6 * embedBasis 1 = embedBasis 7 :=
    gf128_mul_eq_of_code (by simpa only [val_gf128EquivFin_embedBasis] using
      embedBasis_mul_step_codes.2.2.2.2.2.1)
  fin_cases j
  · exact embedBasis_zero_eq_one
  · change embedBasis 1 = embedBasis 1 ^ 1
    rw [pow_one]
  · change embedBasis 2 = embedBasis 1 ^ 2
    rw [pow_two, h12]
  · change embedBasis 3 = embedBasis 1 ^ 3
    rw [pow_succ, pow_two, h12, h23]
  · change embedBasis 4 = embedBasis 1 ^ 4
    rw [pow_succ, pow_succ, pow_two, h12, h23, h34]
  · change embedBasis 5 = embedBasis 1 ^ 5
    rw [pow_succ, pow_succ, pow_succ, pow_two, h12, h23, h34, h45]
  · change embedBasis 6 = embedBasis 1 ^ 6
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_two, h12, h23, h34, h45, h56]
  · change embedBasis 7 = embedBasis 1 ^ 7
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_two, h12, h23, h34, h45, h56, h67]

private theorem val_gf128EquivFin_add (x y : GF128) :
    (gf128EquivFin (x + y)).val = (gf128EquivFin x).val ^^^ (gf128EquivFin y).val :=
  val_equivFin_add_128 x y

/-- **Kernel-checked AES/UOV minimal polynomial**: `embedBasis 1` is a root of
`X^8 + X^4 + X^3 + X + 1` in `GF128`. -/
theorem embedBasis_aes_poly :
    embedBasis 1 ^ 8 + embedBasis 1 ^ 4 + embedBasis 1 ^ 3 + embedBasis 1 + 1 = 0 := by
  have hpow8 : embedBasis 1 ^ 8 = embedBasis 4 + embedBasis 3 + embedBasis 1 + 1 := by
    rw [pow_succ, show embedBasis 1 ^ 7 = embedBasis 7 from (embedBasis_pow 7).symm]
    apply gf128_mul_eq_of_code
    rw [val_gf128EquivFin_embedBasis, val_gf128EquivFin_embedBasis,
      val_gf128EquivFin_add, val_gf128EquivFin_add, val_gf128EquivFin_add,
      val_gf128EquivFin_embedBasis, val_gf128EquivFin_embedBasis,
      val_gf128EquivFin_embedBasis, gf128EquivFin_one]
    exact embedBasis_mul_step_codes.2.2.2.2.2.2
  rw [hpow8, show embedBasis 1 ^ 4 = embedBasis 4 from (embedBasis_pow 4).symm,
    show embedBasis 1 ^ 3 = embedBasis 3 from (embedBasis_pow 3).symm]
  have h2 : (2 : GF128) = 0 := CharP.cast_eq_zero GF128 2
  have hself (x : GF128) : x + x = 0 := by rw [← two_mul, h2, zero_mul]
  calc
    embedBasis 4 + embedBasis 3 + embedBasis 1 + 1 + embedBasis 4 + embedBasis 3 +
        embedBasis 1 + 1
      = (embedBasis 4 + embedBasis 4) + (embedBasis 3 + embedBasis 3) +
        (embedBasis 1 + embedBasis 1) + (1 + 1) := by ring
    _ = 0 := by simp only [hself]

/-- `embedBasis 1` annihilates `leastIrreducible 8` in `GF128`. -/
theorem aeval_leastIrreducible_eight_embedBasis :
    Polynomial.eval₂ (algebraMap (ZMod 2) GF128) (embedBasis 1) (leastIrreducible 8) = 0 := by
  rw [UOV.f256_modulus]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one, embedBasis_aes_poly]

/-- **Exact `GF(256) ↪ GF(2^128)` ring homomorphism** sending the UOV polynomial-basis generator
`X ∈ UOV.F256` to `embedBasis 1 ∈ GF128` (`vole-mole-rs/src/voleith/gf128.rs`). -/
@[expose] noncomputable def embedF256 : F256 →+* GF128 :=
  AdjoinRoot.lift (algebraMap (ZMod 2) GF128) (embedBasis 1)
    aeval_leastIrreducible_eight_embedBasis

/-- `embedF256` maps the polynomial-basis generator of `F256` to `embedBasis 1`. -/
@[simp, scoped grind =] theorem embedF256_root :
    embedF256 (AdjoinRoot.root (leastIrreducible 8)) = embedBasis 1 :=
  AdjoinRoot.lift_root aeval_leastIrreducible_eight_embedBasis

/-- `embedF256` is injective (field homomorphism). -/
theorem embedF256_injective : Function.Injective embedF256 :=
  embedF256.injective

/-- Byte-level `embed8` expansion (`src/voleith/gf128.rs::embed8`): XOR of `embedBasis j` over all
set bits `j` of `b`. -/
@[expose] noncomputable def embedByte (b : Byte) : GF128 :=
  ∑ j : Fin 8, if b.val.testBit j.val then embedBasis j else 0

private lemma polyOfCode_eq_sum_lt {c n : ℕ} (hc : c < 2 ^ n) :
    polyOfCode c =
      ∑ j : Fin n, if c.testBit j.val then (Polynomial.X : (ZMod 2)[X]) ^ j.val else 0 := by
  ext i
  rw [coeff_polyOfCode, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · cases hbit : c.testBit i <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, BitString.bitEquiv_symm_true,
        BitString.bitEquiv_symm_false]
    · intro j _ hne
      have hne' : j.val ≠ i := fun h => hne (Fin.ext h)
      split_ifs
      · simp only [Polynomial.coeff_X_pow, hne'.symm, ↓reduceIte]
      · exact Polynomial.coeff_zero _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hfalse : c.testBit i = false :=
      Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi)))
    rw [hfalse, BitString.bitEquiv_symm_false]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · simp only [Polynomial.coeff_X_pow, show i ≠ j.val by omega, ↓reduceIte]
    · exact Polynomial.coeff_zero _

/-- `embedF256` on a decoded byte agrees bit-for-bit with `embedByte` (`embed8`). -/
theorem embedF256_f256EquivByte_symm (b : Byte) :
    embedF256 (f256EquivByte.symm b) = embedByte b := by
  rw [UOV.f256EquivByte_symm_apply, polyOfCode_eq_sum_lt b.isLt, map_sum, map_sum, embedByte]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_pow, map_pow, AdjoinRoot.mk_X, embedF256_root, ← embedBasis_pow]
  · simp only [map_zero]

/-! ### `Combination` lookup table and random linear combination (`src/circuit/uov.rs`) -/

/-- Random linear combination `∑ k, l k * embedF256 (a k)` in `GF128`. -/
@[expose] noncomputable def combine {m : ℕ} (l : Fin m → GF128) (a : Fin m → F256) : GF128 :=
  ∑ k : Fin m, l k * embedF256 (a k)

/-- Byte-array view of `combine`: `∑ k, l k * embedByte (a k)`. -/
@[expose] noncomputable def combineBytes {m : ℕ} (l : Fin m → GF128) (a : FixedBytes m) : GF128 :=
  ∑ k : Fin m, l k * embedByte (a k)

/-- Convert a `k`-byte array into `Fin k → F256` via `UOV.f256EquivByte.symm`. -/
@[expose] noncomputable def bytesToF256Vec {k : ℕ} (b : FixedBytes k) : Fin k → F256 :=
  fun i => f256EquivByte.symm (b i)

/-- Convert a vector `Fin k → F256` into a `k`-byte array via `UOV.f256EquivByte`. -/
@[expose] noncomputable def f256VecToBytes {k : ℕ} (v : Fin k → F256) : FixedBytes k :=
  fun i => f256EquivByte (v i)

/-- Round-trip: `bytesToF256Vec (f256VecToBytes v) = v`. -/
@[simp, scoped grind =] theorem bytesToF256Vec_f256VecToBytes {k : ℕ} (v : Fin k → F256) :
    bytesToF256Vec (f256VecToBytes v) = v := by
  funext i
  simp only [bytesToF256Vec, f256VecToBytes, Equiv.symm_apply_apply]

/-- Round-trip: `f256VecToBytes (bytesToF256Vec b) = b`. -/
@[simp, scoped grind =] theorem f256VecToBytes_bytesToF256Vec {k : ℕ} (b : FixedBytes k) :
    f256VecToBytes (bytesToF256Vec b) = b := by
  funext i
  simp only [bytesToF256Vec, f256VecToBytes, Equiv.apply_symm_apply]

/-- `bytesToF256Vec` is bijective. -/
theorem bytesToF256Vec_injective {k : ℕ} : Function.Injective (bytesToF256Vec (k := k)) :=
  fun _ _ h => by
    have := congrArg f256VecToBytes h
    simpa only [f256VecToBytes_bytesToF256Vec] using this

/-- `combineBytes` equals `combine` on `bytesToF256Vec`. -/
@[simp, scoped grind =] theorem combineBytes_eq_combine {m : ℕ} (l : Fin m → GF128)
    (a : FixedBytes m) :
    combineBytes l a = combine l (bytesToF256Vec a) := by
  simp only [combineBytes, combine, bytesToF256Vec, embedF256_f256EquivByte_symm]

/-- Additivity of `combine` in the `F256` vector argument. -/
theorem combine_add {m : ℕ} (l : Fin m → GF128) (a b : Fin m → F256) :
    combine l (a + b) = combine l a + combine l b := by
  simp only [combine, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- `Combination` lookup-table entry `t[a] = ∑_{bit j set in a} l_k * EMBED_BASIS[j]`
(`src/circuit/uov.rs::Combination::from_coeffs`). -/
@[expose] noncomputable def combineTableEntry (lk : GF128) (a : Byte) : GF128 :=
  ∑ j : Fin 8, if a.val.testBit j.val then lk * embedBasis j else 0

/-- The XOR-constructed lookup table satisfies `combineTableEntry lk a = lk * embedByte a`. -/
theorem combineTableEntry_eq (lk : GF128) (a : Byte) :
    combineTableEntry lk a = lk * embedByte a := by
  simp only [combineTableEntry, embedByte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [mul_zero]

/-! ### `OV(256, 119, 45)` parameters and row-factored QuickSilver UOV evaluation -/

/-- Number of variables (preimage byte length `N = 119`) in `vole-mole-rs` `OV(256, 119, 45)`. -/
abbrev uovN : ℕ := 119
/-- Number of equations (target byte length `M = 45`) in `vole-mole-rs` `OV(256, 119, 45)`. -/
abbrev uovM : ℕ := 45
/-- Number of vinegar variables (`V = N - M = 74`). -/
abbrev uovV : ℕ := 74
/-- Number of oil variables (`O = M = 45`). -/
abbrev uovO : ℕ := 45
/-- Byte length of `P1` (`M * V * (V + 1) / 2 = 124875`). -/
abbrev uovP1Bytes : ℕ := uovM * uovV * (uovV + 1) / 2
/-- Byte length of `P2` (`M * V * O = 149850`). -/
abbrev uovP2Bytes : ℕ := uovM * uovV * uovO
/-- Byte length of `P3` (`M * O * (O + 1) / 2 = 46575`). -/
abbrev uovP3Bytes : ℕ := uovM * uovO * (uovO + 1) / 2
/-- Compressed public key byte length (`16 + P3_BYTES = 46591`). -/
abbrev uovPublicKeyBytes : ℕ := 16 + uovP3Bytes
/-- Expanded public key byte length (`M * N * (N + 1) / 2 = 321300`). -/
abbrev uovExpandedPublicKeyBytes : ℕ := uovM * uovN * (uovN + 1) / 2

/-- Exact `OV(256, 119, 45)` dimension and byte-size identities (`src/uov/mod.rs`). -/
theorem uov_params_eq :
    uovV + uovO = uovN ∧ uovPublicKeyBytes = 46591 ∧
    uovExpandedPublicKeyBytes = uovP1Bytes + uovP2Bytes + uovP3Bytes ∧
    uovExpandedPublicKeyBytes = 321300 := by
  decide

/-- Row-factored QuickSilver evaluation of the random linear combination of a public quadratic map
`P : Fin m → Matrix (Fin n) (Fin n) F256` on committed wires `s : Fin n → R` over any
`GF128`-algebra `R` (specifically `GF128` and `MvPolynomial σ GF128`), matching
`src/circuit/uov.rs::qs_eval_combined_public_map`:
`∑ i, s i * (∑ j with i ≤ j, combine l (fun k => P k i j) • s j)`. -/
@[expose] noncomputable def qsEvalCombinedPublicMap {R : Type*} [CommRing R] [Algebra GF128 R]
    {n m : ℕ} (P : Fin m → Matrix (Fin n) (Fin n) F256) (l : Fin m → GF128) (s : Fin n → R) : R :=
  ∑ i : Fin n, s i *
    ∑ j : Fin n, if i ≤ j then algebraMap GF128 R (combine l fun k => P k i j) * s j else 0

/-- **Exact UOV RLC algebraic identity**: for any upper-triangular quadratic map `P`,
`qsEvalCombinedPublicMap P l (embedF256 ∘ s) = combine l (fun k => (P k).toQuadraticForm' s)`. -/
theorem qsEvalCombinedPublicMap_eq_combine {n m : ℕ}
    (P : Fin m → Matrix (Fin n) (Fin n) F256)
    (hUT : ∀ k, (P k).IsUpperTriangular)
    (l : Fin m → GF128) (s : Fin n → F256) :
    qsEvalCombinedPublicMap P l (fun i => embedF256 (s i)) =
      combine l (fun k => (P k).toQuadraticForm' s) := by
  have hquad (k : Fin m) :
      embedF256 ((P k).toQuadraticForm' s) =
        ∑ i : Fin n, embedF256 (s i) *
          ∑ j : Fin n, if i ≤ j then embedF256 (P k i j) * embedF256 (s j) else 0 := by
    rw [Cslib.ForMathlib.Matrix.toQuadraticForm'_apply]
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg (embedF256 (s i) * ·) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
    · have hji : j < i := lt_of_not_ge hij
      simp only [hij, ↓reduceIte, hUT k hji, map_zero, zero_mul]
  calc
    qsEvalCombinedPublicMap P l (fun i => embedF256 (s i))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
          embedF256 (s i) *
            if i ≤ j then l k * embedF256 (P k i j) * embedF256 (s j) else 0 := by
        simp only [qsEvalCombinedPublicMap, Algebra.algebraMap_self, RingHom.id_apply, combine,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Finset.sum_mul, Finset.mul_sum]
        · simp only [mul_zero, Finset.sum_const_zero]
    _ = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n,
          l k * (embedF256 (s i) *
            if i ≤ j then embedF256 (P k i j) * embedF256 (s j) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          l k * (embedF256 (s i) *
            if i ≤ j then embedF256 (P k i j) * embedF256 (s j) else 0) :=
        Finset.sum_comm
    _ = combine l (fun k => (P k).toQuadraticForm' s) := by
        simp only [combine, hquad, Finset.mul_sum]

/-- Specialization of `qsEvalCombinedPublicMap_eq_combine` to `UOV.BlockKeyMaterial.publicMap`. -/
theorem qsEvalCombinedPublicMap_blockKey_eq {v m : ℕ}
    (K : BlockKeyMaterial F256 v m) (l : Fin m → GF128) (s : Fin (v + m) → F256) :
    qsEvalCombinedPublicMap K.publicMatrix l (fun i => embedF256 (s i)) =
      combine l (K.publicMap s) :=
  qsEvalCombinedPublicMap_eq_combine K.publicMatrix K.isUpperTriangular_publicMatrix l s

/-- `qsEvalCombinedPublicMap` has `MvPolynomial` `totalDegree ≤ 2` on degree-`≤ 1` witness wires. -/
theorem qsEvalCombinedPublicMap_totalDegree_le_two {σ : Type*} {n m : ℕ}
    (P : Fin m → Matrix (Fin n) (Fin n) F256) (l : Fin m → GF128)
    (s : Fin n → MvPolynomial σ GF128) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (qsEvalCombinedPublicMap P l s).totalDegree ≤ 2 := by
  unfold qsEvalCombinedPublicMap
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hinner : (∑ j : Fin n, if i ≤ j then
      algebraMap GF128 (MvPolynomial σ GF128) (combine l fun k => P k i j) * s j else 0).totalDegree
      ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    split_ifs
    · have := hs j
      rw [← MvPolynomial.C_eq_algebraMap]
      total_degree
    · simp only [MvPolynomial.totalDegree_zero, Nat.zero_le]
  have := hs i
  omega

/-- Selected-Anchor combined UOV public-map evaluation
(`src/ihat/mod.rs::add_signature_constraint`):
`∑ u : Fin a, b u * qsEvalCombinedPublicMap (anchors u) l s`. -/
@[expose] noncomputable def qsEvalSelectedPublicMap {R : Type*} [CommRing R] [Algebra GF128 R]
    {a n m : ℕ} (anchors : Fin a → Fin m → Matrix (Fin n) (Fin n) F256)
    (l : Fin m → GF128) (b : Fin a → R) (s : Fin n → R) : R :=
  ∑ u : Fin a, b u * qsEvalCombinedPublicMap (anchors u) l s

/-- When `b` is one-hot at `idx : Fin a`, `qsEvalSelectedPublicMap` evaluates the exact RLC of
`anchors idx`'s public quadratic map. -/
theorem qsEvalSelectedPublicMap_eq_combine {a n m : ℕ}
    (anchors : Fin a → Fin m → Matrix (Fin n) (Fin n) F256)
    (hUT : ∀ u k, (anchors u k).IsUpperTriangular)
    (l : Fin m → GF128) (b : Fin a → GF128) (idx : Fin a)
    (hb : ∀ u, b u = if u = idx then 1 else 0) (s : Fin n → F256) :
    qsEvalSelectedPublicMap anchors l b (fun i => embedF256 (s i)) =
      combine l (fun k => (anchors idx k).toQuadraticForm' s) := by
  unfold qsEvalSelectedPublicMap
  rw [Finset.sum_eq_single idx]
  · simp only [hb idx, ↓reduceIte, one_mul, qsEvalCombinedPublicMap_eq_combine _ (hUT idx)]
  · intro u _ hne
    simp only [hb u, hne, ↓reduceIte, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `qsEvalSelectedPublicMap` has `MvPolynomial` `totalDegree ≤ 3` on degree-`≤ 1` selector and
signature wires (`bit_val_mul::<1, 2, 3>` in `src/ihat/mod.rs`). -/
theorem qsEvalSelectedPublicMap_totalDegree_le_three {σ : Type*} {a n m : ℕ}
    (anchors : Fin a → Fin m → Matrix (Fin n) (Fin n) F256) (l : Fin m → GF128)
    (b : Fin a → MvPolynomial σ GF128) (s : Fin n → MvPolynomial σ GF128)
    (hb : ∀ u, (b u).totalDegree ≤ 1) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (qsEvalSelectedPublicMap anchors l b s).totalDegree ≤ 3 := by
  unfold qsEvalSelectedPublicMap
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
  have h1 := hb u
  have h2 := qsEvalCombinedPublicMap_totalDegree_le_two (anchors u) l s hs
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-! ### Exact `2^-128` RLC soundness error over `GF128` -/

/-- **Exact `2^-128` RLC soundness error**: for any nonzero residual `d : Fin m → F256`, a uniform
challenge vector `l : Fin m → GF128` satisfies `combine l d = 0` with probability **exactly**
`2^-128`. -/
theorem toOuterMeasure_uniform_combine_eq_zero {m : ℕ} {d : Fin m → F256} (hd : d ≠ 0) :
    (PMF.uniformOfFintype (Fin m → GF128)).toOuterMeasure {l | combine l d = 0} =
      1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have hex : ∃ k : Fin m, embedF256 (d k) ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    funext k
    exact embedF256_injective ((h k).trans (map_zero embedF256).symm)
  obtain ⟨k₀, hk₀⟩ := hex
  have h := toOuterMeasure_uniform_linearComb_eq_zero (F := GF128) (d := fun k => embedF256 (d k))
    hk₀
  simpa only [combine, BinaryField.card (w := 128) (by decide)] using h

/-- **Exact `2^-128` false-match probability for distinct UOV targets**: whenever `y₁ ≠ y₂`,
`Pr_l[combine l y₁ = combine l y₂] = 2^-128`. -/
theorem toOuterMeasure_uniform_combine_eq {m : ℕ} {y₁ y₂ : Fin m → F256} (hne : y₁ ≠ y₂) :
    (PMF.uniformOfFintype (Fin m → GF128)).toOuterMeasure {l | combine l y₁ = combine l y₂} =
      1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have hd : y₁ + y₂ ≠ 0 := fun h => hne (by
    funext k
    have hk := congrFun h k
    exact CharTwo.add_eq_zero.mp hk)
  have hset : {l : Fin m → GF128 | combine l y₁ = combine l y₂} =
      {l : Fin m → GF128 | combine l (y₁ + y₂) = 0} := by
    ext l
    simp only [Set.mem_ofPred_eq, combine_add, CharTwo.add_eq_zero]
  rw [hset]
  exact toOuterMeasure_uniform_combine_eq_zero hd

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    embedBasis 0 = 1 ∧
    embedF256 (f256EquivByte.symm 0) = 0 ∧
    embedF256 (f256EquivByte.symm 1) = 1 ∧
    embedF256 (f256EquivByte.symm 2) = embedBasis 1 ∧
    embedF256 (f256EquivByte.symm 0x1b) = embedBasis 1 ^ 8 := by
  refine ⟨embedBasis_zero_eq_one, ?_, ?_, ?_, ?_⟩
  · rw [embedF256_f256EquivByte_symm, embedByte]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Fin.val_zero, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
  · rw [embedF256_f256EquivByte_symm, embedByte]
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp only [Fin.val_zero, Fin.val_one, show (1 : ℕ).testBit 0 = true by decide, ↓reduceIte,
        embedBasis_zero_eq_one]
    · intro j _ hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have htb : (1 : ℕ).testBit j.val = false :=
        Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by decide
                                        _ ≤ 2 ^ j.val := Nat.pow_le_pow_right (by decide) hjpos)
      simp only [Fin.val_one, htb, Bool.false_eq_true, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [embedF256_f256EquivByte_symm, embedByte]
    rw [Finset.sum_eq_single (1 : Fin 8)]
    · simp only [Fin.val_one, show (2 : Byte).val.testBit 1 = true by decide, ↓reduceIte]
    · intro j _ hj
      have htb : (2 : Byte).val.testBit j.val = false := by
        fin_cases j
        · decide
        · exact absurd rfl hj
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have h8 : f256EquivByte.symm 0x1b = AdjoinRoot.root (leastIrreducible 8) ^ 8 := by
      apply f256EquivByte.injective
      apply Fin.ext
      rw [Equiv.apply_symm_apply, UOV.val_f256EquivByte_root_pow_eight]
      rfl
    rw [h8, map_pow, embedF256_root]

end Cslib.Crypto.AnonymousToken.Circuits.UovRlc
