/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Attacks
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
import CslibFrontier.Crypto.Protocols.MAC.GHASH
import SpecEquiv.Basic
import Standards.Basic.Binary
import Standards.Basic.Lemmas
import Standards.Modes.Lemmas
import Standards.Pseudocode.Lemmas
import Standards.Rfc8452
import Standards.Sp80038a.Lemmas
import Standards.Sp80038d
import Standards.Sp80038d.Lemmas

/-!
# Specification Equivalence: RFC 8452 (AES-GCM-SIV) and SP 800-38D (GHASH & `J₀`)

This module proves machine-checked equivalence theorems between `CslibFrontier` and the normative
`Standards.*` specifications for two standards:

1. **NIST SP 800-38D (GHASH and initial counter block `J₀`):**
   * `Cslib.BinaryField 128` multiplication (`X^128 + X^7 + X^2 + X + 1`) vs.
     `Standards.Sp80038d.mul` (§6.3 Algorithm 1).
   * `Cslib.Crypto.ghash128` vs. `Standards.Sp80038d.GHASH` (§6.4 Algorithm 2), in both block-list
     and raw bit-string (`BitString.toBlocks 128`) forms.
   * `Cslib.Crypto.gcmHashInput` and `ghash128 H (gcmHashInput A C)` vs. Algorithm 4/5 Step 5.
   * `Cslib.Crypto.Protocols.AEAD.Committing.gcmJ0` (in `Attacks.lean`) vs.
     `Standards.Sp80038d.J₀` (Algorithm 4 Step 2 / §7.1) for both 96-bit and non-96-bit IVs.
2. **RFC 8452 (AES-GCM-SIV, 128-bit and 256-bit keys):**
   * `polyval` vs. `Standards.Rfc8452.POLYVAL_strings` (§3, unconditional on all block lists).
   * `polyval H (gcmSivHashBlocks aad pt)` vs. `Standards.Rfc8452.POLYVAL_bytes` on
     `Standards.Rfc8452.series` (§4, under bit-length bounds `< 2^64`).
   * `gcmSivDeriveKeys128` / `gcmSivDeriveKeys256` vs. `Standards.Rfc8452.messageKeys` and
     `Standards.Rfc8452.Pseudocode.derive_keys` (§4).
   * `gcmSivTagInput` / `gcmSivTag` vs. `Standards.Rfc8452.tag` (§4).
   * `gcmSivCtrBlock` / `gcmSivCtrEncrypt` vs. `Standards.Rfc8452.initialCounter`, `advance`, and
     `counterMode` (§4, unconditional on message length).
   * `gcmSivCipher128` / `gcmSivCipher256` / `aes128GcmSivCipher` / `aes256GcmSivCipher` seal and
     open vs. `Standards.Rfc8452.{encrypt, decrypt, AEAD_AES_128_GCM_SIV, AEAD_AES_256_GCM_SIV}`
     (§§4-6, parameterized by `MatchesAes128` / `MatchesAes256` under RFC 8452's `2^36`-byte limits).

We also include non-vacuity witnesses for all preconditions and three formal counterexample theorems
documenting the RFC 8452 input-length limit divergence (`P_MAX = A_MAX = 2^36`, `C_MAX = 2^36 + 16`,
CTR counter wrap at `2^32` blocks, and the `2^61`-byte AAD length-field wrap forgery).

Upstream reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

namespace SpecEquiv.Rfc8452AesGcmSivGhash

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD.Committing
open SpecEquiv

/-! ## 1. Bit-block & byte helpers extending `SpecEquiv.Basic` -/

/-- Convert `Cslib.BitString 128` (`Fin 128 → Bool`) to `Standards.Sp80038d.Block` (`Vector Bool 128`). -/
def bitString128ToStd (b : BitString 128) : Standards.Sp80038d.Block :=
  Vector.ofFn b

/-- Convert `Standards.Sp80038d.Block` (`Vector Bool 128`) to `Cslib.BitString 128`. -/
def bitString128OfStd (b : Standards.Sp80038d.Block) : BitString 128 :=
  fun i => b[i.val]

@[simp] theorem getElem_bitString128ToStd (b : BitString 128) (i : ℕ) (hi : i < 128) :
    (bitString128ToStd b)[i]'hi = b ⟨i, hi⟩ := by
  simp [bitString128ToStd]

@[simp] theorem bitString128OfStd_bitString128ToStd (b : BitString 128) :
    bitString128OfStd (bitString128ToStd b) = b := by
  funext i
  simp [bitString128OfStd, bitString128ToStd]

@[simp] theorem bitString128ToStd_bitString128OfStd (b : Standards.Sp80038d.Block) :
    bitString128ToStd (bitString128OfStd b) = b := by
  ext i hi
  simp [bitString128OfStd, bitString128ToStd]

theorem bitString128ToStd_injective : Function.Injective bitString128ToStd :=
  Function.LeftInverse.injective bitString128OfStd_bitString128ToStd

@[simp] theorem bitString128ToStd_zero :
    bitString128ToStd (0 : BitString 128) = Standards.zeros 128 := by
  ext i hi
  simp only [getElem_bitString128ToStd, Standards.zeros, Vector.getElem_replicate]
  rfl

theorem bitString128ToStd_add (a b : BitString 128) :
    bitString128ToStd (a + b) = Vector.zipWith (· ^^ ·) (bitString128ToStd a) (bitString128ToStd b) := by
  ext i hi
  simp only [getElem_bitString128ToStd, Vector.getElem_zipWith]
  rfl

private theorem cslibByteToStd_and_7f (a : Cslib.Crypto.Byte) :
    cslibByteToStd ⟨a.val &&& 0x7f, Nat.and_lt_two_pow _ (by decide)⟩ =
      cslibByteToStd a &&& 0x7f#8 := by
  apply BitVec.eq_of_toNat_eq
  simp [cslibByteToStd, BitVec.toNat_and]

private theorem cslibByteToStd_or_80 (a : Cslib.Crypto.Byte) :
    cslibByteToStd ⟨a.val ||| 0x80, Nat.or_lt_two_pow a.isLt (by decide)⟩ =
      cslibByteToStd a ||| 0x80#8 := by
  apply BitVec.eq_of_toNat_eq
  simp [cslibByteToStd, BitVec.toNat_or]

/-! ## 2. Shared `GF(2^128)` polynomial-basis bridges (`X^128 + X^7 + X^2 + X + 1`) -/

private noncomputable abbrev gf128Mod : Polynomial (ZMod 2) := Cslib.leastIrreducible 128
private noncomputable abbrev gf128Root : BinaryField 128 := AdjoinRoot.root gf128Mod

private theorem gf128Root_ne_zero : gf128Root ≠ 0 := by
  intro h
  have hval := congrArg (fun x => (BinaryField.equivFin (w := 128) (by decide) x).val) h
  rw [BinaryField.val_equivFin_root (by decide), BinaryField.val_equivFin_zero (by decide)] at hval
  omega

private theorem gf128_char2_add_self (x : BinaryField 128) : x + x = 0 := by
  have h2 : (2 : BinaryField 128) = 0 := CharP.cast_eq_zero (BinaryField 128) 2
  calc x + x = (1 + 1) * x := by ring
    _ = (2 : BinaryField 128) * x := by norm_num
    _ = 0 := by rw [h2, zero_mul]

private theorem gf128Root_pow_128 :
    gf128Root ^ 128 = gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1 := by
  have h0 : AdjoinRoot.mk gf128Mod (Cslib.leastIrreducible 128) = 0 := AdjoinRoot.mk_self
  rw [GF2Pow128.leastIrreducible_128_eq] at h0
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h0
  have hadd := congrArg (· + (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1)) h0
  simp only [zero_add] at hadd
  calc gf128Root ^ 128
      = gf128Root ^ 128 +
          ((gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1) +
           (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1)) := by
            rw [gf128_char2_add_self, add_zero]
    _ = (gf128Root ^ 128 + gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1) +
          (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1) := by ring
    _ = gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1 := hadd

private theorem val_value_bitString128ToStd (b : BitString 128) :
    (Standards.Sp80038d.value (bitString128ToStd b)).toNat = (BitString.equivFin 128 b).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem hi,
      Standards.Sp80038d.getElem_value, getElem_bitString128ToStd,
      BitString.testBit_equivFin b ⟨i, hi⟩]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Standards.Sp80038d.value _).isLt
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitString.equivFin 128 b).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem toNat_double_0x87 (b : BitVec 128) :
    (Standards.double 0x87#128 b).toNat =
      (b.toNat <<< 1) ^^^ (if b.toNat.testBit 127 then GF2Pow128.gf128ModCode else 0) := by
  have hmsb : b.msb = b.toNat.testBit 127 := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.testBit_toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Standards.double, hmsb]
  by_cases h127 : b.toNat.testBit 127
  · simp only [h127, ↓reduceIte, BitVec.toNat_xor, Nat.testBit_xor, BitVec.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 128
    · have hmod : GF2Pow128.gf128ModCode.testBit i = (0x87 : ℕ).testBit i := by
        have heq : GF2Pow128.gf128ModCode = 2 ^ 128 * 1 + 0x87 := by
          simp [GF2Pow128.gf128ModCode]
        rw [heq, Nat.testBit_two_pow_mul_add _ (by decide : 0x87 < 2 ^ 128)]
        simp [hi]
      simp [hi, hmod]
    · by_cases heq : i = 128
      · subst heq
        have hmod : GF2Pow128.gf128ModCode.testBit 128 = true := by decide
        have h0x87 : (0x87 : ℕ).testBit 128 = false := by decide
        simp [hmod, h127, h0x87]
      · have hmod : GF2Pow128.gf128ModCode.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : GF2Pow128.gf128ModCode < 2 ^ 129)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb : b.toNat.testBit (i - 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have h0x87 : (0x87 : ℕ).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x87 < 2 ^ 128)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hmod, hb, h0x87]
  · simp only [h127, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, BitVec.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 128
    · simp [hi]
    · by_cases heq : i = 128
      · subst heq
        simp [h127]
      · have hb : b.toNat.testBit (i - 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hb]

private theorem mk_polyOfCode_double_0x87 (b : BitVec 128) :
    AdjoinRoot.mk gf128Mod (polyOfCode (Standards.double 0x87#128 b).toNat) =
      AdjoinRoot.mk gf128Mod (polyOfCode b.toNat) * gf128Root := by
  set x : BinaryField 128 := AdjoinRoot.mk gf128Mod (polyOfCode b.toNat)
  have hx : (BinaryField.equivFin (w := 128) (by decide) x).val = b.toNat :=
    BinaryField.val_equivFin_mk_polyOfCode (w := 128) (by decide) b.isLt
  have hmul := BinaryField.val_equivFin_mul_root (w := 128) (by decide)
    GF2Pow128.leastIrreducible_128 x
  dsimp only at hmul
  rw [hx, ← toNat_double_0x87 b] at hmul
  rw [← hmul, BinaryField.mk_polyOfCode_val_equivFin]

private theorem mk_polyOfCode_multiple_0x87 (k : ℕ) (b : BitVec 128) (c : ℕ) :
    AdjoinRoot.mk gf128Mod (polyOfCode (Standards.multiple 0x87#128 b c k).toNat) =
      AdjoinRoot.mk gf128Mod (polyOfCode b.toNat) *
        AdjoinRoot.mk gf128Mod (polyOfCode (c % 2 ^ k)) := by
  induction k generalizing b c with
  | zero =>
    simp [Standards.multiple, Nat.mod_one]
  | succ k ih =>
    rw [Standards.multiple, BitVec.toNat_xor, polyOfCode_xor, map_add,
      ih (Standards.double 0x87#128 b) (c / 2), mk_polyOfCode_double_0x87]
    have hsplit : c % 2 ^ (k + 1) = 2 * (c / 2 % 2 ^ k) + c % 2 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 := Nat.div_add_mod (c % (2 * 2 ^ k)) 2
      have h2 : c % (2 * 2 ^ k) / 2 = c / 2 % 2 ^ k := by
        rw [Nat.mul_comm]
        exact Nat.mod_mul_left_div_self c 2 (2 ^ k)
      have h3 : c % (2 * 2 ^ k) % 2 = c % 2 := Nat.mod_mod_of_dvd c (dvd_mul_right 2 _)
      rw [hpow]
      omega
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [hsplit, hc, Nat.add_zero, polyOfCode_two_mul, map_mul, AdjoinRoot.mk_X]
      simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (0 : BitVec 128).toNat = 0 from rfl,
        polyOfCode_zero, map_zero, zero_add]
      ring
    · rw [hsplit, hc, polyOfCode_two_mul_add_one, map_add, map_one, map_mul, AdjoinRoot.mk_X]
      simp only [↓reduceIte]
      ring

/-! ## 3. NIST SP 800-38D GHASH and `J₀` equivalence -/

/-- **SP 800-38D §6.3 Algorithm 1 (`mul`) equivalence**: `Standards.Sp80038d.mul` agrees with
field multiplication in `Cslib.BinaryField 128` (`𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)`) via
`BinaryField.equivBits` and `bitString128ToStd`. -/
theorem sp80038d_mul_eq_bf128_mul (X Y : BitString 128) :
    Standards.Sp80038d.mul (bitString128ToStd X) (bitString128ToStd Y) =
      bitString128ToStd (BinaryField.equivBits (w := 128) (by decide)
        ((BinaryField.equivBits (w := 128) (by decide)).symm X *
         (BinaryField.equivBits (w := 128) (by decide)).symm Y)) := by
  have hvalEq : Standards.Sp80038d.value (Standards.Sp80038d.mul (bitString128ToStd X) (bitString128ToStd Y)) =
      Standards.Sp80038d.value (bitString128ToStd (BinaryField.equivBits (w := 128) (by decide)
        ((BinaryField.equivBits (w := 128) (by decide)).symm X *
         (BinaryField.equivBits (w := 128) (by decide)).symm Y))) := by
    apply BitVec.eq_of_toNat_eq
    rw [Standards.Sp80038d.value_mul, val_value_bitString128ToStd, val_value_bitString128ToStd]
    set e := BinaryField.equivBits (w := 128) (by decide)
    have hmk := mk_polyOfCode_multiple_0x87 128
      (Standards.Sp80038d.value (bitString128ToStd Y))
      (Standards.Sp80038d.value (bitString128ToStd X)).toNat
    rw [Nat.mod_eq_of_lt (Standards.Sp80038d.value _).isLt,
      val_value_bitString128ToStd, val_value_bitString128ToStd] at hmk
    have hY : AdjoinRoot.mk gf128Mod (polyOfCode (BitString.equivFin 128 Y).val) = e.symm Y := by
      have := BinaryField.mk_polyOfCode_val_equivFin (w := 128) (by decide) (e.symm Y)
      simpa [BinaryField.equivFin, e] using this
    have hX : AdjoinRoot.mk gf128Mod (polyOfCode (BitString.equivFin 128 X).val) = e.symm X := by
      have := BinaryField.mk_polyOfCode_val_equivFin (w := 128) (by decide) (e.symm X)
      simpa [BinaryField.equivFin, e] using this
    rw [hY, hX, mul_comm] at hmk
    have hval := congrArg (fun z => (BinaryField.equivFin (w := 128) (by decide) z).val) hmk
    rw [BinaryField.val_equivFin_mk_polyOfCode (w := 128) (by decide) (Standards.multiple ..).isLt]
      at hval
    rw [BinaryField.equivFin, Equiv.trans_apply] at hval
    exact hval
  have hbits := congrArg Standards.bitsLsb hvalEq
  rwa [Standards.Sp80038d.bitsLsb_value, Standards.Sp80038d.bitsLsb_value] at hbits

private theorem ghash128_eq_foldl_sp80038d (H : BitString 128) (blocks : List (BitString 128)) :
    bitString128ToStd (ghash128 H blocks) =
      blocks.foldl (fun Y b =>
        Standards.Sp80038d.mul (Vector.zipWith (· ^^ ·) Y (bitString128ToStd b))
          (bitString128ToStd H))
        (Standards.zeros 128) := by
  induction blocks using List.reverseRecOn with
  | nil =>
    simp [ghash128_nil]
  | append_singleton xs a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, ← bitString128ToStd_add,
      sp80038d_mul_eq_bf128_mul]
    congr 1
    simp only [ghash128, ghashBits_def, List.map_append, List.map_singleton, ghash_concat,
      map_add, AddEquiv.symm_apply_apply]

private theorem length_flatMap_ofFn_128 (blocks : List (BitString 128)) :
    (blocks.flatMap List.ofFn).length = blocks.length * 128 := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
    omega

private theorem block_flatMap_ofFn (blocks : List (BitString 128)) (i : Fin blocks.length) :
    Standards.block 128 (blocks.flatMap List.ofFn)
        (i.cast (by rw [length_flatMap_ofFn_128, Nat.mul_div_cancel _ (by decide)])) =
      bitString128ToStd (blocks[i]) := by
  have hlen := length_flatMap_ofFn_128 blocks
  have hto : BitString.toBlocks 128 (blocks.flatMap List.ofFn) = blocks :=
    BitString.toBlocks_flatMap_ofFn (by decide) blocks
  ext j hj
  simp only [Standards.block, Standards.first, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_take, List.getElem_drop, Fin.val_cast, getElem_bitString128ToStd]
  have hto' : BitString.padBlocks 128 (blocks.flatMap List.ofFn).length (blocks.flatMap List.ofFn) =
      blocks := hto
  have hi : i.val < (BitString.padBlocks 128 (blocks.flatMap List.ofFn).length
      (blocks.flatMap List.ofFn)).length := by
    rw [hto']; exact i.isLt
  have hpad := BitString.padBlocks_getElem_apply 128 (blocks.flatMap List.ofFn).length
    (blocks.flatMap List.ofFn) i.val (by rw [hlen, Nat.mul_div_cancel _ (by decide)]; exact i.isLt)
    ⟨j, hj⟩
  have hget : ((BitString.padBlocks 128 (blocks.flatMap List.ofFn).length
      (blocks.flatMap List.ofFn))[i.val]'hi) ⟨j, hj⟩ =
      (blocks[i.val]) ⟨j, hj⟩ :=
    congrFun (List.getElem_of_eq hto' hi) ⟨j, hj⟩
  simp only [Fin.getElem_fin]
  rw [← hget, hpad, List.getD_eq_getElem _ _ (by rw [hlen]; nlinarith [i.isLt])]
  congr 1
  ring

/-- **SP 800-38D §6.4 Algorithm 2 (`GHASH`) equivalence (block-list form)**: for any hash subkey `H`
and nonempty list of 128-bit blocks `blocks`, `Cslib.Crypto.ghash128 H blocks` equals
`Standards.Sp80038d.GHASH` on the flattened bit string `blocks.flatMap List.ofFn`. -/
theorem ghash128_eq_Sp80038d_GHASH (H : BitString 128) (blocks : List (BitString 128))
    (hne : blocks ≠ []) :
    bitString128ToStd (ghash128 H blocks) =
      Standards.Sp80038d.GHASH (bitString128ToStd H) (blocks.flatMap List.ofFn)
        (by
          have hpos : 0 < blocks.length := List.length_pos_iff.mpr hne
          rw [length_flatMap_ofFn_128]
          exact ⟨by omega, dvd_mul_left 128 blocks.length⟩) := by
  have hlen : (blocks.flatMap List.ofFn).length / 128 = blocks.length := by
    rw [length_flatMap_ofFn_128, Nat.mul_div_cancel _ (by decide)]
  rw [ghash128_eq_foldl_sp80038d, Standards.Sp80038d.GHASH_eq]
  have hmap : (List.finRange ((blocks.flatMap List.ofFn).length / 128)).map
      (Standards.block 128 (blocks.flatMap List.ofFn)) =
      blocks.map bitString128ToStd := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, hlen]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    have hi' : i < blocks.length := by
      simp only [List.length_map, List.length_finRange, hlen] at hi
      exact hi
    have hb := block_flatMap_ofFn blocks ⟨i, hi'⟩
    simpa using hb
  rw [← List.foldl_map (f := bitString128ToStd)
      (g := fun Y b => Standards.Sp80038d.mul (Vector.zipWith (· ^^ ·) Y b) (bitString128ToStd H)),
    ← hmap, List.foldl_map]
  rfl

/-- **SP 800-38D §6.4 Algorithm 2 (`GHASH`) equivalence (bit-string form)**: for any SP 800-38D
hash subkey `H` and bit string `X` of positive multiple-of-128 bit length, `Cslib.Crypto.ghash128`
on `BitString.toBlocks 128 X` equals `Standards.Sp80038d.GHASH H X h`. -/
theorem ghash128_toBlocks_eq_Sp80038d_GHASH (H : Standards.Sp80038d.Block) (X : Standards.Bits)
    (h : 0 < X.length ∧ 128 ∣ X.length) :
    bitString128ToStd (ghash128 (bitString128OfStd H) (BitString.toBlocks 128 X)) =
      Standards.Sp80038d.GHASH H X h := by
  have hne : BitString.toBlocks 128 X ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    simp only [BitString.length_toBlocks, List.length_nil] at hl
    obtain ⟨m, hm⟩ := h.2
    have : 0 < m := by omega
    rw [hm, Nat.mul_div_cancel_left _ (by decide)] at hl
    omega
  have hEq := ghash128_eq_Sp80038d_GHASH (bitString128OfStd H) (BitString.toBlocks 128 X) hne
  rw [bitString128ToStd_bitString128OfStd] at hEq
  have hflat : (BitString.toBlocks 128 X).flatMap List.ofFn = X :=
    BitString.flatMap_ofFn_toBlocks h.2
  simpa [hflat] using hEq

private theorem gcmBlocks_flatMap_eq (s : List Bool) :
    (gcmBlocks s).flatMap List.ofFn =
      s ++ (Standards.zeros (128 * Standards.ceilDiv s.length 128 - s.length)).toList := by
  have hlen1 : ((gcmBlocks s).flatMap List.ofFn).length = (s.length + 127) / 128 * 128 := by
    rw [length_flatMap_ofFn_128, length_gcmBlocks]
  have hlen2 : (s ++ (Standards.zeros (128 * Standards.ceilDiv s.length 128 - s.length)).toList).length =
      (s.length + 127) / 128 * 128 := by
    simp only [List.length_append, Vector.length_toList, Standards.ceilDiv]
    omega
  have hto : BitString.toBlocks 128 ((gcmBlocks s).flatMap List.ofFn) = gcmBlocks s :=
    BitString.toBlocks_flatMap_ofFn (by decide) (gcmBlocks s)
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun t ht1 ht2 => ?_
  have hq : t / 128 < (gcmBlocks s).length := by
    rw [length_gcmBlocks]; omega
  have hto' : BitString.padBlocks 128 ((gcmBlocks s).flatMap List.ofFn).length
      ((gcmBlocks s).flatMap List.ofFn) = gcmBlocks s := hto
  have hpad1 := BitString.padBlocks_getElem_apply 128 ((gcmBlocks s).flatMap List.ofFn).length
    ((gcmBlocks s).flatMap List.ofFn) (t / 128) (by rw [hlen1, Nat.mul_div_cancel _ (by decide)]; omega)
    ⟨t % 128, Nat.mod_lt _ (by decide)⟩
  have hget1 : ((BitString.padBlocks 128 ((gcmBlocks s).flatMap List.ofFn).length
      ((gcmBlocks s).flatMap List.ofFn))[t / 128]'(by rw [hto']; exact hq))
      ⟨t % 128, Nat.mod_lt _ (by decide)⟩ =
      ((gcmBlocks s)[t / 128]'hq) ⟨t % 128, Nat.mod_lt _ (by decide)⟩ :=
    congrFun (List.getElem_of_eq hto' (by rw [hto']; exact hq)) ⟨t % 128, Nat.mod_lt _ (by decide)⟩
  rw [hpad1, List.getD_eq_getElem _ _ (by rw [Nat.div_add_mod' t 128]; exact ht1)] at hget1
  have hpad2 := BitString.padBlocks_getElem_apply 128 ((s.length + 127) / 128 * 128) s
    (t / 128) (by rw [Nat.mul_div_cancel _ (by decide)]; omega) ⟨t % 128, Nat.mod_lt _ (by decide)⟩
  have hleft : ((gcmBlocks s).flatMap List.ofFn)[t]'ht1 = s.getD t false := by
    have ht' : t / 128 * 128 + t % 128 = t := Nat.div_add_mod' t 128
    simpa [gcmBlocks, ht'] using hget1.trans hpad2
  rw [hleft, List.getElem_append]
  split_ifs with hts
  · exact List.getD_eq_getElem s false hts
  · rw [List.getD_eq_default s false (by omega)]
    simp only [Standards.zeros, Vector.getElem_toList, Vector.getElem_replicate]
    rfl

private theorem gcmLengthBlock_ofFn_eq (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    List.ofFn (gcmLengthBlock a b) =
      (Standards.binary a 64 ha).toList ++ (Standards.binary b 64 hb).toList := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append, Vector.length_toList]) fun i hi _ => ?_
  simp only [List.getElem_ofFn, gcmLengthBlock, List.getElem_append, Vector.length_toList,
    Vector.getElem_toList, Standards.binary, Standards.getElem_bitsMsb,
    ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNatLT]
  split_ifs with h64
  · rfl
  · congr 1; omega

/-- **SP 800-38D Algorithm 4/5 Step 5 GHASH-input equivalence**: flattening `Cslib.Crypto.gcmHashInput A C`
equals the exact padded bit string `A ‖ 0^v ‖ C ‖ 0^u ‖ [len(A)]_64 ‖ [len(C)]_64` hashed by
`Standards.Sp80038d.GCM_AE` and `GCM_AD`. -/
theorem gcmHashInput_flatMap_eq_Sp80038d (A C : List Bool)
    (hA : A.length < 2 ^ 64) (hC : C.length < 2 ^ 64) :
    (gcmHashInput A C).flatMap List.ofFn =
      A ++ (Standards.zeros (128 * Standards.ceilDiv A.length 128 - A.length)).toList ++
      C ++ (Standards.zeros (128 * Standards.ceilDiv C.length 128 - C.length)).toList ++
      (Standards.binary A.length 64 hA).toList ++
      (Standards.binary C.length 64 hC).toList := by
  simp only [gcmHashInput, List.flatMap_append, List.flatMap_singleton,
    gcmBlocks_flatMap_eq, gcmLengthBlock_ofFn_eq A.length C.length hA hC, List.append_assoc]

/-- **SP 800-38D GCM GHASH invocation equivalence**: `Cslib.Crypto.ghash128 H (gcmHashInput A C)`
equals `Standards.Sp80038d.GHASH` on the Algorithm 4/5 Step 5 padded input whenever
`A.length < 2 ^ 64` and `C.length < 2 ^ 64`. -/
theorem ghash128_gcmHashInput_eq_Sp80038d_GHASH (H : BitString 128) (A C : List Bool)
    (hA : A.length < 2 ^ 64) (hC : C.length < 2 ^ 64) :
    bitString128ToStd (ghash128 H (gcmHashInput A C)) =
      Standards.Sp80038d.GHASH (bitString128ToStd H)
        (A ++ (Standards.zeros (128 * Standards.ceilDiv A.length 128 - A.length)).toList ++
         C ++ (Standards.zeros (128 * Standards.ceilDiv C.length 128 - C.length)).toList ++
         (Standards.binary A.length 64 hA).toList ++
         (Standards.binary C.length 64 hC).toList)
        (by simp [Standards.ceilDiv]; omega) := by
  have hne : gcmHashInput A C ≠ [] := by simp [gcmHashInput]
  have hEq := ghash128_eq_Sp80038d_GHASH H (gcmHashInput A C) hne
  simpa [gcmHashInput_flatMap_eq_Sp80038d A C hA hC] using hEq

/-- **SP 800-38D §7.1 Algorithm 4 Step 2 (`J₀`) equivalence**: `gcmJ0 H iv` (in `Attacks.lean`)
equals `Standards.Sp80038d.J₀` for every IV of bit length `< 2^64` (both 96-bit and non-96-bit). -/
theorem gcmJ0_eq_Sp80038d_J0 (H : BitString 128) (iv : List Bool) (hiv : iv.length < 2 ^ 64) :
    bitString128ToStd (gcmJ0 H iv) = Standards.Sp80038d.J₀ (bitString128ToStd H) iv hiv := by
  unfold gcmJ0 Standards.Sp80038d.J₀
  split_ifs with h96
  · ext i hi
    simp only [getElem_bitString128ToStd, gcmIv96Block, Standards.getElem_first,
      List.getElem_append, Vector.getElem_toList]
    by_cases h1 : i < 96
    · have h1' : i < iv.length := by omega
      have h1'' : i < (iv ++ (Standards.zeros 31).toList).length := by simp; omega
      simp only [h1, ↓reduceIte, h1'', h1', ↓reduceDIte, List.getD_eq_getElem iv false h1']
    · simp only [h1, ↓reduceIte]
      by_cases h127 : i = 127
      · subst h127
        simp only [decide_true, List.length_append, Vector.length_toList, h96,
          show 127 - (96 + 31) = 0 by decide, List.getElem_singleton]
        rfl
      · have hlt : i < (iv ++ (Standards.zeros 31).toList).length := by simp; omega
        have hnot : ¬ i < iv.length := by omega
        simp only [decide_eq_false h127, hlt, hnot, ↓reduceDIte, Standards.zeros,
          Vector.getElem_replicate]
        rfl
  · rw [ghash128_gcmHashInput_eq_Sp80038d_GHASH H [] iv (by decide) hiv]
    congr 1
    have hbin0 : (Standards.binary 0 64 (by decide)).toList = (Standards.zeros 64).toList := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [Vector.getElem_toList, Standards.binary, Standards.getElem_bitsMsb,
        Standards.zeros, Vector.getElem_replicate, ← BitVec.getLsbD_eq_getElem,
        BitVec.getLsbD_ofNatLT, Nat.zero_testBit]
      rfl
    have hz0 : (Standards.zeros (128 * Standards.ceilDiv 0 128 - 0)).toList = [] := by
      simp [Standards.ceilDiv]
    have hzAdd : ∀ a b : ℕ, (Standards.zeros a).toList ++ (Standards.zeros b).toList =
        (Standards.zeros (a + b)).toList := fun a b => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_append, Vector.getElem_toList, Standards.zeros, Vector.getElem_replicate]
      split_ifs <;> rfl
    simp only [List.length_nil, hz0, List.nil_append, hbin0, List.append_assoc, hzAdd]

/-! ## 4. RFC 8452 POLYVAL equivalence (directly against `Standards.Rfc8452`, unconditional) -/

private theorem testBit_fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) (j : ℕ) :
    (fixedBytesToNatLE b).testBit j =
      if h : j / 8 < k then (b ⟨j / 8, h⟩).val.testBit (j % 8) else false := by
  induction k generalizing j with
  | zero =>
    simp [fixedBytesToNatLE]
  | succ k ih =>
    have hstep : fixedBytesToNatLE b =
        2 ^ 8 * fixedBytesToNatLE (fun i : Fin k => b i.succ) + (b 0).val := by
      rw [← bytesToNatLE_toList, FixedBytes.toList, List.ofFn_succ, bytesToNatLE_cons,
        Nat.add_comm, show (256 : ℕ) = 2 ^ 8 from rfl]
      simpa only [FixedBytes.toList] using congrArg (2 ^ 8 * · + (b 0).val)
        (bytesToNatLE_toList (fun i : Fin k => b i.succ))
    rw [hstep, Nat.testBit_two_pow_mul_add _ (b 0).isLt]
    by_cases hj : j < 8
    · have hdiv : j / 8 = 0 := Nat.div_eq_of_lt hj
      have hmod : j % 8 = j := Nat.mod_eq_of_lt hj
      simp [hj, hdiv, hmod]
    · simp only [hj, ↓reduceIte, ih (fun i : Fin k => b i.succ) (j - 8)]
      have hdiv : (j - 8) / 8 + 1 = j / 8 := by omega
      have hmod : (j - 8) % 8 = j % 8 := by omega
      by_cases hk : j / 8 < k + 1
      · have hk' : (j - 8) / 8 < k := by omega
        simp only [hk, hk', ↓reduceDIte, hmod]
        have hfin : (⟨(j - 8) / 8, hk'⟩ : Fin k).succ = ⟨j / 8, hk⟩ := Fin.ext hdiv
        rw [hfin]
      · have hk' : ¬ (j - 8) / 8 < k := by omega
        simp [hk, hk']

private theorem getElem_bitsOfBytesLsb (Y : Standards.Bytes) (k : ℕ)
    (hk : k < (Standards.bitsOfBytesLsb Y).length) :
    (Standards.bitsOfBytesLsb Y)[k]'hk = (Y[k / 8]'(by simp at hk; omega))[k % 8]'(by omega) := by
  induction Y generalizing k with
  | nil => simp at hk
  | cons c Y ihY =>
    simp only [show Standards.bitsOfBytesLsb (c :: Y) =
        (Standards.bitsLsb c).toList ++ Standards.bitsOfBytesLsb Y from rfl,
      List.getElem_append, Vector.length_toList]
    split
    · simp [show k / 8 = 0 by omega, show k % 8 = k by omega]
    · rw [ihY]
      simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]

private theorem toNat_rfc8452_element (b : FixedBytes 16) :
    (Standards.Rfc8452.element (fixedBytesToStdVec b)).toNat = fixedBytesToNatLE b := by
  have hlt : Standards.natOfBitsLsb (Standards.bitsOfBytesLsb (fixedBytesToStdVec b).toList) < 2 ^ 128 := by
    have h := Standards.natOfBitsLsb_lt (Standards.bitsOfBytesLsb (fixedBytesToStdVec b).toList)
    simpa using h
  rw [Standards.Rfc8452.element, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Standards.testBit_natOfBitsLsb, testBit_fixedBytesToNatLE]
  by_cases hj : j < 128
  · have hj' : j < (Standards.bitsOfBytesLsb (fixedBytesToStdVec b).toList).length := by simp; omega
    rw [List.getElem?_eq_getElem hj', Option.getD_some, getElem_bitsOfBytesLsb _ j hj']
    simp only [Vector.getElem_toList, getElem_fixedBytesToStdVec, show j / 8 < 16 by omega,
      ↓reduceDIte, ← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat, toNat_cslibByteToStd]
  · have hj' : (Standards.bitsOfBytesLsb (fixedBytesToStdVec b).toList).length ≤ j := by simp; omega
    rw [List.getElem?_eq_none hj', Option.getD_none]
    simp [show ¬ j / 8 < 16 by omega]

private theorem rfc8452_string_eq (a : Standards.Rfc8452.Element) :
    Standards.Rfc8452.string a = fixedBytesToStdVec (natToFixedBytesLE 16 a.toNat) := by
  have h := toNat_rfc8452_element (natToFixedBytesLE 16 a.toNat)
  rw [fixedBytesToNatLE_natToFixedBytesLE a.isLt] at h
  have hel : Standards.Rfc8452.element (fixedBytesToStdVec (natToFixedBytesLE 16 a.toNat)) = a :=
    BitVec.eq_of_toNat_eq h
  generalize hv : fixedBytesToStdVec (natToFixedBytesLE 16 a.toNat) = v
  rw [hv] at hel
  rw [← hel, Standards.Rfc8452.string]
  have hbits : Standards.bitsLsb (Standards.Rfc8452.element v) =
      (⟨(Standards.bitsOfBytesLsb v.toList).toArray, by simp⟩ : Vector Bool (8 * 16)) := by
    ext k hk
    have hk' : k < (Standards.bitsOfBytesLsb v.toList).length := by simp; omega
    simp only [Standards.getElem_bitsLsb, Standards.Rfc8452.element, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_ofNat, Standards.testBit_natOfBitsLsb, Vector.getElem_mk,
      List.getElem_toArray, show k < 128 by omega, decide_true, Bool.true_and]
    rw [List.getElem?_eq_getElem hk', Option.getD_some]
  rw [hbits]
  exact bytesOfBitsLsb_bitsOfBytesLsb v

/-- Map a `BitVec 128` into `BinaryField 128` (`𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)`) via 128-bit
reversal. -/
private noncomputable def toFG (x : BitVec 128) : BinaryField 128 :=
  AdjoinRoot.mk gf128Mod (polyOfCode (bitrev128Nat x.toNat))

private theorem val_equivFin_toFG (x : BitVec 128) :
    (BinaryField.equivFin (w := 128) (by decide) (toFG x)).val = bitrev128Nat x.toNat :=
  BinaryField.val_equivFin_mk_polyOfCode (w := 128) (by decide) (bitrev128Nat_lt _)

private theorem bitrev128Nat_xor (a b : ℕ) :
    bitrev128Nat (a ^^^ b) = bitrev128Nat a ^^^ bitrev128Nat b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 128
  · rw [testBit_bitrev128Nat _ hi, testBit_bitrev128Nat _ hi, testBit_bitrev128Nat _ hi,
      Nat.testBit_xor]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

private theorem mk_polyOfCode_eq_sum (n : ℕ) : ∀ m < 2 ^ n,
    AdjoinRoot.mk gf128Mod (polyOfCode m) =
      ∑ i : Fin n, if m.testBit i.val then gf128Root ^ i.val else 0 := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    intro m hm
    have hm2 : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ, Nat.testBit_zero]
    have hih := ih (m / 2) hm2
    have hmul : ∑ i : Fin n, (if (m / 2).testBit i.val then gf128Root ^ (i.val + 1) else 0) =
        gf128Root * ∑ i : Fin n, (if (m / 2).testBit i.val then gf128Root ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hmul, ← hih]
    have hsplit : m = 2 * (m / 2) + m % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · conv_lhs => rw [hsplit, h0, Nat.add_zero]
      rw [polyOfCode_two_mul, map_mul, AdjoinRoot.mk_X]
      simp [h0]
    · conv_lhs => rw [hsplit, h1]
      rw [polyOfCode_two_mul_add_one, map_add, map_one, map_mul, AdjoinRoot.mk_X]
      simp [h1]

/-- Evaluate a degree `< 255` polynomial `p : BitVec 255` at `gf128Root⁻¹` in `BinaryField 128`. -/
private noncomputable def evalInv (p : BitVec 255) : BinaryField 128 :=
  ∑ i : Fin 255, if p[i] then (gf128Root⁻¹) ^ i.val else 0

private theorem evalInv_zero : evalInv 0#255 = 0 := by
  simp [evalInv]

private theorem evalInv_xor (p q : BitVec 255) : evalInv (p ^^^ q) = evalInv p + evalInv q := by
  rw [evalInv, evalInv, evalInv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.getElem_fin, BitVec.getElem_xor]
  cases p[i.val] <;> cases q[i.val] <;> simp [gf128_char2_add_self]

private theorem evalInv_one_shiftLeft (m : ℕ) (hm : m < 255) :
    evalInv (1#255 <<< m) = (gf128Root⁻¹) ^ m := by
  rw [evalInv, Finset.sum_eq_single ⟨m, hm⟩]
  · simp [Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_shiftLeft, hm]
  · intro i _ hne
    have hne' : i.val ≠ m := fun h => hne (Fin.ext h)
    have hbit : (1#255 <<< m)[i] = false := by
      rw [Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_shiftLeft]
      by_cases hle : m ≤ i.val
      · simp [show i.val - m ≠ 0 by omega]
      · simp [hle]
    simp [hbit]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem evalInv_irreducible_shiftLeft (k : Fin 127) :
    evalInv (Standards.Rfc8452.irreducible <<< k.val) = 0 := by
  have hshift : ∀ a : ℕ, (1#255 <<< a) <<< k.val = 1#255 <<< (a + k.val) := fun a => by
    ext i hi
    simp only [BitVec.getElem_shiftLeft]
    by_cases h1 : i < k.val
    · have h3 : i < a + k.val := by omega
      simp [h1, h3]
    · by_cases h2 : i - k.val < a
      · have h3 : i < a + k.val := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ i < a + k.val := by omega
        simp [h1, h2, h3, show i - k.val - a = i - (a + k.val) by omega]
  simp only [Standards.Rfc8452.irreducible, Standards.Rfc8452.x, BitVec.shiftLeft_xor_distrib,
    hshift, evalInv_xor, evalInv_one_shiftLeft _ (by omega : 128 + k.val < 255),
    evalInv_one_shiftLeft _ (by omega : 127 + k.val < 255),
    evalInv_one_shiftLeft _ (by omega : 126 + k.val < 255),
    evalInv_one_shiftLeft _ (by omega : 121 + k.val < 255),
    evalInv_one_shiftLeft _ (by omega : 0 + k.val < 255)]
  have hrel : (gf128Root⁻¹) ^ 128 + (gf128Root⁻¹) ^ 127 + (gf128Root⁻¹) ^ 126 +
      (gf128Root⁻¹) ^ 121 + 1 = 0 := by
    have hmul : gf128Root ^ 128 * ((gf128Root⁻¹) ^ 128 + (gf128Root⁻¹) ^ 127 +
        (gf128Root⁻¹) ^ 126 + (gf128Root⁻¹) ^ 121 + 1) = 0 := by
      have cancel : ∀ d ≤ 128, gf128Root ^ 128 * (gf128Root⁻¹) ^ d = gf128Root ^ (128 - d) := by
        intro d hd
        have hs : gf128Root ^ 128 = gf128Root ^ (128 - d) * gf128Root ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hd]
        rw [hs, mul_assoc, ← mul_pow, mul_inv_cancel₀ gf128Root_ne_zero, one_pow, mul_one]
      rw [mul_add, mul_add, mul_add, mul_add, cancel 128 (by decide), cancel 127 (by decide),
        cancel 126 (by decide), cancel 121 (by decide), mul_one, gf128Root_pow_128]
      calc 1 + gf128Root ^ 1 + gf128Root ^ 2 + gf128Root ^ 7 +
            (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1)
          = (1 + 1) + (gf128Root + gf128Root) + (gf128Root ^ 2 + gf128Root ^ 2) +
            (gf128Root ^ 7 + gf128Root ^ 7) := by ring
        _ = 0 := by simp only [gf128_char2_add_self, add_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 128 gf128Root_ne_zero)
  calc (gf128Root⁻¹) ^ (128 + k.val) + (gf128Root⁻¹) ^ (127 + k.val) +
        (gf128Root⁻¹) ^ (126 + k.val) + (gf128Root⁻¹) ^ (121 + k.val) +
        (gf128Root⁻¹) ^ (0 + k.val)
      = ((gf128Root⁻¹) ^ 128 + (gf128Root⁻¹) ^ 127 + (gf128Root⁻¹) ^ 126 +
          (gf128Root⁻¹) ^ 121 + 1) * (gf128Root⁻¹) ^ k.val := by
        simp only [pow_add, Nat.zero_add]; ring
    _ = 0 := by rw [hrel, zero_mul]

private theorem evalInv_poly_sum (a : BitVec 128) :
    evalInv (Standards.Rfc8452.poly a) = ∑ j : Fin 128, if a[j] then (gf128Root⁻¹) ^ j.val else 0 := by
  rw [evalInv, Fin.sum_univ_add (a := 128) (b := 127)]
  have hupper : ∑ j : Fin 127,
      (if (Standards.Rfc8452.poly a)[Fin.natAdd 128 j] then
        (gf128Root⁻¹) ^ (Fin.natAdd 128 j).val else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hbit : (Standards.Rfc8452.poly a)[Fin.natAdd 128 j] = false := by
      rw [Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, Standards.Rfc8452.poly,
        BitVec.getLsbD_append]
      simp
    simp [hbit]
  rw [hupper, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbit : (Standards.Rfc8452.poly a)[Fin.castAdd 127 j] = a[j] := by
    rw [Fin.getElem_fin, Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
      Standards.Rfc8452.poly, BitVec.getLsbD_append]
    simp [j.isLt]
  simp [hbit]

private theorem evalInv_poly (a : BitVec 128) :
    evalInv (Standards.Rfc8452.poly a) = (gf128Root⁻¹) ^ 127 * toFG a := by
  have htoFG : toFG a = ∑ j : Fin 128, if a[j] then gf128Root ^ (127 - j.val) else 0 := by
    rw [toFG, mk_polyOfCode_eq_sum 128 _ (bitrev128Nat_lt _)]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
    rw [testBit_bitrev128Nat _ i.isLt, BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem (by omega)]
    simp only [Fin.getElem_fin, Fin.revPerm_apply, Fin.val_rev,
      show 128 - (i.val + 1) = 127 - i.val by omega,
      show 127 - (127 - i.val) = i.val by omega]
  rw [htoFG, Finset.mul_sum, evalInv_poly_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have hpow : (gf128Root⁻¹) ^ 127 = (gf128Root⁻¹) ^ j.val * (gf128Root⁻¹) ^ (127 - j.val) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, mul_assoc, ← mul_pow, inv_mul_cancel₀ gf128Root_ne_zero, one_pow, mul_one]
  · simp

private theorem evalInv_poly_shiftLeft (a : BitVec 128) (k : Fin 128) :
    evalInv (Standards.Rfc8452.poly a <<< k.val) =
      evalInv (Standards.Rfc8452.poly a) * (gf128Root⁻¹) ^ k.val := by
  let emb : Fin 128 → Fin 255 := fun j => ⟨j.val + k.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun j1 j2 h => by
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp [emb] at hv; omega)
  rw [evalInv, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), evalInv_poly_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbit : (Standards.Rfc8452.poly a <<< k.val)[emb j] = a[j] := by
      rw [Fin.getElem_fin, Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem,
        ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_shiftLeft, Standards.Rfc8452.poly,
        BitVec.getLsbD_append]
      simp [emb, j.isLt, show j.val + k.val < 255 by omega]
    simp only [hbit, emb, pow_add]
    split_ifs <;> ring
  · intro i _ hni
    have hbit : (Standards.Rfc8452.poly a <<< k.val)[i] = false := by
      rw [Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_shiftLeft]
      by_cases hle : k.val ≤ i.val
      · have hge : ¬ i.val - k.val < 128 := fun hlt =>
          hni (Finset.mem_image.mpr ⟨⟨i.val - k.val, hlt⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [emb]; omega)⟩)
        rw [Standards.Rfc8452.poly, BitVec.getLsbD_append]
        simp [hge]
      · simp [hle]
    simp [hbit]

private theorem evalInv_mul_loop (a b : BitVec 128) :
    evalInv ((List.finRange 128).foldl
        (fun (p : Standards.Rfc8452.Poly) (i : Fin 128) =>
          if b[i] then p ^^^ Standards.Rfc8452.poly a <<< i.val else p)
        0) =
      evalInv (Standards.Rfc8452.poly a) * evalInv (Standards.Rfc8452.poly b) := by
  have hloop : ∀ (n : ℕ) (hn : n ≤ 128) (p0 : Standards.Rfc8452.Poly),
      evalInv ((List.finRange n).foldl
          (fun p (i : Fin n) =>
            if b[i.val]'(lt_of_lt_of_le i.isLt hn) then
              p ^^^ Standards.Rfc8452.poly a <<< i.val
            else p)
          p0) =
        evalInv p0 + evalInv (Standards.Rfc8452.poly a) *
          ∑ i : Fin n, if b[i.val]'(lt_of_lt_of_le i.isLt hn) then (gf128Root⁻¹) ^ i.val else 0 := by
    intro n
    induction n with
    | zero =>
      intro _ p0; simp
    | succ n ih =>
      intro hn p0
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map, Fin.sum_univ_castSucc]
      have hih := ih (by omega) p0
      simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
      split_ifs with hb
      · rw [evalInv_xor, hih, evalInv_poly_shiftLeft a ⟨n, by omega⟩]
        ring
      · rw [hih]; ring
  have h128 := hloop 128 le_rfl 0
  rw [show evalInv 0 = 0 from evalInv_zero, zero_add] at h128
  simpa only [Fin.getElem_fin, evalInv_poly_sum] using h128

private theorem irreducible_shiftLeft_top (k : Fin 127) :
    (Standards.Rfc8452.irreducible <<< k.val)[128 + k.val]'(by omega) = true := by
  revert k; decide

private theorem reduce_loop_spec :
    ∀ (n : ℕ) (hn : n ≤ 127) (p : Standards.Rfc8452.Poly),
      (∀ j (hj : j < 255), 128 + n ≤ j → p[j]'hj = false) →
      let res := (List.finRange n).reverse.foldl
        (fun p (i : Fin n) =>
          if p[128 + i.val]'(by omega) then p ^^^ Standards.Rfc8452.irreducible <<< i.val else p)
        p
      evalInv res = evalInv p ∧ ∀ j (hj : j < 255), 128 ≤ j → res[j]'hj = false := by
  intro n
  induction n with
  | zero =>
    intro _ p hp
    exact ⟨rfl, fun j hj h128 => hp j hj (by omega)⟩
  | succ n ih =>
    intro hn p hp
    have hrev : (List.finRange (n + 1)).reverse =
        Fin.last n :: (List.finRange n).reverse.map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    dsimp only
    rw [hrev, List.foldl_cons, List.foldl_map]
    set p1 : Standards.Rfc8452.Poly :=
      if p[128 + n]'(by omega) then p ^^^ Standards.Rfc8452.irreducible <<< n else p
    have hirr_top : (Standards.Rfc8452.irreducible <<< n)[128 + n]'(by omega) = true :=
      irreducible_shiftLeft_top ⟨n, by omega⟩
    have hirr_above : ∀ j (hj : j < 255), 128 + n < j →
        (Standards.Rfc8452.irreducible <<< n)[j]'hj = false := by
      intro j hj hgt
      have h1 : ∀ a : ℕ, a ≤ 128 → ((1#255 <<< a) <<< n)[j]'hj = false := fun a ha => by
        simp only [BitVec.getElem_shiftLeft]
        have h1' : ¬ j < n := by omega
        have h2' : ¬ j - n < a := by omega
        have hne : j - n - a ≠ 0 := by omega
        simp [h1', h2', hne]
      simp only [Standards.Rfc8452.irreducible, Standards.Rfc8452.x, BitVec.shiftLeft_xor_distrib,
        BitVec.getElem_xor, h1 128 (by decide), h1 127 (by decide), h1 126 (by decide),
        h1 121 (by decide), h1 0 (by decide)]
      rfl
    have hp1_hi : ∀ j (hj : j < 255), 128 + n ≤ j → p1[j]'hj = false := by
      intro j hj hge
      by_cases heq : j = 128 + n
      · subst heq
        simp only [p1]
        split_ifs with hbit
        · simp [BitVec.getElem_xor, hbit, hirr_top]
        · exact Bool.eq_false_iff.mpr hbit
      · have hgt : 128 + n < j := by omega
        have hpj : p[j]'hj = false := hp j hj (by omega)
        simp only [p1]
        split_ifs
        · simp [BitVec.getElem_xor, hpj, hirr_above j hj hgt]
        · exact hpj
    have hp1_eval : evalInv p1 = evalInv p := by
      simp only [p1]
      split_ifs
      · rw [evalInv_xor, evalInv_irreducible_shiftLeft ⟨n, by omega⟩, add_zero]
      · rfl
    have hih := ih (by omega) p1 hp1_hi
    exact ⟨hih.1.trans hp1_eval, hih.2⟩

private theorem toFG_rfc8452_mul (a b : Standards.Rfc8452.Element) :
    toFG (Standards.Rfc8452.mul a b) = toFG a * toFG b * (gf128Root⁻¹) ^ 127 := by
  set pMul : Standards.Rfc8452.Poly :=
    (List.finRange 128).foldl
      (fun (p : Standards.Rfc8452.Poly) (i : Fin 128) =>
        if b[i] then p ^^^ Standards.Rfc8452.poly a <<< i.val else p)
      0
  set pRed : Standards.Rfc8452.Poly :=
    (List.finRange 127).reverse.foldl
      (fun (p : Standards.Rfc8452.Poly) (i : Fin 127) =>
        if p[128 + i.val] then p ^^^ Standards.Rfc8452.irreducible <<< i.val else p)
      pMul
  have hmulEq : Standards.Rfc8452.mul a b = pRed.setWidth 128 := by
    simp only [Standards.Rfc8452.mul, Standards.ite_pure_yield,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, pRed, pMul]
  have hred := reduce_loop_spec 127 le_rfl pMul (fun j hj hge => by omega)
  have hpRed_poly : pRed = Standards.Rfc8452.poly (pRed.setWidth 128) := by
    ext j hj
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
      Standards.Rfc8452.poly, BitVec.getLsbD_append]
    by_cases h128 : j < 128
    · simp [h128]
    · simp only [h128, ↓reduceIte, BitVec.getLsbD_zero]
      rw [BitVec.getLsbD_eq_getElem hj]
      exact hred.2 j hj (by omega)
  have heval : evalInv (Standards.Rfc8452.poly (Standards.Rfc8452.mul a b)) =
      evalInv (Standards.Rfc8452.poly a) * evalInv (Standards.Rfc8452.poly b) := by
    rw [hmulEq, ← hpRed_poly, hred.1, evalInv_mul_loop]
  rw [evalInv_poly, evalInv_poly, evalInv_poly] at heval
  have hne : (gf128Root⁻¹) ^ 127 ≠ 0 := pow_ne_zero 127 (inv_ne_zero gf128Root_ne_zero)
  apply mul_left_cancel₀ hne
  calc (gf128Root⁻¹) ^ 127 * toFG (Standards.Rfc8452.mul a b)
      = (gf128Root⁻¹) ^ 127 * toFG a * ((gf128Root⁻¹) ^ 127 * toFG b) := heval
    _ = (gf128Root⁻¹) ^ 127 * (toFG a * toFG b * (gf128Root⁻¹) ^ 127) := by ring

private theorem bitrev128Nat_zero : bitrev128Nat 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · simp [testBit_bitrev128Nat _ hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

private theorem bitrev128Nat_x_128 :
    bitrev128Nat Standards.Rfc8452.x_128.toNat = 2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1 := by
  have hx : Standards.Rfc8452.x_128.toNat = 2 ^ 127 + 2 ^ 124 + 2 ^ 121 + 2 ^ 114 + 1 := by decide
  rw [hx]
  have hbits : ∀ k : Fin 128,
      (2 ^ 127 + 2 ^ 124 + 2 ^ 121 + 2 ^ 114 + 1 : ℕ).testBit (127 - k.val) =
        (2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1 : ℕ).testBit k.val := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [testBit_bitrev128Nat _ hi]
    exact hbits ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitrev128Nat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1 < 2 ^ 128)
        (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem toFG_x_128 : toFG Standards.Rfc8452.x_128 = gf128Root ^ 255 := by
  have hrev : bitrev128Nat Standards.Rfc8452.x_128.toNat =
      2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1 := bitrev128Nat_x_128
  have hpoly : polyOfCode (2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1) =
      Polynomial.X ^ 127 + Polynomial.X ^ 13 + Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 := by
    have h1 : 2 ^ 127 + 2 ^ 13 + 2 ^ 6 + 2 ^ 3 + 1 =
        2 ^ 127 + (2 ^ 13 + (2 ^ 6 + (2 ^ 3 + 1))) := by omega
    rw [h1,
      polyOfCode_two_pow_add (by decide : 2 ^ 13 + (2 ^ 6 + (2 ^ 3 + 1)) < 2 ^ 127),
      polyOfCode_two_pow_add (by decide : 2 ^ 6 + (2 ^ 3 + 1) < 2 ^ 13),
      polyOfCode_two_pow_add (by decide : 2 ^ 3 + 1 < 2 ^ 6),
      polyOfCode_two_pow_add (by decide : 1 < 2 ^ 3),
      polyOfCode_one]
    ring
  have hval : toFG Standards.Rfc8452.x_128 =
      gf128Root ^ 127 + gf128Root ^ 13 + gf128Root ^ 6 + gf128Root ^ 3 + 1 := by
    simp only [toFG, hrev, hpoly, map_add, map_pow, map_one, AdjoinRoot.mk_X]
  have hsq : ∀ u v : BinaryField 128, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    calc (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [gf128_char2_add_self, add_zero]
  have h256 : gf128Root ^ 256 = gf128Root ^ 14 + gf128Root ^ 4 + gf128Root ^ 2 + 1 := by
    calc gf128Root ^ 256 = (gf128Root ^ 128) ^ 2 := by ring
      _ = (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1) ^ 2 := by rw [gf128Root_pow_128]
      _ = (gf128Root ^ 7) ^ 2 + (gf128Root ^ 2) ^ 2 + gf128Root ^ 2 + 1 ^ 2 := by
            rw [hsq, hsq, hsq]
      _ = gf128Root ^ 14 + gf128Root ^ 4 + gf128Root ^ 2 + 1 := by ring
  have hmul : gf128Root * toFG Standards.Rfc8452.x_128 = gf128Root * gf128Root ^ 255 := by
    rw [hval, show gf128Root * gf128Root ^ 255 = gf128Root ^ 256 by ring, h256]
    calc gf128Root * (gf128Root ^ 127 + gf128Root ^ 13 + gf128Root ^ 6 + gf128Root ^ 3 + 1)
        = gf128Root ^ 128 + gf128Root ^ 14 + gf128Root ^ 7 + gf128Root ^ 4 + gf128Root := by ring
      _ = (gf128Root ^ 7 + gf128Root ^ 2 + gf128Root + 1) +
            gf128Root ^ 14 + gf128Root ^ 7 + gf128Root ^ 4 + gf128Root := by rw [gf128Root_pow_128]
      _ = (gf128Root ^ 7 + gf128Root ^ 7) + (gf128Root + gf128Root) +
            (gf128Root ^ 14 + gf128Root ^ 4 + gf128Root ^ 2 + 1) := by ring
      _ = gf128Root ^ 14 + gf128Root ^ 4 + gf128Root ^ 2 + 1 := by
            rw [gf128_char2_add_self, gf128_char2_add_self, zero_add, zero_add]
  exact mul_left_cancel₀ gf128Root_ne_zero hmul

private theorem toFG_rfc8452_dot (a b : Standards.Rfc8452.Element) :
    toFG (Standards.Rfc8452.dot a b) = toFG a * toFG b * gf128Root := by
  rw [Standards.Rfc8452.dot, toFG_rfc8452_mul, toFG_rfc8452_mul, toFG_x_128]
  have hpow : (gf128Root⁻¹) ^ 127 * gf128Root ^ 255 * (gf128Root⁻¹) ^ 127 = gf128Root := by
    have hsplit : gf128Root ^ 255 = gf128Root ^ 127 * gf128Root ^ 127 * gf128Root := by ring
    rw [hsplit]
    calc (gf128Root⁻¹) ^ 127 * (gf128Root ^ 127 * gf128Root ^ 127 * gf128Root) * (gf128Root⁻¹) ^ 127
        = ((gf128Root⁻¹ * gf128Root) ^ 127) * ((gf128Root * gf128Root⁻¹) ^ 127) * gf128Root := by
            rw [mul_pow, mul_pow]; ring
      _ = gf128Root := by
            rw [inv_mul_cancel₀ gf128Root_ne_zero, mul_inv_cancel₀ gf128Root_ne_zero,
              one_pow, one_mul, one_mul]
  calc toFG a * toFG b * (gf128Root⁻¹) ^ 127 * gf128Root ^ 255 * (gf128Root⁻¹) ^ 127
      = toFG a * toFG b * ((gf128Root⁻¹) ^ 127 * gf128Root ^ 255 * (gf128Root⁻¹) ^ 127) := by ring
    _ = toFG a * toFG b * gf128Root := by rw [hpow]

/-- **RFC 8452 §3 `POLYVAL` equivalence (unconditional)**: for every 16-byte hash key `H` and
every list of 16-byte blocks `blocks` (including `[]`), `Cslib`'s `polyval H blocks` equals
`Standards.Rfc8452.POLYVAL_strings` via `fixedBytesToStdVec`. -/
theorem polyval_eq_Rfc8452_POLYVAL_strings (H : FixedBytes 16) (blocks : List (FixedBytes 16)) :
    fixedBytesToStdVec (polyval H blocks) =
      Standards.Rfc8452.POLYVAL_strings (fixedBytesToStdVec H) (blocks.map fixedBytesToStdVec) := by
  have hpolyFold : ∀ (hEl : Standards.Rfc8452.Element) (xs : List Standards.Rfc8452.Element),
      Standards.Rfc8452.POLYVAL hEl xs =
        xs.foldl (fun S X_j => Standards.Rfc8452.dot (S ^^^ X_j) hEl) 0#128 := by
    intro hEl xs; simp [Standards.Rfc8452.POLYVAL]
  have hstep : ∀ (bs : List (FixedBytes 16)),
      bs.foldl
          (polyvalStep (GF2Pow128.reduceGf128Code (clmulFuel 2 (bitrev128Nat (fixedBytesToNatLE H)) 2)))
          0 =
        bitrev128Nat (Standards.Rfc8452.POLYVAL
          (Standards.Rfc8452.element (fixedBytesToStdVec H))
          ((bs.map fixedBytesToStdVec).map Standards.Rfc8452.element)).toNat := by
    intro bs
    rw [hpolyFold, List.map_map]
    induction bs using List.reverseRecOn with
    | nil =>
      simp [bitrev128Nat_zero]
    | append_singleton xs blk ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      set acc := (xs.map (Standards.Rfc8452.element ∘ fixedBytesToStdVec)).foldl
        (fun S X_j => Standards.Rfc8452.dot (S ^^^ X_j) (Standards.Rfc8452.element (fixedBytesToStdVec H)))
        0#128
      set hEl := Standards.Rfc8452.element (fixedBytesToStdVec H)
      set bEl := Standards.Rfc8452.element (fixedBytesToStdVec blk)
      have hhlt : GF2Pow128.reduceGf128Code (clmul (bitrev128Nat (fixedBytesToNatLE H)) 2) < 2 ^ 128 :=
        GF2Pow128.reduceGf128Code_lt _ (clmul_lt_two_pow_two_mul (bitrev128Nat_lt _) (by decide))
      rw [clmulFuel_eq_clmul 2 _ 2 (by decide), polyvalStep, clmulFuel_eq_clmul 128 _ _ hhlt]
      have hH_mul : (BinaryField.equivFin (w := 128) (by decide) (toFG hEl * gf128Root)).val =
          GF2Pow128.reduceGf128Code (clmul (bitrev128Nat (fixedBytesToNatLE H)) 2) := by
        rw [GF2Pow128.val_equivFin_mul_128, val_equivFin_toFG,
          BinaryField.val_equivFin_root (by decide), toNat_rfc8452_element]
      have hacc_b : (BinaryField.equivFin (w := 128) (by decide) (toFG (acc ^^^ bEl))).val =
          bitrev128Nat acc.toNat ^^^ bitrev128Nat (fixedBytesToNatLE blk) := by
        rw [val_equivFin_toFG, BitVec.toNat_xor, bitrev128Nat_xor, toNat_rfc8452_element]
      rw [← hH_mul, ← hacc_b, ← GF2Pow128.val_equivFin_mul_128,
        ← mul_assoc, ← toFG_rfc8452_dot (acc ^^^ bEl) hEl, val_equivFin_toFG]
      rfl
  rw [Standards.Rfc8452.POLYVAL_strings, rfc8452_string_eq]
  simp only [polyval]
  rw [hstep blocks, bitrev128Nat_bitrev128Nat (Standards.Rfc8452.POLYVAL ..).isLt]

private theorem padBytes16ToBlocks_eq_padded_blocks (data : List Cslib.Crypto.Byte) :
    (padBytes16ToBlocks data).map fixedBytesToStdVec =
      (List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd data)).length / 16)).map
        (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd data))) := by
  have hpadLen : (Standards.Rfc8452.padded (cslibBytesToStd data)).length =
      ((data.length + 15) / 16) * 16 := by
    simp [Standards.Rfc8452.padded, Standards.mod]
    omega
  have hdiv : (Standards.Rfc8452.padded (cslibBytesToStd data)).length / 16 =
      (data.length + 15) / 16 := by
    rw [hpadLen, Nat.mul_div_cancel _ (by decide)]
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange,
    length_padBytes16ToBlocks, hdiv]) fun i hi _ => ?_
  have hi' : i < (data.length + 15) / 16 := by
    simp only [List.length_map, length_padBytes16ToBlocks] at hi
    exact hi
  simp only [List.getElem_map, List.getElem_finRange]
  ext j hj : 1
  simp only [padBytes16ToBlocks, List.getElem_ofFn, getElem_fixedBytesToStdVec,
    Standards.block, Standards.first, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_take, List.getElem_drop, Fin.val_cast]
  simp only [Standards.Rfc8452.padded]
  rw [List.getElem_append]
  have hidx : i * 16 + j = 16 * i + j := by ring
  rw [hidx]
  by_cases hlt : 16 * i + j < data.length
  · simp [hlt]
  · rw [List.getD_eq_default data 0 (by omega)]
    simp [hlt]

private theorem gcmSivLengthBlock_eq_Rfc8452_lengthBlock (aadLen ptLen : ℕ)
    (ha : aadLen * 8 < 2 ^ 64) (hp : ptLen * 8 < 2 ^ 64) :
    fixedBytesToStdVec (gcmSivLengthBlock aadLen ptLen) =
      Standards.Rfc8452.lengthBlock aadLen ptLen ⟨ha, hp⟩ := by
  have hle8 : ∀ (x : ℕ) (hx : x < 2 ^ 64) (j : ℕ) (hj : j < 8),
      cslibByteToStd (natToFixedBytesLE 8 x ⟨j, hj⟩) =
        (Standards.bytesLE (n := 8) (BitVec.ofNatLT x hx))[j]'hj := by
    intro x hx j hj
    have h := congrArg (·[j]'hj) (fixedBytesToStdVec_natToFixedBytesLE 8 x)
    have hbv : BitVec.ofNat (8 * 8) x = BitVec.ofNatLT x hx :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT]; exact Nat.mod_eq_of_lt hx)
    simpa [hbv] using h
  ext i hi : 1
  simp only [getElem_fixedBytesToStdVec, gcmSivLengthBlock, Standards.Rfc8452.lengthBlock]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceDIte]
    rw [Vector.getElem_append_left h8]
    exact hle8 (aadLen * 8) ha i h8
  · simp only [h8, ↓reduceDIte]
    rw [Vector.getElem_append_right (by omega : i < 8 + 8) (by omega)]
    exact hle8 (ptLen * 8) hp (i - 8) (by omega)

/-- **RFC 8452 §4 `POLYVAL` framing equivalence**: for any `aad, pt : List Byte` with bit lengths
below `2^64` (equivalently byte lengths `< 2^61`), `polyval H (gcmSivHashBlocks aad pt)` equals
`Standards.Rfc8452.POLYVAL_bytes` applied to `Standards.Rfc8452.series`. -/
theorem polyval_gcmSivHashBlocks_eq_Rfc8452_POLYVAL_bytes (H : FixedBytes 16)
    (aad pt : List Cslib.Crypto.Byte)
    (ha : aad.length < 2 ^ 61) (hp : pt.length < 2 ^ 61) :
    fixedBytesToStdVec (polyval H (gcmSivHashBlocks aad pt)) =
      Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec H)
        (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt) (by simp; omega))
        (Standards.Rfc8452.dvd_length_series ..) := by
  rw [polyval_eq_Rfc8452_POLYVAL_strings, Standards.Rfc8452.POLYVAL_bytes]
  congr 1
  have haLen : (Standards.Rfc8452.padded (cslibBytesToStd aad)).length =
      ((aad.length + 15) / 16) * 16 := by
    simp [Standards.Rfc8452.padded, Standards.mod]; omega
  have hpLen : (Standards.Rfc8452.padded (cslibBytesToStd pt)).length =
      ((pt.length + 15) / 16) * 16 := by
    simp [Standards.Rfc8452.padded, Standards.mod]; omega
  have hsLen : (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt)
      (by simp; omega)).length =
      ((aad.length + 15) / 16 + (pt.length + 15) / 16 + 1) * 16 := by
    simp only [Standards.Rfc8452.series, List.length_append, haLen, hpLen, Vector.length_toList]
    omega
  have hdiv : (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt)
      (by simp; omega)).length / 16 =
      (aad.length + 15) / 16 + (pt.length + 15) / 16 + 1 := by
    rw [hsLen, Nat.mul_div_cancel _ (by decide)]
  refine List.ext_getElem (by simp only [gcmSivHashBlocks, List.length_map, List.length_append,
    length_padBytes16ToBlocks, List.length_singleton, List.length_finRange, hdiv]) fun i hi _ => ?_
  have hi' : i < (aad.length + 15) / 16 + (pt.length + 15) / 16 + 1 := by
    simp only [gcmSivHashBlocks, List.length_map, List.length_append,
      length_padBytes16ToBlocks, List.length_singleton] at hi
    exact hi
  simp only [gcmSivHashBlocks, List.map_append, List.map_singleton,
    padBytes16ToBlocks_eq_padded_blocks, gcmSivLengthBlock_eq_Rfc8452_lengthBlock
      aad.length pt.length (by omega) (by omega),
    List.getElem_map, List.getElem_finRange]
  rw [List.getElem_append]
  by_cases h1 : i < (aad.length + 15) / 16 + (pt.length + 15) / 16
  · have h1' : i < ((List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd aad)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd aad))) ++
        (List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd pt)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd pt)))).length := by
      simp [haLen, hpLen]; omega
    simp only [h1', ↓reduceDIte]
    rw [List.getElem_append]
    by_cases hA : i < (aad.length + 15) / 16
    · have hA' : i < ((List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd aad)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd aad)))).length := by
        simp [haLen]; exact hA
      simp only [hA', ↓reduceDIte]
      ext j hj : 1
      simp only [List.getElem_map, List.getElem_finRange, Standards.block, Standards.first,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_take, List.getElem_drop,
        Fin.val_cast]
      simp only [Standards.Rfc8452.series]
      rw [List.getElem_append_left (by simp only [List.length_append, haLen, hpLen]; omega),
        List.getElem_append_left (by rw [haLen]; omega)]
    · have hA' : ¬ i < ((List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd aad)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd aad)))).length := by
        simp [haLen]; omega
      simp only [hA', ↓reduceDIte]
      ext j hj : 1
      simp only [List.getElem_map, List.getElem_finRange, Standards.block, Standards.first,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_take, List.getElem_drop,
        List.length_map, List.length_finRange, Fin.val_cast,
        haLen, Nat.mul_div_cancel _ (by decide : 0 < 16)]
      simp only [Standards.Rfc8452.series]
      rw [List.getElem_append_left (by simp only [List.length_append, haLen, hpLen]; omega),
        List.getElem_append_right (by rw [haLen]; omega)]
      congr 1
      omega
  · have h1' : ¬ i < ((List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd aad)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd aad))) ++
        (List.finRange ((Standards.Rfc8452.padded (cslibBytesToStd pt)).length / 16)).map
          (Standards.block 16 (Standards.Rfc8452.padded (cslibBytesToStd pt)))).length := by
      simp [haLen, hpLen]; omega
    simp only [h1', ↓reduceDIte]
    have hiEq : i = (aad.length + 15) / 16 + (pt.length + 15) / 16 := by omega
    ext j hj : 1
    simp only [List.getElem_singleton, Standards.block, Standards.first, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_take, List.getElem_drop, Fin.val_cast, hiEq]
    simp only [Standards.Rfc8452.series]
    rw [List.getElem_append_right (by simp only [List.length_append, haLen, hpLen]; omega)]
    simp only [List.length_append, haLen, hpLen, Vector.getElem_toList, length_cslibBytesToStd]
    congr 1
    omega

/-! ## 5. RFC 8452 Key Derivation, Tag, CTR Mode, Seal, and Open Equivalence -/

/-- Parameterization hypothesis asserting that a 128-bit block cipher `E` agrees with
`Standards.Fips197.AES_128`. -/
def MatchesAes128 (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16) : Prop :=
  ∀ k b, fixedBytesToStdVec (E k b) =
    Standards.Fips197.AES_128 (fixedBytesToStdVec b) (fixedBytesToStdVec k)

/-- Parameterization hypothesis asserting that a 256-bit block cipher `E` agrees with
`Standards.Fips197.AES_256`. -/
def MatchesAes256 (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16) : Prop :=
  ∀ k b, fixedBytesToStdVec (E k b) =
    Standards.Fips197.AES_256 (fixedBytesToStdVec b) (fixedBytesToStdVec k)

private theorem rfc8452_AES_16 (k b : Vector Standards.Byte 16) :
    Standards.Rfc8452.AES (n := 16) k b = Standards.Fips197.AES_128 b k := by
  simp only [Standards.Rfc8452.AES, ↓reduceDIte, Vector.cast_rfl]

private theorem rfc8452_AES_32 (k : Vector Standards.Byte 32) (b : Vector Standards.Byte 16) :
    Standards.Rfc8452.AES (n := 32) k b = Standards.Fips197.AES_256 b k := by
  simp only [Standards.Rfc8452.AES, show (32 : ℕ) ≠ 16 by decide, ↓reduceDIte, Vector.cast_rfl]

private theorem fixedBytesToStdVec_gcmSivDeriveBlock (nonce : FixedBytes 12) (counter : Fin 6) :
    fixedBytesToStdVec (gcmSivDeriveBlock nonce counter) =
      Standards.bytesLE (n := 4)
          (BitVec.ofNatLT counter.val (lt_trans counter.isLt (by decide : 6 < 2 ^ 32))) ++
        fixedBytesToStdVec nonce := by
  have hlt : counter.val < 2 ^ 32 := lt_trans counter.isLt (by decide : 6 < 2 ^ 32)
  have hle := fixedBytesToStdVec_natToFixedBytesLE 4 counter.val
  have hbv : BitVec.ofNat (8 * 4) counter.val = BitVec.ofNatLT counter.val hlt :=
    BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT]
      exact Nat.mod_eq_of_lt hlt)
  rw [hbv] at hle
  ext i hi : 1
  simp only [getElem_fixedBytesToStdVec]
  unfold gcmSivDeriveBlock
  by_cases h4 : i < 4
  · rw [Vector.getElem_append_left h4]
    have hcast : (⟨i, hi⟩ : Fin 16) = Fin.castAdd 12 ⟨i, h4⟩ := rfl
    rw [hcast, Fin.append_left]
    simpa [getElem_fixedBytesToStdVec] using congrArg (·[i]'h4) hle
  · rw [Vector.getElem_append_right hi (by omega)]
    have hnat : (⟨i, hi⟩ : Fin 16) = Fin.natAdd (m := 12) 4 ⟨i - 4, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hnat, Fin.append_right, getElem_fixedBytesToStdVec]

private theorem fixedBytesToStdVec_gcmSivHalfBlock (blk : FixedBytes 16) :
    fixedBytesToStdVec (gcmSivHalfBlock blk) =
      Standards.first 8 (fixedBytesToStdVec blk).toList (by rw [Vector.length_toList]; decide) := by
  ext i hi : 1
  simp only [getElem_fixedBytesToStdVec, gcmSivHalfBlock, Standards.getElem_first,
    Vector.getElem_toList]

private theorem fixedBytesToStdVec_joinBytes8 (lo hi : FixedBytes 8) :
    fixedBytesToStdVec (joinBytes8 lo hi) = fixedBytesToStdVec lo ++ fixedBytesToStdVec hi := by
  ext i h : 1
  simp only [getElem_fixedBytesToStdVec]
  unfold joinBytes8
  by_cases h8 : i < 8
  · rw [Vector.getElem_append_left h8]
    have hc : (⟨i, h⟩ : Fin 16) = Fin.castAdd 8 ⟨i, h8⟩ := rfl
    rw [hc, Fin.append_left, getElem_fixedBytesToStdVec]
  · rw [Vector.getElem_append_right h (by omega)]
    have hn : (⟨i, h⟩ : Fin 16) = Fin.natAdd (m := 8) 8 ⟨i - 8, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hn, Fin.append_right, getElem_fixedBytesToStdVec]

private theorem fixedBytesToStdVec_joinBytes8Four (b0 b1 b2 b3 : FixedBytes 8) :
    fixedBytesToStdVec (joinBytes8Four b0 b1 b2 b3) =
      (fixedBytesToStdVec b0 ++ fixedBytesToStdVec b1) ++
        (fixedBytesToStdVec b2 ++ fixedBytesToStdVec b3) := by
  ext i h : 1
  simp only [getElem_fixedBytesToStdVec]
  unfold joinBytes8Four
  by_cases h16 : i < 16
  · rw [Vector.getElem_append_left h16]
    have hc : (⟨i, h⟩ : Fin 32) = Fin.castAdd 16 ⟨i, h16⟩ := rfl
    rw [hc, Fin.append_left]
    by_cases h8 : i < 8
    · rw [Vector.getElem_append_left h8]
      have hc' : (⟨i, h16⟩ : Fin 16) = Fin.castAdd 8 ⟨i, h8⟩ := rfl
      rw [hc', Fin.append_left, getElem_fixedBytesToStdVec]
    · rw [Vector.getElem_append_right h16 (by omega)]
      have hn' : (⟨i, h16⟩ : Fin 16) = Fin.natAdd (m := 8) 8 ⟨i - 8, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hn', Fin.append_right, getElem_fixedBytesToStdVec]
  · rw [Vector.getElem_append_right h (by omega)]
    have hn : (⟨i, h⟩ : Fin 32) = Fin.natAdd (m := 16) 16 ⟨i - 16, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hn, Fin.append_right]
    by_cases h24 : i - 16 < 8
    · rw [Vector.getElem_append_left h24]
      have hc' : (⟨i - 16, by omega⟩ : Fin 16) = Fin.castAdd 8 ⟨i - 16, h24⟩ := rfl
      rw [hc', Fin.append_left, getElem_fixedBytesToStdVec]
    · rw [Vector.getElem_append_right (by omega : i - 16 < 8 + 8) (by omega)]
      have hn' : (⟨i - 16, by omega⟩ : Fin 16) = Fin.natAdd (m := 8) 8 ⟨i - 16 - 8, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hn', Fin.append_right, getElem_fixedBytesToStdVec]

private theorem derive_keys_aux_16 (f : Standards.Fips197.Block → Standards.Fips197.Block)
    (nonce : Vector Standards.Byte 12) :
    let half (i : Fin (2 ^ 32)) : Vector Standards.Byte 8 :=
      Standards.first 8 (f (Standards.bytesLE (n := 4) (BitVec.ofFin i) ++ nonce)).toList
        (by rw [Vector.length_toList]; decide)
    let V : Vector (Vector Standards.Byte 8) 4 := Vector.ofFn fun c : Fin 4 =>
      Standards.first 8 (f (Standards.bytesLE (n := 4) (BitVec.ofNatLT c.val (by omega)) ++ nonce)).toList
        (by rw [Vector.length_toList]; decide)
    (half 0 ++ half 1, half 2 ++ half 3) =
      (Standards.slice V.flatten 0 16 (s := 16), Standards.slice V.flatten 16 32 (s := 16)) := by
  intro half V
  have hpart : ∀ (i : ℕ) (h : 8 * i + 16 = 8 * i + 16 ∧ 8 * i + 16 ≤ 4 * 8) (hi : i + 1 < 4),
      V[i] ++ V[i + 1] = Standards.slice V.flatten (8 * i) (8 * i + 16) h := by
    intro i h hi
    ext j hj : 1
    rw [Standards.getElem_slice, Vector.getElem_flatten, Vector.getElem_append]
    split
    · congr 1
      · congr 1; omega
      · omega
    · congr 1
      · congr 1; omega
      · omega
  have hV : ∀ (c : Fin 4) (c' : Fin (2 ^ 32)), c.val = c'.val → half c' = V[c.val] := fun c c' hc => by
    have hbv : BitVec.ofFin c' = BitVec.ofNatLT c.val (by omega) :=
      BitVec.eq_of_toNat_eq (by simp [hc])
    simp only [half, V, Vector.getElem_ofFn, hbv]
  exact Prod.ext
    ((congrArg₂ (· ++ ·) (hV 0 0 rfl) (hV 1 1 rfl)).trans (hpart 0 (by omega) (by omega)))
    ((congrArg₂ (· ++ ·) (hV 2 2 rfl) (hV 3 3 rfl)).trans (hpart 2 (by omega) (by omega)))

private theorem derive_keys_aux_32 (f : Standards.Fips197.Block → Standards.Fips197.Block)
    (nonce : Vector Standards.Byte 12) :
    let half (i : Fin (2 ^ 32)) : Vector Standards.Byte 8 :=
      Standards.first 8 (f (Standards.bytesLE (n := 4) (BitVec.ofFin i) ++ nonce)).toList
        (by rw [Vector.length_toList]; decide)
    let V : Vector (Vector Standards.Byte 8) 6 := Vector.ofFn fun c : Fin 6 =>
      Standards.first 8 (f (Standards.bytesLE (n := 4) (BitVec.ofNatLT c.val (by omega)) ++ nonce)).toList
        (by rw [Vector.length_toList]; decide)
    (half 0 ++ half 1, (half 2 ++ half 3) ++ (half 4 ++ half 5)) =
      (Standards.slice V.flatten 0 16 (s := 16), Standards.slice V.flatten 16 48 (s := 32)) := by
  intro half V
  have hpart : ∀ (i : ℕ) (h : 8 * i + 16 = 8 * i + 16 ∧ 8 * i + 16 ≤ 6 * 8) (hi : i + 1 < 6),
      V[i] ++ V[i + 1] = Standards.slice V.flatten (8 * i) (8 * i + 16) h := by
    intro i h hi
    ext j hj : 1
    rw [Standards.getElem_slice, Vector.getElem_flatten, Vector.getElem_append]
    split
    · congr 1
      · congr 1; omega
      · omega
    · congr 1
      · congr 1; omega
      · omega
  have hwhole : ∀ (W : Vector Standards.Byte 48),
      Standards.slice W 16 32 (s := 16) ++ Standards.slice W 32 48 (s := 16) =
        Standards.slice W 16 48 (s := 32) := by
    intro W
    ext j hj : 1
    rw [Vector.getElem_append]
    split <;> simp only [Standards.getElem_slice]
    congr 1; omega
  have hV : ∀ (c : Fin 6) (c' : Fin (2 ^ 32)), c.val = c'.val → half c' = V[c.val] := fun c c' hc => by
    have hbv : BitVec.ofFin c' = BitVec.ofNatLT c.val (by omega) :=
      BitVec.eq_of_toNat_eq (by simp [hc])
    simp only [half, V, Vector.getElem_ofFn, hbv]
  exact Prod.ext
    ((congrArg₂ (· ++ ·) (hV 0 0 rfl) (hV 1 1 rfl)).trans (hpart 0 (by omega) (by omega)))
    ((congrArg₂ (· ++ ·)
        ((congrArg₂ (· ++ ·) (hV 2 2 rfl) (hV 3 3 rfl)).trans (hpart 2 (by omega) (by omega)))
        ((congrArg₂ (· ++ ·) (hV 4 4 rfl) (hV 5 5 rfl)).trans (hpart 4 (by omega) (by omega)))).trans
      (hwhole V.flatten))

private theorem derive_keys_eq_messageKeys {n : ℕ} [Standards.Rfc8452.KeyLength n]
    (K : Vector Standards.Byte n) (nonce : Vector Standards.Byte 12) :
    Standards.Rfc8452.Pseudocode.derive_keys K nonce = Standards.Rfc8452.messageKeys K nonce := by
  rcases Standards.Rfc8452.KeyLength.mem (n := n) with rfl | rfl
  · simp only [Standards.Rfc8452.Pseudocode.derive_keys, Standards.Rfc8452.messageKeys,
      show (16 : ℕ) ≠ 32 by decide, ↓reduceDIte, Vector.cast_rfl,
      Standards.Rfc8452.Pseudocode.little_endian_uint32]
    exact derive_keys_aux_16 (Standards.Rfc8452.AES (n := 16) K) nonce
  · simp only [Standards.Rfc8452.Pseudocode.derive_keys, Standards.Rfc8452.messageKeys,
      ↓reduceDIte, Vector.cast_rfl,
      Standards.Rfc8452.Pseudocode.little_endian_uint32]
    exact derive_keys_aux_32 (Standards.Rfc8452.AES (n := 32) K) nonce

/-- **RFC 8452 §4 key derivation equivalence (128-bit)**: under `MatchesAes128 E`,
`gcmSivDeriveKeys128 E` equals `Standards.Rfc8452.messageKeys` (and `Pseudocode.derive_keys`). -/
theorem gcmSivDeriveKeys128_eq_Rfc8452_messageKeys
    {E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes128 E)
    (k : FixedBytes 16) (nonce : FixedBytes 12) :
    let (ak, ek) := gcmSivDeriveKeys128 E k nonce
    (fixedBytesToStdVec ak, fixedBytesToStdVec ek) =
      Standards.Rfc8452.messageKeys (n := 16) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce) := by
  rw [← derive_keys_eq_messageKeys]
  have hhalf : ∀ (c : Fin 6) (c' : Fin (2 ^ 32)), c.val = c'.val →
      fixedBytesToStdVec (gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce c))) =
        Standards.first 8 (Standards.Rfc8452.AES (n := 16) (fixedBytesToStdVec k)
          (Standards.Rfc8452.Pseudocode.little_endian_uint32 c' ++
            fixedBytesToStdVec nonce)).toList (by rw [Vector.length_toList]; decide) := fun c c' hc => by
    have hle : Standards.bytesLE (n := 4)
        (BitVec.ofNatLT c.val (lt_trans c.isLt (by decide : 6 < 2 ^ 32))) =
        Standards.Rfc8452.Pseudocode.little_endian_uint32 c' := by
      rw [Standards.Rfc8452.Pseudocode.little_endian_uint32]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simp [hc])
    rw [fixedBytesToStdVec_gcmSivHalfBlock, hE, fixedBytesToStdVec_gcmSivDeriveBlock,
      rfc8452_AES_16, hle]
  simp only [gcmSivDeriveKeys128, Standards.Rfc8452.Pseudocode.derive_keys,
    show (16 : ℕ) ≠ 32 by decide, ↓reduceDIte, Vector.cast_rfl,
    fixedBytesToStdVec_joinBytes8]
  exact Prod.ext
    (congrArg₂ (· ++ ·) (hhalf 0 0 rfl) (hhalf 1 1 rfl))
    (congrArg₂ (· ++ ·) (hhalf 2 2 rfl) (hhalf 3 3 rfl))

/-- **RFC 8452 §4 key derivation equivalence (256-bit)**: under `MatchesAes256 E`,
`gcmSivDeriveKeys256 E` equals `Standards.Rfc8452.messageKeys` (and `Pseudocode.derive_keys`). -/
theorem gcmSivDeriveKeys256_eq_Rfc8452_messageKeys
    {E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes256 E)
    (k : FixedBytes 32) (nonce : FixedBytes 12) :
    let (ak, ek) := gcmSivDeriveKeys256 E k nonce
    (fixedBytesToStdVec ak, fixedBytesToStdVec ek) =
      Standards.Rfc8452.messageKeys (n := 32) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce) := by
  rw [← derive_keys_eq_messageKeys]
  have hhalf : ∀ (c : Fin 6) (c' : Fin (2 ^ 32)), c.val = c'.val →
      fixedBytesToStdVec (gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce c))) =
        Standards.first 8 (Standards.Rfc8452.AES (n := 32) (fixedBytesToStdVec k)
          (Standards.Rfc8452.Pseudocode.little_endian_uint32 c' ++
            fixedBytesToStdVec nonce)).toList (by rw [Vector.length_toList]; decide) := fun c c' hc => by
    have hle : Standards.bytesLE (n := 4)
        (BitVec.ofNatLT c.val (lt_trans c.isLt (by decide : 6 < 2 ^ 32))) =
        Standards.Rfc8452.Pseudocode.little_endian_uint32 c' := by
      rw [Standards.Rfc8452.Pseudocode.little_endian_uint32]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simp [hc])
    rw [fixedBytesToStdVec_gcmSivHalfBlock, hE, fixedBytesToStdVec_gcmSivDeriveBlock,
      rfc8452_AES_32, hle]
  simp only [gcmSivDeriveKeys256, Standards.Rfc8452.Pseudocode.derive_keys,
    ↓reduceDIte, Vector.cast_rfl, fixedBytesToStdVec_joinBytes8, fixedBytesToStdVec_joinBytes8Four]
  exact Prod.ext
    (congrArg₂ (· ++ ·) (hhalf 0 0 rfl) (hhalf 1 1 rfl))
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (hhalf 2 2 rfl) (hhalf 3 3 rfl))
      (congrArg₂ (· ++ ·) (hhalf 4 4 rfl) (hhalf 5 5 rfl)))

private theorem fixedBytesToStdVec_gcmSivTagInput (authKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Cslib.Crypto.Byte) (ha : aad.length < 2 ^ 61) (hp : pt.length < 2 ^ 61) :
    let S_s := Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec authKey)
      (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt) (by simp; omega))
      (Standards.Rfc8452.dvd_length_series ..)
    let S : Standards.Fips197.Block :=
      Vector.zipWith (· ^^^ ·) (Standards.slice S_s 0 12 (s := 12)) (fixedBytesToStdVec nonce) ++
        (Standards.slice S_s 12 16 (s := 4))
    fixedBytesToStdVec (gcmSivTagInput authKey nonce aad pt) = S.set 15 (S[15] &&& 0x7f#8) := by
  intro S_s S
  have hpoly : fixedBytesToStdVec (polyval authKey (gcmSivHashBlocks aad pt)) = S_s :=
    polyval_gcmSivHashBlocks_eq_Rfc8452_POLYVAL_bytes authKey aad pt ha hp
  ext i hi : 1
  simp only [getElem_fixedBytesToStdVec, gcmSivTagInput, Vector.getElem_set]
  by_cases h12 : i < 12
  · simp only [h12, ↓reduceDIte, show (15 : ℕ) ≠ i by omega, ↓reduceIte, cslibByteToStd_xorByte]
    simp only [S, Vector.getElem_append_left h12, Vector.getElem_zipWith,
      Standards.getElem_slice, Nat.zero_add, getElem_fixedBytesToStdVec]
    have hsi := congrArg (·[i]'hi) hpoly
    simpa [getElem_fixedBytesToStdVec] using congrArg (· ^^^ cslibByteToStd (nonce ⟨i, h12⟩)) hsi
  · simp only [h12, ↓reduceDIte]
    by_cases h15 : i = 15
    · subst h15
      simp only [↓reduceIte, cslibByteToStd_and_7f]
      simp only [S, Vector.getElem_append_right (by decide : 15 < 12 + 4) (by decide : 12 ≤ 15),
        Standards.getElem_slice, show 12 + (15 - 12) = 15 by decide]
      have hsi := congrArg (·[15]'(by decide)) hpoly
      simpa [getElem_fixedBytesToStdVec] using congrArg (· &&& 0x7f#8) hsi
    · simp only [h15, Ne.symm h15, ↓reduceIte]
      simp only [S, Vector.getElem_append_right (by omega : i < 12 + 4) (by omega : 12 ≤ i),
        Standards.getElem_slice, show 12 + (i - 12) = i by omega]
      have hsi := congrArg (·[i]'hi) hpoly
      simpa [getElem_fixedBytesToStdVec] using hsi

/-- **RFC 8452 §4 SIV tag equivalence (128-bit)**: under `MatchesAes128 E` and bit-length bounds
`< 2^64`, `gcmSivTag E` equals `Standards.Rfc8452.tag` (n = 16). -/
theorem gcmSivTag_128_eq_Rfc8452_tag
    {E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes128 E)
    (authKey encKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Cslib.Crypto.Byte) (ha : aad.length < 2 ^ 61) (hp : pt.length < 2 ^ 61) :
    fixedBytesToStdVec (gcmSivTag E authKey encKey nonce aad pt) =
      Standards.Rfc8452.tag (n := 16) (fixedBytesToStdVec encKey) (fixedBytesToStdVec nonce)
        (Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec authKey)
          (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt) (by simp; omega))
          (Standards.Rfc8452.dvd_length_series ..)) := by
  rw [gcmSivTag, hE, fixedBytesToStdVec_gcmSivTagInput authKey nonce aad pt ha hp,
    Standards.Rfc8452.tag, rfc8452_AES_16]
  apply congrArg (fun blk => Standards.Fips197.AES_128 blk (fixedBytesToStdVec encKey))
  rfl

/-- **RFC 8452 §4 SIV tag equivalence (256-bit)**: under `MatchesAes256 E` and bit-length bounds
`< 2^64`, `gcmSivTag E` equals `Standards.Rfc8452.tag` (n = 32). -/
theorem gcmSivTag_256_eq_Rfc8452_tag
    {E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes256 E)
    (authKey : FixedBytes 16) (encKey : FixedBytes 32) (nonce : FixedBytes 12)
    (aad pt : List Cslib.Crypto.Byte) (ha : aad.length < 2 ^ 61) (hp : pt.length < 2 ^ 61) :
    fixedBytesToStdVec (gcmSivTag E authKey encKey nonce aad pt) =
      Standards.Rfc8452.tag (n := 32) (fixedBytesToStdVec encKey) (fixedBytesToStdVec nonce)
        (Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec authKey)
          (Standards.Rfc8452.series (cslibBytesToStd aad) (cslibBytesToStd pt) (by simp; omega))
          (Standards.Rfc8452.dvd_length_series ..)) := by
  rw [gcmSivTag, hE, fixedBytesToStdVec_gcmSivTagInput authKey nonce aad pt ha hp,
    Standards.Rfc8452.tag, rfc8452_AES_32]
  apply congrArg (fun blk => Standards.Fips197.AES_256 blk (fixedBytesToStdVec encKey))
  rfl

private theorem natOfBytesLE_bytesLE_4 (x : BitVec 32) :
    Standards.natOfBytesLE (Standards.bytesLE (n := 4) x).toList = x.toNat := by
  have h1 : Standards.bytesLE (n := 4) x = fixedBytesToStdVec (natToFixedBytesLE 4 x.toNat) := by
    rw [fixedBytesToStdVec_natToFixedBytesLE]
    congr 1
    exact BitVec.eq_of_toNat_eq (by simp)
  rw [h1, toList_fixedBytesToStdVec, ← bytesToNatLE_eq_natOfBytesLE, bytesToNatLE_toList,
    fixedBytesToNatLE_natToFixedBytesLE x.isLt]

private theorem advance_fixedBytesToStdVec_gcmSivCtrBlock (tag : FixedBytes 16) (k : ℕ) :
    Standards.Rfc8452.advance (fixedBytesToStdVec (gcmSivCtrBlock tag k)) =
      fixedBytesToStdVec (gcmSivCtrBlock tag (k + 1)) := by
  set c0 := fixedBytesToNatLE (fun i : Fin 4 => tag ⟨i.val, by omega⟩)
  have hslice4 : Standards.slice (fixedBytesToStdVec (gcmSivCtrBlock tag k)) 0 4 (s := 4) =
      Standards.bytesLE (n := 4) (BitVec.ofNat 32 (c0 + k)) := by
    have hmod := fixedBytesToStdVec_natToFixedBytesLE 4 (c0 + k)
    ext i hi : 1
    simp only [Standards.getElem_slice, Nat.zero_add, getElem_fixedBytesToStdVec, gcmSivCtrBlock,
      hi, ↓reduceDIte]
    simpa [getElem_fixedBytesToStdVec] using congrArg (·[i]'hi) hmod
  have hbv : BitVec.ofFin (Standards.mod (↑(Standards.natOfBytesLE
      (Standards.slice (fixedBytesToStdVec (gcmSivCtrBlock tag k)) 0 4 (s := 4)).toList) + 1)
      (2 ^ 32)) = BitVec.ofNat (8 * 4) (c0 + (k + 1)) := by
    rw [hslice4, natOfBytesLE_bytesLE_4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofFin, Standards.val_mod, BitVec.toNat_ofNat]
    have h1 : ((c0 + k) % 2 ^ 32 + 1) % 2 ^ 32 = (c0 + (k + 1)) % 2 ^ 32 := by omega
    omega
  ext i hi : 1
  simp only [Standards.Rfc8452.advance]
  by_cases h4 : i < 4
  · rw [Vector.getElem_append_left h4, hbv]
    have hmod := congrArg (·[i]'h4) (fixedBytesToStdVec_natToFixedBytesLE 4 (c0 + (k + 1)))
    simpa [getElem_fixedBytesToStdVec, gcmSivCtrBlock, h4] using hmod.symm
  · rw [Vector.getElem_append_right hi (by omega)]
    simp only [Standards.getElem_slice, show 4 + (i - 4) = i by omega,
      getElem_fixedBytesToStdVec, gcmSivCtrBlock, h4, ↓reduceDIte]

/-- **RFC 8452 §4 counter-block equivalence (unconditional)**: for every 16-byte `tag` and every
block index `blockIdx`, `gcmSivCtrBlock tag blockIdx` equals `blockIdx` applications of
`Standards.Rfc8452.advance` to `Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag)`. -/
theorem gcmSivCtrBlock_eq_Rfc8452_iterate_advance (tag : FixedBytes 16) (blockIdx : ℕ) :
    fixedBytesToStdVec (gcmSivCtrBlock tag blockIdx) =
      Nat.iterate Standards.Rfc8452.advance blockIdx
        (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag)) := by
  induction blockIdx with
  | zero =>
    ext i hi : 1
    simp only [Nat.iterate, Standards.Rfc8452.initialCounter, Vector.getElem_set,
      getElem_fixedBytesToStdVec]
    by_cases h4 : i < 4
    · have hdef : gcmSivCtrBlock tag 0 ⟨i, hi⟩ =
          natToFixedBytesLE 4
            (fixedBytesToNatLE (fun j : Fin 4 => tag ⟨j.val, by omega⟩) + 0) ⟨i, h4⟩ := by
        simp only [gcmSivCtrBlock, h4, ↓reduceDIte]
      rw [hdef, Nat.add_zero, natToFixedBytesLE_fixedBytesToNatLE]
      simp only [show (15 : ℕ) ≠ i by omega, ↓reduceIte]
    · by_cases h15 : i = 15
      · subst h15
        have hdef : gcmSivCtrBlock tag 0 ⟨15, hi⟩ =
            ⟨(tag ⟨15, hi⟩).val ||| 0x80, Nat.or_lt_two_pow (tag ⟨15, hi⟩).isLt (by decide)⟩ := by
          simp only [gcmSivCtrBlock, show ¬ (15 : ℕ) < 4 by decide, ↓reduceDIte, ↓reduceIte]
        rw [hdef, cslibByteToStd_or_80]
        simp only [↓reduceIte]
        congr 1
      · have hdef : gcmSivCtrBlock tag 0 ⟨i, hi⟩ = tag ⟨i, hi⟩ := by
          simp only [gcmSivCtrBlock, h4, ↓reduceDIte, h15, ↓reduceIte]
        rw [hdef]
        simp only [Ne.symm h15, ↓reduceIte]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, advance_fixedBytesToStdVec_gcmSivCtrBlock]

private theorem getElem_gcmSivCtrEncrypt {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16)
    (input : List Cslib.Crypto.Byte) (i : ℕ) (hi : i < input.length) :
    (gcmSivCtrEncrypt E encKey tag input)[i]'(by simp [hi]) =
      xorByte (input[i]'hi)
        ((E encKey (gcmSivCtrBlock tag (i / 16))) ⟨i % 16, Nat.mod_lt _ (by decide)⟩) := by
  have haux : ∀ (fuel blockIdx : ℕ) (xs : List Cslib.Crypto.Byte) (j : ℕ) (hj : j < xs.length)
      (hfuel : xs.length ≤ 16 * fuel),
      (gcmSivCtrEncryptAux E encKey tag fuel blockIdx xs)[j]'(by
        have hlen : (gcmSivCtrEncryptAux E encKey tag fuel blockIdx xs).length = xs.length := by
          clear hj
          induction fuel generalizing blockIdx xs with
          | zero =>
            have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rfl
          | succ fuel ih =>
            cases xs with
            | nil => rfl
            | cons x xs' =>
              have hdrop : ((x :: xs').drop 16).length ≤ 16 * fuel := by
                simp only [List.length_drop]; omega
              simp only [gcmSivCtrEncryptAux, List.length_append, xorBytes_length,
                List.length_take, FixedBytes.length_toList, ih (blockIdx + 1) ((x :: xs').drop 16) hdrop,
                List.length_drop]
              omega
        omega) =
      xorByte (xs[j]'hj)
        ((E encKey (gcmSivCtrBlock tag (blockIdx + j / 16))) ⟨j % 16, Nat.mod_lt _ (by decide)⟩) := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ xs j hj hfuel; omega
    | succ fuel ih =>
      intro blockIdx xs j hj hfuel
      cases xs with
      | nil => simp at hj
      | cons x xs' =>
        simp only [gcmSivCtrEncryptAux]
        rw [List.getElem_append]
        have htakeLen : (xorBytes ((x :: xs').take 16)
            (E encKey (gcmSivCtrBlock tag blockIdx)).toList).length = min (x :: xs').length 16 := by
          simp only [xorBytes_length, List.length_take, FixedBytes.length_toList]
          omega
        by_cases hj16 : j < 16
        · have hjL : j < (xorBytes ((x :: xs').take 16)
              (E encKey (gcmSivCtrBlock tag blockIdx)).toList).length := by
            rw [htakeLen]; omega
          simp only [hjL, ↓reduceDIte]
          simp only [xorBytes, List.getElem_zipWith, List.getElem_take, FixedBytes.toList,
            List.getElem_ofFn, Nat.div_eq_of_lt hj16, Nat.add_zero, Nat.mod_eq_of_lt hj16]
        · have hjL : ¬ j < (xorBytes ((x :: xs').take 16)
              (E encKey (gcmSivCtrBlock tag blockIdx)).toList).length := by
            rw [htakeLen]; omega
          simp only [hjL, ↓reduceDIte]
          have hsub : j - (xorBytes ((x :: xs').take 16)
              (E encKey (gcmSivCtrBlock tag blockIdx)).toList).length = j - 16 := by
            rw [htakeLen]; omega
          have hih := ih (blockIdx + 1) ((x :: xs').drop 16) (j - 16)
            (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
          simp only [hsub]
          rw [hih]
          simp only [List.getElem_drop,
            show 16 + (j - 16) = j by omega,
            show blockIdx + 1 + (j - 16) / 16 = blockIdx + j / 16 by omega,
            show (j - 16) % 16 = j % 16 by omega]
  simpa [gcmSivCtrEncrypt] using haux input.length 0 input i hi (by omega)

private theorem toList_counterMode_eq_of_cipher {n : ℕ} [Standards.Rfc8452.KeyLength n]
    {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (stdKey : Vector Standards.Byte n)
    (hKey : ∀ b : FixedBytes 16,
      fixedBytesToStdVec (E encKey b) = Standards.Rfc8452.AES stdKey (fixedBytesToStdVec b))
    (tag : FixedBytes 16) (input : List Cslib.Crypto.Byte) :
    cslibBytesToStd (gcmSivCtrEncrypt E encKey tag input) =
      (Standards.Rfc8452.counterMode stdKey
        (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag))
        (cslibBytesToStd input)).toList := by
  unfold Standards.Rfc8452.counterMode
  dsimp only
  by_cases hP : 1 ≤ (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length
  · simp only [hP, ↓reduceDIte]
    apply Standards.bitsOfBytesMsb_inj
    rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb]
    have hcr := Standards.Sp80038a.count_rest 128 hP
    have hlenBits : (Standards.bitsOfBytesMsb (cslibBytesToStd (gcmSivCtrEncrypt E encKey tag input))).length =
        (Standards.Sp80038a.count (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length 128 - 1) * 128 +
          Standards.Sp80038a.rest (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length 128 := by
      have h1 := hcr.1
      simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd,
        length_gcmSivCtrEncrypt] at h1 ⊢
      omega
    have hon : ∀ (f : Standards.Fips197.Block → Standards.Fips197.Block) (s : Standards.Fips197.Block),
        Standards.onBits (n := 16) f
            (Standards.first 128 (Standards.bitsOfBytesMsb s.toList)
              (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList])) =
          Standards.first 128 (Standards.bitsOfBytesMsb (f s).toList)
            (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList]) := fun f s => by
      have heq : Standards.bytesOfBitsMsb (n := 16)
          (Standards.first 128 (Standards.bitsOfBytesMsb s.toList)
            (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList])) = s := by
        apply Vector.toList_inj.mp
        apply Standards.bitsOfBytesMsb_inj
        rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb, Standards.toList_first,
          List.take_of_length_le (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList])]
      simp only [Standards.onBits, heq]
    have hsteps : ∀ (m : ℕ),
        Nat.iterate (Standards.onBits (n := 16) Standards.Rfc8452.advance) m
            (Standards.first 128 (Standards.bitsOfBytesMsb
              (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag)).toList)
              (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList])) =
          Standards.first 128 (Standards.bitsOfBytesMsb
            (fixedBytesToStdVec (gcmSivCtrBlock tag m)).toList)
            (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList]) := fun m => by
      induction m with
      | zero =>
        rw [Nat.iterate, gcmSivCtrBlock_eq_Rfc8452_iterate_advance tag 0, Nat.iterate]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hon, gcmSivCtrBlock_eq_Rfc8452_iterate_advance tag m,
          gcmSivCtrBlock_eq_Rfc8452_iterate_advance tag (m + 1), Function.iterate_succ_apply']
    refine List.ext_getElem (by simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd,
      length_gcmSivCtrEncrypt, Vector.length_toList]) fun k hk1 hk2 => ?_
    simp only [Vector.getElem_toList, Vector.getElem_cast]
    have hTlt : k / 128 < Standards.Sp80038a.count (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length 128 := by
      have hk' : k < (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length := by
        simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd,
          length_gcmSivCtrEncrypt] at hk1 ⊢
        exact hk1
      simp only [Standards.Sp80038a.count, Standards.ceilDiv]
      omega
    rw [Standards.Sp80038a.getElem_CTR_Encryption _ _ _ k (by rw [← hcr.1]; simpa using hk1) hTlt]
    have hPb : (Standards.Sp80038a.Blocks.ofBits 128 (Standards.bitsOfBytesMsb (cslibBytesToStd input)) hP).toBits[k]'(by
        rw [← hcr.1]; simpa using hk1) =
        (Standards.bitsOfBytesMsb (cslibBytesToStd input))[k]'(by simpa using hk1) := by
      have htb := Standards.Sp80038a.toBits_ofBits (b := 128)
        (Standards.bitsOfBytesMsb (cslibBytesToStd input)) hP
      have := List.getElem_of_eq htb (i := k) (by simp; simpa using hk1)
      simpa only [Vector.getElem_toList] using this
    rw [hPb]
    have hTget : (Standards.Sp80038a.counters (Standards.onBits (n := 16) Standards.Rfc8452.advance)
        (Standards.first 128 (Standards.bitsOfBytesMsb
          (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag)).toList)
          (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList]))
        (Standards.Sp80038a.count (Standards.bitsOfBytesMsb (cslibBytesToStd input)).length 128)
        hcr.2.1)[k / 128]'hTlt =
        Standards.first 128 (Standards.bitsOfBytesMsb
          (fixedBytesToStdVec (gcmSivCtrBlock tag (k / 128))).toList)
          (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList]) := by
      have htc := Standards.Sp80038a.term_counters
        (Standards.onBits (n := 16) Standards.Rfc8452.advance)
        (Standards.first 128 (Standards.bitsOfBytesMsb
          (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag)).toList)
          (by rw [Standards.length_bitsOfBytesMsb, Vector.length_toList]))
        hcr.2.1 (k / 128 + 1) (by omega)
      simpa [Standards.Sp80038a.term, hsteps] using htc
    rw [hTget, hon, ← hKey (gcmSivCtrBlock tag (k / 128))]
    have hkIn : k / 8 < input.length := by
      simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd,
        length_gcmSivCtrEncrypt] at hk1
      omega
    rw [Standards.getElem_bitsOfBytesMsb, Standards.getElem_bitsOfBytesMsb,
      Standards.getElem_first, Standards.getElem_bitsOfBytesMsb]
    simp only [getElem_cslibBytesToStd, getElem_gcmSivCtrEncrypt E encKey tag input (k / 8) hkIn,
      cslibByteToStd_xorByte, BitVec.getElem_xor, Vector.getElem_toList,
      getElem_fixedBytesToStdVec, show k % 128 / 8 = k / 8 % 16 by omega,
      show k % 128 % 8 = k % 8 by omega, show k / 128 = k / 8 / 16 by omega]
  · simp only [hP, ↓reduceDIte, Vector.toList_cast]
    have hnil : input = [] := List.eq_nil_of_length_eq_zero (by
      simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd] at hP
      omega)
    subst hnil
    rfl

/-- **RFC 8452 §4 CTR-mode equivalence (128-bit, unconditional on `input`)**: under
`MatchesAes128 E`, `gcmSivCtrEncrypt E encKey tag input` equals `Standards.Rfc8452.counterMode`
starting from `initialCounter tag`. -/
theorem gcmSivCtrEncrypt_128_eq_Rfc8452_counterMode
    {E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes128 E)
    (encKey tag : FixedBytes 16) (input : List Cslib.Crypto.Byte) :
    cslibBytesToStd (gcmSivCtrEncrypt E encKey tag input) =
      (Standards.Rfc8452.counterMode (n := 16) (fixedBytesToStdVec encKey)
        (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag))
        (cslibBytesToStd input)).toList :=
  toList_counterMode_eq_of_cipher E encKey (fixedBytesToStdVec encKey)
    (fun b => by rw [hE, rfc8452_AES_16]) tag input

/-- **RFC 8452 §4 CTR-mode equivalence (256-bit, unconditional on `input`)**: under
`MatchesAes256 E`, `gcmSivCtrEncrypt E encKey tag input` equals `Standards.Rfc8452.counterMode`
starting from `initialCounter tag`. -/
theorem gcmSivCtrEncrypt_256_eq_Rfc8452_counterMode
    {E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes256 E)
    (encKey : FixedBytes 32) (tag : FixedBytes 16) (input : List Cslib.Crypto.Byte) :
    cslibBytesToStd (gcmSivCtrEncrypt E encKey tag input) =
      (Standards.Rfc8452.counterMode (n := 32) (fixedBytesToStdVec encKey)
        (Standards.Rfc8452.initialCounter (fixedBytesToStdVec tag))
        (cslibBytesToStd input)).toList :=
  toList_counterMode_eq_of_cipher E encKey (fixedBytesToStdVec encKey)
    (fun b => by rw [hE, rfc8452_AES_32]) tag input

/-- **RFC 8452 §4/§6 encryption equivalence (`AEAD_AES_128_GCM_SIV`)**: under `MatchesAes128 E` and
RFC 8452's input length limits `pt.length ≤ 2^36` and `aad.length ≤ 2^36`,
`((gcmSivCipher128 E).encrypt k pt aad nonce).toBytes` equals `Standards.Rfc8452.encrypt`. -/
theorem gcmSivCipher128_encrypt_eq_Rfc8452
    {E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes128 E)
    (k : FixedBytes 16) (nonce : FixedBytes 12) (pt aad : List Cslib.Crypto.Byte)
    (hpt : pt.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    cslibBytesToStd ((gcmSivCipher128 E).encrypt k pt aad nonce).toBytes =
      (Standards.Rfc8452.encrypt (n := 16) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce)
        (cslibBytesToStd pt) (cslibBytesToStd aad) ⟨by simpa using hpt, by simpa using haad⟩).toList := by
  have hkdf := gcmSivDeriveKeys128_eq_Rfc8452_messageKeys hE k nonce
  dsimp only at hkdf
  simp only [gcmSivCipher128, derivedKeyCipher, gcmSivSingleKeyCipher, GCMSIVCiphertext.toBytes,
    cslibBytesToStd_append, ← toList_fixedBytesToStdVec, Standards.Rfc8452.encrypt,
    Vector.toList_append]
  rw [← hkdf]
  have htag := gcmSivTag_128_eq_Rfc8452_tag hE
    (gcmSivDeriveKeys128 E k nonce).1 (gcmSivDeriveKeys128 E k nonce).2 nonce aad pt
    (by omega) (by omega)
  rw [← htag, gcmSivCtrEncrypt_128_eq_Rfc8452_counterMode hE]

/-- **RFC 8452 §4/§6 encryption equivalence (`AEAD_AES_256_GCM_SIV`)**: under `MatchesAes256 E` and
RFC 8452's input length limits `pt.length ≤ 2^36` and `aad.length ≤ 2^36`,
`((gcmSivCipher256 E).encrypt k pt aad nonce).toBytes` equals `Standards.Rfc8452.encrypt`. -/
theorem gcmSivCipher256_encrypt_eq_Rfc8452
    {E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes256 E)
    (k : FixedBytes 32) (nonce : FixedBytes 12) (pt aad : List Cslib.Crypto.Byte)
    (hpt : pt.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    cslibBytesToStd ((gcmSivCipher256 E).encrypt k pt aad nonce).toBytes =
      (Standards.Rfc8452.encrypt (n := 32) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce)
        (cslibBytesToStd pt) (cslibBytesToStd aad) ⟨by simpa using hpt, by simpa using haad⟩).toList := by
  have hkdf := gcmSivDeriveKeys256_eq_Rfc8452_messageKeys hE k nonce
  dsimp only at hkdf
  simp only [gcmSivCipher256, derivedKeyCipher, gcmSivSingleKeyCipher, GCMSIVCiphertext.toBytes,
    cslibBytesToStd_append, ← toList_fixedBytesToStdVec, Standards.Rfc8452.encrypt,
    Vector.toList_append]
  rw [← hkdf]
  have htag := gcmSivTag_256_eq_Rfc8452_tag hE
    (gcmSivDeriveKeys256 E k nonce).1 (gcmSivDeriveKeys256 E k nonce).2 nonce aad pt
    (by omega) (by omega)
  rw [← htag, gcmSivCtrEncrypt_256_eq_Rfc8452_counterMode hE]

/-- **RFC 8452 §5/§6 decryption equivalence (`AEAD_AES_128_GCM_SIV`)**: under `MatchesAes128 E` and
RFC 8452's input length limits `sealed.ciphertext.length ≤ 2^36` and `aad.length ≤ 2^36`,
`(gcmSivCipher128 E).decrypt k sealed aad nonce` equals `Standards.Rfc8452.decrypt` on
`sealed.toBytes`. -/
theorem gcmSivCipher128_decrypt_eq_Rfc8452
    {E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes128 E)
    (k : FixedBytes 16) (nonce : FixedBytes 12) (sealed : GCMSIVCiphertext)
    (aad : List Cslib.Crypto.Byte)
    (hct : sealed.ciphertext.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    ((gcmSivCipher128 E).decrypt k sealed aad nonce).map cslibBytesToStd =
      (Standards.Rfc8452.decrypt (n := 16) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce)
        (cslibBytesToStd sealed.toBytes) (cslibBytesToStd aad) (by simpa using haad)).map (·.toList) := by
  have hkdf := gcmSivDeriveKeys128_eq_Rfc8452_messageKeys hE k nonce
  dsimp only at hkdf
  have hlen : (cslibBytesToStd sealed.toBytes).length = sealed.ciphertext.length + 16 := by
    simp [GCMSIVCiphertext.toBytes]
  have hlenRaw : sealed.toBytes.length = sealed.ciphertext.length + 16 := by
    simp [GCMSIVCiphertext.toBytes]
  have hfirst : (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
      (cslibBytesToStd sealed.toBytes) (by omega)).toList = cslibBytesToStd sealed.ciphertext := by
    simp [Standards.toList_first, GCMSIVCiphertext.toBytes]
  have htagVec : Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
      ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen]) =
      fixedBytesToStdVec sealed.tag := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first, GCMSIVCiphertext.toBytes]
  have hbounds : ¬ ((cslibBytesToStd sealed.toBytes).length < 16 ∨
      (cslibBytesToStd sealed.toBytes).length > 2 ^ 36 + 16) := by omega
  simp only [gcmSivCipher128, derivedKeyCipher, gcmSivSingleKeyCipher,
    Standards.Rfc8452.decrypt]
  rw [← hkdf]
  simp only [hbounds, ↓reduceDIte]
  set ak := (gcmSivDeriveKeys128 E k nonce).1
  set ek := (gcmSivDeriveKeys128 E k nonce).2
  set pt := gcmSivCtrEncrypt E ek sealed.tag sealed.ciphertext
  have hptLen : pt.length = sealed.ciphertext.length := length_gcmSivCtrEncrypt E ek sealed.tag _
  have hptEq : (Standards.Rfc8452.counterMode (n := 16) (fixedBytesToStdVec ek)
      (Standards.Rfc8452.initialCounter
        (Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
          ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen])))
      (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
        (cslibBytesToStd sealed.toBytes) (by omega)).toList).toList =
      cslibBytesToStd pt := by
    rw [htagVec, hfirst, ← gcmSivCtrEncrypt_128_eq_Rfc8452_counterMode hE ek sealed.tag sealed.ciphertext]
  have htagEq : Standards.Rfc8452.tag (n := 16) (fixedBytesToStdVec ek) (fixedBytesToStdVec nonce)
      (Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec ak)
        (Standards.Rfc8452.series (cslibBytesToStd aad)
          (Standards.Rfc8452.counterMode (n := 16) (fixedBytesToStdVec ek)
            (Standards.Rfc8452.initialCounter
              (Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
                ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen])))
            (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
              (cslibBytesToStd sealed.toBytes) (by omega)).toList).toList
          (by simp; omega)) (Standards.Rfc8452.dvd_length_series ..)) =
      fixedBytesToStdVec (gcmSivTag E ak ek nonce aad pt) := by
    simp only [hptEq]
    exact (gcmSivTag_128_eq_Rfc8452_tag hE ak ek nonce aad pt (by omega) (by omega)).symm
  rw [htagEq, htagVec]
  by_cases hmatch : gcmSivTag E ak ek nonce aad pt = sealed.tag
  · simp only [hmatch, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some, Vector.toList_cast]
    rw [hfirst, ← gcmSivCtrEncrypt_128_eq_Rfc8452_counterMode hE ek sealed.tag sealed.ciphertext]
  · have hne : fixedBytesToStdVec sealed.tag ≠ fixedBytesToStdVec (gcmSivTag E ak ek nonce aad pt) :=
      fun h => hmatch (fixedBytesToStdVec_injective h.symm)
    simp only [hmatch, hne, ne_eq, not_false_eq_true, ↓reduceIte, Option.map_none]

/-- **RFC 8452 §5/§6 decryption equivalence (`AEAD_AES_256_GCM_SIV`)**: under `MatchesAes256 E` and
RFC 8452's input length limits `sealed.ciphertext.length ≤ 2^36` and `aad.length ≤ 2^36`,
`(gcmSivCipher256 E).decrypt k sealed aad nonce` equals `Standards.Rfc8452.decrypt` on
`sealed.toBytes`. -/
theorem gcmSivCipher256_decrypt_eq_Rfc8452
    {E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16} (hE : MatchesAes256 E)
    (k : FixedBytes 32) (nonce : FixedBytes 12) (sealed : GCMSIVCiphertext)
    (aad : List Cslib.Crypto.Byte)
    (hct : sealed.ciphertext.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    ((gcmSivCipher256 E).decrypt k sealed aad nonce).map cslibBytesToStd =
      (Standards.Rfc8452.decrypt (n := 32) (fixedBytesToStdVec k) (fixedBytesToStdVec nonce)
        (cslibBytesToStd sealed.toBytes) (cslibBytesToStd aad) (by simpa using haad)).map (·.toList) := by
  have hkdf := gcmSivDeriveKeys256_eq_Rfc8452_messageKeys hE k nonce
  dsimp only at hkdf
  have hlen : (cslibBytesToStd sealed.toBytes).length = sealed.ciphertext.length + 16 := by
    simp [GCMSIVCiphertext.toBytes]
  have hlenRaw : sealed.toBytes.length = sealed.ciphertext.length + 16 := by
    simp [GCMSIVCiphertext.toBytes]
  have hfirst : (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
      (cslibBytesToStd sealed.toBytes) (by omega)).toList = cslibBytesToStd sealed.ciphertext := by
    simp [Standards.toList_first, GCMSIVCiphertext.toBytes]
  have htagVec : Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
      ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen]) =
      fixedBytesToStdVec sealed.tag := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first, GCMSIVCiphertext.toBytes]
  have hbounds : ¬ ((cslibBytesToStd sealed.toBytes).length < 16 ∨
      (cslibBytesToStd sealed.toBytes).length > 2 ^ 36 + 16) := by omega
  simp only [gcmSivCipher256, derivedKeyCipher, gcmSivSingleKeyCipher,
    Standards.Rfc8452.decrypt]
  rw [← hkdf]
  simp only [hbounds, ↓reduceDIte]
  set ak := (gcmSivDeriveKeys256 E k nonce).1
  set ek := (gcmSivDeriveKeys256 E k nonce).2
  set pt := gcmSivCtrEncrypt E ek sealed.tag sealed.ciphertext
  have hptLen : pt.length = sealed.ciphertext.length := length_gcmSivCtrEncrypt E ek sealed.tag _
  have hptEq : (Standards.Rfc8452.counterMode (n := 32) (fixedBytesToStdVec ek)
      (Standards.Rfc8452.initialCounter
        (Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
          ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen])))
      (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
        (cslibBytesToStd sealed.toBytes) (by omega)).toList).toList =
      cslibBytesToStd pt := by
    rw [htagVec, hfirst, ← gcmSivCtrEncrypt_256_eq_Rfc8452_counterMode hE ek sealed.tag sealed.ciphertext]
  have htagEq : Standards.Rfc8452.tag (n := 32) (fixedBytesToStdVec ek) (fixedBytesToStdVec nonce)
      (Standards.Rfc8452.POLYVAL_bytes (fixedBytesToStdVec ak)
        (Standards.Rfc8452.series (cslibBytesToStd aad)
          (Standards.Rfc8452.counterMode (n := 32) (fixedBytesToStdVec ek)
            (Standards.Rfc8452.initialCounter
              (Standards.first 16 ((cslibBytesToStd sealed.toBytes).drop
                ((cslibBytesToStd sealed.toBytes).length - 16)) (by simp [hlen])))
            (Standards.first ((cslibBytesToStd sealed.toBytes).length - 16)
              (cslibBytesToStd sealed.toBytes) (by omega)).toList).toList
          (by simp; omega)) (Standards.Rfc8452.dvd_length_series ..)) =
      fixedBytesToStdVec (gcmSivTag E ak ek nonce aad pt) := by
    simp only [hptEq]
    exact (gcmSivTag_256_eq_Rfc8452_tag hE ak ek nonce aad pt (by omega) (by omega)).symm
  rw [htagEq, htagVec]
  by_cases hmatch : gcmSivTag E ak ek nonce aad pt = sealed.tag
  · simp only [hmatch, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some, Vector.toList_cast]
    rw [hfirst, ← gcmSivCtrEncrypt_256_eq_Rfc8452_counterMode hE ek sealed.tag sealed.ciphertext]
  · have hne : fixedBytesToStdVec sealed.tag ≠ fixedBytesToStdVec (gcmSivTag E ak ek nonce aad pt) :=
      fun h => hmatch (fixedBytesToStdVec_injective h.symm)
    simp only [hmatch, hne, ne_eq, not_false_eq_true, ↓reduceIte, Option.map_none]

/-- Specialization of `gcmSivCipher128_encrypt_eq_Rfc8452` to `aes128GcmSivCipher` and
`Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryEncrypt`. -/
theorem aes128GcmSivCipher_encrypt_eq_Rfc8452
    (hAes : MatchesAes128 AES.aes128Encrypt)
    (k : FixedBytes 16) (nonce : FixedBytes 12) (pt aad : List Cslib.Crypto.Byte)
    (hpt : pt.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    some (cslibBytesToStd (aes128GcmSivCipher.encrypt k pt aad nonce).toBytes) =
      (Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryEncrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList
        (cslibBytesToStd pt) (cslibBytesToStd aad)).map (·.toList) := by
  have hfirst : Standards.first 12 (fixedBytesToStdVec nonce).toList (by simp) =
      fixedBytesToStdVec nonce := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first]
  have hcond : 12 ≤ (fixedBytesToStdVec nonce).toList.length ∧
      (fixedBytesToStdVec nonce).toList.length ≤ 12 ∧
      (cslibBytesToStd pt).length ≤ 2 ^ 36 ∧
      (cslibBytesToStd aad).length ≤ 2 ^ 36 := by
    simp only [length_cslibBytesToStd, Vector.length_toList]
    exact ⟨le_rfl, le_rfl, hpt, haad⟩
  rw [Standards.Rfc5116.AEAD.tryEncrypt]
  split_ifs with h'
  · simp only [Option.map_some, hfirst, Option.some.injEq]
    dsimp only [aes128GcmSivCipher]
    exact gcmSivCipher128_encrypt_eq_Rfc8452 hAes k nonce pt aad hpt haad
  · exact (h' hcond).elim

/-- Specialization of `gcmSivCipher256_encrypt_eq_Rfc8452` to `aes256GcmSivCipher` and
`Standards.Rfc8452.AEAD_AES_256_GCM_SIV.tryEncrypt`. -/
theorem aes256GcmSivCipher_encrypt_eq_Rfc8452
    (hAes : MatchesAes256 AES.aes256Encrypt)
    (k : FixedBytes 32) (nonce : FixedBytes 12) (pt aad : List Cslib.Crypto.Byte)
    (hpt : pt.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    some (cslibBytesToStd (aes256GcmSivCipher.encrypt k pt aad nonce).toBytes) =
      (Standards.Rfc8452.AEAD_AES_256_GCM_SIV.tryEncrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList
        (cslibBytesToStd pt) (cslibBytesToStd aad)).map (·.toList) := by
  have hfirst : Standards.first 12 (fixedBytesToStdVec nonce).toList (by simp) =
      fixedBytesToStdVec nonce := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first]
  have hcond : 12 ≤ (fixedBytesToStdVec nonce).toList.length ∧
      (fixedBytesToStdVec nonce).toList.length ≤ 12 ∧
      (cslibBytesToStd pt).length ≤ 2 ^ 36 ∧
      (cslibBytesToStd aad).length ≤ 2 ^ 36 := by
    simp only [length_cslibBytesToStd, Vector.length_toList]
    exact ⟨le_rfl, le_rfl, hpt, haad⟩
  rw [Standards.Rfc5116.AEAD.tryEncrypt]
  split_ifs with h'
  · simp only [Option.map_some, hfirst, Option.some.injEq]
    dsimp only [aes256GcmSivCipher]
    exact gcmSivCipher256_encrypt_eq_Rfc8452 hAes k nonce pt aad hpt haad
  · exact (h' hcond).elim

/-- Specialization of `gcmSivCipher128_decrypt_eq_Rfc8452` to `aes128GcmSivCipher` and
`Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryDecrypt`. -/
theorem aes128GcmSivCipher_decrypt_eq_Rfc8452
    (hAes : MatchesAes128 AES.aes128Encrypt)
    (k : FixedBytes 16) (nonce : FixedBytes 12) (sealed : GCMSIVCiphertext)
    (aad : List Cslib.Crypto.Byte)
    (hct : sealed.ciphertext.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    (aes128GcmSivCipher.decrypt k sealed aad nonce).map cslibBytesToStd =
      Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryDecrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList
        (cslibBytesToStd aad) (cslibBytesToStd sealed.toBytes) := by
  have hfirst : Standards.first 12 (fixedBytesToStdVec nonce).toList (by simp) =
      fixedBytesToStdVec nonce := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first]
  have hcond : 12 ≤ (fixedBytesToStdVec nonce).toList.length ∧
      (fixedBytesToStdVec nonce).toList.length ≤ 12 ∧
      (cslibBytesToStd aad).length ≤ 2 ^ 36 ∧
      (cslibBytesToStd sealed.toBytes).length ≤ 2 ^ 36 + 16 := by
    simp only [length_cslibBytesToStd, Vector.length_toList, GCMSIVCiphertext.toBytes,
      List.length_append, FixedBytes.length_toList]
    exact ⟨le_rfl, le_rfl, haad, by omega⟩
  rw [Standards.Rfc5116.AEAD.tryDecrypt]
  split_ifs with h'
  · simp only [hfirst]
    dsimp only [aes128GcmSivCipher]
    exact gcmSivCipher128_decrypt_eq_Rfc8452 hAes k nonce sealed aad hct haad
  · exact (h' hcond).elim

/-- Specialization of `gcmSivCipher256_decrypt_eq_Rfc8452` to `aes256GcmSivCipher` and
`Standards.Rfc8452.AEAD_AES_256_GCM_SIV.tryDecrypt`. -/
theorem aes256GcmSivCipher_decrypt_eq_Rfc8452
    (hAes : MatchesAes256 AES.aes256Encrypt)
    (k : FixedBytes 32) (nonce : FixedBytes 12) (sealed : GCMSIVCiphertext)
    (aad : List Cslib.Crypto.Byte)
    (hct : sealed.ciphertext.length ≤ 2 ^ 36) (haad : aad.length ≤ 2 ^ 36) :
    (aes256GcmSivCipher.decrypt k sealed aad nonce).map cslibBytesToStd =
      Standards.Rfc8452.AEAD_AES_256_GCM_SIV.tryDecrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList
        (cslibBytesToStd aad) (cslibBytesToStd sealed.toBytes) := by
  have hfirst : Standards.first 12 (fixedBytesToStdVec nonce).toList (by simp) =
      fixedBytesToStdVec nonce := by
    apply Vector.toList_inj.mp
    simp [Standards.toList_first]
  have hcond : 12 ≤ (fixedBytesToStdVec nonce).toList.length ∧
      (fixedBytesToStdVec nonce).toList.length ≤ 12 ∧
      (cslibBytesToStd aad).length ≤ 2 ^ 36 ∧
      (cslibBytesToStd sealed.toBytes).length ≤ 2 ^ 36 + 16 := by
    simp only [length_cslibBytesToStd, Vector.length_toList, GCMSIVCiphertext.toBytes,
      List.length_append, FixedBytes.length_toList]
    exact ⟨le_rfl, le_rfl, haad, by omega⟩
  rw [Standards.Rfc5116.AEAD.tryDecrypt]
  split_ifs with h'
  · simp only [hfirst]
    dsimp only [aes256GcmSivCipher]
    exact gcmSivCipher256_decrypt_eq_Rfc8452 hAes k nonce sealed aad hct haad
  · exact (h' hcond).elim

/-! ## 6. Non-vacuity witnesses (standard axioms only) -/

/-- Non-vacuity witness for `MatchesAes128`, `MatchesAes256`, and RFC 8452 length bounds. -/
example :
    (∃ E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16, MatchesAes128 E) ∧
    (∃ E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16, MatchesAes256 E) ∧
    (∃ (pt aad : List Cslib.Crypto.Byte), pt.length ≤ 2 ^ 36 ∧ aad.length ≤ 2 ^ 36) := by
  refine ⟨⟨fun k b => stdVecToFixedBytes
        (Standards.Fips197.AES_128 (fixedBytesToStdVec b) (fixedBytesToStdVec k)),
      fun k b => by simp⟩,
    ⟨fun k b => stdVecToFixedBytes
        (Standards.Fips197.AES_256 (fixedBytesToStdVec b) (fixedBytesToStdVec k)),
      fun k b => by simp⟩,
    ⟨[], [], by decide, by decide⟩⟩

/-- Non-vacuity witness for SP 800-38D GHASH and `J₀` preconditions. -/
example :
    (∃ X : Standards.Bits, 0 < X.length ∧ 128 ∣ X.length) ∧
    (∃ A C : List Bool, A.length < 2 ^ 64 ∧ C.length < 2 ^ 64) ∧
    (∃ iv : List Bool, iv.length = 96 ∧ iv.length < 2 ^ 64) ∧
    (∃ iv : List Bool, iv.length ≠ 96 ∧ iv.length < 2 ^ 64) :=
  ⟨⟨List.replicate 128 false, by simp, by simp⟩,
   ⟨[], [], by simp, by simp⟩,
   ⟨List.replicate 96 false, by simp, by simp⟩,
   ⟨List.replicate 128 false, by simp, by simp⟩⟩

/-! ## 7. Formal counterexamples for RFC 8452 input-length limit divergence -/

/-- **Counterexample 1 (Oversized plaintext `2^36 + 1`)**: RFC 8452 §§4-6 require failure (`none`)
for plaintexts exceeding `P_MAX = 2^36` bytes, whereas `aes128GcmSivCipher` accepts and round-trips
`List.replicate (2 ^ 36 + 1) 0`. -/
theorem counterexample_oversized_plaintext_accepted (k : FixedBytes 16) (nonce : FixedBytes 12) :
    let pt : List Cslib.Crypto.Byte := List.replicate (2 ^ 36 + 1) 0
    Standards.Rfc8452.Pseudocode.encrypt (n := 16)
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce) (cslibBytesToStd pt) [] = none ∧
      Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryEncrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList (cslibBytesToStd pt) [] = none ∧
      aes128GcmSivCipher.decrypt k (aes128GcmSivCipher.encrypt k pt [] nonce) [] nonce = some pt := by
  intro pt
  refine ⟨?_, ?_, correct_aes128GcmSivCipher k pt [] nonce⟩
  · have hgt : (cslibBytesToStd pt).length > 2 ^ 36 := by
      simp only [pt, length_cslibBytesToStd, List.length_replicate]
      omega
    simp only [Standards.Rfc8452.Pseudocode.encrypt, hgt, ↓reduceDIte, Id.run_pure]
  · have hnot : ¬ (Standards.Rfc8452.AEAD_AES_128_GCM_SIV.N_MIN ≤ (fixedBytesToStdVec nonce).toList.length ∧
        (fixedBytesToStdVec nonce).toList.length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.N_MAX ∧
        (cslibBytesToStd pt).length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.P_MAX ∧
        ([] : Standards.Bytes).length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.A_MAX) := by
      intro ⟨_, _, hle, _⟩
      have hlen : (cslibBytesToStd pt).length = 2 ^ 36 + 1 := by
        simp only [pt, length_cslibBytesToStd, List.length_replicate]
      change (cslibBytesToStd pt).length ≤ 2 ^ 36 at hle
      omega
    rw [Standards.Rfc5116.AEAD.tryEncrypt]
    simp only [hnot, ↓reduceDIte]

private theorem natToFixedBytesLE_add_pow (k n : ℕ) :
    natToFixedBytesLE k (n + 2 ^ (8 * k)) = natToFixedBytesLE k n := by
  funext i
  apply Fin.ext
  simp only [natToFixedBytesLE]
  have hpow : 2 ^ (8 * k) = 2 ^ (8 * i.val) * (2 ^ 8 * 2 ^ (8 * (k - 1 - i.val))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

/-- **Counterexample 2 (CTR-mode 32-bit counter wrap past `2^36` bytes)**: because `gcmSivCtrBlock`
encodes `c0 + blockIdx` modulo `2^32`, block `2^32` (at byte offset `2^36`) reuses counter block 0. -/
theorem counterexample_ctr_wrap_at_2pow32 (tag : FixedBytes 16) :
    gcmSivCtrBlock tag (2 ^ 32) = gcmSivCtrBlock tag 0 := by
  funext i
  by_cases h4 : i.val < 4
  · have h1 : gcmSivCtrBlock tag (2 ^ 32) i =
        natToFixedBytesLE 4
          (fixedBytesToNatLE (fun j : Fin 4 => tag ⟨j.val, by omega⟩) + 2 ^ 32) ⟨i.val, h4⟩ := by
      simp only [gcmSivCtrBlock, h4, ↓reduceDIte]
    have h2 : gcmSivCtrBlock tag 0 i =
        natToFixedBytesLE 4
          (fixedBytesToNatLE (fun j : Fin 4 => tag ⟨j.val, by omega⟩) + 0) ⟨i.val, h4⟩ := by
      simp only [gcmSivCtrBlock, h4, ↓reduceDIte]
    rw [h1, h2, Nat.add_zero]
    have h32 : (2 ^ 32 : ℕ) = 2 ^ (8 * 4) := congrArg (2 ^ ·) (by decide)
    rw [h32, natToFixedBytesLE_add_pow]
  · simp only [gcmSivCtrBlock, h4, ↓reduceDIte]

private theorem polyval_replicate_zero_append (H : FixedBytes 16) (m : ℕ)
    (blocks : List (FixedBytes 16)) :
    polyval H (List.replicate m (fun _ => 0) ++ blocks) = polyval H blocks := by
  apply fixedBytes16EquivBits.injective
  have hzero : fixedBytes16EquivBits (fun _ => (0 : Cslib.Crypto.Byte)) = 0 := by
    simpa [polyval_nil, ghash128_nil] using polyval_eq_ghash128 H []
  rw [polyval_eq_ghash128, polyval_eq_ghash128]
  congr 1
  simp only [List.map_append, List.map_replicate, hzero, map_zero]
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [List.replicate_succ, List.cons_append, ghash128, ghashBits_def,
      List.map_cons, map_zero, ghash_cons_zero] using ih

private theorem padBytes16ToBlocks_replicate_zero_mul (m : ℕ) :
    padBytes16ToBlocks (List.replicate (16 * m) (0 : Cslib.Crypto.Byte)) =
      List.replicate m (fun _ => 0) := by
  have hlen : (16 * m + 15) / 16 = m := by omega
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => funext fun j => ?_
  simp only [padBytes16ToBlocks] at hi ⊢
  simp only [List.getElem_ofFn, List.getElem_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split_ifs <;> rfl

/-- **Counterexample 3 (`2^61`-byte AAD length-field wrap forgery)**: for every block cipher `E`,
key `k`, nonce `nonce`, and plaintext `pt`, `gcmSivHashBlocks` wraps `2^61 * 8 = 2^64 ≡ 0 (mod 2^64)`
while `2^57` leading zero blocks leave `POLYVAL` at `0`. Consequently, the unbounded `NonceCipher`
decrypts any ciphertext authenticated with `aad = []` under `aad = List.replicate (2^61) 0` with
probability 1, whereas RFC 8452 §§5-6 (`Pseudocode.decrypt` / `AEAD.tryDecrypt`) reject the
oversized AAD with `none`. -/
theorem counterexample_aad_2pow61_forgery
    (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 16) (nonce : FixedBytes 12) (pt : List Cslib.Crypto.Byte) :
    let aadBad : List Cslib.Crypto.Byte := List.replicate (2 ^ 61) 0
    let sealed := (gcmSivCipher128 E).encrypt k pt [] nonce
    (gcmSivCipher128 E).decrypt k sealed aadBad nonce = some pt ∧
      Standards.Rfc8452.AEAD_AES_128_GCM_SIV.tryDecrypt
        (fixedBytesToStdVec k) (fixedBytesToStdVec nonce).toList
        (cslibBytesToStd aadBad) (cslibBytesToStd sealed.toBytes) = none := by
  intro aadBad sealed
  have hlenBlk : gcmSivLengthBlock (2 ^ 61) pt.length = gcmSivLengthBlock 0 pt.length := by
    funext i
    simp only [gcmSivLengthBlock]
    split_ifs with h8
    · apply Fin.ext
      simp only [natToFixedBytesLE, Nat.zero_mul, Nat.zero_div, Nat.zero_mod]
      have hpow : 2 ^ 61 * 8 = 2 ^ (8 * i.val) * (2 ^ 8 * 2 ^ (8 * (7 - i.val))) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show (8 : ℕ) = 2 ^ 3 from rfl, ← Nat.pow_add]
        congr 1
        omega
      rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right]
    · rfl
  have hpoly : ∀ H, polyval H (gcmSivHashBlocks aadBad pt) = polyval H (gcmSivHashBlocks [] pt) := by
    intro H
    have hmul : (2 ^ 61 : ℕ) = 16 * 2 ^ 57 := by decide
    simp only [gcmSivHashBlocks, aadBad, List.length_replicate, hlenBlk, List.length_nil]
    rw [hmul, padBytes16ToBlocks_replicate_zero_mul, List.append_assoc,
      polyval_replicate_zero_append]
    simp [padBytes16ToBlocks]
  have htagEq : ∀ ak ek, gcmSivTag E ak ek nonce aadBad pt = gcmSivTag E ak ek nonce [] pt := by
    intro ak ek
    simp only [gcmSivTag, gcmSivTagInput, hpoly]
  refine ⟨?_, ?_⟩
  · simp only [sealed, gcmSivCipher128, derivedKeyCipher, gcmSivSingleKeyCipher,
      gcmSivCtrEncrypt_involutive, htagEq, ↓reduceIte]
  · have hnot : ¬ (Standards.Rfc8452.AEAD_AES_128_GCM_SIV.N_MIN ≤ (fixedBytesToStdVec nonce).toList.length ∧
        (fixedBytesToStdVec nonce).toList.length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.N_MAX ∧
        (cslibBytesToStd aadBad).length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.A_MAX ∧
        (cslibBytesToStd sealed.toBytes).length ≤ Standards.Rfc8452.AEAD_AES_128_GCM_SIV.C_MAX) := by
      intro ⟨_, _, hle, _⟩
      have hlen : (cslibBytesToStd aadBad).length = 2 ^ 61 := by
        simp only [aadBad, length_cslibBytesToStd, List.length_replicate]
      change (cslibBytesToStd aadBad).length ≤ 2 ^ 36 at hle
      omega
    rw [Standards.Rfc5116.AEAD.tryDecrypt]
    simp only [hnot, ↓reduceDIte]

end SpecEquiv.Rfc8452AesGcmSivGhash
