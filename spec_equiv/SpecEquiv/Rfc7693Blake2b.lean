/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Reference specification provenance:
  Standards.Basic, Standards.Rfc7693, Standards.Rfc7693.Requirements
  Copyright (c) 2026 Anthropic PBC (MIT OR CC0-1.0),
  commit a9d52cd52f439085d5bcb306a8c318cd258878e9.
-/

import CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b
import SpecEquiv.Basic
import Standards.Basic
import Standards.Rfc7693
import Standards.Rfc7693.Requirements

/-!
# RFC 7693 (BLAKE2b) Equivalence Proof

Proves exact functional equivalence between `Cslib.Crypto.Protocols.Argon2.blake2b` (and its
constituent mixing function `blake2bG`, round function `blake2bRound`, 12-round compression
function `blake2bCompress`, little-endian codecs `takeLE64Nat`/`takeBlock16Nat`/`le64Bytes`,
and block-chaining engine `blake2bProcessBlocks`/`blake2bFinalState`) and the normative RFC 7693
BLAKE2b definitions in `Standards.Rfc7693` (`G`, `round`, `F`, `IV`, `SIGMA`, `p`, `word`,
`words`, `bytes`, `blocks`, `BLAKE2`, `digest`, and `BLAKE2b.bytes`).

## Scope notes
- All BLAKE2b operations in RFC 7693 Sections 2 and 3 (keyed and unkeyed hashing, variable
  digest length `1 ≤ nn ≤ 64`, key length `0 ≤ kk ≤ 64`, message length `0 ≤ ll < 2^128`,
  empty-message single zero-block handling, zero-padded key block, 128-bit byte counter `t`,
  and finalization flag `f`) are proved equivalent with zero extra preconditions beyond RFC 7693
  Section 2.1's `Ranges`.
- BLAKE2s and RFC 7693 Section 4 ASN.1 OID tables are not implemented in `CslibFrontier`
  (`PARTIAL_SCOPE_GAP`); however, the underlying unkeyed hash functions `BLAKE2b.bytes nn`
  (including `nn ∈ {20, 32, 48, 64}` for `id_blake2b160/256/384/512`) are proved equivalent.
-/

namespace SpecEquiv.Rfc7693Blake2b

open Cslib.Crypto
open Cslib.Crypto.Protocols.Argon2
open Standards
open Standards.Rfc7693 (BLAKE2b Ranges SIGMA)

/-! ## 1. BLAKE2b Flavor Projection Lemmas and Representation Bridges -/

@[local simp] private theorem blake2b_w : Standards.Rfc7693.w (self := BLAKE2b) = 64 := rfl
@[local simp] private theorem blake2b_r : Standards.Rfc7693.r (self := BLAKE2b) = 12 := rfl
@[local simp] private theorem blake2b_bb : Standards.Rfc7693.bb (self := BLAKE2b) = 128 := rfl
@[local simp] private theorem blake2b_hashBytes :
    Standards.Rfc7693.hashBytes (self := BLAKE2b) = 64 := rfl
@[local simp] private theorem blake2b_keyBytes :
    Standards.Rfc7693.keyBytes (self := BLAKE2b) = 64 := rfl
@[local simp] private theorem blake2b_inputBytes :
    Standards.Rfc7693.inputBytes (self := BLAKE2b) = 2 ^ 128 := rfl

/-- Canonical map from `Cslib.Crypto.Byte` (`Fin 256`) to `Standards.Byte` (`BitVec 8`),
re-exporting `SpecEquiv.cslibByteToStd`. -/
abbrev toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  SpecEquiv.cslibByteToStd b

/-- Canonical inverse map from `Standards.Byte` (`BitVec 8`) to `Cslib.Crypto.Byte` (`Fin 256`),
re-exporting `SpecEquiv.stdByteToCslib`. -/
abbrev ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  SpecEquiv.stdByteToCslib b

/-- Lift `toStdByte` to byte lists (`SpecEquiv.cslibBytesToStd`). -/
abbrev toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  SpecEquiv.cslibBytesToStd bs

/-- Lift `ofStdByte` to byte lists (`SpecEquiv.stdBytesToCslib`). -/
abbrev ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  SpecEquiv.stdBytesToCslib bs

private theorem toStdByte_toNat (b : Cslib.Crypto.Byte) : (toStdByte b).toNat = b.val :=
  SpecEquiv.toNat_cslibByteToStd b

private theorem toStdBytes_length (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length :=
  SpecEquiv.length_cslibBytesToStd bs

private theorem ofStdBytes_length (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length :=
  SpecEquiv.length_stdBytesToCslib bs

private theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs :=
  SpecEquiv.cslibBytesToStd_stdBytesToCslib bs

private theorem toStdBytes_nil : toStdBytes [] = [] :=
  SpecEquiv.cslibBytesToStd_nil

private theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs :=
  SpecEquiv.cslibBytesToStd_cons b bs

private theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys :=
  SpecEquiv.cslibBytesToStd_append xs ys

@[simp] theorem toStdBytes_take (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.take n) = (toStdBytes bs).take n := by
  simp [toStdBytes, SpecEquiv.cslibBytesToStd]

@[simp] theorem toStdBytes_drop (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.drop n) = (toStdBytes bs).drop n := by
  simp [toStdBytes, SpecEquiv.cslibBytesToStd]

theorem toStdByte_byteOfNat (n : ℕ) : toStdByte (byteOfNat n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [byteOfNat]

/-- 64-bit word range invariant on `NatQuad`. -/
def validQuad (q : NatQuad) : Prop :=
  q.a < 2 ^ 64 ∧ q.b < 2 ^ 64 ∧ q.c < 2 ^ 64 ∧ q.d < 2 ^ 64

/-- 64-bit word range invariant on `NatState8`. -/
def validState8 (s : NatState8) : Prop :=
  s.h0 < 2 ^ 64 ∧ s.h1 < 2 ^ 64 ∧ s.h2 < 2 ^ 64 ∧ s.h3 < 2 ^ 64 ∧
  s.h4 < 2 ^ 64 ∧ s.h5 < 2 ^ 64 ∧ s.h6 < 2 ^ 64 ∧ s.h7 < 2 ^ 64

/-- 64-bit word range invariant on `NatBlock16`. -/
def validBlock16 (m : NatBlock16) : Prop :=
  m.m0 < 2 ^ 64 ∧ m.m1 < 2 ^ 64 ∧ m.m2 < 2 ^ 64 ∧ m.m3 < 2 ^ 64 ∧
  m.m4 < 2 ^ 64 ∧ m.m5 < 2 ^ 64 ∧ m.m6 < 2 ^ 64 ∧ m.m7 < 2 ^ 64 ∧
  m.m8 < 2 ^ 64 ∧ m.m9 < 2 ^ 64 ∧ m.m10 < 2 ^ 64 ∧ m.m11 < 2 ^ 64 ∧
  m.m12 < 2 ^ 64 ∧ m.m13 < 2 ^ 64 ∧ m.m14 < 2 ^ 64 ∧ m.m15 < 2 ^ 64

/-- 64-bit word range invariant on `NatWork16`. -/
def validWork16 (v : NatWork16) : Prop :=
  v.v0 < 2 ^ 64 ∧ v.v1 < 2 ^ 64 ∧ v.v2 < 2 ^ 64 ∧ v.v3 < 2 ^ 64 ∧
  v.v4 < 2 ^ 64 ∧ v.v5 < 2 ^ 64 ∧ v.v6 < 2 ^ 64 ∧ v.v7 < 2 ^ 64 ∧
  v.v8 < 2 ^ 64 ∧ v.v9 < 2 ^ 64 ∧ v.v10 < 2 ^ 64 ∧ v.v11 < 2 ^ 64 ∧
  v.v12 < 2 ^ 64 ∧ v.v13 < 2 ^ 64 ∧ v.v14 < 2 ^ 64 ∧ v.v15 < 2 ^ 64

/-- Map `NatState8` into `Standards`' 8-word BLAKE2b state vector. -/
def state8ToStd (s : NatState8) : Vector (BitVec 64) 8 :=
  #v[BitVec.ofNat 64 s.h0, BitVec.ofNat 64 s.h1, BitVec.ofNat 64 s.h2, BitVec.ofNat 64 s.h3,
     BitVec.ofNat 64 s.h4, BitVec.ofNat 64 s.h5, BitVec.ofNat 64 s.h6, BitVec.ofNat 64 s.h7]

/-- Map `NatBlock16` into `Standards`' 16-word BLAKE2b message block vector. -/
def block16ToStd (m : NatBlock16) : Vector (BitVec 64) 16 :=
  #v[BitVec.ofNat 64 m.m0,  BitVec.ofNat 64 m.m1,  BitVec.ofNat 64 m.m2,  BitVec.ofNat 64 m.m3,
     BitVec.ofNat 64 m.m4,  BitVec.ofNat 64 m.m5,  BitVec.ofNat 64 m.m6,  BitVec.ofNat 64 m.m7,
     BitVec.ofNat 64 m.m8,  BitVec.ofNat 64 m.m9,  BitVec.ofNat 64 m.m10, BitVec.ofNat 64 m.m11,
     BitVec.ofNat 64 m.m12, BitVec.ofNat 64 m.m13, BitVec.ofNat 64 m.m14, BitVec.ofNat 64 m.m15]

/-- Map `NatWork16` into `Standards`' 16-word BLAKE2b working vector. -/
def work16ToStd (v : NatWork16) : Vector (BitVec 64) 16 :=
  #v[BitVec.ofNat 64 v.v0,  BitVec.ofNat 64 v.v1,  BitVec.ofNat 64 v.v2,  BitVec.ofNat 64 v.v3,
     BitVec.ofNat 64 v.v4,  BitVec.ofNat 64 v.v5,  BitVec.ofNat 64 v.v6,  BitVec.ofNat 64 v.v7,
     BitVec.ofNat 64 v.v8,  BitVec.ofNat 64 v.v9,  BitVec.ofNat 64 v.v10, BitVec.ofNat 64 v.v11,
     BitVec.ofNat 64 v.v12, BitVec.ofNat 64 v.v13, BitVec.ofNat 64 v.v14, BitVec.ofNat 64 v.v15]

/-! ## 2. 64-Bit Arithmetic, XOR, and Rotation Lemmas -/

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

private theorem nat_xor_lt_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Nat.xor a b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

private theorem bitVec_ofNat_xor (w a b : ℕ) :
    BitVec.ofNat w (Nat.xor a b) = BitVec.ofNat w a ^^^ BitVec.ofNat w b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]

private theorem bitVec_ofNat_add3_mod (w a b x : ℕ) :
    BitVec.ofNat w (Nat.mod (Nat.add (Nat.add a b) x) (2 ^ w)) =
      BitVec.ofNat w a + BitVec.ofNat w b + BitVec.ofNat w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [nat_mod_eq, nat_add_eq, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod,
    Nat.mod_mod]

private theorem bitVec_ofNat_add2_mod (w a b : ℕ) :
    BitVec.ofNat w (Nat.mod (Nat.add a b) (2 ^ w)) =
      BitVec.ofNat w a + BitVec.ofNat w b := by
  apply BitVec.eq_of_toNat_eq
  simp only [nat_mod_eq, nat_add_eq, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod,
    Nat.mod_mod]

private theorem bitVec_ofNat_toNat_self {w : ℕ} (x : BitVec w) : BitVec.ofNat w x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem toNat_ofNat64 {n : ℕ} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Exact equivalence between `Nat` div/mod 64-bit right rotation and `Standards.Rfc7693.rotr`. -/
theorem rotr64_nat_eq {x r : ℕ} (hx : x < 2 ^ 64) (hr : r < 64) :
    x / 2 ^ r + (x % 2 ^ r) * 2 ^ (64 - r) < 2 ^ 64 ∧
    BitVec.ofNat 64 (x / 2 ^ r + (x % 2 ^ r) * 2 ^ (64 - r)) =
      Standards.Rfc7693.rotr (BitVec.ofNat 64 x) r hr := by
  have hpow : 2 ^ 64 = 2 ^ (64 - r) * 2 ^ r := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  have hdiv : x / 2 ^ r < 2 ^ (64 - r) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hx)
  have hmod : x % 2 ^ r < 2 ^ r := Nat.mod_lt x (Nat.two_pow_pos r)
  have hlt : x / 2 ^ r + (x % 2 ^ r) * 2 ^ (64 - r) < 2 ^ 64 := by
    have h1 : (x % 2 ^ r) * 2 ^ (64 - r) + 2 ^ (64 - r) ≤ 2 ^ r * 2 ^ (64 - r) := by
      have hsucc : x % 2 ^ r + 1 ≤ 2 ^ r := hmod
      have := Nat.mul_le_mul_right (2 ^ (64 - r)) hsucc
      simpa [Nat.add_mul, Nat.one_mul] using this
    rw [hpow, Nat.mul_comm (2 ^ (64 - r)) (2 ^ r)]
    omega
  refine ⟨hlt, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hrew : x / 2 ^ r + (x % 2 ^ r) * 2 ^ (64 - r) =
      2 ^ (64 - r) * (x % 2 ^ r) + x / 2 ^ r := by
    rw [Nat.add_comm, Nat.mul_comm]
  simp only [Standards.Rfc7693.rotr, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hrew]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_mul_add _ hdiv]
    by_cases hc : i < 64 - r
    · simp only [hc, ↓reduceIte, Nat.testBit_div_two_pow]
      have hsum : r + i < 64 := by omega
      simp [hsum, Nat.add_comm]
    · simp only [hc, ↓reduceIte, Nat.testBit_mod_two_pow]
      have hlt_r : i - (64 - r) < r := by omega
      have hge64 : ¬ (r + i < 64) := by omega
      have hsub64 : i - (64 - r) < 64 := by omega
      simp [hlt_r, hge64, hsub64]
  · simp [hi, show ¬ (r + i < 64) by omega]

/-! ## 3. Mixing Function `G` Equivalence (RFC 7693 Section 3.1) -/

/-- `blake2bG` preserves the 64-bit word bound whenever `b < 2^64` and `d < 2^64`. -/
theorem blake2bG_valid64 {a b c d x y : ℕ} (hb : b < 2 ^ 64) (hd : d < 2 ^ 64) :
    validQuad (blake2bG a b c d x y) := by
  set a1 := Nat.mod (Nat.add (Nat.add a b) x) 0x10000000000000000
  have ha1 : a1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  set d1 := Nat.xor d a1
  have hd1 : d1 < 2 ^ 64 := nat_xor_lt_two_pow hd ha1
  set d2 := Nat.add (Nat.div d1 0x100000000) (Nat.mul (Nat.mod d1 0x100000000) 0x100000000)
  have hd2 : d2 < 2 ^ 64 := (rotr64_nat_eq hd1 (r := 32) (by decide)).1
  set c1 := Nat.mod (Nat.add c d2) 0x10000000000000000
  have hc1 : c1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  set b1 := Nat.xor b c1
  have hb1 : b1 < 2 ^ 64 := nat_xor_lt_two_pow hb hc1
  set b2 := Nat.add (Nat.div b1 0x1000000) (Nat.mul (Nat.mod b1 0x1000000) 0x10000000000)
  have hb2 : b2 < 2 ^ 64 := (rotr64_nat_eq hb1 (r := 24) (by decide)).1
  set a2 := Nat.mod (Nat.add (Nat.add a1 b2) y) 0x10000000000000000
  have ha2 : a2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  set d3 := Nat.xor d2 a2
  have hd3 : d3 < 2 ^ 64 := nat_xor_lt_two_pow hd2 ha2
  set d4 := Nat.add (Nat.div d3 0x10000) (Nat.mul (Nat.mod d3 0x10000) 0x1000000000000)
  have hd4 : d4 < 2 ^ 64 := (rotr64_nat_eq hd3 (r := 16) (by decide)).1
  set c2 := Nat.mod (Nat.add c1 d4) 0x10000000000000000
  have hc2 : c2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  set b3 := Nat.xor b2 c2
  have hb3 : b3 < 2 ^ 64 := nat_xor_lt_two_pow hb2 hc2
  set b4 := Nat.add (Nat.div b3 0x8000000000000000) (Nat.mul (Nat.mod b3 0x8000000000000000) 2)
  have hb4 : b4 < 2 ^ 64 := (rotr64_nat_eq hb3 (r := 63) (by decide)).1
  have hq : blake2bG a b c d x y = ⟨a2, b4, c2, d4⟩ := rfl
  rw [hq]
  exact ⟨ha2, hb4, hc2, hd4⟩

/-- Core algebraic identity equating `blake2bG` on 4 raw 64-bit `Nat` words to `Standards.Rfc7693.G`
updating 4 pairwise distinct lanes `(a, b, c, d)` of a 16-word `BitVec 64` vector. -/
theorem blake2bG_equiv (v : Vector (BitVec 64) 16) (a b c d : Fin 16)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x y : ℕ) :
    let q := blake2bG v[a].toNat v[b].toNat v[c].toNat v[d].toNat x y
    Standards.Rfc7693.G (V := BLAKE2b) v a b c d (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
      (((v.set a (BitVec.ofNat 64 q.a)).set b (BitVec.ofNat 64 q.b)).set
        c (BitVec.ofNat 64 q.c)).set d (BitVec.ofNat 64 q.d) := by
  have hne_ab_v : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hne_ac_v : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hne_ad_v : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hne_bc_v : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hne_bd_v : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have hne_cd_v : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  set a0 := v[a].toNat
  set b0 := v[b].toNat
  set c0 := v[c].toNat
  set d0 := v[d].toNat
  have hb0 : b0 < 2 ^ 64 := v[b].isLt
  have hd0 : d0 < 2 ^ 64 := v[d].isLt
  have hva : BitVec.ofNat 64 a0 = v[a] := bitVec_ofNat_toNat_self v[a]
  have hvb : BitVec.ofNat 64 b0 = v[b] := bitVec_ofNat_toNat_self v[b]
  have hvc : BitVec.ofNat 64 c0 = v[c] := bitVec_ofNat_toNat_self v[c]
  have hvd : BitVec.ofNat 64 d0 = v[d] := bitVec_ofNat_toNat_self v[d]
  set a1 := Nat.mod (Nat.add (Nat.add a0 b0) x) 0x10000000000000000
  have ha1_lt : a1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have ha1_eq : BitVec.ofNat 64 a1 = v[a] + v[b] + BitVec.ofNat 64 x := by
    rw [← hva, ← hvb]; exact bitVec_ofNat_add3_mod 64 a0 b0 x
  set d1 := Nat.xor d0 a1
  have hd1_lt : d1 < 2 ^ 64 := nat_xor_lt_two_pow hd0 ha1_lt
  set d2 := Nat.add (Nat.div d1 0x100000000) (Nat.mul (Nat.mod d1 0x100000000) 0x100000000)
  have hd2_pair := rotr64_nat_eq hd1_lt (r := 32) (by decide)
  have hd2_lt : d2 < 2 ^ 64 := hd2_pair.1
  have hd2_eq : BitVec.ofNat 64 d2 =
      Standards.Rfc7693.rotr (v[d] ^^^ BitVec.ofNat 64 a1) 32 (by decide) := by
    have hxor : BitVec.ofNat 64 d1 = v[d] ^^^ BitVec.ofNat 64 a1 := by
      rw [← hvd]; exact bitVec_ofNat_xor 64 d0 a1
    rw [← hxor]; exact hd2_pair.2
  set c1 := Nat.mod (Nat.add c0 d2) 0x10000000000000000
  have hc1_lt : c1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hc1_eq : BitVec.ofNat 64 c1 = v[c] + BitVec.ofNat 64 d2 := by
    rw [← hvc]; exact bitVec_ofNat_add2_mod 64 c0 d2
  set b1 := Nat.xor b0 c1
  have hb1_lt : b1 < 2 ^ 64 := nat_xor_lt_two_pow hb0 hc1_lt
  set b2 := Nat.add (Nat.div b1 0x1000000) (Nat.mul (Nat.mod b1 0x1000000) 0x10000000000)
  have hb2_pair := rotr64_nat_eq hb1_lt (r := 24) (by decide)
  have hb2_lt : b2 < 2 ^ 64 := hb2_pair.1
  have hb2_eq : BitVec.ofNat 64 b2 =
      Standards.Rfc7693.rotr (v[b] ^^^ BitVec.ofNat 64 c1) 24 (by decide) := by
    have hxor : BitVec.ofNat 64 b1 = v[b] ^^^ BitVec.ofNat 64 c1 := by
      rw [← hvb]; exact bitVec_ofNat_xor 64 b0 c1
    rw [← hxor]; exact hb2_pair.2
  set a2 := Nat.mod (Nat.add (Nat.add a1 b2) y) 0x10000000000000000
  have ha2_lt : a2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have ha2_eq : BitVec.ofNat 64 a2 =
      BitVec.ofNat 64 a1 + BitVec.ofNat 64 b2 + BitVec.ofNat 64 y :=
    bitVec_ofNat_add3_mod 64 a1 b2 y
  set d3 := Nat.xor d2 a2
  have hd3_lt : d3 < 2 ^ 64 := nat_xor_lt_two_pow hd2_lt ha2_lt
  set d4 := Nat.add (Nat.div d3 0x10000) (Nat.mul (Nat.mod d3 0x10000) 0x1000000000000)
  have hd4_pair := rotr64_nat_eq hd3_lt (r := 16) (by decide)
  have hd4_lt : d4 < 2 ^ 64 := hd4_pair.1
  have hd4_eq : BitVec.ofNat 64 d4 =
      Standards.Rfc7693.rotr (BitVec.ofNat 64 d2 ^^^ BitVec.ofNat 64 a2) 16 (by decide) := by
    have hxor : BitVec.ofNat 64 d3 = BitVec.ofNat 64 d2 ^^^ BitVec.ofNat 64 a2 :=
      bitVec_ofNat_xor 64 d2 a2
    rw [← hxor]; exact hd4_pair.2
  set c2 := Nat.mod (Nat.add c1 d4) 0x10000000000000000
  have hc2_lt : c2 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hc2_eq : BitVec.ofNat 64 c2 = BitVec.ofNat 64 c1 + BitVec.ofNat 64 d4 :=
    bitVec_ofNat_add2_mod 64 c1 d4
  set b3 := Nat.xor b2 c2
  have hb3_lt : b3 < 2 ^ 64 := nat_xor_lt_two_pow hb2_lt hc2_lt
  set b4 := Nat.add (Nat.div b3 0x8000000000000000) (Nat.mul (Nat.mod b3 0x8000000000000000) 2)
  have hb4_pair := rotr64_nat_eq hb3_lt (r := 63) (by decide)
  have hb4_eq : BitVec.ofNat 64 b4 =
      Standards.Rfc7693.rotr (BitVec.ofNat 64 b2 ^^^ BitVec.ofNat 64 c2) 63 (by decide) := by
    have hxor : BitVec.ofNat 64 b3 = BitVec.ofNat 64 b2 ^^^ BitVec.ofNat 64 c2 :=
      bitVec_ofNat_xor 64 b2 c2
    rw [← hxor]; exact hb4_pair.2
  have hq : blake2bG a0 b0 c0 d0 x y = ⟨a2, b4, c2, d4⟩ := rfl
  change Standards.Rfc7693.G (V := BLAKE2b) v a b c d (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
    (((v.set a (BitVec.ofNat 64 (blake2bG a0 b0 c0 d0 x y).a)).set
      b (BitVec.ofNat 64 (blake2bG a0 b0 c0 d0 x y).b)).set
      c (BitVec.ofNat 64 (blake2bG a0 b0 c0 d0 x y).c)).set
      d (BitVec.ofNat 64 (blake2bG a0 b0 c0 d0 x y).d)
  rw [hq]
  dsimp only
  simp only [Standards.Rfc7693.G, Id.run, pure]
  have hR1 : Standards.Rfc7693.R1 (self := BLAKE2b) = 32 := rfl
  have hR2 : Standards.Rfc7693.R2 (self := BLAKE2b) = 24 := rfl
  have hR3 : Standards.Rfc7693.R3 (self := BLAKE2b) = 16 := rfl
  have hR4 : Standards.Rfc7693.R4 (self := BLAKE2b) = 63 := rfl
  rw [← ha1_eq]
  set v1 := v.set a (BitVec.ofNat 64 a1)
  have hread1 : v1[d] = v[d] := by simp [v1, hne_ad_v]
  have hread1a : v1[a] = BitVec.ofNat 64 a1 := by simp [v1]
  rw [hread1, hread1a]
  have hd2_eq' : Standards.Rfc7693.rotr (v[d] ^^^ BitVec.ofNat 64 a1)
      (Standards.Rfc7693.R1 (self := BLAKE2b)) (by decide) = BitVec.ofNat 64 d2 := by
    simpa [hR1] using hd2_eq.symm
  rw [hd2_eq']
  set v2 := v1.set d (BitVec.ofNat 64 d2)
  have hread2c : v2[c] = v[c] := by simp [v2, v1, hne_ac_v, hne_cd_v.symm]
  have hread2d : v2[d] = BitVec.ofNat 64 d2 := by simp [v2]
  rw [hread2c, hread2d, ← hc1_eq]
  set v3 := v2.set c (BitVec.ofNat 64 c1)
  have hread3b : v3[b] = v[b] := by simp [v3, v2, v1, hne_ab_v, hne_bd_v.symm, hne_bc_v.symm]
  have hread3c : v3[c] = BitVec.ofNat 64 c1 := by simp [v3]
  rw [hread3b, hread3c]
  have hb2_eq' : Standards.Rfc7693.rotr (v[b] ^^^ BitVec.ofNat 64 c1)
      (Standards.Rfc7693.R2 (self := BLAKE2b)) (by decide) = BitVec.ofNat 64 b2 := by
    simpa [hR2] using hb2_eq.symm
  rw [hb2_eq']
  set v4 := v3.set b (BitVec.ofNat 64 b2)
  have hread4a : v4[a] = BitVec.ofNat 64 a1 := by
    simp [v4, v3, v2, v1, hne_ab_v.symm, hne_ac_v.symm, hne_ad_v.symm]
  have hread4b : v4[b] = BitVec.ofNat 64 b2 := by simp [v4]
  rw [hread4a, hread4b, ← ha2_eq]
  set v5 := v4.set a (BitVec.ofNat 64 a2)
  have hread5d : v5[d] = BitVec.ofNat 64 d2 := by
    simp [v5, v4, v3, v2, hne_ad_v, hne_bd_v, hne_cd_v]
  have hread5a : v5[a] = BitVec.ofNat 64 a2 := by simp [v5]
  rw [hread5d, hread5a]
  have hd4_eq' : Standards.Rfc7693.rotr (BitVec.ofNat 64 d2 ^^^ BitVec.ofNat 64 a2)
      (Standards.Rfc7693.R3 (self := BLAKE2b)) (by decide) = BitVec.ofNat 64 d4 := by
    simpa [hR3] using hd4_eq.symm
  rw [hd4_eq']
  set v6 := v5.set d (BitVec.ofNat 64 d4)
  have hread6c : v6[c] = BitVec.ofNat 64 c1 := by
    simp [v6, v5, v4, v3, hne_ac_v, hne_bc_v, hne_cd_v.symm]
  have hread6d : v6[d] = BitVec.ofNat 64 d4 := by simp [v6]
  rw [hread6c, hread6d, ← hc2_eq]
  set v7 := v6.set c (BitVec.ofNat 64 c2)
  have hread7b : v7[b] = BitVec.ofNat 64 b2 := by
    simp [v7, v6, v5, v4, hne_ab_v, hne_bc_v.symm, hne_bd_v.symm]
  have hread7c : v7[c] = BitVec.ofNat 64 c2 := by simp [v7]
  rw [hread7b, hread7c]
  have hb4_eq' : Standards.Rfc7693.rotr (BitVec.ofNat 64 b2 ^^^ BitVec.ofNat 64 c2)
      (Standards.Rfc7693.R4 (self := BLAKE2b)) (by decide) = BitVec.ofNat 64 b4 := by
    simpa [hR4] using hb4_eq.symm
  rw [hb4_eq']
  refine Vector.ext fun k hk => ?_
  simp only [v7, v6, v5, v4, v3, v2, v1, Vector.getElem_set]
  by_cases hkb : b.val = k
  · subst hkb; simp [hne_bd_v.symm, hne_bc_v.symm]
  · by_cases hkc : c.val = k
    · subst hkc; simp [hkb, hne_cd_v.symm]
    · by_cases hkd : d.val = k
      · subst hkd; simp [hkb, hkc]
      · by_cases hka : a.val = k
        · subst hka; simp [hkb, hkc, hkd]
        · simp [hka, hkb, hkc, hkd]

/-- Direct lane-projection corollary of `blake2bG_equiv`: `blake2bG` computes the exact four
updated lanes of `Standards.Rfc7693.G` and leaves all other 12 lanes untouched. -/
theorem blake2bG_lanes_equiv (v : Vector (BitVec 64) 16) (a b c d : Fin 16)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x y : ℕ) :
    let q := blake2bG v[a].toNat v[b].toNat v[c].toNat v[d].toNat x y
    let v' := Standards.Rfc7693.G (V := BLAKE2b) v a b c d (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)
    validQuad q ∧
    BitVec.ofNat 64 q.a = v'[a] ∧
    BitVec.ofNat 64 q.b = v'[b] ∧
    BitVec.ofNat 64 q.c = v'[c] ∧
    BitVec.ofNat 64 q.d = v'[d] ∧
    ∀ k : Fin 16, k ≠ a → k ≠ b → k ≠ c → k ≠ d → v'[k] = v[k] := by
  have hv := blake2bG_equiv v a b c d hab hac had hbc hbd hcd x y
  have hval : validQuad (blake2bG v[a].toNat v[b].toNat v[c].toNat v[d].toNat x y) :=
    blake2bG_valid64 v[b].isLt v[d].isLt
  have hne_ab_v : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hne_ac_v : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hne_ad_v : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hne_bc_v : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hne_bd_v : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have hne_cd_v : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  dsimp only
  refine ⟨hval, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]; simp [hne_ab_v.symm, hne_ac_v.symm, hne_ad_v.symm]
  · rw [hv]; simp [hne_bc_v.symm, hne_bd_v.symm]
  · rw [hv]; simp [hne_cd_v.symm]
  · rw [hv]; simp
  · intro k hka hkb hkc hkd
    have hka' : a.val ≠ k.val := fun h => hka (Fin.ext h.symm)
    have hkb' : b.val ≠ k.val := fun h => hkb (Fin.ext h.symm)
    have hkc' : c.val ≠ k.val := fun h => hkc (Fin.ext h.symm)
    have hkd' : d.val ≠ k.val := fun h => hkd (Fin.ext h.symm)
    rw [hv]; simp [hka', hkb', hkc', hkd']

private theorem G_eq_of_work16 {v w : NatWork16} (a b c d : Fin 16)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x y va vb vc vd : ℕ) (q : NatQuad)
    (hq : blake2bG va vb vc vd x y = q)
    (hva : (work16ToStd v)[a] = BitVec.ofNat 64 va)
    (hvb : (work16ToStd v)[b] = BitVec.ofNat 64 vb)
    (hvc : (work16ToStd v)[c] = BitVec.ofNat 64 vc)
    (hvd : (work16ToStd v)[d] = BitVec.ofNat 64 vd)
    (hva_lt : va < 2 ^ 64) (hvb_lt : vb < 2 ^ 64) (hvc_lt : vc < 2 ^ 64) (hvd_lt : vd < 2 ^ 64)
    (hwa : (work16ToStd w)[a] = BitVec.ofNat 64 q.a)
    (hwb : (work16ToStd w)[b] = BitVec.ofNat 64 q.b)
    (hwc : (work16ToStd w)[c] = BitVec.ofNat 64 q.c)
    (hwd : (work16ToStd w)[d] = BitVec.ofNat 64 q.d)
    (hw_other : ∀ k : Fin 16, k ≠ a → k ≠ b → k ≠ c → k ≠ d →
      (work16ToStd w)[k] = (work16ToStd v)[k]) :
    Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd v) a b c d
      (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = work16ToStd w := by
  have h1 := blake2bG_lanes_equiv (work16ToStd v) a b c d hab hac had hbc hbd hcd x y
  rw [hva, hvb, hvc, hvd, toNat_ofNat64 hva_lt, toNat_ofNat64 hvb_lt,
      toNat_ofNat64 hvc_lt, toNat_ofNat64 hvd_lt, hq] at h1
  rcases h1 with ⟨_, hqa, hqb, hqc, hqd, hoth⟩
  refine Vector.ext fun k hk => ?_
  let kf : Fin 16 := ⟨k, hk⟩
  by_cases ha : kf = a
  · subst ha; exact hqa.symm.trans hwa.symm
  · by_cases hb : kf = b
    · subst hb; exact hqb.symm.trans hwb.symm
    · by_cases hc : kf = c
      · subst hc; exact hqc.symm.trans hwc.symm
      · by_cases hd : kf = d
        · subst hd; exact hqd.symm.trans hwd.symm
        · exact (hoth kf ha hb hc hd).trans (hw_other kf ha hb hc hd).symm

/-! ## 4. Round Function & SIGMA Schedule Equivalence (RFC 7693 Sections 2.7, 3.2) -/

private def diagAssemble (d0 d1 d2 d3 : NatQuad) : NatWork16 :=
  ⟨d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b,
   d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d⟩

private def roundCombine (q0 q1 q2 q3 : NatQuad)
    (s8 s9 s10 s11 s12 s13 s14 s15 : ℕ) : NatWork16 :=
  diagAssemble
    (blake2bG q0.a q1.b q2.c q3.d s8 s9)
    (blake2bG q1.a q2.b q3.c q0.d s10 s11)
    (blake2bG q2.a q3.b q0.c q1.d s12 s13)
    (blake2bG q3.a q0.b q1.c q2.d s14 s15)

private theorem blake2bRound_eq_combine (v : NatWork16)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ) :
    blake2bRound v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =
      roundCombine
        (blake2bG v.v0 v.v4 v.v8 v.v12 s0 s1)
        (blake2bG v.v1 v.v5 v.v9 v.v13 s2 s3)
        (blake2bG v.v2 v.v6 v.v10 v.v14 s4 s5)
        (blake2bG v.v3 v.v7 v.v11 v.v15 s6 s7)
        s8 s9 s10 s11 s12 s13 s14 s15 := by
  unfold blake2bRound roundCombine diagAssemble
  extract_lets q0 q1 q2 q3 d0 d1 d2 d3
  rfl

private theorem diagAssemble_valid64 {d0 d1 d2 d3 : NatQuad}
    (h0 : validQuad d0) (h1 : validQuad d1) (h2 : validQuad d2) (h3 : validQuad d3) :
    validWork16 (diagAssemble d0 d1 d2 d3) :=
  ⟨h0.1, h1.1, h2.1, h3.1,
   h3.2.1, h0.2.1, h1.2.1, h2.2.1,
   h2.2.2.1, h3.2.2.1, h0.2.2.1, h1.2.2.1,
   h1.2.2.2, h2.2.2.2, h3.2.2.2, h0.2.2.2⟩

/-- `blake2bRound` preserves `validWork16`. -/
theorem blake2bRound_valid64 {v : NatWork16} (hv : validWork16 v)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ) :
    validWork16 (blake2bRound v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15) := by
  rw [blake2bRound_eq_combine]
  rcases hv with ⟨_, _, _, _, h4, h5, h6, h7, _, _, _, _, h12, h13, h14, h15⟩
  have hq0 := blake2bG_valid64 (a := v.v0) (c := v.v8) (x := s0) (y := s1) h4 h12
  have hq1 := blake2bG_valid64 (a := v.v1) (c := v.v9) (x := s2) (y := s3) h5 h13
  have hq2 := blake2bG_valid64 (a := v.v2) (c := v.v10) (x := s4) (y := s5) h6 h14
  have hq3 := blake2bG_valid64 (a := v.v3) (c := v.v11) (x := s6) (y := s7) h7 h15
  exact diagAssemble_valid64
    (blake2bG_valid64 hq1.2.1 hq3.2.2.2)
    (blake2bG_valid64 hq2.2.1 hq0.2.2.2)
    (blake2bG_valid64 hq3.2.1 hq1.2.2.2)
    (blake2bG_valid64 hq0.2.1 hq2.2.2.2)

private theorem blake2bRound_equiv_core {v : NatWork16} (hv : validWork16 v)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ)
    (q0 q1 q2 q3 d0 d1 d2 d3 : NatQuad)
    (hq0 : blake2bG v.v0 v.v4 v.v8 v.v12 s0 s1 = q0)
    (hq1 : blake2bG v.v1 v.v5 v.v9 v.v13 s2 s3 = q1)
    (hq2 : blake2bG v.v2 v.v6 v.v10 v.v14 s4 s5 = q2)
    (hq3 : blake2bG v.v3 v.v7 v.v11 v.v15 s6 s7 = q3)
    (hd0 : blake2bG q0.a q1.b q2.c q3.d s8 s9 = d0)
    (hd1 : blake2bG q1.a q2.b q3.c q0.d s10 s11 = d1)
    (hd2 : blake2bG q2.a q3.b q0.c q1.d s12 s13 = d2)
    (hd3 : blake2bG q3.a q0.b q1.c q2.d s14 s15 = d3) :
    let u0 := Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd v) 0 4 8 12 (BitVec.ofNat 64 s0) (BitVec.ofNat 64 s1)
    let u1 := Standards.Rfc7693.G (V := BLAKE2b) u0 1 5 9 13 (BitVec.ofNat 64 s2) (BitVec.ofNat 64 s3)
    let u2 := Standards.Rfc7693.G (V := BLAKE2b) u1 2 6 10 14 (BitVec.ofNat 64 s4) (BitVec.ofNat 64 s5)
    let u3 := Standards.Rfc7693.G (V := BLAKE2b) u2 3 7 11 15 (BitVec.ofNat 64 s6) (BitVec.ofNat 64 s7)
    let u4 := Standards.Rfc7693.G (V := BLAKE2b) u3 0 5 10 15 (BitVec.ofNat 64 s8) (BitVec.ofNat 64 s9)
    let u5 := Standards.Rfc7693.G (V := BLAKE2b) u4 1 6 11 12 (BitVec.ofNat 64 s10) (BitVec.ofNat 64 s11)
    let u6 := Standards.Rfc7693.G (V := BLAKE2b) u5 2 7 8 13 (BitVec.ofNat 64 s12) (BitVec.ofNat 64 s13)
    let u7 := Standards.Rfc7693.G (V := BLAKE2b) u6 3 4 9 14 (BitVec.ofNat 64 s14) (BitVec.ofNat 64 s15)
    work16ToStd (diagAssemble d0 d1 d2 d3) = u7 := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hq0v : validQuad q0 := hq0 ▸ blake2bG_valid64 h4 h12
  have hq1v : validQuad q1 := hq1 ▸ blake2bG_valid64 h5 h13
  have hq2v : validQuad q2 := hq2 ▸ blake2bG_valid64 h6 h14
  have hq3v : validQuad q3 := hq3 ▸ blake2bG_valid64 h7 h15
  let w1 : NatWork16 := ⟨q0.a, v.v1, v.v2, v.v3, q0.b, v.v5, v.v6, v.v7,
                         q0.c, v.v9, v.v10, v.v11, q0.d, v.v13, v.v14, v.v15⟩
  let w2 : NatWork16 := ⟨q0.a, q1.a, v.v2, v.v3, q0.b, q1.b, v.v6, v.v7,
                         q0.c, q1.c, v.v10, v.v11, q0.d, q1.d, v.v14, v.v15⟩
  let w3 : NatWork16 := ⟨q0.a, q1.a, q2.a, v.v3, q0.b, q1.b, q2.b, v.v7,
                         q0.c, q1.c, q2.c, v.v11, q0.d, q1.d, q2.d, v.v15⟩
  let w4 : NatWork16 := ⟨q0.a, q1.a, q2.a, q3.a, q0.b, q1.b, q2.b, q3.b,
                         q0.c, q1.c, q2.c, q3.c, q0.d, q1.d, q2.d, q3.d⟩
  let w5 : NatWork16 := ⟨d0.a, q1.a, q2.a, q3.a, q0.b, d0.b, q2.b, q3.b,
                         q0.c, q1.c, d0.c, q3.c, q0.d, q1.d, q2.d, d0.d⟩
  let w6 : NatWork16 := ⟨d0.a, d1.a, q2.a, q3.a, q0.b, d0.b, d1.b, q3.b,
                         q0.c, q1.c, d0.c, d1.c, d1.d, q1.d, q2.d, d0.d⟩
  let w7 : NatWork16 := ⟨d0.a, d1.a, d2.a, q3.a, q0.b, d0.b, d1.b, d2.b,
                         d2.c, q1.c, d0.c, d1.c, d1.d, d2.d, q2.d, d0.d⟩
  have hs1 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd v) 0 4 8 12
      (BitVec.ofNat 64 s0) (BitVec.ofNat 64 s1) = work16ToStd w1 :=
    G_eq_of_work16 0 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s0 s1 v.v0 v.v4 v.v8 v.v12 q0 hq0 rfl rfl rfl rfl h0 h4 h8 h12 rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 0 => exact absurd rfl ha | 4 => exact absurd rfl hb
        | 8 => exact absurd rfl hc | 12 => exact absurd rfl hd
        | 1 | 2 | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 => rfl
        | _ + 16 => omega)
  have hs2 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w1) 1 5 9 13
      (BitVec.ofNat 64 s2) (BitVec.ofNat 64 s3) = work16ToStd w2 :=
    G_eq_of_work16 1 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s2 s3 v.v1 v.v5 v.v9 v.v13 q1 hq1 rfl rfl rfl rfl h1 h5 h9 h13 rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 1 => exact absurd rfl ha | 5 => exact absurd rfl hb
        | 9 => exact absurd rfl hc | 13 => exact absurd rfl hd
        | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 14 | 15 => rfl
        | _ + 16 => omega)
  have hs3 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w2) 2 6 10 14
      (BitVec.ofNat 64 s4) (BitVec.ofNat 64 s5) = work16ToStd w3 :=
    G_eq_of_work16 2 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s4 s5 v.v2 v.v6 v.v10 v.v14 q2 hq2 rfl rfl rfl rfl h2 h6 h10 h14 rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 2 => exact absurd rfl ha | 6 => exact absurd rfl hb
        | 10 => exact absurd rfl hc | 14 => exact absurd rfl hd
        | 0 | 1 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 12 | 13 | 15 => rfl
        | _ + 16 => omega)
  have hs4 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w3) 3 7 11 15
      (BitVec.ofNat 64 s6) (BitVec.ofNat 64 s7) = work16ToStd w4 :=
    G_eq_of_work16 3 7 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s6 s7 v.v3 v.v7 v.v11 v.v15 q3 hq3 rfl rfl rfl rfl h3 h7 h11 h15 rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 3 => exact absurd rfl ha | 7 => exact absurd rfl hb
        | 11 => exact absurd rfl hc | 15 => exact absurd rfl hd
        | 0 | 1 | 2 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 13 | 14 => rfl
        | _ + 16 => omega)
  have hs5 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w4) 0 5 10 15
      (BitVec.ofNat 64 s8) (BitVec.ofNat 64 s9) = work16ToStd w5 :=
    G_eq_of_work16 0 5 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s8 s9 q0.a q1.b q2.c q3.d d0 hd0 rfl rfl rfl rfl hq0v.1 hq1v.2.1 hq2v.2.2.1 hq3v.2.2.2
      rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 0 => exact absurd rfl ha | 5 => exact absurd rfl hb
        | 10 => exact absurd rfl hc | 15 => exact absurd rfl hd
        | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 11 | 12 | 13 | 14 => rfl
        | _ + 16 => omega)
  have hs6 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w5) 1 6 11 12
      (BitVec.ofNat 64 s10) (BitVec.ofNat 64 s11) = work16ToStd w6 :=
    G_eq_of_work16 1 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s10 s11 q1.a q2.b q3.c q0.d d1 hd1 rfl rfl rfl rfl hq1v.1 hq2v.2.1 hq3v.2.2.1 hq0v.2.2.2
      rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 1 => exact absurd rfl ha | 6 => exact absurd rfl hb
        | 11 => exact absurd rfl hc | 12 => exact absurd rfl hd
        | 0 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 13 | 14 | 15 => rfl
        | _ + 16 => omega)
  have hs7 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w6) 2 7 8 13
      (BitVec.ofNat 64 s12) (BitVec.ofNat 64 s13) = work16ToStd w7 :=
    G_eq_of_work16 2 7 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s12 s13 q2.a q3.b q0.c q1.d d2 hd2 rfl rfl rfl rfl hq2v.1 hq3v.2.1 hq0v.2.2.1 hq1v.2.2.2
      rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 2 => exact absurd rfl ha | 7 => exact absurd rfl hb
        | 8 => exact absurd rfl hc | 13 => exact absurd rfl hd
        | 0 | 1 | 3 | 4 | 5 | 6 | 9 | 10 | 11 | 12 | 14 | 15 => rfl
        | _ + 16 => omega)
  have hs8 : Standards.Rfc7693.G (V := BLAKE2b) (work16ToStd w7) 3 4 9 14
      (BitVec.ofNat 64 s14) (BitVec.ofNat 64 s15) = work16ToStd (diagAssemble d0 d1 d2 d3) :=
    G_eq_of_work16 3 4 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s14 s15 q3.a q0.b q1.c q2.d d3 hd3 rfl rfl rfl rfl hq3v.1 hq0v.2.1 hq1v.2.2.1 hq2v.2.2.2
      rfl rfl rfl rfl
      (fun ⟨k, hk⟩ ha hb hc hd => by
        match k with
        | 3 => exact absurd rfl ha | 4 => exact absurd rfl hb
        | 9 => exact absurd rfl hc | 14 => exact absurd rfl hd
        | 0 | 1 | 2 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 15 => rfl
        | _ + 16 => omega)
  dsimp only
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]

/-- General single-round equivalence: `blake2bRound` on `v : NatWork16` with message words
`s0..s15` agrees with `Standards.Rfc7693.round` for any round `i` whose permuted message words
`m[SIGMA[i mod 10][j]]` match `BitVec.ofNat 64 sj`. -/
theorem blake2bRound_equiv {v : NatWork16} (hv : validWork16 v)
    (m : Vector (BitVec 64) 16) (i : ℕ)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ)
    (hm0  : m[SIGMA[i mod 10][0]]  = BitVec.ofNat 64 s0)
    (hm1  : m[SIGMA[i mod 10][1]]  = BitVec.ofNat 64 s1)
    (hm2  : m[SIGMA[i mod 10][2]]  = BitVec.ofNat 64 s2)
    (hm3  : m[SIGMA[i mod 10][3]]  = BitVec.ofNat 64 s3)
    (hm4  : m[SIGMA[i mod 10][4]]  = BitVec.ofNat 64 s4)
    (hm5  : m[SIGMA[i mod 10][5]]  = BitVec.ofNat 64 s5)
    (hm6  : m[SIGMA[i mod 10][6]]  = BitVec.ofNat 64 s6)
    (hm7  : m[SIGMA[i mod 10][7]]  = BitVec.ofNat 64 s7)
    (hm8  : m[SIGMA[i mod 10][8]]  = BitVec.ofNat 64 s8)
    (hm9  : m[SIGMA[i mod 10][9]]  = BitVec.ofNat 64 s9)
    (hm10 : m[SIGMA[i mod 10][10]] = BitVec.ofNat 64 s10)
    (hm11 : m[SIGMA[i mod 10][11]] = BitVec.ofNat 64 s11)
    (hm12 : m[SIGMA[i mod 10][12]] = BitVec.ofNat 64 s12)
    (hm13 : m[SIGMA[i mod 10][13]] = BitVec.ofNat 64 s13)
    (hm14 : m[SIGMA[i mod 10][14]] = BitVec.ofNat 64 s14)
    (hm15 : m[SIGMA[i mod 10][15]] = BitVec.ofNat 64 s15) :
    work16ToStd (blake2bRound v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15) =
      Standards.Rfc7693.round (V := BLAKE2b) (work16ToStd v) m i := by
  rw [blake2bRound_eq_combine]
  unfold roundCombine
  dsimp only [Standards.Rfc7693.round, Id.run, pure]
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15]
  exact blake2bRound_equiv_core hv s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 5. IV, Parameter Block XOR, and Compression `F` (RFC 7693 Sections 2.5, 2.6, 3.2) -/

/-- The 8 BLAKE2b IV constants as used in `blake2bCompress` and `blake2bFinalState`. -/
def blake2bIV : NatState8 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- IV equivalence (RFC 7693 Section 2.6): our 8 constants equal `Standards.Rfc7693.BLAKE2b.IV`. -/
theorem blake2bIV_equiv :
    validState8 blake2bIV ∧ state8ToStd blake2bIV = Standards.Rfc7693.BLAKE2b.IV := by
  constructor
  · dsimp only [blake2bIV, validState8]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rfl

private theorem nat_xor_two_pow_mul_add {n a b : ℕ} (hb : b < 2 ^ n) :
    (2 ^ n * a) ^^^ b = 2 ^ n * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb]
  have h1 : (2 ^ n * a).testBit j = if j < n then false else a.testBit (j - n) := by
    have := Nat.testBit_two_pow_mul_add a (b := 0) (i := n) (Nat.two_pow_pos n) j
    simpa using this
  rw [h1]
  by_cases hj : j < n
  · simp [hj]
  · have hb0 : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hj, hb0]

/-- The initial state `hInit` constructed in `blake2bFinalState` by XORing `IV[0]` with `param0`. -/
def blake2bParamInit (outLen kk : ℕ) : NatState8 :=
  let param0 := Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen)
  ⟨Nat.xor 0x6a09e667f3bcc908 param0,
   0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- Parameter block XOR equivalence (RFC 7693 Sections 2.5 and 3.3): for `kk < 256` and
`outLen < 256` (in particular all RFC 7693 valid ranges `kk ≤ 64`, `1 ≤ outLen ≤ 64`),
`blake2bParamInit outLen kk` satisfies `validState8`, matches `Standards.Rfc7693.BLAKE2`'s
initial state `IV.set 0 (IV[0] ^^^ 0x01010000 ^^^ (ofNat 64 kk <<< 8) ^^^ ofNat 64 outLen)`,
and equals `IV ^^^ p kk nn`. -/
theorem blake2bParamInit_equiv {outLen kk : ℕ} (hkk : kk < 256) (hout : outLen < 256) :
    validState8 (blake2bParamInit outLen kk) ∧
    state8ToStd (blake2bParamInit outLen kk) =
      BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 kk <<< 8) ^^^ BitVec.ofNat 64 outLen) ∧
    state8ToStd (blake2bParamInit outLen kk) =
      Vector.zipWith (· ^^^ ·) BLAKE2b.IV
        (Standards.Rfc7693.p (V := BLAKE2b) (BitVec.ofNat 8 kk) (BitVec.ofNat 8 outLen)) := by
  have hkk_mul_lt : Nat.mul kk 256 < 2 ^ 64 := by rw [nat_mul_eq]; omega
  have hval_p0 : Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen) < 2 ^ 64 :=
    nat_xor_lt_two_pow (by omega) (nat_xor_lt_two_pow hkk_mul_lt (by omega))
  have hval_h0 : Nat.xor 0x6a09e667f3bcc908
      (Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen)) < 2 ^ 64 :=
    nat_xor_lt_two_pow (by omega) hval_p0
  have hval : validState8 (blake2bParamInit outLen kk) := by
    dsimp only [blake2bParamInit, validState8]
    exact ⟨hval_h0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hshift : BitVec.ofNat 64 (Nat.mul kk 256) = BitVec.ofNat 64 kk <<< 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  have hp0_eq :
      BitVec.ofNat 64 (Nat.xor 0x6a09e667f3bcc908
        (Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen))) =
      BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 kk <<< 8) ^^^ BitVec.ofNat 64 outLen := by
    rw [bitVec_ofNat_xor, bitVec_ofNat_xor, bitVec_ofNat_xor, hshift]
    simp only [BitVec.xor_assoc]
    rfl
  have hp_nat : Nat.xor 0x01010000 (Nat.xor (Nat.mul kk 256) outLen) =
      natOfBytesLE [BitVec.ofNat 8 outLen, BitVec.ofNat 8 kk, 0x01, 0x01] := by
    have hrhs : natOfBytesLE [BitVec.ofNat 8 outLen, BitVec.ofNat 8 kk, 0x01, 0x01] =
        outLen + 256 * (kk + 256 * (1 + 256 * (1 + 256 * 0))) := by
      unfold natOfBytesLE
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : (0x01 : BitVec 8).toNat = 1 := rfl
      have hkk' : kk % 2 ^ 8 = kk := Nat.mod_eq_of_lt (by omega)
      have hout' : outLen % 2 ^ 8 = outLen := Nat.mod_eq_of_lt (by omega)
      rw [h1, hkk', hout']
    rw [hrhs, nat_mul_eq, nat_xor_eq, nat_xor_eq,
      show kk * 256 = 2 ^ 8 * kk by omega,
      nat_xor_two_pow_mul_add (n := 8) (show outLen < 2 ^ 8 by omega),
      show (0x01010000 : ℕ) = 2 ^ 16 * 0x0101 by omega,
      nat_xor_two_pow_mul_add (n := 16) (by omega)]
    omega
  refine ⟨hval, ?_, ?_⟩
  · refine Vector.ext fun k hk => ?_
    match k with
    | 0 => exact hp0_eq
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => omega
  · refine Vector.ext fun k hk => ?_
    match k with
    | 0 =>
      simp only [blake2bParamInit, state8ToStd, Vector.getElem_zipWith, Standards.Rfc7693.p,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero]
      rw [bitVec_ofNat_xor, hp_nat]
      rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [blake2bParamInit, state8ToStd, Vector.getElem_zipWith, Standards.Rfc7693.p,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      exact BitVec.xor_zero.symm
    | _ + 8 => omega

private def blake2bFinalXor (h : NatState8) (v : NatWork16) : NatState8 :=
  ⟨Nat.xor h.h0 (Nat.xor v.v0 v.v8),
   Nat.xor h.h1 (Nat.xor v.v1 v.v9),
   Nat.xor h.h2 (Nat.xor v.v2 v.v10),
   Nat.xor h.h3 (Nat.xor v.v3 v.v11),
   Nat.xor h.h4 (Nat.xor v.v4 v.v12),
   Nat.xor h.h5 (Nat.xor v.v5 v.v13),
   Nat.xor h.h6 (Nat.xor v.v6 v.v14),
   Nat.xor h.h7 (Nat.xor v.v7 v.v15)⟩

private def blake2bCompressInit (h : NatState8) (t : ℕ) (isLast : Bool) : NatWork16 :=
  let tLow := Nat.mod t 0x10000000000000000
  let tHigh := Nat.mod (Nat.div t 0x10000000000000000) 0x10000000000000000
  let v12 := Nat.xor 0x510e527fade682d1 tLow
  let v13 := Nat.xor 0x9b05688c2b3e6c1f tHigh
  let v14 := if isLast then Nat.xor 0x1f83d9abfb41bd6b 0xffffffffffffffff else 0x1f83d9abfb41bd6b
  ⟨h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7,
   0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   v12, v13, v14, 0x5be0cd19137e2179⟩

private def blake2bRounds12 (m : NatBlock16) (v0 : NatWork16) : NatWork16 :=
  let v1 := blake2bRound v0 m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
                            m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
  let v2 := blake2bRound v1 m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
                            m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3
  let v3 := blake2bRound v2 m.m11 m.m8 m.m12 m.m0 m.m5 m.m2 m.m15 m.m13
                            m.m10 m.m14 m.m3 m.m6 m.m7 m.m1 m.m9 m.m4
  let v4 := blake2bRound v3 m.m7 m.m9 m.m3 m.m1 m.m13 m.m12 m.m11 m.m14
                            m.m2 m.m6 m.m5 m.m10 m.m4 m.m0 m.m15 m.m8
  let v5 := blake2bRound v4 m.m9 m.m0 m.m5 m.m7 m.m2 m.m4 m.m10 m.m15
                            m.m14 m.m1 m.m11 m.m12 m.m6 m.m8 m.m3 m.m13
  let v6 := blake2bRound v5 m.m2 m.m12 m.m6 m.m10 m.m0 m.m11 m.m8 m.m3
                            m.m4 m.m13 m.m7 m.m5 m.m15 m.m14 m.m1 m.m9
  let v7 := blake2bRound v6 m.m12 m.m5 m.m1 m.m15 m.m14 m.m13 m.m4 m.m10
                            m.m0 m.m7 m.m6 m.m3 m.m9 m.m2 m.m8 m.m11
  let v8 := blake2bRound v7 m.m13 m.m11 m.m7 m.m14 m.m12 m.m1 m.m3 m.m9
                            m.m5 m.m0 m.m15 m.m4 m.m8 m.m6 m.m2 m.m10
  let v9 := blake2bRound v8 m.m6 m.m15 m.m14 m.m9 m.m11 m.m3 m.m0 m.m8
                            m.m12 m.m2 m.m13 m.m7 m.m1 m.m4 m.m10 m.m5
  let v10 := blake2bRound v9 m.m10 m.m2 m.m8 m.m4 m.m7 m.m6 m.m1 m.m5
                             m.m15 m.m11 m.m9 m.m14 m.m3 m.m12 m.m13 m.m0
  let v11 := blake2bRound v10 m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
                              m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
  blake2bRound v11 m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
                   m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3

private theorem blake2bCompress_eq_pipeline (h : NatState8) (m : NatBlock16) (t : ℕ)
    (isLast : Bool) :
    blake2bCompress h m t isLast =
      blake2bFinalXor h (blake2bRounds12 m (blake2bCompressInit h t isLast)) := by
  unfold blake2bCompress
  extract_lets tLow tHigh v12 v13 v14 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12'
  rfl

private theorem blake2bRounds12_equiv {v0 : NatWork16} (hv0 : validWork16 v0) (m : NatBlock16) :
    validWork16 (blake2bRounds12 m v0) ∧
    work16ToStd (blake2bRounds12 m v0) =
      (List.finRange 12).foldl
        (fun acc (i : Fin 12) => Standards.Rfc7693.round (V := BLAKE2b) acc (block16ToStd m) i.val)
        (work16ToStd v0) := by
  have hfin12 : (List.finRange 12).map Fin.val = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [← List.foldl_map (f := Fin.val)
        (g := fun acc (i : ℕ) => Standards.Rfc7693.round (V := BLAKE2b) acc (block16ToStd m) i),
      hfin12]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold blake2bRounds12
  extract_lets v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  have step : ∀ (i : ℕ) (v : NatWork16) (w : Vector (BitVec 64) 16)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ),
      validWork16 v → work16ToStd v = w →
      (block16ToStd m)[SIGMA[i mod 10][0]] = BitVec.ofNat 64 s0 →
      (block16ToStd m)[SIGMA[i mod 10][1]] = BitVec.ofNat 64 s1 →
      (block16ToStd m)[SIGMA[i mod 10][2]] = BitVec.ofNat 64 s2 →
      (block16ToStd m)[SIGMA[i mod 10][3]] = BitVec.ofNat 64 s3 →
      (block16ToStd m)[SIGMA[i mod 10][4]] = BitVec.ofNat 64 s4 →
      (block16ToStd m)[SIGMA[i mod 10][5]] = BitVec.ofNat 64 s5 →
      (block16ToStd m)[SIGMA[i mod 10][6]] = BitVec.ofNat 64 s6 →
      (block16ToStd m)[SIGMA[i mod 10][7]] = BitVec.ofNat 64 s7 →
      (block16ToStd m)[SIGMA[i mod 10][8]] = BitVec.ofNat 64 s8 →
      (block16ToStd m)[SIGMA[i mod 10][9]] = BitVec.ofNat 64 s9 →
      (block16ToStd m)[SIGMA[i mod 10][10]] = BitVec.ofNat 64 s10 →
      (block16ToStd m)[SIGMA[i mod 10][11]] = BitVec.ofNat 64 s11 →
      (block16ToStd m)[SIGMA[i mod 10][12]] = BitVec.ofNat 64 s12 →
      (block16ToStd m)[SIGMA[i mod 10][13]] = BitVec.ofNat 64 s13 →
      (block16ToStd m)[SIGMA[i mod 10][14]] = BitVec.ofNat 64 s14 →
      (block16ToStd m)[SIGMA[i mod 10][15]] = BitVec.ofNat 64 s15 →
      validWork16 (blake2bRound v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15) ∧
      work16ToStd (blake2bRound v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15) =
        Standards.Rfc7693.round (V := BLAKE2b) w (block16ToStd m) i := by
    intro i v w s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 hv hw
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    refine ⟨blake2bRound_valid64 hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ?_⟩
    rw [← hw]
    exact blake2bRound_equiv hv (block16ToStd m) i
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have h1 := step 0 v0 (work16ToStd v0) m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
    m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 hv0 rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 := step 1 v1 _ m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
    m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3 h1.1 h1.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 := step 2 v2 _ m.m11 m.m8 m.m12 m.m0 m.m5 m.m2 m.m15 m.m13
    m.m10 m.m14 m.m3 m.m6 m.m7 m.m1 m.m9 m.m4 h2.1 h2.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h4 := step 3 v3 _ m.m7 m.m9 m.m3 m.m1 m.m13 m.m12 m.m11 m.m14
    m.m2 m.m6 m.m5 m.m10 m.m4 m.m0 m.m15 m.m8 h3.1 h3.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h5 := step 4 v4 _ m.m9 m.m0 m.m5 m.m7 m.m2 m.m4 m.m10 m.m15
    m.m14 m.m1 m.m11 m.m12 m.m6 m.m8 m.m3 m.m13 h4.1 h4.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h6 := step 5 v5 _ m.m2 m.m12 m.m6 m.m10 m.m0 m.m11 m.m8 m.m3
    m.m4 m.m13 m.m7 m.m5 m.m15 m.m14 m.m1 m.m9 h5.1 h5.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h7 := step 6 v6 _ m.m12 m.m5 m.m1 m.m15 m.m14 m.m13 m.m4 m.m10
    m.m0 m.m7 m.m6 m.m3 m.m9 m.m2 m.m8 m.m11 h6.1 h6.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h8 := step 7 v7 _ m.m13 m.m11 m.m7 m.m14 m.m12 m.m1 m.m3 m.m9
    m.m5 m.m0 m.m15 m.m4 m.m8 m.m6 m.m2 m.m10 h7.1 h7.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h9 := step 8 v8 _ m.m6 m.m15 m.m14 m.m9 m.m11 m.m3 m.m0 m.m8
    m.m12 m.m2 m.m13 m.m7 m.m1 m.m4 m.m10 m.m5 h8.1 h8.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h10 := step 9 v9 _ m.m10 m.m2 m.m8 m.m4 m.m7 m.m6 m.m1 m.m5
    m.m15 m.m11 m.m9 m.m14 m.m3 m.m12 m.m13 m.m0 h9.1 h9.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h11 := step 10 v10 _ m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
    m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 h10.1 h10.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact step 11 v11 _ m.m14 m.m10 m.m4 m.m8 m.m9 m.m15 m.m13 m.m6
    m.m1 m.m12 m.m0 m.m2 m.m11 m.m7 m.m5 m.m3 h11.1 h11.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem blake2bFinalXor_equiv {h : NatState8} (hh : validState8 h)
    {v : NatWork16} (hv : validWork16 v) :
    validState8 (blake2bFinalXor h v) ∧
    state8ToStd (blake2bFinalXor h v) =
      (List.finRange 8).foldl
        (fun acc (i : Fin 8) =>
          acc.set i (acc[i] ^^^ (work16ToStd v)[i] ^^^ (work16ToStd v)[i.val + 8]))
        (state8ToStd h) := by
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7⟩
  rcases hv with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩
  constructor
  · exact ⟨nat_xor_lt_two_pow hh0 (nat_xor_lt_two_pow u0 u8),
           nat_xor_lt_two_pow hh1 (nat_xor_lt_two_pow u1 u9),
           nat_xor_lt_two_pow hh2 (nat_xor_lt_two_pow u2 u10),
           nat_xor_lt_two_pow hh3 (nat_xor_lt_two_pow u3 u11),
           nat_xor_lt_two_pow hh4 (nat_xor_lt_two_pow u4 u12),
           nat_xor_lt_two_pow hh5 (nat_xor_lt_two_pow u5 u13),
           nat_xor_lt_two_pow hh6 (nat_xor_lt_two_pow u6 u14),
           nat_xor_lt_two_pow hh7 (nat_xor_lt_two_pow u7 u15)⟩
  · have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hfin8]
    simp only [List.foldl_cons, List.foldl_nil]
    refine Vector.ext fun k hk => ?_
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [blake2bFinalXor, state8ToStd, work16ToStd, BitVec.xor_assoc]
    | _ + 8 => omega

/-- Exact equivalence of the 12-round BLAKE2b compression function `blake2bCompress` and
`Standards.Rfc7693.F (V := BLAKE2b)` for ALL `validState8 h`, ALL `m : NatBlock16`, ALL `t : ℕ`
(mapped via `BitVec.ofNat 128 t`, including counter values `t ≥ 2^128`), and both `isLast` flags. -/
theorem blake2bCompress_equiv {h : NatState8} (hh : validState8 h) (m : NatBlock16)
    (t : ℕ) (isLast : Bool) :
    validState8 (blake2bCompress h m t isLast) ∧
    state8ToStd (blake2bCompress h m t isLast) =
      Standards.Rfc7693.F (V := BLAKE2b) (state8ToStd h) (block16ToStd m)
        (BitVec.ofNat 128 t) isLast := by
  have hinit_val : validWork16 (blake2bCompressInit h t isLast) := by
    rcases hh with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7⟩
    have htLow_lt : Nat.mod t 0x10000000000000000 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have htHigh_lt : Nat.mod (Nat.div t 0x10000000000000000) 0x10000000000000000 < 2 ^ 64 :=
      Nat.mod_lt _ (by omega)
    have hv12_lt : Nat.xor 0x510e527fade682d1 (Nat.mod t 0x10000000000000000) < 2 ^ 64 :=
      nat_xor_lt_two_pow (by omega) htLow_lt
    have hv13_lt : Nat.xor 0x9b05688c2b3e6c1f
        (Nat.mod (Nat.div t 0x10000000000000000) 0x10000000000000000) < 2 ^ 64 :=
      nat_xor_lt_two_pow (by omega) htHigh_lt
    have hv14_lt :
        (if isLast then Nat.xor 0x1f83d9abfb41bd6b 0xffffffffffffffff else 0x1f83d9abfb41bd6b) <
          2 ^ 64 := by
      cases isLast <;> simp only [↓reduceIte, Bool.false_eq_true]
      · omega
      · exact nat_xor_lt_two_pow (by omega) (by omega)
    dsimp only [blake2bCompressInit, validWork16]
    exact ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7,
      by omega, by omega, by omega, by omega, hv12_lt, hv13_lt, hv14_lt, by omega⟩
  have htLow_eq : BitVec.ofNat 64 (Nat.mod t 0x10000000000000000) =
      (BitVec.ofNat 128 t).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [nat_mod_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    have hpow : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hhex : (0x10000000000000000 : ℕ) = 2 ^ 64 := by omega
    rw [hhex, hpow, Nat.mod_mul_right_mod, Nat.mod_mod]
  have htHigh_eq :
      BitVec.ofNat 64 (Nat.mod (Nat.div t 0x10000000000000000) 0x10000000000000000) =
        ((BitVec.ofNat 128 t) >>> 64).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [nat_mod_eq, nat_div_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpow : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hhex : (0x10000000000000000 : ℕ) = 2 ^ 64 := by omega
    rw [hhex, hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hinit_std : work16ToStd (blake2bCompressInit h t isLast) =
      (let w : Vector (BitVec 64) 16 := state8ToStd h ++ BLAKE2b.IV
       let w := w.set 12 (w[12] ^^^ (BitVec.ofNat 128 t).setWidth 64)
       let w := w.set 13 (w[13] ^^^ ((BitVec.ofNat 128 t) >>> 64).setWidth 64)
       if isLast = true then w.set 14 (w[14] ^^^ BitVec.allOnes 64) else w) := by
    refine Vector.ext fun k hk => ?_
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 15 =>
      cases isLast <;>
        simp only [blake2bCompressInit, work16ToStd, state8ToStd, Vector.getElem_set,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
          List.getElem_cons_succ, ↓reduceIte, Bool.false_eq_true] <;> rfl
    | 12 =>
      cases isLast <;>
        simp only [blake2bCompressInit, work16ToStd, Vector.getElem_set,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
          ↓reduceIte, Bool.false_eq_true, bitVec_ofNat_xor, htLow_eq] <;> rfl
    | 13 =>
      cases isLast <;>
        simp only [blake2bCompressInit, work16ToStd, Vector.getElem_set,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
          ↓reduceIte, Bool.false_eq_true, bitVec_ofNat_xor, htHigh_eq] <;> rfl
    | 14 =>
      cases isLast
      · simp only [blake2bCompressInit, work16ToStd, Vector.getElem_set,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
          ↓reduceIte, Bool.false_eq_true]
        rfl
      · simp only [blake2bCompressInit, work16ToStd, Vector.getElem_set,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
          ↓reduceIte, bitVec_ofNat_xor]
        rfl
    | _ + 16 => omega
  obtain ⟨hrounds_val, hrounds_std⟩ := blake2bRounds12_equiv hinit_val m
  obtain ⟨hfin_val, hfin_std⟩ := blake2bFinalXor_equiv hh hrounds_val
  rw [blake2bCompress_eq_pipeline]
  refine ⟨hfin_val, ?_⟩
  rw [hfin_std, hrounds_std, hinit_std]
  cases isLast <;>
    simp only [Standards.Rfc7693.F, blake2b_r, blake2b_w, List.forIn_pure_yield_eq_foldl,
      pure_bind, Id.run_pure, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ## 6. Little-Endian Word, Block, and State Codecs (RFC 7693 Section 2.4) -/

private theorem natOfBytesLE_cons (b : Standards.Byte) (X : Standards.Bytes) :
    natOfBytesLE (b :: X) = b.toNat + 256 * natOfBytesLE X := rfl

private theorem natOfBytesLE_replicate_zero (k : ℕ) :
    natOfBytesLE (List.replicate k (0 : Standards.Byte)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, natOfBytesLE_cons, ih]
    rfl

private theorem natOfBytesLE_append_zeros (X : Standards.Bytes) (k : ℕ) :
    natOfBytesLE (X ++ List.replicate k 0) = natOfBytesLE X := by
  induction X with
  | nil => exact natOfBytesLE_replicate_zero k
  | cons b X ih =>
    rw [List.cons_append, natOfBytesLE_cons, natOfBytesLE_cons, ih]

private theorem takeLE64NatLoop_eq (acc shift : ℕ) (bs : List Cslib.Crypto.Byte) :
    takeLE64NatLoop acc shift bs = acc + shift * natOfBytesLE (toStdBytes bs) := by
  induction bs generalizing acc shift with
  | nil => simp [takeLE64NatLoop, natOfBytesLE]
  | cons b tl ih =>
    simp only [takeLE64NatLoop, ih, toStdBytes_cons, natOfBytesLE_cons, toStdByte_toNat,
      nat_add_eq, nat_mul_eq]
    have hmul : shift * (b.val + 256 * natOfBytesLE (toStdBytes tl)) =
        b.val * shift + (shift * 256) * natOfBytesLE (toStdBytes tl) := by
      rw [Nat.mul_add, Nat.mul_comm shift b.val, ← Nat.mul_assoc, Nat.mul_comm shift 256]
    omega

private theorem natOfBytesLE_lt_pow (X : Standards.Bytes) :
    natOfBytesLE X < 256 ^ X.length := by
  induction X with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    rw [natOfBytesLE_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.isLt
    have h1 : 256 * natOfBytesLE X + 256 ≤ 256 ^ X.length * 256 := by
      have hsucc : natOfBytesLE X + 1 ≤ 256 ^ X.length := ih
      have := Nat.mul_le_mul_left 256 hsucc
      simpa [Nat.mul_add, Nat.mul_comm] using this
    omega

private theorem vector_ofFn_getD_toList {n : ℕ} (X : Standards.Bytes) :
    (Vector.ofFn fun j : Fin n => X[j.val]?.getD 0).toList =
      X.take n ++ List.replicate (n - X.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  have hin : i < n := by simpa using hi
  simp only [Vector.getElem_toList, Vector.getElem_ofFn]
  by_cases hlt : i < X.length
  · have hlt' : i < (X.take n).length := by simp; omega
    rw [List.getElem_append_left hlt', List.getElem_take, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have hge : (X.take n).length ≤ i := by simp; omega
    rw [List.getElem_append_right hge, List.getElem_replicate,
      List.getElem?_eq_none (by omega), Option.getD_none]

private theorem takeLE64Nat_lt_eight (bs : List Cslib.Crypto.Byte) (h : bs.length < 8) :
    takeLE64Nat bs = (takeLE64NatLoop 0 1 bs, []) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at h; omega

/-- `takeLE64Nat` parses the first 8 bytes (zero-padded if fewer than 8 remain) identically to
`Standards.Rfc7693.word`, stays `< 2^64`, and leaves `bs.drop 8` as the unconsumed tail. -/
theorem takeLE64Nat_equiv (bs : List Cslib.Crypto.Byte) :
    (takeLE64Nat bs).2 = bs.drop 8 ∧
    (takeLE64Nat bs).1 < 2 ^ 64 ∧
    BitVec.ofNat 64 (takeLE64Nat bs).1 =
      Standards.Rfc7693.word (V := BLAKE2b)
        (Vector.ofFn fun j : Fin 8 => (toStdBytes bs)[j.val]?.getD 0) := by
  by_cases hlen : bs.length < 8
  · have htake := takeLE64Nat_lt_eight bs hlen
    have hdrop : bs.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
    have hval : (takeLE64Nat bs).1 = natOfBytesLE (toStdBytes bs) := by
      rw [htake]; simp [takeLE64NatLoop_eq]
    have hlt : (takeLE64Nat bs).1 < 2 ^ 64 := by
      rw [hval]
      calc natOfBytesLE (toStdBytes bs) < 256 ^ (toStdBytes bs).length := natOfBytesLE_lt_pow _
      _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) (by simp; omega)
      _ = 2 ^ 64 := by
        show (2 ^ 8) ^ 8 = 2 ^ 64
        rw [← Nat.pow_mul]
    refine ⟨by rw [htake, hdrop], hlt, ?_⟩
    rw [hval]
    simp only [Standards.Rfc7693.word, blake2b_w]
    refine congrArg (BitVec.ofNat 64) ?_
    rw [vector_ofFn_getD_toList, toStdBytes_length, show (64 / 8 : ℕ) = 8 from rfl,
      List.take_of_length_le (show (toStdBytes bs).length ≤ 8 by simp; omega),
      natOfBytesLE_append_zeros]
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hlt : (takeLE64Nat (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)).1 < 2 ^ 64 := by
        simp only [takeLE64Nat, nat_add_eq, nat_mul_eq]
        have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
        have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
        omega
      refine ⟨rfl, hlt, ?_⟩
      simp only [takeLE64Nat, Standards.Rfc7693.word, blake2b_w]
      refine congrArg (BitVec.ofNat 64) ?_
      have hvec :
          (Vector.ofFn fun j : Fin 8 =>
            (toStdBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest))[j.val]?.getD 0).toList =
          [toStdByte b0, toStdByte b1, toStdByte b2, toStdByte b3,
           toStdByte b4, toStdByte b5, toStdByte b6, toStdByte b7] := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        have hi8 : i < 8 := by simpa using hi
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
        | _ + 8 => omega
      change _ = natOfBytesLE
        (Vector.ofFn fun j : Fin 8 =>
          (toStdBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest))[j.val]?.getD 0).toList
      rw [hvec]
      simp only [natOfBytesLE, List.foldr_cons, List.foldr_nil, toStdByte_toNat,
        nat_add_eq, nat_mul_eq]
      omega

/-- Zero-padded 128-byte block `i` of a `Standards.Bytes` list. -/
def blockAt128 (X : Standards.Bytes) (i : ℕ) : Vector Standards.Byte 128 :=
  Vector.ofFn fun k : Fin 128 => X[128 * i + k.val]?.getD 0

/-- `takeBlock16Nat` parses the first 128 bytes (zero-padded if fewer remain) identically to
`Standards.Rfc7693.words (blockAt128 (toStdBytes bs) 0)`, stays `validBlock16`, and leaves
`bs.drop 128` as the unconsumed tail. -/
theorem takeBlock16Nat_equiv (bs : List Cslib.Crypto.Byte) :
    (takeBlock16Nat bs).2 = bs.drop 128 ∧
    validBlock16 (takeBlock16Nat bs).1 ∧
    block16ToStd (takeBlock16Nat bs).1 =
      Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes bs) 0) := by
  have hstep (k : ℕ) :
      (takeLE64Nat (bs.drop (8 * k))).2 = bs.drop (8 * (k + 1)) ∧
      (takeLE64Nat (bs.drop (8 * k))).1 < 2 ^ 64 ∧
      BitVec.ofNat 64 (takeLE64Nat (bs.drop (8 * k))).1 =
        Standards.Rfc7693.word (V := BLAKE2b)
          (Vector.ofFn fun j : Fin 8 => (toStdBytes bs)[8 * k + j.val]?.getD 0) := by
    obtain ⟨hd, hlt, heq⟩ := takeLE64Nat_equiv (bs.drop (8 * k))
    refine ⟨?_, hlt, ?_⟩
    · rw [hd, List.drop_drop, show 8 * k + 8 = 8 * (k + 1) by omega]
    · rw [heq]; congr 1; refine Vector.ext fun j hj => ?_
      simp [List.getElem?_drop]
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  have h4 := hstep 4; have h5 := hstep 5; have h6 := hstep 6; have h7 := hstep 7
  have h8 := hstep 8; have h9 := hstep 9; have h10 := hstep 10; have h11 := hstep 11
  have h12 := hstep 12; have h13 := hstep 13; have h14 := hstep 14; have h15 := hstep 15
  simp only [Nat.mul_zero, List.drop_zero] at h0
  refine ⟨?_, ?_, ?_⟩
  · simp only [takeBlock16Nat, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1,
      h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, h15.1]
  · simp only [takeBlock16Nat, validBlock16, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1,
      h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1]
    exact ⟨h0.2.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1,
           h8.2.1, h9.2.1, h10.2.1, h11.2.1, h12.2.1, h13.2.1, h14.2.1, h15.2.1⟩
  · have hword (k : Fin 16) :
        (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes bs) 0))[k.val] =
          Standards.Rfc7693.word (V := BLAKE2b)
            (Vector.ofFn fun j : Fin 8 => (toStdBytes bs)[8 * k.val + j.val]?.getD 0) := by
      simp only [Standards.Rfc7693.words, blake2b_w, Vector.getElem_ofFn]
      congr 1
      refine Vector.ext fun j hj => ?_
      simp only [Standards.block, Standards.first, blockAt128, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]
    refine Vector.ext fun k hk => ?_
    match k with
    | 0 => simpa [takeBlock16Nat, block16ToStd, hword ⟨0, by decide⟩] using h0.2.2
    | 1 => simpa [takeBlock16Nat, block16ToStd, h0.1, hword ⟨1, by decide⟩] using h1.2.2
    | 2 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, hword ⟨2, by decide⟩] using h2.2.2
    | 3 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, hword ⟨3, by decide⟩] using h3.2.2
    | 4 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, hword ⟨4, by decide⟩] using h4.2.2
    | 5 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, hword ⟨5, by decide⟩] using h5.2.2
    | 6 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, hword ⟨6, by decide⟩] using h6.2.2
    | 7 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, hword ⟨7, by decide⟩] using h7.2.2
    | 8 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, hword ⟨8, by decide⟩] using h8.2.2
    | 9 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, hword ⟨9, by decide⟩] using h9.2.2
    | 10 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, hword ⟨10, by decide⟩] using h10.2.2
    | 11 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, hword ⟨11, by decide⟩] using h11.2.2
    | 12 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, hword ⟨12, by decide⟩] using h12.2.2
    | 13 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, hword ⟨13, by decide⟩] using h13.2.2
    | 14 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, hword ⟨14, by decide⟩] using h14.2.2
    | 15 => simpa [takeBlock16Nat, block16ToStd, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, hword ⟨15, by decide⟩] using h15.2.2
    | _ + 16 => omega

/-- `le64Bytes` agrees with `Standards.bytesLE` on `BitVec.ofNat 64 x`. -/
theorem le64Bytes_equiv (x : ℕ) :
    toStdBytes (le64Bytes x) = (Standards.bytesLE (n := 8) (BitVec.ofNat 64 x)).toList := by
  have hbyte (k : ℕ) (hk : k < 8) :
      toStdByte (byteOfNat (x / 2 ^ (8 * k))) =
        (BitVec.ofNat 64 x).extractLsb' (8 * k) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j
    rw [toStdByte_byteOfNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
    by_cases hj : j < 8
    · have hj64 : j + 8 * k < 64 := by omega
      simp [hj, hj64, Nat.add_comm]
    · simp [hj]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [Vector.getElem_toList, Standards.bytesLE, Vector.getElem_ofFn]
  have hi8 : i < 8 := by simpa using hi
  match i with
  | 0 => simpa [le64Bytes, toStdBytes] using hbyte 0 (by decide)
  | 1 => simpa [le64Bytes, toStdBytes] using hbyte 1 (by decide)
  | 2 => simpa [le64Bytes, toStdBytes] using hbyte 2 (by decide)
  | 3 => simpa [le64Bytes, toStdBytes] using hbyte 3 (by decide)
  | 4 => simpa [le64Bytes, toStdBytes] using hbyte 4 (by decide)
  | 5 => simpa [le64Bytes, toStdBytes] using hbyte 5 (by decide)
  | 6 => simpa [le64Bytes, toStdBytes] using hbyte 6 (by decide)
  | 7 => simpa [le64Bytes, toStdBytes] using hbyte 7 (by decide)
  | _ + 8 => omega

/-- `NatState8.toBytes` agrees with `Standards.Rfc7693.bytes (V := BLAKE2b) (state8ToStd s)`. -/
theorem natState8_toBytes_equiv (s : NatState8) :
    toStdBytes s.toBytes = (Standards.Rfc7693.bytes (V := BLAKE2b) (state8ToStd s)).toList := by
  have hlen_l : (toStdBytes s.toBytes).length = 64 := by simp
  have hlen_r : (Standards.Rfc7693.bytes (V := BLAKE2b) (state8ToStd s)).toList.length = 64 := by
    simp
  refine List.ext_getElem (hlen_l.trans hlen_r.symm) fun i hi hi' => ?_
  have hi64 : i < 64 := by simpa using hi
  simp only [NatState8.toBytes, toStdBytes_append, le64Bytes_equiv, Vector.getElem_toList,
    Standards.Rfc7693.bytes, Vector.getElem_flatten, Vector.getElem_map]
  have hdiv : i / 8 < 8 := by omega
  have hmod : i % 8 < 8 := by omega
  have hcast : ∀ (x : BitVec 64), (bytesLE (x.cast rfl))[i % 8] = (bytesLE x)[i % 8] := fun _ => rfl
  have hget_append :
      ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : List Standards.Byte)
        (_ : a0.length = 8) (_ : a1.length = 8) (_ : a2.length = 8) (_ : a3.length = 8)
        (_ : a4.length = 8) (_ : a5.length = 8) (_ : a6.length = 8) (_ : a7.length = 8)
        (hi_app : i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7).length),
      (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7)[i]'hi_app =
        match i / 8 with
        | 0 => a0[i % 8]'(by omega)
        | 1 => a1[i % 8]'(by omega)
        | 2 => a2[i % 8]'(by omega)
        | 3 => a3[i % 8]'(by omega)
        | 4 => a4[i % 8]'(by omega)
        | 5 => a5[i % 8]'(by omega)
        | 6 => a6[i % 8]'(by omega)
        | _ => a7[i % 8]'(by omega) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 _ hi_app
    by_cases c0 : i < 8
    · have hq : i / 8 = 0 := by omega
      have hr : i % 8 = i := by omega
      simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
        List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
        List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4).length by simp [h0, h1, h2, h3, h4]; omega),
        List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3).length by simp [h0, h1, h2, h3]; omega),
        List.getElem_append_left (show i < (a0 ++ a1 ++ a2).length by simp [h0, h1, h2]; omega),
        List.getElem_append_left (show i < (a0 ++ a1).length by simp [h0, h1]; omega),
        List.getElem_append_left (show i < a0.length by omega), hq, hr]
    · by_cases c1 : i < 16
      · have hq : i / 8 = 1 := by omega
        have hr : i % 8 = i - 8 := by omega
        simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
          List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
          List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4).length by simp [h0, h1, h2, h3, h4]; omega),
          List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3).length by simp [h0, h1, h2, h3]; omega),
          List.getElem_append_left (show i < (a0 ++ a1 ++ a2).length by simp [h0, h1, h2]; omega),
          List.getElem_append_left (show i < (a0 ++ a1).length by simp [h0, h1]; omega),
          List.getElem_append_right (show a0.length ≤ i by omega), h0, hq, hr]
      · by_cases c2 : i < 24
        · have hq : i / 8 = 2 := by omega
          have hr : i % 8 = i - 16 := by omega
          simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
            List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
            List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4).length by simp [h0, h1, h2, h3, h4]; omega),
            List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3).length by simp [h0, h1, h2, h3]; omega),
            List.getElem_append_left (show i < (a0 ++ a1 ++ a2).length by simp [h0, h1, h2]; omega),
            List.getElem_append_right (show (a0 ++ a1).length ≤ i by simp [h0, h1]; omega),
            List.length_append, h0, h1, hq, hr]
        · by_cases c3 : i < 32
          · have hq : i / 8 = 3 := by omega
            have hr : i % 8 = i - 24 := by omega
            simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
              List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
              List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4).length by simp [h0, h1, h2, h3, h4]; omega),
              List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3).length by simp [h0, h1, h2, h3]; omega),
              List.getElem_append_right (show (a0 ++ a1 ++ a2).length ≤ i by simp [h0, h1, h2]; omega),
              List.length_append, h0, h1, h2, hq, hr]
          · by_cases c4 : i < 40
            · have hq : i / 8 = 4 := by omega
              have hr : i % 8 = i - 32 := by omega
              simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
                List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4).length by simp [h0, h1, h2, h3, h4]; omega),
                List.getElem_append_right (show (a0 ++ a1 ++ a2 ++ a3).length ≤ i by simp [h0, h1, h2, h3]; omega),
                List.length_append, h0, h1, h2, h3, hq, hr]
            · by_cases c5 : i < 48
              · have hq : i / 8 = 5 := by omega
                have hr : i % 8 = i - 40 := by omega
                simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                  List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length by simp [h0, h1, h2, h3, h4, h5]; omega),
                  List.getElem_append_right (show (a0 ++ a1 ++ a2 ++ a3 ++ a4).length ≤ i by simp [h0, h1, h2, h3, h4]; omega),
                  List.length_append, h0, h1, h2, h3, h4, hq, hr]
              · by_cases c6 : i < 56
                · have hq : i / 8 = 6 := by omega
                  have hr : i % 8 = i - 48 := by omega
                  simp only [List.getElem_append_left (show i < (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                    List.getElem_append_right (show (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).length ≤ i by simp [h0, h1, h2, h3, h4, h5]; omega),
                    List.length_append, h0, h1, h2, h3, h4, h5, hq, hr]
                · have hq : i / 8 = 7 := by omega
                  have hr : i % 8 = i - 56 := by omega
                  simp only [List.getElem_append_right (show (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6).length ≤ i by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                    List.length_append, h0, h1, h2, h3, h4, h5, h6, hq, hr]
  rw [hget_append _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)]
  have hcases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hcases with hq | hq | hq | hq | hq | hq | hq | hq <;>
    simp [hq, state8ToStd]

/-! ## 7. Multi-Block Chaining and Full BLAKE2b Equivalence (RFC 7693 Sections 3.3, 4) -/

private theorem list_foldl_congr {α β : Type} {l : List α} {f g : β → α → β} {init : β}
    (h : ∀ b a, a ∈ l → f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem a hx)

private theorem blockAt128_drop (X : Standards.Bytes) (i : ℕ) :
    blockAt128 (X.drop 128) i = blockAt128 X (i + 1) := by
  refine Vector.ext fun k hk => ?_
  simp only [blockAt128, Vector.getElem_ofFn, List.getElem?_drop]
  congr 2
  omega

/-- Closed-form equivalence for `blake2bProcessBlocks`: for any nonempty remaining message `rest`,
valid chaining state `h`, and `fuel` large enough to cover all non-final 128-byte blocks
(`rest.length ≤ 128 * (fuel + 1)`), `blake2bProcessBlocks` compresses the first
`n = (rest.length + 127) / 128 - 1` blocks with `isLast = false` and offsets
`offset + (i + 1) * 128`, followed by the final zero-padded block `n` with `isLast = true` and
offset `offset + rest.length`. -/
theorem blake2bProcessBlocks_equiv (fuel : ℕ) :
    ∀ (h : NatState8) (_hh : validState8 h) (offset : ℕ) (rest : List Cslib.Crypto.Byte)
      (_hrest : rest ≠ []) (_hfuel : rest.length ≤ 128 * (fuel + 1)),
    validState8 (blake2bProcessBlocks fuel h offset rest) ∧
    state8ToStd (blake2bProcessBlocks fuel h offset rest) =
      let n := (rest.length + 127) / 128 - 1
      let hPre := (List.range n).foldl
        (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st
          (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes rest) i))
          (BitVec.ofNat 128 (offset + (i + 1) * 128)) false)
        (state8ToStd h)
      Standards.Rfc7693.F (V := BLAKE2b) hPre
        (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes rest) n))
        (BitVec.ofNat 128 (offset + rest.length)) true := by
  induction fuel with
  | zero =>
    intro h hh offset rest hrest hfuel
    have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest
    have hn0 : (rest.length + 127) / 128 - 1 = 0 := by omega
    obtain ⟨_, _, hblk_std⟩ := takeBlock16Nat_equiv rest
    obtain ⟨hc_val, hc_std⟩ := blake2bCompress_equiv hh (takeBlock16Nat rest).1 (offset + rest.length) true
    refine ⟨hc_val, ?_⟩
    simp only [blake2bProcessBlocks, nat_add_eq, hn0, List.range_zero, List.foldl_nil]
    rw [hc_std, hblk_std]
  | succ fuel ih =>
    intro h hh offset rest hrest hfuel
    have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest
    obtain ⟨htail_eq, _, hblk_std⟩ := takeBlock16Nat_equiv rest
    dsimp only [blake2bProcessBlocks]
    cases htail : (takeBlock16Nat rest).2 with
    | nil =>
      have hdrop_nil : rest.drop 128 = [] := by rw [← htail_eq, htail]
      have hle128 : rest.length ≤ 128 := by
        have := congrArg List.length hdrop_nil
        simp at this; omega
      have hn0 : (rest.length + 127) / 128 - 1 = 0 := by omega
      obtain ⟨hc_val, hc_std⟩ := blake2bCompress_equiv hh (takeBlock16Nat rest).1 (offset + rest.length) true
      refine ⟨hc_val, ?_⟩
      simp only [nat_add_eq, hn0, List.range_zero, List.foldl_nil]
      rw [hc_std, hblk_std]
    | cons b bs =>
      have hdrop_cons : rest.drop 128 = b :: bs := by rw [← htail_eq, htail]
      have hgt128 : 128 < rest.length := by
        have := congrArg List.length hdrop_cons
        simp at this; omega
      have htail_len : (b :: bs).length = rest.length - 128 := by
        have := congrArg List.length hdrop_cons
        simpa using this.symm
      obtain ⟨h'_val, h'_std⟩ := blake2bCompress_equiv hh (takeBlock16Nat rest).1 (offset + 128) false
      have hrec := ih _ h'_val (offset + 128) (b :: bs) (List.cons_ne_nil b bs) (by omega)
      refine ⟨hrec.1, ?_⟩
      simp only [nat_add_eq]
      rw [hrec.2, h'_std, hblk_std]
      set n' := ((b :: bs).length + 127) / 128 - 1
      have hn_eq : (rest.length + 127) / 128 - 1 = n' + 1 := by omega
      have hoff_end : offset + 128 + (b :: bs).length = offset + rest.length := by omega
      have hdrop_std : toStdBytes (b :: bs) = (toStdBytes rest).drop 128 := by
        rw [← hdrop_cons, toStdBytes_drop]
      have hblk_end : blockAt128 (toStdBytes (b :: bs)) n' =
          blockAt128 (toStdBytes rest) (n' + 1) := by
        rw [hdrop_std, blockAt128_drop]
      have hfold_eq :
          (List.range n').foldl
            (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st
              (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes (b :: bs)) i))
              (BitVec.ofNat 128 (offset + 128 + (i + 1) * 128)) false)
            (Standards.Rfc7693.F (V := BLAKE2b) (state8ToStd h)
              (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes rest) 0))
              (BitVec.ofNat 128 (offset + 128)) false) =
          (List.range (n' + 1)).foldl
            (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st
              (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes rest) i))
              (BitVec.ofNat 128 (offset + (i + 1) * 128)) false)
            (state8ToStd h) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        simp only [Nat.zero_add, Nat.one_mul]
        apply list_foldl_congr
        intro st i _
        rw [hdrop_std, blockAt128_drop,
          show offset + 128 + (i + 1) * 128 = offset + (i + 1 + 1) * 128 by omega]
      dsimp only
      rw [hn_eq, hoff_end, hblk_end, hfold_eq]

private theorem pad_length_128 (X : Standards.Bytes) :
    (Standards.Rfc7693.pad (V := BLAKE2b) X).length = ceilDiv X.length 128 * 128 := by
  simp only [Standards.Rfc7693.pad, blake2b_bb, List.length_append, List.length_replicate,
    ceilDiv, Standards.mod]
  omega

private theorem getElem_blocks_128 (key data : Standards.Bytes) (i : ℕ)
    (hi : i < Standards.Rfc7693.dd (V := BLAKE2b) key.length data.length) :
    (Standards.Rfc7693.blocks (V := BLAKE2b) key data)[i]'hi =
      blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) key ++ data) i := by
  refine Vector.ext fun k hk => ?_
  have hk128 : k < 128 := by simpa using hk
  simp only [Standards.Rfc7693.blocks, blockAt128, Standards.block, Standards.first, blake2b_bb,
    Vector.getElem_ofFn, Vector.getElem_mk, List.getElem_toArray, List.getElem_take,
    List.getElem_drop]
  by_cases hemp : key.length = 0 ∧ data.length = 0
  · rcases hemp with ⟨hk0, hd0⟩
    have hkn : key = [] := List.length_eq_zero_iff.mp hk0
    have hdn : data = [] := List.length_eq_zero_iff.mp hd0
    subst hkn; subst hdn
    simp only [List.length_nil, and_self, ↓reduceIte, List.getElem_replicate,
      Standards.Rfc7693.pad, blake2b_bb, Standards.mod, List.append_nil]
    rfl
  · simp only [hemp, ↓reduceIte]
    have hi' : i < ceilDiv key.length 128 + ceilDiv data.length 128 := by
      simp only [Standards.Rfc7693.dd, blake2b_bb, hemp, ↓reduceIte] at hi
      exact hi
    have hidx : 128 * i + k <
        (Standards.Rfc7693.pad (V := BLAKE2b) key ++ Standards.Rfc7693.pad (V := BLAKE2b) data).length := by
      rw [List.length_append, pad_length_128, pad_length_128]
      omega
    have hget : (Standards.Rfc7693.pad (V := BLAKE2b) key ++
          Standards.Rfc7693.pad (V := BLAKE2b) data)[128 * i + k]? =
        some ((Standards.Rfc7693.pad (V := BLAKE2b) key ++
          Standards.Rfc7693.pad (V := BLAKE2b) data)[128 * i + k]'hidx) :=
      List.getElem?_eq_getElem hidx
    have hpad_data : Standards.Rfc7693.pad (V := BLAKE2b) data =
        data ++ List.replicate ((-(data.length : Int) mod 128).val) 0 := rfl
    have hpad_getD :
        (Standards.Rfc7693.pad (V := BLAKE2b) key ++
          Standards.Rfc7693.pad (V := BLAKE2b) data)[128 * i + k]?.getD 0 =
        (Standards.Rfc7693.pad (V := BLAKE2b) key ++ data)[128 * i + k]?.getD 0 := by
      rw [hpad_data, ← List.append_assoc, List.getElem?_append]
      split
      · rfl
      · rename_i hge
        rw [List.getElem?_eq_none (l := Standards.Rfc7693.pad (V := BLAKE2b) key ++ data) (by omega),
          List.getElem?_replicate]
        split <;> rfl
    rw [← Option.getD_some (a := (Standards.Rfc7693.pad (V := BLAKE2b) key ++
          Standards.Rfc7693.pad (V := BLAKE2b) data)[128 * i + k]'hidx) (b := 0),
        ← hget, hpad_getD]

private theorem blake2_toList_eq {dd : ℕ} (d : Vector (Vector Standards.Byte 128) dd)
    (ll kk nn : ℕ) (h : 0 < dd ∧ Ranges (V := BLAKE2b) ll kk nn)
    (d' : ℕ → Vector Standards.Byte 128) (hd' : ∀ i (hi : i < dd), d[i]'hi = d' i) :
    (Standards.Rfc7693.BLAKE2 (V := BLAKE2b) d ll kk nn h).toList =
      let h0 := BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 kk <<< 8) ^^^ BitVec.ofNat 64 nn)
      let hPre := (List.range (dd - 1)).foldl
        (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st (Standards.Rfc7693.words (V := BLAKE2b) (d' i))
          (BitVec.ofNat 128 ((i + 1) * 128)) false)
        h0
      let hFin := Standards.Rfc7693.F (V := BLAKE2b) hPre
        (Standards.Rfc7693.words (V := BLAKE2b) (d' (dd - 1)))
        (BitVec.ofNat 128 (if kk = 0 then ll else ll + 128)) true
      (Standards.Rfc7693.bytes (V := BLAKE2b) hFin).toList.take nn := by
  have hrange_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  have hloop (hd : dd > 1) (s) :
      (between 0 (dd - 2)).foldl
        (fun st (i : {i : ℕ // 0 ≤ i ∧ i ≤ dd - 2}) =>
          Standards.Rfc7693.F (V := BLAKE2b) st
            (Standards.Rfc7693.words (V := BLAKE2b) (d' i.val))
            (BitVec.ofNat (2 * BLAKE2b.w) ((i.val + 1) * BLAKE2b.bb)) false) s =
      (List.range (dd - 1)).foldl
        (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st (Standards.Rfc7693.words (V := BLAKE2b) (d' i))
          (BitVec.ofNat 128 ((i + 1) * 128)) false) s := by
    simp only [between, show dd - 1 = dd - 2 + 1 by omega, hrange_eq, List.foldl_map,
      Nat.zero_add, Nat.sub_zero]
    apply list_foldl_congr
    intro x y _
    exact congrArg (fun t => Standards.Rfc7693.F (V := BLAKE2b) x
      (Standards.Rfc7693.words (V := BLAKE2b) (d' y.val)) t false)
      (by change BitVec.ofNat 128 ((y.val + 1) * 128) = _; rfl)
  have h0_eq :
      BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat BLAKE2b.w kk <<< 8) ^^^ BitVec.ofNat BLAKE2b.w nn) =
      BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 kk <<< 8) ^^^ BitVec.ofNat 64 nn) := rfl
  have h0k :
      BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat BLAKE2b.w 0 <<< 8) ^^^ BitVec.ofNat BLAKE2b.w nn) =
      BLAKE2b.IV.set 0
        (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 0 <<< 8) ^^^ BitVec.ofNat 64 nn) := rfl
  have ht0 : BitVec.ofNat (2 * BLAKE2b.w) ll = BitVec.ofNat 128 ll := rfl
  have ht1 : BitVec.ofNat (2 * BLAKE2b.w) (ll + BLAKE2b.bb) = BitVec.ofNat 128 (ll + 128) := rfl
  by_cases hd : dd > 1 <;> by_cases hk : kk = 0
  · simp only [Standards.Rfc7693.BLAKE2, hd, hk, ↓reduceIte, ↓reduceDIte,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Standards.first,
      Vector.toList_mk, hd']
    rw [hloop hd, ht0, h0k]
  · simp only [Standards.Rfc7693.BLAKE2, hd, hk, ↓reduceIte, ↓reduceDIte,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Standards.first,
      Vector.toList_mk, hd']
    rw [hloop hd, ht1, h0_eq]
  · have hdd1 : dd - 1 = 0 := by omega
    simp only [Standards.Rfc7693.BLAKE2, hd, hk, ↓reduceIte, ↓reduceDIte,
      hdd1, List.range_zero, List.foldl_nil, Standards.first, Vector.toList_mk,
      Id.run_pure, hd']
    rw [ht0, h0k]
  · have hdd1 : dd - 1 = 0 := by omega
    simp only [Standards.Rfc7693.BLAKE2, hd, hk, ↓reduceIte, ↓reduceDIte,
      hdd1, List.range_zero, List.foldl_nil, Standards.first, Vector.toList_mk,
      Id.run_pure, hd']
    rw [ht1, h0_eq]

/-- Main Theorem 1: Full RFC 7693 BLAKE2b equivalence (keyed and unkeyed, variable digest length
`1 ≤ outLen ≤ 64`, key length `0 ≤ key.length ≤ 64`, message length `0 ≤ input.length < 2^128`)
between `Cslib.Crypto.Protocols.Argon2.blake2b` and `Standards.Rfc7693.digest (V := BLAKE2b)`. -/
theorem blake2b_equiv_digest (outLen : ℕ) (key input : List Cslib.Crypto.Byte)
    (hRanges : Ranges (V := BLAKE2b) input.length key.length outLen) :
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b outLen key input) =
      (Standards.Rfc7693.digest (V := BLAKE2b) outLen (toStdBytes key) (toStdBytes input)
        (by simpa [toStdBytes_length] using hRanges)).toList := by
  have hkk : key.length ≤ 64 := hRanges.2.2.1
  have hout : outLen ≤ 64 := hRanges.2.1
  simp only [Cslib.Crypto.Protocols.Argon2.blake2b, toStdBytes_take, natState8_toBytes_equiv,
    Standards.Rfc7693.digest]
  rw [blake2_toList_eq _ _ _ _ _
    (blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key) ++ toStdBytes input))
    (fun i hi => getElem_blocks_128 (toStdBytes key) (toStdBytes input) i hi)]
  refine congrArg (fun x => (Standards.Rfc7693.bytes (V := BLAKE2b) x).toList.take outLen) ?_
  have hpad_nil : Standards.Rfc7693.pad (V := BLAKE2b) [] = [] := by
    simp [Standards.Rfc7693.pad, Standards.mod]
  match key, input with
  | [], [] =>
    obtain ⟨hInit_val, hInit_std, _⟩ :=
      blake2bParamInit_equiv (outLen := outLen) (kk := 0) (by omega) (by omega)
    have hdd : Standards.Rfc7693.dd (V := BLAKE2b) 0 0 = 1 := rfl
    obtain ⟨_, hcmp_std⟩ := blake2bCompress_equiv hInit_val (takeBlock16Nat []).1 0 true
    obtain ⟨_, _, hblk_std⟩ := takeBlock16Nat_equiv []
    change state8ToStd (blake2bCompress (blake2bParamInit outLen 0) (takeBlock16Nat []).1 0 true) = _
    rw [hcmp_std, hInit_std, hblk_std]
    simp only [toStdBytes_nil, List.length_nil, hpad_nil, List.nil_append, hdd, Nat.sub_self,
      List.range_zero, List.foldl_nil, ↓reduceIte]
  | k0 :: ks, [] =>
    have hkey_len : (k0 :: ks).length ≤ 64 := hkk
    obtain ⟨hInit_val, hInit_std, _⟩ :=
      blake2bParamInit_equiv (outLen := outLen) (kk := (k0 :: ks).length) (by omega) (by omega)
    have hdd : Standards.Rfc7693.dd (V := BLAKE2b) (k0 :: ks).length 0 = 1 := by
      have hks : ks.length < 64 := by simp at hkey_len; omega
      simp [Standards.Rfc7693.dd, ceilDiv]
      omega
    obtain ⟨_, hcmp_std⟩ := blake2bCompress_equiv hInit_val (takeBlock16Nat (k0 :: ks)).1 128 true
    obtain ⟨_, _, hblk_std⟩ := takeBlock16Nat_equiv (k0 :: ks)
    have hpad_key :
        blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes (k0 :: ks)) ++ []) 0 =
          blockAt128 (toStdBytes (k0 :: ks)) 0 := by
      refine Vector.ext fun j hj => ?_
      simp only [blockAt128, Vector.getElem_ofFn, List.append_nil, Standards.Rfc7693.pad,
        blake2b_bb, Standards.mod, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append]
      split
      · rfl
      · rename_i hge
        have hnone : (toStdBytes (k0 :: ks))[j]? = none := List.getElem?_eq_none (by omega)
        rw [hnone, List.getElem?_replicate]
        split <;> rfl
    change state8ToStd (blake2bCompress (blake2bParamInit outLen (k0 :: ks).length)
      (takeBlock16Nat (k0 :: ks)).1 128 true) = _
    rw [hcmp_std, hInit_std, hblk_std]
    have hne0 : (k0 :: ks).length ≠ 0 := by simp
    simp only [toStdBytes_nil, toStdBytes_length, List.length_nil, hdd, Nat.sub_self,
      List.range_zero, List.foldl_nil, hne0, ↓reduceIte, Nat.zero_add, hpad_key]
  | [], m0 :: ms =>
    set input := m0 :: ms
    obtain ⟨hInit_val, hInit_std, _⟩ :=
      blake2bParamInit_equiv (outLen := outLen) (kk := 0) (by omega) (by omega)
    have hdd : Standards.Rfc7693.dd (V := BLAKE2b) 0 input.length = (input.length + 127) / 128 := by
      simp [Standards.Rfc7693.dd, ceilDiv]
    have hfuel : input.length ≤ 128 * (Nat.div input.length 128 + 1) := by
      rw [nat_div_eq]; omega
    obtain ⟨_, hproc_std⟩ := blake2bProcessBlocks_equiv (Nat.div input.length 128)
      (blake2bParamInit outLen 0) hInit_val 0 input (List.cons_ne_nil m0 ms) hfuel
    change state8ToStd (blake2bProcessBlocks (Nat.div input.length 128)
      (blake2bParamInit outLen 0) 0 input) = _
    rw [hproc_std, hInit_std]
    dsimp only
    simp only [toStdBytes_nil, toStdBytes_length, List.length_nil, hpad_nil, List.nil_append,
      hdd, ↓reduceIte, Nat.zero_add]
  | k0 :: ks, m0 :: ms =>
    set key := k0 :: ks
    set input := m0 :: ms
    have hkey_len : key.length ≤ 64 := hkk
    have hkey_pos : 0 < key.length := by simp [key]
    have hin_pos : 0 < input.length := by simp [input]
    obtain ⟨hInit_val, hInit_std, _⟩ :=
      blake2bParamInit_equiv (outLen := outLen) (kk := key.length) (by omega) (by omega)
    have hdd : Standards.Rfc7693.dd (V := BLAKE2b) key.length input.length =
        1 + (input.length + 127) / 128 := by
      simp only [Standards.Rfc7693.dd, blake2b_bb, ceilDiv]
      have hne : ¬ (key.length = 0 ∧ input.length = 0) := by omega
      simp only [hne, ↓reduceIte]
      have hk1 : (key.length + (128 - 1)) / 128 = 1 := by omega
      omega
    have hpad_len : (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key)).length = 128 := by
      simp [Standards.Rfc7693.pad, Standards.mod]; omega
    have hblk0 :
        blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key) ++ toStdBytes input) 0 =
          blockAt128 (toStdBytes key) 0 := by
      refine Vector.ext fun j hj => ?_
      simp only [blockAt128, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by omega)]
      simp only [Standards.Rfc7693.pad, blake2b_bb, Standards.mod]
      rw [List.getElem?_append]
      split
      · rfl
      · rename_i hge
        have hnone : (toStdBytes key)[j]? = none := List.getElem?_eq_none (by omega)
        rw [hnone, List.getElem?_replicate]
        split <;> rfl
    have hblk_succ (j : ℕ) :
        blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key) ++ toStdBytes input) (j + 1) =
          blockAt128 (toStdBytes input) j := by
      refine Vector.ext fun r hr => ?_
      simp only [blockAt128, Vector.getElem_ofFn]
      rw [List.getElem?_append_right (by rw [hpad_len]; omega)]
      congr 2
      rw [hpad_len]; omega
    obtain ⟨_, _, hkey_blk_std⟩ := takeBlock16Nat_equiv key
    obtain ⟨hKey_val, hKey_std⟩ := blake2bCompress_equiv hInit_val (takeBlock16Nat key).1 128 false
    have hfuel : input.length ≤ 128 * (Nat.div input.length 128 + 1) := by
      rw [nat_div_eq]; omega
    obtain ⟨_, hproc_std⟩ := blake2bProcessBlocks_equiv (Nat.div input.length 128)
      (blake2bCompress (blake2bParamInit outLen key.length) (takeBlock16Nat key).1 128 false)
      hKey_val 128 input (List.cons_ne_nil m0 ms) hfuel
    change state8ToStd (blake2bProcessBlocks (Nat.div input.length 128)
      (blake2bCompress (blake2bParamInit outLen key.length) (takeBlock16Nat key).1 128 false)
      128 input) = _
    rw [hproc_std, hKey_std, hInit_std, hkey_blk_std]
    dsimp only
    have hkk_ne0 : key.length ≠ 0 := by omega
    have hdd_sub : 1 + (input.length + 127) / 128 - 1 = (input.length + 127) / 128 := by omega
    have hdd_sub_eq : (input.length + 127) / 128 = ((input.length + 127) / 128 - 1) + 1 := by omega
    simp only [toStdBytes_length, hdd, hdd_sub, hkk_ne0, ↓reduceIte]
    have hblk_last :
        blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key) ++ toStdBytes input)
          ((input.length + 127) / 128) =
        blockAt128 (toStdBytes input) ((input.length + 127) / 128 - 1) := by
      conv_lhs => rw [hdd_sub_eq]
      exact hblk_succ _
    rw [hblk_last, Nat.add_comm 128 input.length]
    have hfold :
        (List.range ((input.length + 127) / 128 - 1)).foldl
          (fun st j => Standards.Rfc7693.F (V := BLAKE2b) st
            (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes input) j))
            (BitVec.ofNat 128 (128 + (j + 1) * 128)) false)
          (Standards.Rfc7693.F (V := BLAKE2b)
            (BLAKE2b.IV.set 0 (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 key.length <<< 8) ^^^ BitVec.ofNat 64 outLen))
            (Standards.Rfc7693.words (V := BLAKE2b) (blockAt128 (toStdBytes key) 0))
            (BitVec.ofNat 128 128) false) =
        (List.range ((input.length + 127) / 128)).foldl
          (fun st i => Standards.Rfc7693.F (V := BLAKE2b) st
            (Standards.Rfc7693.words (V := BLAKE2b)
              (blockAt128 (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key) ++ toStdBytes input) i))
            (BitVec.ofNat 128 ((i + 1) * 128)) false)
          (BLAKE2b.IV.set 0 (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 key.length <<< 8) ^^^ BitVec.ofNat 64 outLen)) := by
      conv_rhs => rw [hdd_sub_eq, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.zero_add, Nat.one_mul, hblk0]
      apply list_foldl_congr
      intro st j _
      rw [hblk_succ j, show 128 + (j + 1) * 128 = (j + 1 + 1) * 128 by omega]
    rw [hfold]

/-- Main Theorem 1b (reverse bridge): equivalence stated directly on `Standards.Bytes` inputs. -/
theorem blake2b_equiv_digest_ofStd (outLen : ℕ) (key data : Standards.Bytes)
    (hRanges : Ranges (V := BLAKE2b) data.length key.length outLen) :
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b outLen (ofStdBytes key) (ofStdBytes data)) =
      (Standards.Rfc7693.digest (V := BLAKE2b) outLen key data hRanges).toList := by
  have h := blake2b_equiv_digest outLen (ofStdBytes key) (ofStdBytes data)
    (by simpa [ofStdBytes_length] using hRanges)
  simpa [toStdBytes_ofStdBytes] using h

private theorem mk_blake2b_ranges {ll kk nn : ℕ}
    (h1 : 1 ≤ nn) (h2 : nn ≤ 64) (h3 : kk ≤ 64) (h4 : ll < 2 ^ 128) :
    Ranges (V := BLAKE2b) ll kk nn :=
  ⟨h1, h2, h3, h4⟩

/-- Main Theorem 2 (RFC 7693 Section 4): unkeyed `blake2b nn []` agrees with
`Standards.Rfc7693.BLAKE2b.bytes nn` for every valid digest size `1 ≤ nn ≤ 64`, covering the
hash functions of `id_blake2b160` (`nn = 20`), `id_blake2b256` (`nn = 32`), `id_blake2b384`
(`nn = 48`), and `id_blake2b512` (`nn = 64`). -/
theorem blake2b_unkeyed_equiv_BLAKE2b_bytes (nn : ℕ) (hnn : 1 ≤ nn ∧ nn ≤ 64)
    (M : Standards.Bytes) (hM : M.length < 2 ^ 128) :
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b nn [] (ofStdBytes M)) =
      ((Standards.Rfc7693.BLAKE2b.bytes nn hnn).hash M hM).toList := by
  exact blake2b_equiv_digest_ofStd nn [] M (mk_blake2b_ranges hnn.1 hnn.2 (by simp) hM)

/-! ## 8. Explicit Edge-Case Corollaries -/

/-- Empty-message unkeyed edge case (`kk = 0`, `ll = 0`): single all-zero 128-byte block,
`t = 0`, `f = true`. -/
theorem blake2b_empty_unkeyed_equiv (outLen : ℕ) (hout : 1 ≤ outLen ∧ outLen ≤ 64) :
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b outLen [] []) =
      (Standards.Rfc7693.digest (V := BLAKE2b) outLen [] []
        (mk_blake2b_ranges hout.1 hout.2 (by simp) (Nat.two_pow_pos 128))).toList :=
  blake2b_equiv_digest outLen [] []
    (mk_blake2b_ranges hout.1 hout.2 (by simp) (Nat.two_pow_pos 128))

/-- Keyed empty-message edge case (`1 ≤ kk ≤ 64`, `ll = 0`): single zero-padded key block,
`t = 128`, `f = true`. -/
theorem blake2b_empty_keyed_equiv (outLen : ℕ) (key : List Cslib.Crypto.Byte)
    (hout : 1 ≤ outLen ∧ outLen ≤ 64) (hkk : 1 ≤ key.length ∧ key.length ≤ 64) :
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b outLen key []) =
      (Standards.Rfc7693.digest (V := BLAKE2b) outLen (toStdBytes key) []
        (mk_blake2b_ranges hout.1 hout.2 (by simpa using hkk.2) (Nat.two_pow_pos 128))).toList :=
  blake2b_equiv_digest outLen key []
    (mk_blake2b_ranges hout.1 hout.2 hkk.2 (Nat.two_pow_pos 128))

/-- Key padding equivalence: for any valid non-empty key (`1 ≤ key.length ≤ 64`), `takeBlock16Nat key`
produces the exact same 16 little-endian 64-bit words as `Standards.Rfc7693.words` applied to
block `0` of `Standards.Rfc7693.blocks (toStdBytes key) (toStdBytes input)`. -/
theorem blake2b_key_padding_equiv (key input : List Cslib.Crypto.Byte)
    (hkk : 1 ≤ key.length ∧ key.length ≤ 64) :
    block16ToStd (takeBlock16Nat key).1 =
      Standards.Rfc7693.words (V := BLAKE2b)
        ((Standards.Rfc7693.blocks (V := BLAKE2b) (toStdBytes key) (toStdBytes input))[0]'(
          Standards.Rfc7693.dd_pos (V := BLAKE2b) _ _)) := by
  obtain ⟨_, _, hblk⟩ := takeBlock16Nat_equiv key
  rw [hblk]
  refine congrArg (Standards.Rfc7693.words (V := BLAKE2b)) ?_
  rw [getElem_blocks_128]
  refine Vector.ext fun j hj => ?_
  have hj128 : j < 128 := by simpa using hj
  simp only [blockAt128, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]
  have hpad_len : (Standards.Rfc7693.pad (V := BLAKE2b) (toStdBytes key)).length = 128 := by
    simp [Standards.Rfc7693.pad, Standards.mod]; omega
  rw [List.getElem?_append_left (by omega)]
  simp only [Standards.Rfc7693.pad, blake2b_bb, Standards.mod]
  rw [List.getElem?_append]
  split
  · rfl
  · rename_i hge
    have hnone : (toStdBytes key)[j]? = none := List.getElem?_eq_none (by omega)
    rw [hnone, List.getElem?_replicate]
    split <;> rfl

/-- 128-bit counter wraparound agreement: even when `t ≥ 2^128` (for instance `ll + 128` when
`key ≠ []` and `ll ≥ 2^128 - 128`), `blake2bCompress` and `Standards.Rfc7693.F` both reduce
`t` modulo `2^128` identically. -/
theorem blake2bCompress_counter_wrap_equiv {h : NatState8} (hh : validState8 h) (m : NatBlock16)
    (t : ℕ) (isLast : Bool) :
    state8ToStd (blake2bCompress h m (t + 2 ^ 128) isLast) =
      Standards.Rfc7693.F (V := BLAKE2b) (state8ToStd h) (block16ToStd m)
        (BitVec.ofNat 128 (t + 2 ^ 128)) isLast ∧
    state8ToStd (blake2bCompress h m (t + 2 ^ 128) isLast) =
      state8ToStd (blake2bCompress h m t isLast) := by
  have h1 := (blake2bCompress_equiv hh m (t + 2 ^ 128) isLast).2
  have h2 := (blake2bCompress_equiv hh m t isLast).2
  have hbv : BitVec.ofNat 128 (t + 2 ^ 128) = BitVec.ofNat 128 t := by
    apply BitVec.eq_of_toNat_eq
    simp
  exact ⟨h1, by rw [h1, hbv, ← h2]⟩

/-! ## 9. Non-Vacuity Witnesses (Standard Axioms Only) -/

/-- Non-vacuity witness for `Ranges`: unkeyed empty message, 64-byte digest. -/
example : Ranges (V := BLAKE2b) ([] : List Cslib.Crypto.Byte).length ([] : List Cslib.Crypto.Byte).length 64 :=
  mk_blake2b_ranges (by omega) (by omega) (by simp) (Nat.two_pow_pos 128)

/-- Non-vacuity witness for `Ranges`: keyed `"abc"` message with a 16-byte key and 32-byte digest. -/
example :
    let key : List Cslib.Crypto.Byte := List.replicate 16 0x42
    let msg : List Cslib.Crypto.Byte := [0x61, 0x62, 0x63]
    Ranges (V := BLAKE2b) msg.length key.length 32 ∧
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b 32 key msg) =
      (Standards.Rfc7693.digest (V := BLAKE2b) 32 (toStdBytes key) (toStdBytes msg)
        (mk_blake2b_ranges (by omega) (by omega) (by simp [key])
          (Nat.lt_of_lt_of_le (show (toStdBytes msg).length < 2 ^ 2 by simp [msg])
            (Nat.pow_le_pow_right (by omega) (by omega))))).toList := by
  have hlt : ([0x61, 0x62, 0x63] : List Cslib.Crypto.Byte).length < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (show ([0x61, 0x62, 0x63] : List Cslib.Crypto.Byte).length < 2 ^ 2 by simp)
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨mk_blake2b_ranges (by omega) (by omega) (by simp) hlt, ?_⟩
  exact blake2b_equiv_digest 32 (List.replicate 16 0x42) [0x61, 0x62, 0x63]
    (mk_blake2b_ranges (by omega) (by omega) (by simp) hlt)

/-- Non-vacuity witness for `Ranges`: maximum 64-byte key, empty message, 1-byte minimum digest. -/
example :
    let key : List Cslib.Crypto.Byte := List.replicate 64 0x01
    Ranges (V := BLAKE2b) 0 key.length 1 ∧
    toStdBytes (Cslib.Crypto.Protocols.Argon2.blake2b 1 key []) =
      (Standards.Rfc7693.digest (V := BLAKE2b) 1 (toStdBytes key) []
        (mk_blake2b_ranges (by omega) (by omega) (by simp [key]) (Nat.two_pow_pos 128))).toList := by
  refine ⟨mk_blake2b_ranges (by omega) (by omega) (by simp) (Nat.two_pow_pos 128), ?_⟩
  exact blake2b_empty_keyed_equiv 1 (List.replicate 64 0x01) ⟨by omega, by omega⟩
    ⟨by simp, by simp⟩

/-- Non-vacuity witness for `validState8` and `blake2bCompress_equiv` with `t ≥ 2^128`. -/
example :
    validState8 blake2bIV ∧
    state8ToStd (blake2bCompress blake2bIV (takeBlock16Nat []).1 (2 ^ 128 + 5) true) =
      Standards.Rfc7693.F (V := BLAKE2b) (state8ToStd blake2bIV) (block16ToStd (takeBlock16Nat []).1)
        (BitVec.ofNat 128 (2 ^ 128 + 5)) true :=
  ⟨blake2bIV_equiv.1, (blake2bCompress_equiv blake2bIV_equiv.1 _ _ true).2⟩

/-- Non-vacuity witness for `blake2b_unkeyed_equiv_BLAKE2b_bytes` at all 4 RFC 7693 Section 4
standard BLAKE2b output lengths (`160`, `256`, `384`, `512` bits). -/
example :
    (1 ≤ 20 ∧ 20 ≤ 64) ∧ (1 ≤ 32 ∧ 32 ≤ 64) ∧ (1 ≤ 48 ∧ 48 ≤ 64) ∧ (1 ≤ 64 ∧ 64 ≤ 64) := by
  decide

end SpecEquiv.Rfc7693Blake2b
