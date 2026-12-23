/-
Equivalence proofs between `Cslib.Crypto.Curve25519` (`CslibFrontier`) and
`Standards.Rfc7748` (upstream reference formalization:
Copyright (c) 2026 Anthropic PBC, licensed under MIT OR CC0-1.0,
commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).
-/

import CslibFrontier.Crypto.Primitives.Curves.Curve25519
import SpecEquiv.Basic
import Standards.Field.Lemmas
import Standards.Rfc7748
import Standards.Rfc7748.Requirements

/-!
# RFC 7748 (X25519) Specification Equivalence

This module proves functional equivalence between `Cslib.Crypto.Curve25519` (`CslibFrontier`) and
the normative reference definitions in `Standards.Rfc7748` (RFC 7748 Sections 4.1, 5, and 6.1):

* Field prime `p = 2 ^ 255 - 19`, curve coefficients `(A = 486662, B = 1)`, ladder constant
  `a24 = 121665`, `PermittedA` predicate, and base point `u`-coordinate `U(P) = 9`.
* Explicit formal characterization of the RFC 7748 Section 4.1 / Verified Technical Erratum 4730
  sign divergence on `V(P)` (`basePointV = -curve25519.P.2 mod p25519`), which does not affect
  X25519.
* Little-endian byte decoding (`bytesToNatLE` vs `Standards.natOfBytesLE`, reusing
  `SpecEquiv.bytesToNatLE_eq_natOfBytesLE`), `u`-coordinate decoding (`decodeUCoordinate` vs
  `decodeUCoordinate25519`, including MSB bit-255 masking and `NonCanonical25519` reduction modulo
  `p25519`), scalar clamping (`decodeScalar25519` vs `Standards.Rfc7748.decodeScalar25519`), and
  `u`-coordinate encoding (`encodeUCoordinate` vs `Standards.GF.bytesLE 32`).
* Conditional swap (`cswapState` vs `Standards.Rfc7748.cswap 255`) and the 255-round Montgomery
  ladder (`montgomeryLadder` vs `Standards.Rfc7748.ladder 255 a24_25519`).
* End-to-end `x25519` vs `Standards.Rfc7748.X25519`, basepoint encoding `x25519Base` vs
  `base25519`, public key derivation `x25519KeyGen` vs `publicKey25519`, RBG key generation, and
  the Section 6.1 all-zero shared-secret check (`allZero32` vs `isAllZero` / `sharedSecret25519`).
-/

namespace SpecEquiv.Rfc7748X25519

open Cslib.Crypto
open Cslib.Crypto.Curve25519
open SpecEquiv

/-! ### Representation bridges built on `SpecEquiv.Basic` -/

/-- Convert a fixed-length `Vector Standards.Byte n` to `List Cslib.Crypto.Byte`. -/
def vecToCslib {n : Nat} (v : Vector Standards.Byte n) : List Cslib.Crypto.Byte :=
  stdBytesToCslib v.toList

/-- Convert an exact-length `List Cslib.Crypto.Byte` to `Vector Standards.Byte n`. -/
def cslibToVec {n : Nat} (xs : List Cslib.Crypto.Byte) (h : xs.length = n) :
    Vector Standards.Byte n :=
  ⟨(cslibBytesToStd xs).toArray, by simp [h]⟩

@[simp] theorem length_vecToCslib {n : Nat} (v : Vector Standards.Byte n) :
    (vecToCslib v).length = n := by
  simp [vecToCslib]

@[simp] theorem vecToCslib_cslibToVec {n : Nat} (xs : List Cslib.Crypto.Byte)
    (h : xs.length = n) : vecToCslib (cslibToVec xs h) = xs := by
  simp [vecToCslib, cslibToVec]

@[simp] theorem cslibToVec_vecToCslib {n : Nat} (v : Vector Standards.Byte n) :
    cslibToVec (vecToCslib v) (length_vecToCslib v) = v := by
  apply Vector.toList_inj.mp
  simp [cslibToVec, vecToCslib]

/-- Embed `Standards.Rfc7748.F25519` into `Cslib.Crypto.Curve25519.Fp25519`. -/
def f25519ToFp (x : Standards.Rfc7748.F25519) : Fp25519 :=
  (x.val : Fp25519)

/-- Embed `Cslib.Crypto.Curve25519.Fp25519` into `Standards.Rfc7748.F25519`. -/
def fpToF25519 (x : Fp25519) : Standards.Rfc7748.F25519 :=
  Standards.GF.ofNat Standards.Rfc7748.p25519 x.val

private theorem f25519_val_lt (x : Standards.Rfc7748.F25519) :
    x.val < Cslib.Crypto.Curve25519.p25519 :=
  Standards.GF.val_lt x

@[simp] theorem f25519ToFp_val (x : Standards.Rfc7748.F25519) : (f25519ToFp x).val = x.val := by
  rw [f25519ToFp, ZMod.val_natCast, Nat.mod_eq_of_lt (f25519_val_lt x)]

@[simp] theorem fpToF25519_val (x : Fp25519) : (fpToF25519 x).val = x.val := by
  change x.val % Standards.Rfc7748.p25519 = x.val
  exact Nat.mod_eq_of_lt x.val_lt

@[simp] theorem fpToF25519_f25519ToFp (x : Standards.Rfc7748.F25519) :
    fpToF25519 (f25519ToFp x) = x := by
  apply Standards.GF.ext
  simp

@[simp] theorem f25519ToFp_fpToF25519 (x : Fp25519) :
    f25519ToFp (fpToF25519 x) = x := by
  apply ZMod.val_injective
  simp

/-! ### RFC 7748 Section 4.1 & Section 5 constants and curve parameters -/

/-- Exact equality of the Curve25519 field prime `p = 2 ^ 255 - 19`. -/
theorem p25519_eq : Cslib.Crypto.Curve25519.p25519 = Standards.Rfc7748.p25519 :=
  rfl

/-- Exact equality of the Montgomery curve parameter `A = 486662`. -/
theorem curve25519_A_eq :
    Cslib.Crypto.Curve25519.curve25519.A = f25519ToFp Standards.Rfc7748.curve25519.A := by
  apply ZMod.val_injective
  decide +kernel

/-- Exact equality of the Montgomery curve parameter `B = 1`. -/
theorem curve25519_B_eq :
    Cslib.Crypto.Curve25519.curve25519.B = f25519ToFp Standards.Rfc7748.curve25519.B := by
  apply ZMod.val_injective
  decide +kernel

/-- Curve25519's `A` satisfies `Standards.Rfc7748.PermittedA` (`A ≠ -2 ∧ A ≠ 2`), matching
`montgomeryA_add_two_ne_zero` and `montgomeryA_sub_two_ne_zero`. -/
theorem curve25519_permittedA :
    Standards.Rfc7748.PermittedA Standards.Rfc7748.curve25519.A := by
  constructor <;> decide +kernel

/-- Exact equality of the Montgomery ladder constant `a24 = 121665`. -/
theorem a24_eq : Cslib.Crypto.Curve25519.a24 = Standards.Rfc7748.a24_25519.val := by
  decide +kernel

/-- Exact equality of the base point `u`-coordinate `U(P) = 9`. -/
theorem basePointU_eq :
    Cslib.Crypto.Curve25519.basePointU = Standards.Rfc7748.curve25519.P.1.val := by
  decide +kernel

/-- Concrete divergence on `V(P)` (RFC 7748 Section 4.1 + Verified Technical Erratum 4730):
`Cslib.Crypto.Curve25519.basePointV` uses the pre-erratum value `14781619...`, whereas
`Standards.Rfc7748.curve25519.P.2` uses Erratum 4730's negated value `43114425...`. -/
theorem basePointV_ne_std :
    Cslib.Crypto.Curve25519.basePointV ≠ Standards.Rfc7748.curve25519.P.2.val := by
  decide +kernel

/-- The two `V(P)` values are exact additive inverses modulo `p25519`. -/
theorem basePointV_add_std_eq_p25519 :
    Cslib.Crypto.Curve25519.basePointV + Standards.Rfc7748.curve25519.P.2.val =
      Cslib.Crypto.Curve25519.p25519 := by
  decide +kernel

/-- In `Fp25519`, `basePointV = -(curve25519.P.2)`. -/
theorem basePointV_eq_neg_std :
    (Cslib.Crypto.Curve25519.basePointV : Fp25519) =
      -(f25519ToFp Standards.Rfc7748.curve25519.P.2) := by
  apply eq_neg_of_add_eq_zero_left
  rw [f25519ToFp, ← Nat.cast_add, basePointV_add_std_eq_p25519, ZMod.natCast_self]

/-! ### RFC 7748 Section 5 codecs (`decodeLittleEndian`, `decodeUCoordinate`, `decodeScalar25519`, `encodeUCoordinate`) -/

/-- Little-endian byte-string decoding agrees identically on all `Standards.Bytes` lists. -/
theorem decodeLittleEndian_eq (xs : Standards.Bytes) :
    Cslib.Crypto.bytesToNatLE (stdBytesToCslib xs) = Standards.natOfBytesLE xs := by
  simp

private theorem toList_set_last_32 (u : Vector Standards.Byte 32) (b : Standards.Byte) :
    (u.set 31 b).toList = u.toList.take 31 ++ [b] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [Vector.getElem_toList, Vector.getElem_set]
    by_cases h31 : i = 31
    · subst h31
      simp [List.getElem_append_right]
    · have hi31 : i < 31 := by simp at hi1; omega
      simp [Ne.symm h31, List.getElem_append_left, hi31]

private theorem toList_eq_take_31_append_last (u : Vector Standards.Byte 32) :
    u.toList = u.toList.take 31 ++ [u[31]] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases h31 : i = 31
    · subst h31
      simp [List.getElem_append_right]
    · have hi31 : i < 31 := by simp at hi1; omega
      simp [List.getElem_append_left, hi31]

private theorem byte_and_0x7f_toNat (b : Standards.Byte) :
    (b &&& (0x7f : Standards.Byte)).toNat = b.toNat % 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_and, Nat.testBit_and, show (128 : Nat) = 2 ^ 7 by decide,
    Nat.testBit_mod_two_pow, show (0x7f : Standards.Byte).toNat = 127 from rfl]
  by_cases hi : i < 7
  · have h : Nat.testBit 127 i = true := by
      interval_cases i <;> decide
    simp [hi, h]
  · have h : Nat.testBit 127 i = false := by
      apply Nat.testBit_lt_two_pow
      calc (127 : Nat) < 2 ^ 7 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [hi, h]

/-- `decodeUCoordinate` agrees unconditionally with `Standards.Rfc7748.decodeUCoordinate25519`
on all 32-byte inputs (masking MSB bit 255 and reducing non-canonical values modulo `p25519`). -/
theorem decodeUCoordinate_eq (u : Vector Standards.Byte 32) :
    Cslib.Crypto.Curve25519.decodeUCoordinate (vecToCslib u) =
      (Standards.Rfc7748.decodeUCoordinate25519 u).val := by
  unfold Cslib.Crypto.Curve25519.decodeUCoordinate Standards.Rfc7748.decodeUCoordinate25519
  change (Cslib.Crypto.bytesToNatLE (vecToCslib u) % 2 ^ 255) % p25519 =
    Standards.natOfBytesLE (u.set 31 (u[31] &&& 0x7f)).toList % p25519
  congr 1
  rw [← decodeLittleEndian_eq]
  unfold vecToCslib stdBytesToCslib
  conv_lhs => rw [toList_eq_take_31_append_last u]
  rw [toList_set_last_32]
  simp only [List.map_append, List.map_cons, List.map_nil, bytesToNatLE_append,
    bytesToNatLE_cons, bytesToNatLE_nil, mul_zero, add_zero, List.length_map,
    List.length_take, Vector.length_toList, show min 31 32 = 31 by decide, val_stdByteToCslib,
    byte_and_0x7f_toNat]
  set lo := Cslib.Crypto.bytesToNatLE (List.map stdByteToCslib (u.toList.take 31))
  have hlo : lo < 256 ^ 31 := by
    simpa [lo] using Cslib.Crypto.bytesToNatLE_lt_pow (List.map stdByteToCslib (u.toList.take 31))
  have h255 : (2 : Nat) ^ 255 = 256 ^ 31 * 128 := by decide +kernel
  have hrem_lt : lo + 256 ^ 31 * (u[31].toNat % 128) < 2 ^ 255 := by
    have hm : u[31].toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    rw [h255]
    have hmul : 256 ^ 31 * (u[31].toNat % 128 + 1) ≤ 256 ^ 31 * 128 :=
      Nat.mul_le_mul_left _ hm
    omega
  have hsplit : lo + 256 ^ 31 * u[31].toNat =
      (lo + 256 ^ 31 * (u[31].toNat % 128)) + 2 ^ 255 * (u[31].toNat / 128) := by
    have hdm := Nat.div_add_mod u[31].toNat 128
    rw [h255]
    have hmul : 256 ^ 31 * u[31].toNat =
        256 ^ 31 * (128 * (u[31].toNat / 128) + u[31].toNat % 128) := by rw [hdm]
    rw [hmul]
    ring
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

/-- List-direction form of `decodeUCoordinate` equivalence under the length-32 precondition. -/
theorem decodeUCoordinate_eq_of_length {u : List Cslib.Crypto.Byte} (hu : u.length = 32) :
    Cslib.Crypto.Curve25519.decodeUCoordinate u =
      (Standards.Rfc7748.decodeUCoordinate25519 (cslibToVec u hu)).val := by
  simpa [vecToCslib_cslibToVec] using decodeUCoordinate_eq (cslibToVec u hu)

/-- Non-canonical `u`-coordinates satisfying `Standards.Rfc7748.NonCanonical25519`
(`2 ^ 255 - 19 ≤ n ≤ 2 ^ 255 - 1`) are reduced modulo `p25519` identically by both specs. -/
theorem decodeUCoordinate_nonCanonical_eq {n : Nat} (hnc : Standards.Rfc7748.NonCanonical25519 n) :
    Cslib.Crypto.Curve25519.decodeUCoordinate (Cslib.Crypto.natToBytesLE 32 n) =
      n - (2 ^ 255 - 19) ∧
    (Standards.Rfc7748.decodeUCoordinate25519
      (cslibToVec (Cslib.Crypto.natToBytesLE 32 n) (Cslib.Crypto.length_natToBytesLE 32 n))).val =
      n - (2 ^ 255 - 19) := by
  rcases hnc with ⟨hlo, hhi⟩
  have hcslib : Cslib.Crypto.Curve25519.decodeUCoordinate (Cslib.Crypto.natToBytesLE 32 n) =
      n - (2 ^ 255 - 19) := by
    unfold Cslib.Crypto.Curve25519.decodeUCoordinate
    rw [Cslib.Crypto.bytesToNatLE_natToBytesLE]
    have hlt255 : n < 2 ^ 255 := by omega
    have hlt256 : n < 256 ^ 32 := lt_trans hlt255 (by decide +kernel)
    rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt255]
    have hp : p25519 = 2 ^ 255 - 19 := rfl
    have hsub_lt : n - p25519 < p25519 := by rw [hp]; omega
    have hdecomp : n = (n - p25519) + p25519 * 1 := by rw [hp]; omega
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt, hp]
  exact ⟨hcslib, (decodeUCoordinate_eq_of_length (Cslib.Crypto.length_natToBytesLE 32 n)).symm.trans hcslib⟩

private theorem clampByte0_eq_and_0xf8 (b : Standards.Byte) :
    clampByte0 (stdByteToCslib b) = stdByteToCslib (b &&& (0xf8 : Standards.Byte)) := by
  apply Fin.ext
  rw [clampByte0_val_eq_land, val_stdByteToCslib, val_stdByteToCslib, BitVec.toNat_and]
  rfl

private theorem clampByte31_eq_and_0x7f_or_0x40 (b : Standards.Byte) :
    clampByte31 (stdByteToCslib b) =
      stdByteToCslib ((b &&& (0x7f : Standards.Byte)) ||| (0x40 : Standards.Byte)) := by
  apply Fin.ext
  rw [clampByte31_val_eq_land_lor, val_stdByteToCslib, val_stdByteToCslib,
    BitVec.toNat_or, BitVec.toNat_and]
  rfl

/-- `decodeScalar25519` agrees unconditionally with `Standards.Rfc7748.decodeScalar25519`
on all 32-byte inputs. -/
theorem decodeScalar25519_eq (k : Vector Standards.Byte 32) :
    Cslib.Crypto.Curve25519.decodeScalar25519 (vecToCslib k) =
      Standards.Rfc7748.decodeScalar25519 k := by
  unfold Cslib.Crypto.Curve25519.decodeScalar25519 Standards.Rfc7748.decodeScalar25519
  rw [← Cslib.Crypto.Curve25519.bytesToNatLE_clampScalarBytes (length_vecToCslib k)]
  rw [← decodeLittleEndian_eq]
  congr 1
  apply List.ext_getElem
  · simp [vecToCslib]
  · intro i hi1 hi2
    simp only [clampScalarBytes, vecToCslib, stdBytesToCslib, List.getElem_mapIdx, List.getElem_map,
      Vector.getElem_toList, Vector.getElem_set]
    by_cases h0 : i = 0
    · subst h0
      simp [clampByte0_eq_and_0xf8]
    · by_cases h31 : i = 31
      · subst h31
        simp [clampByte31_eq_and_0x7f_or_0x40]
      · simp [h0, h31, Ne.symm h0, Ne.symm h31]

/-- List-direction form of `decodeScalar25519` equivalence under the length-32 precondition. -/
theorem decodeScalar25519_eq_of_length {k : List Cslib.Crypto.Byte} (hk : k.length = 32) :
    Cslib.Crypto.Curve25519.decodeScalar25519 k =
      Standards.Rfc7748.decodeScalar25519 (cslibToVec k hk) := by
  simpa [vecToCslib_cslibToVec] using decodeScalar25519_eq (cslibToVec k hk)

private theorem getElem_natToBytesLE (len n i : Nat) (hi : i < len) :
    ((Cslib.Crypto.natToBytesLE len n)[i]'(by simpa using hi)).val =
      (n / 256 ^ i) % 256 := by
  induction len generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [Cslib.Crypto.natToBytesLE]
    | succ j =>
      simp only [Cslib.Crypto.natToBytesLE, List.getElem_cons_succ]
      rw [ih (n / 256) j (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- `encodeUCoordinate` agrees unconditionally with `Standards.GF.bytesLE 32` on `F25519`. -/
theorem encodeUCoordinate_eq (x : Standards.Rfc7748.F25519) :
    Cslib.Crypto.Curve25519.encodeUCoordinate x.val = vecToCslib (x.bytesLE 32) := by
  unfold Cslib.Crypto.Curve25519.encodeUCoordinate Standards.GF.bytesLE Standards.bytesLE
  rw [Nat.mod_eq_of_lt (f25519_val_lt x)]
  apply List.ext_getElem
  · simp [vecToCslib]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa using hi1
    apply Fin.ext
    rw [getElem_natToBytesLE 32 x.val i hi]
    simp only [vecToCslib, stdBytesToCslib, List.getElem_map, Vector.getElem_toList,
      Vector.getElem_ofFn, val_stdByteToCslib, BitVec.extractLsb', BitVec.toNat_ofNat,
      BitVec.toNat_ofNatLT]
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]

/-- `encodeUCoordinate` agrees with `Standards.GF.bytesLE 32 ∘ Standards.GF.ofNat p25519`
for every natural number `u`. -/
theorem encodeUCoordinate_eq_ofNat (u : Nat) :
    Cslib.Crypto.Curve25519.encodeUCoordinate u =
      vecToCslib ((Standards.GF.ofNat Standards.Rfc7748.p25519 u).bytesLE 32) := by
  rw [← encodeUCoordinate_eq]
  unfold Cslib.Crypto.Curve25519.encodeUCoordinate
  change natToBytesLE 32 (u % p25519) = natToBytesLE 32 ((u % p25519) % p25519)
  rw [Nat.mod_mod]

/-! ### RFC 7748 Section 5 `cswap` and 255-round Montgomery ladder -/

private theorem f25519_val_add (x y : Standards.Rfc7748.F25519) :
    (x + y).val = fpAdd x.val y.val :=
  Standards.GF.val_add x y

private theorem f25519_val_sub (x y : Standards.Rfc7748.F25519) :
    (x - y).val = fpSub x.val y.val := by
  rw [Standards.GF.val_sub, fpSub, Nat.mod_eq_of_lt (f25519_val_lt x),
    Nat.mod_eq_of_lt (f25519_val_lt y)]
  have hy : y.val < p25519 := f25519_val_lt y
  change (p25519 - y.val + x.val) % p25519 = (x.val + p25519 - y.val) % p25519
  congr 1
  omega

private theorem f25519_val_mul (x y : Standards.Rfc7748.F25519) :
    (x * y).val = fpMul x.val y.val :=
  Standards.GF.val_mul x y

private theorem f25519_val_sq (x : Standards.Rfc7748.F25519) :
    (x ^ 2).val = fpSq x.val := by
  rw [Standards.GF.val_pow, fpSq, sq]
  rfl

private theorem f25519_val_inv (x : Standards.Rfc7748.F25519) :
    (x ^ (Standards.Rfc7748.p25519 - 2)).val = fpInv x.val := by
  rw [Standards.GF.val_pow, fpInv, Nat.powMod_def]
  rfl

private theorem cswapWords_zero {n : Nat} (x y : BitVec n) :
    Standards.Rfc7748.cswapWords 0 x y = (x, y) := by
  simp [Standards.Rfc7748.cswapWords, Standards.Rfc7748.mask]

private theorem cswapWords_one {n : Nat} (x y : BitVec n) :
    Standards.Rfc7748.cswapWords 1 x y = (y, x) := by
  have hm : Standards.Rfc7748.mask n 1 = BitVec.allOnes n := by
    simp [Standards.Rfc7748.mask, BitVec.neg_one_eq_allOnes]
  simp [Standards.Rfc7748.cswapWords, hm, ← BitVec.xor_assoc, BitVec.xor_comm y]
  simp [BitVec.xor_assoc]

/-- Functional characterization of `Standards.Rfc7748.cswap 255` on `F25519` for boolean swap bits. -/
theorem cswap_255_eq (cond : Bool) (x2 x3 : Standards.Rfc7748.F25519) :
    Standards.Rfc7748.cswap 255 cond.toNat x2 x3 = if cond then (x3, x2) else (x2, x3) := by
  have hp : Standards.Rfc7748.p25519 ≤ 2 ^ 255 := by decide +kernel
  have he (x : Standards.Rfc7748.F25519) :
      Standards.GF.ofNat Standards.Rfc7748.p25519 (BitVec.ofNat 255 x.val).toNat = x := by
    apply Standards.GF.ext
    change (x.val % 2 ^ 255) % Standards.Rfc7748.p25519 = x.val
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Standards.GF.val_lt x) hp),
      Nat.mod_eq_of_lt (Standards.GF.val_lt x)]
  cases cond
  · simp only [Standards.Rfc7748.cswap, Bool.toNat_false, cswapWords_zero, he,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [Standards.Rfc7748.cswap, Bool.toNat_true, cswapWords_one, he, ↓reduceIte]

/-- Pairwise equivalence between `cswapState` and `Standards.Rfc7748.cswap 255`. -/
theorem cswapState_eq_cswap (cond : Bool)
    (x2 z2 x3 z3 : Standards.Rfc7748.F25519) (sw : Bool) :
    let st' := cswapState cond ⟨x2.val, z2.val, x3.val, z3.val, sw⟩
    let (x2', x3') := Standards.Rfc7748.cswap 255 cond.toNat x2 x3
    let (z2', z3') := Standards.Rfc7748.cswap 255 cond.toNat z2 z3
    st' = ⟨x2'.val, z2'.val, x3'.val, z3'.val, sw⟩ := by
  dsimp only []
  rw [cswap_255_eq, cswap_255_eq]
  cases cond <;> simp [cswapState]

private def StateRel (s : Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 ×
    Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 × Nat) (st : LadderState) : Prop :=
  s.1.val = st.x2 ∧ s.2.1.val = st.z2 ∧ s.2.2.1.val = st.x3 ∧ s.2.2.2.1.val = st.z3 ∧
    s.2.2.2.2 = st.swap.toNat

private theorem shiftRight_and_one_eq_testBit_toNat (k t : Nat) :
    ((k >>> t) &&& 1) = (k.testBit t).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t) with h | h <;>
    simp [Nat.testBit_eq_decide_div_mod_eq, h]

private theorem xor_toNat_eq_bne_toNat (a b : Bool) :
    a.toNat ^^^ b.toNat = (a != b).toNat := by
  cases a <;> cases b <;> decide

private theorem ladderArith_x2 (x2 z2 : Standards.Rfc7748.F25519) :
    ((x2 + z2) ^ 2 * (x2 - z2) ^ 2).val =
      fpMul (fpSq (fpAdd x2.val z2.val)) (fpSq (fpSub x2.val z2.val)) := by
  simp only [f25519_val_mul, f25519_val_sq, f25519_val_add, f25519_val_sub]

private theorem ladderArith_z2 (x2 z2 : Standards.Rfc7748.F25519) :
    (((x2 + z2) ^ 2 - (x2 - z2) ^ 2) *
      ((x2 + z2) ^ 2 + Standards.Rfc7748.a24_25519 * ((x2 + z2) ^ 2 - (x2 - z2) ^ 2))).val =
      fpMul (fpSub (fpSq (fpAdd x2.val z2.val)) (fpSq (fpSub x2.val z2.val)))
        (fpAdd (fpSq (fpAdd x2.val z2.val))
          (fpMul a24 (fpSub (fpSq (fpAdd x2.val z2.val)) (fpSq (fpSub x2.val z2.val))))) := by
  simp only [f25519_val_mul, f25519_val_sq, f25519_val_add, f25519_val_sub, ← a24_eq]

private theorem ladderArith_x3 (x2 z2 x3 z3 : Standards.Rfc7748.F25519) :
    (((x3 - z3) * (x2 + z2) + (x3 + z3) * (x2 - z2)) ^ 2).val =
      fpSq (fpAdd (fpMul (fpSub x3.val z3.val) (fpAdd x2.val z2.val))
        (fpMul (fpAdd x3.val z3.val) (fpSub x2.val z2.val))) := by
  simp only [f25519_val_mul, f25519_val_sq, f25519_val_add, f25519_val_sub]

private theorem ladderArith_z3 (u x2 z2 x3 z3 : Standards.Rfc7748.F25519) :
    (u * ((x3 - z3) * (x2 + z2) - (x3 + z3) * (x2 - z2)) ^ 2).val =
      fpMul u.val (fpSq (fpSub (fpMul (fpSub x3.val z3.val) (fpAdd x2.val z2.val))
        (fpMul (fpAdd x3.val z3.val) (fpSub x2.val z2.val)))) := by
  simp only [f25519_val_mul, f25519_val_sq, f25519_val_add, f25519_val_sub]

private theorem ladderFinish_eq
    (s : Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 ×
      Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 × Nat)
    (st : LadderState) (h : StateRel s st) :
    let res := cswapState st.swap st
    fpMul res.x2 (fpInv res.z2) =
      ((Standards.Rfc7748.cswap 255 s.2.2.2.2 s.1 s.2.2.1).1 *
        (Standards.Rfc7748.cswap 255 s.2.2.2.2 s.2.1 s.2.2.2.1).1 ^
          (Standards.Rfc7748.p25519 - 2)).val := by
  rcases s with ⟨x2, z2, x3, z3, sw⟩
  rcases st with ⟨sx2, sz2, sx3, sz3, ssw⟩
  dsimp only [StateRel] at h
  rcases h with ⟨hx2, hz2, hx3, hz3, hsw⟩
  subst hx2 hz2 hx3 hz3 hsw
  dsimp only []
  rw [cswap_255_eq, cswap_255_eq]
  cases ssw <;>
    simp only [Bool.false_eq_true, ↓reduceIte, cswapState, f25519_val_mul, f25519_val_inv]

private theorem map_val_finRange_reverse (n : Nat) :
    (List.finRange n).reverse.map Fin.val = (List.range n).reverse := by
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem <;> simp

/-- Exact equivalence of the 255-round Montgomery ladder on every scalar `k : ℕ` and every
field element `u : Standards.Rfc7748.F25519`. -/
theorem montgomeryLadder_eq_ladder (k : Nat) (u : Standards.Rfc7748.F25519) :
    Cslib.Crypto.Curve25519.montgomeryLadder k u.val =
      (Standards.Rfc7748.ladder 255 Standards.Rfc7748.a24_25519 k u).val := by
  unfold Cslib.Crypto.Curve25519.montgomeryLadder
  dsimp only []
  rw [Nat.mod_eq_of_lt (f25519_val_lt u)]
  simp only [Standards.Rfc7748.ladder, bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, Id.run_pure]
  generalize hf : (fun (b : Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 ×
      Standards.Rfc7748.F25519 × Standards.Rfc7748.F25519 × Nat) (t : Fin 255) => _) = f
  have hstep : ∀ (t : Fin 255) (s) (st : LadderState),
      StateRel s st → StateRel (f s t) (ladderStep u.val st (k.testBit t.val)) := by
    intro t s st hrel
    subst hf
    rcases s with ⟨x2, z2, x3, z3, sw⟩
    rcases st with ⟨sx2, sz2, sx3, sz3, ssw⟩
    dsimp only [StateRel] at hrel
    rcases hrel with ⟨hx2, hz2, hx3, hz3, hsw⟩
    subst hx2 hz2 hx3 hz3 hsw
    dsimp only []
    rw [shiftRight_and_one_eq_testBit_toNat, xor_toNat_eq_bne_toNat,
      cswap_255_eq, cswap_255_eq]
    cases ssw <;> cases k.testBit t.val
    · simp only [Bool.false_bne, Bool.false_eq_true, ↓reduceIte, StateRel, ladderStep, cswapState]
      exact ⟨ladderArith_x2 x2 z2, ladderArith_z2 x2 z2,
        ladderArith_x3 x2 z2 x3 z3, ladderArith_z3 u x2 z2 x3 z3, trivial⟩
    · simp only [Bool.false_bne, ↓reduceIte, StateRel, ladderStep, cswapState]
      exact ⟨ladderArith_x2 x3 z3, ladderArith_z2 x3 z3,
        ladderArith_x3 x3 z3 x2 z2, ladderArith_z3 u x3 z3 x2 z2, trivial⟩
    · simp only [Bool.true_bne, Bool.not_false, ↓reduceIte, StateRel, ladderStep, cswapState]
      exact ⟨ladderArith_x2 x3 z3, ladderArith_z2 x3 z3,
        ladderArith_x3 x3 z3 x2 z2, ladderArith_z3 u x3 z3 x2 z2, trivial⟩
    · simp only [Bool.true_bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateRel, ladderStep, cswapState]
      exact ⟨ladderArith_x2 x2 z2, ladderArith_z2 x2 z2,
        ladderArith_x3 x2 z2 x3 z3, ladderArith_z3 u x2 z2 x3 z3, trivial⟩
  have hloop : ∀ (n : Nat) (L : List (Fin 255)),
      L.map Fin.val = (List.range n).reverse →
      ∀ (s) (st : LadderState), StateRel s st →
        StateRel (L.foldl f s) (ladderLoop u.val k n st) := by
    intro n
    induction n with
    | zero =>
      intro L hL s st hrel
      cases L with
      | nil => exact hrel
      | cons _ _ => simp at hL
    | succ n ih =>
      intro L hL s st hrel
      cases L with
      | nil => simp [List.range_succ] at hL
      | cons t L' =>
        simp only [List.map_cons, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons.injEq] at hL
        rcases hL with ⟨ht, hL'⟩
        rw [List.foldl_cons, ladderLoop]
        have hrel' := hstep t s st hrel
        rw [ht] at hrel'
        exact ih L' hL' _ _ hrel'
  have hinit : StateRel ((1 : Standards.Rfc7748.F25519), (0 : Standards.Rfc7748.F25519),
      u, (1 : Standards.Rfc7748.F25519), 0) ⟨1, 0, u.val, 1, false⟩ := by
    dsimp only [StateRel]
    have h1 : (1 : Standards.Rfc7748.F25519).val = 1 := by
      change 1 % Standards.Rfc7748.p25519 = 1
      exact Nat.mod_eq_of_lt (by decide +kernel)
    have h0 : (0 : Standards.Rfc7748.F25519).val = 0 := by
      change 0 % Standards.Rfc7748.p25519 = 0
      exact Nat.zero_mod _
    exact ⟨h1, h0, rfl, h1, rfl⟩
  have hfin := hloop 255 (List.finRange 255).reverse (map_val_finRange_reverse 255) _ _ hinit
  exact ladderFinish_eq _ _ hfin

/-- Exact equivalence of `montgomeryLadder` and `Standards.Rfc7748.ladder 255` for arbitrary
natural numbers `k` and `u` (reducing `u` modulo `p25519`). -/
theorem montgomeryLadder_eq_ladder_nat (k u : Nat) :
    Cslib.Crypto.Curve25519.montgomeryLadder k u =
      (Standards.Rfc7748.ladder 255 Standards.Rfc7748.a24_25519 k
        (Standards.GF.ofNat Standards.Rfc7748.p25519 u)).val := by
  rw [← Cslib.Crypto.Curve25519.montgomeryLadder_mod_u k u]
  exact montgomeryLadder_eq_ladder k (Standards.GF.ofNat Standards.Rfc7748.p25519 u)

/-! ### End-to-end RFC 7748 Section 5 & Section 6.1 equivalence (`X25519`, keygen, all-zero check) -/

/-- **Main X25519 equivalence theorem**: on all 32-byte inputs `k` and `u`,
`Cslib.Crypto.Curve25519.x25519` agrees unconditionally with `Standards.Rfc7748.X25519`. -/
theorem x25519_eq_X25519 (k u : Vector Standards.Byte 32) :
    Cslib.Crypto.Curve25519.x25519 (vecToCslib k) (vecToCslib u) =
      vecToCslib (Standards.Rfc7748.X25519 k u) := by
  unfold Cslib.Crypto.Curve25519.x25519 Standards.Rfc7748.X25519
  rw [decodeScalar25519_eq, decodeUCoordinate_eq, montgomeryLadder_eq_ladder, encodeUCoordinate_eq]

/-- List-direction form of the main X25519 equivalence theorem under exact 32-byte length
preconditions (`k.length = 32` and `u.length = 32`). -/
theorem x25519_eq_X25519_of_length {k u : List Cslib.Crypto.Byte}
    (hk : k.length = 32) (hu : u.length = 32) :
    Cslib.Crypto.Curve25519.x25519 k u =
      vecToCslib (Standards.Rfc7748.X25519 (cslibToVec k hk) (cslibToVec u hu)) := by
  simpa [vecToCslib_cslibToVec] using x25519_eq_X25519 (cslibToVec k hk) (cslibToVec u hu)

/-- Exact equality of the encoded X25519 base point `9`. -/
theorem x25519Base_eq_base25519 :
    Cslib.Crypto.Curve25519.x25519Base = vecToCslib Standards.Rfc7748.base25519 := by
  rw [Cslib.Crypto.Curve25519.x25519Base, Cslib.Crypto.Curve25519.encodeUCoordinate,
    Nat.mod_eq_of_lt (by decide +kernel : Cslib.Crypto.Curve25519.basePointU < p25519)]
  apply List.ext_getElem
  · simp [vecToCslib]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa using hi1
    apply Fin.ext
    rw [getElem_natToBytesLE 32 basePointU i hi]
    simp only [vecToCslib, stdBytesToCslib, Standards.Rfc7748.base25519, List.getElem_map,
      Vector.getElem_toList, Vector.getElem_set, Vector.getElem_replicate, val_stdByteToCslib,
      Cslib.Crypto.Curve25519.basePointU]
    cases i with
    | zero => rfl
    | succ j =>
      have hpow : 256 ≤ 256 ^ (j + 1) := by
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left 256 (Nat.pos_of_ne_zero (by positivity))
      have hdiv : 9 / 256 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]

/-- Exact equivalence of RFC 7748 Section 6.1 public-key derivation (`x25519KeyGen` vs
`Standards.Rfc7748.publicKey25519`). -/
theorem x25519KeyGen_eq_publicKey25519 (a : Vector Standards.Byte 32) :
    Cslib.Crypto.Curve25519.x25519KeyGen (vecToCslib a) =
      vecToCslib (Standards.Rfc7748.publicKey25519 a) := by
  unfold Cslib.Crypto.Curve25519.x25519KeyGen Standards.Rfc7748.publicKey25519
  rw [x25519Base_eq_base25519, x25519_eq_X25519]

/-- List-direction form of public-key derivation equivalence under `a.length = 32`. -/
theorem x25519KeyGen_eq_publicKey25519_of_length {a : List Cslib.Crypto.Byte}
    (ha : a.length = 32) :
    Cslib.Crypto.Curve25519.x25519KeyGen a =
      vecToCslib (Standards.Rfc7748.publicKey25519 (cslibToVec a ha)) := by
  simpa [vecToCslib_cslibToVec] using x25519KeyGen_eq_publicKey25519 (cslibToVec a ha)

/-- Exact equivalence of `Standards.Rfc7748.keyGeneration25519` lifted over `vecToCslib`. -/
theorem keyGeneration25519_eq (random : Standards.RBG 32) :
    (Standards.Rfc7748.keyGeneration25519 random).map
      (fun p => (vecToCslib p.1, vecToCslib p.2)) =
    random.map (fun a => (vecToCslib a, Cslib.Crypto.Curve25519.x25519KeyGen (vecToCslib a))) := by
  cases random with
  | none => rfl
  | some a =>
    simp [Standards.Rfc7748.keyGeneration25519, x25519KeyGen_eq_publicKey25519]

private theorem foldl_or_eq_zero_iff (xs : Standards.Bytes) (acc : Standards.Byte) :
    xs.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ ∀ b ∈ xs, b = 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have hor : (acc ||| x) = 0 ↔ acc = 0 ∧ x = 0 := by
      constructor
      · intro h
        constructor <;> (
          apply BitVec.eq_of_getElem_eq
          intro i hi
          have h0i : (0 : Standards.Byte)[i]'hi = false := by
            rw [BitVec.getElem_eq_testBit_toNat, show (0 : Standards.Byte).toNat = 0 from rfl]
            exact Nat.zero_testBit i
          have hi' := congrArg (·[i]'hi) h
          rw [BitVec.getElem_or, h0i, Bool.or_eq_false_iff] at hi'
          rw [h0i]
          first | exact hi'.1 | exact hi'.2)
      · rintro ⟨rfl, rfl⟩
        simp
    rw [hor]
    simp [and_assoc]

/-- Exact equivalence of the RFC 7748 Section 6.1 all-zero check (`Standards.Rfc7748.isAllZero`
vs equality with `Cslib.Crypto.Curve25519.allZero32`) on all 32-byte strings. -/
theorem isAllZero_iff_eq_allZero32 (K : Vector Standards.Byte 32) :
    Standards.Rfc7748.isAllZero K.toList = true ↔
      vecToCslib K = Cslib.Crypto.Curve25519.allZero32 := by
  unfold Standards.Rfc7748.isAllZero
  rw [decide_eq_true_iff, foldl_or_eq_zero_iff]
  simp only [true_and]
  constructor
  · intro hall
    apply List.ext_getElem
    · simp [allZero32]
    · intro i hi1 hi2
      have hb : K.toList[i]'(by simpa using hi1) = 0 := hall _ (List.getElem_mem _)
      simp only [vecToCslib, stdBytesToCslib, allZero32, List.getElem_map,
        List.getElem_replicate, hb]
      rfl
  · intro heq b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hidx := congrArg (fun l => l[i]?) heq
    simp only [vecToCslib, stdBytesToCslib, allZero32, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_replicate,
      show i < 32 by simpa using hi, ↓reduceIte, Option.some.injEq] at hidx
    apply BitVec.eq_of_toNat_eq
    simpa [stdByteToCslib] using congrArg Fin.val hidx

/-- Exact equivalence between `Standards.Rfc7748.sharedSecret25519` (which performs the optional
RFC 7748 Section 6.1 all-zero check) and checking `x25519` against `allZero32`. -/
theorem sharedSecret25519_eq (a K_B : Vector Standards.Byte 32) :
    (Standards.Rfc7748.sharedSecret25519 a K_B).map vecToCslib =
      let K := Cslib.Crypto.Curve25519.x25519 (vecToCslib a) (vecToCslib K_B)
      if K = Cslib.Crypto.Curve25519.allZero32 then none else some K := by
  unfold Standards.Rfc7748.sharedSecret25519
  dsimp only []
  rw [x25519_eq_X25519]
  by_cases h : Standards.Rfc7748.isAllZero (Standards.Rfc7748.X25519 a K_B).toList = true
  · have h' := (isAllZero_iff_eq_allZero32 (Standards.Rfc7748.X25519 a K_B)).mp h
    simp [h, h']
  · have hfalse : Standards.Rfc7748.isAllZero (Standards.Rfc7748.X25519 a K_B).toList = false :=
      Bool.eq_false_iff.mpr h
    have hne : vecToCslib (Standards.Rfc7748.X25519 a K_B) ≠ allZero32 :=
      fun heq => h ((isAllZero_iff_eq_allZero32 _).mpr heq)
    simp [hfalse, hne]

/-! ### Concrete non-vacuity examples (standard axioms only) -/

/-- Non-vacuity witness for the 32-byte length preconditions of `x25519_eq_X25519_of_length`,
`decodeScalar25519_eq_of_length`, and `decodeUCoordinate_eq_of_length` (using RFC 7748 Section 5.2
Test Vector 1). -/
example :
    ∃ (k u : List Cslib.Crypto.Byte) (hk : k.length = 32) (hu : u.length = 32),
      Cslib.Crypto.Curve25519.x25519 k u =
        vecToCslib (Standards.Rfc7748.X25519 (cslibToVec k hk) (cslibToVec u hu)) := by
  let k : List Cslib.Crypto.Byte :=
    [0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d,
     0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
     0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
     0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4]
  let u : List Cslib.Crypto.Byte :=
    [0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb,
     0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
     0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
     0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c]
  exact ⟨k, u, rfl, rfl, x25519_eq_X25519_of_length rfl rfl⟩

/-- Non-vacuity witness for `decodeUCoordinate_nonCanonical_eq`: boundary non-canonical value
`2 ^ 255 - 19` decodes to `0` in both specifications. -/
example :
    ∃ n : Nat, Standards.Rfc7748.NonCanonical25519 n ∧
      Cslib.Crypto.Curve25519.decodeUCoordinate (Cslib.Crypto.natToBytesLE 32 n) = 0 ∧
      (Standards.Rfc7748.decodeUCoordinate25519
        (cslibToVec (Cslib.Crypto.natToBytesLE 32 n)
          (Cslib.Crypto.length_natToBytesLE 32 n))).val = 0 := by
  have hnc : Standards.Rfc7748.NonCanonical25519 (2 ^ 255 - 19) :=
    ⟨le_refl _, by decide +kernel⟩
  refine ⟨2 ^ 255 - 19, hnc, ?_⟩
  simpa using decodeUCoordinate_nonCanonical_eq hnc

/-- Non-vacuity witness for MSB bit-255 masking: setting bit 255 on `u = 9` leaves the decoded
coordinate equal to `9` in both specifications. -/
example :
    let uBytes := Cslib.Crypto.natToBytesLE 32 (2 ^ 255 + 9)
    Cslib.Crypto.Curve25519.decodeUCoordinate uBytes = 9 ∧
    (Standards.Rfc7748.decodeUCoordinate25519
      (cslibToVec uBytes (Cslib.Crypto.length_natToBytesLE 32 _))).val = 9 := by
  have h1 : Cslib.Crypto.Curve25519.decodeUCoordinate (Cslib.Crypto.natToBytesLE 32 (2 ^ 255 + 9)) = 9 := by
    rw [Nat.add_comm (2 ^ 255) 9, Cslib.Crypto.Curve25519.decodeUCoordinate_mask_msb 9]
    unfold Cslib.Crypto.Curve25519.decodeUCoordinate
    rw [Cslib.Crypto.bytesToNatLE_natToBytesLE,
      Nat.mod_eq_of_lt (by decide +kernel : 9 < 256 ^ 32),
      Nat.mod_eq_of_lt (by decide +kernel : 9 < 2 ^ 255),
      Nat.mod_eq_of_lt (by decide +kernel : 9 < p25519)]
  exact ⟨h1, (decodeUCoordinate_eq_of_length (Cslib.Crypto.length_natToBytesLE 32 _)).symm.trans h1⟩

/-- Non-vacuity witness for the all-zero rejection path of `sharedSecret25519_eq` (`u = 0` produces
`allZero32` / `none`). -/
example :
    let a : Vector Standards.Byte 32 := Standards.Rfc7748.base25519
    let zeroVec : Vector Standards.Byte 32 := Vector.replicate 32 0
    Cslib.Crypto.Curve25519.x25519 (vecToCslib a) (vecToCslib zeroVec) =
        Cslib.Crypto.Curve25519.allZero32 ∧
      Standards.Rfc7748.sharedSecret25519 a zeroVec = none := by
  have hcslib : Cslib.Crypto.Curve25519.x25519 (vecToCslib Standards.Rfc7748.base25519)
      (vecToCslib (Vector.replicate 32 0)) = Cslib.Crypto.Curve25519.allZero32 := by
    unfold Cslib.Crypto.Curve25519.x25519
    have hzero : ∀ n : Nat,
        Cslib.Crypto.bytesToNatLE (List.replicate n (0 : Cslib.Crypto.Byte)) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [List.replicate_succ, bytesToNatLE_cons, ih]
        rfl
    have hrep : vecToCslib (Vector.replicate 32 (0 : Standards.Byte)) =
        List.replicate 32 (0 : Cslib.Crypto.Byte) := by
      simp only [vecToCslib, stdBytesToCslib, Vector.toList_replicate, List.map_replicate]
      rfl
    have hdec : Cslib.Crypto.Curve25519.decodeUCoordinate
        (vecToCslib (Vector.replicate 32 0)) = 0 := by
      rw [hrep, Cslib.Crypto.Curve25519.decodeUCoordinate, hzero, Nat.zero_mod, Nat.zero_mod]
    rw [hdec, Cslib.Crypto.Curve25519.montgomeryLadder_zero_right]
    exact (Cslib.Crypto.Curve25519.encodeUCoordinate_eq_allZero32_iff 0).mpr rfl
  refine ⟨hcslib, ?_⟩
  have hsh := sharedSecret25519_eq Standards.Rfc7748.base25519 (Vector.replicate 32 0)
  rw [hcslib] at hsh
  simp only [↓reduceIte, Option.map_eq_none_iff] at hsh
  exact hsh

end SpecEquiv.Rfc7748X25519
