/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Primitives.Hash.SHA2
import Standards.Fips180.Fast

/-!
# SHA-512 Equivalence Bridge (`Cslib.Crypto.SHA2.sha512Bytes` vs `Standards.Fips180.SHA512.bytes`)

Establishes the byte representation bridge between `Cslib.Crypto.Byte` (`Fin (2 ^ 8)`) and
`Standards.Byte` (`BitVec 8`), and proves unconditionally that
`Standards.Fips180.SHA512.bytes` agrees with `Cslib.Crypto.SHA2.sha512Bytes` on every
byte string in the FIPS 180-4 SHA-512 domain (`msg.length < 2 ^ 125`).
-/

namespace SpecEquiv.Rfc9381Ecvrf

open Cslib.Crypto Cslib.Crypto.SHA2
open Standards Standards.Fips180

/-! ### 1. Byte-level representation bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToStd (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def stdToByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def bytesToStd (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map byteToStd

/-- Convert `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def stdToBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map stdToByte

@[simp] theorem byteToStd_toNat (b : Cslib.Crypto.Byte) : (byteToStd b).toNat = b.val := rfl
@[simp] theorem stdToByte_val (b : Standards.Byte) : (stdToByte b).val = b.toNat := rfl

@[simp] theorem stdToByte_byteToStd (b : Cslib.Crypto.Byte) : stdToByte (byteToStd b) = b := by
  ext; rfl

@[simp] theorem byteToStd_stdToByte (b : Standards.Byte) : byteToStd (stdToByte b) = b := by
  apply BitVec.eq_of_toNat_eq; rfl

@[simp] theorem stdToBytes_bytesToStd (bs : List Cslib.Crypto.Byte) :
    stdToBytes (bytesToStd bs) = bs := by
  simp [stdToBytes, bytesToStd, Function.comp_def]

@[simp] theorem bytesToStd_stdToBytes (bs : Standards.Bytes) :
    bytesToStd (stdToBytes bs) = bs := by
  simp [stdToBytes, bytesToStd, Function.comp_def]

@[simp] theorem length_bytesToStd (bs : List Cslib.Crypto.Byte) :
    (bytesToStd bs).length = bs.length := by
  simp [bytesToStd]

@[simp] theorem length_stdToBytes (bs : Standards.Bytes) :
    (stdToBytes bs).length = bs.length := by
  simp [stdToBytes]

@[simp] theorem bytesToStd_nil : bytesToStd [] = [] := rfl
@[simp] theorem bytesToStd_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    bytesToStd (b :: bs) = byteToStd b :: bytesToStd bs := rfl
@[simp] theorem bytesToStd_append (xs ys : List Cslib.Crypto.Byte) :
    bytesToStd (xs ++ ys) = bytesToStd xs ++ bytesToStd ys := List.map_append
@[simp] theorem bytesToStd_take (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    bytesToStd (bs.take n) = (bytesToStd bs).take n := by
  simp [bytesToStd, List.map_take]
@[simp] theorem bytesToStd_drop (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    bytesToStd (bs.drop n) = (bytesToStd bs).drop n := by
  simp [bytesToStd, List.map_drop]
@[simp] theorem bytesToStd_replicate (n : ℕ) (b : Cslib.Crypto.Byte) :
    bytesToStd (List.replicate n b) = List.replicate n (byteToStd b) := by
  simp [bytesToStd]

theorem bytesToStd_inj {xs ys : List Cslib.Crypto.Byte} (h : bytesToStd xs = bytesToStd ys) :
    xs = ys := by
  simpa using congrArg stdToBytes h

theorem stdToBytes_inj {xs ys : Standards.Bytes} (h : stdToBytes xs = stdToBytes ys) :
    xs = ys := by
  simpa using congrArg bytesToStd h

/-! ### 2. 64-bit word arithmetic bridge -/

private lemma mask64_eq_mod (n : ℕ) : n &&& 0xffffffffffffffff = n % 2 ^ 64 := by
  rw [show (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod n 64

private lemma testBit_mask64 (n i : ℕ) :
    (n &&& 0xffffffffffffffff).testBit i = (decide (i < 64) && n.testBit i) := by
  rw [mask64_eq_mod, Nat.testBit_mod_two_pow]

private lemma toNat_not_u64 (x : UInt64) :
    (~~~x).toNat = x.toNat ^^^ 0xffffffffffffffff := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hlt' : (~~~x).toNat < 2 ^ 64 := (~~~x).toBitVec.isLt
  by_cases hi : i < 64
  · have h1 : (0xffffffffffffffff : ℕ).testBit i = true := by
      rw [show (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    have h2 : (~~~x).toNat.testBit i = !(x.toNat.testBit i) := by
      change (~~~x.toBitVec).getLsbD i = !(x.toBitVec.getLsbD i)
      rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
    rw [Nat.testBit_xor, h1, h2]
    cases x.toNat.testBit i <;> rfl
  · have h1 : (0xffffffffffffffff : ℕ).testBit i = false := by
      rw [show (0xffffffffffffffff : ℕ) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hi
    rw [Nat.testBit_xor, h1,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]
    rfl

private lemma toNat_rotr_u64 (x : UInt64) (r : ℕ) (hr : 0 < r) (hr64 : r < 64) :
    ((x >>> UInt64.ofNat r) ||| (x <<< UInt64.ofNat (64 - r))).toNat =
      (((x.toNat >>> r) ||| (x.toNat <<< (64 - r))) &&& 0xffffffffffffffff) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hshr : (x >>> UInt64.ofNat r).toNat = x.toNat >>> r := by
    simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hr64]
  have hshl : (x <<< UInt64.ofNat (64 - r)).toNat = (x.toNat <<< (64 - r)) % 2 ^ 64 := by
    simp [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show 64 - r < 64 by omega)]
  rw [UInt64.toNat_or, hshr, hshl, testBit_mask64, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · simp [hi]
  · have hshr_lt : x.toNat >>> r < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have h0 : (x.toNat >>> r).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hshr_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, h0]

private lemma toNat_sigma0_u64 (x : UInt64) :
    (Fast.SHA512.σ0 x).toNat =
      (((x.toNat >>> 1) ||| (x.toNat <<< 63)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 8) ||| (x.toNat <<< 56)) &&& 0xffffffffffffffff) ^^^
      (x.toNat >>> 7) := by
  unfold Fast.SHA512.σ0
  have h1 := toNat_rotr_u64 x 1 (by decide) (by decide)
  have h8 := toNat_rotr_u64 x 8 (by decide) (by decide)
  have h7 : (x >>> 7).toNat = x.toNat >>> 7 := by
    simp [UInt64.toNat_shiftRight]
  rw [UInt64.toNat_xor, UInt64.toNat_xor, h7]
  simpa using congrArg₂ (· ^^^ ·) (congrArg₂ (· ^^^ ·) h1 h8) rfl

private lemma toNat_sigma1_u64 (x : UInt64) :
    (Fast.SHA512.σ1 x).toNat =
      (((x.toNat >>> 19) ||| (x.toNat <<< 45)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 61) ||| (x.toNat <<< 3)) &&& 0xffffffffffffffff) ^^^
      (x.toNat >>> 6) := by
  unfold Fast.SHA512.σ1
  have h19 := toNat_rotr_u64 x 19 (by decide) (by decide)
  have h61 := toNat_rotr_u64 x 61 (by decide) (by decide)
  have h6 : (x >>> 6).toNat = x.toNat >>> 6 := by
    simp [UInt64.toNat_shiftRight]
  rw [UInt64.toNat_xor, UInt64.toNat_xor, h6]
  simpa using congrArg₂ (· ^^^ ·) (congrArg₂ (· ^^^ ·) h19 h61) rfl

private lemma toNat_Sigma0_u64 (x : UInt64) :
    (Fast.SHA512.Sigma0 x).toNat =
      (((x.toNat >>> 28) ||| (x.toNat <<< 36)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 34) ||| (x.toNat <<< 30)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 39) ||| (x.toNat <<< 25)) &&& 0xffffffffffffffff) := by
  unfold Fast.SHA512.Sigma0
  have h28 := toNat_rotr_u64 x 28 (by decide) (by decide)
  have h34 := toNat_rotr_u64 x 34 (by decide) (by decide)
  have h39 := toNat_rotr_u64 x 39 (by decide) (by decide)
  rw [UInt64.toNat_xor, UInt64.toNat_xor]
  simpa using congrArg₂ (· ^^^ ·) (congrArg₂ (· ^^^ ·) h28 h34) h39

private lemma toNat_Sigma1_u64 (x : UInt64) :
    (Fast.SHA512.Sigma1 x).toNat =
      (((x.toNat >>> 14) ||| (x.toNat <<< 50)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 18) ||| (x.toNat <<< 46)) &&& 0xffffffffffffffff) ^^^
      (((x.toNat >>> 41) ||| (x.toNat <<< 23)) &&& 0xffffffffffffffff) := by
  unfold Fast.SHA512.Sigma1
  have h14 := toNat_rotr_u64 x 14 (by decide) (by decide)
  have h18 := toNat_rotr_u64 x 18 (by decide) (by decide)
  have h41 := toNat_rotr_u64 x 41 (by decide) (by decide)
  rw [UInt64.toNat_xor, UInt64.toNat_xor]
  simpa using congrArg₂ (· ^^^ ·) (congrArg₂ (· ^^^ ·) h14 h18) h41

private lemma toNat_add4_u64 (a b c d : UInt64) :
    (a + b + c + d).toNat = (a.toNat + b.toNat + c.toNat + d.toNat) &&& 0xffffffffffffffff := by
  rw [mask64_eq_mod]
  simp only [UInt64.toNat_add, Nat.mod_add_mod]

private lemma toNat_add5_u64 (a b c d e : UInt64) :
    (a + b + c + d + e).toNat =
      (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat) &&& 0xffffffffffffffff := by
  rw [mask64_eq_mod]
  simp only [UInt64.toNat_add, Nat.mod_add_mod]

private lemma toNat_add2_u64 (a b : UInt64) :
    (a + b).toNat = (a.toNat + b.toNat) &&& 0xffffffffffffffff := by
  rw [mask64_eq_mod, UInt64.toNat_add]

/-! ### 3. Schedule, rounds, and block compression equivalence -/

private lemma schedule_getElem_of_lt (M : Block 64) {n i : ℕ} (h : i < n) :
    (Fast.SHA512.schedule M n)[i] = (Fast.SHA512.schedule M (i + 1))[i] := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst e; rfl
    · rw [Fast.SHA512.schedule, Vector.getElem_push_lt (by omega), ih (by omega)]

private lemma sha512ScheduleRev_eq (M : Block 64) :
    ∀ k : ℕ, k ≤ 64 →
      Internal.sha512ScheduleRev (64 - k)
        (((Fast.SHA512.schedule M (16 + k)).toList.map UInt64.toNat).reverse) =
      (Fast.SHA512.schedule M 80).toList.map UInt64.toNat := by
  intro k _hk
  have hrec : ∀ m (k : ℕ), k + m = 64 →
      Internal.sha512ScheduleRev m
        (((Fast.SHA512.schedule M (16 + k)).toList.map UInt64.toNat).reverse) =
      (Fast.SHA512.schedule M 80).toList.map UInt64.toNat := by
    intro m
    induction m with
    | zero =>
      intro k _hk
      have hk64 : k = 64 := by omega
      subst hk64
      simp [Internal.sha512ScheduleRev]
    | succ m ih =>
      intro k _hk
      set W := Fast.SHA512.schedule M (16 + k) with hW_def
      have hlen : (W.toList.map UInt64.toNat).reverse.length = 16 + k := by
        simp [W]
      have hget : ∀ j (hj : j < 16 + k),
          ((W.toList.map UInt64.toNat).reverse)[j]'(by omega) = (W[16 + k - 1 - j]'(by omega)).toNat := by
        intro j hj
        simp [List.getElem_reverse]
      have hcons :
          ∃ rest,
            (W.toList.map UInt64.toNat).reverse =
              (W[16 + k - 1]'(by omega)).toNat ::
              (W[16 + k - 2]'(by omega)).toNat ::
              (W[16 + k - 3]'(by omega)).toNat ::
              (W[16 + k - 4]'(by omega)).toNat ::
              (W[16 + k - 5]'(by omega)).toNat ::
              (W[16 + k - 6]'(by omega)).toNat ::
              (W[16 + k - 7]'(by omega)).toNat ::
              (W[16 + k - 8]'(by omega)).toNat ::
              (W[16 + k - 9]'(by omega)).toNat ::
              (W[16 + k - 10]'(by omega)).toNat ::
              (W[16 + k - 11]'(by omega)).toNat ::
              (W[16 + k - 12]'(by omega)).toNat ::
              (W[16 + k - 13]'(by omega)).toNat ::
              (W[16 + k - 14]'(by omega)).toNat ::
              (W[16 + k - 15]'(by omega)).toNat ::
              (W[16 + k - 16]'(by omega)).toNat :: rest := by
        have h16 : 16 ≤ (W.toList.map UInt64.toNat).reverse.length := by omega
        rcases hL : (W.toList.map UInt64.toNat).reverse with
          _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8,
          _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | ⟨x16, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals rw [hL] at h16; simp only [List.length_nil, List.length_cons] at h16; try omega
        refine ⟨rest, ?_⟩
        have g (j : ℕ) (hj : j < 16) : (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 ::
            x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: rest)[j]'(by simp; omega) =
            (W[16 + k - (j + 1)]'(by omega)).toNat := by
          have h1 : (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 ::
              x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: rest)[j]? =
              some (W[16 + k - (j + 1)]'(by omega)).toNat := by
            rw [← hL, List.getElem?_eq_getElem (by omega), hget j (by omega)]
            simp only [show 16 + k - 1 - j = 16 + k - (j + 1) by omega]
          simpa [List.getElem?_eq_getElem (show j < (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 ::
              x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: rest).length by simp; omega)] using h1
        have e1 : x1 = (W[16 + k - 1]'(by omega)).toNat := g 0 (by decide)
        have e2 : x2 = (W[16 + k - 2]'(by omega)).toNat := g 1 (by decide)
        have e3 : x3 = (W[16 + k - 3]'(by omega)).toNat := g 2 (by decide)
        have e4 : x4 = (W[16 + k - 4]'(by omega)).toNat := g 3 (by decide)
        have e5 : x5 = (W[16 + k - 5]'(by omega)).toNat := g 4 (by decide)
        have e6 : x6 = (W[16 + k - 6]'(by omega)).toNat := g 5 (by decide)
        have e7 : x7 = (W[16 + k - 7]'(by omega)).toNat := g 6 (by decide)
        have e8 : x8 = (W[16 + k - 8]'(by omega)).toNat := g 7 (by decide)
        have e9 : x9 = (W[16 + k - 9]'(by omega)).toNat := g 8 (by decide)
        have e10 : x10 = (W[16 + k - 10]'(by omega)).toNat := g 9 (by decide)
        have e11 : x11 = (W[16 + k - 11]'(by omega)).toNat := g 10 (by decide)
        have e12 : x12 = (W[16 + k - 12]'(by omega)).toNat := g 11 (by decide)
        have e13 : x13 = (W[16 + k - 13]'(by omega)).toNat := g 12 (by decide)
        have e14 : x14 = (W[16 + k - 14]'(by omega)).toNat := g 13 (by decide)
        have e15 : x15 = (W[16 + k - 15]'(by omega)).toNat := g 14 (by decide)
        have e16 : x16 = (W[16 + k - 16]'(by omega)).toNat := g 15 (by decide)
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
      obtain ⟨rest, hrev⟩ := hcons
      rw [hrev, Internal.sha512ScheduleRev]
      dsimp only
      have hnew :
          (((((W[16 + k - 2]'(by omega)).toNat >>> 19 ||| (W[16 + k - 2]'(by omega)).toNat <<< 45) &&& 0xffffffffffffffff) ^^^
              (((W[16 + k - 2]'(by omega)).toNat >>> 61 ||| (W[16 + k - 2]'(by omega)).toNat <<< 3) &&& 0xffffffffffffffff) ^^^
              (W[16 + k - 2]'(by omega)).toNat >>> 6) +
            (W[16 + k - 7]'(by omega)).toNat +
            ((((W[16 + k - 15]'(by omega)).toNat >>> 1 ||| (W[16 + k - 15]'(by omega)).toNat <<< 63) &&& 0xffffffffffffffff) ^^^
              (((W[16 + k - 15]'(by omega)).toNat >>> 8 ||| (W[16 + k - 15]'(by omega)).toNat <<< 56) &&& 0xffffffffffffffff) ^^^
              (W[16 + k - 15]'(by omega)).toNat >>> 7) +
            (W[16 + k - 16]'(by omega)).toNat) &&& 0xffffffffffffffff =
          (Fast.SHA512.σ1 (W[16 + k - 2]'(by omega)) + W[16 + k - 7]'(by omega) +
            Fast.SHA512.σ0 (W[16 + k - 15]'(by omega)) + W[16 + k - 16]'(by omega)).toNat := by
        rw [toNat_add4_u64, toNat_sigma1_u64, toNat_sigma0_u64]
      rw [hnew, ← hrev]
      have hpush :
          (Fast.SHA512.σ1 (W[16 + k - 2]'(by omega)) + W[16 + k - 7]'(by omega) +
              Fast.SHA512.σ0 (W[16 + k - 15]'(by omega)) + W[16 + k - 16]'(by omega)).toNat ::
            (W.toList.map UInt64.toNat).reverse =
          ((Fast.SHA512.schedule M (16 + (k + 1))).toList.map UInt64.toNat).reverse := by
        rw [show 16 + (k + 1) = (16 + k) + 1 by omega, Fast.SHA512.schedule]
        dsimp only
        rw [dite_eq_right (by omega : ¬ (16 + k ≤ 15))]
        simp [W, Vector.toList_push, List.map_append, List.reverse_append]
      rw [hpush]
      exact ih (k + 1) (by omega)
  exact hrec (64 - k) k (by omega)

private lemma sha512KNat_eq : Internal.sha512KNat = Fast.SHA512.K.toList.map UInt64.toNat := by
  decide +kernel

private lemma sha512InitNat_eq :
    Internal.sha512InitNat = Fips180.SHA512.H0.toList.map BitVec.toNat := by
  decide +kernel

private lemma sha512Rounds_eq (W : Vector UInt64 80) :
    ∀ (k : ℕ) (_hk : k ≤ 80) (a b c d e f g h : UInt64),
      Internal.sha512Rounds a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
        ((Fast.SHA512.K.toList.map UInt64.toNat).drop k)
        ((W.toList.map UInt64.toNat).drop k) =
      let s := Fast.SHA512.rounds W ((List.finRange 80).drop k) a b c d e f g h
      [s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat,
        s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat] := by
  intro k _hk
  have hrec : ∀ m (k : ℕ), k + m = 80 →
      ∀ (a b c d e f g h : UInt64),
        Internal.sha512Rounds a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
          ((Fast.SHA512.K.toList.map UInt64.toNat).drop k)
          ((W.toList.map UInt64.toNat).drop k) =
        let s := Fast.SHA512.rounds W ((List.finRange 80).drop k) a b c d e f g h
        [s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat,
          s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat] := by
    intro m
    induction m with
    | zero =>
      intro k _hk a b c d e f g h
      have hk80 : k = 80 := by omega
      subst hk80
      rw [List.drop_of_length_le (by simp), List.drop_of_length_le (by simp),
        List.drop_of_length_le (by simp)]
      rfl
    | succ m ih =>
      intro k _hk a b c d e f g h
      have hklt : k < 80 := by omega
      have hKdrop : (Fast.SHA512.K.toList.map UInt64.toNat).drop k =
          (Fast.SHA512.K[k]'hklt).toNat :: (Fast.SHA512.K.toList.map UInt64.toNat).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have hWdrop : (W.toList.map UInt64.toNat).drop k =
          (W[k]'hklt).toNat :: (W.toList.map UInt64.toNat).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have hFdrop : (List.finRange 80).drop k =
          (⟨k, hklt⟩ : Fin 80) :: (List.finRange 80).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hKdrop, hWdrop, hFdrop, Internal.sha512Rounds, Fast.SHA512.rounds]
      dsimp only
      set T1 : UInt64 := h + Fast.SHA512.Sigma1 e + (e &&& f ^^^ ~~~e &&& g) + Fast.SHA512.K[k] + W[k]
      set T2 : UInt64 := Fast.SHA512.Sigma0 a + (a &&& b ^^^ a &&& c ^^^ b &&& c)
      have hch : (e.toNat &&& f.toNat) ^^^ ((e.toNat ^^^ 0xffffffffffffffff) &&& g.toNat) =
          (e &&& f ^^^ ~~~e &&& g).toNat := by
        rw [UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_and, toNat_not_u64]
      have hmaj : (a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat) =
          (a &&& b ^^^ a &&& c ^^^ b &&& c).toNat := by
        rw [UInt64.toNat_xor, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_and]
      have hT1 :
          (h.toNat +
            ((((e.toNat >>> 14) ||| (e.toNat <<< 50)) &&& 0xffffffffffffffff) ^^^
              (((e.toNat >>> 18) ||| (e.toNat <<< 46)) &&& 0xffffffffffffffff) ^^^
              (((e.toNat >>> 41) ||| (e.toNat <<< 23)) &&& 0xffffffffffffffff)) +
            ((e.toNat &&& f.toNat) ^^^ ((e.toNat ^^^ 0xffffffffffffffff) &&& g.toNat)) +
            (Fast.SHA512.K[k]'hklt).toNat + (W[k]'hklt).toNat) &&& 0xffffffffffffffff = T1.toNat := by
        rw [← toNat_Sigma1_u64 e, hch, ← toNat_add5_u64]
      have hT2 :
          (((((a.toNat >>> 28) ||| (a.toNat <<< 36)) &&& 0xffffffffffffffff) ^^^
              (((a.toNat >>> 34) ||| (a.toNat <<< 30)) &&& 0xffffffffffffffff) ^^^
              (((a.toNat >>> 39) ||| (a.toNat <<< 25)) &&& 0xffffffffffffffff)) +
            ((a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat))) &&& 0xffffffffffffffff =
            T2.toNat := by
        rw [← toNat_Sigma0_u64 a, hmaj, ← toNat_add2_u64]
      rw [hT1, hT2, ← toNat_add2_u64 T1 T2, ← toNat_add2_u64 d T1]
      exact ih (k + 1) (by omega) (T1 + T2) a b c (d + T1) e f g
  exact hrec (80 - k) k (by omega)

private lemma sha512CompressNat_eq (H : Vector (Word 64) 8) (M : Block 64) :
    Internal.sha512CompressNat (H.toList.map BitVec.toNat)
      ((M.toList.map BitVec.toNat).reverse) =
    (Fast.SHA512.processBlock H M).toList.map BitVec.toNat := by
  have hH : H.toList.map BitVec.toNat =
      [H[0].toNat, H[1].toNat, H[2].toNat, H[3].toNat,
        H[4].toNat, H[5].toNat, H[6].toNat, H[7].toNat] := by
    rw [Fast.toList8 H]; rfl
  have hM : (M.toList.map BitVec.toNat).reverse =
      ((Fast.SHA512.schedule M 16).toList.map UInt64.toNat).reverse := by
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, Vector.length_toList] at hi
    rw [List.getElem_map, List.getElem_map, Vector.getElem_toList, Vector.getElem_toList,
      schedule_getElem_of_lt M hi, Fast.SHA512.schedule, Vector.getElem_push_eq]
    rw [dite_eq_left (by omega : i ≤ 15)]
    rfl
  rw [hH, hM, Internal.sha512CompressNat]
  dsimp only
  have hsched := sha512ScheduleRev_eq M 0 (by decide)
  rw [show 64 - 0 = 64 by rfl, show 16 + 0 = 16 by rfl] at hsched
  rw [hsched, sha512KNat_eq]
  have hrounds := sha512Rounds_eq (Fast.SHA512.schedule M 80) 0 (by decide)
    (.ofBitVec H[0]) (.ofBitVec H[1]) (.ofBitVec H[2]) (.ofBitVec H[3])
    (.ofBitVec H[4]) (.ofBitVec H[5]) (.ofBitVec H[6]) (.ofBitVec H[7])
  simp only [List.drop_zero, UInt64.toNat_ofBitVec] at hrounds
  rw [hrounds]
  have hadd (x y : BitVec 64) : (x.toNat + y.toNat) &&& 0xffffffffffffffff = (y + x).toNat := by
    rw [mask64_eq_mod, BitVec.toNat_add, Nat.add_comm]
  have hfin (s : Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64) :
      [(H[0].toNat + s.1.toNat) &&& 0xffffffffffffffff,
       (H[1].toNat + s.2.1.toNat) &&& 0xffffffffffffffff,
       (H[2].toNat + s.2.2.1.toNat) &&& 0xffffffffffffffff,
       (H[3].toNat + s.2.2.2.1.toNat) &&& 0xffffffffffffffff,
       (H[4].toNat + s.2.2.2.2.1.toNat) &&& 0xffffffffffffffff,
       (H[5].toNat + s.2.2.2.2.2.1.toNat) &&& 0xffffffffffffffff,
       (H[6].toNat + s.2.2.2.2.2.2.1.toNat) &&& 0xffffffffffffffff,
       (H[7].toNat + s.2.2.2.2.2.2.2.toNat) &&& 0xffffffffffffffff] =
      (#v[s.1 + H[0], s.2.1 + H[1], s.2.2.1 + H[2], s.2.2.2.1 + H[3], s.2.2.2.2.1 + H[4],
        s.2.2.2.2.2.1 + H[5], s.2.2.2.2.2.2.1 + H[6], s.2.2.2.2.2.2.2 + H[7]]).toList.map
        BitVec.toNat := by
    simp only [hadd, Vector.toList_mk, List.map_cons, List.map_nil]
  rw [show Fast.SHA512.processBlock H M =
      let s := Fast.SHA512.rounds (Fast.SHA512.schedule M 80) (List.finRange 80)
        (.ofBitVec H[0]) (.ofBitVec H[1]) (.ofBitVec H[2]) (.ofBitVec H[3])
        (.ofBitVec H[4]) (.ofBitVec H[5]) (.ofBitVec H[6]) (.ofBitVec H[7])
      #v[s.1 + H[0], s.2.1 + H[1], s.2.2.1 + H[2], s.2.2.2.1 + H[3], s.2.2.2.2.1 + H[4],
        s.2.2.2.2.2.1 + H[5], s.2.2.2.2.2.2.1 + H[6], s.2.2.2.2.2.2.2 + H[7]] from rfl]
  exact hfin _

/-! ### 4. Padding, block parsing, and digest serialization equivalence -/

private lemma natBytesBEAux_eq (k v : ℕ) (acc : List Cslib.Crypto.Byte) :
    bytesToStd (Internal.natBytesBEAux k v acc) =
      (bytesBE (n := k) (.ofNat (8 * k) v)).toList ++ bytesToStd acc := by
  induction k generalizing v acc with
  | zero =>
    simp [Internal.natBytesBEAux, bytesBE, bytesLE]
  | succ k ih =>
    rw [Internal.natBytesBEAux, ih]
    simp only [bytesToStd_cons]
    have hsplit : (bytesBE (n := k + 1) (.ofNat (8 * (k + 1)) v)).toList =
        (bytesBE (n := k) (.ofNat (8 * k) (v >>> 8))).toList ++ [byteToStd (Internal.toByte v)] := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [Vector.length_toList] at hi
      simp only [Vector.getElem_toList, bytesBE, bytesLE, Vector.getElem_reverse, Vector.getElem_ofFn,
        List.getElem_append]
      by_cases hik : i < k
      · have hlen_lt : i < (Vector.ofFn (fun i : Fin k =>
            (BitVec.ofNat (8 * k) (v >>> 8)).extractLsb' (8 * i.val) 8)).reverse.toList.length := by
          simp [hik]
        rw [dite_eq_left hlen_lt]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        apply Nat.eq_of_testBit_eq
        intro j
        have hsub : k + 1 - 1 - i = k - i := by omega
        rw [hsub, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hj : j < 8
        · have hj1 : j + 8 * (k - 1 - i) < 8 * k := by omega
          have hj2 : j + 8 * (k - i) < 8 * (k + 1) := by omega
          have hj3 : j + 8 * (k - 1 - i) + 8 = j + 8 * (k - i) := by omega
          simp only [hj, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
            Nat.testBit_mod_two_pow, hj1, hj2, hj3]
        · simp [hj]
      · have hik_eq : i = k := by omega
        subst i
        have hnotlt : ¬ (k < (Vector.ofFn (fun i : Fin k =>
            (BitVec.ofNat (8 * k) (v >>> 8)).extractLsb' (8 * i.val) 8)).reverse.toList.length) := by
          simp
        rw [dite_eq_right hnotlt]
        simp only [Vector.length_toList, Nat.sub_self, List.getElem_cons_zero]
        apply BitVec.eq_of_toNat_eq
        have hidx : 8 * (k + 1 - 1 - k) = 0 := by omega
        simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hidx, Nat.shiftRight_zero,
          byteToStd_toNat, Internal.toByte]
        rw [show (0xff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 (by omega : 8 ≤ 8 * (k + 1)))
    rw [hsplit, List.append_assoc, List.singleton_append]

private lemma sha512Pad_eq_std (msg : List Cslib.Crypto.Byte) :
    bytesToStd (sha512Pad msg) =
      bytesToStd msg ++ [0x80] ++
        List.replicate (((111 - (bytesToStd msg).length : ℤ) mod 128).val) 0 ++
        (bytesBE (n := 16) (.ofNat (8 * 16) (8 * (bytesToStd msg).length))).toList := by
  unfold sha512Pad Internal.natBytesBE
  rw [bytesToStd_append, bytesToStd_append, bytesToStd_append, bytesToStd_cons, bytesToStd_nil,
    bytesToStd_replicate, natBytesBEAux_eq, bytesToStd_nil, List.append_nil, length_bytesToStd]
  have hz : (112 + 128 - (msg.length + 1) % 128) % 128 =
      (((111 - (msg.length : ℤ)) mod 128).val) := by
    simp only [Standards.mod]
    omega
  rw [hz]
  rfl

private lemma word64_of_bytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Cslib.Crypto.Byte) :
    natOfBytesBE (bytesToStd [b0, b1, b2, b3, b4, b5, b6, b7]) =
      (b0.val <<< 56) ||| (b1.val <<< 48) ||| (b2.val <<< 40) ||| (b3.val <<< 32) |||
        (b4.val <<< 24) ||| (b5.val <<< 16) ||| (b6.val <<< 8) ||| b7.val := by
  have h0 : b0.val < 256 := b0.isLt; have h1 : b1.val < 256 := b1.isLt
  have h2 : b2.val < 256 := b2.isLt; have h3 : b3.val < 256 := b3.isLt
  have h4 : b4.val < 256 := b4.isLt; have h5 : b5.val < 256 := b5.isLt
  have h6 : b6.val < 256 := b6.isLt; have h7 : b7.val < 256 := b7.isLt
  have hnat : natOfBytesBE (bytesToStd [b0, b1, b2, b3, b4, b5, b6, b7]) =
      b0.val * 2 ^ 56 + b1.val * 2 ^ 48 + b2.val * 2 ^ 40 + b3.val * 2 ^ 32 +
      b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    simp only [natOfBytesBE, natOfBytesLE, bytesToStd, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldr_cons, List.foldr_nil, byteToStd_toNat]
    omega
  rw [hnat]
  have hor (x y k : ℕ) (hy : y < 2 ^ k) : (x <<< k) ||| y = x * 2 ^ k + y := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  have step7 : (b6.val <<< 8) ||| b7.val = b6.val * 2 ^ 8 + b7.val := hor _ _ 8 (by omega)
  have step6 : (b5.val <<< 16) ||| (b6.val * 2 ^ 8 + b7.val) =
      b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 16 (by omega)]; omega
  have step5 : (b4.val <<< 24) ||| (b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val) =
      b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 24 (by omega)]; omega
  have step4 : (b3.val <<< 32) ||| (b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val) =
      b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 32 (by omega)]; omega
  have step3 : (b2.val <<< 40) ||| (b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val) =
      b2.val * 2 ^ 40 + b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 40 (by omega)]; omega
  have step2 : (b1.val <<< 48) ||| (b2.val * 2 ^ 40 + b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val) =
      b1.val * 2 ^ 48 + b2.val * 2 ^ 40 + b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 48 (by omega)]; omega
  have step1 : (b0.val <<< 56) ||| (b1.val * 2 ^ 48 + b2.val * 2 ^ 40 + b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val) =
      b0.val * 2 ^ 56 + b1.val * 2 ^ 48 + b2.val * 2 ^ 40 + b3.val * 2 ^ 32 + b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
    rw [hor _ _ 56 (by omega)]; omega
  have assoc :
      (b0.val <<< 56) ||| (b1.val <<< 48) ||| (b2.val <<< 40) ||| (b3.val <<< 32) |||
        (b4.val <<< 24) ||| (b5.val <<< 16) ||| (b6.val <<< 8) ||| b7.val =
      (b0.val <<< 56) ||| ((b1.val <<< 48) ||| ((b2.val <<< 40) ||| ((b3.val <<< 32) |||
        ((b4.val <<< 24) ||| ((b5.val <<< 16) ||| ((b6.val <<< 8) ||| b7.val)))))) := by
    simp only [Nat.or_assoc]
  rw [assoc, step7, step6, step5, step4, step3, step2, step1]

private lemma takeWords64Rev_eq :
    ∀ (n : ℕ) (bs : List Cslib.Crypto.Byte) (acc : List ℕ),
      8 * n ≤ bs.length →
      Internal.takeWords64Rev n bs acc =
        ((((List.range n).map fun j =>
          natOfBytesBE (bytesToStd ((bs.drop (8 * j)).take 8))).reverse ++ acc),
         bs.drop (8 * n)) := by
  intro n
  induction n with
  | zero =>
    intro bs acc _
    simp [Internal.takeWords64Rev]
  | succ n ih =>
    intro bs acc hlen
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hlen; try omega
    rw [Internal.takeWords64Rev, ih rest _ (by omega)]
    refine Prod.ext ?_ ?_
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine congrArg₂ (· ++ ·) (congrArg List.reverse ?_) (congrArg (· :: acc) ?_)
      · refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, show 8 * (j + 1) = 8 + 8 * j by omega, ← List.drop_drop]
        rfl
      · simp only [Nat.mul_zero, List.drop_zero, List.take_succ_cons, List.take_zero]
        exact (word64_of_bytes8 b0 b1 b2 b3 b4 b5 b6 b7).symm
    · rw [show 8 * (n + 1) = 8 + 8 * n by omega, ← List.drop_drop]
      rfl

private lemma sha512BlocksLoop_eq (P : List Cslib.Crypto.Byte) (hdiv : P.length % 128 = 0) :
    ∀ (k : ℕ) (_hk : k ≤ P.length / 128) (H : Vector (Word 64) 8),
      Internal.sha512BlocksLoop (P.length / 128 - k) (H.toList.map BitVec.toNat) (P.drop (128 * k)) =
      (((Fast.blocks 8 (P.length / 128)
          (fun X => BitVec.ofNat 64 (natOfBytesBE X)) (bytesToStd P)).toList.drop k).foldl
        Fast.SHA512.processBlock H).toList.map BitVec.toNat := by
  intro k _hk
  have hrec : ∀ m (k : ℕ), k + m = P.length / 128 →
      ∀ (H : Vector (Word 64) 8),
        Internal.sha512BlocksLoop m (H.toList.map BitVec.toNat) (P.drop (128 * k)) =
        (((Fast.blocks 8 (P.length / 128)
            (fun X => BitVec.ofNat 64 (natOfBytesBE X)) (bytesToStd P)).toList.drop k).foldl
          Fast.SHA512.processBlock H).toList.map BitVec.toNat := by
    intro m
    induction m with
    | zero =>
      intro k _hk H
      have hk_eq : k = P.length / 128 := by omega
      subst hk_eq
      rw [Internal.sha512BlocksLoop, List.drop_of_length_le (by simp), List.foldl_nil]
    | succ m ih =>
      intro k _hk H
      have hklt : k < P.length / 128 := by omega
      have hlen_drop : 128 ≤ (P.drop (128 * k)).length := by
        simp only [List.length_drop]; omega
      rw [Internal.sha512BlocksLoop, takeWords64Rev_eq 16 (P.drop (128 * k)) [] (by omega)]
      dsimp only
      set blk : Block 64 :=
        (Fast.blocks 8 (P.length / 128)
          (fun X => BitVec.ofNat 64 (natOfBytesBE X)) (bytesToStd P))[k]'hklt
      have hblk_words :
          ((List.range 16).map fun j =>
              natOfBytesBE (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8))).reverse ++ [] =
            (blk.toList.map BitVec.toNat).reverse := by
        rw [List.append_nil]
        congr 1
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, blk,
          Fast.getElem_blocks]
        rw [BitVec.toNat_ofNat]
        have hlt64 : natOfBytesBE (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8)) < 2 ^ 64 := by
          have htake_le : (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8)).length ≤ 8 := by
            simp
          have hpow : ∀ xs : Standards.Bytes, natOfBytesLE xs < 256 ^ xs.length := by
            intro xs
            induction xs with
            | nil => decide
            | cons b xs ih =>
              simp only [natOfBytesLE, List.foldr_cons, List.length_cons, Nat.pow_succ']
              have hb : b.toNat < 256 := b.isLt
              have hmul : 256 * (natOfBytesLE xs + 1) ≤ 256 * 256 ^ xs.length :=
                Nat.mul_le_mul_left 256 ih
              change b.toNat + 256 * natOfBytesLE xs < 256 * 256 ^ xs.length
              omega
          have hbe : natOfBytesBE (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8)) <
              256 ^ (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8)).length := by
            simpa [natOfBytesBE] using hpow (bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8)).reverse
          exact lt_of_lt_of_le hbe (le_trans (Nat.pow_le_pow_right (by decide) htake_le) (by decide))
        have hslice : bytesToStd (((P.drop (128 * k)).drop (8 * j)).take 8) =
            ((bytesToStd P).drop (8 * (16 * k + j))).take 8 := by
          rw [List.drop_drop, bytesToStd_take, bytesToStd_drop, show 128 * k + 8 * j = 8 * (16 * k + j) by omega]
        rw [hslice] at hlt64 ⊢
        exact (Nat.mod_eq_of_lt hlt64).symm
      rw [hblk_words, sha512CompressNat_eq H blk, List.drop_drop,
        show 128 * k + 8 * 16 = 128 * (k + 1) by omega]
      rw [ih (k + 1) (by omega) (Fast.SHA512.processBlock H blk)]
      have hdrop_cons :
          (Fast.blocks 8 (P.length / 128)
            (fun X => BitVec.ofNat 64 (natOfBytesBE X)) (bytesToStd P)).toList.drop k =
          blk :: (Fast.blocks 8 (P.length / 128)
            (fun X => BitVec.ofNat 64 (natOfBytesBE X)) (bytesToStd P)).toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        rfl
      rw [hdrop_cons, List.foldl_cons]
  exact hrec (P.length / 128 - k) k (by omega)

private lemma word64ToBytes_eq (w : Word 64) :
    bytesToStd (Internal.word64ToBytes w.toNat) = (bytesBE (n := 8) w).toList := by
  refine List.ext_getElem (by simp [Internal.word64ToBytes]) fun i hi _ => ?_
  simp only [length_bytesToStd, Internal.word64ToBytes, List.length_cons, List.length_nil] at hi
  simp only [bytesToStd, Internal.word64ToBytes, List.map_cons, List.map_nil, Vector.getElem_toList,
    bytesBE, bytesLE, Vector.getElem_reverse, Vector.getElem_ofFn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat]
  have hbyte (k : ℕ) : (byteToStd (Internal.toByte (w.toNat >>> k))).toNat =
      (w.toNat >>> k) % 2 ^ 8 := by
    simp only [byteToStd_toNat, Internal.toByte]
    rw [show (0xff : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  match i with
  | 0 => simpa using hbyte 56
  | 1 => simpa using hbyte 48
  | 2 => simpa using hbyte 40
  | 3 => simpa using hbyte 32
  | 4 => simpa using hbyte 24
  | 5 => simpa using hbyte 16
  | 6 => simpa using hbyte 8
  | 7 => simpa using hbyte 0

private lemma digest64_eq (H : Vector (Word 64) 8) :
    (Fast.digest (k := 8) 64 H).toList =
      bytesToStd ((H.toList.map BitVec.toNat).flatMap Internal.word64ToBytes) := by
  have hflat : bytesToStd ((H.toList.map BitVec.toNat).flatMap Internal.word64ToBytes) =
      H.toList.flatMap (fun x : BitVec (8 * 8) => (bytesBE (n := 8) x).toList) := by
    simp only [bytesToStd, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    exact word64ToBytes_eq x
  have hlen : (H.toList.flatMap fun x : BitVec (8 * 8) => (bytesBE (n := 8) x).toList).length = 64 := by
    rw [Fast.toList8 H]; simp
  rw [hflat, Fast.digest, toList_first, List.take_of_length_le (Nat.le_of_eq hlen)]

private theorem hash_apply_eq {H₁ H₂ : Standards.Hash} (e : H₁ = H₂)
    (M : Standards.Bytes) (h₁ : M.length < H₁.max) :
    (H₁ M h₁).toList = (H₂ M (e ▸ h₁)).toList := by
  subst e; rfl

/-! ### 5. Main unconditional SHA-512 equivalence theorem -/

/-- **Unconditional SHA-512 equivalence**: on every byte string `msg` in the FIPS 180-4 SHA-512
domain (`msg.length < 2 ^ 125`), `Standards.Fips180.SHA512.bytes` produces the exact same 64-byte
digest as `Cslib.Crypto.SHA2.sha512Bytes`. -/
theorem sha512_equiv (msg : List Cslib.Crypto.Byte)
    (h : (bytesToStd msg).length < Standards.Fips180.SHA512.bytes.max) :
    (Standards.Fips180.SHA512.bytes (bytesToStd msg) h).toList =
      bytesToStd (Cslib.Crypto.SHA2.sha512Bytes msg) := by
  rw [hash_apply_eq Fast.SHA512.bytes_eq (bytesToStd msg) h]
  change (Fast.digest (k := 8) 64
    ((Fast.preprocess1024 (bytesToStd msg)).foldl Fast.SHA512.processBlock Fips180.SHA512.H0)).toList = _
  rw [digest64_eq]
  congr 1
  unfold sha512Bytes
  congr 1
  have hloop := sha512BlocksLoop_eq (sha512Pad msg) (sha512Pad_length_mod msg) 0 (Nat.zero_le _)
    Fips180.SHA512.H0
  simp only [Nat.sub_zero, Nat.mul_zero, List.drop_zero, ← sha512InitNat_eq] at hloop
  rw [hloop]
  congr 3
  unfold Fast.preprocess1024
  rw [← sha512Pad_eq_std msg]
  dsimp only
  rw [length_bytesToStd]

end SpecEquiv.Rfc9381Ecvrf
