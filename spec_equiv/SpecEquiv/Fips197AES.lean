/-
Copyright (c) 2026 CslibFrontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Reference specification `Standards.Fips197` and `Standards.Basic`:
Copyright (c) 2026 Anthropic PBC.
Licensed under MIT OR CC0-1.0 (reference commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright
import Standards.Fips197
import Standards.Fips197.Requirements

/-!
# Specification Equivalence: FIPS 197 (AES-128, AES-256)

This module proves exact functional equivalence between the `CslibFrontier` AES formalization
(`Cslib.Crypto.AES` in `Cipher.lean`, `SBox.lean`, `Canright.lean`) and the normative FIPS 197
specification (`Standards.Fips197`), covering:

* `GF(2⁸)` arithmetic: `xtime` / `XTIMES`, `mul` / `•`, and `inv` / `inverse` (with `0 ↦ 0`);
* S-box and inverse S-box: `sbox`, `subByte`, `Canright.sbox` vs `SBOX`, and
  `invSbox`, `invSubByte`, `Canright.invSbox` vs `INVSBOX`;
* Column-major state conversion (`AESState.ofFixedBytes` / `toFixedBytes` vs `toState` / `toBlock`)
  and all round transformations (`SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey`, and their
  inverses);
* Key expansion (`aes128ExpandKey`, `aes256ExpandKey`, `rotWord`, `subWord`, `rconWord`) vs
  `KEYEXPANSION`, `ROTWORD`, `SUBWORD`, `Rcon`;
* Generic round pipelines (`aesEncryptWithKeys`, `aesDecryptWithKeys`) vs `CIPHER` and `INVCIPHER`;
* Top-level AES-128 and AES-256 encryption and decryption (`aes128Encrypt`, `aes128Decrypt`,
  `aes256Encrypt`, `aes256Decrypt`) vs `AES_128`, `INVAES_128`, `AES_256`, `INVAES_256`, as well
  as the Equivalent Inverse Cipher (`EQINVCIPHER` with `KEYEXPANSIONEIC`, FIPS 197 Section 5.3.5);
* Section 6.1 conformance (`PermittedSupport [4, 8]`).

Scope boundary: `CslibFrontier` deliberately omits AES-192 (`AES_192`, `INVAES_192`,
`KEYEXPANSION 6`).
-/

namespace SpecEquiv.Fips197AES

open scoped Standards
open scoped Standards.Fips197

abbrev CByte := Cslib.Crypto.Byte
abbrev SByte := Standards.Byte

/-! ## Representation bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToStd (b : CByte) : SByte := BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def stdToByte (b : SByte) : CByte := b.toFin

@[simp] theorem stdToByte_byteToStd (b : CByte) : stdToByte (byteToStd b) = b := by
  simp [stdToByte, byteToStd]

@[simp] theorem byteToStd_stdToByte (b : SByte) : byteToStd (stdToByte b) = b := by
  simp [stdToByte, byteToStd]

@[simp] theorem toNat_byteToStd (b : CByte) : (byteToStd b).toNat = b.val := rfl

@[simp] theorem val_stdToByte (b : SByte) : (stdToByte b).val = b.toNat := rfl

@[simp] theorem byteToStd_zero : byteToStd (0 : CByte) = (0x00 : SByte) := rfl

@[simp] theorem byteToStd_xorByte (a b : CByte) :
    byteToStd (Cslib.Crypto.xorByte a b) = byteToStd a ^^^ byteToStd b := by
  apply BitVec.eq_of_toNat_eq
  simp [byteToStd, Cslib.Crypto.xorByte]

/-- Convert `Cslib.Crypto.FixedBytes n` to `Vector Standards.Byte n`. -/
def fixedBytesToVec {n : Nat} (x : Cslib.Crypto.FixedBytes n) : Vector SByte n :=
  Vector.ofFn fun i => byteToStd (x i)

/-- Convert `Vector Standards.Byte n` to `Cslib.Crypto.FixedBytes n`. -/
def vecToFixedBytes {n : Nat} (v : Vector SByte n) : Cslib.Crypto.FixedBytes n :=
  fun i => stdToByte v[i]

@[simp] theorem vecToFixedBytes_fixedBytesToVec {n : Nat} (x : Cslib.Crypto.FixedBytes n) :
    vecToFixedBytes (fixedBytesToVec x) = x := by
  funext i
  simp [vecToFixedBytes, fixedBytesToVec]

@[simp] theorem fixedBytesToVec_vecToFixedBytes {n : Nat} (v : Vector SByte n) :
    fixedBytesToVec (vecToFixedBytes v) = v := by
  ext i hi : 1
  simp [fixedBytesToVec, vecToFixedBytes]

/-- Convert a 4-byte `Cslib.Crypto.AES.AESWord` to `Standards.Fips197.Word`. -/
def wordToStd (w : Cslib.Crypto.AES.AESWord) : Standards.Fips197.Word :=
  #v[byteToStd w.b0, byteToStd w.b1, byteToStd w.b2, byteToStd w.b3]

/-- Convert a `Standards.Fips197.Word` to `Cslib.Crypto.AES.AESWord`. -/
def stdToWord (w : Standards.Fips197.Word) : Cslib.Crypto.AES.AESWord :=
  { b0 := stdToByte w[0], b1 := stdToByte w[1], b2 := stdToByte w[2], b3 := stdToByte w[3] }

@[simp] theorem stdToWord_wordToStd (w : Cslib.Crypto.AES.AESWord) :
    stdToWord (wordToStd w) = w := by
  cases w; rfl

@[simp] theorem wordToStd_stdToWord (w : Standards.Fips197.Word) :
    wordToStd (stdToWord w) = w := by
  ext i hi : 1
  match i with
  | 0 | 1 | 2 | 3 => simp [wordToStd, stdToWord]

private theorem get_xor_word (a b : Standards.Fips197.Word) (i : Nat) (hi : i < 4) :
    (a ^^^ b)[i] = a[i] ^^^ b[i] :=
  Vector.getElem_zipWith ..

@[simp] theorem wordToStd_xorWord (u v : Cslib.Crypto.AES.AESWord) :
    wordToStd (Cslib.Crypto.AES.xorWord u v) = wordToStd u ^^^ wordToStd v := by
  ext i hi : 1
  rw [get_xor_word _ _ i hi]
  match i with
  | 0 => exact byteToStd_xorByte u.b0 v.b0
  | 1 => exact byteToStd_xorByte u.b1 v.b1
  | 2 => exact byteToStd_xorByte u.b2 v.b2
  | 3 => exact byteToStd_xorByte u.b3 v.b3

/-- View an `AESState` as its four column words in `Standards.Fips197`. -/
def stateToColumns (s : Cslib.Crypto.AES.AESState) : Vector Standards.Fips197.Word 4 :=
  #v[wordToStd s.c0, wordToStd s.c1, wordToStd s.c2, wordToStd s.c3]

/-- Convert a column-major `Cslib.Crypto.AES.AESState` to a row-major `Standards.Fips197.State`. -/
def stateToStd (s : Cslib.Crypto.AES.AESState) : Standards.Fips197.State :=
  Standards.Fips197.ofColumns (stateToColumns s)

/-- Convert a `Standards.Fips197.State` to a `Cslib.Crypto.AES.AESState`. -/
def stdToState (s : Standards.Fips197.State) : Cslib.Crypto.AES.AESState :=
  let cols := Standards.Fips197.columns s
  { c0 := stdToWord cols[0], c1 := stdToWord cols[1],
    c2 := stdToWord cols[2], c3 := stdToWord cols[3] }

private theorem get_array (f : Fin 4 → Fin 4 → SByte) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (Standards.Fips197.array f)[r][c] = f ⟨r, hr⟩ ⟨c, hc⟩ := by
  simp [Standards.Fips197.array]

private theorem state_ext {s₁ s₂ : Standards.Fips197.State}
    (h : ∀ (r c : Nat) (hr : r < 4) (hc : c < 4), s₁[r][c] = s₂[r][c]) : s₁ = s₂ := by
  ext r hr c hc : 2
  exact h r c hr hc

private theorem get_columns (s : Standards.Fips197.State) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (Standards.Fips197.columns s)[c][r] = s[r][c] := by
  match r with
  | 0 | 1 | 2 | 3 => simp [Standards.Fips197.columns]

private theorem get_ofColumns (v : Vector Standards.Fips197.Word 4) (r c : Nat)
    (hr : r < 4) (hc : c < 4) :
    (Standards.Fips197.ofColumns v)[r][c] = v[c][r] := by
  simp [Standards.Fips197.ofColumns, get_array]

private theorem columns_ofColumns (v : Vector Standards.Fips197.Word 4) :
    Standards.Fips197.columns (Standards.Fips197.ofColumns v) = v := by
  ext c hc r hr : 2
  simp [get_columns, get_ofColumns]

@[simp] theorem columns_stateToStd (s : Cslib.Crypto.AES.AESState) :
    Standards.Fips197.columns (stateToStd s) = stateToColumns s :=
  columns_ofColumns (stateToColumns s)

@[simp] theorem stdToState_stateToStd (s : Cslib.Crypto.AES.AESState) :
    stdToState (stateToStd s) = s := by
  cases s
  simp [stdToState, columns_stateToStd, stateToColumns]

@[simp] theorem stateToStd_stdToState (s : Standards.Fips197.State) :
    stateToStd (stdToState s) = s := by
  apply state_ext
  intro r c hr hc
  rw [stateToStd, get_ofColumns]
  simp only [stdToState, stateToColumns]
  match c with
  | 0 => simp [wordToStd_stdToWord, get_columns]
  | 1 => simp [wordToStd_stdToWord, get_columns]
  | 2 => simp [wordToStd_stdToWord, get_columns]
  | 3 => simp [wordToStd_stdToWord, get_columns]

/-- Column-major input loading (`AESState.ofFixedBytes`) matches FIPS 197 Eq. 3.6 (`toState`). -/
theorem stateToStd_ofFixedBytes (b : Cslib.Crypto.FixedBytes 16) :
    stateToStd (Cslib.Crypto.AES.AESState.ofFixedBytes b) =
      Standards.Fips197.toState (fixedBytesToVec b) := by
  apply state_ext
  intro r c hr hc
  rw [stateToStd, get_ofColumns, Standards.Fips197.toState, get_array]
  simp only [stateToColumns, fixedBytesToVec, Vector.getElem_ofFn,
    Cslib.Crypto.AES.AESState.ofFixedBytes]
  match r, c with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0
  | 0, 1 | 1, 1 | 2, 1 | 3, 1
  | 0, 2 | 1, 2 | 2, 2 | 3, 2
  | 0, 3 | 1, 3 | 2, 3 | 3, 3 => rfl

/-- Column-major output serialization (`AESState.toFixedBytes`) matches FIPS 197 Eq. 3.7 (`toBlock`). -/
theorem fixedBytesToVec_toFixedBytes (s : Cslib.Crypto.AES.AESState) :
    fixedBytesToVec s.toFixedBytes = Standards.Fips197.toBlock (stateToStd s) := by
  ext i hi : 1
  simp only [fixedBytesToVec, Vector.getElem_ofFn, Standards.Fips197.toBlock]
  rw [stateToStd, get_ofColumns]
  simp only [stateToColumns, Cslib.Crypto.AES.AESState.toFixedBytes]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hi => omega

/-! ## `GF(2⁸)` arithmetic (FIPS 197 Section 4) -/

private theorem getElem_ofNat8 (n : Nat) (i : Nat) (hi : i < 8) :
    (BitVec.ofNat 8 n)[i] = n.testBit i := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_natOfBitsLsb (l : List Bool) (i : Nat) :
    (Standards.natOfBitsLsb l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [Standards.natOfBitsLsb]
  | cons b l ih =>
    have hcons : Standards.natOfBitsLsb (b :: l) = b.toNat + 2 * Standards.natOfBitsLsb l := rfl
    rw [hcons]
    cases i with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * Standards.natOfBitsLsb l) / 2 = Standards.natOfBitsLsb l := by
        cases b
        · simp
        · simp [Bool.toNat]; omega
      rw [hdiv, ih]
      rfl

private theorem vec8_toList (v : Vector Bool 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  apply List.ext_getElem
  · simp
  · intro k hk _
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem getElem_byte (bits : Vector Bool 8) (i : Nat) (hi : i < 8) :
    (Standards.Fips197.byte bits)[i] = bits[7 - i] := by
  unfold Standards.Fips197.byte Standards.bytesOfBitsMsb Standards.natOfBitsMsb
  rw [Vector.getElem_ofFn, getElem_ofNat8 _ i hi, testBit_natOfBitsLsb]
  have hlist : (Vector.ofFn fun j : Fin 8 => bits[8 * 0 + j.val]).toList =
      [bits[0], bits[1], bits[2], bits[3], bits[4], bits[5], bits[6], bits[7]] := by
    rw [vec8_toList]
    simp
  rw [hlist]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem testBit_283_eq : ∀ m : Fin 8, (0x11B : Nat).testBit m.val =
    (#v[0, 0, 0, 1, 1, 0, 1, 1] : Vector Bool 8)[7 - m.val] := by decide

/-- `Cslib.Crypto.AES.xtime` agrees with `Standards.Fips197.XTIMES` on every byte. -/
theorem xtime_eq_XTIMES (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.xtime b.toNat) = Standards.Fips197.XTIMES b := by
  ext i hi
  unfold Cslib.Crypto.AES.xtime Standards.Fips197.XTIMES
  have hb7 : b.toNat.testBit 7 = b[7] := (BitVec.getElem_eq_testBit_toNat b 7 (by omega)).symm
  rw [getElem_ofNat8 _ i hi, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftLeft, hb7]
  cases h : b[7]
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.xor_false,
      show (0 : Bool) = false from rfl]
    rw [getElem_byte _ i hi]
    match i, hi with
    | 0, _ => rfl
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp [BitVec.getElem_eq_testBit_toNat]
  · simp only [↓reduceIte, show (0 : Bool) = false from rfl, Bool.true_eq_false]
    have h283 : (0x11B : Nat).testBit i =
        (Standards.Fips197.byte #v[0, 0, 0, 1, 1, 0, 1, 1])[i] := by
      rw [getElem_byte _ i hi]
      exact testBit_283_eq ⟨i, hi⟩
    rw [BitVec.getElem_xor, getElem_byte _ i hi, h283]
    congr 1
    match i, hi with
    | 0, _ => rfl
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp [BitVec.getElem_eq_testBit_toNat]

/-- `Cslib.Crypto.AES.xtime` reads only the low 8 bits and matches `Standards.Fips197.XTIMES`. -/
theorem xtime_eq_XTIMES_nat (a : Nat) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.xtime a) = Standards.Fips197.XTIMES (BitVec.ofNat 8 a) := by
  have hmod : Cslib.Crypto.AES.xtime a = Cslib.Crypto.AES.xtime (a % 256) := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold Cslib.Crypto.AES.xtime
    rw [show (256 : Nat) = 2 ^ 8 from rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < 8
    · have hi1 : i - 1 < 8 := by omega
      simp [hi, hi1]
    · simp [hi]
  rw [hmod]
  have htoNat : (BitVec.ofNat 8 a).toNat = a % 256 := by
    simp [BitVec.toNat_ofNat]
  rw [← htoNat]
  exact xtime_eq_XTIMES (BitVec.ofNat 8 a)

private theorem mulAux_xor_right : ∀ (n a b₁ b₂ : Nat),
    Cslib.Crypto.AES.mulAux n a (b₁ ^^^ b₂) =
      Cslib.Crypto.AES.mulAux n a b₁ ^^^ Cslib.Crypto.AES.mulAux n a b₂
  | 0, _, _, _ => by simp [Cslib.Crypto.AES.mulAux]
  | n + 1, a, b₁, b₂ => by
    have hshift : (b₁ ^^^ b₂) >>> 1 = (b₁ >>> 1) ^^^ (b₂ >>> 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_xor]
    simp only [Cslib.Crypto.AES.mulAux, Nat.testBit_xor, hshift,
      mulAux_xor_right n (Cslib.Crypto.AES.xtime a) (b₁ >>> 1) (b₂ >>> 1)]
    cases b₁.testBit 0 <;> cases b₂.testBit 0
    · simp
    · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, Nat.zero_xor]; ac_rfl
    · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_xor]; ac_rfl
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      calc
        Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₁ >>> 1) ^^^
            Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₂ >>> 1)
          = (a ^^^ a) ^^^ (Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₁ >>> 1) ^^^
              Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₂ >>> 1)) := by simp
        _ = (a ^^^ Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₁ >>> 1)) ^^^
              (a ^^^ Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) (b₂ >>> 1)) := by ac_rfl

private theorem cslib_mul_xor_right (a b₁ b₂ : Nat) :
    Cslib.Crypto.AES.mul a (b₁ ^^^ b₂) = Cslib.Crypto.AES.mul a b₁ ^^^ Cslib.Crypto.AES.mul a b₂ :=
  mulAux_xor_right 8 (a % 256) b₁ b₂

private def xtimePow : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => Cslib.Crypto.AES.xtime (xtimePow n x)

private theorem xtimePow_add (a b x : Nat) :
    xtimePow a (xtimePow b x) = xtimePow (a + b) x := by
  induction a with
  | zero => simp [xtimePow]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [xtimePow, ih]

private theorem xtimePow_xtime (n x : Nat) :
    xtimePow n (Cslib.Crypto.AES.xtime x) = xtimePow (n + 1) x := by
  have := xtimePow_add n 1 x
  simpa [xtimePow] using this

private theorem mulAux_xtime_left : ∀ (n a b : Nat),
    Cslib.Crypto.AES.mulAux n (Cslib.Crypto.AES.xtime a) b =
      Cslib.Crypto.AES.xtime (Cslib.Crypto.AES.mulAux n a b)
  | 0, _, _ => by simp [Cslib.Crypto.AES.mulAux, Cslib.Crypto.AES.xtime]
  | n + 1, a, b => by
    simp only [Cslib.Crypto.AES.mulAux, mulAux_xtime_left n (Cslib.Crypto.AES.xtime a) (b >>> 1),
      Cslib.Crypto.AES.xtime_xor]
    cases b.testBit 0
    · simp [Cslib.Crypto.AES.xtime]
    · simp

private theorem cslib_mul_xtime_left (a b : Nat) :
    Cslib.Crypto.AES.mul (Cslib.Crypto.AES.xtime a) b =
      Cslib.Crypto.AES.xtime (Cslib.Crypto.AES.mul a b) := by
  unfold Cslib.Crypto.AES.mul
  rw [Nat.mod_eq_of_lt (Cslib.Crypto.AES.xtime_lt a)]
  have hmod : Cslib.Crypto.AES.xtime a = Cslib.Crypto.AES.xtime (a % 256) := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold Cslib.Crypto.AES.xtime
    rw [show (256 : Nat) = 2 ^ 8 from rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < 8
    · have hi1 : i - 1 < 8 := by omega
      simp [hi, hi1]
    · simp [hi]
  rw [hmod]
  exact mulAux_xtime_left 8 (a % 256) b

private theorem cslib_mul_xtimePow_left (k a b : Nat) :
    Cslib.Crypto.AES.mul (xtimePow k a) b = xtimePow k (Cslib.Crypto.AES.mul a b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xtimePow, cslib_mul_xtime_left, ih]

private theorem mulAux_zero_right : ∀ (n a : Nat), Cslib.Crypto.AES.mulAux n a 0 = 0
  | 0, _ => rfl
  | n + 1, a => by simp [Cslib.Crypto.AES.mulAux, mulAux_zero_right n]

private theorem cslib_mul_one_right (a : Nat) : Cslib.Crypto.AES.mul a 1 = a % 256 := by
  simp [Cslib.Crypto.AES.mul, Cslib.Crypto.AES.mulAux]

private theorem cslib_mul_pow2_right (j : Nat) (hj : j < 8) (a : Nat) :
    Cslib.Crypto.AES.mul a (1 <<< j) = xtimePow j (a % 256) := by
  have haux : ∀ (n k x : Nat), k < n →
      Cslib.Crypto.AES.mulAux n x (1 <<< k) = xtimePow k x := by
    intro n
    induction n with
    | zero => intro _ _ hk; omega
    | succ n ih =>
      intro k x hk
      cases k with
      | zero =>
        simp [Cslib.Crypto.AES.mulAux, xtimePow, mulAux_zero_right]
      | succ k =>
        have hbit : (1 <<< (k + 1)).testBit 0 = false := by
          simp
        have hsh : (1 <<< (k + 1)) >>> 1 = 1 <<< k := by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.pow_succ]
          omega
        simp only [Cslib.Crypto.AES.mulAux, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor,
          hsh, ih k _ (by omega), xtimePow_xtime]
  exact haux 8 j (a % 256) hj

private theorem xtimePow_one_lt8 (i : Nat) (hi : i < 8) :
    xtimePow i 1 = 1 <<< i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [xtimePow, ih (by omega), Cslib.Crypto.AES.xtime]
    have hbit7 : (1 <<< i).testBit 7 = false := by
      rw [Nat.testBit_shiftLeft]
      cases h : 7 - i with
      | zero => omega
      | succ m => simp [Nat.testBit_succ]
    rw [hbit7]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hlt : 1 * 2 ^ i * 2 ^ 1 < 256 := by
      have hle : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have h6 : (2 : Nat) ^ 6 = 64 := by decide
      rw [h6] at hle
      simp only [Nat.one_mul, Nat.pow_one]
      omega
    rw [Nat.mod_eq_of_lt hlt, Nat.one_mul, Nat.one_mul, Nat.pow_one, Nat.pow_succ]

private theorem cslib_mul_basis (i j : Fin 8) :
    Cslib.Crypto.AES.mul (1 <<< i.val) (1 <<< j.val) = xtimePow (i.val + j.val) 1 := by
  rw [← xtimePow_one_lt8 i.val i.isLt, cslib_mul_xtimePow_left,
    cslib_mul_pow2_right j.val j.isLt 1]
  exact xtimePow_add i.val j.val 1

private def stdProduct (b c : SByte) : Standards.Fips197.Poly :=
  (List.finRange 8).foldl (fun p i => if c[i] then p ^^^ Standards.Fips197.poly b <<< i.val else p) 0

private def stdReduce (p : Standards.Fips197.Poly) : Standards.Fips197.Poly :=
  (List.finRange 7).reverse.foldl
    (fun p i => if p[8 + i.val] then p ^^^ Standards.Fips197.m <<< i.val else p) p

private theorem ite_pure_yield {α : Type} (c : Bool) (t e : α) :
    (if c = true then pure (f := Id) (ForInStep.yield t) else pure (ForInStep.yield e)) =
      pure (ForInStep.yield (if c = true then t else e)) := by
  cases c <;> rfl

private theorem ite_pure_yield_prop {α : Type} {p : Prop} [Decidable p] (t e : α) :
    (if p then pure (f := Id) (ForInStep.yield t) else pure (ForInStep.yield e)) =
      pure (ForInStep.yield (if p then t else e)) := by
  split <;> rfl

private theorem stdMul_eq (b c : SByte) : b • c = (stdReduce (stdProduct b c)).setWidth 8 := by
  simp only [Standards.Fips197.mul, stdReduce, stdProduct, ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

private theorem foldl_poly_xor {ι : Type}
    {f g h : Standards.Fips197.Poly → ι → Standards.Fips197.Poly}
    (H : ∀ p q i, h (p ^^^ q) i = f p i ^^^ g q i)
    (l : List ι) (p q : Standards.Fips197.Poly) :
    l.foldl h (p ^^^ q) = l.foldl f p ^^^ l.foldl g q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, H, ih]

private theorem ite_poly_xor (c d : Bool) (p q r : Standards.Fips197.Poly) :
    (if (c ^^ d) = true then p ^^^ q ^^^ r else p ^^^ q) =
      (if c = true then p ^^^ r else p) ^^^ (if d = true then q ^^^ r else q) := by
  ext i hi
  cases c <;> cases d <;> simp [BitVec.getElem_xor] <;>
    cases p[i] <;> cases q[i] <;> cases r[i] <;> rfl

private theorem stdReduce_xor (p q : Standards.Fips197.Poly) :
    stdReduce (p ^^^ q) = stdReduce p ^^^ stdReduce q :=
  foldl_poly_xor (fun p q i => by rw [BitVec.getElem_xor, ite_poly_xor]) _ p q

private theorem std_xor_mul (a b c : SByte) : (a ^^^ b) • c = a • c ^^^ b • c := by
  have hprod : stdProduct (a ^^^ b) c = stdProduct a c ^^^ stdProduct b c := by
    refine foldl_poly_xor (fun p q i => ?_) _ 0 0
    have hpoly : Standards.Fips197.poly (a ^^^ b) =
        Standards.Fips197.poly a ^^^ Standards.Fips197.poly b := by
      unfold Standards.Fips197.poly
      exact (BitVec.xor_append (x₁ := 0#7) (x₂ := 0#7)).symm
    split
    · rw [hpoly, BitVec.shiftLeft_xor_distrib]
      ext j hj
      simp only [BitVec.getElem_xor]
      cases p[j] <;> cases q[j] <;>
        cases (Standards.Fips197.poly a <<< i.val)[j] <;>
        cases (Standards.Fips197.poly b <<< i.val)[j] <;> rfl
    · rfl
  simp only [stdMul_eq, hprod, stdReduce_xor, BitVec.setWidth_xor]

private theorem std_mul_xor (a b c : SByte) : a • (b ^^^ c) = a • b ^^^ a • c := by
  have hprod : stdProduct a (b ^^^ c) = stdProduct a b ^^^ stdProduct a c := by
    refine foldl_poly_xor (fun p q i => ?_) _ 0 0
    rw [Fin.getElem_fin, BitVec.getElem_xor, ite_poly_xor]
    rfl
  simp only [stdMul_eq, hprod, stdReduce_xor, BitVec.setWidth_xor]

private def Additive (f : SByte → SByte) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

private theorem Additive.ext {f g : SByte → SByte} (hf : Additive f) (hg : Additive g)
    (h : ∀ i : Fin 8, f (1#8 <<< i.val) = g (1#8 <<< i.val)) (b : SByte) : f b = g b := by
  let sum (l : List (Fin 8)) (b : SByte) : SByte :=
    l.foldr (fun i s => if b[i] then 1#8 <<< i.val ^^^ s else s) 0
  have hstep : ∀ (j : Fin 8) (c : Bool) (s : SByte) (k : Nat) (hk : k < 8),
      (if c then 1#8 <<< j.val ^^^ s else s)[k] =
        if j.val = k then (c ^^ s[k]) else s[k] := by
    intro ⟨jv, hj⟩ c s k hk
    cases c
    · simp
    · simp only [↓reduceIte, BitVec.getElem_xor]
      have hbit : (1#8 <<< jv)[k] = decide (jv = k) := by
        rw [BitVec.getElem_shiftLeft]
        by_cases hjk : k < jv
        · simp [hjk, show jv ≠ k by omega]
        · simp only [hjk, decide_false, Bool.not_false, Bool.true_and]
          rw [show (1#8 : SByte) = BitVec.ofNat 8 1 from rfl, getElem_ofNat8 1 (k - jv) (by omega)]
          by_cases e : jv = k
          · subst e; simp
          · cases hsub : k - jv with
            | zero => omega
            | succ m => simp [e, Nat.testBit_succ]
      rw [hbit]
      by_cases e : jv = k <;> simp [e]
  have hfold_bit : ∀ (x : SByte) (l : List (Fin 8)), l.Nodup →
      ∀ (k : Nat) (hk : k < 8), (sum l x)[k] = if ⟨k, hk⟩ ∈ l then x[k] else false := by
    intro x l
    induction l with
    | nil => intro _ k hk; simp [sum]
    | cons a l ih =>
      intro hnd k hk
      obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [sum, List.foldr_cons]
      rw [hstep a x[a] (sum l x) k hk, ih hnd' k hk]
      by_cases e : a.val = k
      · have ha : ⟨k, hk⟩ = a := Fin.ext e.symm
        simp [e, ha, hnotmem]
      · have hne : ⟨k, hk⟩ ≠ a := fun h => e (congrArg Fin.val h).symm
        simp [e, hne]
  have hall : ∀ x : SByte, sum (List.finRange 8) x = x := by
    intro x
    ext k hk
    rw [hfold_bit x (List.finRange 8) (List.nodup_finRange 8) k hk]
    simp [List.mem_finRange]
  rw [← hall b]
  induction List.finRange 8 with
  | nil =>
    have hf0 : f 0 = 0 := by
      have := hf 0 0
      simpa using this
    have hg0 : g 0 = 0 := by
      have := hg 0 0
      simpa using this
    exact hf0.trans hg0.symm
  | cons i l ih =>
    simp only [sum, List.foldr_cons] at *
    split
    · rw [hf, hg, h, ih]
    · exact ih

private theorem Additive.ext₂ (f g : SByte → SByte → SByte)
    (hf : ∀ c, Additive (f · c)) (hg : ∀ c, Additive (g · c))
    (hf' : ∀ b, Additive (f b)) (hg' : ∀ b, Additive (g b))
    (h : ∀ i j : Fin 8, f (1#8 <<< i.val) (1#8 <<< j.val) = g (1#8 <<< i.val) (1#8 <<< j.val))
    (b c : SByte) : f b c = g b c :=
  (hf c).ext (hg c) (fun i => (hf' _).ext (hg' _) (h i) c) b

private def cslibMulBV (a b : SByte) : SByte :=
  BitVec.ofNat 8 (Cslib.Crypto.AES.mul a.toNat b.toNat)

private theorem cslibMulBV_xor_left (a b c : SByte) :
    cslibMulBV (a ^^^ b) c = cslibMulBV a c ^^^ cslibMulBV b c := by
  apply BitVec.eq_of_toNat_eq
  simp only [cslibMulBV, BitVec.toNat_ofNat, BitVec.toNat_xor,
    Cslib.Crypto.AES.mul_xor_left,
    Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _),
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Cslib.Crypto.AES.mul_lt _ _)
      (Cslib.Crypto.AES.mul_lt _ _))]

private theorem cslibMulBV_xor_right (a b c : SByte) :
    cslibMulBV a (b ^^^ c) = cslibMulBV a b ^^^ cslibMulBV a c := by
  apply BitVec.eq_of_toNat_eq
  simp only [cslibMulBV, BitVec.toNat_ofNat, BitVec.toNat_xor,
    cslib_mul_xor_right,
    Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _),
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Cslib.Crypto.AES.mul_lt _ _)
      (Cslib.Crypto.AES.mul_lt _ _))]

private theorem stdProduct_basis (i j : Fin 8) :
    stdProduct (1#8 <<< i.val) (1#8 <<< j.val) = 1#15 <<< (i.val + j.val) := by
  have hall : ∀ a b : Fin 8,
      stdProduct (1#8 <<< a.val) (1#8 <<< b.val) = 1#15 <<< (a.val + b.val) := by
    decide +kernel
  exact hall i j

private theorem stdReduce_basis (k : Fin 15) :
    (stdReduce (1#15 <<< k.val)).setWidth 8 = BitVec.ofNat 8 (xtimePow k.val 1) := by
  have hall : ∀ m : Fin 15,
      (stdReduce (1#15 <<< m.val)).setWidth 8 = BitVec.ofNat 8 (xtimePow m.val 1) := by
    decide +kernel
  exact hall k

private theorem toNat_one_shiftLeft (i : Fin 8) : (1#8 <<< i.val).toNat = 1 <<< i.val := by
  have hall : ∀ m : Fin 8, (1#8 <<< m.val).toNat = 1 <<< m.val := by decide
  exact hall i

/-- `Cslib.Crypto.AES.mul` agrees with `Standards.Fips197.mul` (`•`) on all pairs of bytes. -/
theorem mul_eq_stdMul (a b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.mul a.toNat b.toNat) = a • b := by
  refine Additive.ext₂ cslibMulBV Standards.Fips197.mul
    (fun c a₁ a₂ => cslibMulBV_xor_left a₁ a₂ c)
    (fun c a₁ a₂ => std_xor_mul a₁ a₂ c)
    (fun a b₁ b₂ => cslibMulBV_xor_right a b₁ b₂)
    (fun a b₁ b₂ => std_mul_xor a b₁ b₂)
    (fun i j => ?_) a b
  rw [stdMul_eq, stdProduct_basis i j, stdReduce_basis ⟨i.val + j.val, by omega⟩]
  unfold cslibMulBV
  rw [toNat_one_shiftLeft i, toNat_one_shiftLeft j, cslib_mul_basis i j]

/-- `Cslib.Crypto.AES.mul` reads only the low 8 bits and matches `Standards.Fips197.mul`. -/
theorem mul_eq_stdMul_nat (a b : Nat) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.mul a b) = BitVec.ofNat 8 a • BitVec.ofNat 8 b := by
  have hmod : Cslib.Crypto.AES.mul a b = Cslib.Crypto.AES.mul (a % 256) (b % 256) := by
    have hmulAux : ∀ (n x y : Nat),
        Cslib.Crypto.AES.mulAux n x y = Cslib.Crypto.AES.mulAux n x (y % 2 ^ n) := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro x y
        have hy : (y >>> 1) % 2 ^ n = ((y % 2 ^ (n + 1)) >>> 1) % 2 ^ n := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          by_cases hi : i < n
          · simp [hi, show 1 + i < n + 1 by omega]
          · simp [hi]
        simp only [Cslib.Crypto.AES.mulAux, Nat.testBit_mod_two_pow,
          show 0 < n + 1 by omega, decide_true, Bool.true_and]
        rw [ih _ (y >>> 1), ih _ ((y % 2 ^ (n + 1)) >>> 1), hy]
    simp only [Cslib.Crypto.AES.mul, Nat.mod_mod]
    exact hmulAux 8 (a % 256) b
  rw [hmod]
  simpa only [BitVec.toNat_ofNat] using mul_eq_stdMul (BitVec.ofNat 8 a) (BitVec.ofNat 8 b)

private theorem std_mul_comm (a b : SByte) : a • b = b • a := by
  refine Additive.ext₂ Standards.Fips197.mul (fun a b => b • a)
    (fun _ _ _ => std_xor_mul ..) std_mul_xor std_mul_xor (fun _ _ _ => std_xor_mul ..)
    (fun i j => ?_) a b
  rw [← mul_eq_stdMul, ← mul_eq_stdMul, toNat_one_shiftLeft i, toNat_one_shiftLeft j,
    cslib_mul_basis i j, cslib_mul_basis j i, Nat.add_comm]

private theorem std_mul_one (a : SByte) : a • 1#8 = a := by
  rw [← mul_eq_stdMul, show (1#8 : SByte).toNat = 1 from rfl, cslib_mul_one_right,
    Nat.mod_eq_of_lt a.isLt]
  exact BitVec.eq_of_toNat_eq (by simp)

private theorem std_one_mul (a : SByte) : 1#8 • a = a :=
  (std_mul_comm 1#8 a).trans (std_mul_one a)

private theorem std_mul_assoc (a b c : SByte) : (a • b) • c = a • (b • c) := by
  refine Additive.ext (f := fun a => (a • b) • c) (g := fun a => a • (b • c))
    (fun _ _ => by simp only [std_xor_mul])
    (fun _ _ => std_xor_mul ..)
    (fun i => Additive.ext₂
      (fun b c => (1#8 <<< i.val • b) • c)
      (fun b c => 1#8 <<< i.val • (b • c))
      (fun _ _ _ => by simp only [std_xor_mul, std_mul_xor])
      (fun _ _ _ => by simp only [std_xor_mul, std_mul_xor])
      (fun _ _ _ => std_mul_xor ..)
      (fun _ _ _ => by simp only [std_mul_xor])
      (fun j k => ?_) b c) a
  rw [← mul_eq_stdMul, ← mul_eq_stdMul, ← mul_eq_stdMul, ← mul_eq_stdMul]
  rw [toNat_one_shiftLeft i, toNat_one_shiftLeft j, toNat_one_shiftLeft k]
  have h1 : (BitVec.ofNat 8 (Cslib.Crypto.AES.mul (1 <<< i.val) (1 <<< j.val))).toNat =
      Cslib.Crypto.AES.mul (1 <<< i.val) (1 <<< j.val) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _)]
  have h2 : (BitVec.ofNat 8 (Cslib.Crypto.AES.mul (1 <<< j.val) (1 <<< k.val))).toNat =
      Cslib.Crypto.AES.mul (1 <<< j.val) (1 <<< k.val) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _)]
  rw [h1, h2]
  rw [cslib_mul_basis i j, cslib_mul_xtimePow_left, cslib_mul_pow2_right k.val k.isLt 1, xtimePow_add]
  rw [cslib_mul_basis j k, ← xtimePow_one_lt8 i.val i.isLt, cslib_mul_xtimePow_left]
  have hcomm_one : Cslib.Crypto.AES.mul 1 (xtimePow (j.val + k.val) 1) =
      xtimePow (j.val + k.val) 1 := by
    have hlt : xtimePow (j.val + k.val) 1 < 256 := by
      cases hjk : j.val + k.val with
      | zero => decide
      | succ m => exact Cslib.Crypto.AES.xtime_lt _
    have hc := std_one_mul (BitVec.ofNat 8 (xtimePow (j.val + k.val) 1))
    rw [← mul_eq_stdMul] at hc
    have hct := congrArg BitVec.toNat hc
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _)] using hct
  rw [hcomm_one, xtimePow_add, Nat.add_assoc]

private theorem std_pow_add (b : SByte) (i j : Nat) :
    Standards.Fips197.pow b (i + j) = Standards.Fips197.pow b i • Standards.Fips197.pow b j := by
  induction j with
  | zero => exact (std_mul_one _).symm
  | succ j ih => rw [← Nat.add_assoc, Standards.Fips197.pow, ih, Standards.Fips197.pow, std_mul_assoc]

private theorem std_pow_sq (k : Nat) (x : SByte) :
    Standards.Fips197.pow (x • x) k = Standards.Fips197.pow x (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : Standards.Fips197.pow x 2 = x • x := by
      simp [Standards.Fips197.pow, show (0x01 : SByte) = 1#8 from rfl, std_one_mul]
    rw [Standards.Fips197.pow, ih, Nat.mul_succ, std_pow_add, h2]

private theorem sqChain_eq_pow (n : Nat) (s acc : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.sqChain n s.toNat acc.toNat) =
      acc • Standards.Fips197.pow (s • s) (2 ^ n - 1) := by
  induction n generalizing s acc with
  | zero =>
    simp [Cslib.Crypto.AES.sqChain, Standards.Fips197.pow, show (0x01 : SByte) = 1#8 from rfl,
      std_mul_one]
  | succ n ih =>
    simp only [Cslib.Crypto.AES.sqChain]
    have hs : BitVec.ofNat 8 (Cslib.Crypto.AES.mul s.toNat s.toNat) = s • s := mul_eq_stdMul s s
    have h1 : Cslib.Crypto.AES.mul s.toNat s.toNat = (s • s).toNat := by
      have := congrArg BitVec.toNat hs
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _)] using this
    have h2 : Cslib.Crypto.AES.mul acc.toNat (s • s).toNat = (acc • (s • s)).toNat := by
      have := congrArg BitVec.toNat (mul_eq_stdMul acc (s • s))
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Cslib.Crypto.AES.mul_lt _ _)] using this
    rw [h1, h2, ih (s • s) (acc • (s • s)), std_pow_sq, std_mul_assoc]
    have h1pow : Standards.Fips197.pow (s • s) 1 = s • s := by
      simp [Standards.Fips197.pow, show (0x01 : SByte) = 1#8 from rfl, std_one_mul]
    calc
      acc • (s • s) • Standards.Fips197.pow (s • s) (2 * (2 ^ n - 1))
        = acc • (Standards.Fips197.pow (s • s) 1 •
            Standards.Fips197.pow (s • s) (2 * (2 ^ n - 1))) := by rw [h1pow]
      _ = acc • Standards.Fips197.pow (s • s) (1 + 2 * (2 ^ n - 1)) := by rw [← std_pow_add]
      _ = acc • Standards.Fips197.pow (s • s) (2 ^ (n + 1) - 1) := by
          congr 2
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [Nat.pow_succ]
          omega

/-- `Cslib.Crypto.AES.inv` computes `Standards.Fips197.pow b 254` on every byte. -/
theorem inv_eq_pow254 (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.inv b.toNat) = Standards.Fips197.pow b 254 := by
  have h := sqChain_eq_pow 7 b 1#8
  simp only [Cslib.Crypto.AES.inv, show (1#8 : SByte).toNat = 1 from rfl, std_one_mul] at h ⊢
  rw [h, std_pow_sq]
  rfl

/-- On every nonzero byte, `Cslib.Crypto.AES.inv` matches `Standards.Fips197.inverse`. -/
theorem inv_eq_inverse (b : SByte) (hb : b ≠ 0x00) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.inv b.toNat) = Standards.Fips197.inverse b hb :=
  inv_eq_pow254 b

/-- Non-vacuity witness for `inv_eq_inverse` precondition `b ≠ 0x00`. -/
example : ∃ (b : SByte) (hb : b ≠ 0x00),
    BitVec.ofNat 8 (Cslib.Crypto.AES.inv b.toNat) = Standards.Fips197.inverse b hb :=
  ⟨0x53, by decide, inv_eq_inverse 0x53 (by decide)⟩

/-- Total step 1 of FIPS 197 S-box (with `0x00 ↦ 0x00`): matches `Cslib.Crypto.AES.inv`. -/
theorem inv_eq_sbox_step1 (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.inv b.toNat) =
      if h : b = 0x00 then 0x00 else Standards.Fips197.inverse b h := by
  by_cases h : b = 0x00
  · subst h
    simp [Cslib.Crypto.AES.inv_zero]
  · simp only [h, ↓reduceDIte]
    exact inv_eq_inverse b h

/-! ## S-box, inverse S-box, and Canright S-box (FIPS 197 Sections 5.1.1 & 5.3.2) -/

private theorem testBit_rotr (x : SByte) (k : Nat) (hk : k < 8) (i : Nat) (hi : i < 8) :
    (Cslib.Crypto.AES.rotr x.toNat k).testBit i = x[(i + k) % 8]'(Nat.mod_lt _ (by omega)) := by
  unfold Cslib.Crypto.AES.rotr
  rw [Nat.mod_eq_of_lt x.isLt, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hlt : i + k < 8
  · have hge : ¬ (8 - k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false,
      Nat.mod_eq_of_lt hlt]
    rw [Nat.add_comm k i, ← BitVec.getElem_eq_testBit_toNat x (i + k) hlt]
  · have hge : 8 - k ≤ i := by omega
    have hhi : x.toNat.testBit (k + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hmod : (i + k) % 8 = i - (8 - k) := by omega
    simp only [hhi, hge, decide_true, Bool.true_and, Bool.false_or, hmod]
    exact (BitVec.getElem_eq_testBit_toNat x (i - (8 - k)) (by omega)).symm

private theorem affine_eq_stdAffine (x : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.affine x.toNat) =
      Standards.Fips197.byte (Vector.ofFn fun i : Fin 8 =>
        x[i] ^^ x[(i + 4) mod 8] ^^ x[(i + 5) mod 8] ^^ x[(i + 6) mod 8] ^^
          x[(i + 7) mod 8] ^^ (Standards.Fips197.byte #v[0, 1, 1, 0, 0, 0, 1, 1])[i]).reverse := by
  ext i hi
  have hc : (Standards.Fips197.byte #v[0, 1, 1, 0, 0, 0, 1, 1])[i] = (0x63 : Nat).testBit i := by
    rw [getElem_byte _ i hi]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [getElem_ofNat8 _ i hi, getElem_byte _ i hi]
  simp only [Cslib.Crypto.AES.affine, Nat.mod_eq_of_lt x.isLt, Nat.testBit_xor,
    Vector.getElem_reverse, Vector.getElem_ofFn, show 7 - (7 - i) = i by omega, Fin.getElem_fin, hc]
  rw [testBit_rotr x 4 (by omega) i hi, testBit_rotr x 5 (by omega) i hi,
    testBit_rotr x 6 (by omega) i hi, testBit_rotr x 7 (by omega) i hi,
    ← BitVec.getElem_eq_testBit_toNat x i hi]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [Standards.mod]

/-- `Cslib.Crypto.AES.sbox` agrees with `Standards.Fips197.SBOX` on every byte. -/
theorem sbox_eq_SBOX (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.sbox b.toNat) = Standards.Fips197.SBOX b := by
  unfold Cslib.Crypto.AES.sbox Standards.Fips197.SBOX
  have hinv : Cslib.Crypto.AES.inv b.toNat =
      (if h : b = 0x00 then (0x00 : SByte) else Standards.Fips197.inverse b h).toNat := by
    have hlt : Cslib.Crypto.AES.inv b.toNat < 256 := by
      unfold Cslib.Crypto.AES.inv Cslib.Crypto.AES.sqChain
      exact Cslib.Crypto.AES.mul_lt _ _
    have := congrArg BitVec.toNat (inv_eq_sbox_step1 b)
    simpa [Nat.mod_eq_of_lt hlt] using this
  rw [hinv]
  exact affine_eq_stdAffine _

/-- `Cslib.Crypto.AES.subByte` agrees with `Standards.Fips197.SBOX` on every byte. -/
theorem subByte_eq_SBOX (b : CByte) :
    byteToStd (Cslib.Crypto.AES.subByte b) = Standards.Fips197.SBOX (byteToStd b) := by
  rw [← sbox_eq_SBOX (byteToStd b)]
  have hlt : Cslib.Crypto.AES.sbox b.val < 256 := by
    rw [Cslib.Crypto.AES.sbox_eq_sboxTable b.isLt]
    exact Cslib.Crypto.AES.sboxTable_getD_lt b.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Cslib.Crypto.AES.subByte_val, Nat.mod_eq_of_lt hlt]

/-- Canright's compact tower-field forward S-box (`Canright.sbox`) agrees with `SBOX`. -/
theorem canright_sbox_eq_SBOX (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.Canright.sbox b.toNat) = Standards.Fips197.SBOX b := by
  rw [Cslib.Crypto.AES.Canright.sbox_eq, sbox_eq_SBOX]

private theorem sbox_injective : Function.Injective Standards.Fips197.SBOX := by
  intro a b h
  have ha := subByte_eq_SBOX (stdToByte a)
  have hb := subByte_eq_SBOX (stdToByte b)
  simp only [byteToStd_stdToByte] at ha hb
  have hsub : Cslib.Crypto.AES.subByte (stdToByte a) = Cslib.Crypto.AES.subByte (stdToByte b) := by
    have h1 : byteToStd (Cslib.Crypto.AES.subByte (stdToByte a)) =
        byteToStd (Cslib.Crypto.AES.subByte (stdToByte b)) := ha.trans (h.trans hb.symm)
    simpa using congrArg stdToByte h1
  have hinv := congrArg Cslib.Crypto.AES.invSubByte hsub
  simp only [Cslib.Crypto.AES.invSubByte_subByte] at hinv
  simpa using congrArg byteToStd hinv

private theorem INVSBOX_SBOX (b : SByte) :
    Standards.Fips197.INVSBOX (Standards.Fips197.SBOX b) = b := by
  have loop (l : List (Fin 256)) (t : Vector SByte 256)
      (h : b.toFin ∈ l ∨ t[(Standards.Fips197.SBOX b).toFin] = b) :
      (l.foldl (fun (t : Vector SByte 256) a =>
        t.set (Standards.Fips197.SBOX (BitVec.ofFin a)).toFin (BitVec.ofFin a)) t)[(Standards.Fips197.SBOX b).toFin] = b := by
    induction l generalizing t with
    | nil => simpa using h
    | cons a l ih =>
      refine ih _ ?_
      rw [Fin.getElem_fin, Vector.getElem_set]
      split
      next e =>
        have hbv : Standards.Fips197.SBOX (BitVec.ofFin a) = Standards.Fips197.SBOX b :=
          BitVec.eq_of_toNat_eq e
        exact Or.inr (sbox_injective hbv)
      next e =>
        exact h.imp_left fun m => (List.mem_cons.1 m).resolve_left fun e' => by
          subst e'
          exact e (by simp)
  simp only [Standards.Fips197.INVSBOX, Standards.Fips197.switched,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  exact loop _ _ (Or.inl (List.mem_finRange _))

/-- `Cslib.Crypto.AES.invSubByte` agrees with `Standards.Fips197.INVSBOX` on every byte. -/
theorem invSubByte_eq_INVSBOX (b : CByte) :
    byteToStd (Cslib.Crypto.AES.invSubByte b) = Standards.Fips197.INVSBOX (byteToStd b) := by
  have hsub := subByte_eq_SBOX (Cslib.Crypto.AES.invSubByte b)
  rw [Cslib.Crypto.AES.subByte_invSubByte] at hsub
  rw [hsub, INVSBOX_SBOX]

/-- `Cslib.Crypto.AES.invSbox` agrees with `Standards.Fips197.INVSBOX` on every byte. -/
theorem invSbox_eq_INVSBOX (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.invSbox b.toNat) = Standards.Fips197.INVSBOX b := by
  have h := invSubByte_eq_INVSBOX (stdToByte b)
  simp only [byteToStd_stdToByte] at h
  rw [← h]
  have hlt : Cslib.Crypto.AES.invSbox b.toNat < 256 := by
    rw [Cslib.Crypto.AES.invSbox_eq_invSboxTable b.isLt]
    exact Cslib.Crypto.AES.invSboxTable_getD_lt b.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Cslib.Crypto.AES.invSubByte_val, Nat.mod_eq_of_lt hlt]

private theorem canright_mvm_lt (v : Nat) (M : List Nat) (hM : ∀ x ∈ M, x < 256) :
    Cslib.Crypto.AES.Canright.mvm v M < 256 := by
  have hfold : ∀ (l : List Nat) (acc : Nat), acc < 256 →
      l.foldl (fun acc j => if v.testBit (7 - j) then acc ^^^ M.getD j 0 else acc) acc < 256 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons j l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · have hget : M.getD j 0 < 256 := by
          rw [List.getD_eq_getElem?_getD]
          cases h : M[j]? with
          | none => decide
          | some y => exact hM y (List.mem_of_getElem? h)
        exact Nat.xor_lt_two_pow (n := 8) hacc hget
      · exact hacc
  exact hfold (List.range 8) 0 (by decide)

/-- Canright's compact tower-field inverse S-box (`Canright.invSbox`) agrees with `INVSBOX`. -/
theorem canright_invSbox_eq_INVSBOX (b : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.Canright.invSbox b.toNat) = Standards.Fips197.INVSBOX b := by
  have h1 := Cslib.Crypto.AES.Canright.sbox_invSbox b.isLt
  have h2 := Cslib.Crypto.AES.invSbox_sbox (b := Cslib.Crypto.AES.Canright.invSbox b.toNat)
  have hlt : Cslib.Crypto.AES.Canright.invSbox b.toNat < 256 :=
    canright_mvm_lt _ Cslib.Crypto.AES.Canright.X2A (by decide)
  have heq : Cslib.Crypto.AES.Canright.invSbox b.toNat = Cslib.Crypto.AES.invSbox b.toNat := by
    rw [← h2 hlt, h1]
  rw [heq, invSbox_eq_INVSBOX]

/-! ## Round transformations (FIPS 197 Sections 5.1 & 5.3) -/

private theorem word_mk_eq {α : Type} {a0 a1 a2 a3 b0 b1 b2 b3 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    #v[a0, a1, a2, a3] = #v[b0, b1, b2, b3] := by
  subst h0; subst h1; subst h2; subst h3; rfl

/-- `Cslib.Crypto.AES.subWord` agrees with `Standards.Fips197.SUBWORD`. -/
theorem subWord_eq_SUBWORD (w : Cslib.Crypto.AES.AESWord) :
    wordToStd (Cslib.Crypto.AES.subWord w) = Standards.Fips197.SUBWORD (wordToStd w) :=
  word_mk_eq (subByte_eq_SBOX w.b0) (subByte_eq_SBOX w.b1)
    (subByte_eq_SBOX w.b2) (subByte_eq_SBOX w.b3)

/-- `Cslib.Crypto.AES.rotWord` agrees with `Standards.Fips197.ROTWORD`. -/
theorem rotWord_eq_ROTWORD (w : Cslib.Crypto.AES.AESWord) :
    wordToStd (Cslib.Crypto.AES.rotWord w) = Standards.Fips197.ROTWORD (wordToStd w) :=
  rfl

private theorem state_map_eq (f : CByte → CByte) (g : SByte → SByte)
    (hfg : ∀ b, byteToStd (f b) = g (byteToStd b)) (s : Cslib.Crypto.AES.AESState) :
    stateToStd
      { c0 := { b0 := f s.c0.b0, b1 := f s.c0.b1, b2 := f s.c0.b2, b3 := f s.c0.b3 }
        c1 := { b0 := f s.c1.b0, b1 := f s.c1.b1, b2 := f s.c1.b2, b3 := f s.c1.b3 }
        c2 := { b0 := f s.c2.b0, b1 := f s.c2.b1, b2 := f s.c2.b2, b3 := f s.c2.b3 }
        c3 := { b0 := f s.c3.b0, b1 := f s.c3.b1, b2 := f s.c3.b2, b3 := f s.c3.b3 } } =
      Standards.Fips197.array fun r c => g (stateToStd s)[r][c] := by
  apply state_ext
  intro r c hr hc
  rw [stateToStd, get_ofColumns, get_array, stateToStd, Fin.getElem_fin, Fin.getElem_fin,
    get_ofColumns]
  match r, c with
  | 0, 0 => exact hfg s.c0.b0
  | 1, 0 => exact hfg s.c0.b1
  | 2, 0 => exact hfg s.c0.b2
  | 3, 0 => exact hfg s.c0.b3
  | 0, 1 => exact hfg s.c1.b0
  | 1, 1 => exact hfg s.c1.b1
  | 2, 1 => exact hfg s.c1.b2
  | 3, 1 => exact hfg s.c1.b3
  | 0, 2 => exact hfg s.c2.b0
  | 1, 2 => exact hfg s.c2.b1
  | 2, 2 => exact hfg s.c2.b2
  | 3, 2 => exact hfg s.c2.b3
  | 0, 3 => exact hfg s.c3.b0
  | 1, 3 => exact hfg s.c3.b1
  | 2, 3 => exact hfg s.c3.b2
  | 3, 3 => exact hfg s.c3.b3

/-- `Cslib.Crypto.AES.subBytes` agrees with `Standards.Fips197.SUBBYTES`. -/
theorem subBytes_eq_SUBBYTES (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.subBytes s) = Standards.Fips197.SUBBYTES (stateToStd s) :=
  state_map_eq Cslib.Crypto.AES.subByte Standards.Fips197.SBOX subByte_eq_SBOX s

/-- `Cslib.Crypto.AES.invSubBytes` agrees with `Standards.Fips197.INVSUBBYTES`. -/
theorem invSubBytes_eq_INVSUBBYTES (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.invSubBytes s) = Standards.Fips197.INVSUBBYTES (stateToStd s) :=
  state_map_eq Cslib.Crypto.AES.invSubByte Standards.Fips197.INVSBOX invSubByte_eq_INVSBOX s

/-- `Cslib.Crypto.AES.shiftRows` agrees with `Standards.Fips197.SHIFTROWS`. -/
theorem shiftRows_eq_SHIFTROWS (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.shiftRows s) = Standards.Fips197.SHIFTROWS (stateToStd s) := by
  apply state_ext
  intro r c hr hc
  rw [stateToStd, get_ofColumns, Standards.Fips197.SHIFTROWS, get_array, stateToStd,
    Fin.getElem_fin, Fin.getElem_fin, get_ofColumns]
  simp only [stateToColumns, Cslib.Crypto.AES.shiftRows]
  match r, c with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0
  | 0, 1 | 1, 1 | 2, 1 | 3, 1
  | 0, 2 | 1, 2 | 2, 2 | 3, 2
  | 0, 3 | 1, 3 | 2, 3 | 3, 3 => rfl

/-- `Cslib.Crypto.AES.invShiftRows` agrees with `Standards.Fips197.INVSHIFTROWS`. -/
theorem invShiftRows_eq_INVSHIFTROWS (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.invShiftRows s) = Standards.Fips197.INVSHIFTROWS (stateToStd s) := by
  apply state_ext
  intro r c hr hc
  rw [stateToStd, get_ofColumns, Standards.Fips197.INVSHIFTROWS, get_array, stateToStd,
    Fin.getElem_fin, Fin.getElem_fin, get_ofColumns]
  simp only [stateToColumns, Cslib.Crypto.AES.invShiftRows]
  match r, c with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0
  | 0, 1 | 1, 1 | 2, 1 | 3, 1
  | 0, 2 | 1, 2 | 2, 2 | 3, 2
  | 0, 3 | 1, 3 | 2, 3 | 3, 3 => rfl

private theorem byteToStd_mul_const (a : CByte) (k : SByte) :
    BitVec.ofNat 8 (Cslib.Crypto.AES.mul a.val k.toNat) = k • byteToStd a := by
  rw [← toNat_byteToStd a, mul_eq_stdMul, std_mul_comm]

private theorem ofNat_xor4 (x0 x1 x2 x3 : Nat) :
    BitVec.ofNat 8 (x0 ^^^ x1 ^^^ x2 ^^^ x3) =
      BitVec.ofNat 8 x0 ^^^ BitVec.ofNat 8 x1 ^^^ BitVec.ofNat 8 x2 ^^^ BitVec.ofNat 8 x3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hi : i < 8 <;> simp [hi]

private theorem byteToStd_mk_eq_ofNat (n : Nat) (hn : n < 2 ^ 8) :
    byteToStd ⟨n, hn⟩ = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [byteToStd, Nat.mod_eq_of_lt hn]

private theorem mulWord_mk (a0 a1 a2 a3 b0 b1 b2 b3 : SByte) :
    Standards.Fips197.mulWord #v[a0, a1, a2, a3] #v[b0, b1, b2, b3] = #v[
      a0 • b0 ^^^ a3 • b1 ^^^ a2 • b2 ^^^ a1 • b3,
      a1 • b0 ^^^ a0 • b1 ^^^ a3 • b2 ^^^ a2 • b3,
      a2 • b0 ^^^ a1 • b1 ^^^ a0 • b2 ^^^ a3 • b3,
      a3 • b0 ^^^ a2 • b1 ^^^ a1 • b2 ^^^ a0 • b3] := rfl

/-- `Cslib.Crypto.AES.mixColumn` agrees with `mulWord #v[0x02, 0x01, 0x01, 0x03]`. -/
theorem mixColumn_eq_mulWord (w : Cslib.Crypto.AES.AESWord) :
    wordToStd (Cslib.Crypto.AES.mixColumn w) =
      Standards.Fips197.mulWord #v[0x02, 0x01, 0x01, 0x03] (wordToStd w) := by
  have h01 (x : SByte) : (0x01 : SByte) • x = x := std_one_mul x
  have h02 (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 2) = 0x02 • byteToStd x :=
    byteToStd_mul_const x 0x02
  have h03 (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 3) = 0x03 • byteToStd x :=
    byteToStd_mul_const x 0x03
  have hval (x : CByte) : BitVec.ofNat 8 x.val = byteToStd x :=
    BitVec.eq_of_toNat_eq (by simp)
  unfold wordToStd Cslib.Crypto.AES.mixColumn
  rw [mulWord_mk]
  apply word_mk_eq
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h02, h03, hval, hval, h01, h01]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, hval, h02, h03, hval, h01, h01]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, hval, hval, h02, h03, h01, h01]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h03, hval, hval, h02, h01, h01]

private theorem vec4_map {α β : Type} (f : α → β) (a b c d : α) :
    (#v[a, b, c, d]).map f = #v[f a, f b, f c, f d] := by
  ext i hi : 1
  rw [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 => rfl

/-- `Cslib.Crypto.AES.mixColumns` agrees with `Standards.Fips197.MIXCOLUMNS`. -/
theorem mixColumns_eq_MIXCOLUMNS (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.mixColumns s) = Standards.Fips197.MIXCOLUMNS (stateToStd s) := by
  simp only [stateToStd, Standards.Fips197.MIXCOLUMNS, columns_ofColumns, Cslib.Crypto.AES.mixColumns,
    stateToColumns, vec4_map]
  congr 1
  exact word_mk_eq (mixColumn_eq_mulWord s.c0) (mixColumn_eq_mulWord s.c1)
    (mixColumn_eq_mulWord s.c2) (mixColumn_eq_mulWord s.c3)

/-- `Cslib.Crypto.AES.invMixColumn` agrees with `mulWord #v[0x0e, 0x09, 0x0d, 0x0b]`. -/
theorem invMixColumn_eq_mulWord (w : Cslib.Crypto.AES.AESWord) :
    wordToStd (Cslib.Crypto.AES.invMixColumn w) =
      Standards.Fips197.mulWord #v[0x0e, 0x09, 0x0d, 0x0b] (wordToStd w) := by
  have h0e (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 0x0e) = 0x0e • byteToStd x :=
    byteToStd_mul_const x 0x0e
  have h0b (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 0x0b) = 0x0b • byteToStd x :=
    byteToStd_mul_const x 0x0b
  have h0d (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 0x0d) = 0x0d • byteToStd x :=
    byteToStd_mul_const x 0x0d
  have h09 (x : CByte) : BitVec.ofNat 8 (Cslib.Crypto.AES.mul x.val 0x09) = 0x09 • byteToStd x :=
    byteToStd_mul_const x 0x09
  unfold wordToStd Cslib.Crypto.AES.invMixColumn
  rw [mulWord_mk]
  apply word_mk_eq
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h0e, h0b, h0d, h09]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h09, h0e, h0b, h0d]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h0d, h09, h0e, h0b]
  · rw [byteToStd_mk_eq_ofNat, ofNat_xor4, h0b, h0d, h09, h0e]

/-- `Cslib.Crypto.AES.invMixColumns` agrees with `Standards.Fips197.INVMIXCOLUMNS`. -/
theorem invMixColumns_eq_INVMIXCOLUMNS (s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.invMixColumns s) = Standards.Fips197.INVMIXCOLUMNS (stateToStd s) := by
  simp only [stateToStd, Standards.Fips197.INVMIXCOLUMNS, columns_ofColumns,
    Cslib.Crypto.AES.invMixColumns, stateToColumns, vec4_map]
  congr 1
  exact word_mk_eq (invMixColumn_eq_mulWord s.c0) (invMixColumn_eq_mulWord s.c1)
    (invMixColumn_eq_mulWord s.c2) (invMixColumn_eq_mulWord s.c3)

/-- `Cslib.Crypto.AES.addRoundKey` agrees with `Standards.Fips197.ADDROUNDKEY`. -/
theorem addRoundKey_eq_ADDROUNDKEY (s rk : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.addRoundKey s rk) =
      Standards.Fips197.ADDROUNDKEY (stateToStd s) (stateToColumns rk) := by
  simp only [stateToStd, Standards.Fips197.ADDROUNDKEY, columns_ofColumns,
    Cslib.Crypto.AES.addRoundKey]
  congr 1
  ext c hc : 1
  match c with
  | 0 | 1 | 2 | 3 => simp [stateToColumns]

/-! ## Key expansion and round constants (FIPS 197 Section 5.2) -/

/-- All ten FIPS 197 Table 5 round constants match `Cslib.Crypto.AES.rconWord`. -/
def aesRconBytes : Vector CByte 10 :=
  #v[0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]

theorem rconWord_eq_Rcon (j : Nat) (h : 1 ≤ j ∧ j ≤ 10) :
    wordToStd (Cslib.Crypto.AES.rconWord aesRconBytes[j - 1]) = Standards.Fips197.Rcon j h := by
  match j, h with
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

/-- Non-vacuity witness for `rconWord_eq_Rcon` precondition `1 ≤ j ∧ j ≤ 10`. -/
example : ∃ (j : Nat) (h : 1 ≤ j ∧ j ≤ 10),
    wordToStd (Cslib.Crypto.AES.rconWord aesRconBytes[j - 1]) = Standards.Fips197.Rcon j h :=
  ⟨1, ⟨by decide, by decide⟩, rconWord_eq_Rcon 1 ⟨by decide, by decide⟩⟩

private theorem get_four {α : Type} {n : Nat} (u : Vector α n) (i : Nat) (h : i + 3 < n)
    (j : Nat) (hj : j < 4) :
    (Standards.Fips197.four u i h)[j] = u[i + j] := by
  match j with
  | 0 | 1 | 2 | 3 => rfl

private theorem val_mod_nat (a n : Nat) [NeZero n] :
    ((a : Int) mod n).val = a % n := by
  have hn : 0 < n := Nat.pos_of_neZero n
  unfold Standards.mod
  change ((a : Int) % (n : Int)).toNat = a % n
  have hcast : (a : Int) % (n : Int) = ((a % n : Nat) : Int) := (Int.natCast_emod a n).symm
  rw [hcast]
  exact Int.toNat_natCast (a % n)

private def stdTemp (Nk : Nat) {Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (i : Nat) (hi : Nk ≤ i ∧ i ≤ 4 * Nr + 3) (a : Standards.Fips197.Word) :
    Standards.Fips197.Word :=
  if (i mod Nk).val = 0 then
    Standards.Fips197.SUBWORD (Standards.Fips197.ROTWORD a) ^^^
      Standards.Fips197.Rcon (i / Nk) (Standards.Fips197.Rcon_index hi)
  else if Nk > 6 ∧ (i mod Nk).val = 4 then Standards.Fips197.SUBWORD a else a

private theorem foldl_between {σ : Type} {a b : Nat} (P : Nat → σ → Prop)
    (f : σ → {i : Nat // a ≤ i ∧ i ≤ b} → σ) (hab : a ≤ b + 1)
    {s : σ} (h0 : P a s)
    (hstep : ∀ k (hk : a ≤ k ∧ k ≤ b) s, P k s → P (k + 1) (f s ⟨k, hk⟩)) :
    P (b + 1) ((Standards.between a b).foldl f s) := by
  unfold Standards.between
  rw [List.foldl_map]
  suffices ∀ (m : Nat) (hm : m ≤ b + 1 - a) (l : List (Fin (b + 1 - a))),
      l = (List.finRange (b + 1 - a)).drop m →
      ∀ s, P (a + m) s →
        P (b + 1) (l.foldl (fun s (i : Fin (b + 1 - a)) => f s ⟨a + i.val, by omega⟩) s) by
    simpa using this 0 (by omega) (List.finRange (b + 1 - a)) rfl s (by simpa using h0)
  intro m hm l hl
  have hlen : l.length = b + 1 - a - m := by simp [hl]
  induction hrem : b + 1 - a - m generalizing m l with
  | zero =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (hlen.trans hrem)
    subst hnil
    intro s hs
    have : a + m = b + 1 := by omega
    rwa [this] at hs
  | succ r ih =>
    intro s hs
    have hm_lt : m < b + 1 - a := by omega
    have hcons : l = ⟨m, hm_lt⟩ :: (List.finRange (b + 1 - a)).drop (m + 1) := by
      rw [hl]
      rw [List.drop_eq_getElem_cons (by simp [hm_lt])]
      simp
    rw [hcons, List.foldl_cons]
    have hs' : P (a + (m + 1)) (f s ⟨a + m, by omega⟩) := by
      simpa [Nat.add_assoc] using hstep (a + m) (by omega) s hs
    exact ih (m + 1) (by omega) _ rfl (by simp) (by omega) _ hs'

private theorem keyExpansion_eq_foldl (Nk : Nat) {Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (key : Vector SByte (4 * Nk)) :
    Standards.Fips197.KEYEXPANSION Nk key =
      (Standards.between Nk (4 * Nr + 3)).foldl
        (fun w i => w.set i (w[i.val - Nk]'(by omega) ^^^ stdTemp Nk i i.2 (w[i.val - 1]'(by omega))) (by omega))
        ((List.finRange Nk).foldl
          (fun w i => w.set i (Standards.Fips197.four key (4 * i))
            (by have := Standards.Fips197.table3 Nk; omega))
          (Vector.replicate _ (Vector.replicate _ 0x00))) := by
  simp only [Standards.Fips197.KEYEXPANSION, ite_pure_yield_prop, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  congr 1
  funext w i
  simp only [stdTemp]
  split
  · rfl
  · split <;> rfl

private theorem get_KEYEXPANSION (Nk : Nat) {Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (key : Vector SByte (4 * Nk)) (i : Nat) (hi : i < 4 * (Nr + 1)) :
    (Standards.Fips197.KEYEXPANSION Nk key)[i] =
      if h : i < Nk then Standards.Fips197.four key (4 * i)
      else (Standards.Fips197.KEYEXPANSION Nk key)[i - Nk] ^^^
        stdTemp Nk i (by omega) (Standards.Fips197.KEYEXPANSION Nk key)[i - 1] := by
  have ht := Standards.Fips197.table3 Nk
  rw [keyExpansion_eq_foldl]
  refine foldl_between
    (fun k (w : Standards.Fips197.Schedule Nr) =>
      ∀ j (hj : j < 4 * (Nr + 1)), j < k →
        w[j] = if h : j < Nk then Standards.Fips197.four key (4 * j)
               else w[j - Nk] ^^^ stdTemp Nk j (by omega) w[j - 1])
    _ (by omega) (fun j _ h => ?_) (fun k hk w ih j hj h => ?_) i hi (by omega)
  · have loop (l : List (Fin Nk)) (w : Standards.Fips197.Schedule Nr)
        (hl : ⟨j, h⟩ ∈ l ∨ w[j] = Standards.Fips197.four key (4 * j)) :
        (l.foldl (fun (w : Standards.Fips197.Schedule Nr) (m : Fin Nk) =>
          w.set m (Standards.Fips197.four key (4 * m)) (by omega)) w)[j] =
          Standards.Fips197.four key (4 * j) := by
      induction l generalizing w with
      | nil => simpa using hl
      | cons m l ih =>
        refine ih _ ?_
        rw [Vector.getElem_set]
        split
        next e => subst e; exact Or.inr rfl
        next e =>
          simpa [Fin.ext_iff, Ne.symm e] using hl
    simp only [h, ↓reduceDIte]
    exact loop _ _ (Or.inl (List.mem_finRange _))
  · simp only [Vector.getElem_set]
    split
    next e =>
      subst e
      have hnk : ¬ k < Nk := by omega
      have h1 : k ≠ k - Nk := by omega
      have h2 : k ≠ k - 1 := by omega
      simp [hnk, h1, h2]
    next e =>
      rw [ih j hj (by omega)]
      have h1 : k ≠ j - Nk := by omega
      have h2 : k ≠ j - 1 := by omega
      simp [h1, h2]

private theorem vec_getElem_congr {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (hi : i < n) (hj : j < n) (h : i = j) : v[i] = v[j] := by
  subst h; rfl

private theorem std_four_eq_stateToColumns {n : Nat} (w : Vector Standards.Fips197.Word n)
    (r : Nat) (hr : 4 * r + 3 < n) (s : Cslib.Crypto.AES.AESState)
    (h0 : wordToStd s.c0 = w[4 * r])
    (h1 : wordToStd s.c1 = w[4 * r + 1])
    (h2 : wordToStd s.c2 = w[4 * r + 2])
    (h3 : wordToStd s.c3 = w[4 * r + 3]) :
    stateToColumns s = Standards.Fips197.four w (4 * r) hr := by
  ext c hc : 1
  match c with
  | 0 => simpa [stateToColumns, Standards.Fips197.four] using h0
  | 1 => simpa [stateToColumns, Standards.Fips197.four] using h1
  | 2 => simpa [stateToColumns, Standards.Fips197.four] using h2
  | 3 => simpa [stateToColumns, Standards.Fips197.four] using h3

private theorem stateToColumns_get {n : Nat} (w : Vector Standards.Fips197.Word n)
    (r : Nat) (hr : 4 * r + 3 < n) (s : Cslib.Crypto.AES.AESState)
    (h : stateToColumns s = Standards.Fips197.four w (4 * r) hr) :
    wordToStd s.c0 = w[4 * r] ∧
    wordToStd s.c1 = w[4 * r + 1] ∧
    wordToStd s.c2 = w[4 * r + 2] ∧
    wordToStd s.c3 = w[4 * r + 3] := by
  have h0 := congrArg (fun v => v[0]) h
  have h1 := congrArg (fun v => v[1]) h
  have h2 := congrArg (fun v => v[2]) h
  have h3 := congrArg (fun v => v[3]) h
  exact ⟨h0, h1, h2, h3⟩

private theorem aes128NextKey_step (key : Cslib.Crypto.FixedBytes 16) (r : Nat)
    (hr1 : 1 ≤ r) (hr10 : r ≤ 10) (prev : Cslib.Crypto.AES.AESState)
    (hprev : stateToColumns prev =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key))
        (4 * (r - 1)) (by omega)) :
    stateToColumns (Cslib.Crypto.AES.aes128NextKey prev aesRconBytes[r - 1]) =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key))
        (4 * r) (by omega) := by
  set w := Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key)
  obtain ⟨hp0', hp1', hp2', hp3'⟩ := stateToColumns_get w (r - 1) (by omega) prev hprev
  have hp0 : wordToStd prev.c0 = w[4 * r - 4]'(by omega) :=
    hp0'.trans (vec_getElem_congr w _ _ (by omega))
  have hp1 : wordToStd prev.c1 = w[4 * r - 3]'(by omega) :=
    hp1'.trans (vec_getElem_congr w _ _ (by omega))
  have hp2 : wordToStd prev.c2 = w[4 * r - 2]'(by omega) :=
    hp2'.trans (vec_getElem_congr w _ _ (by omega))
  have hp3 : wordToStd prev.c3 = w[4 * r - 1]'(by omega) :=
    hp3'.trans (vec_getElem_congr w _ _ (by omega))
  have hw0 : w[4 * r]'(by omega) =
      w[4 * r - 4]'(by omega) ^^^
        (Standards.Fips197.SUBWORD (Standards.Fips197.ROTWORD (w[4 * r - 1]'(by omega))) ^^^
          Standards.Fips197.Rcon r ⟨hr1, hr10⟩) := by
    rw [get_KEYEXPANSION 4 (fixedBytesToVec key) (4 * r) (by omega)]
    simp only [show ¬ 4 * r < 4 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * r : Nat) : Int) mod 4).val = 0 := by
      rw [val_mod_nat]; omega
    simp only [eq_true hmod, ↓reduceIte]
    have hrcon : Standards.Fips197.Rcon ((4 * r) / 4) (Standards.Fips197.Rcon_index (by omega)) =
        Standards.Fips197.Rcon r ⟨hr1, hr10⟩ := by
      congr 1; omega
    rw [hrcon]
  have hw1 : w[4 * r + 1]'(by omega) = w[4 * r - 3]'(by omega) ^^^ w[4 * r]'(by omega) := by
    rw [get_KEYEXPANSION 4 (fixedBytesToVec key) (4 * r + 1) (by omega)]
    simp only [show ¬ 4 * r + 1 < 4 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * r + 1 : Nat) : Int) mod 4).val = 1 := by
      rw [val_mod_nat]; omega
    simp only [hmod, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (4 > 6 ∧ (1 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * r + 1 - 4) (j := 4 * r - 3) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * r + 1 - 1) (j := 4 * r) (by omega) (by omega) (by omega)]
  have hw2 : w[4 * r + 2]'(by omega) = w[4 * r - 2]'(by omega) ^^^ w[4 * r + 1]'(by omega) := by
    rw [get_KEYEXPANSION 4 (fixedBytesToVec key) (4 * r + 2) (by omega)]
    simp only [show ¬ 4 * r + 2 < 4 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * r + 2 : Nat) : Int) mod 4).val = 2 := by
      rw [val_mod_nat]; omega
    simp only [hmod, show (2 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (4 > 6 ∧ (2 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * r + 2 - 4) (j := 4 * r - 2) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * r + 2 - 1) (j := 4 * r + 1) (by omega) (by omega) (by omega)]
  have hw3 : w[4 * r + 3]'(by omega) = w[4 * r - 1]'(by omega) ^^^ w[4 * r + 2]'(by omega) := by
    rw [get_KEYEXPANSION 4 (fixedBytesToVec key) (4 * r + 3) (by omega)]
    simp only [show ¬ 4 * r + 3 < 4 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * r + 3 : Nat) : Int) mod 4).val = 3 := by
      rw [val_mod_nat]; omega
    simp only [hmod, show (3 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (4 > 6 ∧ (3 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * r + 3 - 4) (j := 4 * r - 1) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * r + 3 - 1) (j := 4 * r + 2) (by omega) (by omega) (by omega)]
  set nxt := Cslib.Crypto.AES.aes128NextKey prev aesRconBytes[r - 1]
  have hc0 : wordToStd nxt.c0 = w[4 * r]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev.c0
      (Cslib.Crypto.AES.xorWord (Cslib.Crypto.AES.subWord (Cslib.Crypto.AES.rotWord prev.c3))
        (Cslib.Crypto.AES.rconWord aesRconBytes[r - 1]))) = _
    rw [wordToStd_xorWord, wordToStd_xorWord, subWord_eq_SUBWORD, rotWord_eq_ROTWORD,
      rconWord_eq_Rcon r ⟨hr1, hr10⟩, hp0, hp3, hw0]
  have hc1 : wordToStd nxt.c1 = w[4 * r + 1]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev.c1 nxt.c0) = _
    rw [wordToStd_xorWord, hp1, hc0, hw1]
  have hc2 : wordToStd nxt.c2 = w[4 * r + 2]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev.c2 nxt.c1) = _
    rw [wordToStd_xorWord, hp2, hc1, hw2]
  have hc3 : wordToStd nxt.c3 = w[4 * r + 3]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev.c3 nxt.c2) = _
    rw [wordToStd_xorWord, hp3, hc2, hw3]
  exact std_four_eq_stateToColumns w r (by omega) nxt hc0 hc1 hc2 hc3

private theorem keyExpansion_init_word {Nk Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (key : Cslib.Crypto.FixedBytes (4 * Nk)) (j : Nat) (hj : j < Nk) :
    wordToStd
      { b0 := key ⟨4 * j, by omega⟩
        b1 := key ⟨4 * j + 1, by omega⟩
        b2 := key ⟨4 * j + 2, by omega⟩
        b3 := key ⟨4 * j + 3, by omega⟩ } =
      (Standards.Fips197.KEYEXPANSION Nk (fixedBytesToVec key))[j]'(by
        have := Standards.Fips197.table3 Nk; omega) := by
  have ht := Standards.Fips197.table3 Nk
  rw [get_KEYEXPANSION Nk (fixedBytesToVec key) j (by omega)]
  simp only [hj, ↓reduceDIte]
  ext k hk : 1
  rw [get_four]
  simp only [wordToStd, fixedBytesToVec, Vector.getElem_ofFn]
  match k with
  | 0 | 1 | 2 | 3 => rfl

/-- Extract round key `r` from a `Standards.Fips197.Schedule Nr` as an `AESState`. -/
def scheduleRoundKey {Nr : Nat} (w : Standards.Fips197.Schedule Nr) (r : Nat) (hr : r ≤ Nr) :
    Cslib.Crypto.AES.AESState :=
  stdToState (Standards.Fips197.ofColumns (Standards.Fips197.four w (4 * r) (by omega)))

@[simp] theorem stateToColumns_scheduleRoundKey {Nr : Nat} (w : Standards.Fips197.Schedule Nr)
    (r : Nat) (hr : r ≤ Nr) :
    stateToColumns (scheduleRoundKey w r hr) = Standards.Fips197.four w (4 * r) (by omega) := by
  rw [← columns_stateToStd, scheduleRoundKey, stateToStd_stdToState, columns_ofColumns]

private theorem state_eq_scheduleRoundKey {Nr : Nat} (w : Standards.Fips197.Schedule Nr)
    (r : Nat) (hr : r ≤ Nr) (s : Cslib.Crypto.AES.AESState)
    (h : stateToColumns s = Standards.Fips197.four w (4 * r) (by omega)) :
    s = scheduleRoundKey w r hr := by
  have hs : stateToStd s = Standards.Fips197.ofColumns (Standards.Fips197.four w (4 * r) (by omega)) := by
    unfold stateToStd
    rw [h]
  simpa [scheduleRoundKey] using congrArg stdToState hs

private theorem aes128NextKey_rk (key : Cslib.Crypto.FixedBytes 16) (r : Nat)
    (hr1 : 1 ≤ r) (hr10 : r ≤ 10) :
    let w := Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key)
    Cslib.Crypto.AES.aes128NextKey (scheduleRoundKey w (r - 1) (by omega)) aesRconBytes[r - 1] =
      scheduleRoundKey w r hr10 :=
  state_eq_scheduleRoundKey _ r hr10 _
    (aes128NextKey_step key r hr1 hr10 _ (stateToColumns_scheduleRoundKey _ (r - 1) (by omega)))

/-- The full 11-element list produced by `aes128ExpandKey` equals the round keys of
`Standards.Fips197.KEYEXPANSION 4`. -/
theorem aes128ExpandKey_eq_schedule (key : Cslib.Crypto.FixedBytes 16) :
    let w := Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key)
    Cslib.Crypto.AES.aes128ExpandKey key =
      [scheduleRoundKey w 0 (by omega), scheduleRoundKey w 1 (by omega),
       scheduleRoundKey w 2 (by omega), scheduleRoundKey w 3 (by omega),
       scheduleRoundKey w 4 (by omega), scheduleRoundKey w 5 (by omega),
       scheduleRoundKey w 6 (by omega), scheduleRoundKey w 7 (by omega),
       scheduleRoundKey w 8 (by omega), scheduleRoundKey w 9 (by omega),
       scheduleRoundKey w 10 (by omega)] := by
  intro w
  let k0 := Cslib.Crypto.AES.AESState.ofFixedBytes key
  let k1 := Cslib.Crypto.AES.aes128NextKey k0 0x01
  let k2 := Cslib.Crypto.AES.aes128NextKey k1 0x02
  let k3 := Cslib.Crypto.AES.aes128NextKey k2 0x04
  let k4 := Cslib.Crypto.AES.aes128NextKey k3 0x08
  let k5 := Cslib.Crypto.AES.aes128NextKey k4 0x10
  let k6 := Cslib.Crypto.AES.aes128NextKey k5 0x20
  let k7 := Cslib.Crypto.AES.aes128NextKey k6 0x40
  let k8 := Cslib.Crypto.AES.aes128NextKey k7 0x80
  let k9 := Cslib.Crypto.AES.aes128NextKey k8 0x1b
  let k10 := Cslib.Crypto.AES.aes128NextKey k9 0x36
  change [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] = _
  have h0 : k0 = scheduleRoundKey w 0 (by omega) :=
    state_eq_scheduleRoundKey w 0 (by omega) k0
      (std_four_eq_stateToColumns _ 0 (by omega) _
        (keyExpansion_init_word (Nk := 4) key 0 (by omega))
        (keyExpansion_init_word (Nk := 4) key 1 (by omega))
        (keyExpansion_init_word (Nk := 4) key 2 (by omega))
        (keyExpansion_init_word (Nk := 4) key 3 (by omega)))
  have h1 : k1 = scheduleRoundKey w 1 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k0 aesRconBytes[0] = _; rw [h0]; exact aes128NextKey_rk key 1 (by omega) (by omega)
  have h2 : k2 = scheduleRoundKey w 2 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k1 aesRconBytes[1] = _; rw [h1]; exact aes128NextKey_rk key 2 (by omega) (by omega)
  have h3 : k3 = scheduleRoundKey w 3 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k2 aesRconBytes[2] = _; rw [h2]; exact aes128NextKey_rk key 3 (by omega) (by omega)
  have h4 : k4 = scheduleRoundKey w 4 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k3 aesRconBytes[3] = _; rw [h3]; exact aes128NextKey_rk key 4 (by omega) (by omega)
  have h5 : k5 = scheduleRoundKey w 5 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k4 aesRconBytes[4] = _; rw [h4]; exact aes128NextKey_rk key 5 (by omega) (by omega)
  have h6 : k6 = scheduleRoundKey w 6 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k5 aesRconBytes[5] = _; rw [h5]; exact aes128NextKey_rk key 6 (by omega) (by omega)
  have h7 : k7 = scheduleRoundKey w 7 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k6 aesRconBytes[6] = _; rw [h6]; exact aes128NextKey_rk key 7 (by omega) (by omega)
  have h8 : k8 = scheduleRoundKey w 8 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k7 aesRconBytes[7] = _; rw [h7]; exact aes128NextKey_rk key 8 (by omega) (by omega)
  have h9 : k9 = scheduleRoundKey w 9 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k8 aesRconBytes[8] = _; rw [h8]; exact aes128NextKey_rk key 9 (by omega) (by omega)
  have h10 : k10 = scheduleRoundKey w 10 (by omega) := by
    change Cslib.Crypto.AES.aes128NextKey k9 aesRconBytes[9] = _; rw [h9]; exact aes128NextKey_rk key 10 (by omega) (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Every round key of `aes128ExpandKey` matches the corresponding 4-word slice of
`Standards.Fips197.KEYEXPANSION 4`. -/
theorem aes128ExpandKey_round_eq (key : Cslib.Crypto.FixedBytes 16) (r : Fin 11) :
    stateToColumns ((Cslib.Crypto.AES.aes128ExpandKey key)[r.val]'(by simp [r.isLt])) =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key))
        (4 * r.val) (by omega) := by
  simp only [aes128ExpandKey_eq_schedule]
  rcases r with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    exact stateToColumns_scheduleRoundKey _ _ (by omega)

/-- Flatten a list of `Nr + 1` round keys into a `Standards.Fips197.Schedule Nr`. -/
def roundKeysToSchedule {Nr : Nat} (rks : List Cslib.Crypto.AES.AESState)
    (hlen : rks.length = Nr + 1) : Standards.Fips197.Schedule Nr :=
  Vector.ofFn fun i => (stateToColumns (rks[i.val / 4]'(by omega)))[i.val % 4]'(by omega)

/-- Full word-level schedule equivalence for AES-128 key expansion. -/
theorem aes128ExpandKey_eq_KEYEXPANSION (key : Cslib.Crypto.FixedBytes 16) :
    roundKeysToSchedule (Cslib.Crypto.AES.aes128ExpandKey key)
        (Cslib.Crypto.AES.length_aes128ExpandKey key) =
      Standards.Fips197.KEYEXPANSION 4 (fixedBytesToVec key) := by
  ext i hi : 1
  simp only [roundKeysToSchedule, Vector.getElem_ofFn]
  have hr : i / 4 < 11 := by omega
  have hround := congrArg (fun v => v[i % 4]'(by omega)) (aes128ExpandKey_round_eq key ⟨i / 4, hr⟩)
  dsimp only at hround
  rw [get_four] at hround
  exact hround.trans (vec_getElem_congr _ _ _ (by omega))

private theorem aes256NextEvenKey_step (key : Cslib.Crypto.FixedBytes 32) (m : Nat)
    (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (prev2 prev1 : Cslib.Crypto.AES.AESState)
    (hprev2 : stateToColumns prev2 =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m - 2)) (by omega))
    (hprev1 : stateToColumns prev1 =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m - 1)) (by omega)) :
    stateToColumns (Cslib.Crypto.AES.aes256NextEvenKey prev2 prev1 aesRconBytes[m - 1]) =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m)) (by omega) := by
  set w := Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key)
  obtain ⟨hp20', hp21', hp22', hp23'⟩ := stateToColumns_get w (2 * m - 2) (by omega) prev2 hprev2
  obtain ⟨_, _, _, hp13'⟩ := stateToColumns_get w (2 * m - 1) (by omega) prev1 hprev1
  have hp20 : wordToStd prev2.c0 = w[8 * m - 8]'(by omega) :=
    hp20'.trans (vec_getElem_congr w _ _ (by omega))
  have hp21 : wordToStd prev2.c1 = w[8 * m - 7]'(by omega) :=
    hp21'.trans (vec_getElem_congr w _ _ (by omega))
  have hp22 : wordToStd prev2.c2 = w[8 * m - 6]'(by omega) :=
    hp22'.trans (vec_getElem_congr w _ _ (by omega))
  have hp23 : wordToStd prev2.c3 = w[8 * m - 5]'(by omega) :=
    hp23'.trans (vec_getElem_congr w _ _ (by omega))
  have hp13 : wordToStd prev1.c3 = w[8 * m - 1]'(by omega) :=
    hp13'.trans (vec_getElem_congr w _ _ (by omega))
  have hw0 : w[4 * (2 * m)]'(by omega) =
      w[8 * m - 8]'(by omega) ^^^
        (Standards.Fips197.SUBWORD (Standards.Fips197.ROTWORD (w[8 * m - 1]'(by omega))) ^^^
          Standards.Fips197.Rcon m ⟨hm1, by omega⟩) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m)) (by omega)]
    simp only [show ¬ 4 * (2 * m) < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m) : Nat) : Int) mod 8).val = 0 := by rw [val_mod_nat]; omega
    simp only [hmod, ↓reduceIte, show 4 * (2 * m) / 8 = m by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m) - 8) (j := 8 * m - 8) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m) - 1) (j := 8 * m - 1) (by omega) (by omega) (by omega)]
  have hw1 : w[4 * (2 * m) + 1]'(by omega) = w[8 * m - 7]'(by omega) ^^^ w[4 * (2 * m)]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m) + 1) (by omega)]
    simp only [show ¬ 4 * (2 * m) + 1 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m) + 1 : Nat) : Int) mod 8).val = 1 := by rw [val_mod_nat]; omega
    simp only [hmod, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (1 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m) + 1 - 8) (j := 8 * m - 7) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m) + 1 - 1) (j := 4 * (2 * m)) (by omega) (by omega) (by omega)]
  have hw2 : w[4 * (2 * m) + 2]'(by omega) = w[8 * m - 6]'(by omega) ^^^ w[4 * (2 * m) + 1]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m) + 2) (by omega)]
    simp only [show ¬ 4 * (2 * m) + 2 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m) + 2 : Nat) : Int) mod 8).val = 2 := by rw [val_mod_nat]; omega
    simp only [hmod, show (2 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (2 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m) + 2 - 8) (j := 8 * m - 6) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m) + 2 - 1) (j := 4 * (2 * m) + 1) (by omega) (by omega) (by omega)]
  have hw3 : w[4 * (2 * m) + 3]'(by omega) = w[8 * m - 5]'(by omega) ^^^ w[4 * (2 * m) + 2]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m) + 3) (by omega)]
    simp only [show ¬ 4 * (2 * m) + 3 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m) + 3 : Nat) : Int) mod 8).val = 3 := by rw [val_mod_nat]; omega
    simp only [hmod, show (3 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (3 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m) + 3 - 8) (j := 8 * m - 5) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m) + 3 - 1) (j := 4 * (2 * m) + 2) (by omega) (by omega) (by omega)]
  set nxt := Cslib.Crypto.AES.aes256NextEvenKey prev2 prev1 aesRconBytes[m - 1]
  have hc0 : wordToStd nxt.c0 = w[4 * (2 * m)]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c0
      (Cslib.Crypto.AES.xorWord (Cslib.Crypto.AES.subWord (Cslib.Crypto.AES.rotWord prev1.c3))
        (Cslib.Crypto.AES.rconWord aesRconBytes[m - 1]))) = _
    rw [wordToStd_xorWord, wordToStd_xorWord, subWord_eq_SUBWORD, rotWord_eq_ROTWORD,
      rconWord_eq_Rcon m ⟨hm1, by omega⟩, hp20, hp13, hw0]
  have hc1 : wordToStd nxt.c1 = w[4 * (2 * m) + 1]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c1 nxt.c0) = _
    rw [wordToStd_xorWord, hp21, hc0, hw1]
  have hc2 : wordToStd nxt.c2 = w[4 * (2 * m) + 2]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c2 nxt.c1) = _
    rw [wordToStd_xorWord, hp22, hc1, hw2]
  have hc3 : wordToStd nxt.c3 = w[4 * (2 * m) + 3]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c3 nxt.c2) = _
    rw [wordToStd_xorWord, hp23, hc2, hw3]
  exact std_four_eq_stateToColumns w (2 * m) (by omega) nxt hc0 hc1 hc2 hc3

private theorem aes256NextOddKey_step (key : Cslib.Crypto.FixedBytes 32) (m : Nat)
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (prev2 prev1 : Cslib.Crypto.AES.AESState)
    (hprev2 : stateToColumns prev2 =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m - 1)) (by omega))
    (hprev1 : stateToColumns prev1 =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m)) (by omega)) :
    stateToColumns (Cslib.Crypto.AES.aes256NextOddKey prev2 prev1) =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * (2 * m + 1)) (by omega) := by
  set w := Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key)
  obtain ⟨hp20', hp21', hp22', hp23'⟩ := stateToColumns_get w (2 * m - 1) (by omega) prev2 hprev2
  obtain ⟨_, _, _, hp13'⟩ := stateToColumns_get w (2 * m) (by omega) prev1 hprev1
  have hp20 : wordToStd prev2.c0 = w[8 * m - 4]'(by omega) :=
    hp20'.trans (vec_getElem_congr w _ _ (by omega))
  have hp21 : wordToStd prev2.c1 = w[8 * m - 3]'(by omega) :=
    hp21'.trans (vec_getElem_congr w _ _ (by omega))
  have hp22 : wordToStd prev2.c2 = w[8 * m - 2]'(by omega) :=
    hp22'.trans (vec_getElem_congr w _ _ (by omega))
  have hp23 : wordToStd prev2.c3 = w[8 * m - 1]'(by omega) :=
    hp23'.trans (vec_getElem_congr w _ _ (by omega))
  have hp13 : wordToStd prev1.c3 = w[8 * m + 3]'(by omega) :=
    hp13'.trans (vec_getElem_congr w _ _ (by omega))
  have hw0 : w[4 * (2 * m + 1)]'(by omega) =
      w[8 * m - 4]'(by omega) ^^^ Standards.Fips197.SUBWORD (w[8 * m + 3]'(by omega)) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m + 1)) (by omega)]
    simp only [show ¬ 4 * (2 * m + 1) < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m + 1) : Nat) : Int) mod 8).val = 4 := by rw [val_mod_nat]; omega
    have hne : (((4 * (2 * m + 1) : Nat) : Int) mod 8).val ≠ 0 := by omega
    have hcond : 8 > 6 ∧ (((4 * (2 * m + 1) : Nat) : Int) mod 8).val = 4 := ⟨by omega, hmod⟩
    simp only [eq_false hne, eq_true hcond, ↓reduceIte]
    rw [vec_getElem_congr w (i := 4 * (2 * m + 1) - 8) (j := 8 * m - 4) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m + 1) - 1) (j := 8 * m + 3) (by omega) (by omega) (by omega)]
  have hw1 : w[4 * (2 * m + 1) + 1]'(by omega) =
      w[8 * m - 3]'(by omega) ^^^ w[4 * (2 * m + 1)]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m + 1) + 1) (by omega)]
    simp only [show ¬ 4 * (2 * m + 1) + 1 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m + 1) + 1 : Nat) : Int) mod 8).val = 5 := by rw [val_mod_nat]; omega
    simp only [hmod, show (5 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (5 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m + 1) + 1 - 8) (j := 8 * m - 3) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m + 1) + 1 - 1) (j := 4 * (2 * m + 1)) (by omega) (by omega) (by omega)]
  have hw2 : w[4 * (2 * m + 1) + 2]'(by omega) =
      w[8 * m - 2]'(by omega) ^^^ w[4 * (2 * m + 1) + 1]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m + 1) + 2) (by omega)]
    simp only [show ¬ 4 * (2 * m + 1) + 2 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m + 1) + 2 : Nat) : Int) mod 8).val = 6 := by rw [val_mod_nat]; omega
    simp only [hmod, show (6 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (6 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m + 1) + 2 - 8) (j := 8 * m - 2) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m + 1) + 2 - 1) (j := 4 * (2 * m + 1) + 1) (by omega) (by omega) (by omega)]
  have hw3 : w[4 * (2 * m + 1) + 3]'(by omega) =
      w[8 * m - 1]'(by omega) ^^^ w[4 * (2 * m + 1) + 2]'(by omega) := by
    rw [get_KEYEXPANSION 8 (fixedBytesToVec key) (4 * (2 * m + 1) + 3) (by omega)]
    simp only [show ¬ 4 * (2 * m + 1) + 3 < 8 by omega, ↓reduceDIte]
    unfold stdTemp
    have hmod : (((4 * (2 * m + 1) + 3 : Nat) : Int) mod 8).val = 7 := by rw [val_mod_nat]; omega
    simp only [hmod, show (7 : Nat) ≠ 0 by omega, ↓reduceIte, show ¬ (8 > 6 ∧ (7 : Nat) = 4) by omega]
    rw [vec_getElem_congr w (i := 4 * (2 * m + 1) + 3 - 8) (j := 8 * m - 1) (by omega) (by omega) (by omega),
      vec_getElem_congr w (i := 4 * (2 * m + 1) + 3 - 1) (j := 4 * (2 * m + 1) + 2) (by omega) (by omega) (by omega)]
  set nxt := Cslib.Crypto.AES.aes256NextOddKey prev2 prev1
  have hc0 : wordToStd nxt.c0 = w[4 * (2 * m + 1)]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c0 (Cslib.Crypto.AES.subWord prev1.c3)) = _
    rw [wordToStd_xorWord, subWord_eq_SUBWORD, hp20, hp13, hw0]
  have hc1 : wordToStd nxt.c1 = w[4 * (2 * m + 1) + 1]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c1 nxt.c0) = _
    rw [wordToStd_xorWord, hp21, hc0, hw1]
  have hc2 : wordToStd nxt.c2 = w[4 * (2 * m + 1) + 2]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c2 nxt.c1) = _
    rw [wordToStd_xorWord, hp22, hc1, hw2]
  have hc3 : wordToStd nxt.c3 = w[4 * (2 * m + 1) + 3]'(by omega) := by
    change wordToStd (Cslib.Crypto.AES.xorWord prev2.c3 nxt.c2) = _
    rw [wordToStd_xorWord, hp23, hc2, hw3]
  exact std_four_eq_stateToColumns w (2 * m + 1) (by omega) nxt hc0 hc1 hc2 hc3

private theorem aes256NextEvenKey_rk (key : Cslib.Crypto.FixedBytes 32) (m : Nat)
    (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    let w := Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key)
    Cslib.Crypto.AES.aes256NextEvenKey
        (scheduleRoundKey w (2 * m - 2) (by omega))
        (scheduleRoundKey w (2 * m - 1) (by omega))
        aesRconBytes[m - 1] =
      scheduleRoundKey w (2 * m) (by omega) :=
  state_eq_scheduleRoundKey _ (2 * m) (by omega) _
    (aes256NextEvenKey_step key m hm1 hm7 _ _
      (stateToColumns_scheduleRoundKey _ (2 * m - 2) (by omega))
      (stateToColumns_scheduleRoundKey _ (2 * m - 1) (by omega)))

private theorem aes256NextOddKey_rk (key : Cslib.Crypto.FixedBytes 32) (m : Nat)
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    let w := Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key)
    Cslib.Crypto.AES.aes256NextOddKey
        (scheduleRoundKey w (2 * m - 1) (by omega))
        (scheduleRoundKey w (2 * m) (by omega)) =
      scheduleRoundKey w (2 * m + 1) (by omega) :=
  state_eq_scheduleRoundKey _ (2 * m + 1) (by omega) _
    (aes256NextOddKey_step key m hm1 hm6 _ _
      (stateToColumns_scheduleRoundKey _ (2 * m - 1) (by omega))
      (stateToColumns_scheduleRoundKey _ (2 * m) (by omega)))

/-- The full 15-element list produced by `aes256ExpandKey` equals the round keys of
`Standards.Fips197.KEYEXPANSION 8`. -/
theorem aes256ExpandKey_eq_schedule (key : Cslib.Crypto.FixedBytes 32) :
    let w := Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key)
    Cslib.Crypto.AES.aes256ExpandKey key =
      [scheduleRoundKey w 0 (by omega), scheduleRoundKey w 1 (by omega),
       scheduleRoundKey w 2 (by omega), scheduleRoundKey w 3 (by omega),
       scheduleRoundKey w 4 (by omega), scheduleRoundKey w 5 (by omega),
       scheduleRoundKey w 6 (by omega), scheduleRoundKey w 7 (by omega),
       scheduleRoundKey w 8 (by omega), scheduleRoundKey w 9 (by omega),
       scheduleRoundKey w 10 (by omega), scheduleRoundKey w 11 (by omega),
       scheduleRoundKey w 12 (by omega), scheduleRoundKey w 13 (by omega),
       scheduleRoundKey w 14 (by omega)] := by
  intro w
  let k0 := Cslib.Crypto.AES.AESState.ofFixedBytes (fun i => key ⟨i.val, by omega⟩)
  let k1 := Cslib.Crypto.AES.AESState.ofFixedBytes (fun i => key ⟨16 + i.val, by omega⟩)
  let k2 := Cslib.Crypto.AES.aes256NextEvenKey k0 k1 0x01
  let k3 := Cslib.Crypto.AES.aes256NextOddKey k1 k2
  let k4 := Cslib.Crypto.AES.aes256NextEvenKey k2 k3 0x02
  let k5 := Cslib.Crypto.AES.aes256NextOddKey k3 k4
  let k6 := Cslib.Crypto.AES.aes256NextEvenKey k4 k5 0x04
  let k7 := Cslib.Crypto.AES.aes256NextOddKey k5 k6
  let k8 := Cslib.Crypto.AES.aes256NextEvenKey k6 k7 0x08
  let k9 := Cslib.Crypto.AES.aes256NextOddKey k7 k8
  let k10 := Cslib.Crypto.AES.aes256NextEvenKey k8 k9 0x10
  let k11 := Cslib.Crypto.AES.aes256NextOddKey k9 k10
  let k12 := Cslib.Crypto.AES.aes256NextEvenKey k10 k11 0x20
  let k13 := Cslib.Crypto.AES.aes256NextOddKey k11 k12
  let k14 := Cslib.Crypto.AES.aes256NextEvenKey k12 k13 0x40
  change [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] = _
  have h0 : k0 = scheduleRoundKey w 0 (by omega) :=
    state_eq_scheduleRoundKey w 0 (by omega) k0
      (std_four_eq_stateToColumns _ 0 (by omega) _
        (keyExpansion_init_word (Nk := 8) key 0 (by omega))
        (keyExpansion_init_word (Nk := 8) key 1 (by omega))
        (keyExpansion_init_word (Nk := 8) key 2 (by omega))
        (keyExpansion_init_word (Nk := 8) key 3 (by omega)))
  have h1 : k1 = scheduleRoundKey w 1 (by omega) :=
    state_eq_scheduleRoundKey w 1 (by omega) k1
      (std_four_eq_stateToColumns _ 1 (by omega) _
        (keyExpansion_init_word (Nk := 8) key 4 (by omega))
        (keyExpansion_init_word (Nk := 8) key 5 (by omega))
        (keyExpansion_init_word (Nk := 8) key 6 (by omega))
        (keyExpansion_init_word (Nk := 8) key 7 (by omega)))
  have h2 : k2 = scheduleRoundKey w 2 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k0 k1 aesRconBytes[0] = _; rw [h0, h1]; exact aes256NextEvenKey_rk key 1 (by omega) (by omega)
  have h3 : k3 = scheduleRoundKey w 3 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k1 k2 = _; rw [h1, h2]; exact aes256NextOddKey_rk key 1 (by omega) (by omega)
  have h4 : k4 = scheduleRoundKey w 4 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k2 k3 aesRconBytes[1] = _; rw [h2, h3]; exact aes256NextEvenKey_rk key 2 (by omega) (by omega)
  have h5 : k5 = scheduleRoundKey w 5 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k3 k4 = _; rw [h3, h4]; exact aes256NextOddKey_rk key 2 (by omega) (by omega)
  have h6 : k6 = scheduleRoundKey w 6 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k4 k5 aesRconBytes[2] = _; rw [h4, h5]; exact aes256NextEvenKey_rk key 3 (by omega) (by omega)
  have h7 : k7 = scheduleRoundKey w 7 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k5 k6 = _; rw [h5, h6]; exact aes256NextOddKey_rk key 3 (by omega) (by omega)
  have h8 : k8 = scheduleRoundKey w 8 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k6 k7 aesRconBytes[3] = _; rw [h6, h7]; exact aes256NextEvenKey_rk key 4 (by omega) (by omega)
  have h9 : k9 = scheduleRoundKey w 9 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k7 k8 = _; rw [h7, h8]; exact aes256NextOddKey_rk key 4 (by omega) (by omega)
  have h10 : k10 = scheduleRoundKey w 10 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k8 k9 aesRconBytes[4] = _; rw [h8, h9]; exact aes256NextEvenKey_rk key 5 (by omega) (by omega)
  have h11 : k11 = scheduleRoundKey w 11 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k9 k10 = _; rw [h9, h10]; exact aes256NextOddKey_rk key 5 (by omega) (by omega)
  have h12 : k12 = scheduleRoundKey w 12 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k10 k11 aesRconBytes[5] = _; rw [h10, h11]; exact aes256NextEvenKey_rk key 6 (by omega) (by omega)
  have h13 : k13 = scheduleRoundKey w 13 (by omega) := by
    change Cslib.Crypto.AES.aes256NextOddKey k11 k12 = _; rw [h11, h12]; exact aes256NextOddKey_rk key 6 (by omega) (by omega)
  have h14 : k14 = scheduleRoundKey w 14 (by omega) := by
    change Cslib.Crypto.AES.aes256NextEvenKey k12 k13 aesRconBytes[6] = _; rw [h12, h13]; exact aes256NextEvenKey_rk key 7 (by omega) (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- Every round key of `aes256ExpandKey` matches the corresponding 4-word slice of
`Standards.Fips197.KEYEXPANSION 8`. -/
theorem aes256ExpandKey_round_eq (key : Cslib.Crypto.FixedBytes 32) (r : Fin 15) :
    stateToColumns ((Cslib.Crypto.AES.aes256ExpandKey key)[r.val]'(by simp [r.isLt])) =
      Standards.Fips197.four (Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key))
        (4 * r.val) (by omega) := by
  simp only [aes256ExpandKey_eq_schedule]
  rcases r with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    exact stateToColumns_scheduleRoundKey _ _ (by omega)

/-- Full word-level schedule equivalence for AES-256 key expansion. -/
theorem aes256ExpandKey_eq_KEYEXPANSION (key : Cslib.Crypto.FixedBytes 32) :
    roundKeysToSchedule (Cslib.Crypto.AES.aes256ExpandKey key)
        (Cslib.Crypto.AES.length_aes256ExpandKey key) =
      Standards.Fips197.KEYEXPANSION 8 (fixedBytesToVec key) := by
  ext i hi : 1
  simp only [roundKeysToSchedule, Vector.getElem_ofFn]
  have hr : i / 4 < 15 := by omega
  have hround := congrArg (fun v => v[i % 4]'(by omega)) (aes256ExpandKey_round_eq key ⟨i / 4, hr⟩)
  dsimp only at hround
  rw [get_four] at hround
  exact hround.trans (vec_getElem_congr _ _ _ (by omega))

/-! ## Generic cipher and inverse cipher (FIPS 197 Algorithms 1 & 3) -/

private theorem aesForwardRound_eq (s rk : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.aesForwardRound s rk) =
      Standards.Fips197.ADDROUNDKEY
        (Standards.Fips197.MIXCOLUMNS
          (Standards.Fips197.SHIFTROWS
            (Standards.Fips197.SUBBYTES (stateToStd s))))
        (stateToColumns rk) := by
  simp only [Cslib.Crypto.AES.aesForwardRound, addRoundKey_eq_ADDROUNDKEY,
    mixColumns_eq_MIXCOLUMNS, shiftRows_eq_SHIFTROWS, subBytes_eq_SUBBYTES]

private theorem aesInverseRound_eq (rk s : Cslib.Crypto.AES.AESState) :
    stateToStd (Cslib.Crypto.AES.aesInverseRound rk s) =
      Standards.Fips197.INVSUBBYTES
        (Standards.Fips197.INVSHIFTROWS
          (Standards.Fips197.INVMIXCOLUMNS
            (Standards.Fips197.ADDROUNDKEY (stateToStd s) (stateToColumns rk)))) := by
  simp only [Cslib.Crypto.AES.aesInverseRound, invSubBytes_eq_INVSUBBYTES,
    invShiftRows_eq_INVSHIFTROWS, invMixColumns_eq_INVMIXCOLUMNS, addRoundKey_eq_ADDROUNDKEY]

/-- `aesEncryptWithKeys` matches `Standards.Fips197.CIPHER` for every round count `Nr` and
arbitrary schedule `w : Schedule Nr`. -/
theorem aesEncryptWithKeys_eq_CIPHER (Nr : Nat) (w : Standards.Fips197.Schedule Nr)
    (block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec
        (Cslib.Crypto.AES.aesEncryptWithKeys
          (scheduleRoundKey w 0 (Nat.zero_le Nr))
          ((Standards.between 1 (Nr - 1)).map fun r => scheduleRoundKey w r.val (by omega))
          (scheduleRoundKey w Nr (le_refl Nr))
          (Cslib.Crypto.AES.AESState.ofFixedBytes block)).toFixedBytes =
      Standards.Fips197.CIPHER (fixedBytesToVec block) Nr w := by
  rw [fixedBytesToVec_toFixedBytes]
  simp only [Cslib.Crypto.AES.aesEncryptWithKeys, Standards.Fips197.CIPHER,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have hfold : ∀ (l : List {i : Nat // 1 ≤ i ∧ i ≤ Nr - 1}) (s : Cslib.Crypto.AES.AESState),
      stateToStd ((l.map fun r => scheduleRoundKey w r.val (by omega)).foldl
        Cslib.Crypto.AES.aesForwardRound s) =
      l.foldl (fun st r =>
        Standards.Fips197.ADDROUNDKEY
          (Standards.Fips197.MIXCOLUMNS
            (Standards.Fips197.SHIFTROWS
              (Standards.Fips197.SUBBYTES st)))
          (Standards.Fips197.four w (4 * r.val) (by omega))) (stateToStd s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons r l ih =>
      intro s
      simp only [List.map_cons, List.foldl_cons, ih, aesForwardRound_eq,
        stateToColumns_scheduleRoundKey]
  rw [addRoundKey_eq_ADDROUNDKEY, shiftRows_eq_SHIFTROWS, subBytes_eq_SUBBYTES,
    stateToColumns_scheduleRoundKey, hfold, addRoundKey_eq_ADDROUNDKEY,
    stateToStd_ofFixedBytes, stateToColumns_scheduleRoundKey]

/-- `aesDecryptWithKeys` matches `Standards.Fips197.INVCIPHER` for every round count `Nr` and
arbitrary schedule `w : Schedule Nr`. -/
theorem aesDecryptWithKeys_eq_INVCIPHER (Nr : Nat) (w : Standards.Fips197.Schedule Nr)
    (block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec
        (Cslib.Crypto.AES.aesDecryptWithKeys
          (scheduleRoundKey w 0 (Nat.zero_le Nr))
          ((Standards.between 1 (Nr - 1)).map fun r => scheduleRoundKey w r.val (by omega))
          (scheduleRoundKey w Nr (le_refl Nr))
          (Cslib.Crypto.AES.AESState.ofFixedBytes block)).toFixedBytes =
      Standards.Fips197.INVCIPHER (fixedBytesToVec block) Nr w := by
  rw [fixedBytesToVec_toFixedBytes]
  simp only [Cslib.Crypto.AES.aesDecryptWithKeys, Standards.Fips197.INVCIPHER,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have hshift : ∀ (l : List {i : Nat // 1 ≤ i ∧ i ≤ Nr - 1}) (s : Cslib.Crypto.AES.AESState),
      stateToStd ((l.map fun r => scheduleRoundKey w r.val (by omega)).foldr
        Cslib.Crypto.AES.aesInverseRound
        (Cslib.Crypto.AES.invSubBytes (Cslib.Crypto.AES.invShiftRows s))) =
      Standards.Fips197.INVSUBBYTES (Standards.Fips197.INVSHIFTROWS
        (l.reverse.foldl (fun st r =>
          Standards.Fips197.INVMIXCOLUMNS
            (Standards.Fips197.ADDROUNDKEY
              (Standards.Fips197.INVSUBBYTES
                (Standards.Fips197.INVSHIFTROWS st))
              (Standards.Fips197.four w (4 * r.val) (by omega)))) (stateToStd s))) := by
    intro l
    induction l with
    | nil =>
      intro s
      rw [List.map_nil, List.foldr_nil, List.reverse_nil, List.foldl_nil,
        invSubBytes_eq_INVSUBBYTES, invShiftRows_eq_INVSHIFTROWS]
    | cons r l ih =>
      intro s
      rw [List.map_cons, List.foldr_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, aesInverseRound_eq, stateToColumns_scheduleRoundKey, ih]
  rw [addRoundKey_eq_ADDROUNDKEY, stateToColumns_scheduleRoundKey, hshift,
    addRoundKey_eq_ADDROUNDKEY, stateToStd_ofFixedBytes, stateToColumns_scheduleRoundKey]

/-! ## Top-level AES-128 and AES-256 equivalence (FIPS 197 Equation 5.1 & Section 5.3) -/

private theorem between_1_9_map (w : Standards.Fips197.Schedule 10) :
    ((Standards.between 1 9).map fun r => scheduleRoundKey w r.val (by omega)) =
      [scheduleRoundKey w 1 (by omega), scheduleRoundKey w 2 (by omega),
       scheduleRoundKey w 3 (by omega), scheduleRoundKey w 4 (by omega),
       scheduleRoundKey w 5 (by omega), scheduleRoundKey w 6 (by omega),
       scheduleRoundKey w 7 (by omega), scheduleRoundKey w 8 (by omega),
       scheduleRoundKey w 9 (by omega)] := rfl

private theorem between_1_13_map (w : Standards.Fips197.Schedule 14) :
    ((Standards.between 1 13).map fun r => scheduleRoundKey w r.val (by omega)) =
      [scheduleRoundKey w 1 (by omega), scheduleRoundKey w 2 (by omega),
       scheduleRoundKey w 3 (by omega), scheduleRoundKey w 4 (by omega),
       scheduleRoundKey w 5 (by omega), scheduleRoundKey w 6 (by omega),
       scheduleRoundKey w 7 (by omega), scheduleRoundKey w 8 (by omega),
       scheduleRoundKey w 9 (by omega), scheduleRoundKey w 10 (by omega),
       scheduleRoundKey w 11 (by omega), scheduleRoundKey w 12 (by omega),
       scheduleRoundKey w 13 (by omega)] := rfl

/-- **Main theorem (AES-128 encryption):** `Cslib.Crypto.AES.aes128Encrypt` is exactly equivalent
to `Standards.Fips197.AES_128` over all 16-byte keys and 16-byte blocks. -/
theorem aes128Encrypt_eq_AES_128 (key block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes128Encrypt key block) =
      Standards.Fips197.AES_128 (fixedBytesToVec block) (fixedBytesToVec key) := by
  unfold Cslib.Crypto.AES.aes128Encrypt Standards.Fips197.AES_128
  rw [aes128ExpandKey_eq_schedule]
  dsimp only
  rw [← between_1_9_map]
  exact aesEncryptWithKeys_eq_CIPHER 10 _ block

/-- **Main theorem (AES-128 decryption):** `Cslib.Crypto.AES.aes128Decrypt` is exactly equivalent
to `Standards.Fips197.INVAES_128` over all 16-byte keys and 16-byte blocks. -/
theorem aes128Decrypt_eq_INVAES_128 (key block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes128Decrypt key block) =
      Standards.Fips197.INVAES_128 (fixedBytesToVec block) (fixedBytesToVec key) := by
  unfold Cslib.Crypto.AES.aes128Decrypt Standards.Fips197.INVAES_128
  rw [aes128ExpandKey_eq_schedule]
  dsimp only
  rw [← between_1_9_map]
  exact aesDecryptWithKeys_eq_INVCIPHER 10 _ block

/-- **Main theorem (AES-256 encryption):** `Cslib.Crypto.AES.aes256Encrypt` is exactly equivalent
to `Standards.Fips197.AES_256` over all 32-byte keys and 16-byte blocks. -/
theorem aes256Encrypt_eq_AES_256 (key : Cslib.Crypto.FixedBytes 32)
    (block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes256Encrypt key block) =
      Standards.Fips197.AES_256 (fixedBytesToVec block) (fixedBytesToVec key) := by
  unfold Cslib.Crypto.AES.aes256Encrypt Standards.Fips197.AES_256
  rw [aes256ExpandKey_eq_schedule]
  dsimp only
  rw [← between_1_13_map]
  exact aesEncryptWithKeys_eq_CIPHER 14 _ block

/-- **Main theorem (AES-256 decryption):** `Cslib.Crypto.AES.aes256Decrypt` is exactly equivalent
to `Standards.Fips197.INVAES_256` over all 32-byte keys and 16-byte blocks. -/
theorem aes256Decrypt_eq_INVAES_256 (key : Cslib.Crypto.FixedBytes 32)
    (block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes256Decrypt key block) =
      Standards.Fips197.INVAES_256 (fixedBytesToVec block) (fixedBytesToVec key) := by
  unfold Cslib.Crypto.AES.aes256Decrypt Standards.Fips197.INVAES_256
  rw [aes256ExpandKey_eq_schedule]
  dsimp only
  rw [← between_1_13_map]
  exact aesDecryptWithKeys_eq_INVCIPHER 14 _ block

/-- Reverse-direction view of AES-128 encryption starting from `Standards.Fips197` types. -/
theorem AES_128_eq_aes128Encrypt (block : Standards.Fips197.Block) (key : Vector SByte 16) :
    Standards.Fips197.AES_128 block key =
      fixedBytesToVec (Cslib.Crypto.AES.aes128Encrypt (vecToFixedBytes key) (vecToFixedBytes block)) := by
  rw [aes128Encrypt_eq_AES_128, fixedBytesToVec_vecToFixedBytes, fixedBytesToVec_vecToFixedBytes]

/-- Reverse-direction view of AES-128 decryption starting from `Standards.Fips197` types. -/
theorem INVAES_128_eq_aes128Decrypt (block : Standards.Fips197.Block) (key : Vector SByte 16) :
    Standards.Fips197.INVAES_128 block key =
      fixedBytesToVec (Cslib.Crypto.AES.aes128Decrypt (vecToFixedBytes key) (vecToFixedBytes block)) := by
  rw [aes128Decrypt_eq_INVAES_128, fixedBytesToVec_vecToFixedBytes, fixedBytesToVec_vecToFixedBytes]

/-- Reverse-direction view of AES-256 encryption starting from `Standards.Fips197` types. -/
theorem AES_256_eq_aes256Encrypt (block : Standards.Fips197.Block) (key : Vector SByte 32) :
    Standards.Fips197.AES_256 block key =
      fixedBytesToVec (Cslib.Crypto.AES.aes256Encrypt (vecToFixedBytes key) (vecToFixedBytes block)) := by
  rw [aes256Encrypt_eq_AES_256, fixedBytesToVec_vecToFixedBytes, fixedBytesToVec_vecToFixedBytes]

/-- Reverse-direction view of AES-256 decryption starting from `Standards.Fips197` types. -/
theorem INVAES_256_eq_aes256Decrypt (block : Standards.Fips197.Block) (key : Vector SByte 32) :
    Standards.Fips197.INVAES_256 block key =
      fixedBytesToVec (Cslib.Crypto.AES.aes256Decrypt (vecToFixedBytes key) (vecToFixedBytes block)) := by
  rw [aes256Decrypt_eq_INVAES_256, fixedBytesToVec_vecToFixedBytes, fixedBytesToVec_vecToFixedBytes]

/-! ## Equivalent Inverse Cipher (FIPS 197 Section 5.3.5, Algorithms 4 & 5) -/

private theorem invShiftRows_invSubBytes_comm (s : Standards.Fips197.State) :
    Standards.Fips197.INVSHIFTROWS (Standards.Fips197.INVSUBBYTES s) =
      Standards.Fips197.INVSUBBYTES (Standards.Fips197.INVSHIFTROWS s) := by
  apply state_ext
  intro r c hr hc
  simp [Standards.Fips197.INVSHIFTROWS, Standards.Fips197.INVSUBBYTES, get_array]

private theorem bool_xor4_rearrange (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    (((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3))) =
      (((a0 ^^ a1 ^^ a2 ^^ a3) ^^ (b0 ^^ b1 ^^ b2 ^^ b3))) := by
  simp only [Bool.xor_assoc]
  rw [Bool.xor_left_comm b0 a1, Bool.xor_left_comm b1 a2, Bool.xor_left_comm b0 a2,
    Bool.xor_left_comm b2 a3, Bool.xor_left_comm b1 a3, Bool.xor_left_comm b0 a3]

private theorem xor4_rearrange (a0 a1 a2 a3 b0 b1 b2 b3 : SByte) :
    (a0 ^^^ b0) ^^^ (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) =
      (a0 ^^^ a1 ^^^ a2 ^^^ a3) ^^^ (b0 ^^^ b1 ^^^ b2 ^^^ b3) := by
  ext i hi
  simp only [BitVec.getElem_xor]
  exact bool_xor4_rearrange ..

private theorem mulWord_xor (a b c : Standards.Fips197.Word) :
    Standards.Fips197.mulWord a (b ^^^ c) =
      Standards.Fips197.mulWord a b ^^^ Standards.Fips197.mulWord a c := by
  ext i hi : 1
  rw [get_xor_word _ _ i hi]
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [Standards.Fips197.mulWord, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, get_xor_word, std_mul_xor]
    exact xor4_rearrange ..

private theorem invMixColumns_addRoundKey (s : Standards.Fips197.State)
    (k : Vector Standards.Fips197.Word 4) :
    Standards.Fips197.INVMIXCOLUMNS (Standards.Fips197.ADDROUNDKEY s k) =
      Standards.Fips197.ADDROUNDKEY (Standards.Fips197.INVMIXCOLUMNS s)
        (Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS (Standards.Fips197.ofColumns k))) := by
  simp only [Standards.Fips197.INVMIXCOLUMNS, Standards.Fips197.ADDROUNDKEY, columns_ofColumns]
  congr 1
  ext c hc : 1
  simp [mulWord_xor]

private theorem get_setFour {n : Nat} (u : Vector Standards.Fips197.Word n) (i : Nat)
    (v : Vector Standards.Fips197.Word 4) (h : i + 3 < n) (j : Nat) (hj : j < n) :
    (Standards.Fips197.setFour u i v h)[j] = if h' : i ≤ j ∧ j < i + 4 then v[j - i] else u[j] := by
  simp only [Standards.Fips197.setFour, Vector.getElem_set]
  repeat' split
  all_goals first | omega | rfl | (congr 1; omega)

private theorem foldl_congr {ι σ : Type} {f g : σ → ι → σ} {l : List ι}
    (h : ∀ s x, x ∈ l → f s x = g s x) (s : σ) :
    l.foldl f s = l.foldl g s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h s x (List.mem_cons_self ..)]
    exact ih (fun s' y hy => h s' y (List.mem_cons_of_mem x hy)) _

private theorem four_KEYEXPANSIONEIC (Nk : Nat) {Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (key : Vector SByte (4 * Nk)) (r : Nat) (hr : r ≤ Nr) :
    Standards.Fips197.four (Standards.Fips197.KEYEXPANSIONEIC Nk key) (4 * r) (by omega) =
      if 1 ≤ r ∧ r < Nr then
        Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS (Standards.Fips197.ofColumns
          (Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * r) (by omega))))
      else Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * r) (by omega) := by
  have ht := Standards.Fips197.table3 Nk
  have pair {ι : Type}
      (F : Standards.Fips197.Schedule Nr × Standards.Fips197.Schedule Nr → ι →
        Standards.Fips197.Schedule Nr × Standards.Fips197.Schedule Nr)
      (G : Standards.Fips197.Schedule Nr → ι → Standards.Fips197.Schedule Nr)
      (H : ∀ w i, F (w, w) i = (G w i, G w i)) (l : List ι) (w) :
      l.foldl F (w, w) = (l.foldl G w, l.foldl G w) := by
    induction l generalizing w with
    | nil => rfl
    | cons i l ih => simp only [List.foldl_cons, H, ih]
  have heic : Standards.Fips197.KEYEXPANSIONEIC Nk key =
      (Standards.between 1 (Nr - 1)).foldl
        (fun dw r => Standards.Fips197.setFour dw (4 * r.val)
          (Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS
            (Standards.Fips197.ofColumns (Standards.Fips197.four dw (4 * r.val) (by omega)))))
          (by omega))
        (Standards.Fips197.KEYEXPANSION Nk key) := by
    simp only [Standards.Fips197.KEYEXPANSIONEIC, keyExpansion_eq_foldl, ite_pure_yield_prop,
      List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.getElem_set_self,
      Fin.getElem_fin]
    rw [pair _ (fun w (i : Fin Nk) => w.set i (Standards.Fips197.four key (4 * i)) (by omega))
        (fun _ _ => rfl),
      pair _ (fun w (i : {i // Nk ≤ i ∧ i ≤ 4 * Nr + 3}) =>
        w.set i.val (w[i.val - Nk]'(by omega) ^^^ stdTemp Nk i i.2 (w[i.val - 1]'(by omega))) (by omega))]
    intro w i
    simp only [stdTemp]
    split
    · rfl
    · split <;> rfl
  rw [heic]
  have hmain := foldl_between (a := 1) (b := Nr - 1)
    (fun k (dw : Standards.Fips197.Schedule Nr) =>
      ∀ r (hr : r ≤ Nr),
        Standards.Fips197.four dw (4 * r) (by omega) =
          if 1 ≤ r ∧ r < k then
            Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS (Standards.Fips197.ofColumns
              (Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * r) (by omega))))
          else Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * r) (by omega))
    (fun dw r => Standards.Fips197.setFour dw (4 * r.val)
      (Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS
        (Standards.Fips197.ofColumns (Standards.Fips197.four dw (4 * r.val) (by omega)))))
      (by omega))
    (by omega)
    (s := Standards.Fips197.KEYEXPANSION Nk key)
    (fun r _ => by simp only [eq_false (show ¬ (1 ≤ r ∧ r < 1) by omega), ↓reduceIte])
    (fun k hk dw ih r hr => by
      by_cases e : r = k
      · subst e
        have h1 : 1 ≤ r ∧ r < r + 1 := by omega
        have h2 : ¬ (1 ≤ r ∧ r < r) := by omega
        simp only [eq_true h1, ↓reduceIte]
        rw [ih r hr]
        simp only [eq_false h2, ↓reduceIte]
        ext j hj : 1
        simp [get_four, get_setFour, hj]
      · have hlt : r < k + 1 ↔ r < k := by omega
        simp only [hlt, ← ih r hr]
        ext j hj : 1
        simp only [get_four, get_setFour]
        have hne : ¬ (4 * k ≤ 4 * r + j ∧ 4 * r + j < 4 * k + 4) := by omega
        simp [hne])
    r hr
  rwa [show Nr - 1 + 1 = Nr by omega] at hmain

private theorem eqInvCipher_eq_invCipher (Nk : Nat) {Nr : Nat} [Standards.Fips197.Combination Nk Nr]
    (x : Standards.Fips197.Block) (key : Vector SByte (4 * Nk)) :
    Standards.Fips197.EQINVCIPHER x Nr (Standards.Fips197.KEYEXPANSIONEIC Nk key) =
      Standards.Fips197.INVCIPHER x Nr (Standards.Fips197.KEYEXPANSION Nk key) := by
  have ht := Standards.Fips197.table3 Nk
  have h0 := four_KEYEXPANSIONEIC Nk key 0 (by omega)
  have hNr := four_KEYEXPANSIONEIC Nk key Nr (by omega)
  simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Nat.mul_zero, Nat.le_zero,
    Nat.succ_ne_zero, false_and] at h0 hNr
  simp only [Standards.Fips197.EQINVCIPHER, Standards.Fips197.INVCIPHER,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, h0, hNr,
    invShiftRows_invSubBytes_comm, invMixColumns_addRoundKey]
  have hfold :
      (Standards.between 1 (Nr - 1)).reverse.foldl
        (fun state r =>
          Standards.Fips197.ADDROUNDKEY
            (Standards.Fips197.INVMIXCOLUMNS
              (Standards.Fips197.INVSUBBYTES (Standards.Fips197.INVSHIFTROWS state)))
            (Standards.Fips197.four (Standards.Fips197.KEYEXPANSIONEIC Nk key) (4 * r.val) (by omega)))
        (Standards.Fips197.ADDROUNDKEY (Standards.Fips197.toState x)
          (Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * Nr) (by omega))) =
      (Standards.between 1 (Nr - 1)).reverse.foldl
        (fun state r =>
          Standards.Fips197.ADDROUNDKEY
            (Standards.Fips197.INVMIXCOLUMNS
              (Standards.Fips197.INVSUBBYTES (Standards.Fips197.INVSHIFTROWS state)))
            (Standards.Fips197.columns (Standards.Fips197.INVMIXCOLUMNS (Standards.Fips197.ofColumns
              (Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * r.val) (by omega))))))
        (Standards.Fips197.ADDROUNDKEY (Standards.Fips197.toState x)
          (Standards.Fips197.four (Standards.Fips197.KEYEXPANSION Nk key) (4 * Nr) (by omega))) := by
    refine foldl_congr ?_ _
    intro st r _
    have hm := four_KEYEXPANSIONEIC Nk key r.val (by omega)
    have hcond : 1 ≤ r.val ∧ r.val < Nr := by
      have := r.2
      omega
    simp only [eq_true hcond, ↓reduceIte] at hm
    rw [hm]
  rw [hfold]

/-- `Cslib.Crypto.AES.aes128Decrypt` also matches the FIPS 197 Equivalent Inverse Cipher
(`EQINVCIPHER` with `KEYEXPANSIONEIC`). -/
theorem aes128Decrypt_eq_EQINVCIPHER_128 (key block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes128Decrypt key block) =
      Standards.Fips197.EQINVCIPHER (fixedBytesToVec block) 10
        (Standards.Fips197.KEYEXPANSIONEIC 4 (fixedBytesToVec key)) := by
  rw [eqInvCipher_eq_invCipher 4]
  exact aes128Decrypt_eq_INVAES_128 key block

/-- `Cslib.Crypto.AES.aes256Decrypt` also matches the FIPS 197 Equivalent Inverse Cipher
(`EQINVCIPHER` with `KEYEXPANSIONEIC`). -/
theorem aes256Decrypt_eq_EQINVCIPHER_256 (key : Cslib.Crypto.FixedBytes 32)
    (block : Cslib.Crypto.FixedBytes 16) :
    fixedBytesToVec (Cslib.Crypto.AES.aes256Decrypt key block) =
      Standards.Fips197.EQINVCIPHER (fixedBytesToVec block) 14
        (Standards.Fips197.KEYEXPANSIONEIC 8 (fixedBytesToVec key)) := by
  rw [eqInvCipher_eq_invCipher 8]
  exact aes256Decrypt_eq_INVAES_256 key block

/-! ## FIPS 197 Section 6.1 conformance -/

/-- Supporting AES-128 (`Nk = 4`) and AES-256 (`Nk = 8`) satisfies FIPS 197 Section 6.1
(`PermittedSupport`), even without AES-192 (`Nk = 6`). -/
theorem permittedSupport_aes128_aes256 : Standards.Fips197.PermittedSupport [4, 8] :=
  ⟨4, by decide, by decide⟩

end SpecEquiv.Fips197AES
