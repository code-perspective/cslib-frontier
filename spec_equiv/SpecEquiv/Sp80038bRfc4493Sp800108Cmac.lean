/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

import SpecEquiv.Basic
import CslibFrontier.Crypto.Protocols.AEAD.XAES256GCM
import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Crypto.Computational.CMAC.Concrete
import CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import Standards.Basic.Binary
import Standards.Basic.Lemmas
import Standards.Modes.Lemmas
import Standards.Sp80038a.Lemmas
import Standards.Sp80038b
import Standards.Sp80038b.Requirements
import Standards.Rfc4493
import Standards.Sp800108

/-!
# Specification Equivalence: SP 800-38B, RFC 4493 (CMAC), and SP 800-108 Rev. 1 (Counter-Mode KDF)

Formal machine-checked equivalence proofs comparing `CslibFrontier`'s cryptographic specifications
against the normative reference Lean specifications `Standards.Sp80038b`, `Standards.Rfc4493`, and
`Standards.Sp800108` from `anthropics/crypto-notes` (`notes/000014-standards`, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, dual-licensed
`MIT OR CC0-1.0`).

## Scope Covered

### Part 1: NIST SP 800-38B (CMAC)
* **Sections 5.1, 5.3, 6.1 (`dblConst`, `dbl`, `SUBK`):** Unconditional equivalence between
  `Cslib.Crypto.Protocols.AEAD.XAES256GCM.{dblConst, dbl}` and `Standards.Sp80038b.{R₁₂₈, R,
  shiftLeft, SUBK}`, plus `dbl L = L ↔ L = 0#128` separating derived subkeys (`K1 ≠ K2` for
  `L ≠ 0`) from the single-mask collision (`k₁ = k₂`) in `CMAC/SingleMaskConcrete.lean`.
* **Section 6.2 (single-block CMAC step):** Exact agreement of the single-block complete CMAC
  encryption `E (M ⊕ dbl (E 0))` in `XAES256GCM.lean` with `Standards.Sp80038b.CMAC`.
* **Sections 6.2–6.3 (full arbitrary-length parameterized CMAC):** Exact agreement of
  `Cslib.BitString.pad10star`, `Cslib.Crypto.PRF.{cmacCore, cmacRpf, cmacRpfWord}`, and
  `Cslib.Crypto.{cbcMacBlocks, cbcMacWord, cbcMacFamily}` with `Standards.Sp80038b.{CMAC, VER}`
  across both block sizes (`b ∈ {128, 64}`), all message lengths (empty, partial, complete, and
  multi-block), and all tag lengths `Tlen ≤ b`.

### Part 2: RFC 4493 (AES-CMAC)
* **Sections 2.1, 2.3–2.4 (`const_Zero`, `const_Rb`, `MSB`, `shiftLeft`, `padding`,
  `Generate_Subkey`):** Unconditional equivalence with `XAES256GCM.{dblConst, dbl}` and
  `Cslib.BitString.pad10star 128`.
* **Figures 2.3–2.4 (`AES_CMAC`, `truncate`, `Verify_MAC`):** Exact equivalence for arbitrary byte
  strings between `Cslib.Crypto.cbcMacWord` / `cbcMacFamily` composed with `cmacRpfWord` and
  `Standards.Rfc4493.{AES_CMAC, truncate, Verify_MAC}`, both for `Standards.Rfc4493.AES_128`
  directly and compositionally for `Cslib.Crypto.AES.aes128Encrypt` given a FIPS 197 AES-128
  agreement witness.

### Part 3: NIST SP 800-108 Rev. 1 (Counter-Mode KDF)
* **Sections 4 and 4.1 (`m1Header`, `m2Header`, `blockM1`, `blockM2`, `xaesSubkey`):** Exact
  bit-level equivalence between `XAES256GCM.xaesSubkey` and `Standards.Sp800108.CounterMode.KDF`
  with `Standards.Sp800108.CMAC`, 16-bit big-endian counter `r = 16`, `Label = "X"` (`0x58`),
  separator `0x00`, `Context = n₁`, and omitted `[L]₂` (both in `xaesOrder` and in
  `Standards.Sp800108.printed` with `L₂ = []`), for any block cipher `E`, directly for
  `Standards.Fips197.AES_256`, and compositionally for `Cslib.Crypto.AES.aes256Encrypt`.
* **Sections 6.2–6.6:** Conformance with `RecommendedKeyLength`, `PermittedSegments`,
  `PermittedExecutions` (from distinct 96-bit nonce prefixes), and `RecommendedOrder`.
-/

namespace SpecEquiv.Sp80038bRfc4493Sp800108Cmac

open Cslib.Crypto
open Cslib.Crypto.Protocols.AEAD
open Cslib.Crypto.PRF
open Standards (Bytes Bits zeros first block bitsMsb bytesBE bytesOfBitsMsb
  bitsOfBytesMsb natOfBitsMsb natOfBytesBE LSB MSB onBits ceilDiv between)
open Standards.Sp80038a (Block term segments)
open Standards.Sp80038b (BlockSize)

/-- Abbreviation for `Standards.Byte` (`BitVec 8`) to avoid clashing with `Cslib.Crypto.Byte`. -/
abbrev SByte := Standards.Byte

/-! ## Section 1: Bit, `BitVec`, `BitString`, and Byte Bridges -/

/-- Convert a big-endian bit vector `Vector Bool b` to `BitVec b` (MSB at index `0`). -/
def blockToBitVec {b : Nat} (X : Vector Bool b) : BitVec b :=
  BitVec.ofNat b (natOfBitsMsb X.toList)

/-- Convert a big-endian byte vector `Vector SByte n` to `BitVec (8 * n)`. -/
def bytesBEToBitVec {n : Nat} (v : Vector SByte n) : BitVec (8 * n) :=
  BitVec.ofNat (8 * n) (natOfBytesBE v.toList)

/-- Convert a `Cslib.BitString b` (`Fin b → Bool`) to `Vector Bool b`. -/
def bitStringToStdBlock {b : Nat} (x : Cslib.BitString b) : Block b :=
  Vector.ofFn x

/-- Convert a `Vector Bool b` to `Cslib.BitString b`. -/
def stdBlockToBitString {b : Nat} (v : Block b) : Cslib.BitString b :=
  fun i => v[i]

/-- Lift a `BitVec b → BitVec b` block cipher to `Standards.Sp80038a.Block b → Block b`. -/
def liftBitVecCipher {b : Nat} (E : BitVec b → BitVec b) : Block b → Block b :=
  fun X => bitsMsb (E (blockToBitVec X))

/-- Lift a 256-bit-key, 128-bit-block `BitVec` cipher to `Standards` bit blocks. -/
def liftBitVecCipher256 (E : BitVec 256 → BitVec 128 → BitVec 128) :
    Vector Bool 256 → Block 128 → Block 128 :=
  fun k x => bitsMsb (E (blockToBitVec k) (blockToBitVec x))

/-- Convert `Vector SByte n` to its MSB-first `Vector Bool (8 * n)`. -/
def bytesToBitsVec {n : Nat} (v : Vector SByte n) : Vector Bool (8 * n) :=
  first (8 * n) (bitsOfBytesMsb v.toList) (by simp)

/-- Bit-level `Standards.Rfc4493.AES_128` block cipher with explicit `Block 128` type. -/
def stdAes128OnBits (k : Vector SByte 16) : Block 128 → Block 128 :=
  onBits (n := 16) (Standards.Rfc4493.AES_128 k)

/-- Bit-level `Standards.Fips197.AES_256` block cipher keyed by a 256-bit vector. -/
def stdAes256OnBits (k : Vector Bool 256) (x : Block 128) : Block 128 :=
  onBits (n := 16) (fun m => Standards.Fips197.AES_256 m (bytesOfBitsMsb (n := 32) k)) x

/-- `BitVec`-level wrapper around `Standards.Fips197.AES_256`. -/
def stdAes256BitVec (k : BitVec 256) (x : BitVec 128) : BitVec 128 :=
  bytesBEToBitVec (Standards.Fips197.AES_256 (bytesBE (n := 16) x) (bytesBE (n := 32) k))

/-- `BitVec`-level wrapper around `Cslib.Crypto.AES.aes256Encrypt` (matching `XAES256GCM.lean`). -/
def cslibAes256BitVec (k : BitVec 256) (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (os2ip (AES.aes256Encrypt
    (natToFixedBytesBE 32 k.toNat) (natToFixedBytesBE 16 x.toNat)).toList)

/-- `BitVec`-level wrapper around `Standards.Rfc4493.AES_128`. -/
def stdAes128BitVec (k : Vector SByte 16) (x : BitVec 128) : BitVec 128 :=
  bytesBEToBitVec (Standards.Rfc4493.AES_128 k (bytesBE (n := 16) x))

/-- Bit-word presentation of `Standards.Rfc4493.AES_128` for `Cslib.Crypto.cbcMacWord`. -/
def stdAes128WordFamily (key blockBits : List Bool) : List Bool :=
  if h : key.length = 128 ∧ blockBits.length = 128 then
    bitsOfBytesMsb (Standards.Rfc4493.AES_128
      (bytesOfBitsMsb (n := 16) ⟨key.toArray, h.1⟩)
      (bytesOfBitsMsb (n := 16) ⟨blockBits.toArray, h.2⟩)).toList
  else []

/-- Bit-word presentation of `Cslib.Crypto.AES.aes128Encrypt` for `Cslib.Crypto.cbcMacWord`. -/
def cslibAes128WordFamily (key blockBits : List Bool) : List Bool :=
  bytesToBitsBE (AES.aes128Encrypt
    (bitsToFixedBytesBE 16 key) (bitsToFixedBytesBE 16 blockBits)).toList

/-! ### Round-trip and homomorphism lemmas -/

@[simp] theorem bitsMsb_blockToBitVec {b : Nat} (X : Vector Bool b) :
    bitsMsb (blockToBitVec X) = X :=
  Standards.bitsMsb_ofNat_natOfBitsMsb X

@[simp] theorem blockToBitVec_bitsMsb {b : Nat} (x : BitVec b) :
    blockToBitVec (bitsMsb x) = x :=
  Standards.bitsMsb_inj (bitsMsb_blockToBitVec (bitsMsb x))

@[simp] theorem stdBlockToBitString_bitStringToStdBlock {b : Nat} (x : Cslib.BitString b) :
    stdBlockToBitString (bitStringToStdBlock x) = x := by
  funext i
  simp [stdBlockToBitString, bitStringToStdBlock]

@[simp] theorem bitStringToStdBlock_stdBlockToBitString {b : Nat} (v : Block b) :
    bitStringToStdBlock (stdBlockToBitString v) = v := by
  ext i hi
  simp [bitStringToStdBlock, stdBlockToBitString]

@[simp] theorem toList_bitStringToStdBlock {b : Nat} (x : Cslib.BitString b) :
    (bitStringToStdBlock x).toList = List.ofFn x := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [bitStringToStdBlock]

@[simp] theorem bitStringToStdBlock_zero (b : Nat) :
    bitStringToStdBlock (0 : Cslib.BitString b) = zeros b := by
  ext i hi
  simp [bitStringToStdBlock, zeros, OfNat.ofNat, Zero.zero]

@[simp] theorem bitStringToStdBlock_add {b : Nat} (x y : Cslib.BitString b) :
    bitStringToStdBlock (x + y) =
      Vector.zipWith (· ^^ ·) (bitStringToStdBlock x) (bitStringToStdBlock y) := by
  ext i hi
  simp [bitStringToStdBlock]
  rfl

@[simp] theorem bitsMsb_zero (b : Nat) : bitsMsb (0#b) = zeros b := by
  ext i hi
  simp [zeros, Standards.bit_zero]

theorem bitsMsb_xor {b : Nat} (x y : BitVec b) :
    bitsMsb (x ^^^ y) = Vector.zipWith (· ^^ ·) (bitsMsb x) (bitsMsb y) := by
  ext i hi
  simp

theorem toList_bytesToBitsVec {n : Nat} (v : Vector SByte n) :
    (bytesToBitsVec v).toList = bitsOfBytesMsb v.toList := by
  simp [bytesToBitsVec]

theorem bytesToBitsVec_bytesOfBitsMsb {n : Nat} (X : Vector Bool (8 * n)) :
    bytesToBitsVec (bytesOfBitsMsb X) = X := by
  apply Vector.toList_inj.1
  rw [toList_bytesToBitsVec, Standards.bitsOfBytesMsb_bytesOfBitsMsb]

theorem bytesOfBitsMsb_bytesToBitsVec {n : Nat} (v : Vector SByte n) :
    bytesOfBitsMsb (bytesToBitsVec v) = v := by
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb, toList_bytesToBitsVec]

theorem bytesOfBitsMsb_bitsMsb {n : Nat} (x : BitVec (8 * n)) :
    bytesOfBitsMsb (bitsMsb x) = bytesBE x := by
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb, Standards.bitsOfBytesMsb_bytesBE]

theorem bytesToBitsVec_bytesBE {n : Nat} (x : BitVec (8 * n)) :
    bytesToBitsVec (bytesBE x) = bitsMsb x := by
  apply Vector.toList_inj.1
  rw [toList_bytesToBitsVec, Standards.bitsOfBytesMsb_bytesBE]

@[simp] theorem bitsMsb_bytesBEToBitVec {n : Nat} (v : Vector SByte n) :
    bitsMsb (bytesBEToBitVec v) = bytesToBitsVec v := by
  have h1 : natOfBytesBE v.toList = natOfBitsMsb (bytesToBitsVec v).toList := by
    rw [toList_bytesToBitsVec, Standards.natOfBitsMsb_bitsOfBytesMsb]
  simp only [bytesBEToBitVec, h1]
  exact Standards.bitsMsb_ofNat_natOfBitsMsb (bytesToBitsVec v)

@[simp] theorem bytesBE_bytesBEToBitVec {n : Nat} (v : Vector SByte n) :
    bytesBE (bytesBEToBitVec v) = v := by
  rw [← bytesOfBitsMsb_bitsMsb, bitsMsb_bytesBEToBitVec, bytesOfBitsMsb_bytesToBitsVec]

@[simp] theorem bytesBEToBitVec_bytesBE {n : Nat} (x : BitVec (8 * n)) :
    bytesBEToBitVec (bytesBE x) = x := by
  apply Standards.bitsMsb_inj
  rw [bitsMsb_bytesBEToBitVec, bytesToBitsVec_bytesBE]

private theorem getElem_bytesBE_bit {n : Nat} (x : BitVec (8 * n)) (k : Nat) (hk : k < 8 * n) :
    ((bytesBE x)[k / 8]'(by omega))[7 - k % 8]'(by omega) = (bitsMsb x)[k]'hk := by
  have h1 := Standards.getElem_bitsOfBytesMsb (bytesBE x).toList k (by simp [hk])
  have h2 : (bitsOfBytesMsb (bytesBE x).toList)[k]'(by simp [hk]) = (bitsMsb x)[k]'hk := by
    have heq := Standards.bitsOfBytesMsb_bytesBE x
    simp [heq]
  simpa [h2] using h1.symm

theorem bytesBE_xor {n : Nat} (x y : BitVec (8 * n)) :
    bytesBE (x ^^^ y) = Vector.zipWith (· ^^^ ·) (bytesBE x) (bytesBE y) := by
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesBE]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < 8 * n := by simpa using hk
  rw [Standards.getElem_bitsOfBytesMsb]
  have hzip : (Vector.zipWith (· ^^^ ·) (bytesBE x) (bytesBE y))[k / 8]'(by omega) =
      (bytesBE x)[k / 8]'(by omega) ^^^ (bytesBE y)[k / 8]'(by omega) := Vector.getElem_zipWith ..
  simp only [Vector.getElem_toList, hzip, BitVec.getElem_xor,
    getElem_bytesBE_bit x k hk', getElem_bytesBE_bit y k hk', Standards.getElem_bitsMsb]

theorem bytesBEToBitVec_xor {n : Nat} (x y : Vector SByte n) :
    bytesBEToBitVec (Vector.zipWith (· ^^^ ·) x y) = bytesBEToBitVec x ^^^ bytesBEToBitVec y := by
  apply Standards.bitsMsb_inj
  rw [← bytesBE_bytesBEToBitVec x, ← bytesBE_bytesBEToBitVec y, ← bytesBE_xor]
  simp

theorem onBits_eq_liftBitVecCipher {n : Nat} (f : Vector SByte n → Vector SByte n) :
    onBits f = liftBitVecCipher (fun x => bytesBEToBitVec (f (bytesBE x))) := by
  funext X
  simp only [onBits, liftBitVecCipher, bitsMsb_bytesBEToBitVec, bytesToBitsVec]
  rw [← bytesOfBitsMsb_bitsMsb, bitsMsb_blockToBitVec]

theorem stdAes256OnBits_eq_liftBitVecCipher256 :
    stdAes256OnBits = liftBitVecCipher256 stdAes256BitVec := by
  funext k x
  have hx : bytesOfBitsMsb (n := 16) x = bytesBE (n := 16) (blockToBitVec x) := by
    rw [← bytesOfBitsMsb_bitsMsb, bitsMsb_blockToBitVec]
  have hk : bytesOfBitsMsb (n := 32) k = bytesBE (n := 32) (blockToBitVec k) := by
    rw [← bytesOfBitsMsb_bitsMsb, bitsMsb_blockToBitVec]
  simp only [stdAes256OnBits, liftBitVecCipher256, stdAes256BitVec, onBits,
    bitsMsb_bytesBEToBitVec, bytesToBitsVec, hx, hk]

theorem cslibAes256BitVec_eq_stdAes256BitVec
    (hAES256 : ∀ (k : FixedBytes 32) (x : FixedBytes 16),
      fixedBytesToStdVec (AES.aes256Encrypt k x) =
        Standards.Fips197.AES_256 (fixedBytesToStdVec x) (fixedBytesToStdVec k))
    (k : BitVec 256) (x : BitVec 128) :
    cslibAes256BitVec k x = stdAes256BitVec k x := by
  simp only [cslibAes256BitVec, stdAes256BitVec, bytesBEToBitVec, os2ip_eq_natOfBytesBE,
    ← toList_fixedBytesToStdVec, hAES256, fixedBytesToStdVec_natToFixedBytesBE,
    BitVec.ofNat_toNat]
  rfl

private theorem modifyLast_append_singleton {α : Type} (f : α → α) (l : List α) (a : α) :
    (l ++ [a]).modifyLast f = l ++ [f a] := by
  simpa only [List.concat_eq_append] using List.modifyLast_concat (f := f) (a := a) (l := l)

private theorem let_subk_eq {α : Type} (step : α → α) {L y₁ y₂ : α}
    (h1 : step L = y₁) (h2 : step y₁ = y₂) :
    (let K1 := step L; let K2 := step K1; (K1, K2)) = (y₁, y₂) := by
  subst h1; subst h2; rfl

/-! ## Section 2: NIST SP 800-38B (CMAC) Equivalence -/

/-- `XAES256GCM.dblConst` (`0x87#128`) matches `Standards.Sp80038b.R 128` (SP 800-38B Sec. 5.3). -/
theorem dblConst_eq_R128 :
    bitsMsb XAES256GCM.dblConst = Standards.Sp80038b.R 128 := by
  decide +kernel

/-- `XAES256GCM.dblConst` equals `Standards.Sp80038b.R₁₂₈` directly. -/
theorem dblConst_eq_R₁₂₈ :
    bitsMsb XAES256GCM.dblConst = Standards.Sp80038b.R₁₂₈ := by
  decide +kernel

/-- `XAES256GCM.dbl` equals `Standards.double` with the SP 800-38B `R 128` modulus. -/
theorem dbl_eq_double_R128 (L : BitVec 128) :
    XAES256GCM.dbl L = Standards.double (blockToBitVec (Standards.Sp80038b.R 128)) L := by
  have hR : blockToBitVec (Standards.Sp80038b.R 128) = XAES256GCM.dblConst := by
    rw [← dblConst_eq_R128, blockToBitVec_bitsMsb]
  rw [hR]
  rfl

/-- `BitVec` 1-bit left shift agrees with `Standards.Sp80038b.shiftLeft` under `bitsMsb` (SP 800-38B
Section 5.1). -/
theorem bitsMsb_shiftLeft_one {b : Nat} (x : BitVec b) :
    bitsMsb (x <<< 1) = Standards.Sp80038b.shiftLeft (bitsMsb x) := by
  ext i hi
  simp only [Standards.Sp80038b.shiftLeft, Standards.getElem_LSB, Standards.getElem_bitsMsb,
    BitVec.getElem_shiftLeft, List.length_append, Vector.length_toList, List.length_singleton,
    Nat.add_sub_cancel_left]
  rw [List.getElem_append]
  split
  · next hlt =>
    have hge : ¬ (b - 1 - i < 1) := by simp at hlt; omega
    have hidx : b - 1 - i - 1 = b - 1 - (1 + i) := by omega
    simp [hge, hidx]
  · next hge =>
    have hi1 : i = b - 1 := by simp at hge; omega
    simp [hi1, Standards.bit_zero]

/-- MSB extraction `Standards.MSB 1 (bitsMsb x).toList` agrees with `x.msb`. -/
theorem msb_one_bitsMsb {b : Nat} (hb : 0 < b) (x : BitVec b) :
    MSB 1 (bitsMsb x).toList (by simp; omega) = #v[x.msb] := by
  ext i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (show b - 1 < b by omega)]

/-- `XAES256GCM.dbl` agrees identically with the SP 800-38B Section 6.1 subkey doubling step
(both `MSB₁(L) = 0` and `MSB₁(L) = 1` branches). -/
theorem bitsMsb_dbl_eq_sp80038b_step (L : BitVec 128) :
    bitsMsb (XAES256GCM.dbl L) =
      if MSB 1 (bitsMsb L).toList (by simp) = #v[false] then
        Standards.Sp80038b.shiftLeft (bitsMsb L)
      else
        Vector.zipWith (· ^^ ·) (Standards.Sp80038b.shiftLeft (bitsMsb L))
          (Standards.Sp80038b.R 128) := by
  rw [msb_one_bitsMsb (by decide) L, ← bitsMsb_shiftLeft_one L, ← dblConst_eq_R128, ← bitsMsb_xor]
  unfold XAES256GCM.dbl
  cases L.msb <;> simp

/-- `Standards.Sp80038b.SUBK` computes `(dbl (E 0), dbl (dbl (E 0)))` on any 128-bit block cipher
`E` (SP 800-38B Section 6.1). -/
theorem subk_eq_dbl (E : BitVec 128 → BitVec 128) :
    Standards.Sp80038b.SUBK (liftBitVecCipher E) =
      (bitsMsb (XAES256GCM.dbl (E 0#128)),
       bitsMsb (XAES256GCM.dbl (XAES256GCM.dbl (E 0#128)))) := by
  have hL : liftBitVecCipher E (zeros 128) = bitsMsb (E 0#128) := by
    unfold liftBitVecCipher
    rw [← bitsMsb_zero 128, blockToBitVec_bitsMsb]
  let step : Block 128 → Block 128 := fun X =>
    if MSB 1 X.toList (by simp) = #v[false] then
      Standards.Sp80038b.shiftLeft X
    else
      Vector.zipWith (· ^^ ·) (Standards.Sp80038b.shiftLeft X) (Standards.Sp80038b.R 128)
  have hstep : ∀ x : BitVec 128, step (bitsMsb x) = bitsMsb (XAES256GCM.dbl x) := fun x =>
    (bitsMsb_dbl_eq_sp80038b_step x).symm
  have hbody : Standards.Sp80038b.SUBK (liftBitVecCipher E) =
      (let L := liftBitVecCipher E (zeros 128)
       let K1 := step L
       let K2 := step K1
       (K1, K2)) := rfl
  rw [hbody, hL]
  exact let_subk_eq step (hstep (E 0#128)) (hstep (XAES256GCM.dbl (E 0#128)))

/-- Fixed points of `XAES256GCM.dbl`: `dbl L = L` if and only if `L = 0#128`. -/
theorem dbl_eq_self_iff_zero (L : BitVec 128) : XAES256GCM.dbl L = L ↔ L = 0#128 := by
  constructor
  · intro h
    cases hmsb : L.msb
    · rw [XAES256GCM.dbl_msb_false hmsb] at h
      apply BitVec.eq_of_getElem_eq
      intro i hi
      induction i with
      | zero =>
        have h0 := congrArg (fun v : BitVec 128 => v[0]) h
        simpa using h0.symm
      | succ k ih =>
        have hk := congrArg (fun v : BitVec 128 => v[k + 1]) h
        simp only [BitVec.getElem_shiftLeft, show ¬(k + 1 < 1) by omega, Nat.add_sub_cancel,
          decide_false, Bool.not_false, Bool.true_and] at hk
        rw [← hk, ih (by omega)]
        simp
    · rw [XAES256GCM.dbl_msb_true hmsb] at h
      have get_eq (j : Nat) (hj : j < 128) :
          ((if j < 1 then false else L[j - 1]'(by omega)) ^^ XAES256GCM.dblConst[j]'hj) =
            L[j]'hj := by
        have hv := congrArg (fun v : BitVec 128 => v[j]'hj) h
        rw [BitVec.getElem_xor, BitVec.getElem_shiftLeft] at hv
        by_cases hj0 : j = 0
        · subst hj0; simpa using hv
        · have hlt : ¬(j < 1) := by omega
          simpa [hj0, hlt] using hv
      have h0 : L[0] = true := by
        simpa [XAES256GCM.dblConst] using (get_eq 0 (by decide)).symm
      have h1 : L[1] = false := by
        have hv := get_eq 1 (by decide)
        simpa [h0, XAES256GCM.dblConst] using hv.symm
      have h2 : L[2] = true := by
        have hv := get_eq 2 (by decide)
        simpa [h1, XAES256GCM.dblConst] using hv.symm
      have h3 : L[3] = true := by
        have hv := get_eq 3 (by decide)
        simpa [h2, XAES256GCM.dblConst] using hv.symm
      have h4 : L[4] = true := by
        have hv := get_eq 4 (by decide)
        simpa [h3, XAES256GCM.dblConst] using hv.symm
      have h5 : L[5] = true := by
        have hv := get_eq 5 (by decide)
        simpa [h4, XAES256GCM.dblConst] using hv.symm
      have h6 : L[6] = true := by
        have hv := get_eq 6 (by decide)
        simpa [h5, XAES256GCM.dblConst] using hv.symm
      have h7 : L[7] = false := by
        have hv := get_eq 7 (by decide)
        simpa [h6, XAES256GCM.dblConst] using hv.symm
      have hhi : ∀ k : Nat, 7 ≤ k → (hk : k < 128) → L[k]'hk = false := by
        intro k hk7 hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 6
          · subst hm; exact h7
          · have hm7 : 7 ≤ m := by omega
            have hstep := get_eq (m + 1) hk
            have hc : XAES256GCM.dblConst[m + 1]'hk = false := by
              have : (0x87#128 : BitVec 128).getLsbD (m + 1) = false := by
                simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
                have hpow : 2 ^ 8 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                have hdiv : 0x87 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
                simp [hdiv]
              simpa [XAES256GCM.dblConst, BitVec.getLsbD_eq_getElem hk] using this
            simp only [show ¬(m + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, hc,
              Bool.xor_false] at hstep
            rw [← hstep, ih hm7 (by omega)]
      have h127 := hhi 127 (by decide) (by decide)
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by decide)] at hmsb
      simp [h127] at hmsb
  · rintro rfl
    simp [XAES256GCM.dbl]

/-- Whenever `L = E 0#128 ≠ 0#128`, SP 800-38B `SUBK` yields distinct subkeys `K1 ≠ K2`,
avoiding the single-mask collision (`k₁ = k₂`) proved in `CMAC/SingleMaskConcrete.lean`. -/
theorem subk_fst_ne_snd_of_ne_zero (E : BitVec 128 → BitVec 128) (hL : E 0#128 ≠ 0#128) :
    (Standards.Sp80038b.SUBK (liftBitVecCipher E)).1 ≠
      (Standards.Sp80038b.SUBK (liftBitVecCipher E)).2 := by
  rw [subk_eq_dbl]
  intro h
  have hd : XAES256GCM.dbl (E 0#128) = XAES256GCM.dbl (XAES256GCM.dbl (E 0#128)) :=
    Standards.bitsMsb_inj h
  have hzero : XAES256GCM.dbl (E 0#128) = 0#128 := (dbl_eq_self_iff_zero _).mp hd.symm
  have hL0 : E 0#128 = 0#128 := by
    have hdbl0 : XAES256GCM.dbl 0#128 = 0#128 := by simp [XAES256GCM.dbl]
    exact XAES256GCM.dbl_injective (hzero.trans hdbl0.symm)
  exact hL hL0

/-! ### Full arbitrary-length SP 800-38B CMAC vs `cmacCore`, `cmacRpf`, `cmacRpfWord`, `cbcMacWord` -/

/-- `Cslib.BitString.pad10star b M` agrees unconditionally with `Standards.Sp80038a.pad b M` for
every positive block size `b` and bit string `M`. -/
theorem pad10star_eq_sp80038a_pad (b : Nat) [NeZero b] (M : List Bool) :
    Cslib.BitString.pad10star b M = Standards.Sp80038a.pad b M := by
  have hb : 0 < b := Nat.pos_of_neZero b
  have hrem : (b - (M.length + 1) % b) % b =
      (((-(↑(M.length + 1) : Int)) % (b : Int))).toNat := by
    have hlt : (M.length + 1) % b < b := Nat.mod_lt _ hb
    rw [Int.neg_emod]
    have habs : Int.natAbs (b : Int) = b := Int.natAbs_natCast b
    have hmod_nat : ((M.length + 1 : Nat) : Int) % (b : Int) = ((M.length + 1) % b : Nat) := rfl
    rw [habs, hmod_nat]
    by_cases hz : (M.length + 1) % b = 0
    · have hdvd : (b : Int) ∣ ((M.length + 1 : Nat) : Int) := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero hz
      simp only [hdvd, ↓reduceIte, hz]
      simp
    · have hndvd : ¬((b : Int) ∣ ((M.length + 1 : Nat) : Int)) := by
        intro h
        have : b ∣ M.length + 1 := by exact_mod_cast h
        exact hz (Nat.mod_eq_zero_of_dvd this)
      simp only [hndvd, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hcast : -((M.length : Int) + 1) = -((M.length + 1 : Nat) : Int) := by omega
  simp only [Cslib.BitString.pad10star, Standards.Sp80038a.pad, List.append_assoc,
    List.cons_append, List.nil_append, zeros, Vector.toList_replicate, Standards.val_mod,
    Standards.bit_zero, Standards.bit_one]
  congr 2
  exact congrArg (fun k => List.replicate k false) (by rw [hcast]; exact hrem)

private theorem sp80038b_n_pos {b : Nat} [BlockSize b] (M : Bits) :
    let n := if M.length = 0 then 1 else ceilDiv M.length b
    1 ≤ n ∧ (n - 1) * b ≤ M.length ∧ M.length ≤ n * b ∧ n * b = (n - 1) * b + b :=
  Standards.Sp80038b.step2 b M.length _ rfl

/-- The completeness predicate `(cmacCore b M).1` in `CslibFrontier` agrees identically with the
SP 800-38B Section 6.2 Step 4 complete-block condition `Mlen - (n - 1) * b = b`. -/
theorem cmacCore_fst_iff {b : Nat} [BlockSize b] (M : List Bool) :
    (cmacCore b M).1 = true ↔
      M.length - ((if M.length = 0 then 1 else ceilDiv M.length b) - 1) * b = b := by
  have hb : 0 < b := Nat.pos_of_neZero b
  have hstep := sp80038b_n_pos (b := b) M
  dsimp only at hstep
  set n := if M.length = 0 then 1 else ceilDiv M.length b with hn
  unfold cmacCore
  split_ifs with h
  · simp only [true_iff]
    obtain ⟨hpos, k, hk⟩ := h
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · rw [Nat.mul_zero] at hk; omega
      · omega
    have huniq := Standards.Sp80038a.count_rest_unique (b := b) (n := k) (u := b) (l := M.length)
      (by rw [hk, Nat.sub_mul, Nat.one_mul, Nat.mul_comm b k]
          have : b ≤ k * b := Nat.le_mul_of_pos_left b hk1
          omega)
      ⟨hk1, hb, le_rfl⟩
    have hn_eq : n = k := by
      have hne : M.length ≠ 0 := Nat.ne_of_gt hpos
      simp only [hn, hne, ↓reduceIte]
      exact huniq.1.symm
    rw [hn_eq, hk, Nat.sub_mul, Nat.one_mul, Nat.mul_comm b k]
    have : b ≤ k * b := Nat.le_mul_of_pos_left b hk1
    omega
  · simp only [false_iff]
    intro heq
    apply h
    have hpos : 0 < M.length := by omega
    refine ⟨hpos, n, ?_⟩
    have hmul : M.length = (n - 1) * b + b := by omega
    rw [hmul, ← hstep.2.2.2, Nat.mul_comm]

/-- Helper: fold over `between 1 n` equals `List.foldl` over `Vector.toList`. -/
private theorem foldl_between_eq_toList {b n : Nat} (CIPH_K : Block b → Block b)
    (M : Vector (Block b) n) :
    (between 1 n).foldl (fun C i => CIPH_K (Vector.zipWith (· ^^ ·) C (term M i.1 i.2))) (zeros b) =
      M.toList.foldl (fun C m => CIPH_K (Vector.zipWith (· ^^ ·) C m)) (zeros b) := by
  have hmap : M.toList = (between 1 n).map (fun i => term M i.1 i.2) := by
    refine List.ext_getElem (by simp [between]) fun i hi _ => ?_
    simp [between, term]
  conv_rhs => rw [hmap, List.foldl_map]

/-- Closed-form block-list view of `Standards.Sp80038b.CMAC`. -/
private theorem sp80038b_cmac_eq_foldl {b : Nat} [BlockSize b]
    (CIPH_K : Block b → Block b) (M : Bits) (Tlen : Nat) (hT : Tlen ≤ b) :
    Standards.Sp80038b.CMAC CIPH_K M Tlen hT =
      MSB Tlen
        (((cmacRpf b
            (stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).1,
             stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).2)
            M).map bitStringToStdBlock).foldl
          (fun C m => CIPH_K (Vector.zipWith (· ^^ ·) C m)) (zeros b)).toList
        (by simp [hT]) := by
  have hb : 0 < b := Nat.pos_of_neZero b
  have hstep := sp80038b_n_pos (b := b) M
  dsimp only at hstep
  set K1 := (Standards.Sp80038b.SUBK CIPH_K).1
  set K2 := (Standards.Sp80038b.SUBK CIPH_K).2
  set n := if M.length = 0 then 1 else ceilDiv M.length b with hn
  set complete := segments (n - 1) b (MSB ((n - 1) * b) M (by omega)).toList (by simp)
  set Mn' := LSB (M.length - (n - 1) * b) M (by omega)
  set j := n * b - M.length - 1
  set Mn : Block b :=
    if whole : M.length - (n - 1) * b = b then
      Vector.zipWith (· ^^ ·) K1 (Mn'.cast whole)
    else
      Vector.zipWith (· ^^ ·) K2
        ((Mn' ++ (#v[true] : Vector Bool 1) ++ zeros j).cast (by omega))
  have hcmac : Standards.Sp80038b.CMAC CIPH_K M Tlen hT =
      MSB Tlen (((complete.push Mn).cast (by omega) : Vector (Block b) n).toList.foldl
        (fun C m => CIPH_K (Vector.zipWith (· ^^ ·) C m)) (zeros b)).toList (by simp [hT]) := by
    simp only [Standards.Sp80038b.CMAC, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    congr 2
    exact foldl_between_eq_toList CIPH_K ((complete.push Mn).cast (by omega))
  rw [hcmac]
  suffices hblks :
      ((cmacRpf b (stdBlockToBitString K1, stdBlockToBitString K2) M).map bitStringToStdBlock) =
        ((complete.push Mn).cast (by omega) : Vector (Block b) n).toList by
    rw [hblks]
  have hpush : ((complete.push Mn).cast (by omega) : Vector (Block b) n).toList =
      complete.toList ++ [Mn] := by
    rw [Vector.toList_cast, Vector.toList_push]
  rw [hpush]
  have hiff := cmacCore_fst_iff (b := b) M
  unfold cmacRpf
  by_cases ha : 0 < M.length ∧ b ∣ M.length
  · have hcore : cmacCore b M = (true, Cslib.BitString.toBlocks b M) := by
      simp [cmacCore, ha]
    have hwhole : M.length - (n - 1) * b = b := by
      rw [← hiff, hcore]
    have hMn : Mn = Vector.zipWith (· ^^ ·) (Mn'.cast hwhole) K1 := by
      simp only [Mn, hwhole, ↓reduceDIte]
      exact Standards.Sp80038a.xor_comm K1 _
    have hlen_blocks : (Cslib.BitString.toBlocks b M).length = n := by
      rw [Cslib.BitString.length_toBlocks]
      have hM : M.length = n * b := by omega
      rw [hM, Nat.mul_div_cancel _ hb]
    have hne : Cslib.BitString.toBlocks b M ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨init, lastB, hsplit⟩ :=
      (List.eq_nil_or_concat (Cslib.BitString.toBlocks b M)).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hinit_len : init.length = n - 1 := by
      have := congrArg List.length hsplit
      simp [hlen_blocks] at this
      omega
    rw [hcore]
    simp only [↓reduceIte, hsplit, modifyLast_append_singleton,
      List.map_append, List.map_singleton]
    congr 1
    · refine List.ext_getElem (by simp [hinit_len]) fun i hi _ => ?_
      ext r hr
      have hi' : i < n - 1 := by simp [hinit_len] at hi; exact hi
      have hget : (Cslib.BitString.toBlocks b M)[i]'(by rw [hlen_blocks]; omega) =
          init[i]'(by omega) := by
        simp [hsplit, List.getElem_append_left (show i < init.length by omega)]
      have hpad' : ((Cslib.BitString.toBlocks b M)[i]'(by rw [hlen_blocks]; omega)) ⟨r, hr⟩ =
          M.getD (i * b + r) false :=
        Cslib.BitString.padBlocks_getElem_apply b M.length M i
          (by rw [← Cslib.BitString.length_toBlocks, hlen_blocks]; omega) ⟨r, hr⟩
      have hget_at : (init[i]'(by omega)) ⟨r, hr⟩ = M.getD (i * b + r) false := by
        rw [← hpad']; exact congrFun hget.symm ⟨r, hr⟩
      simp only [List.getElem_map, Vector.getElem_toList, bitStringToStdBlock, Vector.getElem_ofFn]
      rw [hget_at, List.getD_eq_getElem _ _ (by
        have := Standards.Sp80038a.index_lt (n := n - 1) (s := b) (i := i) (j := r) hi' hr
        omega)]
      simp [complete, Standards.Sp80038a.getElem_segments, Standards.getElem_MSB]
    · simp only [List.cons.injEq, and_true, hMn, bitStringToStdBlock_add,
        bitStringToStdBlock_stdBlockToBitString]
      congr 1
      ext r hr
      have hget : (Cslib.BitString.toBlocks b M)[n - 1]'(by rw [hlen_blocks]; omega) = lastB := by
        simp [hsplit, List.getElem_append_right (show init.length ≤ n - 1 by omega), hinit_len]
      have hpad : ((Cslib.BitString.toBlocks b M)[n - 1]'(by rw [hlen_blocks]; omega)) ⟨r, hr⟩ =
          M.getD ((n - 1) * b + r) false :=
        Cslib.BitString.padBlocks_getElem_apply b M.length M (n - 1)
          (by rw [← Cslib.BitString.length_toBlocks, hlen_blocks]; omega) ⟨r, hr⟩
      have hget_at : lastB ⟨r, hr⟩ = M.getD ((n - 1) * b + r) false := by
        rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
      simp only [bitStringToStdBlock, Vector.getElem_ofFn]
      rw [hget_at, List.getD_eq_getElem _ _ (by omega)]
      simp [Mn', Standards.getElem_LSB,
        show M.length - (M.length - (n - 1) * b) = (n - 1) * b by omega]
  · have hcore : cmacCore b M =
        (false, Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M)) := by
      simp [cmacCore, ha]
    have hnotwhole : M.length - (n - 1) * b ≠ b := by
      intro h
      have := hiff.mpr h
      rw [hcore] at this
      exact Bool.false_ne_true this
    have hMn : Mn = Vector.zipWith (· ^^ ·)
        ((Mn' ++ (#v[true] : Vector Bool 1) ++ zeros j).cast (by omega)) K2 := by
      simp only [Mn, hnotwhole, ↓reduceDIte]
      exact Standards.Sp80038a.xor_comm K2 _
    have hdiv : M.length / b = n - 1 := by
      have hlt : M.length < (n - 1 + 1) * b := by
        rw [Nat.sub_add_cancel hstep.1]; omega
      rw [Nat.div_eq_of_lt_le] <;> omega
    have hpad_len : (Cslib.BitString.pad10star b M).length = n * b := by
      rw [Cslib.BitString.length_pad10star hb, hdiv, Nat.sub_add_cancel hstep.1]
    have hlen_blocks : (Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M)).length = n := by
      rw [Cslib.BitString.length_toBlocks, hpad_len, Nat.mul_div_cancel _ hb]
    have hne : Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M) ≠ [] :=
      Cslib.BitString.toBlocks_pad10star_ne_nil hb M
    obtain ⟨init, lastB, hsplit⟩ :=
      (List.eq_nil_or_concat (Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M))).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hinit_len : init.length = n - 1 := by
      have := congrArg List.length hsplit
      simp [hlen_blocks] at this
      omega
    rw [hcore]
    simp only [Bool.false_eq_true, ↓reduceIte, hsplit, modifyLast_append_singleton,
      List.map_append, List.map_singleton]
    congr 1
    · refine List.ext_getElem (by simp [hinit_len]) fun i hi _ => ?_
      ext r hr
      have hi' : i < n - 1 := by simp [hinit_len] at hi; exact hi
      have hget : (Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M))[i]'(by
          rw [hlen_blocks]; omega) = init[i]'(by omega) := by
        simp [hsplit, List.getElem_append_left (show i < init.length by omega)]
      have hpad : ((Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M))[i]'(by
          rw [hlen_blocks]; omega)) ⟨r, hr⟩ = (Cslib.BitString.pad10star b M).getD (i * b + r) false :=
        Cslib.BitString.padBlocks_getElem_apply b (Cslib.BitString.pad10star b M).length
          (Cslib.BitString.pad10star b M) i
          (by rw [← Cslib.BitString.length_toBlocks, hlen_blocks]; omega) ⟨r, hr⟩
      have hget_at : (init[i]'(by omega)) ⟨r, hr⟩ =
          (Cslib.BitString.pad10star b M).getD (i * b + r) false := by
        rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
      have hidx : i * b + r < M.length := by
        have := Standards.Sp80038a.index_lt (n := n - 1) (s := b) (i := i) (j := r) hi' hr
        omega
      simp only [List.getElem_map, Vector.getElem_toList, bitStringToStdBlock, Vector.getElem_ofFn]
      rw [hget_at, Cslib.BitString.getD_pad10star, List.getD_append _ _ _ _ hidx,
        List.getD_eq_getElem _ _ hidx]
      simp [complete, Standards.Sp80038a.getElem_segments, Standards.getElem_MSB]
    · simp only [List.cons.injEq, and_true, hMn, bitStringToStdBlock_add,
        bitStringToStdBlock_stdBlockToBitString]
      congr 1
      ext r hr
      have hget : (Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M))[n - 1]'(by
          rw [hlen_blocks]; omega) = lastB := by
        simp [hsplit, List.getElem_append_right (show init.length ≤ n - 1 by omega), hinit_len]
      have hpad : ((Cslib.BitString.toBlocks b (Cslib.BitString.pad10star b M))[n - 1]'(by
          rw [hlen_blocks]; omega)) ⟨r, hr⟩ =
          (Cslib.BitString.pad10star b M).getD ((n - 1) * b + r) false :=
        Cslib.BitString.padBlocks_getElem_apply b (Cslib.BitString.pad10star b M).length
          (Cslib.BitString.pad10star b M) (n - 1)
          (by rw [← Cslib.BitString.length_toBlocks, hlen_blocks]; omega) ⟨r, hr⟩
      have hget_at : lastB ⟨r, hr⟩ = (Cslib.BitString.pad10star b M).getD ((n - 1) * b + r) false := by
        rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
      simp only [bitStringToStdBlock, Vector.getElem_ofFn]
      rw [hget_at, Cslib.BitString.getD_pad10star]
      simp only [Vector.getElem_cast, Vector.getElem_append]
      split
      · next hr1 =>
        split
        · next hr2 =>
          have hlt : (n - 1) * b + r < M.length := by omega
          rw [List.getD_append _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt]
          simp [Mn', Standards.getElem_LSB,
            show M.length - (M.length - (n - 1) * b) = (n - 1) * b by omega]
        · next hr2 =>
          have heq : (n - 1) * b + r = M.length := by omega
          rw [heq, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
          simp [show r - (M.length - (n - 1) * b) = 0 by omega]
      · next hr1 =>
        have hge : (M ++ [true]).length ≤ (n - 1) * b + r := by simp; omega
        rw [List.getD_eq_default _ _ hge]
        simp [zeros, Standards.bit_zero]

/-- Typed-block CMAC equivalence (SP 800-38B Section 6.2): composing `Cslib.Crypto.cbcMacBlocks`
with `Cslib.Crypto.PRF.cmacRpf` instantiated at `Standards.Sp80038b.SUBK CIPH_K` equals
`Standards.Sp80038b.CMAC CIPH_K M b` for every block size `b ∈ {128, 64}` and every bit string
`M : List Bool`. -/
theorem cbcMacBlocks_cmacRpf_equiv {b : Nat} [BlockSize b]
    (CIPH_K : Block b → Block b) (M : List Bool) :
    bitStringToStdBlock
        (cbcMacBlocks (fun x => stdBlockToBitString (CIPH_K (bitStringToStdBlock x))) 0
          (cmacRpf b
            (stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).1,
             stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).2)
            M)) =
      Standards.Sp80038b.CMAC CIPH_K M b := by
  have hcmac := sp80038b_cmac_eq_foldl CIPH_K M b le_rfl
  rw [hcmac]
  have hmsb : ∀ X : Block b, MSB b X.toList (by simp) = X := fun X => by ext i hi; simp
  rw [hmsb]
  have hfold : ∀ (bs : List (Cslib.BitString b)) (acc : Cslib.BitString b),
      bitStringToStdBlock
          (cbcMacBlocks (fun x => stdBlockToBitString (CIPH_K (bitStringToStdBlock x))) acc bs) =
        (bs.map bitStringToStdBlock).foldl
          (fun C m => CIPH_K (Vector.zipWith (· ^^ ·) C m)) (bitStringToStdBlock acc) := by
    intro bs
    induction bs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [cbcMacBlocks_cons, List.map_cons, List.foldl_cons]
      rw [ih, bitStringToStdBlock_stdBlockToBitString, bitStringToStdBlock_add]
  simpa only [bitStringToStdBlock_zero] using
    hfold (cmacRpf b
      (stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).1,
       stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).2) M) 0

/-- Word-level CMAC equivalence (SP 800-38B Section 6.2): composing `Cslib.Crypto.cbcMacWord` with
`Cslib.Crypto.PRF.cmacRpfWord` instantiated with `SUBK CIPH_K` equals
`(Standards.Sp80038b.CMAC CIPH_K M b).toList` for every `b ∈ {128, 64}`, every agreeing block
cipher `family key`, and every bit string `M : List Bool`. -/
theorem cbcMacWord_cmacRpfWord_equiv {b : Nat} [BlockSize b]
    (family : List Bool → List Bool → List Bool) (key : List Bool)
    (CIPH_K : Block b → Block b)
    (hF : ∀ x : Block b, family key x.toList = (CIPH_K x).toList)
    (M : List Bool) :
    cbcMacWord family b key
        (cmacRpfWord b
          ((Standards.Sp80038b.SUBK CIPH_K).1.toList ++ (Standards.Sp80038b.SUBK CIPH_K).2.toList)
          M) =
      (Standards.Sp80038b.CMAC CIPH_K M b).toList := by
  have hb : 0 < b := Nat.pos_of_neZero b
  set k₁ := stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).1
  set k₂ := stdBlockToBitString (Standards.Sp80038b.SUBK CIPH_K).2
  have hk₁ : (Standards.Sp80038b.SUBK CIPH_K).1.toList = List.ofFn k₁ := by
    rw [← toList_bitStringToStdBlock, bitStringToStdBlock_stdBlockToBitString]
  have hk₂ : (Standards.Sp80038b.SUBK CIPH_K).2.toList = List.ofFn k₂ := by
    rw [← toList_bitStringToStdBlock, bitStringToStdBlock_stdBlockToBitString]
  rw [hk₁, hk₂, cmacRpfWord_eq_flatMap]
  rw [← cbcMacBlocks_cmacRpf_equiv CIPH_K M, toList_bitStringToStdBlock]
  set bs := cmacRpf b (k₁, k₂) M
  have hrows : Cslib.BitString.listRows ((bs.flatMap List.ofFn).length / b) b
      (bs.flatMap List.ofFn) = bs.map List.ofFn := by
    rw [Cslib.BitString.listRows_eq_map_ofFn_toBlocks, Cslib.BitString.toBlocks_flatMap_ofFn hb]
  rw [cbcMacWord, hrows]
  have hzero : List.replicate b false = List.ofFn (0 : Cslib.BitString b) := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [OfNat.ofNat, Zero.zero]
  rw [hzero]
  have hfold : ∀ (ls : List (Cslib.BitString b)) (acc : Cslib.BitString b),
      (ls.map List.ofFn).foldl
          (fun state blk => (family key (List.zipWith xor state blk)).take b) (List.ofFn acc) =
        List.ofFn (cbcMacBlocks (fun x => stdBlockToBitString (CIPH_K (bitStringToStdBlock x)))
          acc ls) := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, cbcMacBlocks_cons]
      have hzip : List.zipWith xor (List.ofFn acc) (List.ofFn x) =
          (bitStringToStdBlock (acc + x)).toList := by
        rw [toList_bitStringToStdBlock]
        exact (Cslib.BitString.ofFn_add acc x).symm
      rw [hzip, hF (bitStringToStdBlock (acc + x)),
        List.take_of_length_le (by simp),
        show (CIPH_K (bitStringToStdBlock (acc + x))).toList =
          List.ofFn (stdBlockToBitString (CIPH_K (bitStringToStdBlock (acc + x)))) by
          rw [← toList_bitStringToStdBlock, bitStringToStdBlock_stdBlockToBitString]]
      exact ih _
  exact hfold bs 0

/-- Truncated tag equivalence (SP 800-38B Section 6.2 Step 7): taking the first `Tlen ≤ b` bits of
`cbcMacWord` composed with `cmacRpfWord` equals `(Standards.Sp80038b.CMAC CIPH_K M Tlen).toList`. -/
theorem cbcMacWord_cmacRpfWord_take_equiv {b : Nat} [BlockSize b]
    (family : List Bool → List Bool → List Bool) (key : List Bool)
    (CIPH_K : Block b → Block b)
    (hF : ∀ x : Block b, family key x.toList = (CIPH_K x).toList)
    (M : List Bool) (Tlen : Nat) (hT : Tlen ≤ b) :
    (cbcMacWord family b key
        (cmacRpfWord b
          ((Standards.Sp80038b.SUBK CIPH_K).1.toList ++ (Standards.Sp80038b.SUBK CIPH_K).2.toList)
          M)).take Tlen =
      (Standards.Sp80038b.CMAC CIPH_K M Tlen hT).toList := by
  rw [cbcMacWord_cmacRpfWord_equiv family key CIPH_K hF M]
  have h1 := sp80038b_cmac_eq_foldl CIPH_K M b le_rfl
  have h2 := sp80038b_cmac_eq_foldl CIPH_K M Tlen hT
  rw [h1, h2]
  simp [MSB, List.take_take, Nat.min_eq_left hT]

/-- Verification equivalence (SP 800-38B Section 6.3): `Standards.Sp80038b.VER` returns `true` iff
the candidate tag `T'` equals the `Tlen`-bit prefix of `cbcMacWord` on `cmacRpfWord`. -/
theorem sp80038b_ver_iff_cbcMacWord {b : Nat} [BlockSize b]
    (family : List Bool → List Bool → List Bool) (key : List Bool)
    (CIPH_K : Block b → Block b)
    (hF : ∀ x : Block b, family key x.toList = (CIPH_K x).toList)
    (M T' : List Bool) (Tlen : Nat) (hT : Tlen ≤ b) :
    Standards.Sp80038b.VER CIPH_K Tlen M T' hT = true ↔
      (cbcMacWord family b key
        (cmacRpfWord b
          ((Standards.Sp80038b.SUBK CIPH_K).1.toList ++ (Standards.Sp80038b.SUBK CIPH_K).2.toList)
          M)).take Tlen = T' := by
  rw [cbcMacWord_cmacRpfWord_take_equiv family key CIPH_K hF M Tlen hT]
  simp [Standards.Sp80038b.VER]

/-- `cbcMacFamily` equivalence when `key.length = b` (such as AES-128 with `b = 128`). -/
theorem cbcMacFamily_cmacRpfWord_equiv {b : Nat} [BlockSize b]
    (family : List Bool → List Bool → List Bool) (key : List Bool) (hkey : key.length = b)
    (CIPH_K : Block b → Block b)
    (hF : ∀ x : Block b, family key x.toList = (CIPH_K x).toList)
    (M : List Bool) :
    cbcMacFamily family key
        (cmacRpfWord b
          ((Standards.Sp80038b.SUBK CIPH_K).1.toList ++ (Standards.Sp80038b.SUBK CIPH_K).2.toList)
          M) =
      (Standards.Sp80038b.CMAC CIPH_K M b).toList := by
  rw [cbcMacFamily, hkey]
  exact cbcMacWord_cmacRpfWord_equiv family key CIPH_K hF M

/-- Single-block complete-block SP 800-38B CMAC equals `E (M ⊕ dbl (E 0#128))`, matching the
subkey derivation block step in `XAES256GCM.lean`. -/
theorem sp80038b_cmac_singleBlock (E : BitVec 128 → BitVec 128) (M : BitVec 128) :
    Standards.Sp80038b.CMAC (liftBitVecCipher E) (bitsMsb M).toList 128 =
      bitsMsb (E (M ^^^ XAES256GCM.dbl (E 0#128))) := by
  have hcmac := sp80038b_cmac_eq_foldl (liftBitVecCipher E) (bitsMsb M).toList 128 le_rfl
  rw [hcmac]
  have hsubk := subk_eq_dbl E
  have hK1 : (Standards.Sp80038b.SUBK (liftBitVecCipher E)).1 =
      bitsMsb (XAES256GCM.dbl (E 0#128)) := by rw [hsubk]
  have htoB : Cslib.BitString.toBlocks 128 (bitsMsb M).toList =
      [stdBlockToBitString (bitsMsb M)] := by
    have h1 : (bitsMsb M).toList = List.ofFn (stdBlockToBitString (bitsMsb M)) := by
      rw [← toList_bitStringToStdBlock, bitStringToStdBlock_stdBlockToBitString]
    rw [h1, Cslib.BitString.toBlocks_ofFn (by decide)]
  have hcore : cmacCore 128 (bitsMsb M).toList = (true, [stdBlockToBitString (bitsMsb M)]) := by
    unfold cmacCore
    simp [htoB]
  have hrpf : (cmacRpf 128
        (stdBlockToBitString (Standards.Sp80038b.SUBK (liftBitVecCipher E)).1,
         stdBlockToBitString (Standards.Sp80038b.SUBK (liftBitVecCipher E)).2)
        (bitsMsb M).toList).map bitStringToStdBlock =
      [bitsMsb (M ^^^ XAES256GCM.dbl (E 0#128))] := by
    simp only [cmacRpf, hcore, ↓reduceIte, hK1]
    rw [← List.nil_append [stdBlockToBitString (bitsMsb M)], modifyLast_append_singleton]
    simp only [List.nil_append, List.map_singleton, bitStringToStdBlock_add,
      bitStringToStdBlock_stdBlockToBitString, bitsMsb_xor]
  rw [hrpf, List.foldl_cons, List.foldl_nil]
  have hzeroXor : ∀ X : Block 128, Vector.zipWith (· ^^ ·) (zeros 128) X = X := fun X => by
    ext i hi; simp [zeros, Standards.bit_zero]
  have hmsb : ∀ X : Block 128, MSB 128 X.toList (by simp) = X := fun X => by ext i hi; simp
  rw [hzeroXor, hmsb, liftBitVecCipher, blockToBitVec_bitsMsb]

/-- Truncated single-block complete-block SP 800-38B CMAC. -/
theorem sp80038b_cmac_singleBlock_trunc (E : BitVec 128 → BitVec 128) (M : BitVec 128)
    (Tlen : Nat) (hT : Tlen ≤ 128) :
    Standards.Sp80038b.CMAC (liftBitVecCipher E) (bitsMsb M).toList Tlen hT =
      MSB Tlen (bitsMsb (E (M ^^^ XAES256GCM.dbl (E 0#128)))).toList (by simp [hT]) := by
  have h1 := sp80038b_cmac_singleBlock E M
  have hfull := sp80038b_cmac_eq_foldl (liftBitVecCipher E) (bitsMsb M).toList 128 le_rfl
  have htrunc := sp80038b_cmac_eq_foldl (liftBitVecCipher E) (bitsMsb M).toList Tlen hT
  rw [hfull] at h1
  rw [htrunc, ← h1]
  ext i hi
  simp [MSB]

/-- SP 800-38B Section 5.5 and Appendix A.2 requirements satisfied by full 128-bit tags. -/
theorem sp80038b_requirements_128 :
    Standards.Sp80038b.PermittedMacLengths [128] ∧
    Standards.Sp80038b.PermittedLength false 128 ∧
    Standards.Sp80038b.RecommendedLength false 128 := by
  refine ⟨by simp [Standards.Sp80038b.PermittedMacLengths], ?_, ?_⟩
  · intro h; omega
  · intro h; omega

/-! ## Section 3: RFC 4493 (AES-CMAC) Equivalence -/

/-- `0#128` encodes to `Standards.Rfc4493.const_Zero` (RFC 4493 Figure 2.2). -/
theorem bytesBE_zero_eq_const_Zero :
    bytesBE (n := 16) (0#128) = Standards.Rfc4493.const_Zero := rfl

/-- `XAES256GCM.dblConst` encodes to `Standards.Rfc4493.const_Rb` (RFC 4493 Figure 2.2). -/
theorem bytesBE_dblConst_eq_const_Rb :
    bytesBE (n := 16) XAES256GCM.dblConst = Standards.Rfc4493.const_Rb := rfl

/-- `Standards.Rfc4493.MSB (bytesBE x)` equals `x.msb` (RFC 4493 Section 2.1). -/
theorem rfc4493_msb_bytesBE (x : BitVec 128) :
    Standards.Rfc4493.MSB (bytesBE (n := 16) x) = x.msb := by
  simp only [Standards.Rfc4493.MSB, Standards.bitsOfBytesMsb_bytesBE, Vector.getElem_toList,
    Standards.getElem_bitsMsb, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_eq_getElem (show 127 < 128 by decide)]

/-- `Standards.Rfc4493.shiftLeft (bytesBE x)` equals `bytesBE (x <<< 1)` (RFC 4493 Section 2.1). -/
theorem rfc4493_shiftLeft_bytesBE (x : BitVec 128) :
    Standards.Rfc4493.shiftLeft (bytesBE (n := 16) x) = bytesBE (n := 16) (x <<< 1) := by
  conv_rhs => rw [← bytesOfBitsMsb_bitsMsb, bitsMsb_shiftLeft_one]
  simp only [Standards.Rfc4493.shiftLeft, Standards.Sp80038b.shiftLeft,
    Standards.bitsOfBytesMsb_bytesBE]

/-- `XAES256GCM.dbl` agrees identically with the RFC 4493 Figure 2.2 subkey-doubling step for
every 128-bit block `L`. -/
theorem bytesBE_dbl_eq_rfc4493_step (L : BitVec 128) :
    bytesBE (n := 16) (XAES256GCM.dbl L) =
      if Standards.Rfc4493.MSB (bytesBE (n := 16) L) = false then
        Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L)
      else
        Vector.zipWith (· ^^^ ·)
          (Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L))
          Standards.Rfc4493.const_Rb := by
  rw [rfc4493_msb_bytesBE, rfc4493_shiftLeft_bytesBE, ← bytesBE_dblConst_eq_const_Rb, ← bytesBE_xor]
  unfold XAES256GCM.dbl
  cases L.msb <;> simp

/-- `Standards.Rfc4493.Generate_Subkey K` computes `(dbl L, dbl (dbl L))` where `L = AES_128 K 0`
(RFC 4493 Figure 2.2). -/
theorem rfc4493_generateSubkey_eq_dbl (K : Vector SByte 16) :
    Standards.Rfc4493.Generate_Subkey K =
      (bytesBE (n := 16) (XAES256GCM.dbl (stdAes128BitVec K 0#128)),
       bytesBE (n := 16) (XAES256GCM.dbl (XAES256GCM.dbl (stdAes128BitVec K 0#128)))) := by
  have hL : Standards.Rfc4493.AES_128 K Standards.Rfc4493.const_Zero =
      bytesBE (n := 16) (stdAes128BitVec K 0#128) := by
    simp [stdAes128BitVec, bytesBE_zero_eq_const_Zero]
  let step : Vector SByte 16 → Vector SByte 16 := fun x =>
    if Standards.Rfc4493.MSB x = false then
      Standards.Rfc4493.shiftLeft x
    else
      Vector.zipWith (· ^^^ ·) (Standards.Rfc4493.shiftLeft x) Standards.Rfc4493.const_Rb
  have hstep : ∀ x : BitVec 128,
      step (bytesBE (n := 16) x) = bytesBE (n := 16) (XAES256GCM.dbl x) := fun x =>
    (bytesBE_dbl_eq_rfc4493_step x).symm
  have hbody : Standards.Rfc4493.Generate_Subkey K =
      (let L := Standards.Rfc4493.AES_128 K Standards.Rfc4493.const_Zero
       let K1 := step L
       let K2 := step K1
       (K1, K2)) := rfl
  rw [hbody, hL]
  exact let_subk_eq step (hstep (stdAes128BitVec K 0#128))
    (hstep (XAES256GCM.dbl (stdAes128BitVec K 0#128)))

/-- `Cslib.BitString.pad10star 128` on MSB-first bits of any incomplete byte string (`x.length < 16`)
equals the MSB-first bits of `Standards.Rfc4493.padding x` (RFC 4493 Section 2.4). -/
theorem pad10star_eq_rfc4493_padding (x : Bytes) (hx : x.length < 16) :
    Cslib.BitString.pad10star 128 (bitsOfBytesMsb x) =
      bitsOfBytesMsb (Standards.Rfc4493.padding x hx).toList := by
  have htake : (bitsOfBytesMsb x).take (8 * x.length) = bitsOfBytesMsb x :=
    List.take_of_length_le (by simp)
  have hlen : (bitsOfBytesMsb x).length = 8 * x.length := Standards.length_bitsOfBytesMsb x
  have hcnt : (128 - ((bitsOfBytesMsb x).length + 1) % 128) % 128 = 128 - 8 * x.length - 1 := by
    rw [hlen, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hone : (#v[(1 : Bool)] : Vector Bool 1).toList = [true] := rfl
  simp only [Standards.Rfc4493.padding, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast, Vector.toList_append, Standards.toList_first, htake, hone,
    zeros, Vector.toList_replicate, Standards.bit_zero, Cslib.BitString.pad10star,
    List.append_assoc, List.cons_append, List.nil_append, hcnt]

/-- Helper (complete-block case): RFC 4493 block list equals `cmacRpf 128` output. -/
private theorem rfc4493_blocks_complete {len n : Nat} (M : Vector SByte len)
    (k1 k2 : Vector SByte 16) (hn1 : 1 ≤ n) (hlen_eq : len = 16 * (n - 1) + 16) :
    (cmacRpf 128
        (stdBlockToBitString (bytesToBitsVec k1), stdBlockToBitString (bytesToBitsVec k2))
        (bitsOfBytesMsb M.toList)).map bitStringToStdBlock =
      ((between 1 (n - 1)).map fun i =>
        bytesToBitsVec (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩)) ++
      [bytesToBitsVec (Vector.zipWith (· ^^^ ·)
        (first 16 (M.toList.drop (16 * (n - 1))) (by simp; omega)) k1)] := by
  set Mbits := bitsOfBytesMsb M.toList
  have hMbits_len : Mbits.length = 8 * len := by simp [Mbits]
  have ha : 0 < Mbits.length ∧ 128 ∣ Mbits.length := ⟨by omega, ⟨n, by omega⟩⟩
  have hcore : cmacCore 128 Mbits = (true, Cslib.BitString.toBlocks 128 Mbits) := by
    simp [cmacCore, ha]
  have hnb : (Cslib.BitString.toBlocks 128 Mbits).length = n := by
    rw [Cslib.BitString.length_toBlocks, hMbits_len]; omega
  have hne : Cslib.BitString.toBlocks 128 Mbits ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨init, lastB, hsplit⟩ :=
    (List.eq_nil_or_concat (Cslib.BitString.toBlocks 128 Mbits)).resolve_left hne
  rw [List.concat_eq_append] at hsplit
  have hinit_len : init.length = n - 1 := by
    have := congrArg List.length hsplit
    simp [hnb] at this; omega
  have hbits_xor (u v : Vector SByte 16) :
      bytesToBitsVec (Vector.zipWith (· ^^^ ·) u v) =
        Vector.zipWith (· ^^ ·) (bytesToBitsVec u) (bytesToBitsVec v) := by
    rw [← bytesBE_bytesBEToBitVec u, ← bytesBE_bytesBEToBitVec v, ← bytesBE_xor,
      bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bitsMsb_xor]
  unfold cmacRpf
  rw [hcore]
  simp only [↓reduceIte, hsplit, modifyLast_append_singleton,
    List.map_append, List.map_singleton]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.ext_getElem (by simp [between, hinit_len]) fun i hi _ => ?_
    ext r hr
    have hi' : i < n - 1 := by simp [hinit_len] at hi; exact hi
    have hget : (Cslib.BitString.toBlocks 128 Mbits)[i]'(by rw [hnb]; omega) =
        init[i]'(by omega) := by
      simp [hsplit, List.getElem_append_left (show i < init.length by omega)]
    have hpad : ((Cslib.BitString.toBlocks 128 Mbits)[i]'(by rw [hnb]; omega)) ⟨r, hr⟩ =
        Mbits.getD (i * 128 + r) false :=
      Cslib.BitString.padBlocks_getElem_apply 128 Mbits.length Mbits i
        (by rw [← Cslib.BitString.length_toBlocks, hnb]; omega) ⟨r, hr⟩
    have hget_at : (init[i]'(by omega)) ⟨r, hr⟩ = Mbits.getD (i * 128 + r) false := by
      rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
    simp only [List.getElem_map, bitStringToStdBlock, Vector.getElem_ofFn]
    rw [hget_at, List.getD_eq_getElem _ _ (by rw [hMbits_len]; omega)]
    simp only [Mbits, List.getElem_map, between, List.getElem_finRange, bytesToBitsVec,
      Standards.getElem_first, Standards.getElem_bitsOfBytesMsb, Vector.getElem_toList,
      Standards.toList_block, List.getElem_take, List.getElem_drop, Nat.add_sub_cancel_left,
      Fin.val_cast]
    have hbyte : (i * 128 + r) / 8 = 16 * i + r / 8 := by omega
    have hbit : (i * 128 + r) % 8 = r % 8 := by omega
    simp only [hbyte, hbit]
  · simp only [List.cons.injEq, and_true, bitStringToStdBlock_add,
      bitStringToStdBlock_stdBlockToBitString, hbits_xor]
    refine congrArg (fun x => Vector.zipWith (· ^^ ·) x (bytesToBitsVec k1)) ?_
    ext r hr
    have hget : (Cslib.BitString.toBlocks 128 Mbits)[n - 1]'(by rw [hnb]; omega) = lastB := by
      simp [hsplit, List.getElem_append_right (show init.length ≤ n - 1 by omega), hinit_len]
    have hpad : ((Cslib.BitString.toBlocks 128 Mbits)[n - 1]'(by rw [hnb]; omega)) ⟨r, hr⟩ =
        Mbits.getD ((n - 1) * 128 + r) false :=
      Cslib.BitString.padBlocks_getElem_apply 128 Mbits.length Mbits (n - 1)
        (by rw [← Cslib.BitString.length_toBlocks, hnb]; omega) ⟨r, hr⟩
    have hget_at : lastB ⟨r, hr⟩ = Mbits.getD ((n - 1) * 128 + r) false := by
      rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
    simp only [bitStringToStdBlock, Vector.getElem_ofFn]
    rw [hget_at, List.getD_eq_getElem _ _ (by rw [hMbits_len]; omega)]
    simp only [Mbits, bytesToBitsVec, Standards.getElem_first, Standards.getElem_bitsOfBytesMsb,
      Vector.getElem_toList, Standards.toList_first, List.getElem_take, List.getElem_drop]
    have hbyte : ((n - 1) * 128 + r) / 8 = 16 * (n - 1) + r / 8 := by omega
    have hbit : ((n - 1) * 128 + r) % 8 = r % 8 := by omega
    simp only [hbyte, hbit]

/-- Helper (padded-block case): RFC 4493 block list equals `cmacRpf 128` output. -/
private theorem rfc4493_blocks_padded {len n : Nat} (M : Vector SByte len)
    (k1 k2 : Vector SByte 16) (hn1 : 1 ≤ n)
    (hlen_ge : 16 * (n - 1) ≤ len) (hlen_lt : len < 16 * (n - 1) + 16)
    (hndvd : ¬(0 < len ∧ 16 ∣ len)) :
    (cmacRpf 128
        (stdBlockToBitString (bytesToBitsVec k1), stdBlockToBitString (bytesToBitsVec k2))
        (bitsOfBytesMsb M.toList)).map bitStringToStdBlock =
      ((between 1 (n - 1)).map fun i =>
        bytesToBitsVec (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩)) ++
      [bytesToBitsVec (Vector.zipWith (· ^^^ ·)
        (Standards.Rfc4493.padding (M.toList.drop (16 * (n - 1))) (by simp; omega)) k2)] := by
  set Mbits := bitsOfBytesMsb M.toList
  have hMbits_len : Mbits.length = 8 * len := by simp [Mbits]
  have ha : ¬(0 < Mbits.length ∧ 128 ∣ Mbits.length) := by
    rintro ⟨hpos, k, hk⟩
    exact hndvd ⟨by omega, k, by omega⟩
  have hcore : cmacCore 128 Mbits =
      (false, Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits)) := by
    simp [cmacCore, ha]
  have hdiv : Mbits.length / 128 = n - 1 := by
    have hlt : Mbits.length < (n - 1 + 1) * 128 := by
      rw [hMbits_len, Nat.sub_add_cancel hn1]; omega
    rw [hMbits_len] at hlt ⊢
    rw [Nat.div_eq_of_lt_le] <;> omega
  have hpad_len : (Cslib.BitString.pad10star 128 Mbits).length = n * 128 := by
    rw [Cslib.BitString.length_pad10star (by decide), hdiv, Nat.sub_add_cancel hn1]
  have hnb : (Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits)).length = n := by
    rw [Cslib.BitString.length_toBlocks, hpad_len, Nat.mul_div_cancel _ (by decide)]
  have hne := Cslib.BitString.toBlocks_pad10star_ne_nil (r := 128) (by decide) Mbits
  obtain ⟨init, lastB, hsplit⟩ :=
    (List.eq_nil_or_concat (Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits))).resolve_left hne
  rw [List.concat_eq_append] at hsplit
  have hinit_len : init.length = n - 1 := by
    have := congrArg List.length hsplit
    simp [hnb] at this; omega
  have hbits_xor (u v : Vector SByte 16) :
      bytesToBitsVec (Vector.zipWith (· ^^^ ·) u v) =
        Vector.zipWith (· ^^ ·) (bytesToBitsVec u) (bytesToBitsVec v) := by
    rw [← bytesBE_bytesBEToBitVec u, ← bytesBE_bytesBEToBitVec v, ← bytesBE_xor,
      bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bitsMsb_xor]
  unfold cmacRpf
  rw [hcore]
  simp only [Bool.false_eq_true, ↓reduceIte, hsplit, modifyLast_append_singleton,
    List.map_append, List.map_singleton]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.ext_getElem (by simp [between, hinit_len]) fun i hi _ => ?_
    ext r hr
    have hi' : i < n - 1 := by simp [hinit_len] at hi; exact hi
    have hget : (Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits))[i]'(by
        rw [hnb]; omega) = init[i]'(by omega) := by
      simp [hsplit, List.getElem_append_left (show i < init.length by omega)]
    have hpad : ((Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits))[i]'(by
        rw [hnb]; omega)) ⟨r, hr⟩ = (Cslib.BitString.pad10star 128 Mbits).getD (i * 128 + r) false :=
      Cslib.BitString.padBlocks_getElem_apply 128
        (Cslib.BitString.pad10star 128 Mbits).length (Cslib.BitString.pad10star 128 Mbits) i
        (by rw [← Cslib.BitString.length_toBlocks, hnb]; omega) ⟨r, hr⟩
    have hget_at : (init[i]'(by omega)) ⟨r, hr⟩ =
        (Cslib.BitString.pad10star 128 Mbits).getD (i * 128 + r) false := by
      rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
    have hidx : i * 128 + r < Mbits.length := by
      have := Standards.Sp80038a.index_lt (n := n - 1) (s := 128) (i := i) (j := r) hi' hr
      rw [hMbits_len]; omega
    simp only [List.getElem_map, bitStringToStdBlock, Vector.getElem_ofFn]
    rw [hget_at, Cslib.BitString.getD_pad10star, List.getD_append _ _ _ _ hidx,
      List.getD_eq_getElem _ _ hidx]
    simp only [Mbits, List.getElem_map, between, List.getElem_finRange, bytesToBitsVec,
      Standards.getElem_first, Standards.getElem_bitsOfBytesMsb, Vector.getElem_toList,
      Standards.toList_block, List.getElem_take, List.getElem_drop, Nat.add_sub_cancel_left,
      Fin.val_cast]
    have hbyte : (i * 128 + r) / 8 = 16 * i + r / 8 := by omega
    have hbit : (i * 128 + r) % 8 = r % 8 := by omega
    simp only [hbyte, hbit]
  · simp only [List.cons.injEq, and_true, bitStringToStdBlock_add,
      bitStringToStdBlock_stdBlockToBitString, hbits_xor]
    refine congrArg (fun x => Vector.zipWith (· ^^ ·) x (bytesToBitsVec k2)) ?_
    have hdrop_lt : (M.toList.drop (16 * (n - 1))).length < 16 := by simp; omega
    have hpad_eq := pad10star_eq_rfc4493_padding (M.toList.drop (16 * (n - 1))) hdrop_lt
    have hget : (Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits))[n - 1]'(by
        rw [hnb]; omega) = lastB := by
      simp [hsplit, List.getElem_append_right (show init.length ≤ n - 1 by omega), hinit_len]
    ext r hr
    have hpad : ((Cslib.BitString.toBlocks 128 (Cslib.BitString.pad10star 128 Mbits))[n - 1]'(by
        rw [hnb]; omega)) ⟨r, hr⟩ =
        (Cslib.BitString.pad10star 128 Mbits).getD ((n - 1) * 128 + r) false :=
      Cslib.BitString.padBlocks_getElem_apply 128
        (Cslib.BitString.pad10star 128 Mbits).length (Cslib.BitString.pad10star 128 Mbits) (n - 1)
        (by rw [← Cslib.BitString.length_toBlocks, hnb]; omega) ⟨r, hr⟩
    have hget_at : lastB ⟨r, hr⟩ =
        (Cslib.BitString.pad10star 128 Mbits).getD ((n - 1) * 128 + r) false := by
      rw [← hpad]; exact congrFun hget.symm ⟨r, hr⟩
    simp only [bitStringToStdBlock, Vector.getElem_ofFn]
    rw [hget_at, Cslib.BitString.getD_pad10star]
    have hrhs : (bytesToBitsVec (Standards.Rfc4493.padding (M.toList.drop (16 * (n - 1))) hdrop_lt))[r] =
        (Cslib.BitString.pad10star 128 (bitsOfBytesMsb (M.toList.drop (16 * (n - 1))))).getD r false := by
      rw [List.getD_eq_getElem _ _ (by rw [hpad_eq, Standards.length_bitsOfBytesMsb]; simp; exact hr)]
      simp only [bytesToBitsVec, Standards.getElem_first, ← hpad_eq]
    rw [hrhs, Cslib.BitString.getD_pad10star, Standards.bitsOfBytesMsb_drop]
    have hdrop_len : (Mbits.drop (8 * (16 * (n - 1)))).length = Mbits.length - (n - 1) * 128 := by
      simp [Mbits]; omega
    by_cases hlt1 : (n - 1) * 128 + r < Mbits.length
    · have hlt2 : r < (Mbits.drop (8 * (16 * (n - 1)))).length := by omega
      rw [List.getD_append _ _ _ _ hlt1, List.getD_eq_getElem _ _ hlt1,
        List.getD_append _ _ _ _ hlt2, List.getD_eq_getElem _ _ hlt2, List.getElem_drop]
      have hidx : (n - 1) * 128 + r = 8 * (16 * (n - 1)) + r := by omega
      simp only [hidx]
    · by_cases heq1 : (n - 1) * 128 + r = Mbits.length
      · have heq2 : r = (Mbits.drop (8 * (16 * (n - 1)))).length := by omega
        rw [heq1, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
          heq2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      · have hgt1 : (Mbits ++ [true]).length ≤ (n - 1) * 128 + r := by simp; omega
        have hgt2 : (Mbits.drop (8 * (16 * (n - 1))) ++ [true]).length ≤ r := by simp; omega
        rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]

/-- Direct bridge between `Standards.Rfc4493.AES_CMAC` and `Standards.Sp80038b.CMAC` on
`stdAes128OnBits K`. -/
theorem rfc4493_aesCmac_eq_sp80038b (K : Vector SByte 16) {len : Nat} (M : Vector SByte len) :
    bytesToBitsVec (Standards.Rfc4493.AES_CMAC K M) =
      Standards.Sp80038b.CMAC (stdAes128OnBits K) (bitsOfBytesMsb M.toList) 128 := by
  have hciph : stdAes128OnBits K = liftBitVecCipher (stdAes128BitVec K) :=
    onBits_eq_liftBitVecCipher (Standards.Rfc4493.AES_128 K)
  have hsubk : Standards.Sp80038b.SUBK (stdAes128OnBits K) =
      (bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).1,
       bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).2) := by
    rw [hciph, subk_eq_dbl, rfc4493_generateSubkey_eq_dbl]
    simp [bytesToBitsVec_bytesBE]
  have hcmac := sp80038b_cmac_eq_foldl (stdAes128OnBits K) (bitsOfBytesMsb M.toList) 128 le_rfl
  rw [hcmac]
  have hmsb : ∀ X : Block 128, MSB 128 X.toList (by simp) = X := fun X => by ext i hi; simp
  rw [hmsb]
  simp only [Standards.Rfc4493.AES_CMAC, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  set n₀ := ceilDiv len 16
  set n := if n₀ = 0 then 1 else n₀
  set flag := if n₀ = 0 then false else if (len % 16) = 0 then true else false
  have hn_props : 1 ≤ n ∧ 16 * (n - 1) ≤ len ∧
      (flag = true → len = 16 * (n - 1) + 16) ∧
      (flag = false → len < 16 * (n - 1) + 16) := by
    by_cases h0 : len = 0
    · subst h0; simp [n, flag, n₀, ceilDiv]
    · have hn0 : 1 ≤ n₀ := by simp only [n₀, ceilDiv]; omega
      have hne : n₀ ≠ 0 := by omega
      simp only [n, flag, hne, ↓reduceIte]
      by_cases hmod : len % 16 = 0
      · simp only [hmod, ↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff, and_true, true_implies]
        refine ⟨hn0, ?_, ?_⟩ <;> simp only [n₀, ceilDiv] <;> omega
      · simp only [hmod, ↓reduceIte, Bool.false_eq_true, IsEmpty.forall_iff, true_implies, true_and]
        refine ⟨hn0, ?_, ?_⟩ <;> simp only [n₀, ceilDiv] <;> omega
  have hflag_eq :
      (if n₀ = 0 then false else if (Standards.mod (len : Int) 16).val = 0 then true else false) =
        flag := by
    have hmod : (Standards.mod (len : Int) 16).val = len % 16 := by
      simp only [Standards.val_mod]; omega
    simp only [flag, hmod]
  have hbits_aes (v : Vector SByte 16) :
      bytesToBitsVec (Standards.Rfc4493.AES_128 K v) =
        stdAes128OnBits K (bytesToBitsVec v) := by
    apply Vector.toList_inj.1
    rw [toList_bytesToBitsVec]
    exact (Standards.bitsOfBytesMsb_onBits _ v (bytesToBitsVec v) (toList_bytesToBitsVec v)).symm
  have hbits_xor (u v : Vector SByte 16) :
      bytesToBitsVec (Vector.zipWith (· ^^^ ·) u v) =
        Vector.zipWith (· ^^ ·) (bytesToBitsVec u) (bytesToBitsVec v) := by
    rw [← bytesBE_bytesBEToBitVec u, ← bytesBE_bytesBEToBitVec v, ← bytesBE_xor,
      bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bytesToBitsVec_bytesBE, bitsMsb_xor]
  have hbits_zero : bytesToBitsVec Standards.Rfc4493.const_Zero = zeros 128 := by
    rw [← bytesBE_zero_eq_const_Zero, bytesToBitsVec_bytesBE, bitsMsb_zero]
  set stepB := fun (X : Block 128) (m : Block 128) =>
    stdAes128OnBits K (Vector.zipWith (· ^^ ·) X m)
  set initBlocks : List (Block 128) :=
    (between 1 (n - 1)).map fun i => bytesToBitsVec (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩)
  set lastBlk : Vector SByte 16 :=
    if h : (if n₀ = 0 then false else if (Standards.mod (len : Int) 16).val = 0 then true else false) = true then
      Vector.zipWith (· ^^^ ·)
        (first 16 (M.toList.drop (16 * (n - 1))) (by
          rw [hflag_eq] at h; have := hn_props.2.2.1 h; simp; omega))
        (Standards.Rfc4493.Generate_Subkey K).1
    else
      Vector.zipWith (· ^^^ ·)
        (Standards.Rfc4493.padding (M.toList.drop (16 * (n - 1))) (by
          rw [hflag_eq] at h
          have hf : flag = false := Bool.eq_false_iff.mpr h
          have := hn_props.2.2.2 hf; simp; omega))
        (Standards.Rfc4493.Generate_Subkey K).2
  have hxor_comm (a b : Block 128) :
      Vector.zipWith (· ^^ ·) a b = Vector.zipWith (· ^^ ·) b a := by
    ext i hi; simp [Bool.xor_comm]
  have hlhs :
      bytesToBitsVec (Standards.Rfc4493.AES_128 K
        (Vector.zipWith (· ^^^ ·) lastBlk
          ((between 1 (n - 1)).foldl
            (fun X i => Standards.Rfc4493.AES_128 K
              (Vector.zipWith (· ^^^ ·) X (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩)))
            Standards.Rfc4493.const_Zero))) =
      (initBlocks ++ [bytesToBitsVec lastBlk]).foldl stepB (zeros 128) := by
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hbits_aes, hbits_xor,
      hxor_comm (bytesToBitsVec lastBlk)]
    congr 2
    rw [← hbits_zero, List.foldl_map]
    exact (List.foldl_hom bytesToBitsVec (fun X i => by
      rw [hbits_aes, hbits_xor])).symm
  change bytesToBitsVec (Standards.Rfc4493.AES_128 K
    (Vector.zipWith (· ^^^ ·) lastBlk
      ((between 1 (n - 1)).foldl
        (fun X i => Standards.Rfc4493.AES_128 K
          (Vector.zipWith (· ^^^ ·) X (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩)))
        Standards.Rfc4493.const_Zero))) = _
  rw [hlhs]
  refine congrArg (fun l => List.foldl stepB (zeros 128) l) ?_
  symm
  have hsubk1 : (Standards.Sp80038b.SUBK (stdAes128OnBits K)).1 =
      bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).1 := by rw [hsubk]
  have hsubk2 : (Standards.Sp80038b.SUBK (stdAes128OnBits K)).2 =
      bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).2 := by rw [hsubk]
  rw [hsubk1, hsubk2]
  by_cases hfl : flag = true
  · have hlb : lastBlk = Vector.zipWith (· ^^^ ·)
        (first 16 (M.toList.drop (16 * (n - 1))) (by
          have := hn_props.2.2.1 hfl; simp; omega))
        (Standards.Rfc4493.Generate_Subkey K).1 := by
      simp only [lastBlk, hflag_eq, hfl, ↓reduceDIte]
    rw [hlb]
    exact rfc4493_blocks_complete M
      (Standards.Rfc4493.Generate_Subkey K).1 (Standards.Rfc4493.Generate_Subkey K).2
      hn_props.1 (hn_props.2.2.1 hfl)
  · have hflF : flag = false := Bool.eq_false_iff.mpr hfl
    have hlb : lastBlk = Vector.zipWith (· ^^^ ·)
        (Standards.Rfc4493.padding (M.toList.drop (16 * (n - 1))) (by
          have := hn_props.2.2.2 hflF; simp; omega))
        (Standards.Rfc4493.Generate_Subkey K).2 := by
      simp only [lastBlk, hflag_eq, hflF, Bool.false_eq_true, ↓reduceDIte]
    rw [hlb]
    have hndvd : ¬(0 < len ∧ 16 ∣ len) := by
      rintro ⟨hpos, k, hk⟩
      have hn0_ne : n₀ ≠ 0 := by simp only [n₀, ceilDiv]; omega
      have hmod0 : len % 16 = 0 := by omega
      have : flag = true := by simp [flag, hn0_ne, hmod0]
      exact Bool.false_ne_true (hflF.symm.trans this)
    exact rfc4493_blocks_padded M
      (Standards.Rfc4493.Generate_Subkey K).1 (Standards.Rfc4493.Generate_Subkey K).2
      hn_props.1 hn_props.2.1 (hn_props.2.2.2 hflF) hndvd

/-- Single-block complete RFC 4493 `AES_CMAC` equals `E_K (M ⊕ dbl (E_K 0))` (RFC 4493 Fig. 2.3). -/
theorem rfc4493_aesCmac_singleBlock_eq_dbl (K M : Vector SByte 16) :
    Standards.Rfc4493.AES_CMAC K M =
      bytesBE (n := 16)
        (stdAes128BitVec K (bytesBEToBitVec M ^^^ XAES256GCM.dbl (stdAes128BitVec K 0#128))) := by
  have h1 := rfc4493_aesCmac_eq_sp80038b K M
  have hciph : stdAes128OnBits K = liftBitVecCipher (stdAes128BitVec K) :=
    onBits_eq_liftBitVecCipher (Standards.Rfc4493.AES_128 K)
  rw [hciph, ← toList_bytesToBitsVec, ← bitsMsb_bytesBEToBitVec M,
    sp80038b_cmac_singleBlock] at h1
  have h2 : bytesToBitsVec (Standards.Rfc4493.AES_CMAC K M) =
      bytesToBitsVec (bytesBE (n := 16)
        (stdAes128BitVec K (bytesBEToBitVec M ^^^ XAES256GCM.dbl (stdAes128BitVec K 0#128)))) := by
    rw [bytesToBitsVec_bytesBE]
    exact h1
  have h3 := congrArg bytesOfBitsMsb h2
  simpa only [bytesOfBitsMsb_bytesToBitsVec] using h3

/-- Full arbitrary-length byte-string RFC 4493 `AES_CMAC` equivalence with `Cslib.Crypto.cbcMacWord`
and `cmacRpfWord` for any agreeing AES-128 bit-word family. -/
theorem cbcMacWord_cmacRpfWord_eq_rfc4493_aesCmac
    (family : List Bool → List Bool → List Bool) (key : List Bool) (K : Vector SByte 16)
    (hF : ∀ x : Block 128, family key x.toList = (stdAes128OnBits K x).toList)
    {len : Nat} (M : Vector SByte len) :
    cbcMacWord family 128 key
        (cmacRpfWord 128
          (bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).1.toList ++
           bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).2.toList)
          (bitsOfBytesMsb M.toList)) =
      bitsOfBytesMsb (Standards.Rfc4493.AES_CMAC K M).toList := by
  have hciph : stdAes128OnBits K = liftBitVecCipher (stdAes128BitVec K) :=
    onBits_eq_liftBitVecCipher (Standards.Rfc4493.AES_128 K)
  have hsubk : Standards.Sp80038b.SUBK (stdAes128OnBits K) =
      (bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).1,
       bytesToBitsVec (Standards.Rfc4493.Generate_Subkey K).2) := by
    rw [hciph, subk_eq_dbl, rfc4493_generateSubkey_eq_dbl]
    simp [bytesToBitsVec_bytesBE]
  have h1 := cbcMacWord_cmacRpfWord_equiv family key (stdAes128OnBits K) hF
    (bitsOfBytesMsb M.toList)
  rw [hsubk, toList_bytesToBitsVec, toList_bytesToBitsVec, ← rfc4493_aesCmac_eq_sp80038b K M,
    toList_bytesToBitsVec] at h1
  exact h1

/-- Concrete instantiation of `cbcMacFamily` + `cmacRpfWord` directly on `stdAes128WordFamily`
against `Standards.Rfc4493.AES_CMAC` (all message lengths `len : Nat`). -/
theorem cbcMacFamily_stdAes128_eq_rfc4493_aesCmac (K : Vector SByte 16)
    {len : Nat} (M : Vector SByte len) :
    cbcMacFamily stdAes128WordFamily (bitsOfBytesMsb K.toList)
        (cmacRpfWord 128
          (bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).1.toList ++
           bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).2.toList)
          (bitsOfBytesMsb M.toList)) =
      bitsOfBytesMsb (Standards.Rfc4493.AES_CMAC K M).toList := by
  rw [cbcMacFamily, show (bitsOfBytesMsb K.toList).length = 128 by simp]
  refine cbcMacWord_cmacRpfWord_eq_rfc4493_aesCmac stdAes128WordFamily (bitsOfBytesMsb K.toList) K
    ?_ M
  intro x
  have hlenK : (bitsOfBytesMsb K.toList).length = 128 := by simp
  have hlenx : x.toList.length = 128 := by simp
  have hK : bytesOfBitsMsb (n := 16) ⟨(bitsOfBytesMsb K.toList).toArray, hlenK⟩ = K :=
    bytesOfBitsMsb_bitsOfBytesMsb K
  have hx : (⟨x.toList.toArray, hlenx⟩ : Vector Bool 128) = x := by
    apply Vector.toList_inj.1; simp
  simp only [stdAes128WordFamily, hlenK, hlenx, and_self, ↓reduceDIte, hK, hx, stdAes128OnBits,
    onBits, Standards.toList_first]
  exact (List.take_of_length_le (by simp)).symm

/-- Compositional AES-128-CMAC equivalence for `Cslib.Crypto.AES.aes128Encrypt` given any FIPS 197
AES-128 agreement witness `hAES128` (as proved in `SpecEquiv.Fips197AES`). -/
theorem cbcMacFamily_cslibAes128_eq_rfc4493_aesCmac_of_aes128
    (hAES128 : ∀ (k x : FixedBytes 16),
      fixedBytesToStdVec (AES.aes128Encrypt k x) =
        Standards.Fips197.AES_128 (fixedBytesToStdVec x) (fixedBytesToStdVec k))
    (K : Vector SByte 16) {len : Nat} (M : Vector SByte len) :
    cbcMacFamily cslibAes128WordFamily (bitsOfBytesMsb K.toList)
        (cmacRpfWord 128
          (bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).1.toList ++
           bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).2.toList)
          (bitsOfBytesMsb M.toList)) =
      bitsOfBytesMsb (Standards.Rfc4493.AES_CMAC K M).toList := by
  rw [cbcMacFamily, show (bitsOfBytesMsb K.toList).length = 128 by simp]
  refine cbcMacWord_cmacRpfWord_eq_rfc4493_aesCmac cslibAes128WordFamily (bitsOfBytesMsb K.toList) K
    ?_ M
  intro x
  have hK : fixedBytesToStdVec (bitsToFixedBytesBE 16 (bitsOfBytesMsb K.toList)) = K := by
    have hvec := fixedBytesToStdVec_bitsToFixedBytesBE (n := 16) (bytesToBitsVec K)
    rw [toList_bytesToBitsVec, bytesOfBitsMsb_bytesToBitsVec] at hvec
    exact hvec
  have hx : fixedBytesToStdVec (bitsToFixedBytesBE 16 x.toList) = bytesOfBitsMsb (n := 16) x :=
    fixedBytesToStdVec_bitsToFixedBytesBE (n := 16) x
  simp only [cslibAes128WordFamily, bytesToBitsBE_eq_bitsOfBytesMsb, ← toList_fixedBytesToStdVec,
    hAES128, hK, hx, stdAes128OnBits, Standards.Rfc4493.AES_128, onBits, Standards.toList_first]
  exact (List.take_of_length_le (by simp)).symm

/-- Truncated RFC 4493 MAC equivalence (RFC 4493 Section 2.1). -/
theorem rfc4493_truncate_eq_cbcMacFamily_take (K : Vector SByte 16) {len : Nat}
    (M : Vector SByte len) (t : Nat) (ht : t ≤ 128) :
    (Standards.Rfc4493.truncate t (Standards.Rfc4493.AES_CMAC K M) ht).toList =
      (cbcMacFamily stdAes128WordFamily (bitsOfBytesMsb K.toList)
        (cmacRpfWord 128
          (bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).1.toList ++
           bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).2.toList)
          (bitsOfBytesMsb M.toList))).take t := by
  rw [cbcMacFamily_stdAes128_eq_rfc4493_aesCmac]
  rfl

/-- RFC 4493 `Verify_MAC` equivalence with `cbcMacFamily stdAes128WordFamily`. -/
theorem rfc4493_verifyMac_iff (K : Vector SByte 16) {len : Nat} (M : Vector SByte len)
    (T' : Bytes) :
    Standards.Rfc4493.Verify_MAC K M T' = true ↔
      cbcMacFamily stdAes128WordFamily (bitsOfBytesMsb K.toList)
        (cmacRpfWord 128
          (bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).1.toList ++
           bitsOfBytesMsb (Standards.Rfc4493.Generate_Subkey K).2.toList)
          (bitsOfBytesMsb M.toList)) = bitsOfBytesMsb T' := by
  rw [cbcMacFamily_stdAes128_eq_rfc4493_aesCmac]
  simp only [Standards.Rfc4493.Verify_MAC, ite_eq_left_iff, Bool.false_eq_true, imp_false,
    Decidable.not_not]
  exact ⟨congrArg bitsOfBytesMsb, Standards.bitsOfBytesMsb_inj⟩

/-- RFC 4493 Section 2.1 and 2.4 tag-length policies for full 128-bit MACs. -/
theorem rfc4493_policies_128 :
    Standards.Rfc4493.PermittedMacLengths [128] ∧ Standards.Rfc4493.RecommendedLength 128 :=
  ⟨by simp [Standards.Rfc4493.PermittedMacLengths], by show 64 ≤ 128; omega⟩

/-! ## Section 4: NIST SP 800-108 Rev. 1 (Counter-Mode KDF) Equivalence -/

/-- 16-bit big-endian counter `[i]₂` (`r = 16`, MSB-first) matching XAES-256-GCM (`0x0001`,
`0x0002`) under NIST SP 800-108 Rev. 1 Section 4. -/
def xaesCounter : Standards.Sp800108.Counter :=
  { r := 16
    inj := fun _ _ h => Standards.bitsMsb_inj h }

/-- SP 800-108 Rev. 1 Section 4 field order for XAES-256-GCM: `[i]₂ ‖ Label ‖ 0x00 ‖ Context`
(omitting the optional `[L]₂` field since output length `L = 256` is fixed). -/
def xaesOrder : Standards.Sp800108.Order :=
  { fields := [.value, .counter, .Label, .separator, .Context] }

/-- Fixed input data for XAES-256-GCM subkey derivation on 96-bit nonce prefix `n₁`:
`Label = "X"` (`0x58`), `Context = n₁`, `L₂ = []`. -/
def xaesFixed (n₁ : BitVec 96) : Standards.Sp800108.Fixed :=
  { Label := (bitsMsb (0x58#8)).toList
    Context := (bitsMsb n₁).toList
    L₂ := [] }

/-- `XAES256GCM.m1Header` (`0x00015800#32`) matches `[1]₁₆ ‖ 'X' ‖ 0x00`. -/
theorem m1Header_bits_eq :
    (bitsMsb XAES256GCM.m1Header).toList =
      (xaesCounter.binary 1).toList ++ (bitsMsb (0x58#8)).toList ++ (zeros 8).toList := by
  decide +kernel

/-- `XAES256GCM.m2Header` (`0x00025800#32`) matches `[2]₁₆ ‖ 'X' ‖ 0x00`. -/
theorem m2Header_bits_eq :
    (bitsMsb XAES256GCM.m2Header).toList =
      (xaesCounter.binary 2).toList ++ (bitsMsb (0x58#8)).toList ++ (zeros 8).toList := by
  decide +kernel

/-- `xaesOrder.input` and `Standards.Sp800108.printed.input` agree identically on `xaesFixed n₁`
because `L₂ = []`. -/
theorem xaesOrder_input_eq_printed (value counter : Bits) (n₁ : BitVec 96) :
    xaesOrder.input value counter (xaesFixed n₁) =
      Standards.Sp800108.printed.input value counter (xaesFixed n₁) := by
  simp [Standards.Sp800108.Order.input, xaesOrder, Standards.Sp800108.printed,
    Standards.Sp800108.Field.data, xaesFixed]

/-- `XAES256GCM.blockM1 n₁` matches the Iteration-1 SP 800-108r1 Counter-Mode PRF input block. -/
theorem blockM1_eq_sp800108_input (n₁ : BitVec 96) :
    (bitsMsb (XAES256GCM.blockM1 n₁)).toList =
      xaesOrder.input [] (xaesCounter.binary 1).toList (xaesFixed n₁) := by
  rw [XAES256GCM.blockM1, Standards.bitsMsb_append, Vector.toList_append, m1Header_bits_eq]
  simp [Standards.Sp800108.Order.input, xaesOrder, Standards.Sp800108.Field.data, xaesFixed,
    List.append_assoc]

/-- `XAES256GCM.blockM2 n₁` matches the Iteration-2 SP 800-108r1 Counter-Mode PRF input block. -/
theorem blockM2_eq_sp800108_input (n₁ : BitVec 96) :
    (bitsMsb (XAES256GCM.blockM2 n₁)).toList =
      xaesOrder.input [] (xaesCounter.binary 2).toList (xaesFixed n₁) := by
  rw [XAES256GCM.blockM2, Standards.bitsMsb_append, Vector.toList_append, m2Header_bits_eq]
  simp [Standards.Sp800108.Order.input, xaesOrder, Standards.Sp800108.Field.data, xaesFixed,
    List.append_assoc]

/-- `xaesFixed n₁` has fixed input length `112` bits (`8 + 8 + 96`), so with the 16-bit counter
the PRF input length is exactly `128` bits (one AES block). -/
@[simp] theorem length_xaesOrder_fixed (n₁ : BitVec 96) :
    (xaesOrder.fixed (xaesFixed n₁)).length = 112 := by
  simp [Standards.Sp800108.Order.fixed, Standards.Sp800108.Order.input, xaesOrder,
    Standards.Sp800108.Field.data, xaesFixed]

@[simp] theorem length_printed_fixed_xaes (n₁ : BitVec 96) :
    (Standards.Sp800108.printed.fixed (xaesFixed n₁)).length = 112 := by
  rw [Standards.Sp800108.Order.fixed, ← xaesOrder_input_eq_printed]
  exact length_xaesOrder_fixed n₁

private theorem toList_counterMode_for_two (F : Standards.Sp800108.Family)
    (o : Standards.Sp800108.Order) (c : Standards.Sp800108.Counter)
    (KIN : F.S) (D : Standards.Sp800108.Fixed) (h : c.r + (o.fixed D).length < F.max) :
    (Standards.Sp800108.CounterMode.for F o c KIN D h 2).toList =
      (F.PRF KIN (o.input [] (c.binary 1).toList D) (by simp; omega)).toList ++
      (F.PRF KIN (o.input [] (c.binary 2).toList D) (by simp; omega)).toList := by
  have h0 : (#v[] : Vector Bool 0).toList = [] := rfl
  simp only [Standards.Sp800108.CounterMode.for, Vector.toList_append, h0, List.nil_append]

private theorem counterMode_KDF_two {F : Standards.Sp800108.Family}
    {o : Standards.Sp800108.Order} {c : Standards.Sp800108.Counter}
    {KIN : F.S} {D : Standards.Sp800108.Fixed} {L : Nat}
    (h : c.r + (o.fixed D).length < F.max)
    (hn : ceilDiv L F.h = 2) (hb : ¬ (2 > 2 ^ c.r - 1)) (hL : L = F.h + F.h) :
    (Standards.Sp800108.CounterMode.KDF F o c KIN D L h).map Vector.toList =
      some ((F.PRF KIN (o.input [] (c.binary 1).toList D) (by simp; omega)).toList ++
            (F.PRF KIN (o.input [] (c.binary 2).toList D) (by simp; omega)).toList) := by
  unfold Standards.Sp800108.CounterMode.KDF
  dsimp only
  simp only [hn, hb, ↓reduceIte, Option.map_some, Option.some.injEq, Standards.toList_first]
  have hfor_eq : ∀ m : Nat, m = 2 →
      (Standards.Sp800108.CounterMode.for F o c KIN D h m).toList =
        (Standards.Sp800108.CounterMode.for F o c KIN D h 2).toList := by
    rintro m rfl; rfl
  rw [hfor_eq _ hn, toList_counterMode_for_two, List.take_of_length_le (by simp; omega)]

/-- **Main SP 800-108 Rev. 1 Counter-Mode KDF equivalence** (Sections 4 and 4.1): for every
256-bit-key, 128-bit-block cipher `E`, every `max > 128`, every key `k : BitVec 256`, and every
96-bit nonce prefix `n₁ : BitVec 96`, `Standards.Sp800108.CounterMode.KDF` with
`Standards.Sp800108.CMAC` derives exactly `XAES256GCM.xaesSubkey E k n₁`. -/
theorem xaesSubkey_eq_sp800108_counterMode
    (E : BitVec 256 → BitVec 128 → BitVec 128) (max : Nat) (hmax : 128 < max)
    (k : BitVec 256) (n₁ : BitVec 96) :
    Standards.Sp800108.CounterMode.KDF
        (Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
        xaesOrder xaesCounter (bitsMsb k) (xaesFixed n₁) 256
        (by simp [xaesCounter]; omega) =
      some (bitsMsb (XAES256GCM.xaesSubkey E k n₁)) := by
  have hbound : ¬ (2 > 2 ^ xaesCounter.r - 1) := by
    have : 2 ^ 16 = 65536 := by norm_num
    show ¬ (2 > 2 ^ 16 - 1)
    omega
  have hmap := counterMode_KDF_two
    (F := Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
    (o := xaesOrder) (c := xaesCounter) (KIN := bitsMsb k) (D := xaesFixed n₁) (L := 256)
    (by simp [xaesCounter]; omega) (by show ceilDiv 256 128 = 2; decide) hbound
    (by show 256 = 128 + 128; decide)
  have hlift : liftBitVecCipher256 E (bitsMsb k) = liftBitVecCipher (E k) := by
    funext X
    simp [liftBitVecCipher256, liftBitVecCipher]
  simp only [Standards.Sp800108.CMAC, hlift, ← blockM1_eq_sp800108_input n₁,
    ← blockM2_eq_sp800108_input n₁, sp80038b_cmac_singleBlock] at hmap
  cases hres : Standards.Sp800108.CounterMode.KDF
      (Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
      xaesOrder xaesCounter (bitsMsb k) (xaesFixed n₁) 256
      (by simp [xaesCounter]; omega) with
  | none => rw [hres] at hmap; cases hmap
  | some v =>
    rw [hres] at hmap
    apply congrArg some
    apply Vector.toList_inj.1
    have hv := Option.some.inj hmap
    simpa only [XAES256GCM.xaesSubkey, Standards.bitsMsb_append, Vector.toList_append] using hv

/-- Same SP 800-108r1 Counter-Mode KDF equivalence using the canonical `printed` field order
(with `L₂ = []`). -/
theorem xaesSubkey_eq_sp800108_printed
    (E : BitVec 256 → BitVec 128 → BitVec 128) (max : Nat) (hmax : 128 < max)
    (k : BitVec 256) (n₁ : BitVec 96) :
    Standards.Sp800108.CounterMode.KDF
        (Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
        Standards.Sp800108.printed xaesCounter (bitsMsb k) (xaesFixed n₁) 256
        (by simp [xaesCounter]; omega) =
      some (bitsMsb (XAES256GCM.xaesSubkey E k n₁)) := by
  have hbound : ¬ (2 > 2 ^ xaesCounter.r - 1) := by
    have : 2 ^ 16 = 65536 := by norm_num
    show ¬ (2 > 2 ^ 16 - 1)
    omega
  have hmap := counterMode_KDF_two
    (F := Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
    (o := Standards.Sp800108.printed) (c := xaesCounter) (KIN := bitsMsb k) (D := xaesFixed n₁)
    (L := 256) (by simp [xaesCounter]; omega) (by show ceilDiv 256 128 = 2; decide) hbound
    (by show 256 = 128 + 128; decide)
  have hlift : liftBitVecCipher256 E (bitsMsb k) = liftBitVecCipher (E k) := by
    funext X
    simp [liftBitVecCipher256, liftBitVecCipher]
  simp only [Standards.Sp800108.CMAC, hlift, ← xaesOrder_input_eq_printed,
    ← blockM1_eq_sp800108_input n₁, ← blockM2_eq_sp800108_input n₁,
    sp80038b_cmac_singleBlock] at hmap
  cases hres : Standards.Sp800108.CounterMode.KDF
      (Standards.Sp800108.CMAC (liftBitVecCipher256 E) max)
      Standards.Sp800108.printed xaesCounter (bitsMsb k) (xaesFixed n₁) 256
      (by simp [xaesCounter]; omega) with
  | none => rw [hres] at hmap; cases hmap
  | some v =>
    rw [hres] at hmap
    apply congrArg some
    apply Vector.toList_inj.1
    have hv := Option.some.inj hmap
    simpa only [XAES256GCM.xaesSubkey, Standards.bitsMsb_append, Vector.toList_append] using hv

/-- Concrete AES-256 instantiation: `XAES256GCM.xaesSubkey stdAes256BitVec` equals
`Standards.Sp800108.CounterMode.KDF` with `Standards.Sp800108.CMAC stdAes256OnBits`. -/
theorem xaesSubkey_stdAes256_eq_sp800108 (max : Nat) (hmax : 128 < max)
    (k : BitVec 256) (n₁ : BitVec 96) :
    Standards.Sp800108.CounterMode.KDF
        (Standards.Sp800108.CMAC stdAes256OnBits max)
        xaesOrder xaesCounter (bitsMsb k) (xaesFixed n₁) 256
        (by simp [xaesCounter]; omega) =
      some (bitsMsb (XAES256GCM.xaesSubkey stdAes256BitVec k n₁)) := by
  rw [stdAes256OnBits_eq_liftBitVecCipher256]
  exact xaesSubkey_eq_sp800108_counterMode stdAes256BitVec max hmax k n₁

/-- Compositional AES-256 instantiation for `Cslib.Crypto.AES.aes256Encrypt` given any FIPS 197
AES-256 agreement witness `hAES256` (as proved in `SpecEquiv.Fips197AES`). -/
theorem xaesSubkey_cslibAes256_eq_sp800108_of_aes256
    (hAES256 : ∀ (k : FixedBytes 32) (x : FixedBytes 16),
      fixedBytesToStdVec (AES.aes256Encrypt k x) =
        Standards.Fips197.AES_256 (fixedBytesToStdVec x) (fixedBytesToStdVec k))
    (max : Nat) (hmax : 128 < max) (k : BitVec 256) (n₁ : BitVec 96) :
    Standards.Sp800108.CounterMode.KDF
        (Standards.Sp800108.CMAC stdAes256OnBits max)
        xaesOrder xaesCounter (bitsMsb k) (xaesFixed n₁) 256
        (by simp [xaesCounter]; omega) =
      some (bitsMsb (XAES256GCM.xaesSubkey cslibAes256BitVec k n₁)) := by
  have heq : cslibAes256BitVec = stdAes256BitVec :=
    funext fun k' => funext fun x' => cslibAes256BitVec_eq_stdAes256BitVec hAES256 k' x'
  rw [heq]
  exact xaesSubkey_stdAes256_eq_sp800108 max hmax k n₁

/-- SP 800-108r1 Section 6.5 (`PermittedExecutions`): distinct 96-bit nonce prefixes yield
distinct assembled fixed input data under `xaesOrder`. -/
theorem xaes_permittedExecutions_of_nodup (ns : List (BitVec 96)) (hnd : ns.Nodup) :
    Standards.Sp800108.PermittedExecutions xaesOrder (ns.map xaesFixed) := by
  unfold Standards.Sp800108.PermittedExecutions
  rw [List.map_map]
  refine hnd.map fun a b hab => ?_
  simp only [Function.comp_apply, Standards.Sp800108.Order.fixed, Standards.Sp800108.Order.input,
    xaesOrder, Standards.Sp800108.Field.data, xaesFixed, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil] at hab
  have hctx := List.append_cancel_left (List.append_cancel_left hab)
  exact Standards.bitsMsb_inj (Vector.toList_inj.1 hctx)

/-- SP 800-108r1 Sections 6.2, 6.3, and 6.6 conformance for XAES-256-GCM subkey derivation. -/
theorem xaes_sp800108_security_policies (identities : List Bits) :
    Standards.Sp800108.RecommendedKeyLength 256 256 ∧
    Standards.Sp800108.PermittedSegments 256 [(0, 256)] ∧
    Standards.Sp800108.RecommendedOrder xaesOrder identities := by
  refine ⟨le_rfl, ⟨by simp, by simp⟩, fun _ => by simp [xaesOrder]⟩

/-! ## Section 5: Non-Vacuity Concrete Witnesses -/

/-- Non-vacuity witness 1: `dbl` vs SP 800-38B and RFC 4493 on both C2SP XAES-256-GCM test-vector
`L` values (`MSB₁(L) = 0` and `MSB₁(L) = 1`), plus `SUBK` distinctness (`K1 ≠ K2`) vs single-mask
collision on `[]` and `1 ‖ 0¹²⁷`. -/
example :
    let L0 : BitVec 128 := 0x7298caa565031eadc6ce23d23ea66378#128
    let L1 : BitVec 128 := 0x91c08762876dccf9ba204a33768fa5fe#128
    bitsMsb (XAES256GCM.dbl L0) =
      (if MSB 1 (bitsMsb L0).toList (by simp) = #v[false] then
        Standards.Sp80038b.shiftLeft (bitsMsb L0)
       else
        Vector.zipWith (· ^^ ·) (Standards.Sp80038b.shiftLeft (bitsMsb L0))
          (Standards.Sp80038b.R 128)) ∧
    bitsMsb (XAES256GCM.dbl L1) =
      (if MSB 1 (bitsMsb L1).toList (by simp) = #v[false] then
        Standards.Sp80038b.shiftLeft (bitsMsb L1)
       else
        Vector.zipWith (· ^^ ·) (Standards.Sp80038b.shiftLeft (bitsMsb L1))
          (Standards.Sp80038b.R 128)) ∧
    bytesBE (n := 16) (XAES256GCM.dbl L0) =
      (if Standards.Rfc4493.MSB (bytesBE (n := 16) L0) = false then
        Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L0)
       else
        Vector.zipWith (· ^^^ ·) (Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L0))
          Standards.Rfc4493.const_Rb) ∧
    bytesBE (n := 16) (XAES256GCM.dbl L1) =
      (if Standards.Rfc4493.MSB (bytesBE (n := 16) L1) = false then
        Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L1)
       else
        Vector.zipWith (· ^^^ ·) (Standards.Rfc4493.shiftLeft (bytesBE (n := 16) L1))
          Standards.Rfc4493.const_Rb) ∧
    (Standards.Sp80038b.SUBK (liftBitVecCipher (fun x => x ^^^ L0))).1 ≠
      (Standards.Sp80038b.SUBK (liftBitVecCipher (fun x => x ^^^ L0))).2 ∧
    cmacSingleMaskWord 128 (List.replicate 128 false) [] =
      cmacSingleMaskWord 128 (List.replicate 128 false) (true :: List.replicate 127 false) := by
  refine ⟨bitsMsb_dbl_eq_sp80038b_step _, bitsMsb_dbl_eq_sp80038b_step _,
    bytesBE_dbl_eq_rfc4493_step _, bytesBE_dbl_eq_rfc4493_step _,
    subk_fst_ne_snd_of_ne_zero _ (by decide),
    cmacSingleMaskWord_nil_eq_onePad (by decide) (by simp)⟩

/-- Non-vacuity witness 2: `pad10star 128` vs `Standards.Rfc4493.padding` on empty and 3-byte
inputs, and full `cbcMacWord` + `cmacRpfWord` vs `Standards.Sp80038b.CMAC` on both `b = 64` and
`b = 128` across empty, partial, single-block, and multi-block messages. -/
example :
    Cslib.BitString.pad10star 128 (bitsOfBytesMsb []) =
      bitsOfBytesMsb (Standards.Rfc4493.padding [] (by decide)).toList ∧
    Cslib.BitString.pad10star 128 (bitsOfBytesMsb [0x6b#8, 0xc1#8, 0xbe#8]) =
      bitsOfBytesMsb (Standards.Rfc4493.padding [0x6b#8, 0xc1#8, 0xbe#8] (by decide)).toList ∧
    cbcMacWord (fun _ x => x) 64 []
        (cmacRpfWord 64
          ((Standards.Sp80038b.SUBK (b := 64) id).1.toList ++
           (Standards.Sp80038b.SUBK (b := 64) id).2.toList)
          [true, false, true]) =
      (Standards.Sp80038b.CMAC (b := 64) id [true, false, true] 64).toList ∧
    cbcMacWord (fun _ x => x) 128 []
        (cmacRpfWord 128
          ((Standards.Sp80038b.SUBK (b := 128) id).1.toList ++
           (Standards.Sp80038b.SUBK (b := 128) id).2.toList)
          (List.replicate 256 true)) =
      (Standards.Sp80038b.CMAC (b := 128) id (List.replicate 256 true) 128).toList := by
  exact ⟨pad10star_eq_rfc4493_padding [] (by decide),
    pad10star_eq_rfc4493_padding [0x6b#8, 0xc1#8, 0xbe#8] (by decide),
    cbcMacWord_cmacRpfWord_equiv (b := 64) (fun _ x => x) [] id (fun _ => rfl) [true, false, true],
    cbcMacWord_cmacRpfWord_equiv (b := 128) (fun _ x => x) [] id (fun _ => rfl)
      (List.replicate 256 true)⟩

/-- Non-vacuity witness 3: SP 800-108r1 Counter-Mode KDF equivalence and `PermittedExecutions` on
concrete keys, the C2SP XAES-256-GCM test-vector nonce prefix, and `Standards.Fips197.AES_256`. -/
example :
    let n₁ : BitVec 96 := 0x4142434445464748494a4b4c#96
    let k : BitVec 256 := 0x0101010101010101010101010101010101010101010101010101010101010101#256
    Standards.Sp800108.CounterMode.KDF
        (Standards.Sp800108.CMAC stdAes256OnBits 256)
        xaesOrder xaesCounter (bitsMsb k) (xaesFixed n₁) 256
        (by simp [xaesCounter]) =
      some (bitsMsb (XAES256GCM.xaesSubkey stdAes256BitVec k n₁)) ∧
    Standards.Sp800108.PermittedExecutions xaesOrder
      ([n₁, n₁ ^^^ 1#96].map xaesFixed) := by
  exact ⟨xaesSubkey_stdAes256_eq_sp800108 256 (by decide) _ _,
    xaes_permittedExecutions_of_nodup _ (by decide)⟩

end SpecEquiv.Sp80038bRfc4493Sp800108Cmac
