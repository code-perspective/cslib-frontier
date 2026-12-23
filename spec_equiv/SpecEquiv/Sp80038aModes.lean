import CslibFrontier.Crypto.Computational.Encryption.CBCMode
import CslibFrontier.Crypto.Computational.Encryption.CTRMode
import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
import CslibFrontier.Crypto.Primitives.BlockCipher.ECB
import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
import CslibFrontier.Foundations.Data.BitString.Binary
import SpecEquiv.Basic
import Standards.Modes.Lemmas
import Standards.Sp80038a
import Standards.Sp80038a.Lemmas
import Standards.Sp80038a.Requirements

/-!
# Equivalence Proofs for SP 800-38A Block Cipher Modes (ECB, CBC, CFB, OFB, CTR)

Parameterized equivalence proofs comparing the block cipher mode specifications in
`CslibFrontier` (`ECB.lean`, `Modes.lean`, `CBCMode.lean`, `CTRMode.lean`, `NonceCTR.lean`)
against `Standards.Sp80038a` (NIST SP 800-38A, December 2001) over an arbitrary block cipher
`CIPH_K` (and inverse `CIPH_K_inv`).

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).

## Coverage

1. **Block and full-block sequence bridges**: index-preserving (`bitStringToStdBlock`) and
   bit-reversing (`bitStringToStdBlockRev`) XOR-preserving bijections between
   `Cslib.BitString b` and `Standards.Sp80038a.Block b`, plus the bijection between
   `Vector (Block b) n` and `Standards.Sp80038a.Blocks b n b` for `1 <= n` and `1 <= b`.
2. **ECB mode (Section 6.1)**: `Cslib.Crypto.Cipher.ecb` vs `Standards.Sp80038a.ECB_Encryption`
   and `ECB_Decryption`.
3. **CBC mode (Section 6.2)**: `cbcEncryptBlocks`, `cbcDecryptBlocks`, `cbcBlockDecrypt`, and
   `cbcChainQueries` vs `Standards.Sp80038a.CBC_Encryption` and `CBC_Decryption`.
4. **CFB mode (Section 6.3, full-block `s = b`)**: `cfbEncryptBlocks`, `cfbDecryptBlocks`, and
   `cfbBlockDecrypt` vs `Standards.Sp80038a.CFB_Encryption` and `CFB_Decryption`.
5. **OFB mode (Section 6.4, full-block `u = b`)**: `ofbChain`, `ofbEncryptBlocks`,
   `ofbDecryptBlocks`, and `maskBlockDecrypt (ofbBlockMask ...)` vs
   `Standards.Sp80038a.OFB_Encryption` and `OFB_Decryption`.
6. **CTR mode (Section 6.5 and Appendix B)**:
   - General `ctrEncryptBlocks`, `ctrDecryptBlocks`, `ctrMaskQueriesFrom`, and
     `maskBlockDecrypt (ctrBlockMask ...)` vs `Standards.Sp80038a.CTR_Encryption` and
     `CTR_Decryption` (full blocks `u = b`).
   - `ctrModCounter` (`CTRMode.lean`) vs `Standards.Sp80038a.counters Standards.Sp80038a.increment`
     under bit-reversing block isomorphism, plus `PermittedIncrementing` in index-preserving order
     and an explicit endianness design-difference witness.
   - `nonceStreamCipher` and `nonceCTRCipher` (`NonceCTR.lean`) vs
     `Standards.Sp80038a.CTR_Encryption` and `CTR_Decryption` on arbitrary non-empty bit strings
     (including partial final blocks `1 <= u <= b`), plus alignment of `nonceCTRCounter` with
     `incrementLSB`, `nonceCounters`, and `PermittedCounters`.
7. **Non-vacuity witnesses**: concrete permutations and inputs exercising every main theorem.
-/

namespace SpecEquiv.Sp80038aModes

open Standards
open Standards.Sp80038a
open scoped Standards
open scoped Standards.Sp80038a

/-! ## 1. Block and Full-Block Sequence Bridges -/

/-- Index-preserving conversion from `Cslib.BitString b` to `Standards.Sp80038a.Block b`. -/
def bitStringToStdBlock {b : Nat} (x : Cslib.BitString b) : Block b :=
  Vector.ofFn x

/-- Index-preserving conversion from `Standards.Sp80038a.Block b` to `Cslib.BitString b`. -/
def stdBlockToBitString {b : Nat} (v : Block b) : Cslib.BitString b :=
  fun i => v[i]

/-- Bit-reversing conversion from `Cslib.BitString b` (LSB-first under `BitString.equivFin`) to
`Standards.Sp80038a.Block b` (MSB-first under SP 800-38A Section 4.1 / 5.4 / B.1). -/
def bitStringToStdBlockRev {b : Nat} (x : Cslib.BitString b) : Block b :=
  Vector.ofFn fun i => x i.rev

/-- Inverse of `bitStringToStdBlockRev`. -/
def stdBlockToBitStringRev {b : Nat} (v : Block b) : Cslib.BitString b :=
  fun i => v[i.rev]

@[simp] theorem getElem_bitStringToStdBlock {b : Nat} (x : Cslib.BitString b)
    (i : Nat) (hi : i < b) :
    (bitStringToStdBlock x)[i] = x ⟨i, hi⟩ := by
  simp [bitStringToStdBlock]

@[simp] theorem stdBlockToBitString_apply {b : Nat} (v : Block b) (i : Fin b) :
    stdBlockToBitString v i = v[i] := rfl

@[simp] theorem stdBlockToBitString_bitStringToStdBlock {b : Nat} (x : Cslib.BitString b) :
    stdBlockToBitString (bitStringToStdBlock x) = x := by
  funext i
  simp [stdBlockToBitString, bitStringToStdBlock]

@[simp] theorem bitStringToStdBlock_stdBlockToBitString {b : Nat} (v : Block b) :
    bitStringToStdBlock (stdBlockToBitString v) = v := by
  ext i hi
  simp [bitStringToStdBlock, stdBlockToBitString]

theorem bitStringToStdBlock_injective {b : Nat} :
    Function.Injective (bitStringToStdBlock (b := b)) :=
  Function.LeftInverse.injective stdBlockToBitString_bitStringToStdBlock

theorem stdBlockToBitString_injective {b : Nat} :
    Function.Injective (stdBlockToBitString (b := b)) :=
  Function.LeftInverse.injective bitStringToStdBlock_stdBlockToBitString

@[simp] theorem bitStringToStdBlock_zero {b : Nat} :
    bitStringToStdBlock (0 : Cslib.BitString b) = zeros b := by
  ext i hi
  simp [bitStringToStdBlock]

@[simp] theorem bitStringToStdBlock_add {b : Nat} (x y : Cslib.BitString b) :
    bitStringToStdBlock (x + y) = bitStringToStdBlock x ^^^ bitStringToStdBlock y := by
  ext i hi
  simp [bitStringToStdBlock, Standards.getElem_xor]
  rfl

@[simp] theorem stdBlockToBitString_xor {b : Nat} (x y : Block b) :
    stdBlockToBitString (x ^^^ y) = stdBlockToBitString x + stdBlockToBitString y := by
  funext i
  change (x ^^^ y)[i.val] = (x[i.val] ^^ y[i.val])
  simp [Standards.getElem_xor]

@[simp] theorem getElem_bitStringToStdBlockRev {b : Nat} (x : Cslib.BitString b)
    (i : Nat) (hi : i < b) :
    (bitStringToStdBlockRev x)[i] = x ⟨b - 1 - i, by omega⟩ := by
  simp only [bitStringToStdBlockRev, Vector.getElem_ofFn, Fin.rev]
  congr 1
  apply Fin.ext
  dsimp only
  omega

@[simp] theorem stdBlockToBitStringRev_apply {b : Nat} (v : Block b) (i : Fin b) :
    stdBlockToBitStringRev v i = v[i.rev] := rfl

@[simp] theorem stdBlockToBitStringRev_bitStringToStdBlockRev {b : Nat} (x : Cslib.BitString b) :
    stdBlockToBitStringRev (bitStringToStdBlockRev x) = x := by
  funext i
  simp only [stdBlockToBitStringRev, Fin.getElem_fin, getElem_bitStringToStdBlockRev]
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

@[simp] theorem bitStringToStdBlockRev_stdBlockToBitStringRev {b : Nat} (v : Block b) :
    bitStringToStdBlockRev (stdBlockToBitStringRev v) = v := by
  ext i hi
  simp [bitStringToStdBlockRev, stdBlockToBitStringRev, Fin.rev]
  congr 1
  omega

theorem bitStringToStdBlockRev_injective {b : Nat} :
    Function.Injective (bitStringToStdBlockRev (b := b)) :=
  Function.LeftInverse.injective stdBlockToBitStringRev_bitStringToStdBlockRev

theorem stdBlockToBitStringRev_injective {b : Nat} :
    Function.Injective (stdBlockToBitStringRev (b := b)) :=
  Function.LeftInverse.injective bitStringToStdBlockRev_stdBlockToBitStringRev

@[simp] theorem bitStringToStdBlockRev_zero {b : Nat} :
    bitStringToStdBlockRev (0 : Cslib.BitString b) = zeros b := by
  ext i hi
  simp [bitStringToStdBlockRev]

@[simp] theorem bitStringToStdBlockRev_add {b : Nat} (x y : Cslib.BitString b) :
    bitStringToStdBlockRev (x + y) = bitStringToStdBlockRev x ^^^ bitStringToStdBlockRev y := by
  ext i hi
  simp [bitStringToStdBlockRev, Standards.getElem_xor]
  rfl

theorem toList_bitStringToStdBlockRev {b : Nat} (x : Cslib.BitString b) :
    (bitStringToStdBlockRev x).toList = (List.ofFn x).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Vector.getElem_toList, getElem_bitStringToStdBlockRev, List.getElem_reverse,
    List.length_ofFn, List.getElem_ofFn]

/-- `bitStringToStdBlockRev` aligns `Cslib.BitString.equivFin` (LSB-first) with SP 800-38A's
big-endian `Standards.int` (MSB-first). -/
@[simp] theorem int_bitStringToStdBlockRev {b : Nat} (x : Cslib.BitString b) :
    Standards.int (bitStringToStdBlockRev x) = (Cslib.BitString.equivFin b x).val := by
  rw [Standards.int, toList_bitStringToStdBlockRev, ← SpecEquiv.binaryValue_eq_natOfBitsMsb,
    Cslib.BitString.binaryValue_reverse_ofFn]

/-- Under `bitStringToStdBlockRev`, `(BitString.equivFin b).symm k` is exact SP 800-38A
`Standards.binary k.val b k.isLt`. -/
theorem bitStringToStdBlockRev_equivFin_symm {b : Nat} (k : Fin (2 ^ b)) :
    bitStringToStdBlockRev ((Cslib.BitString.equivFin b).symm k) =
      Standards.binary k.val b k.isLt := by
  apply Standards.Sp80038a.int_injective
  rw [int_bitStringToStdBlockRev, Equiv.apply_symm_apply, Standards.int_binary]

/-- View `n` complete `b`-bit blocks (`1 <= n`, `1 <= b`) as `Standards.Sp80038a.Blocks b n b`. -/
def toFullBlocks {b n : Nat} (P : Vector (Block b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    Blocks b n b where
  complete := Vector.ofFn fun i : Fin (n - 1) => P[i.val]'(by omega)
  last := P[n - 1]'(by omega)
  sizes := ⟨hn, hb, le_rfl⟩

/-- View `Standards.Sp80038a.Blocks b n b` as a `Vector (Block b) n`. -/
def ofFullBlocks {b n : Nat} (X : Blocks b n b) : Vector (Block b) n :=
  (X.complete.push X.last).cast (by have := X.sizes.1; omega)

@[simp] theorem getElem_ofFullBlocks {b n : Nat} (X : Blocks b n b) (i : Nat) (hi : i < n) :
    (ofFullBlocks X)[i] =
      if h : i < n - 1 then X.complete[i]'h else X.last := by
  simp only [ofFullBlocks, Vector.getElem_cast, Vector.getElem_push]

@[simp] theorem ofFullBlocks_toFullBlocks {b n : Nat} (P : Vector (Block b) n)
    (hn : 1 ≤ n) (hb : 1 ≤ b) :
    ofFullBlocks (toFullBlocks P hn hb) = P := by
  ext i hi : 1
  simp only [getElem_ofFullBlocks, toFullBlocks, Vector.getElem_ofFn]
  split
  · rfl
  · congr 1; omega

@[simp] theorem toFullBlocks_ofFullBlocks {b n : Nat} (X : Blocks b n b) :
    toFullBlocks (ofFullBlocks X) X.sizes.1 X.sizes.2.1 = X := by
  rcases X with ⟨comp, last, sizes⟩
  simp only [toFullBlocks, Blocks.mk.injEq]
  constructor
  · ext i hi : 1
    simp
  · simp

theorem toBits_toFullBlocks {b n : Nat} (P : Vector (Block b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (toFullBlocks P hn hb).toBits.toList = P.flatten.toList := by
  have hmul : (n - 1) * b + b = n * b := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  apply List.ext_getElem (by simp [Blocks.toBits, hmul])
  intro i hi _
  simp only [Blocks.toBits, Vector.toList_append, List.getElem_append, Vector.length_toList,
    Vector.getElem_toList, Vector.getElem_flatten, toFullBlocks]
  split
  next hlt =>
    have hdiv : i / b < n - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
    simp
  next hge =>
    have hdiv : i / b = n - 1 := by
      have h1 : n - 1 ≤ i / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have h2 : i / b < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simp at hi; omega)
      omega
    have hmod : i % b = i - (n - 1) * b := by
      have := Nat.div_add_mod i b
      rw [hdiv, Nat.mul_comm] at this
      omega
    simp [hdiv, hmod]

private theorem toList_vector_flatten {α : Type} {b n : Nat} (V : Vector (Vector α b) n) :
    V.flatten.toList = V.toList.flatMap Vector.toList := by
  have hlen : (V.toList.flatMap Vector.toList).length = n * b := by
    simp [List.length_flatMap]
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  have hb : 0 < b := by
    cases b with
    | zero => simp at hi
    | succ b' => exact Nat.succ_pos b'
  have hi' : i < n * b := by simpa using hi
  have hdiv : i / b < n := (Nat.div_lt_iff_lt_mul hb).2 hi'
  have hmod : i % b < b := Nat.mod_lt i hb
  rw [Vector.getElem_toList, Vector.getElem_flatten]
  have hlist : ∀ (l : List (Vector α b)) (k : Nat) (hk : k < (l.flatMap Vector.toList).length),
      (l.flatMap Vector.toList)[k]'hk =
        (l[k / b]'(by
          have hl : (l.flatMap Vector.toList).length = l.length * b := by simp [List.length_flatMap]
          exact (Nat.div_lt_iff_lt_mul hb).2 (hl ▸ hk)))[k % b]'(Nat.mod_lt k hb) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons v vs ih =>
      intro k hk
      simp only [List.flatMap_cons]
      rw [List.getElem_append]
      split
      next hlt =>
        have hklt : k < b := by simpa using hlt
        simp [Nat.div_eq_of_lt hklt, Nat.mod_eq_of_lt hklt]
      next hge =>
        have hkge : b ≤ k := by simpa using hge
        have hrec := ih (k - b) (by simp at hk ⊢; omega)
        have hd : k / b = (k - b) / b + 1 := by
          rw [Nat.div_eq_sub_div hb hkge]
        have hm : k % b = (k - b) % b := by
          rw [Nat.mod_eq_sub_mod hkge]
        simp only [Vector.length_toList, hrec, hd, hm, List.getElem_cons_succ]
  simpa [Vector.getElem_toList] using (hlist V.toList i (by simpa [hlen] using hi')).symm

/-! ## 2. ECB Mode Equivalence (SP 800-38A Section 6.1) -/

/-- Parameterized ECB encryption equivalence (`Cslib.Crypto.Cipher.ecb` vs
`Standards.Sp80038a.ECB_Encryption`, SP 800-38A Section 6.1) for an arbitrary block type `D`
and block representation map `toBlock : D → Block b`. -/
theorem ecb_encrypt_equiv {Key D : Type} {b n : Nat}
    (E : Key → Equiv.Perm D) (toBlock : D → Block b) (CIPH_K : Block b → Block b)
    (k : Key) (hE : ∀ x, toBlock (E k x) = CIPH_K (toBlock x))
    (P : Vector D n) (hn : 1 ≤ n) :
    (List.map toBlock) <$> ((Cslib.Crypto.Cipher.ecb E).encrypt k P.toList) =
      pure (ECB_Encryption CIPH_K (P.map toBlock) hn).toList := by
  simp only [Cslib.Crypto.Cipher.ecb, map_pure]
  congr 1
  apply List.ext_getElem (by simp [ECB_Encryption, Sp80038a.sequence])
  intro i hi _
  simp [ECB_Encryption, Sp80038a.sequence, term, hE]

/-- Parameterized ECB decryption equivalence (`Cslib.Crypto.Cipher.ecb` vs
`Standards.Sp80038a.ECB_Decryption`, SP 800-38A Section 6.1). -/
theorem ecb_decrypt_equiv {Key D : Type} {b n : Nat}
    (E : Key → Equiv.Perm D) (toBlock : D → Block b) (CIPH_K_inv : Block b → Block b)
    (k : Key) (hEinv : ∀ x, toBlock ((E k).symm x) = CIPH_K_inv (toBlock x))
    (C : Vector D n) (hn : 1 ≤ n) :
    ((Cslib.Crypto.Cipher.ecb E).decrypt k C.toList).map (List.map toBlock) =
      some (ECB_Decryption CIPH_K_inv (C.map toBlock) hn).toList := by
  simp only [Cslib.Crypto.Cipher.ecb, Option.map_some]
  congr 1
  apply List.ext_getElem (by simp [ECB_Decryption, Sp80038a.sequence])
  intro i hi _
  simp [ECB_Decryption, Sp80038a.sequence, term, hEinv]

/-- Direct ECB encryption equivalence when `Cipher.ecb` is instantiated on `D = Block b`. -/
theorem ecb_encrypt_block_equiv {Key : Type} {b n : Nat}
    (E : Key → Equiv.Perm (Block b)) (k : Key) (P : Vector (Block b) n) (hn : 1 ≤ n) :
    (Cslib.Crypto.Cipher.ecb E).encrypt k P.toList =
      pure (ECB_Encryption (E k) P hn).toList := by
  have h := ecb_encrypt_equiv E id (E k) k (fun _ => rfl) P hn
  simpa using h

/-- Direct ECB decryption equivalence when `Cipher.ecb` is instantiated on `D = Block b`. -/
theorem ecb_decrypt_block_equiv {Key : Type} {b n : Nat}
    (E : Key → Equiv.Perm (Block b)) (k : Key) (C : Vector (Block b) n) (hn : 1 ≤ n) :
    (Cslib.Crypto.Cipher.ecb E).decrypt k C.toList =
      some (ECB_Decryption (E k).symm C hn).toList := by
  have h := ecb_decrypt_equiv E id (E k).symm k (fun _ => rfl) C hn
  simpa using h

/-! ## 3. CBC Mode Equivalence (SP 800-38A Section 6.2) -/

private theorem cbcEncryptBlocks_getElem_rec {b : Nat}
    (f : Cslib.BitString b → Cslib.BitString b) (iv : Cslib.BitString b)
    (ms : List (Cslib.BitString b)) :
    ∀ i (hi : i < ms.length),
      (Cslib.Crypto.cbcEncryptBlocks f iv ms)[i]'(by simpa using hi) =
        f ((if i = 0 then iv
            else (Cslib.Crypto.cbcEncryptBlocks f iv ms)[i - 1]'(by simp; omega)) + ms[i]) := by
  induction ms generalizing iv with
  | nil => intro i hi; simp at hi
  | cons m ms ih =>
    rintro (_ | i) hi
    · simp [Cslib.Crypto.cbcEncryptBlocks]
    · simp only [Cslib.Crypto.cbcEncryptBlocks_cons, List.getElem_cons_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (f (iv + m)) i (by simpa using hi)]
      cases i with
      | zero => simp
      | succ i => simp

private theorem cbcDecryptBlocks_getElem_rec {b : Nat}
    (fInv : Cslib.BitString b → Cslib.BitString b) (iv : Cslib.BitString b)
    (cs : List (Cslib.BitString b)) :
    ∀ i (hi : i < cs.length),
      (Cslib.Crypto.cbcDecryptBlocks fInv iv cs)[i]'(by simpa using hi) =
        (if i = 0 then iv else cs[i - 1]'(by omega)) + fInv cs[i] := by
  induction cs generalizing iv with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
    rintro (_ | i) hi
    · simp [Cslib.Crypto.cbcDecryptBlocks]
    · simp only [Cslib.Crypto.cbcDecryptBlocks_cons, List.getElem_cons_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih c i (by simpa using hi)]
      cases i with
      | zero => simp
      | succ i => simp

/-- Parameterized CBC encryption equivalence (`Cslib.Crypto.cbcEncryptBlocks` vs
`Standards.Sp80038a.CBC_Encryption`, SP 800-38A Section 6.2) under any XOR-preserving block map
`φ : BitString b → Block b` (including both `bitStringToStdBlock` and `bitStringToStdBlockRev`). -/
theorem cbcEncryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) :
    (Cslib.Crypto.cbcEncryptBlocks f iv P.toList).map φ =
      (CBC_Encryption CIPH_K (φ iv) (P.map φ) hn).toList := by
  let lhs : Vector (Block b) n :=
    ⟨((Cslib.Crypto.cbcEncryptBlocks f iv P.toList).map φ).toArray, by simp⟩
  have hvec : lhs = CBC_Encryption CIPH_K (φ iv) (P.map φ) hn := by
    apply term_induction
    intro j hj ih
    rw [term_CBC_Encryption]
    have hrec := cbcEncryptBlocks_getElem_rec f iv P.toList (j - 1) (by simp; omega)
    have hlhs : term lhs j hj = φ ((Cslib.Crypto.cbcEncryptBlocks f iv P.toList)[j - 1]'(by simp; omega)) := by
      simp [lhs, term]
    rw [hlhs, hrec, hE, hxor, Sp80038a.xor_comm]
    congr 1
    simp only [previous]
    by_cases hj1 : j = 1
    · subst hj1
      simp [term]
    · have hne : j - 1 ≠ 0 := by omega
      simp only [hj1, hne, ↓reduceDIte, ↓reduceIte]
      have hprev := ih (j - 1) (by omega) (by omega)
      have hprev' : term lhs (j - 1) (by omega) =
          φ ((Cslib.Crypto.cbcEncryptBlocks f iv P.toList)[j - 1 - 1]'(by simp; omega)) := by
        simp [lhs, term]
      rw [← hprev, hprev']
      simp [term]
  simpa [lhs] using congrArg Vector.toList hvec

/-- Parameterized CBC decryption equivalence (`Cslib.Crypto.cbcDecryptBlocks` vs
`Standards.Sp80038a.CBC_Decryption`, SP 800-38A Section 6.2). -/
theorem cbcDecryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (fInv : Cslib.BitString b → Cslib.BitString b) (CIPH_K_inv : Block b → Block b)
    (hEinv : ∀ x, φ (fInv x) = CIPH_K_inv (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) :
    (Cslib.Crypto.cbcDecryptBlocks fInv iv C.toList).map φ =
      (CBC_Decryption CIPH_K_inv (φ iv) (C.map φ) hn).toList := by
  let lhs : Vector (Block b) n :=
    ⟨((Cslib.Crypto.cbcDecryptBlocks fInv iv C.toList).map φ).toArray, by simp⟩
  have hvec : lhs = CBC_Decryption CIPH_K_inv (φ iv) (C.map φ) hn := by
    apply term_ext
    intro j hj
    rw [term_CBC_Decryption]
    have hrec := cbcDecryptBlocks_getElem_rec fInv iv C.toList (j - 1) (by simp; omega)
    have hlhs : term lhs j hj = φ ((Cslib.Crypto.cbcDecryptBlocks fInv iv C.toList)[j - 1]'(by simp; omega)) := by
      simp [lhs, term]
    rw [hlhs, hrec, hxor, hEinv, Sp80038a.xor_comm]
    congr 1
    · simp [term]
    · simp only [previous]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hne : j - 1 ≠ 0 := by omega
        simp [hj1, hne, term]
  simpa [lhs] using congrArg Vector.toList hvec

/-- Indexed-stream CBC decryption (`Cslib.Crypto.cbcBlockDecrypt`) agrees with
`Standards.Sp80038a.CBC_Decryption` at every block index `1 <= j <= n`. -/
theorem cbcBlockDecrypt_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (fInv : Cslib.BitString b → Cslib.BitString b) (CIPH_K_inv : Block b → Block b)
    (hEinv : ∀ x, φ (fInv x) = CIPH_K_inv (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n)
    (c : Nat → Cslib.BitString b) (hc0 : c 0 = iv)
    (hc : ∀ i (hi : i < n), c (i + 1) = C[i]) (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    φ (Cslib.Crypto.cbcBlockDecrypt fInv c j) =
      term (CBC_Decryption CIPH_K_inv (φ iv) (C.map φ) hn) j hj := by
  rw [term_CBC_Decryption, Cslib.Crypto.cbcBlockDecrypt, hxor, hEinv, Sp80038a.xor_comm]
  have hcj : c j = C[j - 1]'(by omega) := by
    have := hc (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj.1] at this
  rw [hcj]
  congr 1
  · simp [term]
  · simp only [previous]
    split
    next hj1 => subst hj1; simp [hc0]
    next hj1 =>
      have hprev : c (j - 1) = C[j - 2]'(by omega) := by
        have := hc (j - 2) (by omega)
        rwa [show j - 2 + 1 = j - 1 by omega] at this
      rw [hprev]
      simp only [term, Vector.getElem_map]
      congr 2

/-- Oracle-based CBC encryption (`Cslib.Crypto.cbcChainQueries`, `CBCMode.lean`) executed against
deterministic block function `f` agrees with `Standards.Sp80038a.CBC_Encryption`. -/
theorem cbcChainQueries_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) :
    (List.map φ) <$> ((Cslib.Crypto.cbcChainQueries iv P.toList).run (fun y => pure (f y))) =
      pure (CBC_Encryption CIPH_K (φ iv) (P.map φ) hn).toList := by
  rw [Cslib.Crypto.run_cbcChainQueries, map_pure,
    cbcEncryptBlocks_equiv φ hxor f CIPH_K hE iv P hn]

/-! ## 4. CFB Mode Equivalence (SP 800-38A Section 6.3, Full-Block `s = b`) -/

private theorem window_full_block {b n : Nat} (IV : Block b) (C : Vector (Block b) n)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    window IV C j hj = if h : j = 1 then IV else term C (j - 1) (by omega) := by
  split
  next hj1 =>
    subst hj1
    exact window_one IV C hj
  next hj1 =>
    have hsucc := window_succ IV C (le_refl b) j ⟨by omega, hj.2⟩
    rw [hsucc]
    ext i hi
    simp

private theorem MSB_self {b : Nat} (X : Block b) : MSB b X (by simp) = X := by
  ext i hi
  simp

private theorem cfbEncryptBlocks_getElem_rec {b : Nat}
    (f : Cslib.BitString b → Cslib.BitString b) (iv : Cslib.BitString b)
    (ms : List (Cslib.BitString b)) :
    ∀ i (hi : i < ms.length),
      (Cslib.Crypto.cfbEncryptBlocks f iv ms)[i]'(by simpa using hi) =
        f (if i = 0 then iv
           else (Cslib.Crypto.cfbEncryptBlocks f iv ms)[i - 1]'(by simp; omega)) + ms[i] := by
  induction ms generalizing iv with
  | nil => intro i hi; simp at hi
  | cons m ms ih =>
    rintro (_ | i) hi
    · simp [Cslib.Crypto.cfbEncryptBlocks]
    · simp only [Cslib.Crypto.cfbEncryptBlocks_cons, List.getElem_cons_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (f iv + m) i (by simpa using hi)]
      cases i with
      | zero => simp
      | succ i => simp

private theorem cfbDecryptBlocks_getElem_rec {b : Nat}
    (f : Cslib.BitString b → Cslib.BitString b) (iv : Cslib.BitString b)
    (cs : List (Cslib.BitString b)) :
    ∀ i (hi : i < cs.length),
      (Cslib.Crypto.cfbDecryptBlocks f iv cs)[i]'(by simpa using hi) =
        f (if i = 0 then iv else cs[i - 1]'(by omega)) + cs[i] := by
  induction cs generalizing iv with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
    rintro (_ | i) hi
    · simp [Cslib.Crypto.cfbDecryptBlocks]
    · simp only [Cslib.Crypto.cfbDecryptBlocks_cons, List.getElem_cons_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih c i (by simpa using hi)]
      cases i with
      | zero => simp
      | succ i => simp

/-- Parameterized full-block CFB encryption equivalence (`Cslib.Crypto.cfbEncryptBlocks` vs
`Standards.Sp80038a.CFB_Encryption` at `s = b`, SP 800-38A Section 6.3). -/
theorem cfbEncryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (Cslib.Crypto.cfbEncryptBlocks f iv P.toList).map φ =
      (CFB_Encryption (s := b) CIPH_K (φ iv) (P.map φ) ⟨hn, hb, le_rfl⟩).toList := by
  let lhs : Vector (Block b) n :=
    ⟨((Cslib.Crypto.cfbEncryptBlocks f iv P.toList).map φ).toArray, by simp⟩
  have hvec : lhs = CFB_Encryption (s := b) CIPH_K (φ iv) (P.map φ) ⟨hn, hb, le_rfl⟩ := by
    apply term_induction
    intro j hj ih
    rw [term_CFB_Encryption, MSB_self, window_full_block]
    have hrec := cfbEncryptBlocks_getElem_rec f iv P.toList (j - 1) (by simp; omega)
    have hlhs : term lhs j hj = φ ((Cslib.Crypto.cfbEncryptBlocks f iv P.toList)[j - 1]'(by simp; omega)) := by
      simp [lhs, term]
    rw [hlhs, hrec, hxor, hE, Sp80038a.xor_comm]
    congr 1
    · simp [term]
    · congr 1
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hne : j - 1 ≠ 0 := by omega
        simp only [hj1, hne, ↓reduceDIte, ↓reduceIte]
        have hprev := ih (j - 1) (by omega) (by omega)
        have hprev' : term lhs (j - 1) (by omega) =
            φ ((Cslib.Crypto.cfbEncryptBlocks f iv P.toList)[j - 1 - 1]'(by simp; omega)) := by
          simp [lhs, term]
        rw [← hprev, hprev']
  simpa [lhs] using congrArg Vector.toList hvec

/-- Parameterized full-block CFB decryption equivalence (`Cslib.Crypto.cfbDecryptBlocks` vs
`Standards.Sp80038a.CFB_Decryption` at `s = b`, SP 800-38A Section 6.3). -/
theorem cfbDecryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (Cslib.Crypto.cfbDecryptBlocks f iv C.toList).map φ =
      (CFB_Decryption (s := b) CIPH_K (φ iv) (C.map φ) ⟨hn, hb, le_rfl⟩).toList := by
  let lhs : Vector (Block b) n :=
    ⟨((Cslib.Crypto.cfbDecryptBlocks f iv C.toList).map φ).toArray, by simp⟩
  have hvec : lhs = CFB_Decryption (s := b) CIPH_K (φ iv) (C.map φ) ⟨hn, hb, le_rfl⟩ := by
    apply term_ext
    intro j hj
    rw [term_CFB_Decryption, MSB_self, window_full_block]
    have hrec := cfbDecryptBlocks_getElem_rec f iv C.toList (j - 1) (by simp; omega)
    have hlhs : term lhs j hj = φ ((Cslib.Crypto.cfbDecryptBlocks f iv C.toList)[j - 1]'(by simp; omega)) := by
      simp [lhs, term]
    rw [hlhs, hrec, hxor, hE, Sp80038a.xor_comm]
    congr 1
    · simp [term]
    · congr 1
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hne : j - 1 ≠ 0 := by omega
        simp [hj1, hne, term]
  simpa [lhs] using congrArg Vector.toList hvec

/-- Indexed-stream CFB decryption (`Cslib.Crypto.cfbBlockDecrypt`) agrees with full-block
`Standards.Sp80038a.CFB_Decryption` (`s = b`) at every block index `1 <= j <= n`. -/
theorem cfbBlockDecrypt_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (c : Nat → Cslib.BitString b) (hc0 : c 0 = iv)
    (hc : ∀ i (hi : i < n), c (i + 1) = C[i]) (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    φ (Cslib.Crypto.cfbBlockDecrypt f c j) =
      term (CFB_Decryption (s := b) CIPH_K (φ iv) (C.map φ) ⟨hn, hb, le_rfl⟩) j hj := by
  rw [term_CFB_Decryption, MSB_self, window_full_block, Cslib.Crypto.cfbBlockDecrypt,
    hxor, hE, Sp80038a.xor_comm]
  have hcj : c j = C[j - 1]'(by omega) := by
    have := hc (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj.1] at this
  rw [hcj]
  congr 1
  · simp [term]
  · congr 1
    split
    next hj1 => subst hj1; simp [hc0]
    next hj1 =>
      have hprev : c (j - 1) = C[j - 2]'(by omega) := by
        have := hc (j - 2) (by omega)
        rwa [show j - 2 + 1 = j - 1 by omega] at this
      rw [hprev]
      simp only [term, Vector.getElem_map]
      congr 2

/-! ## 5. OFB Mode Equivalence (SP 800-38A Section 6.4, Full-Block `u = b`) -/

private theorem getElem_ofbChain {b : Nat}
    (f : Cslib.BitString b → Cslib.BitString b) (iv : Cslib.BitString b) (k : Nat) :
    ∀ i (hi : i < k), (Cslib.Crypto.ofbChain f iv k)[i]'(by simpa using hi) = (f^[i + 1]) iv := by
  induction k generalizing iv with
  | zero => intro i hi; omega
  | succ k ih =>
    rintro (_ | i) hi
    · simp [Cslib.Crypto.ofbChain]
    · simp [Cslib.Crypto.ofbChain, ih (f iv) i (Nat.lt_of_succ_lt_succ hi), Function.iterate_succ_apply]

private theorem map_iterate {α β : Type} (φ : α → β) (f : α → α) (g : β → β)
    (h : ∀ x, φ (f x) = g (φ x)) (k : Nat) (x : α) :
    φ ((f^[k]) x) = (g^[k]) (φ x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, h, ih]

/-- `Cslib.Crypto.ofbChain` agrees with applying `CIPH_K` to the SP 800-38A OFB input-block
sequence `counters CIPH_K (φ iv) n hn`. -/
theorem ofbChain_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (hn : 1 ≤ n) :
    (Cslib.Crypto.ofbChain f iv n).map φ =
      (counters CIPH_K (φ iv) n hn).toList.map CIPH_K := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp only [List.getElem_map, Vector.getElem_toList]
  rw [getElem_ofbChain f iv n i hi', map_iterate φ f CIPH_K hE (i + 1) iv]
  have hterm := term_counters CIPH_K (φ iv) hn (i + 1) (by omega)
  simp only [term, Nat.add_sub_cancel] at hterm
  rw [hterm]
  exact Function.iterate_succ_apply' CIPH_K i (φ iv)

/-- Parameterized full-block OFB encryption equivalence (`Cslib.Crypto.ofbEncryptBlocks` vs
`Standards.Sp80038a.OFB_Encryption` at `u = b`, SP 800-38A Section 6.4). -/
theorem ofbEncryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (Cslib.Crypto.ofbEncryptBlocks f iv P.toList).map φ =
      (ofFullBlocks (OFB_Encryption CIPH_K (φ iv) (toFullBlocks (P.map φ) hn hb))).toList := by
  rw [OFB_eq_CTR]
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp only [Cslib.Crypto.ofbEncryptBlocks, List.getElem_map, List.getElem_zipWith,
    Vector.length_toList, Vector.getElem_toList, getElem_ofFullBlocks, CTR_Encryption]
  rw [hxor, getElem_ofbChain f iv n i hi', map_iterate φ f CIPH_K hE (i + 1) iv]
  have hterm := term_counters CIPH_K (φ iv) hn (i + 1) (by omega)
  simp only [term, Nat.add_sub_cancel] at hterm
  split
  next hlt =>
    simp only [toFullBlocks, Sp80038a.sequence, term, Vector.getElem_ofFn, Nat.add_sub_cancel,
      Vector.getElem_map]
    rw [show (counters CIPH_K (φ iv) n hn)[i] = CIPH_K^[i] (φ iv) from hterm, Sp80038a.xor_comm,
      Function.iterate_succ_apply']
  next hge =>
    have heq : i = n - 1 := by omega
    subst heq
    rw [MSB_self]
    simp only [toFullBlocks, Sp80038a.sequence, term, Vector.getElem_ofFn, Vector.getElem_map,
      Nat.add_sub_cancel]
    have hterm' := term_counters CIPH_K (φ iv) hn n (by omega)
    simp only [term] at hterm'
    rw [show (counters CIPH_K (φ iv) n hn)[n - 1] = CIPH_K^[n - 1] (φ iv) from hterm',
      Sp80038a.xor_comm, Function.iterate_succ_apply']

/-- Parameterized full-block OFB decryption equivalence (`Cslib.Crypto.ofbDecryptBlocks` vs
`Standards.Sp80038a.OFB_Decryption` at `u = b`, SP 800-38A Section 6.4). -/
theorem ofbDecryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (Cslib.Crypto.ofbDecryptBlocks f iv C.toList).map φ =
      (ofFullBlocks (OFB_Decryption CIPH_K (φ iv) (toFullBlocks (C.map φ) hn hb))).toList := by
  rw [OFB_Decryption_eq]
  exact ofbEncryptBlocks_equiv φ hxor f CIPH_K hE iv C hn hb

/-- Bit-stream version of full-block OFB encryption equivalence (matching `Blocks.toBits`). -/
theorem ofbEncryptBlocks_toBits_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    ((Cslib.Crypto.ofbEncryptBlocks f iv P.toList).flatMap fun x => (φ x).toList) =
      (OFB_Encryption CIPH_K (φ iv) (toFullBlocks (P.map φ) hn hb)).toBits.toList := by
  have h := ofbEncryptBlocks_equiv φ hxor f CIPH_K hE iv P hn hb
  let res := OFB_Encryption CIPH_K (φ iv) (toFullBlocks (P.map φ) hn hb)
  have hflat : (ofFullBlocks res).flatten.toList = res.toBits.toList := by
    rw [← toBits_toFullBlocks (ofFullBlocks res) res.sizes.1 res.sizes.2.1,
      toFullBlocks_ofFullBlocks]
  rw [← hflat, toList_vector_flatten, ← h, List.flatMap_map]

/-- Indexed-stream OFB decryption (`maskBlockDecrypt (ofbBlockMask f)`) agrees with full-block
`Standards.Sp80038a.OFB_Decryption` at every block index `1 <= j <= n`. -/
theorem maskBlockDecrypt_ofbBlockMask_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (c : Nat → Cslib.BitString b) (hc : ∀ i (hi : i < n), c (i + 1) = C[i])
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    φ (Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ofbBlockMask f) iv c j) =
      term (ofFullBlocks (OFB_Decryption CIPH_K (φ iv) (toFullBlocks (C.map φ) hn hb))) j hj := by
  have h := congrArg (fun l => l[j - 1]?) (ofbDecryptBlocks_equiv φ hxor f CIPH_K hE iv C hn hb)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h
  have h' := Option.some.inj h
  have hcj : c j = C[j - 1]'(by omega) := by
    have := hc (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj.1] at this
  simp only [term, Vector.getElem_toList] at h' ⊢
  rw [← h']
  simp only [Cslib.Crypto.maskBlockDecrypt, Cslib.Crypto.ofbBlockMask,
    Cslib.Crypto.ofbDecryptBlocks, Cslib.Crypto.ofbEncryptBlocks, List.getElem_map,
    List.getElem_zipWith, Vector.length_toList, Vector.getElem_toList, hcj]
  rw [getElem_ofbChain f iv n (j - 1) (by omega), Nat.sub_add_cancel hj.1]

/-! ## 6. CTR Mode Equivalence (SP 800-38A Section 6.5 and Appendix B) -/

/-- Parameterized full-block CTR encryption equivalence (`Cslib.Crypto.ctrEncryptBlocks` vs
`Standards.Sp80038a.CTR_Encryption` at `u = b`, SP 800-38A Section 6.5) for an arbitrary counter
schedule `counter : BitString b → Nat → BitString b`. -/
theorem ctrEncryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (counter : Cslib.BitString b → Nat → Cslib.BitString b)
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let T : Vector (Block b) n := Vector.ofFn fun i : Fin n => φ (counter iv i.val)
    (Cslib.Crypto.ctrEncryptBlocks f counter iv P.toList).map φ =
      (ofFullBlocks (CTR_Encryption CIPH_K T (toFullBlocks (P.map φ) hn hb))).toList := by
  intro T
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp only [Cslib.Crypto.ctrEncryptBlocks, Cslib.Crypto.ctrMaskBlocks, List.getElem_map,
    List.getElem_zipWith, List.getElem_range, Vector.length_toList, Vector.getElem_toList,
    getElem_ofFullBlocks, CTR_Encryption]
  rw [hxor, hE]
  split
  next hlt =>
    simp [toFullBlocks, Sp80038a.sequence, term, T, Sp80038a.xor_comm]
  next hge =>
    have heq : i = n - 1 := by omega
    subst heq
    rw [MSB_self]
    simp [toFullBlocks, Sp80038a.sequence, term, T, Sp80038a.xor_comm]

/-- Parameterized full-block CTR decryption equivalence (`Cslib.Crypto.ctrDecryptBlocks` vs
`Standards.Sp80038a.CTR_Decryption` at `u = b`, SP 800-38A Section 6.5). -/
theorem ctrDecryptBlocks_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (counter : Cslib.BitString b → Nat → Cslib.BitString b)
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let T : Vector (Block b) n := Vector.ofFn fun i : Fin n => φ (counter iv i.val)
    (Cslib.Crypto.ctrDecryptBlocks f counter iv C.toList).map φ =
      (ofFullBlocks (CTR_Decryption CIPH_K T (toFullBlocks (C.map φ) hn hb))).toList := by
  intro T
  rw [CTR_Decryption_eq]
  exact ctrEncryptBlocks_equiv φ hxor f CIPH_K hE counter iv C hn hb

/-- Bit-stream version of full-block CTR encryption equivalence (matching `Blocks.toBits`). -/
theorem ctrEncryptBlocks_toBits_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (counter : Cslib.BitString b → Nat → Cslib.BitString b)
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let T : Vector (Block b) n := Vector.ofFn fun i : Fin n => φ (counter iv i.val)
    ((Cslib.Crypto.ctrEncryptBlocks f counter iv P.toList).flatMap fun x => (φ x).toList) =
      (CTR_Encryption CIPH_K T (toFullBlocks (P.map φ) hn hb)).toBits.toList := by
  intro T
  have h := ctrEncryptBlocks_equiv φ hxor f CIPH_K hE counter iv P hn hb
  let res := CTR_Encryption CIPH_K T (toFullBlocks (P.map φ) hn hb)
  have hflat : (ofFullBlocks res).flatten.toList = res.toBits.toList := by
    rw [← toBits_toFullBlocks (ofFullBlocks res) res.sizes.1 res.sizes.2.1,
      toFullBlocks_ofFullBlocks]
  rw [← hflat, toList_vector_flatten, ← h, List.flatMap_map]

/-- Oracle-based CTR mask generation (`Cslib.Crypto.ctrMaskQueriesFrom`, `CTRMode.lean`) executed
against deterministic block function `f` agrees with the SP 800-38A Section 6.5 output blocks
`O_j = CIPH_K(T_j)`. -/
theorem ctrMaskQueriesFrom_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (counter : Cslib.BitString b → Nat → Cslib.BitString b)
    (iv : Cslib.BitString b) :
    let T : Vector (Block b) n := Vector.ofFn fun i : Fin n => φ (counter iv i.val)
    (List.map φ) <$> ((Cslib.Crypto.ctrMaskQueriesFrom counter iv 0 n).run (fun y => pure (f y))) =
      pure (Sp80038a.sequence n fun j _ => CIPH_K T⟦j⟧).toList := by
  intro T
  rw [Cslib.Crypto.run_ctrMaskQueriesFrom_zero, map_pure]
  congr 1
  apply List.ext_getElem (by simp [Cslib.Crypto.ctrMaskBlocks, Sp80038a.sequence])
  intro i hi _
  simp [Cslib.Crypto.ctrMaskBlocks, Sp80038a.sequence, term, T, hE]

/-- Indexed-stream CTR decryption (`maskBlockDecrypt (ctrBlockMask f counter)`) agrees with
full-block `Standards.Sp80038a.CTR_Decryption` at every block index `1 <= j <= n`. -/
theorem maskBlockDecrypt_ctrBlockMask_equiv {b n : Nat}
    (φ : Cslib.BitString b → Block b) (hxor : ∀ x y, φ (x + y) = φ x ^^^ φ y)
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, φ (f x) = CIPH_K (φ x))
    (counter : Cslib.BitString b → Nat → Cslib.BitString b)
    (iv : Cslib.BitString b) (C : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (c : Nat → Cslib.BitString b) (hc : ∀ i (hi : i < n), c (i + 1) = C[i])
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    let T : Vector (Block b) n := Vector.ofFn fun i : Fin n => φ (counter iv i.val)
    φ (Cslib.Crypto.maskBlockDecrypt (Cslib.Crypto.ctrBlockMask f counter) iv c j) =
      term (ofFullBlocks (CTR_Decryption CIPH_K T (toFullBlocks (C.map φ) hn hb))) j hj := by
  intro T
  have h := congrArg (fun l => l[j - 1]?)
    (ctrDecryptBlocks_equiv φ hxor f CIPH_K hE counter iv C hn hb)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h
  have h' := Option.some.inj h
  have hcj : c j = C[j - 1]'(by omega) := by
    have := hc (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj.1] at this
  simp only [term, Vector.getElem_toList] at h' ⊢
  rw [← h']
  simp [Cslib.Crypto.maskBlockDecrypt, Cslib.Crypto.ctrBlockMask,
    Cslib.Crypto.ctrDecryptBlocks, Cslib.Crypto.ctrEncryptBlocks, Cslib.Crypto.ctrMaskBlocks,
    hcj]

/-! ### 6.1 Modular Counter `ctrModCounter` (`CTRMode.lean`) vs Appendix B.1 `increment` -/

private theorem int_iterate_increment {b : Nat} (X : Block b) (i : Nat) :
    Standards.int ((Sp80038a.increment (m := b))^[i] X) = (Standards.int X + i) % 2 ^ b := by
  induction i with
  | zero =>
    have hlt : Standards.int X < 2 ^ b := by simpa using Standards.int_lt X
    simp [Nat.mod_eq_of_lt hlt]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [Sp80038a.increment, Standards.int_binary, Standards.mod, ih]
    have hmod : (((((Standards.int X + i) % 2 ^ b : Nat) : Int) + 1) % (2 ^ b : Nat)).toNat =
        ((Standards.int X + i) % 2 ^ b + 1) % 2 ^ b := by
      have h1 : ((((Standards.int X + i) % 2 ^ b : Nat) : Int) + 1) =
          (((Standards.int X + i) % 2 ^ b + 1 : Nat) : Int) := by push_cast; rfl
      rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
    rw [hmod]
    simp [Nat.add_assoc]

/-- Under the bit-reversing bridge `bitStringToStdBlockRev` (aligning LSB-first `BitString.equivFin`
with MSB-first SP 800-38A Appendix B.1), `Cslib.Crypto.ctrModCounter iv i` is exact `i`-fold
application of `Standards.Sp80038a.increment`. -/
theorem bitStringToStdBlockRev_ctrModCounter {b : Nat} (iv : Cslib.BitString b) (i : Nat) :
    bitStringToStdBlockRev (Cslib.Crypto.ctrModCounter iv i) =
      (Sp80038a.increment (m := b))^[i] (bitStringToStdBlockRev iv) := by
  apply Sp80038a.int_injective
  simp only [int_iterate_increment, int_bitStringToStdBlockRev, Cslib.Crypto.ctrModCounter,
    Equiv.apply_symm_apply]

/-- Under `bitStringToStdBlockRev`, the counter vector produced by `Cslib.Crypto.ctrModCounter`
equals `Standards.Sp80038a.counters Standards.Sp80038a.increment`. -/
theorem ctrModCounter_equiv_sp80038a_counters {b n : Nat} (iv : Cslib.BitString b) (hn : 1 ≤ n) :
    (Vector.ofFn fun i : Fin n => bitStringToStdBlockRev (Cslib.Crypto.ctrModCounter iv i.val)) =
      counters Sp80038a.increment (bitStringToStdBlockRev iv) n hn := by
  apply term_ext
  intro j hj
  rw [term_counters]
  simp only [term, Vector.getElem_ofFn]
  exact bitStringToStdBlockRev_ctrModCounter iv (j - 1)

/-- End-to-end equivalence for `ctrEncryptBlocks` instantiated with `ctrModCounter` (`CTRMode.lean`)
against `Standards.Sp80038a.CTR_Encryption` with the standard Appendix B.1 incrementing function
`counters Sp80038a.increment` (under bit-reversing isomorphism `bitStringToStdBlockRev`). -/
theorem ctrEncryptBlocks_ctrModCounter_equiv_std_increment {b n : Nat}
    (f : Cslib.BitString b → Cslib.BitString b) (CIPH_K : Block b → Block b)
    (hE : ∀ x, bitStringToStdBlockRev (f x) = CIPH_K (bitStringToStdBlockRev x))
    (iv : Cslib.BitString b) (P : Vector (Cslib.BitString b) n) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (Cslib.Crypto.ctrEncryptBlocks f Cslib.Crypto.ctrModCounter iv P.toList).map
        bitStringToStdBlockRev =
      (ofFullBlocks (CTR_Encryption CIPH_K
        (counters Sp80038a.increment (bitStringToStdBlockRev iv) n hn)
        (toFullBlocks (P.map bitStringToStdBlockRev) hn hb))).toList := by
  have h := ctrEncryptBlocks_equiv bitStringToStdBlockRev bitStringToStdBlockRev_add
    f CIPH_K hE Cslib.Crypto.ctrModCounter iv P hn hb
  simpa only [ctrModCounter_equiv_sp80038a_counters iv hn] using h

/-- The single-step little-endian increment induced by `ctrModCounter` in index-preserving order. -/
def ctrModStepLE {b : Nat} (X : Block b) : Block b :=
  bitStringToStdBlock (Cslib.Crypto.ctrModCounter (stdBlockToBitString X) 1)

private theorem ctrModCounter_add {b : Nat} (iv : Cslib.BitString b) (i j : Nat) :
    Cslib.Crypto.ctrModCounter (Cslib.Crypto.ctrModCounter iv i) j =
      Cslib.Crypto.ctrModCounter iv (i + j) := by
  simp only [Cslib.Crypto.ctrModCounter, Equiv.apply_symm_apply]
  congr 1
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem iterate_ctrModStepLE {b : Nat} (X : Block b) (i : Nat) :
    (ctrModStepLE (b := b))^[i] X =
      bitStringToStdBlock (Cslib.Crypto.ctrModCounter (stdBlockToBitString X) i) := by
  induction i with
  | zero =>
    simp [Cslib.Crypto.ctrModCounter,
      Nat.mod_eq_of_lt (Cslib.BitString.equivFin b (stdBlockToBitString X)).isLt]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ctrModStepLE,
      stdBlockToBitString_bitStringToStdBlock, ctrModCounter_add]

/-- Even in raw index-preserving order (without bit reversal), `ctrModCounter`'s step function
satisfies `Standards.Sp80038a.PermittedIncrementing` for all `1 <= n <= 2 ^ b` (permitted by
SP 800-38A Appendix B.1's allowance of arbitrary unique-sequence incrementing functions). -/
theorem ctrModStepLE_permittedIncrementing {b n : Nat} (allowable : List (Block b))
    (hn : 1 ≤ n) (hle : n ≤ 2 ^ b) :
    PermittedIncrementing (ctrModStepLE (b := b)) allowable n hn := by
  intro X _
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have hi' : i.val < n := by simpa using i.isLt
  have hj' : j.val < n := by simpa using j.isLt
  have h1 := term_counters ctrModStepLE X hn (i.val + 1) (by omega)
  have h2 := term_counters ctrModStepLE X hn (j.val + 1) (by omega)
  simp only [term, Nat.add_sub_cancel] at h1 h2
  simp only [Vector.getElem_toList] at heq
  change (counters ctrModStepLE X n hn)[i.val] = (counters ctrModStepLE X n hn)[j.val] at heq
  rw [h1, h2] at heq
  change (ctrModStepLE (b := b))^[i.val] X = (ctrModStepLE (b := b))^[j.val] X at heq
  rw [iterate_ctrModStepLE, iterate_ctrModStepLE] at heq
  have hinj := bitStringToStdBlock_injective heq
  apply Fin.ext
  by_contra hne
  exact Cslib.Crypto.ctrModCounter_injOn hle (stdBlockToBitString X) hi' hj' hne hinj

/-- Concrete design-difference witness: in raw index-preserving order (without reversing bits),
`ctrModCounter` increments bit 0 (LSB-first) whereas `Standards.Sp80038a.increment` increments
bit `b - 1` (MSB-first), differing already at `b = 2`. -/
theorem design_diff_ctrModCounter_endianness :
    bitStringToStdBlock (Cslib.Crypto.ctrModCounter (0 : Cslib.BitString 2) 1) ≠
      Sp80038a.increment (zeros 2) := by
  intro h
  have h0 := congrArg (fun v : Block 2 => v[0]) h
  have hl : (bitStringToStdBlock (Cslib.Crypto.ctrModCounter (0 : Cslib.BitString 2) 1))[0] = true := by
    have hzero : (Cslib.BitString.equivFin 2 (0 : Cslib.BitString 2)).val = 0 :=
      Cslib.BitString.val_equivFin_false 2
    simp only [getElem_bitStringToStdBlock, Cslib.Crypto.ctrModCounter,
      Cslib.BitString.equivFin_symm_apply, hzero]
    decide
  have hinc : Sp80038a.increment (zeros 2) = Standards.binary 1 2 (by decide) := by
    apply Sp80038a.int_injective
    have := int_iterate_increment (zeros 2) 1
    simp only [Function.iterate_one, Standards.int_binary] at this ⊢
    have hz : Standards.int (zeros 2) = 0 := by decide
    rw [this, hz]
    decide
  have hr : (Sp80038a.increment (zeros 2))[0] = false := by
    rw [hinc]
    simp [Standards.binary, Standards.bitsMsb, Standards.bitsLsb]
  rw [hl, hr] at h0
  exact Bool.noConfusion h0

/-! ### 6.2 Word-Level and Nonce-Based CTR (`NonceCTR.lean`) vs SP 800-38A Section 6.5 & B.2 -/

private theorem length_ctrWordKeystream_of_len {family : List Bool → List Bool → List Bool}
    {b : Nat} {k : List Bool}
    (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (iv : List Bool) (blocks : Nat) :
    (Cslib.Crypto.ctrWordKeystream family b k iv blocks).length = blocks * b := by
  induction blocks with
  | zero => simp [Cslib.Crypto.ctrWordKeystream]
  | succ m ih =>
    rw [Cslib.Crypto.ctrWordKeystream, List.range_succ, List.flatMap_append,
      List.length_append, ← Cslib.Crypto.ctrWordKeystream, ih]
    simp [hlen _ (Cslib.Crypto.length_ctrWordCounter b iv m), Nat.succ_mul]

private theorem getElem_ctrWordKeystream {family : List Bool → List Bool → List Bool}
    {b : Nat} {k : List Bool}
    (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (iv : List Bool) (blocks : Nat) (i : Nat) (hi : i < blocks * b) :
    (Cslib.Crypto.ctrWordKeystream family b k iv blocks)[i]'(by
      rw [length_ctrWordKeystream_of_len hlen]; exact hi) =
      (family k (Cslib.Crypto.ctrWordCounter b iv (i / b)))[i % b]'(by
        rw [hlen _ (Cslib.Crypto.length_ctrWordCounter b iv (i / b))]
        have hb : 0 < b := by
          cases b with
          | zero => simp at hi
          | succ b' => exact Nat.succ_pos b'
        exact Nat.mod_lt i hb) := by
  have hb : 0 < b := by
    cases b with
    | zero => simp at hi
    | succ b' => exact Nat.succ_pos b'
  induction blocks with
  | zero => simp at hi
  | succ m ih =>
    have hmLen := length_ctrWordKeystream_of_len hlen iv m
    have hsplit : Cslib.Crypto.ctrWordKeystream family b k iv (m + 1) =
        Cslib.Crypto.ctrWordKeystream family b k iv m ++
          family k (Cslib.Crypto.ctrWordCounter b iv m) := by
      rw [Cslib.Crypto.ctrWordKeystream, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    simp only [hsplit]
    rw [List.getElem_append]
    split
    next hlt =>
      have hi' : i < m * b := hmLen ▸ hlt
      exact ih hi'
    next hge =>
      have hge' : m * b ≤ i := by omega
      have hdiv : i / b = m := by
        have h1 : m ≤ i / b := (Nat.le_div_iff_mul_le hb).2 hge'
        have h2 : i / b < m + 1 := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.succ_mul] using hi)
        omega
      have hmod : i % b = i - m * b := by
        have := Nat.div_add_mod i b
        rw [hdiv, Nat.mul_comm] at this
        omega
      congr 1
      · rw [hdiv]
      · rw [hmLen, hmod]

/-- Arbitrary-length (including partial final block `1 <= u <= b`) CTR encryption equivalence for
`Cslib.Crypto.nonceStreamCipher` (`NonceCTR.lean`) against `Standards.Sp80038a.CTR_Encryption`
(SP 800-38A Section 6.5). -/
theorem nonceStreamCipher_encrypt_equiv
    (family : List Bool → List Bool → List Bool)
    (b : Nat) [NeZero b] (toIV : List Bool → List Bool)
    (k : List Bool) (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (msg nonce : List Bool) (hmsg : 1 ≤ msg.length) :
    let CIPH_K : Block b → Block b := fun X => ⟨(family k X.toList).toArray, by simp [hlen]⟩
    let T : Vector (Block b) (count msg.length b) :=
      Vector.ofFn fun i : Fin (count msg.length b) =>
        ⟨(Cslib.Crypto.ctrWordCounter b (toIV nonce) i.val).toArray, by simp⟩
    (Cslib.Crypto.nonceStreamCipher family b toIV).encrypt k msg () nonce =
      (CTR_Encryption CIPH_K T (Blocks.ofBits b msg hmsg)).toBits.toList := by
  intro CIPH_K T
  have hb : 0 < b := Nat.pos_of_neZero b
  have hcr := count_rest b hmsg
  have hceil : (msg.length + b - 1) / b = count msg.length b := by
    simp only [count, ceilDiv]
    congr 1
    omega
  have hksLen := length_ctrWordKeystream_of_len hlen (toIV nonce) (count msg.length b)
  have hle : msg.length ≤ count msg.length b * b := le_ceilDiv_mul msg.length b
  have hlenRhs : (CTR_Encryption CIPH_K T (Blocks.ofBits b msg hmsg)).toBits.toList.length =
      msg.length := by
    simp [Blocks.toBits]
    omega
  apply List.ext_getElem (by
    simp only [Cslib.Crypto.nonceStreamCipher, hceil, List.length_zipWith, List.length_append,
      List.length_take, List.length_replicate, hksLen, hlenRhs]
    omega)
  intro i hi hi'
  have him : i < msg.length := by omega
  have hdivLt : i / b < count msg.length b := (Nat.div_lt_iff_lt_mul hb).2 (lt_of_lt_of_le him hle)
  have hrhs := getElem_CTR_Encryption CIPH_K T (Blocks.ofBits b msg hmsg) i (by simpa using hi') hdivLt
  simp only [Vector.getElem_toList] at hrhs ⊢
  rw [hrhs]
  have htoBits : ((Blocks.ofBits b msg hmsg).toBits[i]'(by simpa using hi')) = msg[i]'him := by
    have htb := congrArg (fun l : List Bool => l[i]?) (toBits_ofBits (b := b) msg hmsg)
    rw [List.getElem?_eq_getElem (by rw [toBits_ofBits]; exact him),
      List.getElem?_eq_getElem him] at htb
    exact Option.some.inj htb
  rw [htoBits]
  simp only [Cslib.Crypto.nonceStreamCipher, hceil, List.getElem_zipWith]
  have hstreamGet :
      ((Cslib.Crypto.ctrWordKeystream family b k (toIV nonce) (count msg.length b)).take msg.length ++
        List.replicate (msg.length -
          (Cslib.Crypto.ctrWordKeystream family b k (toIV nonce) (count msg.length b)).length) false)[i]'(by
            simp [hksLen]; omega) =
      (Cslib.Crypto.ctrWordKeystream family b k (toIV nonce) (count msg.length b))[i]'(by
        rw [hksLen]; exact lt_of_lt_of_le him hle) := by
    rw [List.getElem_append_left (by simp [hksLen]; omega), List.getElem_take]
  rw [hstreamGet, getElem_ctrWordKeystream hlen (toIV nonce) (count msg.length b) i
    (lt_of_lt_of_le him hle)]
  simp [CIPH_K, T]

/-- Arbitrary-length (including partial final block `1 <= u <= b`) CTR decryption equivalence for
`Cslib.Crypto.nonceStreamCipher` (`NonceCTR.lean`) against `Standards.Sp80038a.CTR_Decryption`
(SP 800-38A Section 6.5). -/
theorem nonceStreamCipher_decrypt_equiv
    (family : List Bool → List Bool → List Bool)
    (b : Nat) [NeZero b] (toIV : List Bool → List Bool)
    (k : List Bool) (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (ct nonce : List Bool) (hct : 1 ≤ ct.length) :
    let CIPH_K : Block b → Block b := fun X => ⟨(family k X.toList).toArray, by simp [hlen]⟩
    let T : Vector (Block b) (count ct.length b) :=
      Vector.ofFn fun i : Fin (count ct.length b) =>
        ⟨(Cslib.Crypto.ctrWordCounter b (toIV nonce) i.val).toArray, by simp⟩
    (Cslib.Crypto.nonceStreamCipher family b toIV).decrypt k ct () nonce =
      some (CTR_Decryption CIPH_K T (Blocks.ofBits b ct hct)).toBits.toList := by
  intro CIPH_K T
  rw [CTR_Decryption_eq]
  exact congrArg some (nonceStreamCipher_encrypt_equiv family b toIV k hlen ct nonce hct)

/-- Arbitrary-length (full or partial final block) CTR encryption equivalence for
`Cslib.Crypto.nonceCTRCipher` (`NonceCTR.lean`) on valid nonce width `s <= b` and valid block
count `count msg.length b <= 2 ^ (b - s)`, where each counter block is `nonceCTRCounter b s nonce i`. -/
theorem nonceCTRCipher_encrypt_equiv
    (family : List Bool → List Bool → List Bool)
    (b s : Nat) [NeZero b] (hs : s ≤ b)
    (k : List Bool) (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (msg nonce : List Bool) (hmsg : 1 ≤ msg.length) (hnonce : nonce.length = s)
    (hblocks : count msg.length b ≤ 2 ^ (b - s)) :
    let CIPH_K : Block b → Block b := fun X => ⟨(family k X.toList).toArray, by simp [hlen]⟩
    let T : Vector (Block b) (count msg.length b) :=
      Vector.ofFn fun i : Fin (count msg.length b) =>
        ⟨(Cslib.Crypto.nonceCTRCounter b s nonce i.val).toArray, by
          simp [Cslib.Crypto.length_nonceCTRCounter hs hnonce]⟩
    (Cslib.Crypto.nonceCTRCipher family b s).encrypt k msg () nonce =
      (CTR_Encryption CIPH_K T (Blocks.ofBits b msg hmsg)).toBits.toList := by
  intro CIPH_K T
  have h := nonceStreamCipher_encrypt_equiv family b
    (fun nv => Cslib.Crypto.nonceCTRCounter b s nv 0) k hlen msg nonce hmsg
  have hT : (Vector.ofFn fun i : Fin (count msg.length b) =>
      (⟨(Cslib.Crypto.ctrWordCounter b (Cslib.Crypto.nonceCTRCounter b s nonce 0) i.val).toArray,
        by simp⟩ : Block b)) = T := by
    ext i hi j hj
    have hstep := Cslib.Crypto.ctrWordCounter_nonceCTRCounter_zero hs hnonce
      (lt_of_lt_of_le hi hblocks)
    simp [T, hstep]
  simpa only [Cslib.Crypto.nonceCTRCipher, hT] using h

/-- Arbitrary-length CTR decryption equivalence for `Cslib.Crypto.nonceCTRCipher` (`NonceCTR.lean`). -/
theorem nonceCTRCipher_decrypt_equiv
    (family : List Bool → List Bool → List Bool)
    (b s : Nat) [NeZero b] (hs : s ≤ b)
    (k : List Bool) (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (ct nonce : List Bool) (hct : 1 ≤ ct.length) (hnonce : nonce.length = s)
    (hblocks : count ct.length b ≤ 2 ^ (b - s)) :
    let CIPH_K : Block b → Block b := fun X => ⟨(family k X.toList).toArray, by simp [hlen]⟩
    let T : Vector (Block b) (count ct.length b) :=
      Vector.ofFn fun i : Fin (count ct.length b) =>
        ⟨(Cslib.Crypto.nonceCTRCounter b s nonce i.val).toArray, by
          simp [Cslib.Crypto.length_nonceCTRCounter hs hnonce]⟩
    (Cslib.Crypto.nonceCTRCipher family b s).decrypt k ct () nonce =
      some (CTR_Decryption CIPH_K T (Blocks.ofBits b ct hct)).toBits.toList := by
  intro CIPH_K T
  rw [CTR_Decryption_eq]
  exact congrArg some
    (nonceCTRCipher_encrypt_equiv family b s hs k hlen ct nonce hct hnonce hblocks)

/-- Arbitrary-length CTR encryption equivalence for `Cslib.Crypto.unscaledNonceCTRCipher`
(`NonceCTR.lean`) against `Standards.Sp80038a.CTR_Encryption` with `ctrWordCounter b nonce i`. -/
theorem unscaledNonceCTRCipher_encrypt_equiv
    (family : List Bool → List Bool → List Bool)
    (b : Nat) [NeZero b]
    (k : List Bool) (hlen : ∀ x : List Bool, x.length = b → (family k x).length = b)
    (msg nonce : List Bool) (hmsg : 1 ≤ msg.length) :
    let CIPH_K : Block b → Block b := fun X => ⟨(family k X.toList).toArray, by simp [hlen]⟩
    let T : Vector (Block b) (count msg.length b) :=
      Vector.ofFn fun i : Fin (count msg.length b) =>
        ⟨(Cslib.Crypto.ctrWordCounter b nonce i.val).toArray, by simp⟩
    (Cslib.Crypto.unscaledNonceCTRCipher family b).encrypt k msg () nonce =
      (CTR_Encryption CIPH_K T (Blocks.ofBits b msg hmsg)).toBits.toList :=
  nonceStreamCipher_encrypt_equiv family b (fun nv => nv) k hlen msg nonce hmsg

private theorem lowBits_reverse_eq_binary {m j : Nat} (hj : j < 2 ^ m) :
    (Cslib.BitString.lowBits m j).reverse = (Standards.binary j m hj).toList := by
  have h1 := SpecEquiv.lowBits_eq_toList_bitsLsb (BitVec.ofNatLT j hj)
  simp only [Standards.binary, Standards.bitsMsb, Vector.toList_reverse]
  exact congrArg List.reverse h1

private theorem int_zeros (m : Nat) : Standards.int (zeros m) = 0 := by
  simp only [Standards.int, Standards.natOfBitsMsb, Standards.natOfBitsLsb,
    Vector.toList_replicate, List.reverse_replicate]
  change (List.replicate m false).foldr (fun b n => b.toNat + 2 * n) 0 = 0
  induction m with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, ih]

/-- Under bit reversal of each `b`-bit counter block, `ctrWordCounter b iv j` equals `j`-fold
application of SP 800-38A Appendix B.1's `Standards.Sp80038a.increment`. -/
theorem rev_ctrWordCounter_equiv_increment {b : Nat} (iv : List Bool) (hiv : iv.length = b)
    (j : Nat) :
    (Cslib.Crypto.ctrWordCounter b iv j).reverse =
      ((Sp80038a.increment (m := b))^[j]
        (⟨iv.reverse.toArray, by simp [hiv]⟩ : Block b)).toList := by
  have hmod : (Cslib.BitString.lsbValue iv + j) % 2 ^ b < 2 ^ b :=
    Nat.mod_lt _ (Nat.two_pow_pos b)
  have hl : (Cslib.Crypto.ctrWordCounter b iv j).reverse =
      (Standards.binary ((Cslib.BitString.lsbValue iv + j) % 2 ^ b) b hmod).toList := by
    rw [Cslib.Crypto.ctrWordCounter, ← Cslib.BitString.lowBits_mod_two_pow,
      lowBits_reverse_eq_binary hmod]
  rw [hl]
  apply congrArg Vector.toList
  apply Sp80038a.int_injective
  rw [Standards.int_binary, int_iterate_increment]
  have hint : Standards.int (⟨iv.reverse.toArray, by simp [hiv]⟩ : Block b) =
      Cslib.BitString.lsbValue iv := by
    simp only [Standards.int, Vector.toList_mk,
      ← SpecEquiv.binaryValue_eq_natOfBitsMsb, ← Cslib.BitString.lsbValue_eq_binaryValue_reverse]
  rw [hint]

private theorem repeat_incrementLSB {b m : Nat} (hm : 1 ≤ m ∧ m ≤ b)
    (N : Vector Bool (b - m)) (k : Nat) (hk : k < 2 ^ m) :
    (fun x => incrementLSB m (b := b) x hm)^[k] ((N ++ zeros m).cast (by omega)) =
      ((N ++ Standards.binary k m hk).cast (by omega)) := by
  induction k with
  | zero =>
    have h0 : Standards.binary 0 m hk = zeros m := by
      apply Sp80038a.int_injective
      rw [Standards.int_binary, int_zeros]
    simp [h0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    ext i hi
    simp only [incrementLSB, Vector.getElem_cast, Vector.getElem_append]
    split
    next hlt =>
      simp [Vector.getElem_append_left hlt]
    next hge =>
      let prev : Block b := (N ++ Standards.binary k m (by omega)).cast (by omega)
      have hlsb : LSB m prev = Standards.binary k m (by omega) := by
        ext r hr
        simp only [prev, Standards.getElem_LSB, Vector.length_toList, Vector.getElem_toList,
          Vector.getElem_cast]
        rw [Vector.getElem_append_right (n := b - m) (by omega) (by omega)]
        congr 1
        omega
      change (Sp80038a.increment (LSB m prev))[i - (b - m)] = _
      rw [hlsb]
      have hinc : Sp80038a.increment (Standards.binary k m (by omega)) =
          Standards.binary (k + 1) m hk := by
        apply Sp80038a.int_injective
        simp only [Sp80038a.increment, Standards.int_binary, Standards.mod]
        have hcast : ((k : Int) + 1) % (2 ^ m : Nat) = ((k + 1 : Nat) : Int) % (2 ^ m : Nat) := by
          push_cast; rfl
        rw [hcast, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
      rw [hinc]

/-- Under bit reversal of each `b`-bit counter block, `nonceCTRCounter b s nonce i` (`i = 0..n-1`)
with `s < b` and `1 <= n <= 2 ^ (b - s)` equals SP 800-38A Appendix B.1's
`counters (incrementLSB (b - s)) (N ++ zeros (b - s)) n` where `N = nonce.reverse`. -/
theorem rev_nonceCTRCounter_equiv_incrementLSB {b s n : Nat}
    (hs : s < b) (nonce : List Bool) (hnonce : nonce.length = s)
    (hn : 1 ≤ n) (hle : n ≤ 2 ^ (b - s)) :
    let m := b - s
    let hm : 1 ≤ m ∧ m ≤ b := ⟨by omega, by omega⟩
    let N : Vector Bool (b - m) := ⟨nonce.reverse.toArray, by simp [hnonce, m]; omega⟩
    let init : Block b := (N ++ zeros m).cast (by omega)
    (Vector.ofFn fun i : Fin n =>
      (⟨(Cslib.Crypto.nonceCTRCounter b s nonce i.val).reverse.toArray,
        by simp [Cslib.Crypto.length_nonceCTRCounter (Nat.le_of_lt hs) hnonce]⟩ : Block b)) =
      counters (incrementLSB m · hm) init n hn := by
  intro m hm N init
  apply term_ext
  intro j hj
  rw [term_counters]
  have hlt : j - 1 < 2 ^ m := by dsimp only [m]; omega
  change _ = (fun x => incrementLSB m (b := b) x hm)^[j - 1] init
  rw [repeat_incrementLSB hm N (j - 1) hlt]
  apply Vector.toList_inj.1
  simp only [term, Vector.getElem_ofFn, Vector.toList_mk, Cslib.Crypto.nonceCTRCounter,
    List.reverse_append, Vector.toList_cast, Vector.toList_append, N]
  rw [show b - s = m from rfl, lowBits_reverse_eq_binary hlt]

/-- Under bit reversal and shifting the block index by `+1` (`j = 1..n`), `nonceCTRCounter` at
`s = ceilDiv b 2` equals SP 800-38A Appendix B.2's second-approach `Standards.Sp80038a.nonceCounters`. -/
theorem rev_nonceCTRCounter_succ_equiv_nonceCounters {b n : Nat}
    (nonce : List Bool) (hnonce : nonce.length = ceilDiv b 2)
    (hn : 1 ≤ n ∧ n < 2 ^ (b - ceilDiv b 2)) :
    let s := ceilDiv b 2
    let N : Vector Bool s := ⟨nonce.reverse.toArray, by simp [hnonce, s]⟩
    (Vector.ofFn fun i : Fin n =>
      (⟨(Cslib.Crypto.nonceCTRCounter b s nonce (i.val + 1)).reverse.toArray,
        by simp [Cslib.Crypto.length_nonceCTRCounter (show s ≤ b by simp [s, ceilDiv]; omega) hnonce]⟩ :
        Block b)) =
      nonceCounters N n hn := by
  intro s N
  apply term_ext
  intro j hj
  unfold nonceCounters
  dsimp only
  rw [term_sequence]
  apply Vector.toList_inj.1
  have hlt : j < 2 ^ (b - s) := Nat.lt_of_le_of_lt hj.2 hn.2
  simp only [term, Vector.getElem_ofFn, Vector.toList_mk, Vector.toList_cast,
    Vector.toList_append, N]
  rw [Nat.sub_add_cancel hj.1, Cslib.Crypto.nonceCTRCounter, List.reverse_append,
    lowBits_reverse_eq_binary hlt]

/-- Across any list of distinct `s`-bit nonces, `nonceCTRCounter b s` (up to `2 ^ (b - s)` blocks
per message) produces globally distinct counter blocks satisfying `Standards.Sp80038a.PermittedCounters`
(SP 800-38A Section 6.5 and Appendix B). -/
theorem nonceCTRCounter_permittedCounters {b s : Nat} (hs : s ≤ b)
    (msgs : List (Vector Bool s × Nat))
    (hnonces : (msgs.map Prod.fst).Nodup)
    (hcnt : ∀ p ∈ msgs, p.2 ≤ 2 ^ (b - s)) :
    PermittedCounters (b := b)
      (msgs.map fun p =>
        (List.range p.2).map fun j =>
          ⟨(Cslib.Crypto.nonceCTRCounter b s p.1.toList j).toArray,
            by simp [Cslib.Crypto.length_nonceCTRCounter hs]⟩) := by
  have hblkInj : ∀ {n₁ n₂ : Vector Bool s} {j₁ j₂ : Nat},
      j₁ < 2 ^ (b - s) → j₂ < 2 ^ (b - s) →
      Cslib.Crypto.nonceCTRCounter b s n₁.toList j₁ =
        Cslib.Crypto.nonceCTRCounter b s n₂.toList j₂ →
      n₁ = n₂ ∧ j₁ = j₂ := by
    intro n₁ n₂ j₁ j₂ hj₁ hj₂ heq
    have hdrop := congrArg (List.drop (b - s)) heq
    have htake := congrArg (List.take (b - s)) heq
    simp only [Cslib.Crypto.nonceCTRCounter,
      List.drop_left' (Cslib.BitString.length_lowBits (b - s) _),
      List.take_left' (Cslib.BitString.length_lowBits (b - s) _)] at hdrop htake
    have hn : n₁ = n₂ := Vector.toList_inj.1 hdrop
    have hj : j₁ = j₂ := by
      have := congrArg Cslib.BitString.lsbValue htake
      rwa [Cslib.BitString.lsbValue_lowBits hj₁, Cslib.BitString.lsbValue_lowBits hj₂] at this
    exact ⟨hn, hj⟩
  unfold PermittedCounters
  induction msgs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnonces
    simp only [List.map_cons, List.flatten_cons, List.nodup_append]
    have hpCnt : p.2 ≤ 2 ^ (b - s) := hcnt p (List.mem_cons_self ..)
    refine ⟨?_, ih hnonces.2 (fun q hq => hcnt q (List.mem_cons_of_mem _ hq)), ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < 2 ^ (b - s) := lt_of_lt_of_le (List.mem_range.1 hj₁) hpCnt
      have h2 : j₂ < 2 ^ (b - s) := lt_of_lt_of_le (List.mem_range.1 hj₂) hpCnt
      have hlist : Cslib.Crypto.nonceCTRCounter b s p.1.toList j₁ =
          Cslib.Crypto.nonceCTRCounter b s p.1.toList j₂ := by
        simpa using congrArg Vector.toList heq
      exact (hblkInj h1 h2 hlist).2
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j₁, hj₁, rfl⟩ := hx
      obtain ⟨l, hl, hmem⟩ := List.mem_flatten.1 hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j₂, hj₂, heq⟩ := List.mem_map.1 hmem
      have h1 : j₁ < 2 ^ (b - s) := lt_of_lt_of_le hj₁ hpCnt
      have h2 : j₂ < 2 ^ (b - s) :=
        lt_of_lt_of_le (List.mem_range.1 hj₂) (hcnt q (List.mem_cons_of_mem _ hq))
      have hlist : Cslib.Crypto.nonceCTRCounter b s q.1.toList j₂ =
          Cslib.Crypto.nonceCTRCounter b s p.1.toList j₁ := by
        simpa using congrArg Vector.toList heq
      have hneq := (hblkInj h2 h1 hlist).1
      exact hnonces.1 (List.mem_map.2 ⟨q, hq, hneq⟩)

/-! ## 7. Design-Difference Witnesses and Non-Vacuity Examples -/

/-- Concrete design-difference witness for `nonceCTRCounter` vs SP 800-38A Appendix B.2
`nonceCounters`:
1. `nonceCTRCounter` uses LSB-first `lowBits (b - s) j ++ nonce` starting at `j = 0`, whereas
   `nonceCounters` uses MSB-first `N ++ [j]_m` starting at `j = 1`.
2. Beyond the `nonceCTRValid` bound `j = 2 ^ (b - s)`, `ctrWordCounter` carries into the nonce
   bits (colliding with the next nonce), whereas `incrementLSB` wraps within the counter field. -/
theorem design_diff_nonceCTRCounter_vs_nonceCounters :
    Cslib.Crypto.nonceCTRCounter 4 2 [true, false] 0 ≠
      (nonceCounters (b := 4) #v[true, false] 1 (by decide))[0].toList ∧
    Cslib.Crypto.ctrWordCounter 4 (Cslib.Crypto.nonceCTRCounter 4 2 [false, false] 0) 4 =
      Cslib.Crypto.nonceCTRCounter 4 2 [true, false] 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun l => l[0]?) h
    have hl : (Cslib.Crypto.nonceCTRCounter 4 2 [true, false] 0)[0]? = some false := by decide
    have hr : ((nonceCounters (b := 4) #v[true, false] 1 (by decide))[0].toList)[0]? = some true := by
      rw [List.getElem?_eq_getElem (by simp), Vector.getElem_toList]
      congr 1
      unfold nonceCounters
      dsimp only
      rw [Sp80038a.sequence, Vector.getElem_ofFn, Vector.getElem_cast]
      have h0lt : 0 < 2 := by decide
      change ((#v[true, false] : Vector Bool 2) ++
        binary 1 (4 - ceilDiv 4 2) (by decide))[0] = true
      rw [Vector.getElem_append_left h0lt]
      rfl
    rw [hl, hr] at h0
    cases h0
  · decide

/-! ### Non-vacuity witnesses -/

/-- Concrete non-trivial permutation on `BitString 4`: bitwise complement. -/
private def negBitString4 : Equiv.Perm (Cslib.BitString 4) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Corresponding permutation on `Block 4`. -/
private def negBlock4 : Block 4 → Block 4 := fun v => v.map (!·)

private theorem bitStringToStdBlock_negBitString4 (x : Cslib.BitString 4) :
    bitStringToStdBlock (negBitString4 x) = negBlock4 (bitStringToStdBlock x) := by
  ext i hi; simp [negBitString4, negBlock4]

private theorem bitStringToStdBlockRev_negBitString4 (x : Cslib.BitString 4) :
    bitStringToStdBlockRev (negBitString4 x) = negBlock4 (bitStringToStdBlockRev x) := by
  ext i hi; simp [negBitString4, negBlock4]

/-- Non-vacuity witness for ECB, CBC, full-block CFB, full-block OFB, and full-block CTR
(with `ctrModCounter` aligned to `Sp80038a.increment`) on a concrete 2-block 4-bit input. -/
example :
    let P : Vector (Cslib.BitString 4) 2 :=
      #v[(fun i : Fin 4 => decide (i.val % 2 = 0)), (fun i : Fin 4 => decide (i.val < 2))]
    let iv : Cslib.BitString 4 := fun i : Fin 4 => decide (i.val = 1)
    (List.map bitStringToStdBlock) <$>
        ((Cslib.Crypto.Cipher.ecb (fun _ : Unit => negBitString4)).encrypt () P.toList) =
      pure (ECB_Encryption negBlock4 (P.map bitStringToStdBlock) (by decide)).toList ∧
    (Cslib.Crypto.cbcEncryptBlocks negBitString4 iv P.toList).map bitStringToStdBlock =
      (CBC_Encryption negBlock4 (bitStringToStdBlock iv) (P.map bitStringToStdBlock)
        (by decide)).toList ∧
    (Cslib.Crypto.cfbEncryptBlocks negBitString4 iv P.toList).map bitStringToStdBlock =
      (CFB_Encryption (s := 4) negBlock4 (bitStringToStdBlock iv) (P.map bitStringToStdBlock)
        (by decide)).toList ∧
    (Cslib.Crypto.ofbEncryptBlocks negBitString4 iv P.toList).map bitStringToStdBlock =
      (ofFullBlocks (OFB_Encryption negBlock4 (bitStringToStdBlock iv)
        (toFullBlocks (P.map bitStringToStdBlock) (by decide) (by decide)))).toList ∧
    (Cslib.Crypto.ctrEncryptBlocks negBitString4 Cslib.Crypto.ctrModCounter iv P.toList).map
        bitStringToStdBlockRev =
      (ofFullBlocks (CTR_Encryption negBlock4
        (counters Sp80038a.increment (bitStringToStdBlockRev iv) 2 (by decide))
        (toFullBlocks (P.map bitStringToStdBlockRev) (by decide) (by decide)))).toList := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ecb_encrypt_equiv (fun _ : Unit => negBitString4) bitStringToStdBlock negBlock4 ()
      bitStringToStdBlock_negBitString4 _ (by decide)
  · exact cbcEncryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide)
  · exact cfbEncryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide) (by decide)
  · exact ofbEncryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide) (by decide)
  · exact ctrEncryptBlocks_ctrModCounter_equiv_std_increment
      negBitString4 negBlock4 bitStringToStdBlockRev_negBitString4 _ _ (by decide) (by decide)

/-- Non-vacuity witness for `nonceCTRCipher_encrypt_equiv` on a concrete partial-block message
(6 bits with block size `b = 4`, nonce size `s = 2`, producing 2 blocks with `u = 2`). -/
example :
    let fam : List Bool → List Bool → List Bool := fun _ x => x.map (!·)
    let msg : List Bool := [true, false, true, true, false, true]
    let nonce : List Bool := [true, false]
    let CIPH_K : Block 4 → Block 4 := fun X => ⟨(fam [] X.toList).toArray, by simp [fam]⟩
    let T : Vector (Block 4) (count msg.length 4) :=
      Vector.ofFn fun i : Fin (count msg.length 4) =>
        ⟨(Cslib.Crypto.nonceCTRCounter 4 2 nonce i.val).toArray,
          by simp [Cslib.Crypto.length_nonceCTRCounter (show 2 ≤ 4 by decide)
            (show nonce.length = 2 from rfl)]⟩
    (Cslib.Crypto.nonceCTRCipher fam 4 2).encrypt [] msg () nonce =
      (CTR_Encryption CIPH_K T (Blocks.ofBits 4 msg (by decide))).toBits.toList :=
  nonceCTRCipher_encrypt_equiv (fun _ x => x.map (!·)) 4 2 (by decide) []
    (fun x hx => by simp [hx]) [true, false, true, true, false, true] [true, false]
    (by decide) rfl (by decide)

/-- Non-vacuity witness for `nonceCTRCounter_permittedCounters` on two distinct 2-bit nonces
with 2 blocks each (4-bit counter blocks). -/
example :
    PermittedCounters (b := 4)
      (([(#v[false, false], 2), (#v[false, true], 2)] : List (Vector Bool 2 × Nat)).map fun p =>
        (List.range p.2).map fun j =>
          ⟨(Cslib.Crypto.nonceCTRCounter 4 2 p.1.toList j).toArray,
            by simp [Cslib.Crypto.length_nonceCTRCounter (show 2 ≤ 4 by decide)]⟩) :=
  nonceCTRCounter_permittedCounters (b := 4) (s := 2) (by decide)
    [(#v[false, false], 2), (#v[false, true], 2)] (by decide)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide)

/-- Non-vacuity witness for decryption equivalences across ECB, CBC, full-block CFB, full-block
OFB, full-block CTR, and partial-block `nonceCTRCipher`. -/
example :
    let C : Vector (Cslib.BitString 4) 2 :=
      #v[(fun i : Fin 4 => decide (i.val = 0)), (fun i : Fin 4 => decide (i.val ≥ 2))]
    let iv : Cslib.BitString 4 := fun i : Fin 4 => decide (i.val = 3)
    ((Cslib.Crypto.Cipher.ecb (fun _ : Unit => negBitString4)).decrypt () C.toList).map
        (List.map bitStringToStdBlock) =
      some (ECB_Decryption negBlock4 (C.map bitStringToStdBlock) (by decide)).toList ∧
    (Cslib.Crypto.cbcDecryptBlocks negBitString4 iv C.toList).map bitStringToStdBlock =
      (CBC_Decryption negBlock4 (bitStringToStdBlock iv) (C.map bitStringToStdBlock)
        (by decide)).toList ∧
    (Cslib.Crypto.cfbDecryptBlocks negBitString4 iv C.toList).map bitStringToStdBlock =
      (CFB_Decryption (s := 4) negBlock4 (bitStringToStdBlock iv) (C.map bitStringToStdBlock)
        (by decide)).toList ∧
    (Cslib.Crypto.ofbDecryptBlocks negBitString4 iv C.toList).map bitStringToStdBlock =
      (ofFullBlocks (OFB_Decryption negBlock4 (bitStringToStdBlock iv)
        (toFullBlocks (C.map bitStringToStdBlock) (by decide) (by decide)))).toList ∧
    (Cslib.Crypto.ctrDecryptBlocks negBitString4 Cslib.Crypto.ctrModCounter iv C.toList).map
        bitStringToStdBlock =
      (ofFullBlocks (CTR_Decryption negBlock4
        (Vector.ofFn fun i : Fin 2 => bitStringToStdBlock (Cslib.Crypto.ctrModCounter iv i.val))
        (toFullBlocks (C.map bitStringToStdBlock) (by decide) (by decide)))).toList := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ecb_decrypt_equiv (fun _ : Unit => negBitString4) bitStringToStdBlock negBlock4 ()
      bitStringToStdBlock_negBitString4 _ (by decide)
  · exact cbcDecryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide)
  · exact cfbDecryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide) (by decide)
  · exact ofbDecryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 _ _ (by decide) (by decide)
  · exact ctrDecryptBlocks_equiv bitStringToStdBlock bitStringToStdBlock_add
      negBitString4 negBlock4 bitStringToStdBlock_negBitString4 Cslib.Crypto.ctrModCounter _ _
      (by decide) (by decide)

end SpecEquiv.Sp80038aModes
