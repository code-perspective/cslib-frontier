import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
import CslibFrontier.Crypto.Primitives.MAC.Poly1305
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import Standards.Rfc8439
import Standards.Rfc8439.Lemmas

/-!
# RFC 8439 Specification Equivalence: ChaCha20, Poly1305, and ChaCha20-Poly1305 AEAD

Proves formal equivalence between `CslibFrontier`'s executable RFC 8439 specifications:

* `Cslib.Crypto.ChaCha20` (`CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean`)
* `Cslib.Crypto.Poly1305` (`CslibFrontier/Crypto/Primitives/MAC/Poly1305.lean`)
* `Cslib.Crypto.ChaCha20Poly1305` (`CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean`)

and the normative reference specifications in `Standards.Rfc8439`
(Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0,
commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).

## Summary of results

* **Unconditional equivalences** (up to canonical representation isomorphism):
  * ChaCha20 quarter round (`quarterRound_equiv`), inner double-round (`innerBlock_equiv`),
    initial state (`initState_equiv`), state serialization (`serializeState_equiv`), and
    20-round block function (`chacha20Block_equiv`, `chacha20Block_equiv_word`).
  * Poly1305 key clamping (`clampR_equiv`, `fixedBytesToNatLE_clampR_equiv`),
    MAC (`poly1305Mac_equiv`), and tag verification (`poly1305Verify_equiv`).
  * AEAD one-time Poly1305 key generation (`poly1305KeyGen_equiv`) and 16-byte zero padding
    (`pad16_equiv`).
* **Domain-guarded equivalences** (matching RFC 8439 Section 2.4 / Section 2.8 parameter limits):
  * ChaCha20 keystream (`chacha20Keystream_equiv`, under `counter.toNat + n ≤ 2 ^ 32`) and
    stream encryption/decryption (`chacha20Encrypt_equiv`, under `Standards.Rfc8439.Fits`).
  * AEAD MAC framing (`macInput_equiv`), sealing (`chacha20Poly1305Seal_equiv`,
    `chacha20Poly1305Seal_equiv_aead_tryEncrypt`), and opening (`chacha20Poly1305Open_equiv`,
    `chacha20Poly1305Open_equiv_aead_tryDecrypt`) under
    `plaintext.length ≤ P_MAX ∧ aad.length ≤ A_MAX`.
* **Concrete out-of-domain divergences** (live `origin/main`, pre-fix):
  * `divergence_seal_open_past_P_MAX`: at `pt.length = P_MAX + 32`, `chacha20Poly1305Seal` wraps
    block counter `2 ^ 32` to `0` and leaks `poly1305KeyGen key nonce` verbatim, while
    `chacha20Poly1305Open` returns `some pt` where `AEAD_CHACHA20_POLY1305.tryDecrypt` returns `none`.
  * `divergence_seal_open_past_A_MAX`: at `aad.length = 2 ^ 64`, `chacha20Poly1305Open` returns
    `some []` where `AEAD_CHACHA20_POLY1305.tryDecrypt` returns `none`.
-/

namespace SpecEquiv.Rfc8439ChaCha20Poly1305

open Cslib.Crypto Cslib.Crypto.ChaCha20 Cslib.Crypto.Poly1305 Cslib.Crypto.ChaCha20Poly1305

/-! ## Representation bridges -/

/-- Canonical map from `Cslib.Crypto.Byte` (`Fin 256`) to `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Canonical inverse map from `Standards.Byte` (`BitVec 8`) to `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Map a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Map `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- Map `Cslib.Crypto.FixedBytes n` to `Vector Standards.Byte n`. -/
def toStdVec {n : Nat} (fb : FixedBytes n) : Vector Standards.Byte n :=
  Vector.ofFn fun i => toStdByte (fb i)

/-- Map `Vector Standards.Byte n` to `Cslib.Crypto.FixedBytes n`. -/
def ofStdVec {n : Nat} (v : Vector Standards.Byte n) : FixedBytes n :=
  fun i => ofStdByte v[i]

/-- Map `Cslib.Crypto.ChaCha20.ChaCha20State` to `Standards.Rfc8439.State`. -/
def toStdState (s : ChaCha20State) : Standards.Rfc8439.State :=
  #v[BitVec.ofNat 32 s.w0, BitVec.ofNat 32 s.w1, BitVec.ofNat 32 s.w2, BitVec.ofNat 32 s.w3,
     BitVec.ofNat 32 s.w4, BitVec.ofNat 32 s.w5, BitVec.ofNat 32 s.w6, BitVec.ofNat 32 s.w7,
     BitVec.ofNat 32 s.w8, BitVec.ofNat 32 s.w9, BitVec.ofNat 32 s.w10, BitVec.ofNat 32 s.w11,
     BitVec.ofNat 32 s.w12, BitVec.ofNat 32 s.w13, BitVec.ofNat 32 s.w14, BitVec.ofNat 32 s.w15]

/-- Map `Cslib.Crypto.ChaCha20.QuarterRoundWords` to a 4-tuple of `Standards.Rfc8439.Word`. -/
def toStdQR (q : QuarterRoundWords) :
    Standards.Rfc8439.Word × Standards.Rfc8439.Word ×
      Standards.Rfc8439.Word × Standards.Rfc8439.Word :=
  (BitVec.ofNat 32 q.a, BitVec.ofNat 32 q.b, BitVec.ofNat 32 q.c, BitVec.ofNat 32 q.d)

/-- `ofStdByte` is a left inverse of `toStdByte`. -/
@[local simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    ofStdByte (toStdByte b) = b := by
  simp [ofStdByte, toStdByte]

/-- `toStdByte` is a left inverse of `ofStdByte`. -/
@[local simp] theorem toStdByte_ofStdByte (b : Standards.Byte) :
    toStdByte (ofStdByte b) = b := by
  simp [ofStdByte, toStdByte]

/-- `toStdByte` is injective. -/
theorem toStdByte_injective : Function.Injective toStdByte :=
  Function.LeftInverse.injective ofStdByte_toStdByte

/-- `ofStdBytes` is a left inverse of `toStdBytes`. -/
@[local simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

/-- `toStdBytes` is a left inverse of `ofStdBytes`. -/
@[local simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

/-- `toStdBytes` is injective. -/
theorem toStdBytes_injective : Function.Injective toStdBytes :=
  Function.LeftInverse.injective ofStdBytes_toStdBytes

/-- `ofStdVec` is a left inverse of `toStdVec`. -/
@[local simp] theorem ofStdVec_toStdVec {n : Nat} (fb : FixedBytes n) :
    ofStdVec (toStdVec fb) = fb := by
  funext i
  simp [ofStdVec, toStdVec]

/-- `toStdVec` is a left inverse of `ofStdVec`. -/
@[local simp] theorem toStdVec_ofStdVec {n : Nat} (v : Vector Standards.Byte n) :
    toStdVec (ofStdVec v) = v := by
  apply Vector.ext
  intro i hi
  simp [ofStdVec, toStdVec]

/-- `toStdVec` is injective. -/
theorem toStdVec_injective {n : Nat} : Function.Injective (@toStdVec n) :=
  Function.LeftInverse.injective ofStdVec_toStdVec

@[local simp] private theorem toNat_toStdByte (b : Cslib.Crypto.Byte) :
    (toStdByte b).toNat = b.val := rfl

@[local simp] private theorem toStdByte_zero : toStdByte 0 = 0 := rfl

@[local simp] private theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := List.length_map _

@[local simp] private theorem toStdBytes_nil : toStdBytes [] = [] := rfl

@[local simp] private theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[local simp] private theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := List.map_append ..

@[local simp] private theorem toStdBytes_replicate (n : Nat) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) := List.map_replicate ..

@[local simp] private theorem toStdBytes_take (n : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.take n) = (toStdBytes bs).take n := List.map_take ..

@[local simp] private theorem toStdBytes_drop (n : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.drop n) = (toStdBytes bs).drop n := List.map_drop ..

@[local simp] private theorem getElem_toStdBytes (bs : List Cslib.Crypto.Byte) (i : Nat)
    (hi : i < (toStdBytes bs).length) :
    (toStdBytes bs)[i] = toStdByte (bs[i]'(by simpa using hi)) := List.getElem_map ..

@[local simp] private theorem getElem_toStdVec {n : Nat} (fb : FixedBytes n) (i : Nat)
    (hi : i < n) : (toStdVec fb)[i] = toStdByte (fb ⟨i, hi⟩) := by
  simp [toStdVec]

private theorem toList_toStdVec {n : Nat} (fb : FixedBytes n) :
    (toStdVec fb).toList = toStdBytes fb.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [FixedBytes.toList]

private theorem toStdByte_xorByte (a b : Cslib.Crypto.Byte) :
    toStdByte (xorByte a b) = toStdByte a ^^^ toStdByte b := by
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte, xorByte, BitVec.toNat_xor]

private theorem natOfBytesLE_toStdBytes (bs : List Cslib.Crypto.Byte) :
    Standards.natOfBytesLE (toStdBytes bs) = bytesToNatLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold Standards.natOfBytesLE at ih ⊢
    simp [bytesToNatLE, ih]

private theorem toStdVec_natToFixedBytesLE (n x : Nat) :
    toStdVec (natToFixedBytesLE n x) = Standards.bytesLE (n := n) (BitVec.ofNat (8 * n) x) := by
  apply Vector.ext
  intro i hi
  apply BitVec.eq_of_toNat_eq
  simp only [getElem_toStdVec, toNat_toStdByte, natToFixedBytesLE, Standards.bytesLE,
    Vector.getElem_ofFn, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * n) = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (8 * (n - 1 - i))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-! ## ChaCha20 equivalences (RFC 8439 Sections 2.1–2.4) -/

private theorem ofNat_rotl32 (x k : Nat) (hk : k < 32) :
    BitVec.ofNat 32 (rotl32 x k) = (BitVec.ofNat 32 x).rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases hi : i < 32
  · simp only [rotl32, show (0x100000000 : Nat) = 2 ^ 32 from by decide,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_rotateLeft,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have hkmod : k % 32 = k := Nat.mod_eq_of_lt hk
    by_cases hlt : i < k
    · have hge : ¬ (k ≤ i) := by omega
      have h2 : 32 - k + i < 32 := by omega
      simp [hi, hge, hlt, hkmod, h2]
    · have hge : k ≤ i := by omega
      have h2 : ¬ (32 - k + i < 32) := by omega
      have h3 : i - k < 32 := by omega
      simp [hi, hge, hlt, hkmod, h2, h3]
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

/-- **RFC 8439 Section 2.1**: `ChaCha20.quarterRound` equals `Standards.Rfc8439.quarterRound`. -/
theorem quarterRound_equiv (a b c d : Nat) :
    toStdQR (ChaCha20.quarterRound a b c d) =
      Standards.Rfc8439.quarterRound
        (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
        (BitVec.ofNat 32 c) (BitVec.ofNat 32 d) := by
  have hpow : (0x100000000 : Nat) = 2 ^ 32 := by decide
  have hadd (u v : Nat) :
      BitVec.ofNat 32 ((u + v) % 0x100000000) = BitVec.ofNat 32 u + BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp [hpow, Nat.add_mod]
  have hmod (u : Nat) : BitVec.ofNat 32 (u % 0x100000000) = BitVec.ofNat 32 u := by
    apply BitVec.eq_of_toNat_eq
    simp [hpow]
  have hxor (u v : Nat) :
      BitVec.ofNat 32 (u ^^^ v) = BitVec.ofNat 32 u ^^^ BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_xor]
  unfold ChaCha20.quarterRound Standards.Rfc8439.quarterRound toStdQR
  dsimp only [Id.run, pure, Pure.pure, bind, Bind.bind]
  simp only [ofNat_rotl32 _ 16 (by decide), ofNat_rotl32 _ 12 (by decide),
    ofNat_rotl32 _ 8 (by decide), ofNat_rotl32 _ 7 (by decide),
    hadd, hxor, hmod]

private theorem quarterRound_std_eq (a b c d : Nat) :
    Standards.Rfc8439.quarterRound
      (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 c) (BitVec.ofNat 32 d) =
    let q := ChaCha20.quarterRound a b c d
    (BitVec.ofNat 32 q.a, BitVec.ofNat 32 q.b, BitVec.ofNat 32 q.c, BitVec.ofNat 32 q.d) :=
  (quarterRound_equiv a b c d).symm

private theorem column_diag_vec
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Standards.Rfc8439.Word) :
    Standards.Rfc8439.diagonalRound (Standards.Rfc8439.columnRound
      #v[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]) =
    let (c0a, c0b, c0c, c0d) := Standards.Rfc8439.quarterRound v0 v4 v8 v12
    let (c1a, c1b, c1c, c1d) := Standards.Rfc8439.quarterRound v1 v5 v9 v13
    let (c2a, c2b, c2c, c2d) := Standards.Rfc8439.quarterRound v2 v6 v10 v14
    let (c3a, c3b, c3c, c3d) := Standards.Rfc8439.quarterRound v3 v7 v11 v15
    let (d0a, d0b, d0c, d0d) := Standards.Rfc8439.quarterRound c0a c1b c2c c3d
    let (d1a, d1b, d1c, d1d) := Standards.Rfc8439.quarterRound c1a c2b c3c c0d
    let (d2a, d2b, d2c, d2d) := Standards.Rfc8439.quarterRound c2a c3b c0c c1d
    let (d3a, d3b, d3c, d3d) := Standards.Rfc8439.quarterRound c3a c0b c1c c2d
    #v[d0a, d1a, d2a, d3a, d3b, d0b, d1b, d2b, d2c, d3c, d0c, d1c, d1d, d2d, d3d, d0d] := by
  rcases h0 : Standards.Rfc8439.quarterRound v0 v4 v8 v12 with ⟨c0a, c0b, c0c, c0d⟩
  rcases h1 : Standards.Rfc8439.quarterRound v1 v5 v9 v13 with ⟨c1a, c1b, c1c, c1d⟩
  rcases h2 : Standards.Rfc8439.quarterRound v2 v6 v10 v14 with ⟨c2a, c2b, c2c, c2d⟩
  rcases h3 : Standards.Rfc8439.quarterRound v3 v7 v11 v15 with ⟨c3a, c3b, c3c, c3d⟩
  rcases h4 : Standards.Rfc8439.quarterRound c0a c1b c2c c3d with ⟨d0a, d0b, d0c, d0d⟩
  rcases h5 : Standards.Rfc8439.quarterRound c1a c2b c3c c0d with ⟨d1a, d1b, d1c, d1d⟩
  rcases h6 : Standards.Rfc8439.quarterRound c2a c3b c0c c1d with ⟨d2a, d2b, d2c, d2d⟩
  rcases h7 : Standards.Rfc8439.quarterRound c3a c0b c1c c2d with ⟨d3a, d3b, d3c, d3d⟩
  apply Vector.ext
  intro i hi
  have hmem : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp [Standards.Rfc8439.diagonalRound, Standards.Rfc8439.columnRound,
      Standards.Rfc8439.QUARTERROUND, h0, h1, h2, h3, h4, h5, h6, h7]

/-- **RFC 8439 Sections 2.2 & 2.3.1**: `ChaCha20.innerBlock` equals one column round followed by
one diagonal round in `Standards.Rfc8439` (and `Standards.Rfc8439.Pseudocode.inner_block`). -/
theorem innerBlock_equiv (s : ChaCha20State) :
    toStdState (ChaCha20.innerBlock s) =
      Standards.Rfc8439.diagonalRound (Standards.Rfc8439.columnRound (toStdState s)) := by
  unfold toStdState ChaCha20.innerBlock
  rw [column_diag_vec]
  simp only [quarterRound_std_eq]

private theorem iterInnerBlock_equiv (n : Nat) (s : ChaCha20State) :
    toStdState (ChaCha20.iterInnerBlock n s) =
      (Standards.Rfc8439.diagonalRound ∘ Standards.Rfc8439.columnRound)^[n]
        (toStdState s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ChaCha20.iterInnerBlock, Function.iterate_succ_apply, Function.comp_apply,
      ih, innerBlock_equiv]

private theorem addState_equiv (s t : ChaCha20State) :
    toStdState (ChaCha20.addState s t) = toStdState s + toStdState t := by
  have hadd (u v : Nat) :
      BitVec.ofNat 32 ((u + v) % 0x100000000) = BitVec.ofNat 32 u + BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    have hpow : (0x100000000 : Nat) = 2 ^ 32 := by decide
    simp [hpow, Nat.add_mod]
  apply Vector.ext
  intro i hi
  have hmem : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp [ChaCha20.addState, toStdState, hadd]

private theorem loadLE32_eq_words {m : Nat} (fb : FixedBytes (4 * m)) (j : Nat) (hj : j < m)
    (b0 b1 b2 b3 : Cslib.Crypto.Byte)
    (h0 : b0 = fb ⟨4 * j, by omega⟩)
    (h1 : b1 = fb ⟨4 * j + 1, by omega⟩)
    (h2 : b2 = fb ⟨4 * j + 2, by omega⟩)
    (h3 : b3 = fb ⟨4 * j + 3, by omega⟩) :
    BitVec.ofNat 32 (loadLE32 b0 b1 b2 b3) =
      (Standards.Rfc8439.words (toStdVec fb))[j] := by
  subst h0; subst h1; subst h2; subst h3
  have hblk : (Standards.block 4 (toStdVec fb).toList ⟨j, by simp; omega⟩).toList =
      [toStdByte (fb ⟨4 * j, by omega⟩),
       toStdByte (fb ⟨4 * j + 1, by omega⟩),
       toStdByte (fb ⟨4 * j + 2, by omega⟩),
       toStdByte (fb ⟨4 * j + 3, by omega⟩)] := by
    refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
    simp only [Standards.toList_block, List.getElem_take, List.getElem_drop,
      Vector.getElem_toList, getElem_toStdVec]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  simp only [Standards.Rfc8439.words, Vector.getElem_ofFn, hblk,
    Standards.natOfBytesLE, List.foldr_cons, List.foldr_nil, toNat_toStdByte, loadLE32,
    Nat.mul_zero, Nat.add_zero]

private theorem vec16_eq {α : Type}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15) :
    #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] =
      #v[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

/-- **RFC 8439 Section 2.3**: `ChaCha20.initState` equals `Standards.Rfc8439.setup`. -/
theorem initState_equiv (key : FixedBytes 32) (counter : Nat) (nonce : FixedBytes 12) :
    toStdState (ChaCha20.initState key counter nonce) =
      Standards.Rfc8439.setup (toStdVec key) (BitVec.ofNat 32 counter) (toStdVec nonce) := by
  have hmod : BitVec.ofNat 32 (counter % 0x100000000) = BitVec.ofNat 32 counter := by
    apply BitVec.eq_of_toNat_eq
    have hpow : (0x100000000 : Nat) = 2 ^ 32 := by decide
    simp [hpow]
  have hk0 := loadLE32_eq_words (m := 8) key 0 (by decide)
    (key ⟨0, by decide⟩) (key ⟨1, by decide⟩) (key ⟨2, by decide⟩) (key ⟨3, by decide⟩) rfl rfl rfl rfl
  have hk1 := loadLE32_eq_words (m := 8) key 1 (by decide)
    (key ⟨4, by decide⟩) (key ⟨5, by decide⟩) (key ⟨6, by decide⟩) (key ⟨7, by decide⟩) rfl rfl rfl rfl
  have hk2 := loadLE32_eq_words (m := 8) key 2 (by decide)
    (key ⟨8, by decide⟩) (key ⟨9, by decide⟩) (key ⟨10, by decide⟩) (key ⟨11, by decide⟩) rfl rfl rfl rfl
  have hk3 := loadLE32_eq_words (m := 8) key 3 (by decide)
    (key ⟨12, by decide⟩) (key ⟨13, by decide⟩) (key ⟨14, by decide⟩) (key ⟨15, by decide⟩) rfl rfl rfl rfl
  have hk4 := loadLE32_eq_words (m := 8) key 4 (by decide)
    (key ⟨16, by decide⟩) (key ⟨17, by decide⟩) (key ⟨18, by decide⟩) (key ⟨19, by decide⟩) rfl rfl rfl rfl
  have hk5 := loadLE32_eq_words (m := 8) key 5 (by decide)
    (key ⟨20, by decide⟩) (key ⟨21, by decide⟩) (key ⟨22, by decide⟩) (key ⟨23, by decide⟩) rfl rfl rfl rfl
  have hk6 := loadLE32_eq_words (m := 8) key 6 (by decide)
    (key ⟨24, by decide⟩) (key ⟨25, by decide⟩) (key ⟨26, by decide⟩) (key ⟨27, by decide⟩) rfl rfl rfl rfl
  have hk7 := loadLE32_eq_words (m := 8) key 7 (by decide)
    (key ⟨28, by decide⟩) (key ⟨29, by decide⟩) (key ⟨30, by decide⟩) (key ⟨31, by decide⟩) rfl rfl rfl rfl
  have hn0 := loadLE32_eq_words (m := 3) nonce 0 (by decide)
    (nonce ⟨0, by decide⟩) (nonce ⟨1, by decide⟩) (nonce ⟨2, by decide⟩) (nonce ⟨3, by decide⟩) rfl rfl rfl rfl
  have hn1 := loadLE32_eq_words (m := 3) nonce 1 (by decide)
    (nonce ⟨4, by decide⟩) (nonce ⟨5, by decide⟩) (nonce ⟨6, by decide⟩) (nonce ⟨7, by decide⟩) rfl rfl rfl rfl
  have hn2 := loadLE32_eq_words (m := 3) nonce 2 (by decide)
    (nonce ⟨8, by decide⟩) (nonce ⟨9, by decide⟩) (nonce ⟨10, by decide⟩) (nonce ⟨11, by decide⟩) rfl rfl rfl rfl
  exact vec16_eq rfl rfl rfl rfl hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hmod hn0 hn1 hn2

private theorem toStdBytes_storeLE32 (x : Nat) :
    toStdBytes (ChaCha20.storeLE32 x) = (Standards.bytesLE (n := 4) (BitVec.ofNat 32 x)).toList := by
  have hnat : toStdVec (natToFixedBytesLE 4 x) = Standards.bytesLE (n := 4) (BitVec.ofNat 32 x) :=
    toStdVec_natToFixedBytesLE 4 x
  rw [← hnat, toList_toStdVec]
  congr 1
  simp [ChaCha20.storeLE32, natToFixedBytesLE, FixedBytes.toList, List.ofFn_succ]

private theorem getElem_toStdBytes_storeLE32 (x k : Nat) (hk : k < 4) :
    (toStdBytes (ChaCha20.storeLE32 x))[k]'(by simp [ChaCha20.storeLE32]; omega) =
      (Standards.bytesLE (n := 4) (BitVec.ofNat 32 x))[k] := by
  have h := congrArg (·[k]?) (toStdBytes_storeLE32 x)
  simp only [List.getElem?_eq_getElem (by simp [ChaCha20.storeLE32]; omega :
      k < (toStdBytes (ChaCha20.storeLE32 x)).length),
    List.getElem?_eq_getElem (by simp; omega :
      k < (Standards.bytesLE (n := 4) (BitVec.ofNat 32 x)).toList.length),
    Vector.getElem_toList, Option.some.injEq] at h
  exact h

private theorem getElem_append_four {α : Type} (l0 l1 : List α) (h0 : l0.length = 4)
    (i : Nat) (hi : i < (l0 ++ l1).length) :
    (l0 ++ l1)[i] = if h : i < 4 then l0[i]'(by omega) else l1[i - 4]'(by simp at hi; omega) := by
  rw [List.getElem_append]
  simp only [h0]

/-- **RFC 8439 Section 2.3**: `ChaCha20.serializeState` equals `Standards.Rfc8439.serialize`. -/
theorem serializeState_equiv (s : ChaCha20State) :
    toStdBytes (ChaCha20.serializeState s) = (Standards.Rfc8439.serialize (toStdState s)).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi64 : i < 16 * 4 := by simpa using hi
  have hrhs :
      (Standards.Rfc8439.serialize (toStdState s)).toList[i] =
        (Standards.bytesLE (n := 4) ((toStdState s)[i / 4]'(by omega)))[i % 4]'(by omega) := by
    rw [Vector.getElem_toList]
    unfold Standards.Rfc8439.serialize
    rw [Vector.getElem_flatten (xss := (toStdState s).map (Standards.bytesLE (n := 4))) (i := i)
      (hi := hi64), Vector.getElem_map]
  rw [hrhs]
  have hlen (x : Nat) : (toStdBytes (ChaCha20.storeLE32 x)).length = 4 := by
    simp [ChaCha20.storeLE32]
  have hq : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨ i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨
      i / 4 = 7 ∨ i / 4 = 8 ∨ i / 4 = 9 ∨ i / 4 = 10 ∨ i / 4 = 11 ∨ i / 4 = 12 ∨ i / 4 = 13 ∨
      i / 4 = 14 ∨ i / 4 = 15 := by omega
  unfold ChaCha20.serializeState
  simp only [toStdBytes_append, List.append_assoc]
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;>
  · simp only [hq, toStdState, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, ← getElem_toStdBytes_storeLE32 _ (i % 4) (by omega)]
    repeat (rw [getElem_append_four _ _ (hlen _)]; split <;> try first | (exfalso; omega) | (congr 1; omega))

/-- **RFC 8439 Section 2.3**: `ChaCha20.chacha20Block` equals `Standards.Rfc8439.blockFunction`
(with `ℕ` counter reduced modulo `2 ^ 32`). -/
theorem chacha20Block_equiv (key : FixedBytes 32) (counter : Nat) (nonce : FixedBytes 12) :
    toStdBytes (ChaCha20.chacha20Block key counter nonce) =
      (Standards.Rfc8439.blockFunction (toStdVec key) (BitVec.ofNat 32 counter)
        (toStdVec nonce)).toList := by
  rw [Standards.Rfc8439.blockFunction_eq]
  unfold ChaCha20.chacha20Block
  rw [serializeState_equiv, addState_equiv, iterInnerBlock_equiv, initState_equiv]
  have hcomm :
      (Standards.Rfc8439.diagonalRound ∘ Standards.Rfc8439.columnRound)^[10]
          (Standards.Rfc8439.setup (toStdVec key) (BitVec.ofNat 32 counter) (toStdVec nonce)) +
        Standards.Rfc8439.setup (toStdVec key) (BitVec.ofNat 32 counter) (toStdVec nonce) =
      Standards.Rfc8439.setup (toStdVec key) (BitVec.ofNat 32 counter) (toStdVec nonce) +
        (Standards.Rfc8439.diagonalRound ∘ Standards.Rfc8439.columnRound)^[10]
          (Standards.Rfc8439.setup (toStdVec key) (BitVec.ofNat 32 counter) (toStdVec nonce)) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_add]
    exact BitVec.add_comm ..
  exact congrArg (fun st => (Standards.Rfc8439.serialize st).toList) hcomm

/-- **RFC 8439 Section 2.3** (typed 32-bit counter form): `ChaCha20.chacha20Block` equals
`Standards.Rfc8439.blockFunction`. -/
theorem chacha20Block_equiv_word (key : FixedBytes 32) (counter : Standards.Rfc8439.Word)
    (nonce : FixedBytes 12) :
    toStdBytes (ChaCha20.chacha20Block key counter.toNat nonce) =
      (Standards.Rfc8439.blockFunction (toStdVec key) counter (toStdVec nonce)).toList := by
  simpa using chacha20Block_equiv key counter.toNat nonce

private theorem getElem_chacha20Keystream (key : FixedBytes 32) (nonce : FixedBytes 12)
    (blocks counter i : Nat) (hi : i < (chacha20Keystream key nonce blocks counter).length) :
    (chacha20Keystream key nonce blocks counter)[i] =
      (chacha20Block key (counter + i / 64) nonce)[i % 64]'(by rw [length_chacha20Block]; omega) := by
  induction blocks generalizing counter i with
  | zero => simp [chacha20Keystream] at hi
  | succ n ih =>
    simp only [chacha20Keystream]
    rw [List.getElem_append]
    split
    next h64 =>
      rw [length_chacha20Block] at h64
      have hdiv : i / 64 = 0 := by omega
      have hmod : i % 64 = i := by omega
      simp only [hdiv, Nat.add_zero, hmod]
    next h64 =>
      simp only [length_chacha20Block] at h64 ⊢
      have hi' : i - 64 < (chacha20Keystream key nonce n (counter + 1)).length := by
        simp only [length_chacha20Keystream] at hi ⊢
        omega
      rw [ih (counter + 1) (i - 64) hi']
      have hdiv : counter + 1 + (i - 64) / 64 = counter + i / 64 := by omega
      have hmod : (i - 64) % 64 = i % 64 := by omega
      simp only [hdiv, hmod]

/-- **RFC 8439 Section 2.4** (keystream): `ChaCha20.chacha20Keystream` equals
`Standards.Rfc8439.keystream` whenever the `n` block counters fit in 32 bits. -/
theorem chacha20Keystream_equiv (key : FixedBytes 32) (counter : Standards.Rfc8439.Word)
    (nonce : FixedBytes 12) (n : Nat) (h : counter.toNat + n ≤ 2 ^ 32) :
    toStdBytes (ChaCha20.chacha20Keystream key nonce n counter.toNat) =
      (Standards.Rfc8439.keystream (toStdVec key) counter (toStdVec nonce) n h).toList := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  have hi_ks : i < (chacha20Keystream key nonce n counter.toNat).length := by simpa using hi
  have hi_n : i < n * 64 := by
    rw [length_chacha20Keystream] at hi_ks
    omega
  rw [getElem_toStdBytes, getElem_chacha20Keystream]
  simp only [Standards.Rfc8439.keystream, Vector.getElem_toList, Vector.getElem_flatten,
    Vector.getElem_ofFn]
  have hblk := chacha20Block_equiv key (counter.toNat + i / 64) nonce
  have hget := congrArg (·[i % 64]?) hblk
  have hmod_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
  simp only [List.getElem?_eq_getElem (by simp; omega :
      i % 64 < (toStdBytes (chacha20Block key (counter.toNat + i / 64) nonce)).length),
    List.getElem?_eq_getElem (by simp; omega :
      i % 64 < (Standards.Rfc8439.blockFunction (toStdVec key)
        (BitVec.ofNat 32 (counter.toNat + i / 64)) (toStdVec nonce)).toList.length),
    getElem_toStdBytes, Vector.getElem_toList, Option.some.injEq] at hget
  rw [hget]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT]
  exact Nat.mod_eq_of_lt (by omega)

/-- **RFC 8439 Section 2.4**: `ChaCha20.chacha20Encrypt` equals `Standards.Rfc8439.ChaCha20`
(and `Standards.Rfc8439.Pseudocode.chacha20_encrypt`) whenever the message fits without
overflowing the 32-bit block counter (`Standards.Rfc8439.Fits`). -/
theorem chacha20Encrypt_equiv (key : FixedBytes 32) (counter : Standards.Rfc8439.Word)
    (nonce : FixedBytes 12) (plaintext : List Cslib.Crypto.Byte)
    (h : Standards.Rfc8439.Fits counter (toStdBytes plaintext).length) :
    toStdBytes (ChaCha20.chacha20Encrypt key counter.toNat nonce plaintext) =
      (Standards.Rfc8439.ChaCha20 (toStdVec key) counter (toStdVec nonce)
        (toStdBytes plaintext) h).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi_pt : i < plaintext.length := by simpa using hi
  rw [getElem_toStdBytes, Vector.getElem_toList, Standards.Rfc8439.getElem_ChaCha20]
  unfold ChaCha20.chacha20Encrypt xorBytes
  rw [List.getElem_zipWith, toStdByte_xorByte, getElem_chacha20Keystream, getElem_toStdBytes,
    BitVec.xor_comm]
  congr 1
  have hblk := chacha20Block_equiv key (counter.toNat + i / 64) nonce
  have hget := congrArg (·[i % 64]?) hblk
  simp only [List.getElem?_eq_getElem (by simp; omega :
      i % 64 < (toStdBytes (chacha20Block key (counter.toNat + i / 64) nonce)).length),
    List.getElem?_eq_getElem (by simp; omega :
      i % 64 < (Standards.Rfc8439.blockFunction (toStdVec key)
        (BitVec.ofNat 32 (counter.toNat + i / 64)) (toStdVec nonce)).toList.length),
    getElem_toStdBytes, Vector.getElem_toList, Option.some.injEq] at hget
  rw [hget]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hfit : 64 * counter.toNat + plaintext.length ≤ 64 * 2 ^ 32 := by simpa [Standards.Rfc8439.Fits] using h
  have hlt1 : counter.toNat + i / 64 < 2 ^ 32 := by omega
  have hlt2 : i / 64 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]

/-! ## Poly1305 equivalences (RFC 8439 Section 2.5) -/

/-- **RFC 8439 Section 2.5**: `Poly1305.clampR` equals `Standards.Rfc8439.clamped`. -/
theorem clampR_equiv (r : FixedBytes 16) :
    toStdVec (Poly1305.clampR r) = Standards.Rfc8439.clamped (toStdVec r) := by
  apply Vector.ext
  intro i hi
  apply BitVec.eq_of_toNat_eq
  have hfull : ∀ b : Cslib.Crypto.Byte, b.val &&& 0xff = b.val := by
    intro b
    have hlt : b.val < 2 ^ 8 := b.isLt
    exact Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_and]
      by_cases hk : k < 8
      · have : (0xff : Nat).testBit k = true := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [this]
      · have hle : 8 ≤ k := by omega
        simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))]
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp [Poly1305.clampR, Poly1305.clampMask, Standards.Rfc8439.clamped, BitVec.toNat_and, hfull]

/-- **RFC 8439 Section 2.5.1**: `fixedBytesToNatLE (clampR r)` equals
`Standards.Rfc8439.Pseudocode.clamp (natOfBytesLE (toStdVec r).toList)`. -/
theorem fixedBytesToNatLE_clampR_equiv (r : FixedBytes 16) :
    fixedBytesToNatLE (Poly1305.clampR r) =
      Standards.Rfc8439.Pseudocode.clamp (Standards.natOfBytesLE (toStdVec r).toList) := by
  rw [Standards.Rfc8439.clamp_eq, ← clampR_equiv, toList_toStdVec,
    natOfBytesLE_toStdBytes, bytesToNatLE_toList]

private theorem blocks_eq_cons_drop {m : Standards.Bytes} (hne : m ≠ []) :
    Standards.Rfc8439.blocks m = m.take 16 :: Standards.Rfc8439.blocks (m.drop 16) := by
  have hlen : 0 < m.length := List.length_pos_iff.2 hne
  have hceil : Standards.ceilDiv m.length 16 = Standards.ceilDiv (m.drop 16).length 16 + 1 := by
    simp only [Standards.ceilDiv, List.length_drop]
    omega
  refine List.ext_getElem (by simp [Standards.Rfc8439.length_blocks, hceil]) fun i hi _ => ?_
  rw [Standards.Rfc8439.getElem_blocks]
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem_cons_succ, Standards.Rfc8439.getElem_blocks, List.drop_drop]
    congr 2
    omega

private theorem poly1305Loop_eq_foldl (r acc : Nat) (msg : List Cslib.Crypto.Byte) :
    Poly1305.poly1305Loop r ((msg.length + 15) / 16) acc msg =
      (Standards.Rfc8439.blocks (toStdBytes msg)).foldl
        (fun a blk => (a + Standards.Rfc8439.value blk) * r % Standards.Rfc8439.P) acc := by
  generalize hn : (msg.length + 15) / 16 = n
  induction n generalizing acc msg with
  | zero =>
    have hnil : msg = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [Poly1305.poly1305Loop, Standards.Rfc8439.blocks, Standards.ceilDiv]
  | succ n ih =>
    have hne : msg ≠ [] := by
      intro hnil
      subst hnil
      simp at hn
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hdrop_n : (((b :: bs).drop 16).length + 15) / 16 = n := by
      simp only [List.length_drop, List.length_cons] at hn ⊢
      omega
    have hstd_ne : toStdBytes (b :: bs) ≠ [] := by simp
    rw [blocks_eq_cons_drop hstd_ne, List.foldl_cons, ← toStdBytes_take, ← toStdBytes_drop]
    have hstep :
        Poly1305.poly1305Loop r (n + 1) acc (b :: bs) =
          Poly1305.poly1305Loop r n
            (((acc + (bytesToNatLE ((b :: bs).take 16) + 256 ^ ((b :: bs).take 16).length)) * r) %
              poly1305Prime)
            ((b :: bs).drop 16) := rfl
    have hval :
        Standards.Rfc8439.value (toStdBytes ((b :: bs).take 16)) =
          bytesToNatLE ((b :: bs).take 16) + 256 ^ ((b :: bs).take 16).length := by
      unfold Standards.Rfc8439.value
      rw [natOfBytesLE_toStdBytes, length_toStdBytes, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [hstep, ih _ ((b :: bs).drop 16) hdrop_n, hval]
    rfl

/-- **RFC 8439 Section 2.5**: `Poly1305.poly1305Mac` equals `Standards.Rfc8439.Poly1305`
(and `Standards.Rfc8439.Pseudocode.poly1305_mac`) unconditionally for all keys and messages. -/
theorem poly1305Mac_equiv (key : FixedBytes 32) (msg : List Cslib.Crypto.Byte) :
    toStdVec (Poly1305.poly1305Mac key msg) =
      Standards.Rfc8439.Poly1305 (toStdVec key) (toStdBytes msg) := by
  rw [Standards.Rfc8439.Poly1305_eq]
  unfold Poly1305.poly1305Mac Poly1305.poly1305TagNat
  rw [toStdVec_natToFixedBytesLE]
  have hmod128 (x : Nat) : BitVec.ofNat 128 (x % 2 ^ 128) = BitVec.ofNat 128 x := by
    apply BitVec.eq_of_toNat_eq
    simp
  have htake16 : (toStdVec key).toList.take 16 = (toStdVec (keyR key)).toList := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [Poly1305.keyR]
  have hdrop16 : (toStdVec key).toList.drop 16 = (toStdVec (keyS key)).toList := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [Poly1305.keyS]
  have hr : bytesToNatLE (clampR (keyR key)).toList = Standards.Rfc8439.r (toStdVec key) := by
    rw [bytesToNatLE_toList, fixedBytesToNatLE_clampR_equiv, Standards.Rfc8439.r, htake16]
  have hs : bytesToNatLE (keyS key).toList = Standards.Rfc8439.s (toStdVec key) := by
    rw [Standards.Rfc8439.s, hdrop16, toList_toStdVec, natOfBytesLE_toStdBytes]
  have hnat :
      poly1305Loop (bytesToNatLE (clampR (keyR key)).toList) ((msg.length + 15) / 16) 0 msg +
          bytesToNatLE (keyS key).toList =
        Standards.Rfc8439.accumulate (Standards.Rfc8439.r (toStdVec key))
            (Standards.Rfc8439.blocks (toStdBytes msg)) +
          Standards.Rfc8439.s (toStdVec key) := by
    rw [hr, hs, poly1305Loop_eq_foldl, Standards.Rfc8439.accumulate]
  exact congrArg (Standards.bytesLE (n := 16)) ((hmod128 _).trans (congrArg (BitVec.ofNat 128) hnat))

/-- **RFC 8439 Section 2.5** (verification): `Poly1305.poly1305Verify` accepts a tag if and only if
it equals `Standards.Rfc8439.Poly1305`. -/
theorem poly1305Verify_equiv (key : FixedBytes 32) (msg : List Cslib.Crypto.Byte)
    (tag : FixedBytes 16) :
    Poly1305.poly1305Verify key msg tag = true ↔
      toStdVec tag = Standards.Rfc8439.Poly1305 (toStdVec key) (toStdBytes msg) := by
  rw [poly1305Verify_eq_true_iff, ← poly1305Mac_equiv]
  exact ⟨fun h => by rw [h], fun h => (toStdVec_injective h).symm⟩

/-! ## ChaCha20-Poly1305 AEAD equivalences (RFC 8439 Sections 2.6–2.8) -/

/-- **RFC 8439 Section 2.6**: `ChaCha20Poly1305.poly1305KeyGen` equals `Standards.Rfc8439.oneTimeKey`
(and `Standards.Rfc8439.Pseudocode.poly1305_key_gen`). -/
theorem poly1305KeyGen_equiv (key : FixedBytes 32) (nonce : FixedBytes 12) :
    toStdVec (ChaCha20Poly1305.poly1305KeyGen key nonce) =
      Standards.Rfc8439.oneTimeKey (toStdVec key) (toStdVec nonce) := by
  have hblk : toStdBytes (chacha20Block key 0 nonce) =
      (Standards.Rfc8439.blockFunction (toStdVec key) 0 (toStdVec nonce)).toList := by
    simpa using chacha20Block_equiv_word key 0 nonce
  apply Vector.ext
  intro i hi
  simp only [getElem_toStdVec, ChaCha20Poly1305.poly1305KeyGen, Standards.Rfc8439.oneTimeKey,
    Standards.getElem_first, Vector.getElem_toList]
  have hi64 : i < (chacha20Block key 0 nonce).length := by
    rw [length_chacha20Block]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi64, Option.getD_some]
  have hget := congrArg (·[i]?) hblk
  rw [List.getElem?_eq_getElem (by simpa using hi64 : i < (toStdBytes (chacha20Block key 0 nonce)).length),
    List.getElem?_eq_getElem (by simp; omega :
      i < (Standards.Rfc8439.blockFunction (toStdVec key) 0 (toStdVec nonce)).toList.length),
    Option.some.injEq] at hget
  simpa [getElem_toStdBytes] using hget

/-- **RFC 8439 Section 2.8**: `ChaCha20Poly1305.pad16` equals `Standards.Rfc8439.padding`
(and `Standards.Rfc8439.Pseudocode.pad16`). -/
theorem pad16_equiv (data : List Cslib.Crypto.Byte) :
    toStdBytes (ChaCha20Poly1305.pad16 data) =
      Standards.Rfc8439.padding (toStdBytes data).length := by
  rw [← Standards.Rfc8439.pad16_eq]
  unfold ChaCha20Poly1305.pad16 Standards.Rfc8439.Pseudocode.pad16
  simp only [length_toStdBytes, toStdBytes_replicate, toStdByte_zero]
  split
  next h0 => simp [h0]
  next hne =>
    congr 1
    omega

private theorem macMessage_congr {a c1 c2 : Standards.Bytes} (heq : c1 = c2)
    (h1 : a.length ≤ Standards.Rfc8439.A_MAX ∧ c1.length ≤ Standards.Rfc8439.P_MAX)
    (h2 : a.length ≤ Standards.Rfc8439.A_MAX ∧ c2.length ≤ Standards.Rfc8439.P_MAX) :
    Standards.Rfc8439.macMessage a c1 h1 = Standards.Rfc8439.macMessage a c2 h2 := by
  subst heq
  rfl

/-- **RFC 8439 Section 2.8**: `ChaCha20Poly1305.macInput` equals `Standards.Rfc8439.macMessage`
within the RFC 8439 length bounds `A_MAX` and `P_MAX`. -/
theorem macInput_equiv (aad ciphertext : List Cslib.Crypto.Byte)
    (h : (toStdBytes aad).length ≤ Standards.Rfc8439.A_MAX ∧
         (toStdBytes ciphertext).length ≤ Standards.Rfc8439.P_MAX) :
    toStdBytes (ChaCha20Poly1305.macInput aad ciphertext) =
      Standards.Rfc8439.macMessage (toStdBytes aad) (toStdBytes ciphertext) h := by
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have ha_lt : aad.length < 2 ^ 64 := by
    have := h.1
    simp only [length_toStdBytes, Standards.Rfc8439.A_MAX] at this
    omega
  have hc_lt : ciphertext.length < 2 ^ 64 := by
    have := h.2
    simp only [length_toStdBytes, Standards.Rfc8439.P_MAX] at this
    omega
  have hpad2 :
      Standards.Rfc8439.padding
          ((toStdBytes aad ++ Standards.Rfc8439.padding (toStdBytes aad).length) ++
            toStdBytes ciphertext).length =
        Standards.Rfc8439.padding (toStdBytes ciphertext).length := by
    rw [← Standards.Rfc8439.pad16_eq (toStdBytes aad ++ Standards.Rfc8439.padding (toStdBytes aad).length ++
          toStdBytes ciphertext),
      ← Standards.Rfc8439.pad16_eq (toStdBytes ciphertext)]
    have hp := Standards.Rfc8439.padding_spec (toStdBytes aad).length
    have hdvd : ((toStdBytes aad).length + (Standards.Rfc8439.padding (toStdBytes aad).length).length) % 16 = 0 :=
      Nat.mod_eq_zero_of_dvd hp.2.1
    unfold Standards.Rfc8439.Pseudocode.pad16
    have hmod_eq :
        ((toStdBytes aad ++ Standards.Rfc8439.padding (toStdBytes aad).length ++ toStdBytes ciphertext).length) % 16 =
          (toStdBytes ciphertext).length % 16 := by
      simp only [List.length_append]
      omega
    rw [hmod_eq]
  have hlenA :
      toStdBytes (natToFixedBytesLE 8 aad.length).toList =
        (Standards.bytesLE (n := 8)
          (BitVec.ofNatLT (toStdBytes aad).length (by rw [length_toStdBytes, h2_64] at *; omega))).toList := by
    rw [← toList_toStdVec, toStdVec_natToFixedBytesLE]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT, length_toStdBytes]
    exact Nat.mod_eq_of_lt ha_lt
  have hlenC :
      toStdBytes (natToFixedBytesLE 8 ciphertext.length).toList =
        (Standards.bytesLE (n := 8)
          (BitVec.ofNatLT (toStdBytes ciphertext).length (by rw [length_toStdBytes, h2_64] at *; omega))).toList := by
    rw [← toList_toStdVec, toStdVec_natToFixedBytesLE]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT, length_toStdBytes]
    exact Nat.mod_eq_of_lt hc_lt
  unfold ChaCha20Poly1305.macInput Standards.Rfc8439.macMessage
  simp only [toStdBytes_append, pad16_equiv, hpad2, hlenA, hlenC]

/-- **RFC 8439 Section 2.8**: `ChaCha20Poly1305.chacha20Poly1305Seal` equals
`Standards.Rfc8439.encrypt` within `P_MAX` and `A_MAX`. -/
theorem chacha20Poly1305Seal_equiv (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Cslib.Crypto.Byte)
    (h : (toStdBytes plaintext).length ≤ Standards.Rfc8439.P_MAX ∧
         (toStdBytes aad).length ≤ Standards.Rfc8439.A_MAX) :
    let sealed := ChaCha20Poly1305.chacha20Poly1305Seal key nonce aad plaintext
    toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList =
      (Standards.Rfc8439.encrypt (toStdVec key) (toStdVec nonce)
        (toStdBytes plaintext) (toStdBytes aad) h).toList := by
  have hfits : Standards.Rfc8439.Fits 1 (toStdBytes plaintext).length :=
    (Standards.Rfc8439.sizes.2.2.2.1 (toStdBytes plaintext).length).2 h.1
  have hct :
      toStdBytes (chacha20Encrypt key 1 nonce plaintext) =
        (Standards.Rfc8439.ChaCha20 (toStdVec key) 1 (toStdVec nonce)
          (toStdBytes plaintext) hfits).toList :=
    chacha20Encrypt_equiv key 1 nonce plaintext hfits
  have hmac_h :
      (toStdBytes aad).length ≤ Standards.Rfc8439.A_MAX ∧
        (toStdBytes (chacha20Encrypt key 1 nonce plaintext)).length ≤ Standards.Rfc8439.P_MAX := by
    refine ⟨h.2, ?_⟩
    simpa [length_toStdBytes, length_chacha20Encrypt] using h.1
  unfold ChaCha20Poly1305.chacha20Poly1305Seal Standards.Rfc8439.encrypt
  simp only [Vector.toList_append]
  congr 1
  rw [poly1305Mac_equiv, poly1305KeyGen_equiv, macInput_equiv aad _ hmac_h]
  exact congrArg (fun m => (Standards.Rfc8439.Poly1305
      (Standards.Rfc8439.oneTimeKey (toStdVec key) (toStdVec nonce)) m).toList)
    (macMessage_congr hct hmac_h _)

/-- **RFC 8439 Section 2.8** (RFC 5116 interface): within `P_MAX` and `A_MAX`,
`AEAD_CHACHA20_POLY1305.tryEncrypt` returns `some` matching `chacha20Poly1305Seal`. -/
theorem chacha20Poly1305Seal_equiv_aead_tryEncrypt (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Cslib.Crypto.Byte)
    (h : plaintext.length ≤ Standards.Rfc8439.P_MAX ∧
         aad.length ≤ Standards.Rfc8439.A_MAX) :
    let sealed := ChaCha20Poly1305.chacha20Poly1305Seal key nonce aad plaintext
    (Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt (toStdVec key) (toStdVec nonce).toList
      (toStdBytes plaintext) (toStdBytes aad)).map (·.toList) =
      some (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList) := by
  have hcond :
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.N_MIN ≤ (toStdVec nonce).toList.length ∧
        (toStdVec nonce).toList.length ≤ Standards.Rfc8439.AEAD_CHACHA20_POLY1305.N_MAX ∧
        (toStdBytes plaintext).length ≤ Standards.Rfc8439.AEAD_CHACHA20_POLY1305.P_MAX ∧
        (toStdBytes aad).length ≤ Standards.Rfc8439.AEAD_CHACHA20_POLY1305.A_MAX := by
    simp [h.1, h.2]
  have hfirst : Standards.first 12 (toStdVec nonce).toList (by simp) = toStdVec nonce := by
    apply Vector.ext
    intro i hi
    simp
  rw [Standards.Rfc5116.AEAD.tryEncrypt, dite_eq_left hcond, Option.map_some]
  simp only [Standards.Rfc8439.AEAD_CHACHA20_POLY1305, hfirst]
  exact congrArg some (chacha20Poly1305Seal_equiv key nonce aad plaintext
    ⟨by simpa using h.1, by simpa using h.2⟩).symm

/-- **RFC 8439 Section 2.8**: `ChaCha20Poly1305.chacha20Poly1305Open` equals
`Standards.Rfc8439.decrypt` within `A_MAX` and `P_MAX`. -/
theorem chacha20Poly1305Open_equiv (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Cslib.Crypto.Byte) (sealed : SealedMessage)
    (h : (toStdBytes aad).length ≤ Standards.Rfc8439.A_MAX ∧
         (toStdBytes sealed.ciphertext).length ≤ Standards.Rfc8439.P_MAX) :
    (ChaCha20Poly1305.chacha20Poly1305Open key nonce aad sealed).map toStdBytes =
      (Standards.Rfc8439.decrypt (toStdVec key) (toStdVec nonce)
        (toStdBytes aad) (toStdBytes sealed.ciphertext) (toStdVec sealed.tag) h).map (·.toList) := by
  have hfits : Standards.Rfc8439.Fits 1 (toStdBytes sealed.ciphertext).length :=
    (Standards.Rfc8439.sizes.2.2.2.1 (toStdBytes sealed.ciphertext).length).2 h.2
  have htag :
      toStdVec (poly1305Mac (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext)) =
        Standards.Rfc8439.Poly1305 (Standards.Rfc8439.oneTimeKey (toStdVec key) (toStdVec nonce))
          (Standards.Rfc8439.macMessage (toStdBytes aad) (toStdBytes sealed.ciphertext) h) := by
    rw [poly1305Mac_equiv, poly1305KeyGen_equiv, macInput_equiv aad sealed.ciphertext h]
  unfold ChaCha20Poly1305.chacha20Poly1305Open Standards.Rfc8439.decrypt
  by_cases hv :
      poly1305Verify (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext) sealed.tag = true
  · have hEq :
        Standards.Rfc8439.Poly1305 (Standards.Rfc8439.oneTimeKey (toStdVec key) (toStdVec nonce))
            (Standards.Rfc8439.macMessage (toStdBytes aad) (toStdBytes sealed.ciphertext) h) =
          toStdVec sealed.tag := by
      have hm := (poly1305Verify_eq_true_iff _ _ _).1 hv
      rw [← htag, hm]
    simp only [hv, ↓reduceIte, hEq, Option.map_some]
    exact congrArg some (chacha20Encrypt_equiv key 1 nonce sealed.ciphertext hfits)
  · have hNe :
        Standards.Rfc8439.Poly1305 (Standards.Rfc8439.oneTimeKey (toStdVec key) (toStdVec nonce))
            (Standards.Rfc8439.macMessage (toStdBytes aad) (toStdBytes sealed.ciphertext) h) ≠
          toStdVec sealed.tag := by
      intro hEq
      apply hv
      rw [poly1305Verify_eq_true_iff]
      exact toStdVec_injective (htag.trans hEq)
    simp [hv, hNe]

/-- **RFC 8439 Section 2.8** (RFC 5116 interface): within `A_MAX` and `P_MAX`,
`chacha20Poly1305Open` equals `AEAD_CHACHA20_POLY1305.tryDecrypt`. -/
theorem chacha20Poly1305Open_equiv_aead_tryDecrypt (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Cslib.Crypto.Byte) (sealed : SealedMessage)
    (h : aad.length ≤ Standards.Rfc8439.A_MAX ∧
         sealed.ciphertext.length ≤ Standards.Rfc8439.P_MAX) :
    (ChaCha20Poly1305.chacha20Poly1305Open key nonce aad sealed).map toStdBytes =
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryDecrypt (toStdVec key) (toStdVec nonce).toList
        (toStdBytes aad) (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList) := by
  have hcond :
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.N_MIN ≤ (toStdVec nonce).toList.length ∧
        (toStdVec nonce).toList.length ≤ Standards.Rfc8439.AEAD_CHACHA20_POLY1305.N_MAX ∧
        (toStdBytes aad).length ≤ Standards.Rfc8439.AEAD_CHACHA20_POLY1305.A_MAX ∧
        (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList).length ≤
          Standards.Rfc8439.AEAD_CHACHA20_POLY1305.C_MAX := by
    have h1 := h.1
    have h2 := h.2
    simp only [Vector.length_toList, length_toStdBytes, List.length_append,
      Standards.Rfc8439.C_MAX, Standards.Rfc8439.P_MAX] at h2 ⊢
    omega
  have hfirst : Standards.first 12 (toStdVec nonce).toList (by simp) = toStdVec nonce := by
    apply Vector.ext
    intro i hi
    simp
  rw [Standards.Rfc5116.AEAD.tryDecrypt, dite_eq_left hcond,
    Standards.Rfc8439.decrypt_append, hfirst]
  exact chacha20Poly1305Open_equiv key nonce aad sealed ⟨by simpa using h.1, by simpa using h.2⟩

/-! ## Non-vacuity witnesses for preconditions -/

/-- Non-vacuity of `chacha20Keystream_equiv` precondition (`counter = 1`, `n = 2`). -/
example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    toStdBytes (ChaCha20.chacha20Keystream key nonce 2 (1 : Standards.Rfc8439.Word).toNat) =
      (Standards.Rfc8439.keystream (toStdVec key) 1 (toStdVec nonce) 2 (by decide)).toList :=
  chacha20Keystream_equiv key 1 nonce 2 (by decide)

/-- Non-vacuity of `chacha20Encrypt_equiv` precondition (`Fits 1 3`). -/
example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    toStdBytes (ChaCha20.chacha20Encrypt key (1 : Standards.Rfc8439.Word).toNat nonce [0x01, 0x02, 0x03]) =
      (Standards.Rfc8439.ChaCha20 (toStdVec key) 1 (toStdVec nonce)
        (toStdBytes [0x01, 0x02, 0x03]) (by decide)).toList :=
  chacha20Encrypt_equiv key 1 nonce [0x01, 0x02, 0x03] (by decide)

/-- Non-vacuity of `macInput_equiv`, `chacha20Poly1305Seal_equiv`, and `chacha20Poly1305Open_equiv`
on concrete non-empty inputs. -/
example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    let aad : List Cslib.Crypto.Byte := [0x50, 0x51, 0x52]
    let pt : List Cslib.Crypto.Byte := [0x4c, 0x61, 0x64, 0x69, 0x65, 0x73]
    let sealed := chacha20Poly1305Seal key nonce aad pt
    toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList =
      (Standards.Rfc8439.encrypt (toStdVec key) (toStdVec nonce)
        (toStdBytes pt) (toStdBytes aad) (by decide)).toList ∧
    (chacha20Poly1305Open key nonce aad sealed).map toStdBytes =
      (Standards.Rfc8439.decrypt (toStdVec key) (toStdVec nonce)
        (toStdBytes aad) (toStdBytes sealed.ciphertext) (toStdVec sealed.tag)
        (by simp [sealed]; decide)).map (·.toList) :=
  ⟨chacha20Poly1305Seal_equiv key nonce _ _ (by decide),
   chacha20Poly1305Open_equiv key nonce _ _ (by simp; decide)⟩

/-- Exact upper-boundary satisfiability of `P_MAX` for `chacha20Poly1305Seal_equiv`. -/
example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∃ pt : List Cslib.Crypto.Byte,
      pt.length = Standards.Rfc8439.P_MAX ∧
      let sealed := chacha20Poly1305Seal key nonce [] pt
      (Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt (toStdVec key) (toStdVec nonce).toList
        (toStdBytes pt) []).map (·.toList) =
        some (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList) := by
  obtain ⟨pt, hlen⟩ : ∃ pt : List Cslib.Crypto.Byte, pt.length = Standards.Rfc8439.P_MAX :=
    ⟨List.replicate Standards.Rfc8439.P_MAX 0, List.length_replicate⟩
  refine ⟨pt, hlen, ?_⟩
  exact chacha20Poly1305Seal_equiv_aead_tryEncrypt key nonce [] pt
    ⟨le_of_eq hlen, by simp [Standards.Rfc8439.A_MAX]⟩

/-! ## Concrete out-of-domain divergences (live `origin/main` `ChaCha20Poly1305.lean`) -/

/-- **RFC 8439 Section 2.8 / RFC 5116 Sections 2.1–2.2 divergence past `P_MAX`**:
For a plaintext of length `P_MAX + 32 = 274,877,906,912`, `Cslib.Crypto.ChaCha20Poly1305`
wraps block counter `1 + (2 ^ 32 - 1) = 2 ^ 32` to `0`, leaking `poly1305KeyGen key nonce`
verbatim into the ciphertext tail, and `chacha20Poly1305Open` returns `some pt` whereas
`Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt` and `tryDecrypt` both return `none`. -/
theorem divergence_seal_open_past_P_MAX (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∃ pt : List Cslib.Crypto.Byte,
      pt.length = Standards.Rfc8439.P_MAX + 32 ∧
      let sealed := chacha20Poly1305Seal key nonce [] pt
      sealed.ciphertext.drop Standards.Rfc8439.P_MAX = (poly1305KeyGen key nonce).toList ∧
      chacha20Poly1305Open key nonce [] sealed = some pt ∧
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt (toStdVec key) (toStdVec nonce).toList
        (toStdBytes pt) [] = none ∧
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryDecrypt (toStdVec key) (toStdVec nonce).toList
        [] (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList) = none := by
  have hpmax_mod : Standards.Rfc8439.P_MAX % 64 = 0 := by decide
  have hpmax_div : 1 + Standards.Rfc8439.P_MAX / 64 = 2 ^ 32 := by decide
  obtain ⟨pfx, hpfx_len⟩ : ∃ pfx : List Cslib.Crypto.Byte, pfx.length = Standards.Rfc8439.P_MAX :=
    ⟨List.replicate Standards.Rfc8439.P_MAX 0, List.length_replicate⟩
  set sfx : List Cslib.Crypto.Byte := List.replicate 32 0
  set pt := pfx ++ sfx
  refine ⟨pt, by simp [pt, hpfx_len, sfx], ?_, ?_, ?_, ?_⟩
  · have hsplit : chacha20Encrypt key 1 nonce (pfx ++ sfx) =
        chacha20Encrypt key 1 nonce pfx ++ chacha20Encrypt key (1 + pfx.length / 64) nonce sfx :=
      chacha20Encrypt_append_of_mod_eq_zero key 1 nonce (by rw [hpfx_len]; exact hpmax_mod)
    have hct_eq : (chacha20Poly1305Seal key nonce [] pt).ciphertext =
        chacha20Encrypt key 1 nonce pfx ++ chacha20Encrypt key (2 ^ 32) nonce sfx := by
      simpa [chacha20Poly1305Seal, pt, hpfx_len, hpmax_div] using hsplit
    rw [hct_eq, List.drop_left' (by rw [length_chacha20Encrypt, hpfx_len])]
    rw [chacha20Encrypt_eq_xorBytes_of_length_le key (2 ^ 32) nonce (by simp [sfx]),
      ← chacha20Block_mod_counter, Nat.mod_self]
    refine List.ext_getElem (by simp [sfx]) fun i hi _ => ?_
    have hi32 : i < 32 := by simpa [sfx] using hi
    have hi64 : i < (chacha20Block key 0 nonce).length := by
      rw [length_chacha20Block]
      omega
    simp only [xorBytes, List.getElem_zipWith, sfx, List.getElem_replicate, xorByte_zero_left,
      FixedBytes.toList, List.getElem_ofFn, poly1305KeyGen,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi64, Option.getD_some]
  · exact chacha20Poly1305Open_seal key nonce [] pt
  · unfold Standards.Rfc5116.AEAD.tryEncrypt
    rw [dite_eq_right]
    intro h
    have hp := h.2.2.1
    simp only [length_toStdBytes, pt, List.length_append, hpfx_len, sfx, List.length_replicate] at hp
    omega
  · unfold Standards.Rfc5116.AEAD.tryDecrypt
    rw [dite_eq_right]
    intro h
    have hc := h.2.2.2
    simp only [List.length_append, length_toStdBytes, Vector.length_toList,
      length_chacha20Poly1305Seal_ciphertext, pt, hpfx_len, sfx, List.length_replicate,
      Standards.Rfc8439.C_MAX, Standards.Rfc8439.P_MAX] at hc
    omega

/-- **RFC 8439 Section 2.8 / RFC 5116 Sections 2.1–2.2 divergence past `A_MAX`**:
For `aad` of length `2 ^ 64 = A_MAX + 1`, `chacha20Poly1305Open` returns `some []` whereas
`Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt` and `tryDecrypt` both return `none`. -/
theorem divergence_seal_open_past_A_MAX (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∃ aad : List Cslib.Crypto.Byte,
      aad.length = 2 ^ 64 ∧
      let sealed := chacha20Poly1305Seal key nonce aad []
      chacha20Poly1305Open key nonce aad sealed = some [] ∧
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt (toStdVec key) (toStdVec nonce).toList
        [] (toStdBytes aad) = none ∧
      Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryDecrypt (toStdVec key) (toStdVec nonce).toList
        (toStdBytes aad) (toStdBytes sealed.ciphertext ++ (toStdVec sealed.tag).toList) = none := by
  obtain ⟨aad, haad_len⟩ : ∃ aad : List Cslib.Crypto.Byte, aad.length = 2 ^ 64 :=
    ⟨List.replicate (2 ^ 64) 0, List.length_replicate⟩
  refine ⟨aad, haad_len, chacha20Poly1305Open_seal key nonce aad [], ?_, ?_⟩
  · unfold Standards.Rfc5116.AEAD.tryEncrypt
    rw [dite_eq_right]
    intro h
    have ha := h.2.2.2
    simp only [length_toStdBytes, haad_len, Standards.Rfc8439.A_MAX] at ha
    omega
  · unfold Standards.Rfc5116.AEAD.tryDecrypt
    rw [dite_eq_right]
    intro h
    have ha := h.2.2.1
    simp only [length_toStdBytes, haad_len, Standards.Rfc8439.A_MAX] at ha
    omega

end SpecEquiv.Rfc8439ChaCha20Poly1305
